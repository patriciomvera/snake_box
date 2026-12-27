import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 8633913990596238000266) (lf 62128917192721) (lf 132506990739632)) (node (node (lf 783705509597364358) (lf 12214452278) (lf 783705509597364358) (lf 783705509597364358)) (lf 1482805) (lf 5973401685) (lf 139104597409980)) (node (node (lf 84628054252200188107210760) (lf 133055940280416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366643826858) (lf 139103053766861) (lf 3473729)) (node (lf 352291) (lf 1646665) (lf 7584161895) (lf 3506545))) (node (node (node (lf 9597689991) (lf 15369207836) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 50033618214931) (lf 16309313747)) (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 119311441764505) (lf 3547567)) (node (node (lf 10537361547) (lf 131957099724906) (lf 10537361547) (lf 10537361547)) (lf 68723570810909) (lf 6376054863) (lf 3440975)) (node (lf 1876141) (lf 1663051) (lf 1630362445917470794) (lf 3539321))) (node (node (node (lf 1812062219) (lf 14630469667) (lf 1812062219) (lf 1812062219)) (lf 7583703057) (lf 1744981) (lf 139104664330421)) (node (node (lf 86321931657363) (lf 14362001486) (lf 86321931657363) (lf 86321931657363)) (lf 828762948696850582) (lf 121510733439179) (lf 3227941)) (node (lf 1286173) (lf 4094042145) (lf 1859683) (lf 3490139)) (node (lf 8486322021408760414342) (lf 6241787981) (lf 68726792478797) (lf 83572547584016))) (node (node (node (lf 24740957921293) (lf 12215238710) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 14832803989) (lf 206715971502168)) (node (node (lf 10268893319) (lf 131955757547606) (lf 10268893319) (lf 10268893319)) (lf 101717040857256) (lf 68725718605901) (lf 3391797)) (node (lf 1261710) (lf 1745101) (lf 1941733) (lf 3506535)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 8855504637150434525356) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 3020251149) (lf 123709085524113) (lf 1990771)) (node (node (lf 44533509398543) (lf 15369420854) (lf 44533509398543) (lf 44533509398543)) (lf 4094107701) (lf 53332287348761) (lf 3129438)) (node (node (lf 972878684850667668) (lf 15704342629) (lf 972878684850667668) (lf 972878684850667668)) (lf 1548349) (lf 139103322218701) (lf 3178821)) (node (lf 1400995) (lf 7047094345) (lf 7584161865) (lf 3424627))) (node (node (node (lf 13355835527) (lf 133051376877596) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 102158438002440724053245970) (lf 1099011914909499570)) (node (node (lf 10134659219) (lf 133053390143546) (lf 10134659219) (lf 10134659219)) (lf 31339772796951) (lf 123709622493337) (lf 3277077)) (node (node (lf 120407060603027) (lf 138554572243056) (lf 120407060603027) (lf 120407060603027)) (lf 103916399599773) (lf 53332555735073) (lf 3162451)) (node (lf 56628540153895) (lf 50033081278475) (lf 130307900334283) (lf 3391869))) (node (node (node (lf 5033385995) (lf 1876003) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 6241853525) (lf 1135041811574325428)) (node (node (lf 1237015) (lf 1876046) (lf 1237015) (lf 1237015)) (lf 3825655849) (lf 990912328639266970) (lf 3162407)) (node (lf 85837127663781805736280076) (lf 175925887434784) (lf 106994141370980030466244642) (lf 3375457)) (node (lf 2751782921) (lf 14027432139) (lf 68727060930605) (lf 11678122000))) (node (node (node (lf 918828891648401546) (lf 14362722390) (lf 918828891648401546) (lf 918828891648401546)) (lf 92484965266054652776169490) (lf 52232775720983) (lf 2072701)) (node (node (lf 118207768879239) (lf 14630559834) (lf 118207768879239) (lf 118207768879239)) (lf 33539064487979) (lf 53332555767837) (lf 3506487)) (node (lf 2214830105) (lf 1630279) (lf 57731273482279) (lf 3359083)) (node (lf 58827831861259) (lf 62127843434573) (lf 62129722695761) (lf 10200834072)))) (node (node (node (node (lf 89070240874630) (lf 100066027552796) (lf 89070240874630) (lf 89070240874630)) (lf 7315267629) (lf 1080978823225868432) (lf 1666395641519816786)) (node (node (lf 114908697059465) (lf 133053121708086) (lf 114908697059465) (lf 114908697059465)) (lf 93091568025198314593337364) (lf 6510288981) (lf 3227907)) (node (node (lf 1269787) (lf 16241279077) (lf 1269787) (lf 1269787)) (lf 8389107771) (lf 139103053652125) (lf 3293509)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 132506789404841) (lf 3277173))) (node (node (node (lf 13745036271623) (lf 12215148598) (lf 13745036271623) (lf 13745036271623)) (lf 96768768655502) (lf 133605361361107) (lf 7852679221)) (node (node (lf 12013723795) (lf 14630469699) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828630) (lf 1794139) (lf 3522841)) (node (lf 12550627475) (lf 139100905906333) (lf 12986944728738600452128) (lf 3359063)) (node (lf 100617059377319) (lf 129207314784459) (lf 129758144512170) (lf 3539325))) (node (node (node (lf 10403045515) (lf 15704342563) (lf 10403045515) (lf 10403045515)) (lf 132503030800529) (lf 14564368595) (lf 1892567)) (node (node (lf 47830433718279) (lf 16241279054) (lf 47830433718279) (lf 47830433718279)) (lf 3825655833) (lf 120410617757850) (lf 3326247)) (node (lf 990895282651873428) (lf 614467) (lf 1089999767986790562) (lf 3514795)) (node (lf 11879653543) (lf 15906513101) (lf 139104396091627) (lf 9664315408))) (node (node (node (lf 43431850270727) (lf 1876142) (lf 43431850270727) (lf 43431850270727)) (lf 102816485367955) (lf 12617996333166656897046) (lf 1711436585663037532)) (node (node (lf 12282159239) (lf 131956025983066) (lf 12282159239) (lf 12282159239)) (lf 1414163272303001642) (lf 68725718491165) (lf 3440955)) (node (lf 6509830173) (lf 47834057990151) (lf 1612345848116297766) (lf 3309933)) (node (lf 96218878664843) (lf 62128917192783) (lf 1657386792527921232) (lf 102264782405656)))) (node (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 50033618231379) (lf 16443662563)) (node (node (lf 936845489248256136) (lf 117660227125306) (lf 936845489248256136) (lf 936845489248256136)) (lf 12685090997) (lf 53332287234073) (lf 3416479)) (node (node (lf 50031738707987) (lf 128658296356966) (lf 50031738707987) (lf 50031738707987)) (lf 8389107765) (lf 6510338135) (lf 3293511)) (node (lf 1417385) (lf 15638077641) (lf 1925227) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 639011) (lf 110511187435657) (lf 110511187435657)) (lf 7583703085) (lf 133605361344659) (lf 112434676543674628493180980)) (node (node (lf 14161436819) (lf 15704342595) (lf 14161436819) (lf 14161436819)) (lf 100617327796375) (lf 12765570287955625001034) (lf 3522845)) (node (lf 14698373275) (lf 1135011022429847708) (lf 15101296856) (lf 3539287)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 1941613) (lf 3441023))) (node (node (node (lf 13624369291) (lf 16241279011) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 14832836821) (lf 7852597337)) (node (node (lf 10256632912558071889926) (lf 14362124374) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 466969) (lf 68725987057755) (lf 3309867)) (node (lf 10403111055) (lf 11953940565911115726914) (lf 893029) (lf 3342691)) (node (lf 12416589993) (lf 44535523139655) (lf 139104127639725) (lf 9664503824))) (node (node (node (lf 96216999387271) (lf 16241770610) (lf 96216999387271) (lf 96216999387271)) (lf 133603213598867) (lf 119311441748119) (lf 139104664527069)) (node (node (lf 1253401) (lf 15369764960) (lf 1253401) (lf 1253401)) (lf 103916399648939) (lf 139103322218715) (lf 3350935)) (node (lf 6509830161) (lf 98531217821732469624815622) (lf 15638257831) (lf 3408241)) (node (lf 129204361715851) (lf 53331750395921) (lf 132507057856689) (lf 119856968712216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128653061865496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 132506252353741) (lf 132506990543024)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 48934106603545) (lf 139104597278908)) (node (node (lf 119307280507029) (lf 138553498501216) (lf 119307280507029) (lf 119307280507029)) (lf 103366643826842) (lf 139103053766813) (lf 3506497)) (node (lf 417827) (lf 5436416071) (lf 62129454243913) (lf 3539313))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 63227757748243) (lf 16309313715)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 16443154581) (lf 123709622509769) (lf 3383707)) (node (node (lf 12550643867) (lf 133056611369066) (lf 12550643867) (lf 12550643867)) (lf 95509714816837451367415836) (lf 1843297) (lf 3457359)) (node (lf 1876149) (lf 50033081294923) (lf 1630362445917470762) (lf 3187075))) (node (node (node (lf 2885804043) (lf 14631067738) (lf 2885804043) (lf 2885804043)) (lf 11216124826914660876304) (lf 5973385299) (lf 1135041812513980628)) (node (node (lf 99516339658901) (lf 14630469710) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 121510733439131) (lf 3260709)) (node (lf 33537319477275) (lf 3825606689) (lf 63229100089443) (lf 3244381)) (node (lf 1384489) (lf 7315529805) (lf 68726792478765) (lf 85771570872336))) (node (node (node (lf 86321394720907) (lf 12483674170) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 16443416725) (lf 206715971502136)) (node (node (lf 12282175639) (lf 133055269191766) (lf 12282175639) (lf 12282175639)) (lf 101717040857240) (lf 51133398229021) (lf 3359031)) (node (lf 1228942) (lf 1876173) (lf 2007269) (lf 3178857)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 9298226494919463764140) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 10469269532) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 132505178546321) (lf 64329148555347)) (node (node (lf 44533509398541) (lf 126456051843126) (lf 44533509398541) (lf 44533509398541)) (lf 3825639445) (lf 5973401673) (lf 3162371)) (node (node (lf 7969822186296669536392) (lf 15705350250) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094124085) (lf 123709890863261) (lf 3195205)) (node (lf 1466531) (lf 7047159881) (lf 7584161833) (lf 3506547))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 102158438020455122562727954) (lf 2007157)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 31339772698647) (lf 123709622395033) (lf 3162391)) (node (node (lf 102814874558603) (lf 138554706460786) (lf 102814874558603) (lf 102814874558603)) (lf 139100906021037) (lf 53332287299617) (lf 3195219)) (node (lf 56628540137479) (lf 58829174300683) (lf 130307900334251) (lf 3416479))) (node (node (node (lf 5033517067) (lf 1876131) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 7852466261) (lf 1990887)) (node (node (lf 30238247673875) (lf 15435874382) (lf 30238247673875) (lf 30238247673875)) (lf 3825655833) (lf 120960977617050) (lf 3211559)) (node (lf 121506572230805) (lf 175925887369248) (lf 133606435250403) (lf 3408225)) (node (lf 3825606697) (lf 14832738507) (lf 110016382146554406048989228) (lf 100065222246416))) (node (node (node (lf 918828892453707914) (lf 14631157850) (lf 918828892453707914) (lf 918828892453707914)) (lf 92487031301390908245950482) (lf 48934106488855) (lf 68727329366109)) (node (node (lf 118209782161559) (lf 15369715802) (lf 118209782161559) (lf 118209782161559)) (lf 33539064487963) (lf 68725987057741) (lf 3522871)) (node (lf 53328528777241) (lf 47834058006599) (lf 57731273252903) (lf 3391851)) (node (lf 10994520700901422022666) (lf 53331750412361) (lf 62129722695729) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 1080987069898653840) (lf 1666395641519816754)) (node (node (lf 114910844559501) (lf 138550679928886) (lf 114910844559501) (lf 114910844559501)) (lf 12416622771) (lf 53332287332377) (lf 3293443)) (node (node (lf 50029725442067) (lf 16242221170) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860085) (lf 8265136760400524181660) (lf 3342661)) (node (lf 1384611) (lf 15638012103) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 12482723875) (lf 22541666230281) (lf 22541666230281)) (lf 96218677297294) (lf 120410819158163) (lf 8389566549)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 52233044189267) (lf 3244315)) (node (lf 14698111123) (lf 851282596235411612) (lf 12986944728738332016672) (lf 3408215)) (node (lf 96218610196615) (lf 129207314768011) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 11476787339) (lf 15704809578) (lf 11476787339) (lf 11476787339)) (lf 797232803100295312) (lf 14832804051) (lf 1892535)) (node (node (lf 47832447000599) (lf 16912449614) (lf 47832447000599) (lf 47832447000599)) (lf 3825639449) (lf 1810525) (lf 3162411)) (node (lf 990895282651873420) (lf 680003) (lf 1876069) (lf 3539297)) (node (lf 12416524455) (lf 14027432077) (lf 132507057873101) (lf 117657408552976))) (node (node (node (lf 9731956875) (lf 15436464230) (lf 9731956875) (lf 9731956875)) (lf 133603213615283) (lf 12617996333166656798742) (lf 1711436585663037500)) (node (node (lf 14429642887) (lf 133055537627226) (lf 14429642887) (lf 14429642887)) (lf 1414163272303001626) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 2214797329) (lf 56630151012359) (lf 1612345848116068390) (lf 3342701)) (node (lf 129204361732267) (lf 53331750412305) (lf 1657386792527921200) (lf 10201096216)))) (node (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 63227757764691) (lf 16443662547)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 12416622741) (lf 6510288921) (lf 3449251)) (node (node (lf 50031738707979) (lf 131956831289446) (lf 50031738707979) (lf 50031738707979)) (lf 4094009373) (lf 6510338127) (lf 3424585)) (node (lf 1482921) (lf 14027399305) (lf 59930565173323) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 1335374) (lf 110512261243017) (lf 110512261243017)) (lf 62125695672337) (lf 981902380739747986) (lf 139104664576213)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 12282388647) (lf 12765570287955625000986) (lf 3293473)) (node (lf 120409073868947) (lf 1135011022027194524) (lf 15101296848) (lf 3359067)) (node (lf 127005338427527) (lf 1679437) (lf 68727060930667) (lf 3473791))) (node (node (node (lf 13624500363) (lf 16241680498) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 16443449557) (lf 7852597305)) (node (node (lf 10268893331) (lf 15369683030) (lf 10268893331) (lf 10268893331)) (lf 3825541145) (lf 53332555816989) (lf 3211569)) (node (lf 10335993998) (lf 1679561) (lf 958565) (lf 3359079)) (node (lf 11879653513) (lf 52232238784583) (lf 139104396091597) (lf 15369109520))) (node (node (node (lf 11745239183) (lf 16912859260) (lf 11745239183) (lf 11745239183)) (lf 6863008549520194945170) (lf 14430134423) (lf 139104664395965)) (node (node (lf 48930482233367) (lf 126458870415456) (lf 48930482233367) (lf 48930482233367)) (lf 103916399583387) (lf 123709890977949) (lf 3375425)) (node (lf 10625756950164750401552) (lf 118210990497927) (lf 15504007335) (lf 3441009)) (node (lf 129205167022219) (lf 62128917192777) (lf 132507057660081) (lf 123155503644696))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 123709085556881) (lf 132506722107568)) (node (node (lf 26940249612303) (lf 119858981978166) (lf 26940249612303) (lf 26940249612303)) (lf 4094074931) (lf 53332287348809) (lf 139104060407996)) (node (node (lf 828746454143238280) (lf 15435874405) (lf 828746454143238280) (lf 828746454143238280)) (lf 103366643761306) (lf 139103322218709) (lf 3522881)) (node (lf 811043) (lf 5973286983) (lf 7047274569) (lf 3359091))) (node (node (node (lf 10134610055) (lf 128653330300956) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 63228026183699) (lf 16309182643)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 9002857885867424759956) (lf 123709622509721) (lf 3457297)) (node (node (lf 14698127515) (lf 138554169589866) (lf 14698127515) (lf 14698127515)) (lf 103916399665309) (lf 53332555800657) (lf 3490127)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 1630362445917274154) (lf 3219847))) (node (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 6241820755) (lf 1135041812513980596)) (node (node (lf 954862087250813074) (lf 15033172046) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655861) (lf 121510733373595) (lf 3309861)) (node (lf 51129505521691) (lf 1441184869865881632) (lf 106993846205060452603936802) (lf 3342685)) (node (lf 3288670247) (lf 5436448781) (lf 59930564993069) (lf 9663963152))) (node (node (node (lf 112710479093899) (lf 1425475) (lf 112710479093899) (lf 112710479093899)) (lf 63225610002451) (lf 1761367) (lf 206715971371064)) (node (node (lf 14429659287) (lf 138552827412566) (lf 14429659287) (lf 14429659287)) (lf 101717040758936) (lf 68725718605853) (lf 3408183)) (node (lf 10335993998) (lf 1876181) (lf 1892455) (lf 3211625)) (node (lf 1400875) (lf 1712209) (lf 9298240007367613317292) (lf 138548129792016)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 132506252353681) (lf 64329148555315)) (node (node (lf 82209907429036952849072140) (lf 128655075131446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852204085) (lf 48934106505241) (lf 3187075)) (node (node (lf 972878684850667656) (lf 16107044965) (lf 972878684850667656) (lf 972878684850667656)) (lf 4094124077) (lf 139103322218653) (lf 3227973)) (node (lf 1859747) (lf 7047028745) (lf 108807456308923179341512744) (lf 3539315))) (node (node (node (lf 13355901063) (lf 1425443) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 120410953392339) (lf 8389566579)) (node (node (lf 14161191059) (lf 639043) (lf 14161191059) (lf 14161191059)) (lf 30239992635415) (lf 1008925627905638600) (lf 3375385)) (node (lf 120407060603019) (lf 139100906021021) (lf 12986944728738600517712) (lf 3277139)) (node (lf 10846928731713944436742) (lf 58829979607051) (lf 129207851638955) (lf 3441021))) (node (node (node (lf 10403029131) (lf 15435874339) (lf 10403029131) (lf 10403029131)) (lf 132503030849681) (lf 5973385237) (lf 1990871)) (node (node (lf 47830433718291) (lf 15704342606) (lf 47830433718291) (lf 47830433718291)) (lf 466999) (lf 120960977551514) (lf 3260711)) (node (lf 121508719730843) (lf 175925618933792) (lf 1053968771944571042) (lf 3440993)) (node (lf 7046832169) (lf 15906480331) (lf 110016824868412175078228012) (lf 102264245534736))) (node (node (node (lf 1171471) (lf 15033811040) (lf 1171471) (lf 1171471)) (lf 102816619602099) (lf 52232641470487) (lf 68727329235005)) (node (node (lf 12282159251) (lf 126458467762266) (lf 12282159251) (lf 12282159251)) (lf 33539064422427) (lf 53332555702301) (lf 3359035)) (node (lf 2214830097) (lf 56630151028807) (lf 56631493189671) (lf 3457387)) (node (lf 10994736873683535806474) (lf 62127843434569) (lf 62129722499121) (lf 11678187544)))) (node (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (lf 11879686315) (lf 1080987069898621072) (lf 1666395641519685682)) (node (node (lf 936828446616682632) (lf 12482797626) (lf 936828446616682632) (lf 936828446616682632)) (lf 12685058227) (lf 5973385241) (lf 3326211)) (node (node (lf 50029725442059) (lf 16912449637) (lf 50029725442059) (lf 50029725442059)) (lf 68723570860061) (lf 9298154428528259072156) (lf 3162439)) (node (lf 1417379) (lf 13490512009) (lf 1049465172316979368) (lf 3342709))) (node (node (node (lf 110510650499207) (lf 12483584058) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 133605361377491) (lf 8389566517)) (node (node (lf 12013756563) (lf 1876035) (lf 12013756563) (lf 12013756563)) (lf 101717107957927) (lf 51133398278219) (lf 3375389)) (node (lf 12550627467) (lf 1135011022429913260) (lf 123709890961617) (lf 3424599)) (node (lf 127005338443943) (lf 119860459298954) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 13624270987) (lf 16107044899) (lf 13624270987) (lf 13624270987)) (lf 1080961228892078224) (lf 16443416787) (lf 1761463)) (node (node (lf 47832446984211) (lf 119861129461846) (lf 47832446984211) (lf 47832446984211)) (lf 466997) (lf 53332555817045) (lf 3244331)) (node (lf 8117414155484147122316) (lf 811075) (lf 827491) (lf 3162467)) (node (lf 11342766217) (lf 15906611405) (lf 132507057873069) (lf 119856431841296))) (node (node (node (lf 96216999387275) (lf 15704899690) (lf 96216999387275) (lf 96216999387275)) (lf 102816619585683) (lf 12617996332616565440534) (lf 1711436585662906428)) (node (node (lf 14429905047) (lf 138553095848026) (lf 14429905047) (lf 14429905047)) (lf 1414163272302936090) (lf 123709890978005) (lf 3522875)) (node (lf 53328528744465) (lf 56630687883271) (lf 1612345298024710182) (lf 3285391)) (node (lf 102816082649227) (lf 62127843434513) (lf 1657386792527724592) (lf 10201186328)))) (node (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 63228026200147) (lf 134706483716307)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (lf 16443187381) (lf 5973286937) (lf 3482023)) (node (node (lf 10404224881745549475850) (lf 133056342933606) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 8389107757) (lf 6376087639) (lf 3244363)) (node (lf 1876137) (lf 15638143177) (lf 59930565173291) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 14362001443) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670225) (lf 1089988771796639890) (lf 139104664576181)) (node (node (lf 46732801122323) (lf 16241279043) (lf 46732801122323) (lf 46732801122323)) (lf 12282388631) (lf 12765570287955624935450) (lf 3178789)) (node (lf 120409073868939) (lf 4094107697) (lf 15101264080) (lf 3391835)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 62129722712141) (lf 3506559))) (node (node (node (lf 15944059559947) (lf 16912449571) (lf 15944059559947) (lf 15944059559947)) (lf 32439150206995) (lf 14564368533) (lf 7852466233)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 68725718605909) (lf 3162419)) (node (lf 10335993998) (lf 1745097) (lf 1876195) (lf 3424615)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 139104396091565) (lf 126453501706256))) (node (node (node (lf 11745222795) (lf 102266795671606) (lf 11745222795) (lf 11745222795)) (lf 8929043885775664726162) (lf 972895731106496662) (lf 139104127525053)) (node (node (lf 48932092911641) (lf 128657893703776) (lf 48932092911641) (lf 48932092911641)) (lf 102816351084699) (lf 139103053766869) (lf 3408193)) (node (lf 1335331) (lf 117661167575174) (lf 1044962122311188646) (lf 3457393)) (node (lf 6862972516324592599178) (lf 53331750363153) (lf 132506789224625) (lf 10201374744))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 132506252353737) (lf 1085497268139327664)) (node (node (lf 44532435656719) (lf 123157516910646) (lf 44532435656719) (lf 44532435656719)) (lf 3557187605) (lf 6510288983) (lf 1139544861982818492)) (node (node (lf 972861642219094152) (lf 15436914790) (lf 972861642219094152) (lf 972861642219094152)) (lf 102816283967642) (lf 123709890928797) (lf 3547567)) (node (lf 1368227) (lf 5973352521) (lf 7047274537) (lf 3391859))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 102157552558725185994768402) (lf 133605898215603)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 1499191) (lf 119311441666201) (lf 3522833)) (node (node (lf 102814874558611) (lf 133057014022256) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 53332555800609) (lf 3539279)) (node (lf 1368103) (lf 58829979639883) (lf 1630361895557480490) (lf 3375485))) (node (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 7852433491) (lf 1103514964915290292)) (node (node (lf 954862087519248530) (lf 827470) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655861) (lf 120960977617098) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 175925887434800) (lf 106994141352965631956762658) (lf 3318163)) (node (lf 3825541159) (lf 7315628109) (lf 68727060930637) (lf 10939924496))) (node (node (node (lf 95118293082253) (lf 1425486) (lf 95118293082253) (lf 95118293082253)) (lf 63225878437907) (lf 52232775721043) (lf 206715166064696)) (node (node (lf 100615582834823) (lf 123159932829786) (lf 100615582834823) (lf 100615582834823)) (lf 1531963) (lf 68725987057749) (lf 3424567)) (node (lf 18143888220177) (lf 125358554317000) (lf 57731273482311) (lf 3342697)) (node (lf 58827831877675) (lf 53331750412365) (lf 1974385) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 11678220316) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 1008921229187940496) (lf 64329148424243)) (node (node (lf 114908697059469) (lf 131953610063926) (lf 114908697059469) (lf 114908697059469)) (lf 7852236853) (lf 5973401625) (lf 3195139)) (node (node (lf 972878684850651272) (lf 16108003440) (lf 972878684850651272) (lf 972878684850651272)) (lf 4094124061) (lf 139103053717661) (lf 3260741)) (node (lf 368681) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3178869))) (node (node (node (lf 7305658333200028598407) (lf 1425571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688270) (lf 118211795902611) (lf 7852679253)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828646) (lf 977398781112287384) (lf 3424537)) (node (lf 120409073885339) (lf 139100905971869) (lf 12986944728738600517664) (lf 3342675)) (node (lf 10847144904496058220550) (lf 99740291233316286277107722) (lf 129758144512202) (lf 3506557))) (node (node (node (lf 13624254603) (lf 15436374118) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 7852499029) (lf 1990839)) (node (node (lf 30238247673863) (lf 16107044942) (lf 30238247673863) (lf 30238247673863)) (lf 3825655849) (lf 990912328639266970) (lf 3309863)) (node (lf 990878240020267148) (lf 581699) (lf 1089997568963535010) (lf 3490145)) (node (lf 7046897705) (lf 14832771277) (lf 110016824881924623227781164) (lf 9664225296))) (node (node (node (lf 43431850270731) (lf 1425509) (lf 43431850270731) (lf 43431850270731)) (lf 100617462112403) (lf 12617996333166656897094) (lf 68726792364093)) (node (node (lf 14429642899) (lf 128657491050586) (lf 14429642899) (lf 14429642899)) (lf 32439015923739) (lf 68725987057693) (lf 3391803)) (node (lf 53328528777233) (lf 56630687948871) (lf 1612345848116297798) (lf 3244397)) (node (lf 102816082665643) (lf 44535523123217) (lf 62129454063665) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 10469621788) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 1728595) (lf 1666395090623021106)) (node (node (lf 936845489248256140) (lf 12482887738) (lf 936845489248256140) (lf 936845489248256140)) (lf 16443154611) (lf 6510288969) (lf 3350935)) (node (node (lf 50031738724379) (lf 16913309820) (lf 50031738724379) (lf 50031738724379)) (lf 4094074909) (lf 6510338139) (lf 3211591)) (node (lf 1482915) (lf 14564335817) (lf 1080992018976014504) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 1335363) (lf 92919001391241) (lf 92919001391241)) (lf 3288702993) (lf 120410953375891) (lf 7852433461)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 12416639155) (lf 51133398212635) (lf 3490077)) (node (lf 14698111115) (lf 1135011022429913244) (lf 123709823844560) (lf 3490135)) (node (lf 100617059360903) (lf 128656552321162) (lf 129207784521898) (lf 3408255))) (node (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 14295916693) (lf 133056343752886)) (node (node (lf 47832446984199) (lf 123159664394326) (lf 47832446984199) (lf 47832446984199)) (lf 466985) (lf 53332555817037) (lf 3260715)) (node (lf 990895282651824268) (lf 630857) (lf 860261) (lf 3309923)) (node (lf 15637749927) (lf 15906480269) (lf 139104127639757) (lf 123154966773776))) (node (node (node (lf 9731956871) (lf 16107552880) (lf 9731956871) (lf 9731956871)) (lf 133603213631667) (lf 14564384979) (lf 1711436585126035516)) (node (node (lf 7896026202252887867526) (lf 15033213024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1414162721943142426) (lf 123709890977997) (lf 3277117)) (node (lf 6509830169) (lf 98530627489893313900199942) (lf 128108608643239) (lf 3375473)) (node (lf 129205167055019) (lf 62128917192781) (lf 1657386792259289136) (lf 117657945423896)))) (node (node (node (node (lf 4765048839) (lf 10469810204) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 63228026216531) (lf 134706483585203)) (node (node (lf 1812127763) (lf 12483076154) (lf 1812127763) (lf 1812127763)) (lf 12685058197) (lf 123709622509781) (lf 3514795)) (node (node (lf 10537361555) (lf 138553901154406) (lf 10537361555) (lf 10537361555)) (lf 8389107741) (lf 6376087631) (lf 3359055)) (node (lf 1482925) (lf 14564270217) (lf 58830516477995) (lf 3449251))) (node (node (node (lf 1138699) (lf 14362632278) (lf 1138699) (lf 1138699)) (lf 7583703081) (lf 1089990970819895442) (lf 134706483601589)) (node (node (lf 10182981059645284720658) (lf 16912449603) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12282290327) (lf 12765570287405265141786) (lf 3195173)) (node (lf 8043618171440365453450) (lf 4094107681) (lf 123709823844560) (lf 3440987)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 62129722712109) (lf 3539327))) (node (node (node (lf 24740152582155) (lf 16912769148) (lf 24740152582155) (lf 24740152582155)) (lf 63225878454323) (lf 16443482325) (lf 7047159865)) (node (node (lf 118207768879251) (lf 128657222615126) (lf 118207768879251) (lf 118207768879251)) (lf 101717107875993) (lf 51133398294557) (lf 3326259)) (node (lf 1261718) (lf 1876169) (lf 1908965) (lf 3457383)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 139104127393965) (lf 128652524994576))) (node (node (node (lf 11745222791) (lf 12214362166) (lf 11745222791) (lf 11745222791)) (lf 8929061900174174208146) (lf 1777753) (lf 139104597410012)) (node (node (lf 84628054252200188107210772) (lf 131956428636256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 846779546229620890) (lf 121510733455517) (lf 3440961)) (node (lf 319523) (lf 126457260597382) (lf 1908841) (lf 3482023)) (node (lf 8633859947400709554314) (lf 62127843385361) (lf 132506990739664) (lf 15369175064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf72496c2410f91 0x15ba497c3f10a36 0x15c2498c34f06aa 0xd9a499c17f030a) (w 0x24b42fb4935872e 0x24e63da875a926f 0x1bea49dc58111f5 0x126c402493d8f6a)) (q (w 0x1a84382493f91fe 0x250608883028e0b 0x1bfc4a1c79f0f39 0x1dee3cf877a928b) (w 0x9041a649478f3a 0x129e25383669293 0x1d363ce879f0e99 0x19824a5c6650a66))) (q (q (w 0x1ecc344494d8b02 0x1ed43cc494f8d46 0x254e3da874892a3 0x1d244aac7b50f65) (w 0x256629989578d12 0x1bb24adc9390f31 0x1d1c362495d8f6a 0xd644afc1910e22)) (q (w 0x258e34e875e92c3 0x25543cc49658aea 0x25344b3c68912ab 0x25ae3cc866292d3) (w 0x24d24a8c9510dc5 0x1ed43bb496d8792 0x1dba4b8c7b312df 0x173436089738f2e)))) (q (q (q (w 0x25cc38649758322 0x8ca2e6c3590b9a 0x136c413497383ee 0x47c0b0497791e2) (w 0x25ee3de868892f3 0x25f634486a10f7d 0x5824bfc30f104d 0x260e0b18981815e)) (q (w 0x261628b851911a9 0x261446b851d11cd 0x24de2c08936930b 0xd34299865f0bed) (w 0x261e37d87490eee 0x26260c582790021 0x9ac35e87a30db9 0x3d40b2426b8322))) (q (q (w 0x262e16682ae8dbb 0x19ca4c6c311068d 0x1d6a4c7c6350626 0x16d24b7c5f112de) (w 0x25024c8c22f00aa 0x86434049418612 0x257437d4993842e 0x265e2e885fe932b)) (q (w 0x14e429d845112d9 0x16ba4ccc4cd0996 0x12ac29e499b8ba2 0x1aa43ba870e933b) (w 0x1ea43d5874a8d53 0x26860728162933f 0x21a44d1c0e502bd 0x38c0728882934b))))) (q (q (q (q (w 0x20fc00849a782be 0x41a4d5c07d1353 0x424d6c4a501ca 0x218441889af80fa) (w 0x217c4d7887a9363 0x26ce35187a6935f 0x1c0c4dac7510e9d 0x1c8a4dcc531136f)) (q (w 0x101c29e49bb8efe 0x26fe3a88724937b 0x1bf2373c69b0dcd 0xd2c4e0c7a90f56) (w 0x4a409680109387 0x1cee3da873a938b 0x1a7c37949c78e92 0x27263d586ee8de7))) (q (q (w 0x226a379c6f30e81 0x424e2c835138a 0x49c09588439086 0x1e9a4e2c9c5025e) (w 0x26e41a549cb8e76 0x273642f80109373 0x424e7c8470021 0x47c0908835906a)) (q (w 0xd6435480be93a3 0x1aa63dc8688817f 0xd9a4bec97d0dd5 0x129a4e9c5090a0a) (w 0x148446a44a18942 0x147c46044a78a3e 0x146446049d58a3a 0x148446b49d7918a)))) (q (q (q (w 0x276e4eb89d98a36 0x424eec15f01ca 0x277e1b3884b9096 0x4cc4f0c1370021) (w 0x148441f88d513c7 0x145c47549e58a3e 0x1ed437149e791f2 0x27a64a286648dc7)) (q (w 0xacc4f5c6e30df5 0x1a7e34f86e893db 0x1ba62b085630cfd 0x13e429d84c712da) (w 0x27c63cf873493df 0x1e644f9c7b50e61 0x20c6418801093eb 0x220a4fbc77f0f75))) (q (q (w 0x14041b349f9859a 0x221c243888293f7 0x27fe4f9874893fb 0x221a500c7ab0f51) (w 0x20fc0d24a03859a 0x1c241ac4a0591b6 0x15842b18680940f 0x245c42f81a49413)) (q (w 0x64434b86c690bf 0xd64145895e8d2f 0x1b1e03e81608517 0x4c44afc0db02bd) (w 0x283609c81649417 0x210a507c07d10cd 0x284609c81350262 0x592509c1f70459)))))) (q (q (q (q (q (w 0x285e09a8a1580fa 0x1b9250cc1f70b69 0x28761798a1b9392 0x57a2a5c54b0b61) (w 0x1ed438f4a1f8266 0x1eac39e4a218e92 0x15ca511c7330e7b 0x23b2512c69b0eba)) (q (w 0x28a648e8a27883e 0x28ae188830f1055 0x1a241a5893d0f65 0x228c1878822927b) (w 0x20a418788a8945b 0x203c18f887a945f 0x209418f89249463 0x28d62c085729467))) (q (q (w 0x31a51bc82f0021 0x52e05584610296 0x23f251cc83b0021 0x61c0df4a3b8a86) (w 0x18041cc8594837f 0x1d443de4a3d8c06 0xd7c1b284ac8f7b 0xe5c1ce8604947f)) (q (w 0x290e34e877c9483 0x239a522c48710d1 0x291e40e890309ca 0x199a3b4c7b50ed1) (w 0x27824a3c5f1128e 0x58c0b080e101b6 0xb940cd82e29493 0xb962ce867285c7)))) (q (q (q (w 0x1e122cec79f0f11 0xf442f14a4b8f6a 0x6740f086050c02 0x6640cf82e0949b) (w 0x13441e583b6949f 0x294e4618a518996 0x230a52ac05302c1 0x219a52bc51b0a2e)) (q (w 0x296e51c8a5980fe 0xd2252ec0ef02bd 0xc7c4e0c6751382 0x29860b884ef14bf) (w 0x26ce33a89b30f09 0x298e13183150c26 0x1eb2532c11f02bd 0x299e3ce86750d36))) (q (q (w 0x29a607980ef0021 0x178a535c603124d 0x193448e45e38ac2 0x192c4714a6d8ca2) (w 0x251a537ca6d11ba 0x27824a3c5bb0b02 0x58c0b080af01e6 0xa4c14c830293c3)) (q (w 0x29ce500879a94e3 0x287a53ac6630ce2 0x26541794a7781de 0x147c4734a798692) (w 0x1e8c3454a7b918a 0x64400186bd14fb 0x2a062bf866294ff 0x1992541c62f0cc9))))) (q (q (q (q (w 0x1eac3c34a858936 0x4cc21b8a50950f 0x1f403f88e7139e 0x2314436851f13b2) (w 0x4cc21b8a529513 0x230c433807f1472 0x145c28d89d7141e 0x11a415849d79512)) (q (w 0x1a643cc86e50cca 0x11a63c287870d46 0x119c15889510cc9 0x119e234861508da) (w 0x29bc234c62d11c9 0x1e1616887fa88db 0x1fd23c3c39f0079 0x18b4469495193ba))) (q (q (w 0x220c32788e293bb 0x19543268890941f 0x1a2c0014a0f941e 0x4940b0468b8d1a) (w 0x1de650087788d1b 0x273a529c62d0c29 0x8541004a898266 0x2a3601581629517)) (q (w 0x8c2547c9d91189 0x21a4545c2331516 0x4cc00881630056 0x146441f81370272) (w 0x5844c289d7151e 0x624119483f93ae 0x2a2e5458985830e 0xd24548c99505e9)))) (q (q (q (w 0x244f04a938622 0x2a5e1668860952b 0x146c40b82cd14c1 0x146c4684a618c5a) (w 0x146c4404a999202 0x146c4814a9b910e 0x211c4f04a9d91a6 0x195454d8a61153f)) (q (w 0x2986346864d1532 0x2a7254cc05b09a1 0x20fe41f89d714c2 0x20fc52bca5714f5) (w 0x12843c28664907f 0x98c17b478588fe 0x1a8635086f494c3 0xc5453dc62d0ce9))) (q (q (w 0x2a7440b84ef1543 0x2a8e52b851b024a 0x2a9627783150ce9 0x2a8a553c0f302c5) (w 0x58437686a30f4e 0x146c16889509547 0x2aa6064815e92a3 0x1b9413189510562)) (q (w 0x42377c6ef0d32 0x2966099895194b2 0x230c02981890dde 0x1bbe28b851b1546) (w 0x1fd4542c2d11509 0x3bc51c4aa39346 0x146c029815f004a 0x11ec54c80109557))))))) (q (q (q (q (q (q (w 0x2aac0b280f301de 0x230452b81891533 0x146c3778a610222 0x57a377c1e50a32) (w 0x146c4604aab8166 0x62454c8aad8a32 0x2a6409c88969533 0x59254cc6ef0a36)) (q (w 0x7dc4354aaf8192 0x20fc3778a991136 0x195444046ef8a2e 0x146428d86ef1182) (w 0x2ab432688d08ddf 0x1bbe3778a998a36 0x2ac60c6855d0a9d 0x1ea434c879b1545))) (q (q (w 0x10dc26584d30ce2 0x195454d85b10b72 0x2ac454e851b0c5a 0x1bbc3048aad0ca2) (w 0xecc4a88a99107e 0x2ac42db851b1076 0x1bbc3048aad0ca2 0x29a40b28a99107e)) (q (w 0x16dc1d9851b1076 0x2a6430486511562 0x1a66556883f0dde 0xbcc377c95d0f4d) (w 0x205c1318315154a 0x44409c8125112e 0x2a6c54e862d0d32 0x2a6428d8aad0caa)))) (q (q (q (w 0x254627786708d33 0x16da34cc69914ad 0x278254cc05700b2 0x27643c2847d0052) (w 0x105c26383b1118a 0x1e2433a861509a6 0x1a8c34d87990f4e 0x98c17986ed0de2)) (q (w 0x240c47c8847107e 0xbd234dca570d32 0x193454746a383ca 0x1a6e34c869b1202) (w 0x1bb634c8655151d 0x4dc4e780f3151d 0x1e1634c8a570266 0x2a3c326862d1201))) (q (q (w 0x1bb444387850d36 0x227440e89cf062a 0x4e40998125026e 0x44452b86991206) (w 0x273c03f886c8d37 0x180c1cc840e8ddb 0x29a40af47858c02 0x1a6c4ecc8470f13)) (q (w 0x1542db4a9b8d32 0x2ac454d8a9d80a6 0x2a6e41f86510c9a 0x119e131862d08cd) (w 0x2a6e34c8a9b151d 0x1a640b2847b151d 0x295c34d84d11536 0xecc5348a8e9547))))) (q (q (q (q (w 0x1a6c54d81651546 0x20fc34c884714ae 0x1a6e166834c8d33 0x1e2241fc5810ccd) (w 0x276c1d9851b1076 0x2a3e2e885b08f13 0x1e244ed83b313b1 0x1a7634e87008f13)) (q (w 0x1bb23c4c78914ad 0x1bb63c480590266 0x29e24ecc62b0cfd 0x1bb44f04a79861e) (w 0x8ba376c9db108e 0x1a743be484783ee 0x1bb63768a568d3b 0x29a40b18a5914ad))) (q (q (w 0x164376851b1076 0x1a0a376c9db0f12 0x19fa3bec62b0612 0x98c53c47898ba2) (w 0x7f403f80109077 0x29a40af81390266 0x6242ec89e100a6 0x194455885b70b5e)) (q (w 0x98c30b49e18c9a 0x295602b8a5494b3 0x29e632786530a9d 0x13424fdc4fd13f5) (w 0x27844ed4a9b93c6 0x1bb652b86ed0d32 0x264e0cf86471325 0x27861a489eb0561)))) (q (q (q (w 0x128625080df08f9 0x132a4c9c99303fd 0x1dfc3b64aa38276 0x1a14150867e8edb) (w 0x85c10d822e954b 0x2ace0e8822e955b 0x8cc0e8802b0381 0x15c11941d1845e)) (q (w 0xa843234ab59516 0x2ade1e686850cfe 0xedc46484c506c2 0x1934376869914ae) (w 0xf2c55b4ab980b2 0x1a644f383b906c2 0x20ba1dcc64d0dda 0xbca34cc011130a))) (q (q (w 0x261451b49e784c6 0x2a7c28d8ab8956f 0x219a1dcc0590772 0x4402d81d10a36) (w 0xee40b280f301de 0x74443686550ca2 0x194432a801100b6 0xee40b280f301de)) (q (w 0x1dae3d5876a953f 0x3cc54f800d156d 0xee61dc816501de 0x2a7e0b2847b09a1) (w 0x2a544e7851b1471 0x295c54f81370266 0x10c426343b98772 0x16e43424a5789fa)))))) (q (q (q (q (q (w 0xee61dc89da952b 0x1a124edc5b90bfd 0x1e8c3944a9f88be 0x109c55bc7090e53) (w 0x1bb44eb4ab986b2 0x15fc2b743b98772 0x230c0998a5a8ddb 0x275e0b1815f00a2)) (q (w 0x19da496c92d10ed 0x27cc3bb4a5b8b76 0x2af62dd85f49577 0xd9a55fc79f0eb9) (w 0x127c29c4ac189ee 0x2b160cf82549587 0x17fc30181dd0b29 0x2b2622d8366958f))) (q (q (w 0x2b2e24f84a306cd 0x11f2566c21b0665 0x13d45604acf9596 0x2b4e247866495a3) (w 0x8ca56ac13702c1 0x1db42d24ad783f2 0x1fae3f5801095b3 0x2b6e464851f11d5)) (q (w 0x1c2256ec51f10d5 0x29f61ac800314fa 0x192256ecadd10cd 0x42324c67b0542) (w 0x147c51c41938326 0x101c1b3467b9086 0x2b86039816095bf 0x2b8e442851f1101)))) (q (q (q (w 0x2b963fa851f0ff1 0x2b9e29e83cf0a71 0x2ba61ad8361095e 0x129c461851d1181) (w 0x236c29088c895d7 0x219c290886895db 0x28e429089a895df 0x9de13b830695e3)) (q (w 0x2bce29d83970a71 0x116c33f4af589f2 0x233429088de95ef 0x1f4c29087d095f3) (w 0x238429088ce95f7 0x235408b881895fb 0x21a428e886a95ff 0x15362ae854c9603))) (q (q (w 0x2182581c0b301ed 0x1e02582c0d30c9e 0x13e434147818ea2 0x2c26341887a960f) (w 0x2c2e26883cb0995 0x1992586c4050a75 0x18b44aac68912aa 0x2c464ab852e961f)) (q (w 0x12e4589c73d0f6d 0xb6c0804b158d12 0x19442a740338066 0xea453e454f8c9a) (w 0x1641db4b178746 0xd2258cc4cb098e 0x27a41a44b1b863e 0x2c7609c830293d3))))) (q (q (q (q (w 0xbbe2d382ef0c2d 0x2c7e2bf862b0cc1 0x29f2590c5bb0b41 0xd9a591c4210832) (w 0x1812592c4ab0952 0x2ca611a8b278afe 0x2cae16c834d0cce 0x199256fc40315bd)) (q (w 0x16ca596c52f067e 0xe5c4b6836707a2 0xa5c15083008b67 0x2ace5598232965f) (w 0x121c3168b2d0ce9 0x12ec4e3852e965b 0x2cce0ef803c9663 0x1d3a59ac5d70b5d))) (q (q (w 0xfec2f847818f02 0x25f41584b378b06 0x2ce6039815a92fb 0x28862998a2107b9) (w 0x1a2234fc69f0e6d 0x1c8c3bf8b3b8f76 0x203a59fc3e3167b 0x174443d4b4189b6)) (q (w 0xfc42f84b4390ee 0x2d1e1f58532968b 0x2d263ab85490add 0x13941848155101d) (w 0x1cda0aac6710ce6 0x1a223dec6890f7a 0x13bc5884b4b8f6e 0x262410c81fc969b)))) (q (q (q (w 0x21ec196880e969f 0x2c245a8c4d909b6 0x3240844b0989b2 0x13645884b538fda) (w 0x2c262698b0896ab 0x1ede3d487ab0f6d 0x2d663388b578d12 0x1fb2389c71306b1)) (q (w 0xfc45a14b5b8212 0x2d0e297853309b2 0x1d7a5aec5410b6d 0x16042b7868913ee) (w 0x3ac3f6475f90ee 0x2d7610c8b5c93ef 0x199a5afc3e50a6d 0x21dc2c0856f12b6))) (q (q (w 0x25bc2b7495b90e6 0x1ebe3a887ae92df 0x1364296899f0ce1 0x2d86315863b10f6) (w 0x188c2db8053169d 0x1ecc4a9852c969f 0x16041f8896e92a7 0x2d8e3a8873692df)) (q (w 0x1ede34487b70ced 0x58c39a80c908e5 0x1a245b2c7b90f3e 0x7ec4c44b678a3e) (w 0xea406b8b2296d3 0x11cc23783e707d6 0x1c9439b83e107c6 0x2d9c4bd806d0ea2)))))))) (q (q (q (q (q (q (q (w 0x2d9e437882d10ca 0x2db628f8b6b86de 0x21a4522864f10c2 0x2dc61f2853c96df) (w 0x1d6c3da87770be2 0x1d6e23f85810ade 0x2dce22d845f0a71 0xbe413d800b03f9)) (q (w 0x17944e98683052a 0x2dd631485b70432 0x2dd42a08a9712b5 0x256e1b08871105e) (w 0x2da40fe8a9902c1 0x2d3e31485b7169e 0x2c5c29e83e507b9 0x15bc3f685850952))) (q (q (w 0x1d7406a80d301ae 0x1c9439b879f08e6 0x25ec34487510f72 0x1104437882d10ca) (w 0x2da62a0851f06de 0x2dcc4ad85d5169e 0x21a45b7886d06de 0x21cc43588670c9a)) (q (w 0x2dde417864f10c2 0x21dc5ba85410eb5 0xd842dc8871105e 0x2dd635087be8eb7) (w 0x2d3a17bc68905ee 0x19642b74b4f905e 0x1e7c3d3875d0ce2 0x1a243d987b90f6a)))) (q (q (q (w 0x1d6c2ea8b4f0a82 0x134c282845f10f6 0x193c5bb847f0a72 0x21a41b78b6f10da) (w 0x21ac433851f0c9a 0x20bc54d88730b72 0x43c0ed81a48eb7 0x15fc3f685d50c0a)) (q (w 0x198454288770586 0x1eac3cd894d0cca 0x13641f286710f52 0x16e4438882f16c2) (w 0x118c22d863f0c56 0x5520edc63b10f6 0x2a6402787250f5e 0x219c1da836f07ba))) (q (q (w 0x76c436853707ca 0xe8443983610b72 0x21a432788610b52 0x18ac3268b0110d6) (w 0x21ec22f846308b6 0x14e4436404f8c76 0x13c31fca4502ab 0x13e326845b08be)) (q (w 0x2d4392c0b102bd 0x5823cdc82f0022 0x1e6c54c87a980aa 0x1d6c2d4804f0c52) (w 0x1bae38386ea809f 0x1e6e06982d112f9 0x14e23d7c315101d 0x20bc4f14a9b93a6))))) (q (q (q (q (w 0x218c18a87b693c7 0x117c40786291312 0x18fa5a7c4d309fe 0x278c265463f88fe) (w 0x18a25a7caef169e 0x13f431d84cb016a 0xecc0088b4f10f6 0x1d6c2d4864d009e)) (q (w 0x2c42027c5b9105e 0xdbc4b7475b82ee 0x25be436887710ce 0x76a5a7c31505e5) (w 0x554580886b148a 0x1934327886110e6 0x203a0edc45f08b6 0x1ed409287a712a2))) (q (q (w 0x21ec2dc86890f66 0x76c2658aef02aa 0x18ac22d863b08be 0x1e0429641db8c9a) (w 0x3840af47818be2 0x21cc5b6886692a3 0x21a4522864f10c2 0x2d86435886d0c9a)) (q (w 0x21cc4ad836f10cd 0x19340ed88690c9e 0x2aa44be495b96c2 0x16dc12b82fd152e) (w 0x2da432788610c52 0x1934434864f10c2 0x7f45b485b696db 0x256c2ea886716da)))) (q (q (q (w 0x21840028873105e 0x13c0ed88690c9e 0x2d843268b0110d6 0x58c010810692b7) (w 0x1fb429c846101c2 0x21a44ad847f091e 0xed45b0864d009e 0x256e027800506c2)) (q (w 0x21c44b78b5d0bc9 0x7f24b7c8730b72 0xbf631185b705fa 0xc2418a830110c5) (w 0xbf431485ab0f6e 0x203c1dc896f0baa 0x134c27f84f510f6 0x20bc26884c714ae))) (q (q (w 0x21a400283610b72 0x256c02781db0c9a 0xbf623f8538809f 0x1c8c1f1806d1491) (w 0x1a243f687bb0efe 0x21a4430882f0f36 0x2bbc12b836f09ff 0xe842d4862910ce)) (q (w 0x21a40ed895b009e 0x192c439864f0c9a 0x76e23f8536809f 0x136452283f10f01) (w 0x16ac29d886c8b57 0x2c0443588670b02 0x16e4439864d098e 0x21dc1e883d5079a)))))) (q (q (q (q (q (w 0xd9c2eb887b0ba6 0x13e3258871009e 0xdbc2f88abb08dd 0x54440745ab87e2) (w 0x12ec18481110286 0x1e9c39f8b430cee 0x1cd43da879f0e92 0x219c1b7846f0e62)) (q (w 0xf541e885368287 0x1e064b886888c47 0xd643aa87a30e11 0x15bc1f686330a92) (w 0x1e643b085f1129a 0x1cdc3da87510eee 0xdbc2c0846f0e62 0x1c443a387928e13))) (q (q (w 0xfdc14683590c72 0x2cdc2f886610cce 0x1cde2c087770f32 0x17c24adc5810add) (w 0x11bc1f487350ef6 0x1c262c0836f0e12 0x1c22386c70d06b1 0x21ec4338aef0c7e)) (q (w 0x20b443285d707aa 0x21cc2dc859910de 0x219a31fc87710d2 0x21a42dc8a450b56) (w 0x55443988770b02 0x10c422884531602 0x1824438863f06ce 0x1934325804f082e)))) (q (q (q (w 0x291426c81428b57 0x55443488730b72 0x1144229886b1602 0x21ec1b3843108ae) (w 0x19342d585d10ba6 0x21c402784170c96 0x2c5c06a8474809f 0x13dc26341439646)) (q (w 0x1d1c5a441558762 0xc59186930b06 0x11cc1d48421002e 0x1cc449783e108de) (w 0x1d443da87610e3e 0x1464296874f0e92 0x2d922c1c3f106de 0x1dfc39183e100da))) (q (q (w 0x14ea2d5c36f0f76 0x27fc296463f87ca 0x1c441ac470988e6 0x15bc3a3836d0e23) (w 0x173610885cc86db 0x423bdc9530d11 0x29a40b1811f00ee 0x269440787c90242)) (q (w 0x1194417817102f2 0x108420c8b16905f 0xf7423785850036 0x1c7c398856f0aea) (w 0x1d243a887b50ec2 0xdbc29687090e9e 0x1c2655b83588843 0x1d443a047318856))))) (q (q (q (q (w 0x1d3e09e84d08e83 0x21da3b0cb750d11 0x1d7c439495392d2 0x254e4a988728ebf) (w 0x16c42d7805b0769 0x1d863b082f292df 0x25c654b82d913ed 0x2842c283e70e61)) (q (w 0x11cc237856f07ba 0x1dfc39a875d0e46 0xdbc3dc87bb0f3e 0x27de282867e8e63) (w 0x19fc43d49ff8c76 0x29a626984d91493 0x21bc41688650842 0x255e4ab85308843))) (q (q (w 0x12c44b785410ebd 0x21cc433836f06c2 0x79412b82f0956f 0x1c1c2d886290dea) (w 0x1a243af87bf0a82 0x4e44078863062a 0x21ac27a84cb024a 0x13c4fb887b156e)) (q (w 0x1934434886706de 0xe8c0a146f590e6 0xf742c281ab0752 0x1d74391856f0aea) (w 0x1eec3cf877f0e6a 0x25bc2a086890f72 0x21bc41688650962 0x11041b0864f10c2)))) (q (q (q (w 0x1934434886706de 0xe8459e83dc8287 0x50c43584f5098e 0xdbc37a8ac707ca) (w 0x21a4439887110ce 0x12ea0a1c04f0c9a 0x14f237ac6891626 0x1082391c53b08b2)) (q (w 0x25bc1f887358a82 0x13c43b84b110ce 0x29141b0886910e6 0x1d76326814310da) (w 0x12c4433873512dd 0x21c43ae8ac707ca 0xd844348873009e 0x19340a1886d148a))) (q (q (w 0x1d761b7875e8e6b 0x1ee6439864d10d2 0x18a41d0825709fd 0x1ee42a084ff8b5e) (w 0x21cc326886906de 0x21ac02788670c9e 0x134c29647b98e6a 0x1ed41d08749098e)) (q (w 0x150434487b30e62 0x1104304886f10ca 0x19344348a4510d6 0xdbc435864f09fe) (w 0x219c439864d10d2 0x1cd43dc8ac707ca 0x13c438814310da 0xbf41e7853c8287))))))) (q (q (q (q (q (q (w 0xfb450344ff88fe 0x15243aa85ab0f46 0x1a244a9875f0c66 0xdbc437882d10ca) (w 0x19fa2d5c87710e6 0x13fc2d5473193a6 0x1cd643383bb0b32 0x21ec39a8adf158d)) (q (w 0x21a402786090e62 0x21c40a183670c9a 0x29a42c188668e6b 0x1664437882d10ca) (w 0x21cc43b83bb10d2 0x15043ae88668b07 0x160c43583b10b5e 0x21aa2c1c86910e6))) (q (q (w 0x16bc26385410842 0xf941e483cf10ce 0x21b45228583158e 0x21c40a183670e6a) (w 0x21a4439804f0c12 0xdbc1ee41438c9a 0xd9c27f89688843 0x21cc438887716e6)) (q (w 0x193457781430c56 0x2b1c5b98ade89ff 0x2bbc0a1887109fe 0x24ba27fc04f0c9a) (w 0x1e7c390886706de 0xe84315894d0f3a 0x203c277852c8b07 0x1c7c3da81250e92)))) (q (q (q (w 0xed41b784cb07ba 0x117c43d83a110ce 0xf941e483670c76 0x29142c18877158e) (w 0x16bc02d84ff10da 0x21c40a186190b62 0x2bbc4348873009e 0x58a0a1c64b0c9a)) (q (w 0x160e0af84ff80a2 0x153230cc2d913d1 0x62c13f454d831a 0x6f60c381bc84ff) (w 0x191a321c5630c85 0x6342a846478ac6 0x9f60c5827c8aa3 0x8020fec18903f9))) (q (q (w 0x6240ff42018312 0x7060c381c083ff 0x9ea322c5630c89 0x15842f0427b8316) (w 0x165e2af85968bc3 0x16522f2c5610bc9 0x63453c45958abe 0x192622f86488e3f)) (q (w 0x7b22a7c18d0a9d 0x155c2c641ed8302 0x18e62ad86388b1b 0xeba1bcc34f06f1) (w 0x60c13443af86a2 0x6b60bf81ac84d3 0x172a2e7c5590b9d 0xd4c21545cb8ab2))))) (q (q (q (q (w 0x109e1a984268857 0x7aa214c3530851 0x5fc0d741eb8302 0xdde1a78376835f) (w 0x15122a3c1850a8d 0x6142a44545830a 0x1c8603e8ad68a93 0x9aa0e8c98503a1)) (q (w 0xd4458b426b8306 0x1e7628d8a208e6b 0x2c8a3d9c51716a9 0x145c59847b586a6) (w 0x1ee60c489928a2f 0xa349c6930005 0x1a3c00146958d2a 0xe34880028d1f))) (q (q (w 0x642348c6bd0321 0x1b040c846bd8d7e 0x1b0636181908d7f 0xa420c8c6c50321) (w 0x1c2c1ac42918dc2 0xd6638783588d87 0x1a221c7c71b071d 0x1eac14846898f7e)) (q (w 0x1abe3cf86ae8523 0x1a921c7c79f071d 0x1d4435b46a58efe 0x1a9e38386a68d6f) (w 0x1ae2358c7070d61 0x1e8c3aa46b98e0e 0x1b863d187148d8b 0x1b22355c7a30d55)))) (q (q (q (w 0x1e8c36946c98f46 0x1c1e3d2872a8da7 0x1af2347c7a50d1d 0x1e9436146bd8f4a) (w 0xe3cb80028d87 0x1c3235fc7970d7d 0x1dd4366470b8f2e 0x1b5e3ba86d68d9b)) (q (w 0xd62360c7750d81 0x1d1c35d43598eea 0x1c363a387188d77 0x1c42349c7470d25) (w 0x1be4368470f8e8e 0x1b7e37c86de8da3 0x4234ac6f90d29 0x65c0084187830e))) (q (q (w 0x6360c68010832f 0x420bec17d0021 0x62c00841898312 0x6560ca80108317) (w 0x4237cc8370021 0x216c0084711909e 0x1c6642b80108e2b 0x4238dc80d0021)) (q (w 0x1f1c008472b90a6 0x2600481a48023 0x692006c00d0349 0xd542a3400f801e) (w 0x15161aa8544834b 0x6922a3c3550a91 0x15542a241a58aaa 0x151e2aa85468a8b)))))) (q (q (q (q (q (w 0x19222a4c55d0aa1 0x114429c45518ac6 0x21c41b384530c93 0x120438747478286) (w 0xbf42d547518916 0x219c1e483cb158e 0x21a42d7887b15de 0x186c32686210e62)) (q (w 0x182443887470776 0x192c0a1804f0b32 0x10861d384208287 0x16e42dd873110f5) (w 0x21d443885810be2 0x108443345ab8286 0x45c5a7474787ca 0x19cc19e86628eab))) (q (q (w 0x290c50087990be6 0x1dd659d8b4b129e 0x1dfe00680090315 0xf9420185ab10ed) (w 0x1e5e18783488b57 0x2d2a3cfc7470a75 0xe9c58a47a38e7a 0x1eae1c389608f4b)) (q (w 0x25823ddc5db158d 0x3da3dfc5850b0e 0x1ebc33a47c7804a 0x20364a786fa8f5f) (w 0x20de33a89410975 0x253c5a587a70e7a 0x214e3c085f4909f 0x12fc42bc2ed0b49)))) (q (q (q (w 0x1e9c39e876b0ce6 0x17d242dc94f1696 0x27d423849418d3a 0x1d1c43a49858cca) (w 0x2c0443588690286 0x2cec4dd87230c9a 0x2c04438836710e6 0x50c58c47478c9a)) (q (w 0x21c41b384f50862 0x1043da47478e8e 0x12f425c81ab07da 0x1d042b985f107c6) (w 0x25ec55f87771376 0xdbc354894f1676 0x219c2dd8581074e 0xf3c563887b10ee))) (q (q (w 0x21c426983d513a6 0x2184439882d10de 0x1d1c1dd88690c9e 0x21d4435864d1602) (w 0x26ec3cf43bb8286 0x21a443983bb1676 0x21d4435864d1602 0x1e042d541438286)) (q (w 0xf242638aef0c36 0x13dc29d84f70c9a 0x50e43987470286 0x1b41ddc11102c1) (w 0x26ec3a083df097a 0x16ae1d38b3b12f6 0x17fc302821f0bc5 0x2c843b68b3a8c37))))) (q (q (q (q (w 0x17823a3c87510ee 0x264e341879f8446 0x48c18149f793ee 0x29e618e86969443) (w 0x2ade1b8836b14f9 0x12f425f84e10f69 0x1b403781610222 0xf7c3e4837106d6)) (q (w 0x14ec1f2840d07ba 0x17c2037c82d10de 0xa7c06247818f02 0x57c0a781530152) (w 0x2b5e34a87589577 0x7fa580c50b1619 0x25041a54b0d80a6 0x2c4e406834c9283))) (q (q (w 0x9aa58ac6fb0695 0x25143334b178396 0x17fc11a857f069a 0x2451b4b238c06) (w 0x2552598c00d001e 0x1b40b14b3785a2 0x21dc2dd87b6967b 0x16ec42947b790ea)) (q (w 0xc44097886290a7 0x2d0e58d8349101e 0x2d260b48125101d 0x132a5a1c2d91686) (w 0x2d560888b4f882e 0x50a5aec3c9098d 0xdcc1f041438c96 0x12f4212873496c3)))) (q (q (q (w 0x19d25b2c51f0976 0x2db65188b6996ae 0x141c26988670a3e 0x21e431684f510d6) (w 0xd9c282887b0286 0x272c25d4b6f90e2 0x2616069898496e7 0xc14180813104f9)) (q (w 0x2dde406834896eb 0xc5408b8b730ce9 0x18442cd867096e7 0x12ea2cdca010972) (w 0x2de633a87550c1e 0x213c54382570c29 0x1154341484f9696 0xc7c4e1867496f7))) (q (q (w 0x270e0b6862d09ca 0x2d6a5bec2190bc9 0x25c6161897105b2 0x17c25adcb6f0a71) (w 0x9c0c34b7f8b72 0x2e0e16c8b0e9703 0x2e161ef8041097d 0x34434887350d16)) (q (w 0x8fc2c48867019a 0xd1c2f884710472 0x1cf44df8b630c62 0x25ec4aa86fb0eee) (w 0x2194437894f1696 0xb641f2841f105a 0x26161688984819b 0x254c5c3c65310c1))))))))) (q (q (q (q (q (q (q (q (w 0x16e40664b89930a 0x21ec341867f0612 0x11043918b890c5a 0x116c23f887716de) (w 0x21a420f84a90fda 0x21c41b38b5b093e 0x1992066c14310f2 0xdac39a4a6794ce)) (q (w 0x1a543b34b8986e2 0x1a0c1848b768ecf 0x1f240b98b0f10f6 0x1fb416c8723081a) (w 0x2d6c23f84a908b6 0x21e45b7887106ce 0x25ba066c0cd0286 0x19444394b8b8ba2))) (q (q (w 0x1af43b2858c971b 0x2b5e56b8544971f 0x2d0a5c8c07702c5 0x2cdc5c34b43901a) (w 0x2dda5c9c62d12a6 0x21ec58383091692 0x2d0e26582d91686 0x194c43082630f35)) (q (w 0xf74431836f10e6 0xf944bd89bf0272 0xe8426588670a76 0x21a45a4c7ed098e) (w 0x2d6c24f84510952 0x21c41b380cd10d6 0x3360a1887916de 0x128625080e9146d)))) (q (q (q (w 0x2bba5adc0f102c5 0xd9c0668539093e 0x2dca066cb6f10e2 0x171c4b04b6f89ca) (w 0x4445544b738b92 0xb6418889e896ef 0x264e4c9867e972b 0x7f25cbc3a1098d)) (q (w 0x17543004b9985f6 0x2e76188893c9737 0x2de6272811716f1 0x1a761a6869d0bed) (w 0x2926315862d1491 0x1a125cfcae70199 0xa843234ba18542 0x44412b83029747))) (q (q (w 0x57c081814e974b 0x19842bf85fe8207 0x1fb239fc73f1286 0x259c3304b939726) (w 0x18b42e985ff0afe 0x11c41548614974f 0x2c3c43089f10b3a 0x18b44a986530d52)) (q (w 0xe9c39f84b89753 0x14ec43a84d307aa 0x107c5d48403174e 0x50c43c862d019a) (w 0x1fb459b88608e7f 0x1cfc43484a50caa 0x50c43c862d08fe 0x12945c187ec8e7f))))) (q (q (q (q (w 0x1cfe39f8866966f 0x2e0e33f8ba30d09 0x21ec284853b07a2 0x3341b081430e7e) (w 0x1e7a39fcb9f10d6 0x134c5348683009e 0x2e8e43883670c76 0x64361871706f1)) (q (w 0x198449783df0b12 0x1aa44bd8943137e 0x1b41ef4ba987e2 0x8d449683a7012e) (w 0x175c1e885f510ea 0x14b453485b907ae 0x253c4df89b50eee 0xf5e43b83f112f6))) (q (q (w 0x173a496c3cb0b5d 0x2eae2d385a10416 0x10a2598c8711661 0x2d443424bad8e12) (w 0x2dac4344baf89a6 0x192c326886110e6 0x2ec643c8b6b8c9e 0x1a525d9c86b10ce)) (q (w 0x12fc0238bb5813e 0x1a525dbc3a70b4a 0x1c4a5c2c735170a 0xdac1b884d7176e) (w 0x1dac23784710972 0x1aa45a589f10e7a 0xd9c43a8441074e 0x21c42dc85db0ba2)))) (q (q (q (w 0x2ee6416886510de 0xb0c16c8b5308e1 0x118c354895513e2 0x134c5348b831492) (w 0x219c20f8bb90c12 0x641bc4b5390da 0xfc41ef892f06f3 0xc2410282f49777)) (q (w 0x2c24341819110c6 0x20b4437862b0c62 0x12d43084bbd89a6 0xe9c25b8545177a) (w 0x1c3c38b87571776 0x16042c585890d86 0x219443785f10bea 0x1a841f884d509ae))) (q (q (w 0x26fc354859d0d12 0x2ef64a7877712f6 0x2924231897112a9 0x16e45dfca691706) (w 0x134c2328609177a 0x134c3048bbe9783 0x1dee1f8877a977f 0x19845e1c1cf0b19)) (q (w 0x182c5e3c955178b 0x2f2635489430a86 0x1c2c3b2876f1756 0xe9c3d2841d0d86) (w 0x2e125d5cb4b0ed6 0x1c4c329886101aa 0xdbc1b5837110e6 0x21a420f846f08e2)))))) (q (q (q (q (q (w 0x219443783f11782 0x27c426a84d7105a 0x26fc5a5873d0d52 0x150c2d04b8592f6) (w 0x16e42e88875074e 0x19445df88731783 0x2e1443b8b5310d2 0x219c4368b4b0ed6)) (q (w 0x15fc54b866696a7 0x174456385ff0ca6 0xfac1f38bab10ea 0x250c4da852d07ca) (w 0x21bc43886a912f6 0x1dec43b887b10ca 0x21b45d98b53170b 0x2d4e43d886b10ce))) (q (q (w 0x118c18489710691 0x134c5348b830d0a 0xf742a183789767 0x21d41d385a107be) (w 0x16e45de88770ba2 0x1c143b589bf1766 0x18243448b4b12f6 0x149c29286c30e2e)) (q (w 0x2914432886f09ae 0x2efe2488487092e 0x1446287851106cd 0x2f2e088806d02b9) (w 0xc244b882a30d01 0x93c598834b069a 0x180c3e4823504a2 0x25c629883e507e6)))) (q (q (q (w 0xfc45e6c82f0a61 0x1b45b08b64979f 0x14ac4d289a10222 0x2f3c43b8bc112e2) (w 0x26fc4da865110e6 0x25ec382873d0ed6 0x20b443786891696 0x1244243849710ce)) (q (w 0x219c5df849b0fda 0x29125b0ca4510d6 0x2d845b2c8790c9a 0x159c2f84b6190f6) (w 0x1ddc2d08bbb125e 0x25ec4a7876b137e 0x1c143934bd19696 0x21b45b08b528e4f))) (q (q (w 0x21b423f877a96a7 0x1a5c3b94b6190ee 0x151452c88628ee7 0x2edc3ab8b0910c2) (w 0x1c3c389845b0ca6 0x1624256837110e6 0x107c23784710b02 0x21bc5de85f108ca)) (q (w 0xfc423f882d10ca 0x2d8c43684d509ae 0x1aa42ce897b0e82 0x2cec5218b4b0ed6) (w 0x2e0a584c86710ee 0x2c242dc8a6908b6 0x2c26269886d0c12 0xf5c39b862b1751))))) (q (q (q (q (w 0x21ec432886f129e 0x13c43a83a710ee 0xf5e43c84650b72 0x21d417a81e50a95) (w 0x2ea435083a7096e 0x135c432886f0d12 0xc244a9856509aa 0x29a434288630c56)) (q (w 0x12b423283d7175e 0x2c2443c8ba306c2 0x2d8426984d709aa 0x21ec433886d10ee) (w 0x11fc5c243d788fe 0x203c1978680896f 0x2cc433081710c56 0x17fc128824f0afe))) (q (q (w 0xf941f987c90c06 0x2c444da89430a5a 0x152e43d897b0d52 0x21b239bc45915ed) (w 0xdc45b344b7896e 0x193434a886110d2 0xfac1f387130c9e 0x169429680a5008e)) (q (w 0x1cf43b589b5097a 0x21bc5a5897b0f4a 0x11041d3882d10ca 0x13c2ed887506ce) (w 0x13e23f88710b72 0x296128824f1661 0x13c39b864d0959 0x219c43684b710f2)))) (q (q (q (w 0x21ac5a983d710f6 0x93e5e08b8c809f 0x93c434841f1771 0x2e0a25bcb4b0ed6) (w 0x182425b8a698e6e 0x2dac43344b788fe 0x2bde43c847f10d6 0x2bda54bc655152d)) (q (w 0xf5c02784d3096e 0x21ac433886d16a6 0x1c5c1bc404f90f6 0x149436183df07ba) (w 0xf9c5d543d7892e 0xd2225bc52d07d6 0xf945634af782ee 0x17dc0e586629613))) (q (q (w 0x16042a24b538b16 0xa1414486130cc6 0x1c3c3ab8b530322 0x19c433a85c90b8e) (w 0x280452184970922 0x2cec3bd859d1286 0xfc431686a91696 0x2d9e2dd867096c3)) (q (w 0x280426c862d16c2 0x20bc3f64b619696 0x107c25a83d696d7 0x18c416a861112aa) (w 0x1c3c3ab81910a8a 0x16042c585890472 0x26fc1f885f10bea 0x290c354859d12f6))))))) (q (q (q (q (q (q (w 0x2e1626a84d71676 0x2d842588523009d 0x2e8e4378865105a 0x1fb44bd89b5179d) (w 0x2ea63bd8a450936 0x20b45b08bbf10f5 0x11fc5d4886f10ca 0x2e0c2dc8b849757)) (q (w 0x134c5d1835d0c12 0x20b45b0887b1752 0x6425b0c86f10ca 0x17dc3188b85838a) (w 0x16042a1894d0ae2 0xfc45e88bbb0b7e 0x290c3548943157e 0x1045da4baf9676))) (q (q (w 0x2ebc20f8471097e 0xe9c49783df0032 0x1c4c38b8bab16c2 0x135c26a86c30e1e) (w 0x1d045d183811752 0xfc44bd89bf16c6 0x66416886510de 0x126c3f6882f1489)) (q (w 0x24be2e88970905f 0x19c433a82130b95 0x24bc43d862d12e3 0x14c41f3870b0ede) (w 0x21dc432886f105e 0x2d2c50086890e0a 0x124424b8a4508fe 0x1dbc2e5482f90ea)))) (q (q (q (w 0x12f408889a48b97 0x126c3f6882f074e 0x26d43a08019090e 0x17442a5476f92f6) (w 0x15fc4ed454b90f6 0x152c31686610ce2 0x2d2c50086a91286 0x25ec4da852d07ca)) (q (w 0x73c2e181908a97 0x198433886750512 0x10743168b0f0e1e 0x152c43a87a5096e) (w 0x1dbc29683eb07ce 0x2d2c4da89431402 0x2194437897b0d52 0x107600c8877105a))) (q (q (w 0xf5a25bc17716d5 0x17445e08875074e 0x135426b886510de 0xf5e24384d910f6) (w 0x11fc26c8bb310f5 0x1dac1eb8527148a 0x1a245a589bf0e0a 0x21dc20e860912f6)) (q (w 0x93c43d43d78032 0x13c1ae8b82849f 0x93c43d8523009f 0x21d2127c6090962) (w 0x21942dc85d1176e 0xdac389804f105a 0x107c238846f06e2 0x1d043b5824f10d2))))) (q (q (q (q (w 0x21bc4bd8b4b16c6 0x1824258852310ca 0x21ec26a84d709a6 0x6443b841d09b2) (w 0x193443c401987ae 0xe4c1c885fe809f 0xf5e00c8b64849f 0x107630183990c01)) (q (w 0xde61ef837907b9 0xf8a2a5c31d0321 0x1dbe1b88473002e 0x1984333828d0c71) (w 0x24be3258872905f 0x192c43c49a590f2 0x17442d2887493b7 0x645d84b618b72))) (q (q (w 0x176c58c401987ae 0xaac0d643d78ba2 0x15cc33381c9002a 0xfac2c2838f07c2) (w 0x219443786cd06b2 0x152a00ac943157e 0x73c2c282890e1e 0x18b458786610ce6)) (q (w 0x13ac00a872d0856 0x21bc2dc83d710f6 0x134c435882d10ca 0x26fc5a58a011286) (w 0x284222841712f6 0x1aa44f8846f08e6 0xefc1ee41c986de 0x29420742ab8782)))) (q (q (q (w 0xd741b085ff0c02 0xa84330857f1706 0x296342867f0c56 0x1f2402280710d29) (w 0xf9420583e107ba 0x1c641688650bfe 0xe3e2b288711611 0xf7402280170d29)) (q (w 0x1c41c7401787c2 0x11cc23780a1002e 0x20b4434836f148a 0x15fc2c2871310ca) (w 0x29443d862d0cc2 0x54396842b0c12 0x111405081c90556 0x250c4df846f08e6))) (q (q (w 0xdbc354897b13e2 0x64291886510de 0x56522886909a6 0xa0418d82d70321) (w 0x944598834b069a 0x1c6416886f046a 0x814178860d0b45 0x218c1a582d70486)) (q (w 0x18ac3418309064e 0x164433086671662 0x13cc03886050afe 0x1c2c38786db0e86) (w 0x134c432886f0d86 0x1c633487c90bce 0x11c40e4c2a9170d 0x111454182518c2a)))))) (q (q (q (q (q (w 0x2694038838f8c5e 0x21cc2ee85d110ea 0x27c434486a10e0a 0x1dac35489430b3a) (w 0x1c61f285b91696 0x11bc23980a10855 0x18b45e28b0e87af 0x139c3618765134a)) (q (w 0xfcc294807110f6 0x219443783eb07ce 0x179c52288690032 0x1c63548943002a) (w 0x5a2a5c0d5170d 0xdac23784730846 0x13cc3a187450e16 0x21bc4d2838f0d9b))) (q (q (w 0x27c4439882d10ca 0x26fc35489430b3a 0x26d429981710cd2 0x1d9c5e4438f92f6) (w 0x4940ae44238846 0x108c23880c90e8b 0x16840368043134a 0xefc1ef876f16c2)) (q (w 0x5c4407838f06ae 0x20b443285d110ea 0x1aa44f885e710d6 0x16e44df8b4b0ed6) (w 0xd5e4bd89b50a66 0x28421580170e5d 0x19ca00bc46f08e6 0x26943168b0f067e)))) (q (q (q (w 0x1c4299835710f6 0x5452288690032 0x25ec4da8b4b1402 0x250c5e340718b72) (w 0x1b43a243578d52 0x1d941ab438f8192 0xe3c1f043578d86 0xd5c1f5836b08e6)) (q (w 0x13bc275862d101e 0x269430480a510f6 0x21ac291886510de 0x291443484d30032) (w 0x250c4f880150bce 0x1c44bd89bf0d52 0x21ec32580a486af 0x250c038835709ce))) (q (q (w 0x291426985230d52 0xf5a00ac01510e6 0x49426540718e12 0x19845e1866486af) (w 0x19ca1ebc6c30eca 0x6442e485f5041a 0x1d5c2a286130506 0x2d4c33085890e1e)) (q (w 0x250c2ce862d161e 0x290c5a58a010d52 0x19ac33044239676 0x108c4ed47458be2) (w 0x20b4432886f0b32 0xd0c587442390e6 0x6444c781ea8ecb 0x1d1c2d183ab040a))))) (q (q (q (q (w 0x16ec2fa8765034a 0x20b4437842310ea 0x290c5a58a010ed6 0x16043ab88771676) (w 0x1624385870f0daa 0x13ac27387450b16 0x1aa44a1886510de 0x26d42998b3b1486)) (q (w 0x108e43b83f112f6 0xf1c3a2c3430be9 0x21bc0b886cd0e8f 0x1d961f8882d10ca) (w 0x219443781710d99 0xac45c346cd905a 0xf7c1c784710c1e 0x1b3427683bf101e))) (q (q (w 0x1bac435876512aa 0x26fc35489f10d12 0x26d42998b3b1486 0x21dc4ed83f112f6) (w 0x21a452280150846 0x1d0c27944238032 0x5c43a384f38e16 0x108e21188728d9b)) (q (w 0x1d7c237860b002d 0x108c2b2836f129a 0x21a400c882d10ca 0x250c4f883f1148a) (w 0x21dc4bd89bf0d52 0x72430a4423802a 0x254c4aa89db0393 0x108c222844f08e2)))) (q (q (q (w 0x5435489f10b3a 0x109a00ac869148a 0x108e3098611014e 0x109e2e983b10b5d) (w 0xd2a305c6510029 0x64418e86730422 0x20b4437852905aa 0xf7402283ae863b)) (q (w 0x159c2a1804587c2 0x1c74394831d0846 0x1614385870f140e 0x2c3c31686610b0e) (w 0x1a24382886510de 0x280435489430b3a 0x13ac4bd89bf1696 0x10d41ab431d89ce))) (q (q (w 0xd5e277880f09a6 0x1194305831d10e5 0x21ac00a835710f2 0xd4017431d8032) (w 0x278c079807706f6 0xf643e48575034e 0x13cc0b8853307e6 0x18bc1d083a5099a)) (q (w 0x21cc2a186110b42 0x10b41b383810ca2 0x176c43a8b19082e 0x21c405285b90ba2) (w 0x134c291886510de 0x250c2ce8abf002a 0x26d45a5876b0d52 0x21ac18e887b12f6)))))))) (q (q (q (q (q (q (q (w 0x1b3201ac6090032 0x21bc4aa86610b12 0x290c354894310ca 0x25ec4da85331676) (w 0x1604386837886af 0x13cc1df82390322 0x17d42c5858902e2 0x18c452485b90be2)) (q (w 0x20b4432886f06ae 0x2cec52189bf09a6 0x25ec4da83f10a66 0x2e0c2dc874486af) (w 0x14cc1ab84411506 0x182401a887707e2 0x250c00a846509a6 0x290c4bd89b50d52))) (q (q (w 0x6418e887b1676 0x198a01ac015009e 0x150c0228567152e 0x1c2c38e8525171a) (w 0x125c248886510de 0x26fc211862d09d6 0x1aa44bd859d1286 0x13ac3168a070e52)) (q (w 0x125c232886510de 0x2e3400a40458922 0x17dc1e385cc809f 0x132a18ec5810be2) (w 0x115410b83b31732 0x2e0c34285af0b62 0xc7443b85d10f12 0x134c432886f0b32)))) (q (q (q (w 0xd5e2b28ab110f6 0x197434183090691 0x281c39484230c56 0xde62a1886510de) (w 0xebe1e383bf0b41 0x1a24382846506f1 0xebc43a86a90b3a 0x13c1ab88750a86)) (q (w 0x2d2c59d876b1486 0x134c304804510f6 0x125c00c886b002a 0xd429285270922) (w 0x5600a864d10f2 0x1a0c0f4832d10c5 0xf5c389862b0d2a 0xd6416886510de))) (q (q (w 0xd431781c91505 0xf6443985a50a96 0x11bc238836f06e2 0x5c458c880f082e) (w 0x16e42e885db10ea 0xf9c596887b014a 0x28044da852d07d6 0x27c42ce89430ed6)) (q (w 0x1aa45a5897b1622 0x21a400c886b0a46 0x182400a877b10ee 0x140c0b8880e806b) (w 0x26d4596887b008b 0x25ec58889431402 0x21ac01a86a91696 0xd600a88690032))))) (q (q (q (q (w 0xcfc33a404f934a 0x2965a58a0112aa 0xdbc052863300e1 0x64432886f009e) (w 0x27c4588803510d2 0x14b41f383eb0d52 0x13e00a897b136a 0x203c1c78b9707c5)) (q (w 0x11bc239841702e2 0x27c458889a506de 0x1144bd89bf0d52 0xd4588804f10f6) (w 0x5400c886b10d2 0x5425b8b10806b 0x267c2974035806a 0xd244db852e808b))) (q (q (w 0x1c3c3b88970809f 0x1c41f38bcc80e3 0x125c432886f0b32 0x179c24d87ed0922) (w 0x1c2421140718c5a 0x1c443a85430b82 0x167450089b50ce2 0x21cc3548b4b12f6)) (q (w 0x21bc43c862d0ca2 0x1244243849710ca 0x6452280150c9a 0x85c0fe4071806a) (w 0x296265868505f6 0x27ec12784a108f9 0x2e0a052c871014a 0xecc052842d0982)))) (q (q (q (w 0x2ac42d785b10762 0x1682052c5d10ca2 0x72634883a50b8a 0x169c2e2804303d5) (w 0xf9c1d283df0b42 0x98c39686d706b2 0x219443786130846 0x7260e48a0683fb)) (q (w 0x28dc132803f0d15 0x32406f80e912fa 0x2e0a127c82d10ca 0x168418385b90986) (w 0x218c01f83ab0f72 0x95c13282630d16 0x11f420b842d0c2e 0xdcc0d481c9049e))) (q (q (w 0x18c42b7857106d2 0x21840fe86590cba 0x194443985430caa 0x2afc2ce876b137e) (w 0x21d43548b4b12f6 0x21bc4388879014a 0x125c23f882d10ca 0x1fb45228491090e)) (q (w 0x6443580350936 0x2914326807110f6 0x545d44019806a 0x2d9a00ac01910ee) (w 0x187c18140198c5a 0xa5413e40358d06 0x296183830500e3 0x7261cb839d132d)))))) (q (q (q (q (q (w 0x10f20fec6fb0699 0x554127c4cd016e 0xd5e1b084f70762 0x2b7c29b84ab1691) (w 0x14e21bcc35d10e2 0x21c45a187ed164a 0x2da21c7c01510da 0x134c27d880f062a)) (q (w 0xe9600a886d0c5a 0x5443688711331 0xe3c1ebc43d016e 0x3341ae8643074a) (w 0x21e400a886d06ae 0x11fc5d3438f90f6 0x21b40668403173e 0x1cfc43643a5802a))) (q (q (w 0x2b7c29d44a1802a 0x21b457984a0896f 0xbac33a44a1802a 0x1cf450086150976) (w 0x134c3548b4b0b3a 0xe3c435841f0942 0x21ec43c862d10d2 0x21c41b084b6871f)) (q (w 0x130600a886d0943 0x33458c835d07ad 0x130600a886d0982 0x4a41b0843d098d) (w 0x14ec4cc80cd0792 0x19cc18a880f15e6 0x21c426088770b76 0x2d2c50088790c5a)))) (q (q (q (w 0x130600a886d10ea 0x130426984fb0f5d 0x21e4316801510da 0x21da260cb4b1402) (w 0x216c26985bb00de 0x21ac20f83a70f4a 0x25ec39e89bf0982 0x21b41c788751696)) (q (w 0x21e43168869002a 0x12da037c86310f6 0xb5c4c6438f90e2 0x2bcc0a144c1847e) (w 0x21b2279c01510da 0xe3e1ae8015071e 0x16e42ff839d0a79 0xc545a58a010cee))) (q (q (w 0x50c1ae887115be 0x13cc27d880f09a6 0x21ec00a886d00de 0x1d74439452590c6) (w 0x1d5c2a3864b0a53 0x19d42e386330e1e 0x16645a58a010cee 0xc5429288770f6e)) (q (w 0x13cc26984fb101e 0x21a443d886510de 0x50c1c0860910c6 0x13ce00a886d00de) (w 0x12ac2398b050fd9 0x1aa44f8853d08fe 0x21a4325887306de 0x50c1ae887115be))))) (q (q (q (q (w 0x1bc00a886d0a4b 0x80c0e286968a97 0x16e42f2898f0be6 0x151c2b9875912de) (w 0x14a41b785810a82 0x21bc2cc864b10e6 0x218c434887b105a 0x1bc0a1835b0c12)) (q (w 0x2afc279801510da 0x290c5a58a010d52 0x159e2a588771676 0xe9c2dd88570979) (w 0x21ec2b388750f6e 0x1cf4279886b10c6 0x152c43b8b4b0ed6 0x13cc2698af289e7))) (q (q (w 0x54436806f0286 0xe961d2887880df 0x332279c5b90c0d 0x107c3d244a18942) (w 0x128426984f710d6 0x21b406683a510ea 0xe9643c8869002a 0x5443683d706f1)) (q (w 0xde61ae887910d2 0xf5e26984fb16d9 0x18b400a886d06f2 0xde643d83a510f2) (w 0x107c1c784d3109d 0x18b4434837910d6 0x21ec03783a510f2 0xe3e1b7846e86f3)))) (q (q (q (w 0x54436852506f1 0x133409d843c86f3 0x13dc29d83c9098e 0x21b439f80cd06c2) (w 0x2e4a1d2c06f002a 0x21ec29e847f0956 0x2a0c12889528943 0x6445b987510836)) (q (w 0x203c10983210b8e 0x134c27d86750ce2 0x12841f28b5315e6 0x21a4416886510de) (w 0x250c2ce89f110ee 0x290c5a58a010d52 0x21ec43c862d1676 0x134c41b42518702))) (q (q (w 0x107c30a825715e6 0x21b41d2825110d6 0x16740378869002a 0x2d2c500873d0d52) (w 0x21ec43c862d06f2 0x9461b7847280df 0xb643338581125d 0x250c23f84ab0fda)) (q (w 0x21b40a188770d52 0x24dc4974321802a 0xe9629e83e50812 0x21dc59d8a430642) (w 0xde400a886d0286 0x8fc1a3406f80de 0x18d43198b7305ae 0x17c2190c6770cea))))))) (q (q (q (w 0x12da1bcc3e90b8e 0x11fc59b44a19586 0x54436806f0a72 0xf5c292c87b10f2) (w 0x21e4316801510da 0x128c4de43d790f6 0x15fc279454b8e7e 0x21b42a5806e89e7)) (q (w 0x2ac44b74567802a 0x28c42dc850b0ca2 0x6433a867110ea 0x159c43b8b4b1402) (w 0x18b41eb852509a6 0x21b4037887b10f2 0x1be037864d002a 0x2e0a1ebc4170c29))) (q (q (w 0x14ec06683d106c2 0x7244de40cd95e6 0x159e1b887348a4b 0x32423884750902) (w 0x12e4088811302be 0x2d2c4f8873d0976 0x20b4437841f0d52 0x2dfc4b745c18702)) (q (w 0x2cec2d58a4310ea 0x21cc55883e50b02 0x152c328853d10ee 0x21ac2e088690946) (w 0x142428684f9101e 0x21c406684d313a6 0x21e400a886d00de 0x19b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,95664021946447),(11,31243321877580584061201579937868077580969868541986),(12,14020088509202183315548),(25,84628054184646193696653329),(26,76473524199153047258488986),(34,14056855885013754511392),(39,29319919527920163139026976),(55,138550142812239),(56,1089975025887764626),(82,8929066404872709161106),(95,2028448957264014187371640995880978),(102,133052584673359),(129,8117544759873340907660),(161,133605763907758),(165,121508115734677),(170,1058469622188753101),(190,80273610948643),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,194621209362531),(214,1324087979945549830),(215,1324114368224616454),(222,819750800968704134),(223,1035923583082487942),(224,1035927981128999046),(228,1139543212648243401),(232,8486322025257252348046),(237,123709823778905),(245,1342104577746755594),(246,1342130966025822218),(254,226503153811488),(255,1053937981860438154),(256,1053944578930204810),(295,73148129640483477639553226),(296,103366958029716727928578070),(308,11289668611578937106450),(309,282280554095039643588122443794),(315,1094477526070542490),(317,837769598330101906),(318,1089971177462849682),(319,1089973376486105234),(325,16617053857906804222971012032785301525),(328,126034796609696959604080660),(341,12322848430735546228806),(369,12416630936),(370,114852565071884586276323371),(375,7505387856700126030729720984199195),(379,423370803921633306),(382,15101296729),(398,500916249433730844048614312445708524388418),(400,63144820480375838162978865977171083298),(427,8929282601297611768013),(428,14794739153262386675778),(438,67299428646772135064771393113102581826),(443,12027664488512367419398),(444,13577366650333038239821),(455,103366958029716727928602703),(466,111230141535594383819522161),(471,1630361895557636173),(476,1835103),(477,1163291),(491,1666447868389384242),(526,132506990485680),(528,826976288808761382545797021775),(529,916177787583101432530488442964),(531,1085496717980950733),(532,12470512451469814947858),(533,12470512453668838203410),(563,37783175041983912222326839),(564,1135024761694216278),(566,1135024761694109782),(592,1085492869623152855),(595,119861129502799),(603,1085492869623152852),(608,1441220607819079721),(633,1085481871217631337),(639,10403102859),(648,1139536064882999453),(651,29319845736440270149648410),(658,1139543212648308937),(660,72544035462831874417287247),(674,194620672491619),(675,194621209395299),(676,16242262243),(677,8892344073305359499358),(678,15705358563),(679,15302680791),(680,16443482301),(691,16617195862012337906097615703833329682),(705,1228939),(710,13282160193960348811304),(714,128108541313192),(715,131957033337000),(717,567652471836953652352421959925243681923154),(718,3449203),(725,3948026620722459312207),(729,71032804635589902595661994),(741,14610325769466728251436),(743,13429788193594314162220),(752,1080994218401956012),(753,1135037413930401964),(754,1135039063399170220),(780,522465939313393689),(781,9298244509318241714380),(785,130307229155533),(796,13724936101522781667380),(799,15101296721),(802,138554908754100),(803,134706416484532),(804,123709823819987),(829,981864992377716831),(836,3539038),(837,14351864145614343323654),(838,14698127502),(839,14499438098204019736582),(840,14315123789751604543522),(841,14942159955973048975366),(843,15089887040847405711394),(844,80273879416966),(845,175925551824928),(846,4169432579003828797472),(847,2810167),(848,3547451),(849,1414224295265525786),(850,3481873),(851,3547409),(852,3440734),(853,3186967),(855,3449113),(856,3547417),(859,3514653),(860,3547421),(861,3318049),(862,14499591230488700059682),(863,14647165183078376472610),(864,14794739135668052885538),(865,14499591248083033849922),(866,3187043),(867,11745312907),(868,3186983),(872,3350823),(873,3186987),(878,118209782169742),(879,3350835),(880,3187015),(881,3383607),(883,3449143),(884,16980418780),(885,3547447),(886,1612416766616289350),(887,3121467),(889,2842939),(890,423388948615282714),(892,80273610948675),(898,3547457),(899,3219795),(901,14647165200672710262850),(903,14942313105852063088706),(904,1035908187906162790),(905,15052993570294320398402),(906,1089951383434608754),(908,1080944184179867760),(909,702641815480746012),(911,15302680759),(912,129204361674891),(913,15101239504),(914,12013748371),(915,2744641),(916,3187027),(917,1053922586415644778),(920,9335151509363786260680),(922,2028466290842674116885172300431366),(923,139104060383445),(925,3383643),(926,3416411),(928,3514715),(934,3088737),(935,986403780672577675),(936,14942313108601580388418),(938,11585118278274758623261),(941,436900847076179993),(944,423371354281492506),(948,3383659),(949,3416427),(950,3481963),(951,846851935645522180025751257095),(953,13466573562360965169186),(954,4612208498113818460254),(956,3121521),(957,4169401061505434845263),(958,139102985822269),(959,8412526043962317013138),(960,508966138500857936),(962,8892393616199057277072),(963,977373487780929670),(964,1139544862318485724),(971,1441184320109936669),(973,423386197420032025),(974,29319698112943136233275424),(975,1080994218401956029),(977,2842718),(978,3948026620722459328591),(980,13624361099),(981,16617155289764583561958767352223170594),(985,563003285842886688),(986,2028466291749516060052333485178886),(989,76473450457222095885148360),(990,2809950),(991,2129908054257763068531062230843426),(995,7896026202252887867535),(1013,684627416971264024),(1030,2629726),(1047,113652751979875015265550420),(1048,819735405792378934),(1050,837749804301860922),(1053,34758794281953104350126106),(1055,1693415589211209784),(1057,981864992377716826),(1059,1058448728581857422),(1061,125903880405126),(1065,4612194984015461744688),(1071,1135006073687965820),(1174,1062978719844114637),(1176,196819561537603),(1177,196819561537571),(1178,1026940026280878284),(1180,3383655),(1181,1035951067181686880),(1182,51681073430560),(1183,1080987066072694873),(1184,4169450593402606714912),(1185,3449209),(1186,3088705),(1187,37783101309059610951942200),(1188,1441214006923886609),(1189,35062427860561294573109280),(1190,1693417239149863000),(1191,3383390),(1192,10336018567),(1194,63777983365176),(1195,436900847076114464),(1196,436900846807679008),(1197,1612350795918622790),(1198,3383611),(1199,10336018579),(1200,2028448957264014187371642338213922),(1201,3481959),(1202,1914086473058533414),(1203,3088478),(1204,522479686094930008),(1205,226507180802104),(1206,1026940026280878283),(1207,1062978719844090060),(1209,1058448728514674830),(1210,2515288693821595256373964144181282),(1211,8855419025868775497821),(1212,10537296014),(1213,3506270),(1214,423369154989801494),(1215,1080949679992578107),(1216,10134642830),(1217,1204366),(1218,35062317153074704929972249),(1219,124523528821368309623947296),(1220,1094477525801844870),(1221,170427993702438),(1222,1441220604195176496),(1224,8707921645472109117579),(1225,9335151511563212128460),(1226,2629947),(1227,1139543212648366288),(1228,1026944424864342170),(1229,1139543212648317130),(1230,123709018415257),(1231,3121505),(1232,14429659278),(1233,14429667481),(1235,84672663699510),(1236,963850593868234838),(1237,7895994673756424421462),(1238,1013428123927216264),(1239,1134987380043858044),(1240,819735406127923254),(1241,1670904189016571964),(1242,3514721),(1243,2892097),(1244,29319919527915765092450336),(1245,3481935),(1246,132506252411081),(1247,3514703),(1248,4612208486565724749856),(1249,4612203982415536037905),(1250,707150362641645626),(1251,2892123),(1252,3416379),(1253,3121499),(1254,1134987379708313724),(1255,1008886590141939808),(1256,837755852756664378),(1257,1139536065151606984),(1258,14362075227),(1259,10067066958),(1260,139104060407925),(1262,138546317779022),(1263,7822338331537795268742),(1264,2213861520664204410902),(1266,963855541401804879),(1267,11585073225236054728730),(1268,522465939313590304),(1269,2629943),(1270,1445686270402805782),(1271,9335065931624279081170),(1272,3449175),(1273,3383639),(1274,3088727),(1275,626471413208890032881827225804),(1276,117659958689849),(1277,1139536064883155144),(1278,1008923976489705526),(1279,1139544312227045589),(1280,3416445),(1281,123157516910649),(1282,963869287847886934),(1283,14315123807345938333762),(1284,16980418748),(1285,12550611091),(1286,120409073827982),(1287,7651115062),(1288,102814740168794),(1289,1058448728581857446),(1290,96217603424395),(1291,102816082477195),(1292,1062978718233223343),(1293,2580791),(1294,1400652473420890138),(1295,14698070163),(1296,103366643826845),(1297,2842967),(1298,1896072624640409638),(1299,8486484121853924925523),(1300,8929260079443331440723),(1301,138548934582331),(1302,1035930179346415677),(1303,1089973374874959933),(1305,1135035759427665981),(1306,1612350795918393382),(1307,95667310641286),(1308,80273610948686),(1309,8634085096041432768608),(1310,8892393619499202773160),(1311,125909115543766),(1312,132505715417264),(1313,3481969),(1314,117659421909081),(1315,9298167939323382202461),(1317,3383667),(1318,76171219020309195453202601),(1319,12416630957),(1320,1053962723422060682),(1321,1666400589322010674),(1322,1400971),(1323,1139544311086096586),(1324,13651108582383788974135),(1325,14020088508102268911676),(1326,14429667475),(1327,4612208486565456117789),(1328,11585073224686030372890),(1329,309520072913306433269021466653),(1330,10537320595),(1331,4612208486567603830840),(1332,1139543762471190745),(1333,8929287095548503801968),(1334,14429339750),(1335,7651246166),(1336,102816753819802),(1337,3121529),(1338,4612208495364770857016),(1339,14698602643),(1340,123617277192007761833295906),(1341,1711436585595797564),(1342,2028448957264014187361744988487686),(1343,2028404384168011861222355525255174),(1344,206723823337528),(1346,1693417238075727897),(1347,3416435),(1348,8265127718561686536288),(1349,8633913992245169733770),(1350,11208343687),(1351,1139543212648317098),(1352,1445688469694529562),(1353,4611951761594547175450),(1354,139102986403949),(1356,129207784136843),(1357,1139536065151566024),(1358,129207784038539),(1359,1139545411738575036),(1360,14020088509200773636125),(1361,990912328639144083),(1362,139104060407989),(1363,14429569159),(1364,1261591),(1365,14161232019),(1366,103915594293390),(1367,10335928343),(1368,16242229475),(1369,96218677321870),(1370,8633913992245169840270),(1371,16617114724944771795730637837180223498),(1372,2028463815567242959403672777801746),(1373,8117522241875204046988),(1374,13577366650333239574576),(1375,3449191),(1376,8412728729038447345864),(1378,1080963428250878096),(1379,8892393619499203035336),(1380,1103507267595632840),(1381,1026944424662982860),(1382,851282596235452572),(1383,68917073721256414553882774),(1384,1026944424931451080),(1385,1693417237404647449),(1386,14698004619),(1387,262474119589653374185372729350),(1388,1914089222441615402),(1389,15369715807),(1390,14631157855),(1391,1085492869623087313),(1392,10335953035),(1393,119858982019126),(1394,119856968753176),(1395,15101264077),(1396,123709421101208),(1397,14631485535),(1398,15369683039),(1399,14362722399),(1400,963850593868234847),(1401,15101296841),(1402,139103322202313),(1403,1441205211099496473),(1404,128657222615135),(1405,117657408626704),(1406,131955757547615),(1407,8043744272225300602907),(1408,123708816728209),(1409,7896156823134823178374),(1411,1139544861244612796),(1413,120410617782426),(1414,1053937981860438159),(1415,563013181648863288),(1416,436900847076180000),(1417,51680804995104),(1418,226503422246944),(1419,2312442300053332916468614301057042),(1420,1053963273782313164),(1421,1441220603993653277),(1422,120409141239986),(1423,206724629602392),(1424,13356005721448725102666),(1425,8892393607395178643488),(1426,1026944424662892697),(1427,132505111232617),(1428,132505110650929),(1429,113650834045464181846835225),(1431,134702725243050),(1433,900821639964467334),(1434,1139539913509281994),(1436,84672462856331),(1437,3473502),(1438,1228815),(1439,423381800648753166),(1440,783712103579754587),(1442,13577312604388730871887),(1443,106389051217824415813804064),(1445,3407966),(1446,4612122919274195189789),(1447,120960977158227),(1448,6973711528656550731867),(1449,13873608931871713525801),(1450,120960976576539),(1451,3121246),(1452,563013732344250460),(1453,12282085511),(1454,990912328639324365),(1455,123709823844433),(1457,3514711),(1463,37783211930970660580843549),(1464,15101263953),(1465,20771479616325677961960456857401491490),(1466,8929070911221921120426),(1467,221207),(1468,63145348290970495287153816260596686877),(1469,1139531666299707580),(1470,1135039063399170219),(1472,91819019985034),(1473,1139543762471190740),(1474,122105197364106410166902818),(1476,2028466291749552967052931537059858),(1477,9335137998015014060236),(1479,2271889873848535090615370251567138),(1480,10067517575),(1482,4612208484366634188825),(1485,1085496718383251629),(1486,563001634427633696),(1488,1139545411738632373),(1490,103366642786331),(1494,2312442308819152052944432278290450),(1509,10066550799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc2e0c3b70999 0x171658c843d0016 0x57c43980c904a1 0x1cf425e81110c96) (w 0xe9c3548b4b13e2 0x149423f886910ea 0x21ac26989bd0a96 0x3340a18af309f2)) (q (w 0x946037801510da 0x21b406683a50285 0x21dc59d8a43002a 0x1b440d643a584a2) (w 0x1d6416d82d101a2 0x151c333857308e6 0x21cc294858106de 0x33430485990c96))) (q (q (w 0x1aa44a18abf13e2 0x4543da40d190ee 0x16ac3b784bd07d2 0x34443a83a70f4a) (w 0x128c25588690fda 0x1cf44dd83a508fe 0x1aa45a58b3b13e2 0x134c1c0882d10de)) (q (w 0x13e4435850d101e 0x21b4066814315e6 0x94443b806f002a 0x43c05480c6802b) (w 0x1df41a4406f821a 0xf545be40cd92aa 0x7b2068c5af0b6e 0xd2a0a1c6bf0daa)))) (q (q (q (w 0xf3c49a4251846a 0x174c2ff42db88b2 0x93e12784c6874b 0xd2a294c3110691) (w 0xec459a454b8622 0x1a4436981ea8763 0x173627c85388b57 0x181e354859d0c21)) (q (w 0x182e127896d0a75 0x176430fc3310d09 0x18be56f89968bb3 0xe921c7c41f071d) (w 0x1ef41c743a595be 0xf541e684c68c87 0x1a562ee8680898f 0x2992366c31516f1))) (q (q (w 0x1af436d46d181de 0x2c418142438486 0xd9c2eb8b828daf 0x1c263a6852e8db7) (w 0x1a5a386c6c30e2d 0x15c238bc239047e 0x9aa38ec5870352 0x1cdc1b3426b8506)) (q (w 0x12b2396c5d10392 0x582256c35b06c2 0xa5413d473f80b2 0x1d1613c83068e87) (w 0x1e4a3a3c9670ccd 0x121c299474d8e1e 0x1d7e1c4856e8ebb 0x57a3b2c4330995))))) (q (q (q (q (w 0x7a42d3476781da 0x1e4e3cc86608ee3 0x1ebe1b085db1705 0x1a0c33f83d10f3d) (w 0x1ede16a86968f3f 0xd323dcc3610bc1 0x1bec29986670bde 0x1aa44a789b51286)) (q (w 0xf944ac45ef92f6 0x20b620f84708f7b 0x11ba41bc11f02b9 0x18b44f4484f883e) (w 0x1bce37982f490af 0x1c4a36dc9d30db5 0x14ea134c2690dbe 0x5443346df89f2))) (q (q (w 0x216e31e8682802b 0x218e325854d0c51 0xbd2437c63d0d01 0x2e421e48718d42) (w 0x24d60718162925f 0x24de31a863316e5 0x198a4a9c1170975 0x113414549679406)) (q (w 0x51c0e5820f078a 0x47c418420f8292 0x17e02f808c8517 0x6221e2c1f7060d) (w 0xc5433b444d80ae 0x16242c58b7292e3 0xa2e090828a931f 0x13a4d2c1fb060d)))) (q (q (q (w 0xd22027c49b05b2 0x152a4edc2d50632 0xd9a4f1c3111522 0xd22518c50b0a0e) (w 0xc1a169c30b05a6 0x2a0e1828a49852a 0x2a5e4a7830f1629 0x2224007800d1061)) (q (w 0x2c1631686109587 0x2b0a584c3f30f95 0x15e41164ac38012 0x2cb603c8230962b) (w 0x8ba598c07b0461 0x9341174b3780f6 0x2d260fb83049687 0x8ca5b0c247045d))) (q (q (w 0x7e45b2cab30382 0x2da614a868296cf 0x8b2560c4591581 0x9341184b6b8402) (w 0x2de6091830496db 0xeda5bec12302c1 0xc1c58584d103ee 0x153431486569617)) (q (w 0x1e761f9879c96ff 0x271e29789c70971 0x2e1e09a81311061 0x16dc2d883cd0769) (w 0x1d363a6882e971b 0xc0a561c8891585 0x75c0e04b9384f2 0x2e660da822c972f)))))) (q (q (q (q (q (w 0x2e7e18280b50601 0x2184440807b1611 0x54411080689613 0x69c1194221829e) (w 0x2e9e4fd84ca9747 0x17d25d4c2630c25 0x940c54bab8b72 0x91c51e4baf8162)) (q (w 0x2c844814bb18332 0x2ed61e4840e9767 0xcea4f0c2cb13c1 0x7945304bb7852a) (w 0x278618789e094c3 0x2ee611982b9060d 0xd225ddc0b10315 0x27b618782cb13da))) (q (q (w 0x8ca5dec1f50149 0x210a5dfc189030e 0x27b25e0c0f301de 0x5b41a549ed82d2) (w 0x5cc4a44bc3861e 0x2a2609b8a88978b 0x2f1e3fb80ef0fd5 0xbca5e4c5430c21)) (q (w 0x98c30a4bcd92ba 0x2f462dc85b4979f 0x1c361a7870d06ed 0xaba30aca870c29) (w 0x88c2f24bd384c6 0x2f5e1fa88c497ab 0x2f6609285030999 0x2f6e07880ed1351)))) (q (q (q (w 0x13325eec3e50be9 0x2f7e3a7843d08a6 0x2f86002800b01ed 0x10f2539ca730ce5) (w 0x2dec5d34be388a6 0x299a27ec35d09fa 0x2c9a533c62d0936 0x3844214b2787ca)) (q (w 0x18b447a4b7b81b6 0x27825f2c8f3174f 0x251441f49e184c6 0x2f9e16c848f069a) (w 0x17602e806114fd 0x16da030c5430c25 0xf821e6c5b1079a 0xfd42fb4a7f86de))) (q (q (w 0x2fae18f881c97d3 0x16c25f6c12302bd 0x2f541824bef8baa 0x1b625eac3cd0b62) (w 0x1c525f8c1eb0d26 0x2fce489800d0012 0x3400481890459 0x2fd60068009030e)) (q (w 0x228400680091069 0x2fe609c830697ef 0x2fee070807f02c5 0x223a5fec13312bd) (w 0x2ffe1f283f50c06 0x30060fa807d045d 0x8bc11680511701 0x300e20f85169703))))) (q (q (q (q (w 0x224a5fbc00f17ed 0x301626984e50d0a 0xc14603c1f50311 0x302e09a83049813) (w 0x2fd2606cb9f1701 0x30341824bf5801e 0x10fa607c1ef181b 0x198a608c4c308a6)) (q (w 0xf442f14a7394e6 0x592609c6010c0a 0x65a60ac0db0262 0xc0a60bc07d00fe) (w 0x38c0af4c1984ea 0x7c403f81889837 0x3076123822d0462 0x1342384c7090cc9))) (q (q (w 0x2d43b34c1f8172 0x308e14c83009843 0x7660ec81d30459 0x10ea612c32b16e9) (w 0x2a7c323443b88a6 0x8cc0f98a8a953f 0x30a62ee8bb0984f 0x2ab60f78aad0609)) (q (w 0x1912149c2931845 0x10044674645953e 0x136c4154a9f87e6 0x4c44e74c2389b2) (w 0x3a615c89d026a 0x58a616c1311142 0x126c3fc4c2f81ea 0x30ce56f86049863)))) (q (q (q (w 0xf7261ac5d10c01 0x2ad40b04c37874e 0x30ee1d383de9873 0x80261ec05703a1) (w 0x4c452e4c3f80ae 0x1ec03e801094bb 0x136428b4c4180fe 0x310e09c83048a2f)) (q (w 0x622622c0f502bd 0x13bc47a405b80b6 0x2342623cc231036 0x18b43f14c4993ba) (w 0x14c1824c4b8fca 0x1452626c13502c2 0xc0a627c53915ce 0x1d8a5d7c161175e))) (q (q (w 0x31345d747638d92 0xea41d187b4975f 0x31461ea85e0989b 0x2e32629c13502c1) (w 0x2a344b94c5583ee 0x315e0fb85b6951b 0x8ca62cc02b12e5 0x192c5bf4c5b80fe)) (q (w 0x2c5558a5098bb 0x291e6238a469557 0x18a40fb864b0a99 0x317e5c980b7173e) (w 0x31463408c510d05 0x134c17e4c61853a 0x10ee261843a98c7 0x2cb2632c6290c9a))))))) (q (q (q (q (q (q (w 0x10241b34c678366 0xac1184c69880a 0x27ec2894c6b804a 0x117c28883cf13a6) (w 0x2fbe0f98bee8a27 0x72c14483c10f55 0x19cc33885f1041a 0xd6c20a46718be6)) (q (w 0xfc429844138826 0x1eae2c085f2882b 0x2e862e88ba10f11 0x144e34085130d09) (w 0xe9c4bd89bf07bd 0x1b41174c6d8a3e 0x31c656f853698df 0x132a639c3a70979))) (q (q (w 0x16ec3c04c75825e 0x31de19786828f03 0x26121cec39d0b2d 0x67c19c4985891e) (w 0xb2c5894337866e 0x259459d433982ee 0x291443649658a86 0x291624787f090db)) (q (w 0x31e63f786550fed 0x104263dc48f0fdd 0xe642cb4c7d80f6 0x165e24787ea8733) (w 0x1fc07881b7005d 0x121c24787fa805f 0x235c24d87f698ff 0xd741b084109903)))) (q (q (q (w 0x4cc09b81869907 0x320663f8c80990b 0x321e3fa84891181 0x8b2644c6551351) (w 0x17843434c8b80a6 0xf2646c3610a0a 0x7e44c84c8f8736 0x322e64582309323)) (q (w 0x32461ad8b251379 0x324e0ee81d70461 0x9d40b2822b060d 0x7d45dd4c9581da) (w 0x17d264bc303060a 0x1ddc54ac4d3152a 0x326e27d89989933 0xa9264ecacb0a79))) (q (q (w 0x2ee05d82570c56 0x26e2152c64106cd 0x2b024dcc30f02e2 0x2b8c4418c9f8946) (w 0x32861dc88890a42 0x328e06d80e11061 0x153a38fc55d0e3d 0x2dc608454f8aba)) (q (w 0x2f6e07a8bda9823 0x1dfa651c0e31945 0x1474416477f801e 0x32960708b90905b) (w 0x1082614c1a11851 0x147c1c744218a3e 0x2eb61a98bac871f 0x2fc2321c51f0c85))))) (q (q (q (q (w 0x5a44f04bf18302 0x13f61b284fc93c3 0x1dba555c1331555 0x15645b9476f8a42) (w 0x263e2ab898e96e7 0x1efa49bc559126d 0x147442747bf8aae 0x105628d8414909f)) (q (w 0x2ec262fc27918bd 0x2c5de4bb18342 0x1dee28d877a977b 0x13a3d2c51f0f49) (w 0x8642f0404f82ee 0x2fde4508bf6994f 0x132a654ca5f1155 0x84c4b04cab89a6))) (q (q (w 0x32be2a18570995b 0x1f92658c01f0359 0x205a659c8d307e6 0x80265ac7c307e6) (w 0x105c2644cb78432 0x8b46458cb68993 0x178e1ad85e2996f 0x1d9a65cc3c90769)) (q (w 0xafc0b24cbb8266 0xd8c2b0896e997b 0x15843004cbf8aba 0xdbc48f4cc18abe) (w 0x194c0df4cc391a6 0x6c451e41bf8336 0x178c2ca4cc58372 0x331e08f87668bc7)))) (q (q (q (w 0x622664c0571701 0x134c31f4ccb81da 0x333e2c0891e999b 0x334603e812102c1) (w 0x57c0b18051030d 0x335603d816299a7 0x335e07680f1177d 0x2f5c3eb4cd982c6)) (q (w 0x89c0fc8cd897af 0x16c41e685e499b3 0x336e2c0891c8bcb 0x2b5266ec00f177d) (w 0x20b446b4cdf80fa 0x11a44714ce191ce 0x338e1d385a688d3 0xb02672c1f71819))) (q (q (w 0x107c3084ce78362 0x1774322869499d3 0x33ae2858aca8d2b 0x33b6489862d122d) (w 0x3c4e6862d17e5 0x33be6768009001a 0x632678c1f70b61 0x1574004800d001e)) (q (w 0x33d6136877e99e7 0x234267bc00f030d 0x249a67cc7e307ea 0x23ca67dc9290c5a) (w 0x16aa67ec82909ca 0x1b0437b4cff840e 0x2e605c83028d83 0x198a37bcc7b1105)))))) (q (q (q (q (q (w 0x307c1814c7b8b02 0x4bc2664c1f8276 0x1d3e1d9874e9a03 0x1de652d87791579) (w 0x33d2681ca431579 0x341618383050652 0x341e192826d05fd 0x3182684c7170e25)) (q (w 0x19143404c61833e 0x342e247882c8c8b 0x314432287b90c8d 0x4ae0958d068f73) (w 0x1912683c5b90be5 0x304a322c7b9043e 0x105c65545e38bc6 0x2d5e5ab8a7a9957))) (q (q (w 0x267e297899f14f5 0x5a686c13b1701 0x98c158401786de 0x344619383029a1f) (w 0x1342689c53d0771 0x3cc5e381370f52 0x1ea63fb87ff159e 0x1ea4261847b02bd)) (q (w 0x13dc27a83670722 0x1fdc57283b90ffe 0x1fb223dc7f50a42 0x11ec68947a980fa) (w 0x1ffc57284f71596 0x1fd429087f70772 0x11940798bc688f7 0x3b407887ea959f)))) (q (q (q (w 0x34004872a978f 0x62268ac90b001e 0x28e268bc00f0012 0x2324007800d0012) (w 0x23141d388e69a33 0x69c0f2822c9a37 0x1fc424d8b109a3b 0x210a68fc3b9113a)) (q (w 0x348638d89cf09b6 0x340078009139d 0x1c6c0b780109a47 0x5bc0b587c09a4b) (w 0x54402680689a4f 0x8041174d2982ae 0x2202695c005004e 0x4261dc88d1876))) (q (q (w 0x23e46914d2d801a 0x3c00487109a47 0x2fca697c907001a 0x8d46834bf3801e) (w 0xbcc02381ec9a0f 0xa340c84d3185e2 0x6220e3c55b038e 0x2f3a06fc0df01d2)) (q (w 0x24401e40e9883e 0xe9c48c40918736 0x2f3e1f083df06de 0x2c4a699c98d1249) (w 0x116c2574b13859a 0x34de03d8b429a6b 0x8c2379c6f30979 0x2f6c0af41b38366))))) (q (q (q (q (w 0x34ee10886729a73 0x2bda69ec4e70e1d 0xc6453c4af785b2 0x34fe09089a894f3) (w 0x34fc0b04d4197f6 0x17cc1fb8cac9a7f 0x2ebc0af4cad8bee 0x1c3a6a1c123175f)) (q (w 0x30326a2c491092e 0x134c0ed4d478446 0x35260f285a483b7 0x18e46a5c7170f29) (w 0x199c3318491051e 0x16f46a24d4d8692 0x2cec52185f112b2 0x13ac27387129a8b))) (q (q (w 0x354653c86729a9f 0x2d1a6a9c3b30b6d 0x13ac69e4b47892e 0x35564fc83489a7b) (w 0x6ba6abc07b16f9 0x2f4c00d8d31031e 0x25743718d0f04c6 0x356e00d81ae9ab3)) (q (w 0xb1e16782c70d2d 0x35762f9865b0ce5 0x2ea26afc11f12bd 0x2ae25d4c8e308d2) (w 0x2dca259c4b3088a 0x1ec0b04ab985ae 0x256c65885709ac3 0x7e41174cb18b02)))) (q (q (q (w 0x35963b685a29ac7 0x2b826b3c4ef1031 0x1fc4d44d698242 0x35b609889a89ad7) (w 0x10e431485ad09a1 0x172e35f85ca9adf 0x1afe2dd8d651675 0x2812438c8710d11)) (q (w 0x35626b8c24b048e 0x11c34986cf0db2 0x35ce2838c689ab3 0x35de29e8d758a72) (w 0xd9a6bccb01164a 0x6c6ac40398072 0x2f4c17982f1013e 0x1bec371895d1a1e))) (q (q (w 0x16326acc2630692 0x2322c6c1af0ec6 0x15bc1ed837300ba 0x150432c82350e3a) (w 0x16e43148b230c06 0x206456f862b0c6a 0x13ec27a89c10cee 0x26c21c84cb09a6)) (q (w 0x1f43e989a913ca 0x22bc036807b00fe 0x24e441e88db11b2 0x1c0435286fd1402) (w 0xd2437d894f0772 0x74408886a280bb 0x174046c16302c2 0x253c575895d1182)))))))) (q (q (q (q (q (q (q (w 0x226418883490df6 0x2fa202ec88311ba 0x1ec04643db8482 0x23842c083db0fa6) (w 0x1c044ae8a4300ba 0x226418883490df6 0x206202ec8c111ba 0x5cc0b687f71abe)) (q (w 0x1fc03e87d31352 0x8d463546a380f6 0x7e44d4898d0d4b 0x25740e880af0df6) (w 0x1a8c046816302c2 0x23644c831100ba 0xac3b1c0571351 0x5840578c3903a2))) (q (q (w 0x23402e86a302c6 0x36c41b405d93f2 0x176325805c811b 0x1fc03e8bfd1351) (w 0xbc41728ba897d3 0x1bf44ae8a4b1402 0x22bc6ac83490df6 0x238c1318311107a)) (q (w 0xb96166866908da 0x3240888a1d1a1d 0xb94351816302c2 0x238c1318311059a) (w 0x220c02e86570aca 0x2bac4a7405d9132 0x8bc635876285cb 0xb9437d446d815e)))) (q (q (q (w 0x20623b1c34905cb 0x5cc0b687f71a82 0x1a8c0b18161015e 0x2ea65bb82f2943b) (w 0x23025f4cbe902c1 0x27945f44c3987ea 0x129e4608bfb094e 0xac25f4c4e511a9)) (q (w 0x2ea41584d418596 0x58403e8bba9753 0x8ba6accbfb02be 0x305c02b86fb04a2) (w 0xbcc13d89a912ba 0x35645fd8111016a 0x2264188805d04ae 0x2c403f80f684f7))) (q (q (w 0xbcc088815f02c2 0xb2c1a486fb12ba 0x95c441827b0fee 0x9ee44c831100ba) (w 0x2eec09b8aeb0ec1 0x584088816317f6 0x35043fb4d5984ae 0xbcc37886e71ab2)) (q (w 0x5840b181110192 0x95c441827b0d46 0x17644c831100ba 0x9ee19783311409) (w 0x2a02378c2351625 0x19fc30089f90c56 0x290c61c85f49503 0xd3412487010fa6))))) (q (q (q (q (w 0x16e410f89f9140a 0x8d434186850c7a 0x34261fb8d089873 0x1a246a0c7051aa9) (w 0x10744fd4d598772 0x35f60138b969af7 0x2c92378c3b90de1 0x216c5024d7f87a2)) (q (w 0x1b24348485b84f6 0x132c31583d69b03 0x92442d43d7960e 0x1544d4485b848a) (w 0x2f645fe868d17f6 0x23544ea868897b3 0x350402e88e517b2 0x36161dc894e9b07))) (q (q (w 0x1604431878911c1 0x12bc333863b08a2 0x2bcc325847f11ba 0x1bfc4a18d850a72) (w 0x1fdc16583490df6 0x95c13188e31b06 0x17447288831132 0x58406d89aa90c7)) (q (w 0x1a2c00989ab82be 0xb2416282050d22 0x46c08c834905e2 0x1d8438286a10222) (w 0x23544ea8689127a 0x20f446c88af17b2 0x17447288831132 0x2ea444c411b90c6)))) (q (q (q (w 0x1bec371895d1106 0x46c3fb82cb0692 0x1d8208dc88310c6 0x30c4ea81510222) (w 0x2f32061c68d11aa 0xb2c1a386fb0776 0x281413180c30fee 0x91412488e304f6)) (q (w 0x1f4c03d823510b6 0x2fec69f40c3943a 0x11b40b0408d811a 0x1f4c03d8cd504f7) (w 0x30c42dca1d08db 0x220c02e88e50236 0x47c4d440c39132 0x2fec04689ab00fa))) (q (q (w 0x18ec5748366811b 0x236c378868315e6 0x4846b5411b91ca 0x3240af8163023e) (w 0x1b8c08d88e31a1e 0xb2c11a834d0df6 0x9ec0b1411b8fee 0x58c08f8d6a84f7)) (q (w 0x2a40a846f182be 0x1f44d486f1023e 0x46c378c27b00fe 0xc2402e8883011a) (w 0x55a08dc8990186 0x31a4049815788ba 0x235c049c5390a76 0x236c04687f702ee)))))) (q (q (q (q (q (w 0x1ec13d8a1d0fa6 0xc2408d8a1d0fa6 0x2a5c40c40c38186 0x46e11a88990186) (w 0x46c431c53b0771 0x16e43d588e10bf6 0x2394325867f11ba 0xd2c3808a4300ba)) (q (w 0x8d444c8819061e 0x86c06183330542 0x1bec4ae89e711c6 0x206418782350696) (w 0x46e44c88830186 0x2814150c24b11c1 0x1a1431e821f1872 0x279c471811b0d06))) (q (q (w 0x220c5fd89ab0222 0x1bec4ae805d11ca 0x30c40c830f0696 0x31a24eac2351132) (w 0x2ea629c853b0952 0x5c43e98bcd91ae 0x206446d89d5143a 0x1eac15049d58186)) (q (w 0x18f42dc821f140a 0x192c341868511ba 0x9458142a1846a 0x2bfc0af81610996) (w 0xa844714aff8222 0x239457f89e70236 0x290c37d895d00ba 0x220c16583450e02)))) (q (q (q (w 0xc3c4ea87f702d2 0x8d444c80c31032 0xccc0cd81c08237 0x17441118cb71a56) (w 0x30c02e88e51502 0x276433142a18236 0xd163d585810b72 0xc3c1508d410f41)) (q (w 0x192c44c80c31032 0x1f4c12083448543 0x192c46e827b00f6 0x1bfc38089431486) (w 0xa8447089f90692 0x2064187805d11ca 0x46e08d88990186 0x4443b089e51181))) (q (q (w 0x20ea13dcbfb1356 0x9ec3fb8aff0596 0x220c08d88e304c6 0x22640618819061e) (w 0x23846388d588237 0x1bfc4a186630b02 0x27e44f4834908fe 0x1a0c46e862b0c76)) (q (w 0x17447288db0c96 0x22640618819061e 0x4441eb42a18236 0x253c4f383b915d6) (w 0xd2437d895d1496 0x9ec3fb434584c6 0x238c13183450596 0x2394441811b0542))))) (q (q (q (q (w 0x30c40c830f00ba 0x2f343fb411b9132 0x28740b481710fa6 0x30c40c88db0236) (w 0x26745f0813e8187 0x33542048161015e 0x239446d89d309f2 0x46e03d80c300ba)) (q (w 0x1c1413dc2cd0691 0x235c0b885310ea6 0x10741f289d30772 0x206426988db0c06) (w 0x26d420a88c08543 0xd164fc83490e06 0x2c421ebc1e5166d 0x5dc3a9c3b91902))) (q (q (w 0x143404687f711ae 0x30c269805d11ca 0x1f4c1f988c09357 0x134c1dc89b9049a) (w 0x26ac40c88d70186 0x23024eac2351132 0x275447089d987e2 0x134c1dc88d71372)) (q (w 0x22644d588190186 0xb945e149b9846a 0x26e427c811b0fa6 0x30c02e88e5046a) (w 0xb9644c89ab1032 0x18146958579172d 0xf942e885dd196e 0x1c0c4da85310542)))) (q (q (q (w 0x5c41a2834911c2 0x239444183b911ae 0xc3c06184d300ba 0xb9444c89ab1032) (w 0x5b43b142a193f2 0xa8427c811b0fa6 0x30c02e88e513f2 0x22644d58819061e)) (q (w 0x30e131876080bb 0xd9a08dc4db12ad 0xa863018a4107aa 0x236c56f84f515d5) (w 0x15d2172c5390a7a 0x17443443458a8e 0x1514318861280bb 0x1a0a381c7570322))) (q (q (w 0x174430147638c76 0x26d6206853a9357 0x3192150c4590541 0x29a24dcc629016e) (w 0x13e429d85391afe 0x2796327805c93ab 0x27043fb86a31269 0xc4446b83b9009e)) (q (w 0x215a540c05d1132 0x235c3fb8c8102ee 0x2a040468d6695ff 0x11a457f886911ae) (w 0x239418889e511c6 0x4944d34a819132 0x136427788d51032 0x17415388d716ae))))))) (q (q (q (q (q (q (w 0x238c1dc88990622 0x2a0416c87f713ca 0x28c1354a8191ca 0x2caa051c2f505e2) (w 0x1bec3fb8c810f7a 0xee446b894f0f32 0x1ef62a1861684d7 0x6c457fcc8b16d5)) (q (w 0x180c20e85129607 0x2dae66c805c966f 0x1074649807b1769 0x2dac4d58c35147a) (w 0x236c2e88a8f0b5e 0x2dae02e871f0ca6 0x197c46083d912b1 0x16840d389650ae2))) (q (q (w 0x1dac2a185b9196e 0x237c3548abf1696 0xccc2894bb591ba 0x28f4301841d0336) (w 0x2a5c1a48235176a 0x1bec0468819061e 0x30a45b5894f04d6 0x226446d8653141e)) (q (w 0x235c1dc805d054e 0xd32135c8e11502 0x2dae37d87991a9a 0x32c25dac0dd1351) (w 0x8fc11c830b1b02 0x2afc1a683490a86 0x253c35486fb16d6 0x20f446c88dd0b02)))) (q (q (q (w 0x2dae44c805d054e 0x1eac1fb82d712e9 0x261c186830b069a 0x253c49e86fb0eee) (w 0x166444c883d11b2 0x11b6120846c9787 0x23745e18bcd846a 0x19a446b83b90ca6)) (q (w 0x25a25e1c05d10d2 0x32b434084910c56 0x1eac18483fb0b72 0x1ddc2c0893d130e) (w 0x27646a24c39929e 0x236445782390322 0xb5416b8581107a 0xb5461c88d70772))) (q (q (w 0x22bc46e8b6b05ae 0x235c1dc883d11b2 0x2f0c46f86530cd2 0x21a41358a8100ba) (w 0x199c225863884d7 0x1dcc2e746398cc6 0x163c20586048b9f 0x1dce04688688817)) (q (w 0x5c40bb88190fee 0x1fda135c8d704d6 0x8442e5408d811a 0x11a45ab8673078e) (w 0xd2416b864f11c6 0x253c37d87a713b6 0x20f446c85e7173a 0x17444c88e50622))))) (q (q (q (q (w 0x318c4b449d98b32 0x193c471846916ae 0xc4413589d911c2 0x237402e889911ca) (w 0x6443df836c93b3 0x18442e184451182 0x2d5c2a18673075e 0xb5c4f288e308d2)) (q (w 0x2a1c55f89db0692 0x1aa437d87a70ed6 0x276446f894f1696 0x20f446c88af11ba) (w 0x194c44c88e50622 0x784300436d80ba 0x8ac11382c1147a 0x2f6c088825702ca))) (q (q (w 0x7940fc89e305e2 0x226418888db0b62 0x184602e864f1562 0x15fc2e582d50cc5) (w 0x84451e86010386 0x16e41e38611046a 0x28044a18a7b0ce6 0x1bec37e86ff12ba)) (q (w 0xc4441e88db11b2 0x193c47185991132 0xb921e3c5e700ba 0x1fdc5758357164a) (w 0x236c1e3834905b2 0x193c44c831104d6 0x318c4a642e580ba 0x1bfc500894314f6)))) (q (q (q (w 0x38c66a43c78dfa 0xb643e987f70c23 0xf1c2a583490482 0x238c23482e511c2) (w 0x2394188826b0c9e 0x23741b6805d1132 0x15bc1c2866085cb 0xebc2e187bf0966)) (q (w 0x19cc22280a704be 0x250c5e4806114f6 0x24e43b48a4b1402 0x150c37d86fd0dfe) (w 0xb6425387f6814f 0x238c23480a70692 0x20f446c88af0c9e 0x17444c88e50622))) (q (q (w 0xb9446f88dd06da 0x29e02e865310d2 0x4441dd807d1a71 0x175c208425f80ba) (w 0x2bcc6bc82e58ba2 0x1fdc28686850a76 0xc2418782d91032 0xdb646d834b069a)) (q (w 0x16bc4c884030769 0x23821e3c5d10c06 0x8d41e3846d88da 0x9ac4a786fb06da) (w 0x174053871f1132 0x11b43968538878f 0x253c37d836d046a 0x1c7c1e384f90762)))))) (q (q (q (q (q (w 0x174053826b11b6 0x23440c436d9132 0x2361a68a9705b2 0xc3c40c850d0de1) (w 0xdcc4b243c78612 0x8b434581a71182 0x7a40f382670d22 0xbcc16b82d503ca)) (q (w 0x8d41e3834905ea 0x22bc5a589c9011a 0x2372046c83d11b2 0x253c37d808d0ca6) (w 0x2264471826b04be 0x29c327836d11be 0x164c1b3408d80ba 0x236046886883d3))) (q (q (w 0x23212fc4551631 0x29a429c408d95d6 0x174327808d09f2 0x1712133c0a704d6) (w 0x17442ed8b190c92 0x193c13584f904ce 0xdb602e80a7011a 0xc3c3fb8bd91031)) (q (w 0x1c141a6834b05b2 0x23845e687ab0f06 0x226432988dd06da 0x23413385b900ba) (w 0x2662046c869014e 0x5a440c40a7824a 0x2ea45ed87f70242 0x1a8c3e9816302c2)))) (q (q (q (w 0x17443488db143a 0x21a2133c08d04d6 0xf1e046836d943a 0x1740718cd510d1) (w 0x193c53d88e288db 0xb644c686fd1402 0xf1c3e9846d0fee 0x134c02e88990622)) (q (w 0x8d442d8868878f 0x23940468267078e 0x11b66818700878f 0x1f4c253c4091339) (w 0x20640b4816d0fee 0xf1c133850d13a6 0x236046826b11b6 0x99e414862d1055))) (q (q (w 0x14ba135c1ef1825 0xd4c23a43c7890e 0x8c400a44b3869e 0x192611a806d034e) (w 0xc8a351c23d0699 0x136433a43238d82 0x1bc61248c668d83 0x1d723b4ccb50eb9)) (q (w 0xf1c3b484ef1966 0x1f441f887e08ebb 0xfcc4614783953e 0x14bc29984d910b7) (w 0x7bc122822e9273 0xb3416c87ee93b3 0x27960068d1693c7 0x1da250ec91317e5))))) (q (q (q (q (w 0x16d21e3c3c709b6 0xe3c43947698766 0x27cc435886710f2 0x13643ea438f8e92) (w 0xc7c4944a818fca 0x13a43894a9f904e 0x37c0854b6b89da 0x22c43d288b881bf)) (q (w 0xc7c5ab410b86a6 0x156c2ab86609787 0x2dac3db83489793 0x240078d2c8f6f) (w 0x2f6618787c2979b 0x4725edc28d0ce5 0x1f0a001c0030d66 0x199a08ec17102f2))) (q (q (w 0x41a359c2cd090e 0x15d222cc45908c2 0x16ec4674bf386de 0xb6c0a74c39919a) (w 0x319e1928a0498cb 0x1c6a561c2cd1585 0x32b60068009001e 0xcc6198832f17ed)) (q (w 0x1c6259cc1211671 0x2fde0068009001e 0x185a658c171102d 0x2a5a66cc263083e) (w 0x22ec4b04a9782e2 0x23ba681c855121a 0x20ba68bc92509b2 0x8544f2482f8b0a)))) (q (q (q (w 0x31ec45341dd83ba 0x5dc40242159146 0x3400488429a5b 0x243c5fb4d39801e) (w 0x34fe1b7891a97ef 0x34e26a0c49b0fe9 0x126c3e04d3991d6 0x14bc2988d4107e6)) (q (w 0x2f363ed8bcc9a8b 0x349c3f381750f85 0x353624d88089a4f 0x32ca6acc49b0fe1) (w 0x359e299852f09b2 0x35e66a284d91a99 0x35fe404848911c9 0x24fa6b3cd791acd))) (q (q (w 0x14bc2988d4107e2 0x5ac40b493f8a46 0x5ac4134d418fea 0x11a433a4d79900a) (w 0x113c3a64d8391ca 0xc0c27e892e8e9b 0x13f6097850318ea 0x24e2497c3f112b1)) (q (w 0x359c54088f51862 0xfcc3f149399a8a 0x2c3c4934a8191a2 0x25344114c319252) (w 0x124c3894d4584ce 0x33da249c3f707f6 0x205a67bc00d0012 0x1d1a6b3c8c309b6))))))))) (q (q (q (q (q (q (q (q (w 0x177c12f4d858b02 0x97e34186850c8e 0x1e641fb83fb0e99 0x253c4ac8b1112d2) (w 0x33ec03045df8b02 0x2d623a6c9271242 0x20846564d878b76 0x32cc2778cb4995b)) (q (w 0x201424488e0996b 0x1f9c24488189b13 0x36360398ad49b17 0x2e4239fc0730e7d) (w 0x18b44b44d8f81e2 0x35e43bd8d409b23 0x361438c4d419622 0x840484d798e22))) (q (q (w 0x2460728ace8043 0x71a567c0e3178d 0xcb419841c782fe 0x29fe2908a7e8663) (w 0x30da5e3c29918c1 0xd8c1d24c378a3e 0x146e28d8b46874b 0x27da51eccc11479)) (q (w 0x67c34a49f78a0a 0x16ae0c085aa8d2b 0x32525a3c18119fd 0x15642e54c618262) (w 0x173e2ac85ce8b97 0x13f228ec51d179d 0x147c59f44fd865a 0x146628c875c967f)))) (q (q (q (w 0x31ca3aec35f1921 0x18ec4fb4bcf8a3e 0xa8666082a093ef 0xf7a00bc521002d) (w 0x1545ef4c7387e6 0x32560788cca97bf 0x233c4658c491299 0x1d363a6891a929b)) (q (w 0x10f422983610b81 0x213c457443d94a2 0xc1a2e0c34f117a 0x2f7c64a8ccb8316) (w 0x5840af8767004a 0x1eac4784cff8272 0x365610c89e49b27 0x34844d48c030e29))) (q (q (w 0x4d408885231422 0x365e2dd88fc9807 0x166a5efc00b17bd 0xc022cdc73d150e) (w 0x1c8c25742b7856e 0x2ba420887238a7a 0x291652288989b33 0xb026cdc5971af1)) (q (w 0x333a0dfc295037e 0x14e26cec747161e 0x2d5a0abc50702ae 0x141e4808903148e) (w 0x12da6cfc41718e9 0x23b26d0c5390952 0x11cc4168da386de 0x369e2dd87aa9b4b))))) (q (q (q (q (w 0x22ba6d4c3f514fd 0x9d40c54dab8966 0x2264243889c9b5b 0x36be24788049133) (w 0x36763a38d9d19b5 0x36c646e848f1001 0x249448f8cc312c9 0x178e2f18a3c9b67)) (q (w 0x19dc33984ef04cd 0x24ac6d988e484cf 0x14f4647810e9b67 0x323e6ce8c30821f) (w 0x3676481848711c9 0x1c326dac2850f7d 0x16aa386c571003e 0x2dcc3384db78096))) (q (q (w 0x2a862728aa08ce3 0x348a6c9cd9311d9 0x23fa691ca05090e 0x25826dcc8e1090e) (w 0x5826ddc84d116e 0x36444544dbd990a 0x36fe45588a71146 0x358a6e0c1b11915)) (q (w 0x6242f24dc380ea 0x371e16c87ea9b8b 0x201a6e4c1310ecd 0x201440488011b22) (w 0x148c6408c8f05b2 0x314e03e8c529b23 0xb02601c1231805 0x318613a80ed18c2)))) (q (q (q (w 0x1faa6e5c1791881 0x58409a8dcd82ee 0x2e7a6e4cdc91b96 0x5dc3f84dcf8446) (w 0x36463278d909ba3 0x36426cdcdc71b35 0xb646c24d918caa 0x1c626e3c8ed0ff2)) (q (w 0x58a6e9cc61142e 0x31846eac0e31b96 0x148c32a886c9baf 0x24bc3cc894c9bb3) (w 0x2a645ea494d929e 0x37765058dd49bb7 0x253600a8d91129a 0x209c4788d9f0c0d))) (q (q (w 0x2d343d9854309a6 0x367e48d89211622 0x1c626edc1f51bb5 0x7dc2d885e51b9e) (w 0xb0c6eb4dcf9bb6 0x249c6e78d9f1862 0x544a6892919f6 0x198a4a6cab11b22)) (q (w 0x276c2c087751572 0x20f445788dd08d2 0x1bec3cc86551b3a 0x12442438523129e) (w 0x36e255ccddd092e 0x5455c8d9f8caa 0x193c6c88523129a 0x18b42f68672929b)))))) (q (q (q (q (q (w 0x247c48e8311173a 0x1c5c186893c9573 0x113c38787130322 0x1604498893312d2) (w 0xfdc1fd8bc91572 0x1e9c55f82d705aa 0x323c4ac8b110f32 0x375255cc94f0d52)) (q (w 0x1e640b88d45198e 0x546df894f1572 0x306a55ccd91129a 0x1efc10582f50222) (w 0x13ac27386610ce6 0x1e643d386a105aa 0x253c3448c8f16ae 0x33ec48d88bb10aa))) (q (q (w 0x82e4948311124e 0x11626c80450d81 0x25346df8ab90415 0x1954046420b9b22) (w 0x82c55cc4870d83 0x18443f0420b929a 0x193c105461182f2 0x25366ee8dc88417)) (q (w 0xc1418182750311 0x3ae0758bb49a8b 0x2ed609881230e35 0x1faa6c8c0c10209) (w 0x38c3f34dbf9836 0x47c4bb4dc98242 0x7d45dc4dcf8266 0x20b42ef88ca9773)))) (q (q (q (w 0x1e645b18bc91b56 0x177e4a7897b125e 0x134c6e38b4f08e1 0x25ec58885df16c6) (w 0x32045dc808d0cd2 0x59436e80c901c6 0x54105852300fa 0x24bc6b38b108bbf)) (q (w 0x24f410987aa969f 0x113c38987170d2e 0x36144b482d705aa 0x1ddc2c089311266) (w 0x1e645e486a9157e 0x352c31c4bb9929e 0x354e0fc8d529a97 0x2d3c2438c2f0119))) (q (q (w 0x14409a8121026e 0xfdc1fd8bb8969f 0x177a5dcc9591622 0xb0c67345df969e) (w 0xc241958349001e 0x9d46a280eb1a22 0x3ae4d487f711b6 0x2ee4243849b0caa)) (q (w 0x1eda5a7c94f0df6 0x2c4437d823907f6 0x1ede4a7893d12b2 0x1edc243865511b9) (w 0xcac4f288230386 0xc1c6888309065a 0x241c38882751a8a 0x2d3c42688b7120a))))) (q (q (q (q (w 0x2d3e55c8bb88387 0x2d3c55c892f1195 0x177c00a820b0386 0x7dc13a83068387) (w 0x62c0c483068417 0x2ee42438c8899cf 0x121c5884bb98e22 0x4c45dc4d6791ba)) (q (w 0x208a6e3c1c30bbe 0x23b46b384db023e 0x371c5a781c31772 0x8fc3db4d678bbe) (w 0x4a44118a2d152e 0x70c5dc8ab91ace 0x228c48288b7109a 0x19546e385df169e))) (q (q (w 0x177e0bb8dbe8387 0xcb46a247b78d8e 0x543b387b6969f 0x5dc3f347b78386) (w 0x2c6ea812102e2 0x546ea8d9a9773 0x4243c381049acf 0x6c403d8d270f0f)) (q (w 0x2ac66382c102c6 0xb0c6b380b5015e 0x1edc5dc84871b0a 0x208a05ac0150386) (w 0x2d43888171198e 0x1edc5dc894d0d82 0x373205ac0150386 0xdbc46741c39baa)))) (q (q (q (w 0x3244708db908e6 0x25ec0b286dd16c6 0x1ede48d852300fa 0x1ec3c18d9f12b1) (w 0x1edc38c80ed02ca 0x1ede05a80150a46 0x46c35a808b0291 0x1f84187894f152e)) (q (w 0x13c40280e319aa 0x209c4788977061e 0x4d40908137114e 0x2ae4588404f8222) (w 0x13c38c81311b9e 0x13e05a80150f6e 0xb4c3a3830d0f7d 0x253c37d82d915ee))) (q (q (w 0x13c3088d2c8117 0xd22027c015016a 0x1f436e40b597b6 0x21a41c7852e85a7) (w 0x21aa1c7c52310da 0x1b1c327838f1682 0xdbc1d3879c871f 0x21d443488670f92)) (q (w 0x1846291887310da 0x157c2b0840f0bfd 0x91c006835f06c6 0x1f4600812b1566) (w 0xe3c6b4861103ea 0x2342207c523009e 0xaf40b2461186de 0x103c0fd8a9d060e))))))) (q (q (q (q (q (q (w 0x34e2207c64f1562 0x3004559812b048e 0x103c43581f500fa 0x4ae32a804f071e) (w 0x60e0c181850c2d 0x184c21283c304d1 0x11a418c859b16b2 0x16745a58d831b3a)) (q (w 0x22bc4a787a70d52 0x2d0a1c7c8e311b2 0x291c5e1440f80ea 0x6fa2cdc8f51036) (w 0x107c4e341bf94e2 0xe8443c886916a2 0x1b7619d85d10b5e 0x21e45a88a6710f5))) (q (q (w 0x2d3c60d87ed05b2 0x85c0ff81bf0dba 0x37646a283070612 0x28dc13a80ed0caa) (w 0x9a20dfcab1009e 0x181c30b83830c62 0x150c20f846f0136 0x2394495891f139a)) (q (w 0x2f2426a84d71a2e 0x2c444ac87b30b82 0x16744a1897b16c6 0xe3c4ab41ff8d52) (w 0x1ef21c7c4d90a86 0x4ac0df46dd883e 0x82c0fb8cca837f 0x238c1c788de8417)))) (q (q (q (w 0x124424b8d9d11ba 0x7fe29181ff090e 0x20a44118643102d 0x2d3c58884db1032) (w 0xb9c095820b03fe 0x3aa1c7c1bf054e 0xe3c243849b101a 0x82c17382a703fe)) (q (w 0x193c32a812b037e 0x9a20dfc86b01d7 0x139c33086130b0a 0xb02134c62d13b6) (w 0x1fe40d882df01ba 0x30a46888b2b001e 0xebc1f2826911ea 0xb9c1538b1112b2))) (q (q (w 0x26c47588e91162 0x16744a1854304ea 0x1dac4a786fb0d52 0x2352134c8ed1696) (w 0x23bc13484870caa 0x13c47981bf0416 0x193c075812b1086 0x11cc308891c81d7)) (q (w 0xe0c3da412b905a 0x11cc238885906ea 0x6fe416891d105a 0x2f240df80c91429) (w 0x25645b1894309ae 0xfc4bd86a91622 0x1a8a0dfc08d090e 0xb4c0df426985ae))))) (q (q (q (q (w 0xd9a0dfc01501d6 0x193c0df42d38f76 0x1e2458f8996837f 0x25644a184d307ca) (w 0x37021c7c6a91622 0x5f404545858496 0x3240768acf1b56 0x112045c97b16c6)) (q (w 0x36fa022c62d0622 0x253c3cc86fb1656 0x1846243895907ca 0x281c3558b2b01b1) (w 0x20b4427801d0706 0x26c5e483e5054e 0x2cac60d8806803b 0xf942e08611003a))) (q (q (w 0x1e645b184d509ae 0x25ec58889590df6 0x234243804f129e 0x273200ec0eb037e) (w 0x11641a8715008a 0x17442d787af0769 0x6fe1e583b481b3 0x7206cc5af01b2)) (q (w 0xb64569401d8caa 0x76327801c8797 0x9fc14b82950d0d 0x19cc10887be8b83) (w 0xc445ce89db0cc2 0x1e6437d84e70c5a 0x2c441e0894f0f4e 0x1c3c0e3461192b2)))) (q (q (q (w 0x1f543a3857107fa 0x7940f3840f0f7e 0x184c2dc841b0b46 0x22c412b85c10c2e) (w 0x2afc243884111d2 0x2d2c3b586a90b3a 0x71e47985431136 0x69c4b2836f1185)) (q (w 0x71c07185c18582 0x23bc3fc828105ba 0x30a41c78b2b1a72 0xf041f2861111ea) (w 0x256437d879909a6 0x2104458894f1622 0x121c479889b11da 0x23400a88430b0a))) (q (q (w 0x6c411641c7809e 0xb742e045858496 0x3742c2800f04de 0x2cac10088ef0ff2) (w 0xf9447a8c29071e 0x256430886fb0f32 0x23ac42088b1129e 0x121c479889b11da)) (q (w 0x2ec2007c00b011a 0x3c0e3426f8baa 0x3ac00e804f002a 0xe0c2b9400f8caa) (w 0x253c37d80cc803b 0x3e327800e819b 0x19ca075ccc308dd 0x33fa1c1c66109e6)))))) (q (q (q (q (q (w 0x35ea279c00f188a 0x24f22e0ccc10cfa 0x353c53c86971a76 0x105c303818506aa) (w 0x19845e484cb0712 0x1e9c26982d505ae 0x2c444ac8b0f0f32 0x34f21c4c62d129e)) (q (w 0x8b40c881a7003a 0xe842d281e503ce 0x133416b866b0cb6 0xf944ed83490706) (w 0x1e9c55f876b09a6 0x256411a86fb0f32 0x253c3548b4b1622 0x21644918311173a))) (q (q (w 0x22a448e8911117a 0xb5c2e7401d8712 0x18c417481e70692 0x181c30b85a70b42) (w 0x132c26684170742 0x16743b584d30782 0x2c444ac85430df6 0x24944a786a91696)) (q (w 0x247c42e892b1156 0x1f3200ec5e7003a 0xe46c8438387e6 0x1c5454080b30866) (w 0x133440382c30766 0x20a457b83490996 0x25645a686fb09a6 0xc44489894f1622)))) (q (q (q (w 0x2ac421383891152 0x3ac0464039803a 0x105c1d989cd086e 0x2d8c26984cb099a) (w 0x7401c897b1622 0x13c00784f3002a 0x742798ab8803b 0xe614b8b68803b)) (q (w 0x11c40648a15076d 0x132c26687af082e 0xe3c5888b6309a6 0x1954046848712f6) (w 0x3c0278015003a 0x4d4007c64f09e6 0x23cc4e2859a803b 0x1954173852303fe))) (q (q (w 0x7600782a7003a 0x740e387b31b65 0x14411981a70016 0x19540078057002a) (w 0x210a075c01d1572 0x311c5884045808a 0x3ac022c045023e 0x7455c800f003a)) (q (w 0x27345a6871a803b 0x2ae409b8133024a 0x76007801d0272 0x27344d4841f0a2d) (w 0x23d2075c8430e2a 0x16e418484bd04ce 0x16dc2d88b9f0742 0x1cec500801503ee))))) (q (q (q (q (w 0x311c29787490e96 0x2a6408880eb024e 0x121c6b640eb9562 0x7454c865501d6) (w 0x267a075c00f1562 0x26a418f84ef090e 0x1c6c32a8715139a 0x2a64075812f0276)) (q (w 0x3ae00e8ab1001e 0x745588a99001d 0x2ae400780eb008a 0x5f4308404581d6) (w 0x1c544e686f90e22 0x2ac454c8133106a 0x7407580451572 0x1954601401d801e))) (q (q (w 0x1160078131001e 0x121c00781351911 0x4e40078131008a 0x103c1e34045801e) (w 0x13c04681c71682 0x3c022813f00ae 0x253c58887490caa 0x32243218a3881d7)) (q (w 0x48442187150e22 0x3222075c00f01d6 0x121c04680f509fe 0x3ae022800f01d6) (w 0x34dc1e3885b0fa9 0x1d2400a8c290402 0x49e046894f12b2 0x47c09384650d81)))) (q (q (q (w 0x2ae4005801d009e 0x3ae022800f01d6 0x3ac2e88a9901b1 0x13c00e8ab1001e) (w 0xb0c64282c0803b 0x22c3b0834904ae 0x13a4276830f0df6 0x1c4438d8b11129e)) (q (w 0x44409b8125106a 0x4cc022801d001e 0x2ae432a801d001e 0x1f02007c64f008a) (w 0x2b8400ec17902ee 0x1d9c0af85df01c6 0x4d40b88bb4808b 0x5c40bb8dc88117))) (q (q (w 0x1c6a06cc05102c6 0x11400740eb82e2 0x58c03d811c808b 0x3640e180af023e) (w 0x3e00a800f008a 0x2bba022c0251515 0x1954078816300fe 0x23b428f88ca81b3)) (q (w 0xd6c2eb8730824f 0x23c428f88ce82fb 0x71e28f87d48387 0x7fe624851f17c9) (w 0xc1a133cca91025 0x28ac4e0438983ea 0xb6434e426784ce 0x2f643e6438f8b02)))))))) (q (q (q (q (q (q (q (w 0x97a1e3c3491292 0x2e0c2f0819f0446 0xee427c8b19085a 0x99e16c826684bf) (w 0x1fd2207c1330ec9 0x109e29088cb17ce 0x36465d8ad515e1 0x10cc03e8aee8867)) (q (w 0x195406c8cbb15e2 0x36432a8aea81b3 0x127c25182d281b3 0x157c2b085fe8867) (w 0x13b618f89e8886f 0x95c18489b300c1 0x226a279c307060a 0x234a27fc8970a3e))) (q (q (w 0x1f4228bc8f50a3e 0x147c40d41c7838e 0xf44534459b902e 0x175629c85cf9596) (w 0x2c622ebc5390771 0x188c12f45df96ba 0x97e56f83b91706 0x556565847702a9)) (q (w 0x11ea2f0c5d31595 0x11fc592866505a2 0x7fc27646118772 0x4e45d744ed8a2e) (w 0x28ac18f88ab0c47 0x5b43e0465b8612 0x1a8e0798b908cfb 0xee421b85e11645)))) (q (q (q (w 0x192c27645e188fe 0x129457282d108fe 0x49c06c8ae30772 0x2c6c37f8943107e) (w 0x2b94168847f02d2 0x36457183b9094a 0x328444044ed8a2e 0x5a44f446ab81b2)) (q (w 0x245c6768821063e 0x13e423f8ac10df3 0xb4432683b909f6 0x1cc61dc84a508f6) (w 0x22b239dc51f11dd 0x296c428410b8216 0x2c8c0e1474b931e 0x18cc1ea810b0e96))) (q (q (w 0x280433b89e90c6a 0x199c18f84d30dfa 0x5a458d86ff1286 0x145c565850b0b36) (w 0xb4423f8adb13a6 0xee4252847b0e62 0x70a085c8630d56 0x5a408584ed0bc2)) (q (w 0x274c252847b05a2 0x2b6c565850b0b36 0x218c35587310772 0x13b639d88cc8217) (w 0x212a085c10b1a25 0x39466a45e194ee 0x1cee608815e8e63 0x1d2e1b084311631))))) (q (q (q (q (w 0x2bb45758ad10a75 0x2bba085c3b90216 0x904213476597f6 0x1d9e29088d2884f) (w 0x1f0a3cec48f0fe9 0x1f9a3dac16902e6 0x5cc402467d8cfa 0x297c3e147b78fc2)) (q (w 0x11f23ddcc4b0fca 0x6546e247bd81e6 0x20365dd815e8f93 0x10fc33d837b0f79) (w 0xee457584a306ba 0x234428f88f286f7 0x1ef6251853c8a3f 0x216e1dc810b15d6))) (q (q (w 0x1ef608587bd0771 0x27023bcc2410ef1 0xe3a431c31f0c5a 0x6343e4438f8482) (w 0x2a7431084d08f93 0x1d9c47248678766 0x206429088168ecf 0x26410e806a90d7)) (q (w 0x162c6dd4099812a 0x2bf441f85c70b92 0x19dc33385b91646 0x1bf437f8a011286) (w 0x2c6c2ad86330c6a 0x11ec23f816913d2 0x267429e864b13c6 0x134c085838101b2)))) (q (q (q (w 0x216c1dc84fb10d6 0x13ec435865b0f7a 0x216c3de87670772 0x234210ec3b90a76) (w 0x1aaa436c8e30a42 0x14f41af835b0c22 0xc7c53d87ad1286 0xee426984fb10d6)) (q (w 0x1ef4316885b0216 0xee410e886d0a76 0x1d1210ec7bd0ece 0x2bd410e46119ade) (w 0x42e42d810b0772 0x4210ec31f14b5 0x148444046ab82e6 0x1fda3dec0d91106))) (q (q (w 0x1f7a42dc7f50a42 0x278444b487387b6 0x36402e852101a6 0x87447248758f7a) (w 0x21ee40c88df11c2 0x26b408481df0041 0xee429a80e51342 0xa423e49498216)) (q (w 0x13ca4a6c0f302c6 0x19ec09a816100a6 0x298c27f8a5d129a 0x145c0ff859b08a6) (w 0x2b6c4e98a3106ce 0x14d426980d915c6 0x150c08583cf0772 0x49c276864d0a3e)))))) (q (q (q (q (q (w 0xe3a029caeb0ca2 0x11f21c7c10b07ca 0x42c1dc85350e76 0x1f461e86c689e7) (w 0x3bc1bd8add01b2 0x1944029839109e6 0x14e0858aeb0c9a 0xf94120846d1789)) (q (w 0x129429c437b8216 0x70c23f894688db 0xee416884a10a72 0x2b6c575810b07ca) (w 0x1cee28b80d915c6 0x19ea236c46d0771 0x251e57580ef01e6 0x11b457285d50e75))) (q (q (w 0xee43268651024e 0x2b6c2768aeb0216 0xe3c48c405380a6 0x90434e8ccf06f6) (w 0x3e44f1810b07ca 0x1c621bdc17301b2 0x2d921c7c131026a 0x2b4425044ed83ea)) (q (w 0x1cee08583b9080e 0x1f844cfc16d14bd 0x13d427d8c69104e 0x26ce08583b909a6) (w 0xc2454f812502a5 0x31a41e987b710ae 0x11fc252849f1596 0xb3467d89b30bae)))) (q (q (q (w 0xee439d888f124e 0x14c326810b01b2 0x13ec4cf882082a7 0x22824cfc3b909a6) (w 0x2e5418489c58c46 0x11fc3ff817310ae 0x1f6c4cf853908da 0x193450e840d19da)) (q (w 0x6740d0890f1586 0x3641dc81530346 0x24a20a9c0530216 0x14c0a989170e76) (w 0x14e423b85de82a7 0x14c4cc83b888ef 0x11e623c815e8e77 0x278c1bd87b50f75))) (q (q (w 0xe4427980e508f6 0x13d427d8ad118d2 0x42c06c83b909a6 0x42c1dc847700a6) (w 0x1944326815300a6 0x11de363887886f7 0x10446c686a30bc1 0x179c1bd835f06c6)) (q (w 0x54e029810b02a6 0x10d421685cf04bd 0x54c27c86e90bbe 0x54e029810b0772) (w 0x2bba12fc31f0ef1 0x97c57d437b8d8e 0x1d9c56f8c6915fa 0xf944358af915da))))) (q (q (q (q (w 0x13e408584d302a6 0x14c1dc84fb09ea 0x119e233889684bf 0x114425780e113ad) (w 0x2bc429085d715e6 0x4e4099813700ba 0x3641dc85df0e76 0x97c02984b10216)) (q (w 0x1d2a029c15315da 0x1934575415395a2 0x166c6b981c684bf 0x7fc4e0816902e6) (w 0x42c1dc831104be 0x13fc56d851709a6 0x71e06c8ae305a2 0x1ed402e864b084d))) (q (q (w 0x31a43268afd15f6 0x11ec08580d915be 0x109e1dc84fb09ea 0x109e213864d15d9) (w 0x2b7c4948cfb1365 0x166e08583b909ea 0x16c42d780f300b5 0x14c2a78a7709e6)) (q (w 0x42c1dc8ad10722 0x21ac43a886c80b7 0x290c5d5805a8bbf 0xf1c3dd87010482) (w 0xf94634859b0f6a 0x278c23d84d30216 0xee427a84fb01b2 0x20840b4826680b7)))) (q (q (q (w 0x177c02d891719da 0x71c27d84d3084e 0x119a02dc3b908f6 0x174436852105a2) (w 0x71e06c87bd0ece 0x57c2d9811114c1 0x343c30980c90a82 0x1e6437586a11496)) (q (w 0x11fc24f86650f42 0x147c0ff82630bae 0x42c1dc82d104be 0x2bac572805b00a6) (w 0x13fc06c8ae315b6 0x79462d8aee84cf 0x4cc09b8a931472 0x2bb41dc89990222))) (q (q (w 0x5a44f681a70a42 0xf1e3de82d101a6 0x29e57680a70771 0x1d9c05383c710d5) (w 0x193402e8521112e 0x216c06c805b04ce 0x196c42b40a78c9a 0xf1e54988131152)) (q (w 0x20ac455883b1255 0x1ed40f283c71126 0x25b463483d10b6a 0x49423f849f1596) (w 0xee44cc85390222 0x16c13380530216 0x3644f180a7038e 0x132c05680c4838f))))))) (q (q (q (q (q (w 0x11fc37c812502a2 0x6841b283350a72 0xee44f181c70346 0x16c13380a701b2) (w 0x1ffc0aa85d6814f 0x14c1dc80a710b6 0x2b8202dc05b04ce 0x262430840a7826a)) (q (w 0x943268be101ee 0x188c0af81610aa2 0x2b6029813901b2 0x2bb4218896d0bad) (w 0x2b432684cb099a 0x16c085825f0272 0x31654e8160815b 0x253433d81519532))) (q (q (w 0x16040e18adf08a6 0x49c4b785b914ea 0xf3c52e86510a9e 0x42c1dc84d30a6a) (w 0xb4456d8aeb00a6 0x2b72093c0d915c6 0x2b2c4b683d11432 0x14c08583b9093e)) (q (w 0x49c2eb8adb15d6 0x16c28b8ae503fe 0x7ec0c44127815a 0x14c06c8071060e) (w 0x31a40fb808080e3 0x3bc0588aed060e 0x58401280710016 0xee427a862302be)))) (q (q (q (w 0x2c602981390216 0x132c1dc84790a71 0x2bb44cc41558272 0x49c09c80b102aa) (w 0x16e02d83b9015a 0x2b7c25084611291 0x342056c3b90216 0x153c2368ae7076a)) (q (w 0x14c0b1815f00a2 0x2b407283b9094a 0x2b602d8aeb15b6 0x65a058c46d00b5) (w 0x252423e814b0052 0x58c0af80510986 0xee425280e517fa 0xdea058c05b0162))) (q (q (w 0x34605680b1026e 0x2b4058876500b5 0x49c0688a38824f 0x364058805d0a42) (w 0x346056805b17fa 0x14c09b886702c1 0x57c070807115e2 0x34409c86231416)) (q (w 0x16e02d80ad0162 0x42a038c35515ad 0x2b602d83b90baa 0xe442798151128d) (w 0x97c05689d30a9e 0x14c02d810b0772 0x2b7a058cadb15d6 0x1ba408587890c76))))) (q (q (q (q (w 0xee402d805309f2 0x2c1c3a1862881a3 0x18ec2188a570b52 0x4e409984af13fe) (w 0x193457985391332 0x2c427c86e901b2 0x49e1dc805b00a6 0x16c27c86e90159)) (q (w 0x2b605881270772 0x225c6878a1b13cd 0xb4429080d30612 0x4e422d805d160e) (w 0x14e44cc83670222 0x216c436835715e6 0x1ba406c80ad0f7a 0x16c02980b109f2))) (q (q (w 0x2cd2056c1270772 0x27bc4b6817d0c3a 0x2bcc29c8c830822 0x42c06881271752) (w 0x14c05884f90dd2 0x2b2029c3b900b6 0x13e4374805313aa 0x14e02d83b90162)) (q (w 0x204a02dc7b50cf9 0x23d2056c7f102d2 0x2c649288d3179e 0x34646281790fa1) (w 0x1f7a06cc1790fa9 0x14c5ce410b82f2 0x54602987a2824f 0x5a440d4155979e)))) (q (w 0xbb452d41c38ff2 0x1d043d385a5179e 0x2cec4bd894f0eda 0x71e1d380530b76) (w 0x28c20ffc1771005 0x42c47e425f937a 0x1fec0b987d68217 0x1d803a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,1035928528602538078),(8,657604719695413264),(10,1425502),(11,3813882065134531181969828853543102339344777250),(12,14020088509202183315548),(14,123155504037921),(16,114910240563337),(23,891813343278465159),(25,84628054184646193696653329),(26,76473524199153047258488986),(28,139102986346675),(34,70729023424472431063023751),(39,8855473083909187313758),(41,95),(45,85772108693537),(46,117660227911766),(47,673463561658729272781293338635),(48,13651113095330943262770),(55,65289816507438526236926088),(56,32040297801453765893636102),(69,842258351462817825),(70,14362820694),(72,118207634554904),(73,68917073743762316250554513),(76,62871669594184056575180936),(81,52174511276858908223245567086349860904),(82,8929066404872709161106),(83,12550545547),(86,837755302798901281),(88,104581381609640741120475162),(90,114859759342606276786298912),(92,950362888018804883),(93,6936804533559882047509),(95,2028448957264014187371640995880978),(97,4243174508307478405146),(98,129207784128651),(102,9335043344898007171104),(104,123154966626337),(108,981863890114265121),(111,534855083523260583858530238600),(116,111829918476942290041921591),(117,5756041752418271895585),(129,8117544759873340907660),(133,1053965467771551777),(135,557138306461838821665126088838),(141,3579091738697773875229),(142,85771571437601),(147,68723436552224),(149,846824135369212455401122619414),(161,262473513392650549699564290058),(165,121508115734677),(168,347),(169,73450877644759643230740680),(170,481935743771074586),(171,1013427026764472460),(190,9335151508814030446797),(193,203417369329699),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,194621209362531),(214,1324087979945549830),(215,1324114368224616454),(217,792729753027199111),(222,819750800968704134),(223,121510666264714),(224,1035927981128999046),(225,981870490875019297),(227,37783101309053563839307835),(228,1139543212648243401),(232,8486322025257252348046),(236,101716571013289),(237,123709017530457),(238,1049464069583937707),(244,8892380107599735521449),(245,1342104577746755594),(246,1342130966025822218),(254,226503153811488),(255,1053925882802741281),(256,1053944578930204810),(261,71031291808897980798419078),(263,212523165492200682788326650029407069528578917757329434),(266,113647882516860699668856888),(270,14020088508102268911645),(272,66498447057536491931697290),(289,277328793864097631546246447120),(295,8929215044004330766538),(296,175933739204640),(303,8892357587952935305373),(308,175924612169745),(309,623994626214584604382704558251),(311,1085496718249025709),(315,1094477526070542490),(317,175925887426592),(318,1089971177462849682),(319,1089973376486105234),(325,819741454247182390),(328,126034796609696959604080660),(329,102816753819818),(336,1085489020795486384),(338,9335156008563756302517),(341,12322848430735546228806),(347,846779546699489450),(355,15089887043596923011106),(361,76473450457222096153608392),(365,125359158403281),(369,12416630936),(370,9335119983615363580048),(375,7505387856700126030729720984199195),(379,423370803921633306),(382,15101296729),(398,500916249433730844048614312445708524388418),(400,63144820480375838162978865977171083298),(401,2515266397298923014271456770277404),(408,1139514620849135674),(411,138551150198940),(412,436900844592824345),(418,108211921663782136048042022),(427,8929282601297611768013),(428,14794739153262386675778),(438,117653515804689),(443,12027664488512367419398),(444,13577366650333038239821),(449,6862837367098044964922),(452,842270998598467723),(455,1080966725309087856),(460,131957033410728),(462,131957033476264),(466,8892389116998885998797),(471,1630361895557636173),(472,1139539913509396685),(477,1163291),(482,1058448728716075162),(485,206715971362841),(486,129207784546474),(491,96768768483371),(493,1657386792259280913),(517,1085494517279621265),(519,120960977641619),(521,131956429430928),(522,12987016787981905813536),(526,132506990485680),(528,100949254004974105169363023),(529,916177787583101432530488442964),(532,12470512451469814947858),(533,12470512453668838203410),(537,626470506145563418837789630672),(539,16175112400),(541,995413179554291858),(542,73148646149317537614151818),(550,94018647244934),(556,995412625906122888),(564,1135040161366581334),(571,133051242864754),(585,1010193227901060130431339872281),(592,1085492869623152855),(595,123708548259985),(598,123159866687693),(601,1540282755446235158),(603,1085492869623152852),(608,1441220607819079721),(611,130306826453197),(612,990912328102002771),(630,69520134529876093897367686),(638,9335142492817742848157),(643,623994928077041559123224412220),(648,1139536064882999453),(649,9335115476167445512380),(652,106394769987741230205427744),(653,1585320400450560032),(654,827014676888993628745944915982),(658,1139543212648308937),(660,1441220604195176480),(674,194620672491619),(675,194621209395299),(676,16242262243),(677,1441220604195110944),(678,15705358563),(679,1859799),(680,16443482301),(691,16617195862012337906097615703833329682),(705,1228939),(706,1085468127255675049),(710,33853797224871842992676870),(714,128108541313192),(715,5608467799828595417175),(718,3449203),(725,30225285546889652440727562),(736,9335137990317962666160),(738,73148646153823890047664332),(741,277331515939561726010775109666),(742,139103322202328),(743,626470808303217832652583919825),(748,1139539913106366621),(753,76171219020333934464827560),(754,9298240006267967209642),(759,4169401061505166147616),(771,522480785271013458),(773,599231896087867832412541731028),(778,1878064824006098994),(780,522465939313393689),(781,9298244509318241714380),(783,1139540462862180509),(791,76473450479742294387597524),(796,113652751979875015265288244),(799,15101296721),(801,4243215057748501389391),(802,76473487395749536770457777),(803,134706416484532),(804,51680335159311),(824,2329668603827925542803029412029136331589442111276283396130),(836,3539038),(837,14351864145614343323654),(838,14698127502),(839,14499438098204019736582),(840,14315123789751604543522),(841,14942159955973048975366),(842,1139543762806472877),(843,15089887040847405711394),(844,80273879416966),(845,175925551824928),(846,4169432579003828797472),(847,2810167),(848,3547451),(849,14429593735),(850,96217401974833),(851,3547409),(852,3440734),(853,5387097863744825597977),(855,3449113),(856,3547417),(857,1693410641006223415),(859,3514653),(860,3547421),(861,3318049),(862,14499591230488700059682),(863,4612194984015730294826),(864,12483747926),(865,14499591248083033849922),(866,3187043),(867,11745312907),(868,3186983),(870,7708172398800109287982643586490397),(872,14429692051),(873,3186987),(875,846779544618852499),(877,76473487373228242582012104),(878,111829881547431942942285874),(879,139103322202320),(880,3187015),(881,3383607),(883,3449143),(884,16980418780),(885,3547447),(886,1612416766616289350),(887,3121467),(888,96218610016391),(889,232760536037143348928926007322),(890,423388948615282714),(891,963870386016690230),(897,67133518563449852033142546417290903586),(898,3547457),(899,3219795),(900,35062427860563494133235744),(901,14647165200672710262850),(902,487301631484064890391735115939970007236679),(903,14942313105852063088706),(904,1035908187906162790),(905,15052993570294320398402),(906,1089951383434608754),(907,15089945614031377539106),(908,1080944184179867760),(909,702641815480746012),(910,1612345298024587305),(911,1859767),(912,129204361674891),(913,1013427577862815896),(914,12013748371),(915,2744641),(916,3187027),(917,1053922586415644778),(918,9335137998015148269772),(920,118209245290641),(922,2028466290842674116885172300431366),(923,139104060383445),(926,3416411),(927,13624287371),(928,3514715),(930,1094477525197996179),(931,57180913598520),(934,916151800327122249307646722098),(935,1058466323049701515),(936,14942313108601580388418),(937,8265105198911530434592),(938,11585118278274758623261),(941,436900847076179993),(942,132506252288153),(943,13208332681419164295238),(944,423371354281492506),(945,1139544311153205436),(948,1062978719373934731),(949,3416427),(950,3481963),(951,103375480398456633684475911),(952,13355924648406880313355),(953,117658281517142),(954,4612208498113818460254),(957,508960090381549647),(958,139102985822269),(959,1026919683100868776),(960,4612194984016132948048),(961,131951059804241),(962,8892393616199057277072),(963,55616786497414924738887814),(964,1139544862318485724),(969,226507180802136),(971,1441184320109936669),(973,423386197420032025),(974,83568857112654),(975,9335151511563212128465),(978,481935743771099215),(980,83572481417240),(981,1657386792527913008),(983,1139543762806735053),(985,563003285842886688),(986,85771570913305),(987,1080947483117223969),(988,76473487395749536770457772),(991,259998541189180248672323338274),(995,7896026202252887867535),(996,9298240006262598221958),(1013,684627416971264024),(1030,98416626581638),(1046,12618090910408166268950),(1047,931043344219136124505633226825),(1048,819735405792378934),(1050,837749804301860922),(1051,86321730314382),(1053,34758794281953104350126106),(1055,1693415589211209784),(1057,981864992377716826),(1059,1058448728581857422),(1061,125903880405126),(1063,12618090910408166268998),(1065,4612194984015461744688),(1067,4612203980767074123808),(1071,1135006073687965820),(1073,4612203982965828747293),(1079,1139544312226742453),(1080,423371354281426970),(1081,111229809129352856005836879),(1085,940910601039015845912944279638),(1100,1008923976758140986),(1174,1062978719844114637),(1175,4169401061505166336032),(1176,196819561537603),(1177,196819561537571),(1178,12282175630),(1179,309520375071023889232731373602),(1180,871585958027008477619062292512),(1181,1035951067181686880),(1182,51681073430560),(1183,106394327247843223942168608),(1184,4169450593402606714912),(1185,3449209),(1186,3088705),(1189,35062427860561294573109280),(1191,3383390),(1192,10336018567),(1193,104575551798932480008347677),(1194,63777983365176),(1195,436900847076114464),(1196,436900846807679008),(1197,1612350795918622790),(1198,3383611),(1199,10336018579),(1200,2028448957264014187371642338213922),(1201,3481959),(1202,4243233078744483151910),(1203,13872960449809457414240),(1204,522479686094930008),(1205,226507180802104),(1207,1062978719844090060),(1208,14020088505352482938909),(1209,1058448728514674830),(1210,2515288693821595256373964144181282),(1211,8855419025868775497821),(1212,10537296014),(1213,3506270),(1214,423369154989801494),(1215,1080949679992578107),(1216,10134642830),(1217,1204366),(1218,4280068011299847987225),(1219,124523528821368309623947296),(1220,1094477525801844870),(1221,170427993702438),(1222,1441220604195176496),(1223,309519165997612314212440637474),(1224,1062978716488294539),(1225,9335151511563212128460),(1226,2629947),(1227,1139543212648366288),(1228,1026944424864342170),(1229,1139543212648317130),(1230,123709018415257),(1232,14429659278),(1233,14429667481),(1234,1058448728715903115),(1235,84672663699510),(1236,963850593868234838),(1237,1139543212648169648),(1238,1013428123927216264),(1239,1134987380043858044),(1240,819735406127923254),(1242,132506252443793),(1243,2892097),(1244,9003105606939358675099),(1245,3481935),(1246,132506252411081),(1247,3514703),(1248,4612208486565724749856),(1249,4612203982415536037905),(1250,125908779761722),(1252,3416379),(1253,3121499),(1254,1134987379708313724),(1255,1008886590141939808),(1256,837755852756664378),(1257,1139536065151606984),(1258,9335142497766283632793),(1260,842269349196734606),(1261,175930249486368),(1262,138546317779022),(1263,7822338331537795268742),(1265,12215058489),(1266,1026919682631098536),(1267,11585073225236054728730),(1268,522465939313590304),(1269,2629943),(1272,3449175),(1273,3383639),(1274,3088727),(1275,76473524289237686672859340),(1276,117659958689849),(1277,1139536064883155144),(1278,1008923976489705526),(1279,1139544312227045589),(1280,3416445),(1281,123157516910649),(1282,963869287847886934),(1283,14315123807345938333762),(1284,16980418748),(1285,12550611091),(1286,120409073827982),(1287,7651115062),(1288,102814740168794),(1289,1058448728581857446),(1291,102816082477195),(1292,1062978718233223343),(1294,1089970077414260850),(1295,14698070163),(1296,103366643826845),(1297,2842967),(1298,1896072624640409638),(1299,8486484121853924925523),(1300,8929260079443331440723),(1301,138548934582331),(1302,1035930179346415677),(1303,1089973374874959933),(1304,1026944424931295389),(1305,1135035759427665981),(1306,1612350795918393382),(1308,80273610948686),(1309,8634085096041432768608),(1310,1085497268004847784),(1311,125909115543766),(1312,132505715417264),(1313,3481969),(1314,963872585039945786),(1315,1135030266030686301),(1316,851283146058317978),(1318,76171219020309195453202601),(1319,12416630957),(1320,1053962723422060682),(1321,1666400589322010674),(1322,1400971),(1324,13651108582383788974135),(1325,14020088508102268911676),(1326,14429937811),(1330,10537320595),(1332,1139543762471190745),(1333,8929287095548503801968),(1334,14429339750),(1335,7651246166),(1337,4612208495364770594872),(1339,14698602643),(1340,15089999657227509891106),(1341,1711436585595797564),(1342,2028448957264014187361744988487686),(1343,12322888959833724805134),(1344,1089950282312065105),(1345,102816485294234),(1346,1693417238075727897),(1347,3416435),(1348,1008926723457204320),(1349,8633913992245169733770),(1350,1058448728514478215),(1351,1139543212648317098),(1352,1445688469694529562),(1354,111230510303786039700488240),(1355,436900844861259805),(1356,129207784136843),(1357,1139536065151566024),(1358,129207784038539),(1360,14020088509200706527261),(1361,990912328639144083),(1362,139104060407989),(1363,14429569159),(1364,1261591),(1365,15705268371),(1366,842269349196808334),(1367,10335928343),(1368,16242229475),(1369,96218677321870),(1370,8633913992245169840270),(1371,16617114724944771795730637837180223498),(1373,8117522241875204046988),(1374,13577366650333239574576),(1375,3449191),(1377,819754099772031033),(1378,1080963428250878096),(1379,8892393619499203035336),(1380,1103507267595632840),(1381,1026944424662982860),(1382,851282596235452572),(1384,1026944424931451080),(1385,1693417237404647449),(1386,14698004619),(1388,1914089222441615402),(1391,1085492869623087313),(1392,10335953035),(1396,123709421101208),(1401,15101296841),(1407,8633913992795529773222),(1408,123708816728209),(1409,70729023460506727251017897),(1410,1666400589322141778),(1411,1139544861244612796),(1412,819733753773039670),(1413,66196437098682903925309578),(1414,1053937981860438159),(1415,563013181648863288),(1416,436900847076180000),(1417,51680737886240),(1418,1049465718582927530),(1419,2312442300053332916468614301057042),(1420,1053963273782313164),(1421,1441220603993653277),(1422,120409141239986),(1424,13356005721448725102666),(1425,8892393607395178643488),(1426,1026944424662892697),(1427,132502963167313),(1428,132505110650929),(1429,113650834045464181846835225),(1430,792729752825897095),(1431,134702725243050),(1432,96768768655505),(1433,900821639964467334),(1435,9335137998564903846064),(1436,86321730297995),(1437,3473502),(1438,1228815),(1439,409871001766641678),(1442,13577312604388730871887),(1443,30225396254380090508771338),(1444,1058449279075868826),(1445,3407966),(1449,13873608931871713525801),(1450,120960976576539),(1451,563013181648896060),(1452,563013732344250460),(1453,12282085511),(1455,123709823844433),(1456,1085463729074946190),(1457,3514711),(1458,8486322025257252274310),(1459,71032878224384719387189382),(1461,123314123386407213708361757),(1462,1085463728604979342),(1463,37783211930970660580843549),(1464,15101263953),(1465,2535581007851665260734022372622370),(1466,8929070911221921120426),(1467,221207),(1468,103366643761309),(1469,981868841540862042),(1470,12550643854),(1471,73753109108664451860971698),(1472,792729753094414482),(1473,1139543762471190740),(1474,122105197364106410166902818),(1475,842273196279382070),(1476,2028466291749552967052931537059858),(1477,9335137998015014060236),(1478,1058470171877130378),(1479,2271889873848535090615370251567138),(1481,1094478076094660755),(1483,1049465169229701254),(1484,1040428282691272873),(1485,1085496718383251629),(1487,103366643761299),(1488,1139543212648267957),(1489,96218677100583),(1490,103366642786331),(1491,1135026960717471834),(1492,1026944424863801489),(1494,282280555275775397087943393298),(1495,12617998490),(1497,896344759033901351275193958474),(1498,842258351731556380),(1499,1135011021960085660),(1501,98416425255046),(1502,8929066404873044705419),(1503,788210208669253766),(1504,981902926401323098),(1507,1139542662825058485),(1509,10066550799),(1510,810742502202146832),(1511,12765628834750780792858),(1512,129206173646957),(1513,11437499272096421175334),(1514,76171182131347188388020378),(1515,1008885488952279121),(1518,1657439569421631536),(1519,73148092724462484783751307),(1520,963870386017198219),(1521,1089992620221554834),(1524,8043744255183340355613),(1525,1008892086827352125),(1526,12550643862),(1527,1085496717980590253),(1528,19949416044135956002979846),(1529,13208332681419566997542),(1530,8412526042313250930856),(1531,1080962878159519856),(1532,120409074057386),(1533,11745304711),(1534,14698094739),(1535,71333338764784021524627473),(1536,102816149790859),(1538,71333560152741101678542877),(1539,842269349062525062),(1540,6936818041062713081990),(1541,103366643761291),(1542,846779546095444138),(1543,846779546095444141),(1544,133055739748507),(1545,9298244509318241452204),(1546,102814606057614),(1547,99517547561103),(1548,846779546565034131),(1549,12282183833),(1550,1085463729074913426),(1551,986399381686542483),(1552,12282388627),(1553,1134992874514653275),(1554,76473487157030168680571050),(1555,6862977020473640075402),(1556,1139543212312354989),(1557,1008891537675518010),(1558,6641602578040726118458),(1559,14429905038),(1560,76171255940778802958499896),(1561,8892375604000980631728),(1562,1139543212648366256),(1563,12322906976431257542726),(1564,1080992561818869838),(1565,827014675118119710667733123086),(1566,69519950030899164897984651),(1567,1053944578930204827),(1568,96217066496016),(1569,120409141239978),(1574,2028466291749516073564784185065478),(1575,9298172442927037055132),(1576,9335151511563211866284),(1577,12550791307),(1578,8670987648018593210506),(1579,1058470170803527855),(1580,8670811983991209574535),(1581,96218677297287),(1582,73753441168072177142382770),(1583,9003105586046356021395),(1584,842274297670394003),(1585,15100256345),(1586,68916778546300497022845068),(1587,64684505060910222651138134),(1588,1026944424327389329),(1589,96768768532615),(1590,481935193277063182),(1591,96768768688143),(1592,8892357587952868196564),(1593,100948885029553636389298190),(1594,990912328639144093),(1595,1139544860908757149),(1596,83568655515672),(1597,1693417239149862968),(1598,8855378519866314449039),(1599,123155503587415),(1600,123159664853081),(1602,120407731691654),(1603,963853889651286094),(1605,96768768655499),(1606,626471413208890032881357258924),(1607,76171255940843674144538680),(1608,1085492869622997145),(1609,128104850071694),(1610,100616790794378),(1611,6936818041062713122950),(1612,124528694319546960622256176),(1613,1026944424796725402),(1614,1026944424528707788),(1615,8412728729038447386839),(1617,84122774093878),(1618,10268844167),(1619,1080994218401956011),(1621,120406858768467),(1622,810742502202245148),(1623,13208386729564038815782),(1624,85768417165345),(1625,1134986279256858705),(1626,9297861653862831333457),(1627,8744810635517526139046),(1628,119860794843274),(1629,14698340499),(1630,100616522383502),(1631,15772459226),(1632,16175112368),(1634,72846488521905530851418279),(1635,12282208403),(1636,792729752087707787),(1638,15100256337),(1639,1135033558256984169),(1640,11745337483),(1641,91819288445062),(1642,11745280145),(1643,824254949210833034),(1644,111829881506892948957519927),(1645,1089997561312190569),(1646,564555066033151200969620537478),(1647,14698274955),(1648,846818694760842776950768074774),(1649,13355924648408021327914),(1650,1058449279075877039),(1651,842257802512646278),(1652,13651113095330339184727),(1653,8412728729038313152669),(1655,9298248983227028275317),(1656,1062978719843836079),(1657,124806650757288),(1658,8412557571359201657000),(1659,1026919682631073959),(1660,1089950282312196177),(1662,8929206002164486258781),(1664,990912328102273181),(1665,594245071879327059109264850984),(1666,68915671624569631903293594),(1667,1657454966879428712),(1668,18777373921608059924081185396179214370),(1669,12618090910408098652182),(1670,8080516174183870578843),(1671,11437499272096421175318),(1674,1053941280395296874),(1676,98967590600782),(1677,1008926170479853643),(1678,96768767647783),(1679,8264979098121628237856),(1680,67707889381477186628796509),(1681,8265105214309727010905),(1682,47153494062834282639663137),(1683,702645114417979425),(1684,66498447197157976588845200),(1685,70729023428980979902242951),(1686,1080947480969617441),(1687,1035926881885814886),(1688,94911671576630870917136428),(1689,96723363782084074471358512),(1690,1103501220080320664),(1691,132502896590993),(1692,981883686357368922),(1694,122408351372412926619615298),(1695,8855473044873370263623),(1696,72541305245629223845724248),(1697,12617998493),(1699,8744598960837414461610),(1700,1630397080600928330),(1701,62476231102966383782455475327660859426),(1702,1134990677303369817),(1703,123315045737123898500644930),(1704,1012749804700512950003582697506),(1705,1058470171944280203),(1706,11806880077555700301856),(1707,102816082534545),(1708,837753100084912186),(1709,1324114368224616471),(1710,940945655644488539370343047216),(1711,10537345171),(1712,11745312913),(1713,1058442681200525451),(1714,1914089222441812010),(1716,10537279627),(1717,7895994673756424454230),(1720,8892294512816187367510),(1722,8412728726288996737169),(1723,1026944424595398801),(1724,594280737478681213074479448120),(1726,1049465169229701263),(1727,9298122867041077305433),(1728,10884029392041627942946),(1730,508963389050650680),(1731,4612208498113751269468),(1732,8855401009271242760281),(1733,7895909108658951888924),(1734,14698029195),(1735,12282110087),(1737,111230030877649032968880176),(1738,1067478468093370536),(1739,8634085101539662078048),(1740,8855450582957910327440),(1742,1135030265761988697),(1744,1085492869623152793),(1745,8486484108109022879815),(1746,6937153602757642903437406078885910),(1747,13577366650333239762992),(1748,100949475365900790123339790),(1749,1540348726613663766),(1750,842273747645841542),(1751,1080947480969551959),(1752,1035945572240769113),(1754,2129908049421764597128621059309602),(1755,30225912763214154443350056),(1756,1080987070233444441),(1758,120407731585158),(1761,1058442681200550027),(1765,788210208736026657),(1768,837753100084658209),(1769,594267742928275589939755794544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f2133c177139d 0x6a415942ed8812 0x35a43954335859e 0x296c4e58bce86f7) (w 0xf1e029894e8773 0x23fa1e7c05312ad 0xe9c59044279b2e 0x119e2c083da8863)) (q (w 0x23f2236c2351981 0x1cc04a41ff83fe 0x102e126840a88f3 0x1a4223dc5d10839) (w 0x5b43ea44c385aa 0x13fe25189d289e7 0x32c43bd8171104d 0xd3228bc0531622))) (q (q (w 0x14c00a451f93c6 0x1fac05387c0802b 0x1ed2290c16902da 0x1f9c38d813515c2) (w 0x1dc02d45218a42 0x297429080f302c6 0x9cc0f7877e8a43 0x2cb22cdc3050606)) (q (w 0x92c0d945a98376 0x109e21389028b67 0xd2411a83091819 0x5c447f45d5869a) (w 0x14c37a45d7904e 0x17861e387488bbf 0x28242e88513158d 0x2a8437787548c23)))) (q (q (q (w 0x188e02987088c3b 0x14ca237c05308dd 0x14c297453380a6 0x12f602984bc8a5f) (w 0x12e225dc0530975 0x14c29844b980a6 0x14b6029852c8a63 0x11d2239c05308e5)) (q (w 0x14c238447580a6 0x12fe02984be88e3 0xf7a31dc053130d 0x14c1f043df80a6) (w 0xf7602983dc87c3 0x2c421f1c05307c5 0x14c587465b80a6 0x19f6029897c8cf7))) (q (q (w 0x2dba377c0530f35 0x14c4aa46f580a6 0x1c0602987748df3 0x1aa2344c0530d11) (w 0x14c5a546a980a6 0x1cee029897a8e13 0x26123a1c0531675 0x14c17b474b80a6)) (q (w 0x1b3602986cc85ef 0x2562155c0530555 0x14c4a9475580a6 0x1d9e02987808ecb) (w 0x181a3bac05312c9 0x14c4a5460780a6 0x1d6e029875a8ef3 0x25a219cc0530671))))) (q (q (q (q (w 0x14c61d477b80a6 0x1e6e0298b588f03 0x1d823d0c05316ad 0x14c379476180a6) (w 0x1e8e0298b128de7 0x214a35fc0530d7d 0x14c49e47b580a6 0x46e029811a8f77)) (q (w 0x21c2324c0530c91 0x14c25947bd80a6 0x214e029893e8967 0x30a42dc053152d) (w 0x14c64740c380a6 0x21ae0298d8490cf 0x361a436c0531861 0x14c283487180a6))) (q (q (w 0x21d60298da48a0f 0x35e248bc05318e5 0x14c49c493d80a6 0x1d1e02987469273) (w 0x36aa49fc0531a81 0x14c007494780a6 0x4ae029812a801f 0x24ba027c053009d)) (q (w 0x14c2f7492f80a6 0x14e02980cc8bdf 0xae40c580250465 0x8bc00a402584ea) (w 0x11ca4a4c06d019b 0x91c00a494b96c6 0x1bce08b86f2929b 0x7024a7c5fd0a79)))) (q (q (q (w 0x8ba4a9c22f004e 0x237a4aac22d1afa 0x524abc3a70a3a 0x3bc0b1495999aa) (w 0x25a6150853c92cb 0x25b6495831f1051 0x2d24bdc12f1a09 0x2d66a7869714f2)) (q (w 0x25f60af811f0e29 0x41a4c2cb39194a 0x1cc38a49879482 0x26143f1499f80ee) (w 0x201c0b8882902f2 0x35a438a49b382ee 0x26cc4e3c0db01c2 0x5e440388290fc6))) (q (q (w 0x1c524d9c17702e2 0x21e24e5c0e101b6 0x335443c49d780f6 0x27b6150853a93c3) (w 0x21e24f7c07d16c1 0x41a50ac71517f6 0x26920a5c5390296 0xf1c3d349a5826a)) (q (w 0x1f8a51bc6771437 0x20a4255816d05da 0x2404489850d13a6 0x1e9c1904a4b9366) (w 0xc4434483c70e0a 0x248c12b89a494af 0x224416687b50cfa 0x57c60d80c91396)))))) (q (q (q (q (q (w 0x244452b88a90246 0x24ac2698859117a 0x249c1208a4b0702 0x5b44148a310eba) (w 0xf944d989011226 0x5b44148a31133a 0x1f8c4d989011226 0x26164e3898494bf)) (q (w 0xf1c3d38bd112e1 0x23cc1dc88a91246 0x1cfc0888057026a 0xc7c2698ae11b1a) (w 0x24ac52f89851052 0x272c4f043b99496 0xee64688a5f0772 0xf54301824d10f1))) (q (q (w 0x249c206853d164a 0x24044898a5f0772 0x2c66443b99366 0x24044898ba88e7f) (w 0x1a224b8c3b91366 0xf4c08149858e0a 0x25c43f1816d1052 0xee429c8913164a)) (q (w 0x240429d89b31202 0x2852081c3b91366 0x20a40818121023e 0x40e4b887e302da) (w 0x35840578c6b0e29 0x201c0b987e319aa 0xee643c82350206 0x24e286832f0125)))) (q (q (q (w 0x24ac1888a911319 0x9240f28a1d0126 0x31ac1658233184e 0x44438a88910056) (w 0x35840578cd71152 0x5403d8cd51aae 0x5a441489130772 0x40c40381730fc6)) (q (w 0x11e2049c9b31202 0x14d41cf809300c6 0x5a44148d771462 0x40c40381730fc6) (w 0xee648989b31202 0x24c0318121029d 0xee429d8c6908ba 0x5a43f188291aee))) (q (q (w 0x2404081880702e6 0x2aca031c9131366 0x19441bf409383ee 0x2bc38a410388fa) (w 0xee6106869686ff 0xd341a481c514f1 0x285c15e89a488f3 0x133215ec71f18aa)) (q (w 0x2cc52849718272 0x2d924e3c13b1367 0x2ab400649e183ee 0x12e250ac1f51566) (w 0x177a525c7330e7a 0x92c00a4a5f883e 0xe942c882d294c3 0xb4e1ad83610806))))) (q (q (q (q (w 0x12fa0f4c1e90c5d 0x2b4429c43a5883e 0x340048cdc94c7 0x254e4a9822c801b) (w 0x52533c263114d 0x1d045e74a71849a 0x18a438f8c5c94eb 0x2a5e28487ae9527)) (q (w 0x14e254fcc690a75 0xbb454d4aa18a1a 0x31e063810685db 0x2a6a55cc32d1a85) (w 0x74400a4a9b937a 0x2b3e125800c9583 0x7f230fc5dd0c3d 0x107c23a41fd878e))) (q (q (w 0xd9c4fd840e95af 0x22743cb881c881f 0x2b6e4c2834893f7 0x25ba56ec5d10a25) (w 0x303a1e4c5af0792 0xb643fa4ae1848e 0x2b960fb85d495c7 0x1e8a573c2410be9)) (q (w 0x2d8c23a4aeb8482 0x2bbe50d867295db 0x1c224abc95707bd 0x2bc620f86158c2a) (w 0x52393c72707bd 0x2e6c5024af595ca 0x35c41168b990aee 0x29c4d44af783ee)))) (q (q (q (w 0x5a43fb8a0b194a 0x355c43440a7811a 0x29e0538819011a 0x368256ccad90e85) (w 0x1f4a57cc75d1462 0x319a053c0a706da 0x23c632436d8652 0x2bee2c88604811f)) (q (w 0x31e1ae8397018d 0x1d0a014c02906f9 0x16ec577437d8eda 0x88c10f8ce495df) (w 0x124e24985308447 0x274a57ec4010a61 0x14ca587cba9094e 0x32466a4b1187e2))) (q (q (w 0x1aa437382b31627 0x1bec1a682410fa6 0x220c43489f9014e 0x26145724b1f878e) (w 0x2cd60648bec965b 0x2c3c43d84d31751 0x13bc43d4b3991b6 0x355243dc81911ca)) (q (w 0x2cee37d80a70612 0x1c3c5b583f7079d 0x125c18b81910d2e 0xd2411f82390922) (w 0x23644fc87a30bde 0x220c05388af107a 0xfde249875a862f 0x124e1fd84990a65))))))) (q (q (q (q (q (q (w 0x56a18bc6fb062d 0x19f4064812300f6 0x8fc11c8323050a 0x1fdc16583390692) (w 0x236418b88190ee6 0xb9c44180a7107a 0x19a437d805d10d2 0x100454a8afc82b7)) (q (w 0x29c0ad87d30482 0x56e59d87770e92 0x8e41fb84930169 0xb2c19c8479047e) (w 0x21ec2dd87730fee 0x20f446c815b11ca 0x179c44180a7115e 0x1d2437d8599163e))) (q (q (w 0x29c57540b58f4e 0x1dcc59c415b9106 0x179c44182cb0fee 0x69c5988868862f) (w 0xc5c0fe8235163e 0x2d446b815b0fa6 0xf1c3d38599014e 0x8d43d18882816b)) (q (w 0x69c0fb822d02b7 0x21a405a88df163e 0xf1205ac05d014e 0x29c3d143178262) (w 0xc9c59786808673 0xce619c888287ef 0x30ca23cc1f7151d 0x124e4e985050b1e)))) (q (q (q (w 0x1a0c23f864118e1 0xd24184849300a6 0x2e3a249c3c70df6 0x2e144c54499839a) (w 0x168c1f3860d0e1e 0x1a0426985b9079e 0x198c248862b0d06 0x235c28d84990e8e)) (q (w 0x20f446c82810926 0x8d447088db115e 0x1bac3cc87490aca 0xc243a1876d0d12) (w 0xf1c37d8349041a 0xe440144493814e 0x6d457d82310afa 0x124c50240298b22))) (q (q (w 0x17540f281ef0052 0x29c46083c70df6 0x11e446f88e31106 0x8d402e80b511c2) (w 0x2cda1c8c9f90672 0xc240f285a30b72 0x1bec3b683490baa 0x23742a183c70e86)) (q (w 0xce411a89f90722 0x237c47188db014e 0x17405a88e108f2 0xc244fc8a728673) (w 0x1742bf85f9181a 0xe462dc80b511c2 0xf1405b84c51545 0x2a7414a89a9076a))))) (q (q (q (q (w 0x211c5098c0d004e 0x16c41e685b70bf6 0x4bc62a43b583ee 0xc7c5a488191532) (w 0x1bf450086730612 0x29c11a89f9069a 0x1740fb85b10b72 0xe441da860488f3)) (q (w 0x16c423c8b99140a 0x238402e8bef03ee 0x351c6094391816a 0x8d43d143b58c02) (w 0x220c249c0a708f3 0x198c4a285d48933 0x12641da857f13f2 0x2d4470805d014e))) (q (q (w 0x16460988b808b1f 0x163e47283910b1d 0x15fc4fc83c712d5 0x7bc24c85d59826) (w 0x17423483910b1e 0xce447280b511c2 0x7dc0f785d48723 0x163e05a88e100ba)) (q (w 0x25540cc8b2d1825 0x174053858f12a6 0x124c4fc80b511c2 0xe461c883391106) (w 0xe42249c9bf0e75 0x238c19c88e50c5a 0x27046868be88673 0xa544fc8819078a)))) (q (q (q (w 0x1264606830906da 0x66c05388e508d2 0x2d44708ab115ee 0x17419c854903ee) (w 0xa542e883f6852b 0x15245588af703ee 0x2d4470805d0672 0x317c6b5429590d2)) (q (w 0x2b8443443398c56 0x166c21d8a9286db 0xe4662f819b04e6 0x6ca1fbc3a715b1) (w 0x30340fa89a900fe 0x17441c88a051ae2 0x236c341868118be 0x4e401a84ce8367))) (q (q (w 0x23041db83f711aa 0x7942dc85db0cf2 0x30340fb88df03ea 0x35c459b863d1ae2) (w 0xa5446d81b30c7a 0xd605a88e100ba 0x29c18489f915b5 0xd643480350367)) (q (w 0x238401a832b06d9 0x178a01ac05d016a 0x2b8460681f70c96 0x238401a8295002a) (w 0xdb60d9805d016a 0x7d464983390b1d 0x17401a8295181a 0x56c434836d0366)))))) (q (q (q (q (q (w 0x9ac1da415b814e 0xf1460089888367 0x8b411780270b22 0xd40ad81b303ee) (w 0x126405a88e1052a 0x2fd201ac05d10d2 0x12fa02ec329064a 0x2204446841f074e)) (q (w 0x16d205ac891110a 0x20fc445415b83ca 0x9ae24984208367 0xa5637d87991655) (w 0xc961f683e90e25 0x15f42fe8c930731 0xdb627783ce8673 0x2a6401a81510169))) (q (q (w 0x7442bd864b0ca2 0x44409b80570466 0x260c418816102c6 0xc3c548834a83a3) (w 0xe46088881110fa 0x16e439d8c0514e9 0xbec446888507ee 0x5a41c889730272)) (q (w 0x1fbc0b081111102 0x794635823501c2 0x20440e8802b0466 0xc3c3dd41d182c6) (w 0x204411a839182da 0x4c443e807b0f96 0x74403f807d1062 0x1f2c1c88810876b)))) (q (q (q (w 0x20c4098887d00f6 0x10ee0e8807f00fa 0x11a654d8a971595 0x195c2348241111d) (w 0x27b454d44699112 0x36a453f888f07ca 0x22242348609141e 0x2204445873b137e)) (q (w 0x22341d0815a88d3 0x2f3c25e87bd0b72 0x224c27283150cee 0xf1c3a087a708d2) (w 0x221408888810e76 0x126631686f488d3 0x14ec57982e514d1 0x2d43b284d30a72))) (q (q (w 0x2d64428891083e 0x107c24c889302a2 0x192c3288891006a 0x22141da843b08d2) (w 0x444098813310fa 0x1f4418806d1022 0x74403d87cb00fe 0x2d45118d0a85cb)) (q (w 0x2d608b84b11122 0xdbc1dac94b0e75 0x107c24c88928877 0x222c3258891016a) (w 0x224205ac8810876 0x10ec445864b0f42 0x134c27c8893062a 0x222405a88851332))))) (q (q (q (q (w 0x2d60af80c91102 0x1cec5ff89bf0f01 0x2aac44283f70b72 0xf140f28227111a) (w 0x1bdc05a887d060e 0x1f2c03688111102 0x328c3f78bbb00f6 0xb940af80ef006a)) (q (w 0x74403f807d1062 0x7465b1873a816b 0x49a172c43914a1 0xc443d044398482) (w 0x2d4286889309a6 0x14ec1e9814e88d3 0x1bdc21d414f8442 0x2244267c64b1116))) (q (q (w 0x2a401a814f08d2 0x20c40648ca301de 0x1b1c6b0815f00fe 0x21f405a888102c2) (w 0x133e267803488d3 0x22442c7c1d11a15 0x3cc267c035099e 0x22140b187ef0192)) (q (w 0xa2c092807f17f6 0x11a605a888108d2 0x3bc44284cf0fdd 0x1fc41880c91946) (w 0x2df4363815f1936 0x222405a84690246 0x163c3f740b59102 0x934497888e88d3)))) (q (q (q (w 0x1fbc0b58c6b0936 0x2bc65188111062 0x35846c681630d1a 0x2d4443888100f6) (w 0x1f2c1f98754899f 0x2d44438881099e 0x2fec4d8868c8b1f 0x5bc3f7881117fa)) (q (w 0x166e05a888702ea 0x2fec4d88ad51061 0x163c24d87ef17fa 0x221c26787cb0b36) (w 0x136c52f458f816a 0x166e088828b1022 0x166c3638ca302bd 0x221405a888717f6))) (q (q (w 0x1fc2cd45b58b1e 0x11a4064816302be 0x221c2c788850b6a 0x46c4424469816a) (w 0x26c43e5816f0266 0x58c66a88111612 0x269c0728bfb0516 0x163e01a80b5110e)) (q (w 0xfcc44284cf0f95 0x5ac32d853309b6 0x163c3f7849b1102 0x26c20b5c0b5110e) (w 0x133e0b0815f01de 0x20441e3874902d5 0x11a401a84cf0516 0x133e03f8aa682d7)))))))) (q (q (q (q (q (q (q (w 0x5ae234803502d6 0x222c507843b1101 0x224432689fd0c96 0x58a234c0b502d6) (w 0x32405a88871612 0x2c4c234458f88d2 0x204403f828a8b37 0x1d540b7815f02c6)) (q (w 0x3242c7859b0f96 0x224432689fd08d2 0x2d605a888702d6 0x1e6a0b5c311146d) (w 0x101c568428b8c5a 0x8dc11e84c288d3 0x374a261c34b0692 0x6dc0d88bf70532))) (q (q (w 0x166e0db838e8b1f 0x166c15dc2bb060d 0x374a2c7c58f042e 0x6dc0f782ff056a) (w 0x8ac0b242b58b1e 0x243c15a8cf505fe 0x6dc1c7858f0362 0x76410d8bf6856b)) (q (w 0x76615a8299045a 0x7660ec82fb02bd 0xbe417fcc5b0e31 0xad40ec82c104ea) (w 0xadc16041d9942e 0xadc13a82fe856f 0xade0ec8a17056a 0x1ee417fc59d0e99)))) (q (q (q (w 0x284c11682f90d52 0xbfc354458f84ae 0x1fc4b942ff8c8a 0xbe462d459b85fe) (w 0x95c0cc858f0b36 0x87c2d882fe85f3 0x2fdc0f7822d0436 0x193c3298ab105f2)) (q (w 0x1c641368257056a 0x2fda10fca1704ea 0x1ee216fc2dd05be 0x123c43682f9978e) (w 0x7bc0ec82df100a 0x195447082b703ee 0x193c10f82c10586 0xe3c1c441d9856a))) (q (q (w 0x76407680f10e32 0x8cc03e8024843f 0x960ec821f0572 0x940ec81f51929) (w 0x213c20f8a4a804b 0x87e1be85a683b3 0x184a15ac3c50029 0x11ac51a42b78c5a)) (q (w 0x6642ee8a3c85bf 0xbde13182f685ff 0x343a1bec24b1731 0x27ac29443898d3e) (w 0x168445c458f9a1e 0x10aa2cdc35106aa 0x169e23984750886 0x2f722dac0af0dad))))) (q (q (q (q (w 0xcb45bc45d58482 0x15602a8cb88bfb 0x183625484ab0db5 0x302a320c32d1441) (w 0xb6c15041fb83f6 0x19e6123877e8543 0x9b61368585045a 0x233446586dd1181)) (q (w 0x23ea346c8c311a2 0x12243e0469f9476 0x196c65584708daf 0x2b5a37ac6a913e2) (w 0x9443b474d86de 0x10ec5148470804b 0x1dce6c488fe8eb7 0x1e063c18bd711fd))) (q (q (w 0x11ca3c1c3f507c1 0x2c0c5fa47cb81a6 0x20460cf8c248fa7 0x20c61b38a4118e1) (w 0x20f627c8acb18e1 0x14ba423c32b1439 0x3c40b2484f890e 0x182a434c13900fe)) (q (w 0x14e436f845b0b9e 0x182e2da816488b7 0x2ed2436c5611b29 0xd844fb4877826a) (w 0x140628087ae90f7 0x27ba3d7c50d0a75 0xd8c0be41f183e2 0x220600589c682fb)))) (q (q (q (w 0x33c2172c00b05c9 0x330415042238446 0x220e21b8ac68543 0x7a2289ca090a25) (w 0xd8c16941e9833a 0x50e0c0814285a7 0x40a063c39b018d 0x4d450a410381ca)) (q (w 0xa61258028910b 0x2212460c13d17bd 0x14d42e7488580fa 0x173e5fd80148a6b) (w 0x188a46ec0c908e1 0xc9c6794623890e 0x10b441e432b8656 0x86610c8a3c907b))) (q (q (w 0x100c228872d1631 0x252e36f86e9096e 0x1c3a4b5c6491469 0x2352271c4e309be) (w 0x255e4ab83e11b46 0x1f544788da911d9 0xdb46c5498391aa 0x36a24d3c7551afe)) (q (w 0x124c4ab49b18926 0x1d5465a865a938f 0x27b66e8889c93d7 0x1dfa4f7ca9d0125) (w 0x27bc62a477f8072 0x180c0ee85fe93df 0x7761e685d30792 0x240c4048a851125)))))) (q (q (q (q (q (w 0xf360028a8a8793 0x1fc22e9c5e110a5 0xb4437c45e185b2 0x23fc49d896690a7) (w 0x21f6166887c92cf 0x2e2a4fbc2cd111d 0xb3429441dd83ba 0x204c18f88aa93f3)) (q (w 0x18f463b49fd9456 0x19e61258678942b 0x134250bc36f08dd 0x16da268c4cd17c6) (w 0xce22d7c5af10da 0x24aa112c5ad044a 0x34fc467433999fa 0x20740b687d68b5b))) (q (q (w 0x358400a486d823a 0x288e1f888a69443 0x14bc29983eb1a9d 0x11c102814287d7) (w 0x83a0a1c2f305e2 0x32433e4205870e 0x2a845798ac8841f 0x2b2c6ba452f8a1a)) (q (w 0x1872514cb01193a 0x107c3a5461d84c6 0x28de67880149457 0x22320d9c6f70365) (w 0xe9c1ef469b8d36 0xdbc2a1895a9477 0x292e2dd85f0947b 0x436086829b020d)))) (q (q (q (w 0xa6e286882113a5 0x7a62e889ff03d1 0x1f8a539c2cb0ff1 0x248a53ac92707b6) (w 0x237e1fb88df15e2 0xf2e46a83cb0ff1 0x2a46413877b1045 0x2b9a2d3c3710b4d)) (q (w 0x1b7448d4a9587ea 0x238449388f11242 0x235451e88ec953b 0x2e9430a48d591de) (w 0x14f2551c41f14be 0x15ba1ccc39d0732 0xa1c58b439d8e1a 0xd241a58209013a))) (q (q (w 0x1ae43828149028e 0x45c18787bc813b 0x82616c87e68293 0x1682143cb250b99) (w 0x1d8a2e6c3bd0786 0x5c43fd450f8a1e 0x5a440e46b98fce 0x228a386c6b902ee)) (q (w 0x1d523b1c8a50a86 0x28c429d4aa7890e 0x2fec06d844c958f 0x113666a8d611a6e) (w 0x2bcc29c872d1b31 0x26241e24ac9850e 0x17444968b8a95af 0x1d1c23582b2925b))))) (q (q (q (q (w 0x15c42a38759058e 0x1a24375874312c6 0x151e31680e888d7 0x5d61f981750ea9) (w 0x41a2b8c2d910d5 0x1a7c5d94ad988a2 0x208a570c8ff11fa 0x2362573c91f063e)) (q (w 0x1554474891119d2 0x369c49148d98ab6 0x1f7a474c91d1256 0x11c257bc7dd0dba) (w 0x9041c84afb96c6 0x9fe327827e95fb 0xb0256cc45715b1 0x320430c427f84fe))) (q (q (w 0x298e2538a628c33 0x2c0e1e28bb71691 0x2b12584c3d90b49 0x1ec4074ac58336) (w 0xb1e1638c7a901f 0x2c5e1a385eb0ce5 0xb5416b865f0ce1 0x14b42f4828a8ce3)) (q (w 0x354258fc3c70e92 0x73c405881f0bd2 0x17d414483b89657 0xa0c38143b98ce6) (w 0xee42dd85c9131e 0x16246a78d3d1656 0x207c3bd8661039e 0x139c31688151016)))) (q (q (q (w 0xf1c3d387990eee 0x19c21dcc6a90b3a 0x1ddc3d383b9092e 0x2054405881f078e) (w 0x2bba1dcc4e70c5a 0x1674211854514f2 0x198c63d858b0d52 0x1d5c39483c70f32)) (q (w 0x125c6a78d3d140e 0x13ac1dc867b090e 0x202c40f8c2309ce 0x20743168669102a) (w 0x263c14287028773 0x18b43318c7b0b16 0x171c38786710b92 0xa2c3bb87a70b3a))) (q (q (w 0x207c1e386a90f42 0x18b443888151016 0x125c1e387990847 0x162e1dc881d0922) (w 0x162c1e38b1f0f25 0xee6316881d0772 0x181c20d86511031 0x263c34b87590a8a)) (q (w 0x1e8414582890b92 0x21c440a880b103e 0x199433081cf0c5a 0x1e620e7c62d0ef6) (w 0x179c54881cf078e 0xcf42fb41cf8c5a 0x162e2c483870cc6 0x1a4436284670a89))))))) (q (q (q (q (q (q (w 0xf943e18b53102e 0x208429e8c4f14c6 0x181c142880b103e 0x125422187e70c2a) (w 0x17242c584230882 0x1e8414587770f32 0x21c40e7847f078e 0x73e1dc862d0cd2)) (q (w 0x2ea429d85d50f85 0x1ddc269866f1042 0x13744c74285878e 0x19841ab82d51036) (w 0x11fc59284a50cf6 0x2bbc33988250a72 0x20544058821050a 0x1e9c3cc84d30c12))) (q (q (w 0x18b41dc81cf078e 0x82417e867a850b 0x73c26983b9050a 0x7dc11185e4839f) (w 0x6a416f87468447 0x1bac2c082cf066a 0x45c1d241a98d12 0x7d45244285874e)) (q (w 0x1f7a145cc97110a 0x1fc5ad42cf8482 0x86610c895485bf 0x55219ac1350e29) (w 0x32321dcc8f30672 0x31a4297815700ce 0x19e286853b1602 0x1a8c6b486d10e29)))) (q (q (q (w 0x44c2238bac8847 0xce41dc87a510e2 0x244423284231052 0x1e92089c92b0962) (w 0x2f3a1dcc4dd0832 0x324088875b03b6 0xf8c036816302c2 0x1d5c0d2856506de)) (q (w 0x44c47183b90e1e 0x10c41f483ed19f2 0xf9448888bd074e 0x1d045b189bf0962) (w 0x24ac3a1876d0e76 0x69600f81ae8227 0x7dc0edc1bb18b5 0xee409a818c8773))) (q (q (w 0x7dc1828b9f1562 0x1fc03e87148773 0x329419a816087d3 0x368219aca0b133e) (w 0x29ba211c75d15a2 0xcf40514495890e 0x14be4b4853a8147 0x22422c5c9cb12f9)) (q (w 0xf1c64c45d58d66 0xc241208401079e 0x183429e45e580c6 0x179648985e51202) (w 0x28bc50581fb0e29 0xc24489860d1542 0x1f8c2f28bfb0826 0x28ba209c92710f2))))) (q (q (q (q (w 0x33544e583351ad2 0x28ba19ac8790826 0x104e1848d6903f6 0x8d42f2c2cb03f9) (w 0x1c5466b8c6b1122 0x35840b180af0826 0x104e031887900f6 0x3c42f2c5e51121)) (q (w 0x1c0e3f189270482 0x1c0c38a80ed0bc9 0x17963f189270482 0x58c0af811f07d1) (w 0x18c43c8a2f0bca 0xfa454687148bcb 0x179443c8b490262 0xcd440384130612))) (q (q (w 0x104e2bd8ab0866b 0xcd439086c71532 0xcf46a5433590f2 0x25d22f2c91110b2) (w 0x17dc16b83c38786 0xc2c2f2834d0be6 0x17964888859061a 0x22a46728d0719e1)) (q (w 0x166443c85810bca 0x33442c545e58612 0xc5a2c5c87917f6 0xc5e43c87151776) (w 0xc5c2f9c07f18b1 0x4d423b431790f2 0x17cc489828a88ef 0x25ca145c31710f2)))) (q (q (q (w 0xa2c0288a990826 0xc1a145c879062e 0x11dc38a80af1776 0xf9467c8a6a862f) (w 0xfdc4df85b91476 0x104e46889230e76 0x23cc0f280af1ac2 0x11dc38a828b1102)) (q (w 0xc5c43c822700da 0xa2e23b87151302 0x21e416586a503f9 0x272c01788071122) (w 0x8c016800510f2 0x112017c28b00c6 0x11643c80050056 0x358409980570e29))) (q (q (w 0x2bc4d9405790f2 0x8d4093428b8e2a 0x33e403a8057045e 0xbc454806310f2) (w 0xb3415940579256 0x194c0d3889100eb 0x292c11a8cdb1916 0x1d0c5218879157a)) (q (w 0x44c47943179246 0xc5c1f880571202 0x248c34486eb0192 0xbc495804511a2) (w 0x5840368a3a80af 0x71c26c89010226 0x24ac3a189bb11e6 0x15c38a80af0516)))))) (q (q (q (q (q (w 0xbc45488d1008a 0xb4415940459246 0x24ac031812680af 0x1d2089c02f1152) (w 0xb6429440758192 0x224406e8807038f 0x7e40d3871500ea 0x8d4635822f0462)) (q (w 0x1bec49580630226 0x22a434486eb078e 0x1b2a03ac879005e 0x6bc626842b0e0e) (w 0xacc01984710c66 0x36a4569836b06e2 0xf7c44882d1091e 0x3b440388e30f06))) (q (q (w 0x3bc3f18cf90136 0x1ec03e83e91396 0x114468807500da 0x1ab43cc8b630dd6) (w 0xf1c39d86891376 0x244442c892b0e86 0x116064806310f2 0x1af4347823b00bd)) (q (w 0x195c2b281af0d96 0x1ac401981010062 0x244445e88590d4e 0x17e471848f00c6) (w 0x1ec3f18cf90d12 0x26c40380c910f2 0xacc15380ef00da 0xb4406482b104b2)))) (q (q (q (w 0x260401788a9100e 0x376375868880eb 0xeec3de407580ea 0x44e19a823303ca) (w 0xbc454887907d2 0xf3443c423b8bce 0xa2c56a87148517 0x1d411d887907d2)) (q (w 0x11406e82b3034e 0xbc40382d10192 0xc5e2c08a6c8477 0x10a400f82ab0f49) (w 0x1274394868b06b2 0x198c3c787910896 0x119418b86390cce 0xa2c38a80f7007e))) (q (q (w 0x244445e88591246 0x21e41f481a7100e 0x1e644df83e90226 0x8ec47983c70e76) (w 0xac40d3826104b2 0x1d433480dd0566 0x32443c88d1008a 0xa9c2f3802f1152)) (q (w 0x224200fc80705a2 0x1d616680458ca6 0x22a4495831115b6 0x8ee2bd8bee8227) (w 0x1c52145c48f0f95 0x211a094c129025a 0x1314552412d864e 0xd661f48162862f))))) (q (q (q (q (w 0x2b721b5c3110f79 0x162c403437188f6 0xf32214c49b079b 0x28bc0fe83cd85b2) (w 0x238a215c2e7046a 0x144c30144218842 0x4a4266441d883a 0x23441fb88f30a06)) (q (w 0x32dc69589230b72 0xe8443c85d10bba 0x16e42e889230b4a 0x10ac1738a2f083a) (w 0xdac49587bd0612 0x17da094c7430eda 0x244c033441d99b6 0xbc66a442b8bce))) (q (q (w 0x9043f1842b145e 0x179c43c833503fa 0x12d41ee442b8612 0x7dc1b588a888ef) (w 0x28721b5c87903ca 0x91643c82450492 0x201a08dc1710235 0x10a43aa449d8936)) (q (w 0x18c1e784db1052 0x1c4c31582c6896b 0x16e42df85bd0cfe 0x121c24b85f1141e) (w 0x244445e885919b6 0xf1c3bb86a91286 0x1d541e7844909a6 0x1252163c91d00c6)))) (q (q (q (w 0x18c3aa82c70aca 0xa3456d42c79246 0x353c38b8a7915de 0x22f41e787550716) (w 0x1ddc55e8767039a 0x248c163892b078e 0xa3642c891100c6 0x33940c883131151)) (q (w 0x17ac3398309041a 0x21e44888859039a 0x17d433787ba839b 0x24ac1e3877700c6) (w 0xb1c32c81cc858f 0xa343aa83c70f4e 0x18c1e788bd1a7a 0x2f520e6c92b1222))) (q (q (w 0x22a455881f71a1a 0xa0c4488d310ca6 0x27240318adb058a 0xa0e43c85990e12) (w 0x19ac1418b530d2d 0x17c42fb866f0422 0x34f46a786d9039a 0x250c48888bd10b2)) (q (w 0xf3c1e387770d52 0x12d447985e700c6 0x1d5424b892b051a 0xc7453741cd80c6) (w 0xf1c3bb8911117a 0x125c24386690b32 0x18c3aa83cf0892 0x2a9a0e6c28d039a))))))))) (q (q (q (q (q (q (q (q (w 0x14a4454428380c6 0xb34031887915ca 0xf1c37d8a0f051b 0x37c54742c78506) (w 0x2e0c2a781e108c6 0x19442ca81e31322 0x174423d8789093a 0x238c163892b186a)) (q (w 0x1d5423f88790506 0x249c03183cf09a6 0x1df433140df839a 0x18c2bf82cd0692) (w 0xefc6da898a83c3 0x78e2d185a50ad2 0x69c45482e91315 0x78c0f2822d181a))) (q (q (w 0x834341862b0cc6 0xb343d183490612 0x18c43c88bd10b2 0x1bec35486e71286) (w 0x134c3a1876d078e 0x250c0f086010b72 0x134c1e386fb0d52 0x37c49183cf0892)) (q (w 0x18c3aa81cd124e 0x121c4718a6d141e 0x2b6a06fc0630eaa 0x78653c81cd859a) (w 0x24ac1b684291051 0x37e031875501be 0x8d40f1c7a3141d 0x18c3aa848701be)))) (q (q (q (w 0x18c24381e281bf 0xc146a4892283c7 0x340409783a11692 0x196c47984d30cde) (w 0x20a445481e30f66 0x21e4495831f0a96 0x1d0c3b683c70df6 0x4be03187bb0612)) (q (w 0x237a141c3f111a1 0x23cc4f788d10426 0x13f4315825719ea 0x195438f86830582) (w 0x2244329800f036e 0xc8c10182070f46 0x244442c814105ae 0xa2418488791226))) (q (q (w 0x18c0fe82c30f76 0xbc09782e70cd2 0x1e54417891c8407 0x64434b86530e1e) (w 0x21643d182d71122 0x1aa44a18911117a 0x18c0fe87bb0512 0x80c41484e90636)) (q (w 0x134c09786690f76 0x37c031865b0782 0x66c0cf877e825f 0x39c0db827f0582) (w 0xf3451740e7800e 0x18c0fe87bb025e 0x3c4a9412f83c6 0x23420f1c22b004e))))) (q (q (q (q (w 0x78c11781e51612 0x75c2bc891d0ae6 0x16e43a1876d10f2 0x249c302857f0c06) (w 0xf943548abf0506 0xf6446841e381be 0x29bc32985d48407 0x80c2b98207923a)) (q (w 0x78c11681e50b4a 0x1d0c3b6894310f2 0x26ac49186030b72 0xa0c49386050afe) (w 0x37c1f286a9157e 0x25820f1c12f046a 0x8341c38491051e 0x250c1a487470cc6))) (q (q (w 0x80e1e386fb0d52 0x224400780791501 0x81c2b28203059a 0x8c40f285a5077a) (w 0x78c0d381c5045a 0x18142dc89230afe 0xa0c49386031356 0x21e448888bd10b2)) (q (w 0x1db4354894300c6 0x8d406f83e50e86 0x124432d4079825e 0xfe40c88d3d0e1e) (w 0x276c134823707fa 0x3a0f1c3c70df6 0x22a2101c1b70372 0x14a41598829166a)))) (q (q (q (w 0x80c44882cd1636 0x1b9c4eb8231034e 0x1bec43c82350d52 0x24ac0f187e3078e) (w 0x18c06f812f00f2 0x1e642c88bd1222 0xd6206fc3711355 0x15e461a412f8262)) (q (w 0x81e11d822c83c7 0x44a11dc65111c5 0xd8436d811380c6 0x244c1ad80791202) (w 0x162c5798d988507 0x45c6b088290a1a 0x1e448088790222 0x7c63e81628513))) (q (q (w 0x14342c587af15e6 0x1e4480892710f2 0x1f8c67c805e851f 0x58c66a82b300da) (w 0x201c00f80d305a2 0x1bac448846510f2 0xe8c20c80be80bf 0xe0425e84bb028e)) (q (w 0x14f429c841109a6 0x17c07c8b0f0c1a 0x18c4898911117a 0x1adc34480791202) (w 0x249c468873b0e82 0x964448828f1052 0x1194144876104c2 0xcd414188a90476)))))) (q (q (q (q (q (w 0x17e08986531122 0xa1c00f8cd51591 0x13e423288791226 0x17c47980791202) (w 0xa0c08986531122 0x1c9a00fc9270476 0x1b4166834919f2 0xc9c5cc8093048a)) (q (w 0xcd40fb8063025a 0x21e400f86531122 0x6fa02fc92711a2 0x16414b8039160e) (w 0x17c5a4830116ea 0x194c43c81f70742 0x16600f80791202 0x21e40fb8b9f07d1))) (q (q (w 0x92467c894080bf 0x284c11a805f025a 0x28642bd85b912e6 0x21e419a805918ae) (w 0x16600f892700c6 0xc2444880630399 0x16411183b90ca6 0x21e200fc879003e)) (q (w 0x81a02cc02f025e 0xf145418a1d0cf2 0x244c0fb837d00b2 0x15202cc01f10f2) (w 0x181419b85b71936 0x8b458a81e30af6 0x21e402c8913045e 0x17e03c8901003e)))) (q (q (q (w 0x69c1148aaf0565 0xe342c640bf90f2 0xcc08086670062 0x272c1598807091e) (w 0x1c84018c15f0192 0x17c12687e3017e 0x1b8c2f3823b0aca 0x1bfc35789430df6)) (q (w 0x18c44882cd0692 0xce43c801f0612 0x17e54b872d1535 0x244c1f4811f066e) (w 0x2fe03c890110f2 0x15ec6428a991719 0xcc05f82330376 0xce00f887900b2))) (q (q (w 0x18c0f283bb0251 0x16400f80331152 0x1ec01887e2817f 0x7e40948111017e) (w 0x250c357803303ca 0xd2437d86ff0dc6 0x15940318879059a 0x22a400f85e70476)) (q (w 0x194c448830900b2 0x18042bb85b08063 0x32450f83388067 0x2804159867707d2) (w 0xd2437d86fd0dc6 0x224401985b9059a 0x8b411781a70372 0x22a4495831500c6))))) (q (q (q (q (w 0x16448980df1052 0xce43c8031003e 0x266456882a11379 0xdac088811711e6) (w 0x244c06f892b0066 0x22a403c8901003e 0xce414803100b2 0x8d402f81271255)) (q (w 0x240403189130066 0x164454801f00f2 0x1a603481568067 0x81a05fc2a104bd) (w 0x11742068d2903e6 0x12dc29d853906c2 0x7c43c8913017e 0xcc01880791202))) (q (q (w 0x27a405d82b08203 0x123c37186af01fe 0x278c37d86ff01a6 0xc442a5889105c6) (w 0x92c1238a1d0ca6 0x17c4958101046a 0x22a411d806310f2 0x2be4403803100b2)) (q (w 0x240400f89130066 0x1cfc1bf401f80f2 0x8ac0b1816110f2 0x28ba018c8790376) (w 0x34c4038a0b0b16 0x1a2437582b315b6 0x69c018822f07d2 0xb3411d887900c6)))) (q (q (q (w 0x104c55588f28063 0x1b41f4807b03ca 0x21e40188231045a 0x7f200fc045003e) (w 0x7c11a806300ea 0x274c518896c803f 0xc603c89011226 0x732019c0630f45)) (q (w 0x240403185390062 0x336c525404580f2 0x4aa02cc3e5003e 0x5c03ac80701a6) (w 0x234422084a911c6 0x1644938adf0942 0x2164022847f05b6 0x1e44808913117a))) (q (q (w 0xf94491801f123a 0x2d8c4df83c70eee 0x1d447940178e76 0x12844a584a911c6) (w 0x11fc00f891315be 0x11603c89010a72 0x12a466d89e30e8d 0x11fc00f80791202)) (q (w 0x1f8c120803280eb 0x114493807518d2 0x5c49589d30a72 0xa9c03c89011226) (w 0x94200bc73b16c6 0x14f429d82a10062 0x1bec03c890100c6 0x872019c017078e))))))) (q (q (q (q (q (q (w 0x24ac41483c70f4e 0x244c26989d31462 0x249c49180791202 0x1e4480853b0066) (w 0x355c4544017802e 0x24ac58d85291052 0x201c1658adb0856 0x24040318879094e)) (q (w 0xf1c37d801700f2 0x1162868af28067 0x18c0198aeb0fc5 0x1e464889008067) (w 0x2e421f40759226 0x195c23e84f91822 0x2904017839318e2 0x8d41848a2f0c0a))) (q (q (w 0x201c16581fd15b6 0xa9c00f806300ea 0xd74019892715be 0x244c03c8901002e) (w 0xcc4938adf0f5e 0x1e4480801706ba 0x8642f140759226 0x186c2c987a3046a)) (q (w 0xcc4938adf00ea 0x240403188791226 0xd6c153801f00f2 0x2b6a00bc01706ba) (w 0x21aa019c28d0bca 0x1e64019407585a2 0x18c1e386fb0eee 0x5c00f8ab1123a)))) (q (q (q (w 0xa3406f892a8067 0x2b6c37d82350612 0x18c48983c70f46 0xb340198927002e) (w 0xce2fc8954802f 0x11fc5928295100d 0x1e448080631226 0x2c942b888068173)) (q (w 0x247403c89011226 0xbca05dc47f003e 0x28bc08b8149013a 0x1a8403189111152) (w 0x27641480170d12 0x14a07fc42b15b5 0x201a080c2d9091e 0x29fc0368101126a))) (q (q (w 0x2344031873b137e 0x283c1f2801f123a 0x101c4e980171122 0x44e03c89011226) (w 0x2afc20e896b14fd 0x1cec3548777137e 0xdbc0898927078e 0x234400b83e5141e)) (q (w 0x3fa089c01f123a 0x3fe03c890100c6 0xb6453a8b0f100d 0x1e448089130b02) (w 0x179c468801f123a 0xf1c3bb80ff81fe 0xd6c2ed88828253 0xdbc5e583e2825b))))) (q (q (q (q (w 0x248c50783a7179e 0x234400b8ab1125a 0x1d044df801f123a 0x240427c88f309a6) (w 0x249a017c02f00f2 0x23cc04e802f01fe 0x14dc269850d09f2 0x1cec08980791202)) (q (w 0x2e2017c3c70eee 0x7c1e38113025a 0xbe0948927005e 0x3fe03c853b1201) (w 0x1eec05c835b0061 0xa8411a8063078e 0x33c449140b981fe 0xc44798a5b013a))) (q (q (w 0x142c27b83d50f4e 0x249c05d83c706b6 0x21e407f84d30172 0x7c55880791202) (w 0x22a204ec02f1256 0x90449181270446 0x10143bb87e300b2 0x21e449380bb078e)) (q (w 0x2ac403c890100c6 0x274017892b003e 0x22a45f6882880b3 0x32437d85291636) (w 0x201c21d83c705b2 0x12844688b2511c6 0x27416d80590806 0x2404031891308fe)))) (q (q (q (w 0x24ac00f891d00f2 0x10844914059805e 0x23cc2dc8cf10caa 0x134c23480310cee) (w 0x2ac448e89130a72 0x164017892b003e 0x26fc1e387a710f2 0xf9400b88910e76)) (q (w 0x1e448088d1080e 0x252453f8a0e8063 0x72c11b80a303ca 0xc44093852904a2) (w 0x23443f180311152 0x18c48883e5081a 0x7c48e80791202 0xf1c37d802f1256))) (q (q (w 0x1cec4df86890d42 0x240402c853d002e 0x88c474403180f2 0x18c43c81271152) (w 0x1ddc017892b1562 0x7c0188927078e 0x336c5b88766813b 0x240443c82231246)) (q (w 0xbc4958ab100f2 0xc4493801f00b2 0x14a41eb80a2803f 0x8fc3f1801f1152) (w 0x27411a82410472 0x24ac03188791222 0x1a841e386fb005e 0x5c01889270d12)))))) (q (q (q (q (q (w 0x7e18a87a0802f 0x14ea017c62d15dd 0x18b440489d30a6a 0x1ffc251847f0ef6) (w 0x20043268017100a 0x194421940318ca2 0x1ffc24f803115be 0x19544f186f88063)) (q (w 0x193400b405988fe 0x16403cc62d00c7 0x1f9a018c0311012 0x134c33a831f04be) (w 0x14e440480310ffe 0x1e401883c70f4e 0x124c61b40599012 0x1ffc54d805880f3))) (q (q (w 0x119463c40598062 0x28e0488cd4813b 0x33546b081350121 0x1403e84ec8173) (w 0x3fe048815e8177 0x27415386510176 0x14844f181fc8177 0x1f0412080bb0246)) (q (w 0x201404e82a70172 0x18a04ec7ed00b2 0x4843f3830f0186 0x1fc43f781610222) (w 0x2e63d48c2f013a 0x33543f640bb81fe 0x202205cc0b90122 0x30c3f3850d0622)))) (q (q (q (w 0x5c63c83910a72 0x2e43e082410c9a 0x2743f880bb0222 0x164402803108ca) (w 0x27612087c080b3 0x10c205cc9e315b5 0x1cdc25740bb8a86 0xbc2089c5d10392)) (q (w 0x1bac3508bd31a3a 0x47c0c4412984c6 0x47c3f5412d8242 0x14ac62683dc825f) (w 0xdbc21d8475090a 0x51e39d8b63137e 0x51a0abc4770a59 0x58c3f580c90026))) (q (q (w 0x33446b0807b023e 0x1fec35c87fd0fd2 0x28a009c7ed003a 0x1fdc051c7ed19a2) (w 0x4e35c801d0026 0x51e00e80a30d71 0x20020dfc64b002d 0x107c00b80130c96)) (q (w 0x1fb2009c1470fee 0x23743fb41479ac2 0x2d8c29380a302c6 0x1fac03b873b0bbe) (w 0x51c0888121023e 0x743fd86b90026 0x4940a340138fea 0x7435c80130ff2))))) (q (q (q (q (w 0xbdc5aa861480ef 0x38406340a384c6 0x2014069888e828f 0x107c24787f883c7) (w 0x12820f9c47308ea 0x2a6a103ca9b09fe 0x132a10cc4f91296 0x54c00b421d89f2)) (q (w 0x1c2c3af807882a7 0x7ac5f886d506e6 0x1aa455f83a7043e 0x8be460843c83d7) (w 0x1f9211dc745002d 0x91612082cf005e 0xfb42fb83430e8d 0x91e1e387770b12))) (q (q (w 0xb5416b8b731ab9 0x92e3898717068e 0x1da000c0010b4d 0x18b4303425181a6) (w 0x1e6a12fc41f04b3 0xf7a130c4e10b8e 0xb140a142839712 0x5a0a1c1cb04c6)) (q (w 0x193c00b41cb886a 0x9ce13980168513 0x5a146c63d002d 0x1824323428f8c52) (w 0xa864c48016852b 0x5a163c6090a91 0x188400b42db8c4e 0x9f6304827c85c7)))) (q (q (q (w 0x195a174c625002d 0x9e400b43138c12 0xc6e3048ab084f3 0x5a19ac9ff002d) (w 0x18242e2433790f6 0x93e304824e8673 0x29a21a4c60906ad 0x18245de43578c12)) (q (w 0xdae4dc801686b3 0x1a521b6cb93002d 0x182467743718c12 0xdf630487b886e7) (w 0x27521bfc6090c89 0x182443343878c12 0xe3630485068717 0x4aa1c8c60909f9))) (q (q (w 0x1824280412b8c12 0x9de13b80168727 0x2dd21dcc6090879 0x2a4c00b43bd8c12) (w 0xb961728016877f 0x2921e6c6090d19 0x182422d40a58c12 0xf5e304860c87ab)) (q (w 0x13421ecc6091021 0x182454e43e98c12 0x7a60f4801687db 0x5a1feca15002d) (w 0x182446c44138a1e 0x108656b8016883b 0xbe202fc60900bd 0x21bc00b42f98c12)))))))) (q (q (q (q (q (q (q (w 0x8be304822e802f 0xf6a214c97f114d 0xc3c56d442b9276 0x10ce08f886c8863) (w 0x293221ac54319c5 0xdb4604443d8332 0x110668d8ae0887f 0x1e8a0aac4e502a9)) (q (w 0x8d4620844982da 0x19545c08bbf170e 0x133c0988877180e 0x133c673845b826a) (w 0x11a6166886288c7 0x2b6a231ca5d08c5 0x1b1c23144778596 0x1f45b3445b88b6))) (q (q (w 0x98c33e4463800a 0x80401c830288f7 0x176c1524039833e 0xa960d186850d06) (w 0x12163a185431ac9 0x125645287751145 0x342224ec581195d 0x5dc00944a387f6)) (q (w 0x129e35189ce8027 0x201444782cb08f5 0x12b628484ac8597 0x2182257c11714bd) (w 0x116c00a44b5816a 0xd9c1e98aba898b 0x2f84047822087a7 0xf4c1b0849f08ba)))) (q (q (q (w 0x2bcc29d816102be 0x20b2047c12509f6 0x26141a3422183a2 0xb82267c23508bb) (w 0x49464d42998532 0x136e315866489a3 0x6fc274cc290029 0x180410b8b1489db)) (q (w 0xdc4274821b0bba 0x5210bc01509da 0x15fc3a343719a6e 0x13de284836689db) (w 0x5227ec12102bd 0x7c400a444d889a 0x204c0b8889c83e3 0x21b4226870c89ff))) (q (q (w 0x205c21888968a03 0x229408b883a8863 0x30a283c8ef104a 0x7bc4a9450f861e) (w 0x144e4a680150332 0x27ea290c30915b5 0x2ccc22c45279406 0xaba22cc4610212)) (q (w 0x21aa158c2b11ab6 0x3f41104461890e 0x338207ecd0f14e6 0x37407e452b82ee) (w 0x231207ec0a704a2 0x12ec25c81190ace 0x21145b1874108ea 0x239c20f873b11ee))))) (q (q (q (q (w 0x1dc244848d0906 0x14342698503014e 0x4640e8852a8233 0x466286850300ee) (w 0x2314321865311f5 0x46407d817711ce 0x1dc4f680fd096a 0x2ae42868503014e)) (q (w 0x3f6668801481f7 0x46607e86d1094d 0x3ec03b801d02ee 0x5a441040fb8a1a) (w 0x1340b044758ffe 0x1fb2026c099012a 0x13403d880f02d2 0x11d4176839f18d2))) (q (q (w 0x11d44e9805b0e1a 0x3ec38685050a12 0x2f340b78cac809b 0x2945868160812b) (w 0x3ee09a8359134a 0x13dc4ce81470325 0x32b20b7c505033a 0x3ea1cfcbcd02da)) (q (w 0x5bc09a8c1b04fa 0xe7c436804d1416 0x9f6390801481f7 0x1236199848998a2) (w 0x129e06d814b02bd 0x74c14a848d02de 0x1d7401d806f01f6 0xe7c0ce84f70956)))) (q (q (q (w 0xee4368505009a 0x3ee0de8c171ac5 0x95414c8c510912 0x3ea0b7c1970336) (w 0x314424481970336 0x9540b7810f053e 0x43a07dc1970336 0x43e0cd829d0546)) (q (w 0x38c06d875d01f5 0xe6c08680e1021e 0x68c27b84ab133a 0x134436803b0a0a) (w 0x67c25381948077 0x436003814681f7 0x2c06380e3149d 0xe6c037810d01f6))) (q (q (w 0x68427b84ab133a 0x1414026803b033e 0x113c303403b90da 0x2e8c157404d8836) (w 0x279c17b833f03ca 0x1c244e486a90dce 0x372c4e7406f84c6 0x1d2a063c07d00fe)) (q (w 0x107c3d240fb8c5a 0x43e0698d0e821b 0xd620a3c59d0d51 0x6ec60e416f826a) (w 0x65a0dec0070012 0x5e44e741d381c2 0x321c46242958022 0xa7636b87d68533)))))) (q (q (q (q (q (w 0x4c45cf822b0c15 0x305423a8ada853f 0x3744c543598456 0x33dc1ac830704ae) (w 0xc2419383311586 0xb9c0c38131053e 0x6d40dd81a702de 0xf1206ec653016a)) (q (w 0xcc60b78131101a 0x62c0c68bf918a9 0x5bc0fb81db0662 0x112438d418b8ca6) (w 0xc1a198c07f1882 0x17f41988131101a 0x1fc0b78235044e 0x5643c385968663))) (q (q (w 0x66c37c83030262 0xdf431582a3052e 0x2b6c18482f918a2 0x1cac1d38a3882b3) (w 0x4c45088297874a 0x43442142a38222 0x9c4269872b1472 0xe619383030072)) (q (w 0x301a086c1510545 0x14dc3c0427180fe 0xf94269860306ae 0xfdc63687a50b72) (w 0xcb440d42a3883e 0xa40ac837d02da 0x5bc01a8d390faa 0x1ec03f82c70ca6)))) (q (q (q (w 0xcb450587e685f3 0x5641be816d02e6 0x1f7c68a80298052 0xb1c329816f006a) (w 0x34620acc07b00fe 0x56415187d10052 0xb3401c827105f2 0xb1c198822d03ca)) (q (w 0x1fc086807b00da 0xa6329803502de 0x4340148aab045d 0x194c01a816f00fe) (w 0x2824567837e8053 0xa423c82308073 0x194c06e80b50316 0x15f4126839882b3))) (q (q (w 0xb40cd805b0e1a 0xbec086803901c2 0x5bc0b081630246 0x8c411982c70ca6) (w 0x2d40c5802902b2 0x54329803501ba 0xd40868bae8053 0x1fc11681f70ca6)) (q (w 0x270c620403980fa 0x3765088877135e 0x89c03f8305173e 0xe60148039046a) (w 0x29618387250149 0x194c052813101b9 0x1fc014822d046a 0x376166845c814b))))) (q (q (q (q (w 0x7466080bf029d 0x282c054805b0f6e 0x3741228adb02be 0x194c05a8271059a) (w 0x2940fb822705f6 0x1f401480390612 0x174581403980f6 0x29611185911982)) (q (w 0x2fdc68a802f10bd 0x2940868c131506 0x315408640a58612 0x15e40528c43060a) (w 0x6d403e807f0af6 0x6e401a82290456 0x12d201cc0290072 0x2efa052c45d059a))) (q (q (w 0x4c409a82fb03b6 0x4340b040a982c2 0x8c460081bb016b 0x61a052c0a5046a) (w 0x25cc0fd829f03b6 0x29401a40dd83ee 0xd2052c0a901ba 0x314c0dd80dd016a)) (q (w 0x53e60a81d2821b 0xed41b484ed0af9 0x53c4f18c8102b3 0x7d406e82c7006a) (w 0x253c1cc414f8466 0x2c740f983690afa 0x11fc37b867d04ae 0x1aa44f889e302b2)))) (q (q (q (w 0x38405a4159806a 0xb1c01a814f02b2 0x7d4118819b01ba 0x4340b180c90466) (w 0xc7c5be8820816b 0x64a086c85f001a 0x7d40b185b5005a 0x6d46498ab30afa)) (q (w 0xb1c05280b5021a 0xa401c80a901ba 0xb600a86530053 0xe609981371069) (w 0x242a052ca1b14b5 0x1574464896f04d6 0x2a6475856106c6 0x840a540b587ca))) (q (q (w 0x43627c86e881bb 0x13ec410801f1389 0x52e26987a10612 0x2a8c52982eb1141) (w 0x52c475841f14be 0x1e8435483090b3a 0x6840ce885f06e6 0x22820a5c4d30346)) (q (w 0xd8c28a83111a86 0x67442f830906ca 0x27120a7c1a30342 0x53c27d8821062a) (w 0x68c0ce81a110be 0x11b4487414f8612 0xa24561886b068e 0x6740d081bf1a5e))))))) (q (q (w 0x1a2438281598346 0x21240d4893682df 0x133c660418b916a 0x122c32e818b121e) (w 0x53c33b867502de 0x1aa43848abf1402 0x6fc69784d310be 0x22240d1819d0342)) (w 0xa5c14b0512 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,163425615864559321056148537350),(4,1026919682631073927),(6,8412526041763293757582),(7,126456119214177),(8,657604719695413264),(9,1008889885925007393),(10,174),(11,1139540460714762354),(12,14020088509202183315548),(14,123155504037921),(15,563013181514407965),(16,114910240563337),(18,131953946189936),(20,69823362131481580149244019),(22,1040449174217523315),(23,563013182924087356),(24,1013429227599626264),(25,72846525437937515333279914),(26,14362787926),(28,986390583378493498),(29,9335047882586253582369),(34,139103322054813),(38,517967839459205205),(39,1080990366688133217),(41,1139531657909829664),(42,119860794843279),(43,1396146123604959254),(44,123709487775768),(45,85772108693537),(46,68915745429563624255717533),(47,9335137998015148335219),(48,13651113095330943262770),(49,1761394),(51,626470204061682467768225734801),(52,557137400505433956080138977418),(55,52895744001403356337938458),(56,32040297801453765893636102),(58,508963388647727129),(59,123155503128600),(60,481935193277063238),(69,842258351462817825),(70,14362820694),(71,68917073739274659877331096),(72,118207634554904),(73,1058448728514699406),(74,54408008319310177917214753),(76,62871669594184056575180936),(78,684626315781218328),(81,66499000275189672045895722),(82,563012083009683516),(83,14362001441),(84,1031444168348196944),(86,837755302798901281),(88,104581381609640741120475162),(90,1031444175461867607),(92,100065759166496),(93,896306371617738378730550288463),(95,8892357587952934977693),(97,517946946456313882),(98,129207784128651),(99,1008902533597487137),(102,11812552846),(104,123154966626337),(108,981863890114265121),(110,4564077014091612789087757596278927),(111,9335137998015148032176),(115,5132014196879569847026981633466503),(116,111829918476942290041921591),(117,5756041752418271895585),(125,4612203980218794696729),(126,1286283),(127,118207835881496),(128,1139531657842524185),(129,7969961829224554897542),(133,1053965467771551777),(134,139103590686939),(135,93695994163116321169399833),(137,9335137998014410047640),(140,1008924524568256608),(141,53332421509149),(142,85771571437601),(147,68723436552224),(148,1072109273214080734491128037431),(149,103371643597288691664085014),(150,94018781536390),(151,5792975780659187466264),(161,6368961373795883989433495803322417),(163,371),(164,50031738830877),(165,1135033015280050263),(168,347),(169,70730573176183745253277810),(170,4612167953620597448730),(171,7140235153751439452691640003190854),(172,1441277782491070524),(173,129758144315435),(181,68726725247035),(186,436897547668365329),(190,1139544861915750605),(193,203417369329699),(195,91819019944070),(196,94018043199622),(198,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,1324114370304999463),(214,1324087979945549830),(215,1324114368224616454),(217,931000430673260010152024014902),(222,72846304054463144421294215),(223,1892466),(224,1035927981128999046),(225,981870490875019297),(227,1441220604194979865),(228,1139543212648243401),(229,120410953375858),(230,4026982432),(231,702630269064978460),(232,343),(236,34760011924706101771714630),(237,127005338452103),(238,76473450479740095230066868),(240,123617277192004462493057056),(241,8855256894083166822423),(244,76473450479738444485828722),(245,9774940824157369249809953751065190916739494461450),(246,1342130966025822218),(248,16174653579),(249,103371201042077302919839766),(254,3758489632),(255,1053965468308422689),(256,1053944578930204810),(257,100617059360865),(258,25942769225122153660669548427196984680334556897306),(259,1139543212178546903),(260,85772107980828),(261,71031291808897980798419078),(263,83016886444082),(266,113647882516860699668856888),(267,16980517037),(268,1139543212178546907),(270,1139534415481421978),(271,58830449360938),(272,517963990832963606),(273,9298240006267967332527),(274,4766938248330156740082952647827598),(285,842266599142613106),(289,277328793864097631546246447120),(291,508955141706686497),(293,34714767659307675080390828503549783776222511530018),(295,8117553798412569755763),(296,8264825939997686505495),(300,68727195058258),(303,563013181917323351),(304,563013732679770189),(307,8264798946442770391065),(308,175924612169745),(309,3948067152569081397327),(310,596756014607177867081553363110),(311,1085496718249025709),(313,102816485367922),(315,842273747041992818),(316,102816350888050),(317,175925887426592),(318,15771943051),(319,56221839838157080735432850),(321,454633859402235799525011484646539853447182),(322,856689267750810177992959418397),(323,9335079445721830228121),(324,1499250),(325,1540278906014588953),(326,139104664068210),(327,1099002567986659442),(328,126034796609696959604080660),(329,102816753819818),(330,8264798949741574537249),(331,7018293122932747845498288541982746),(332,1008923974476439630),(333,1139534415615557660),(334,8264825971336050040848),(336,842271545871089778),(338,9335137989766931775669),(341,1504253408134668358),(344,93702598165047054264844328),(346,129205167079578),(347,1666400589322141746),(349,842273747042099354),(350,1058465771750351023),(357,72542264476330953554747414),(359,1053921485226065969),(361,9335137998014946844841),(365,124808731189362),(367,12282355847),(369,15235440754),(370,1053962719663906930),(372,14161436786),(374,1139536065151565969),(375,7505387856700126030729720984199195),(379,517946396431958042),(382,15101296729),(383,1139543212312363181),(393,126458199982195),(395,9335115471219240378523),(397,15436898419),(398,500916249433730844048614312445708524388418),(400,63144820480375838162978865977171083298),(401,2515266397298923014271456770277404),(402,123314603015258981840576578),(405,1139535512979595432),(410,1139540463198052466),(411,9335133493865563725938),(412,70730278001254219290083443),(418,108211921663782136048042022),(420,8670983144970533838963),(427,1139540462862540915),(437,9003029042994028437618),(438,846779544618819698),(440,16174629009),(441,9297969755651815940211),(443,12027664488512367419398),(444,13577366650333038239821),(445,8633783371911648034922),(449,6862837367098044964922),(451,9335079445721829810291),(452,12654984380961251581974),(453,9298240003511738368056),(454,76170591758937148277653564),(455,1080966725309087856),(456,9335038907275722072179),(457,1139543211574403187),(462,59485062437019639940397353020015870024),(463,6641602578040793202721),(466,12765664862997775466522),(471,1630361895557636173),(472,1139539913509396685),(476,70730241085215083955568755),(477,1163291),(478,6936818044912748806259),(479,9003065067944904376434),(481,2515288693821595278891962281033762),(483,413),(484,113648325211694674327076980),(485,13872933445806295253082),(486,916146359718113035512695078962),(487,53332488618016),(489,564567156656573059495279935640),(490,76473598022165837844799603),(491,76473229087284363451900019),(492,9334894774494520754291),(493,1657386792259280913),(494,1504246261309063238),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(500,8080637785666051260531),(501,8276094665860160089353458796740640),(502,7505085835300621971024521898885170),(510,1139531664151781490),(517,1085494517279613073),(519,9335079442422288679059),(521,1139527816330846322),(522,12987016787981905813536),(526,1666451723256750181),(528,71031291772857637833588850),(529,1085492869623144601),(531,9298240005718076661856),(532,1080966175620202557),(533,111229661915688235847770129),(536,837755297832828960),(537,1008891538548326433),(538,109412029908202684592807978),(539,16175112400),(540,563012079787966481),(541,463919145969901590),(542,9298244509315087335593),(543,6936818041062712983666),(544,60152678570769512973785292020720164960),(550,16174489745),(556,547234787217611050929297162374),(557,14429937839),(558,4026990640),(560,508963389251969080),(561,1058472368484507787),(563,1657386792192172049),(564,4612203982965761638429),(565,155186373696517734128836852479946268131362),(567,1540279456911474758),(568,1540279456911474710),(569,1540279456911376406),(571,32989040082969),(573,517946396499173398),(578,517973337956999210),(585,335),(586,70730646787462470421659686),(588,4612203982417817985053),(590,13208386732862775025702),(592,1085492869623152855),(593,2292159902540046377448017102250018),(598,1139532216323981517),(599,4243165518152532975645),(601,188022327369750),(602,1490998),(603,1085492869623152852),(604,1558296054712647754),(606,1558296054712582170),(607,1558295504352788506),(608,1441220607819079721),(609,117277610869219154427379729),(610,1761467),(611,130306826453197),(612,990912328102002771),(616,125359426855069),(621,206724628414520),(625,122407429003680743806222365),(628,139104396034221),(633,981863889644036125),(638,10537320587),(639,1008908581581832225),(640,132506184810529),(643,4746623645332425819207001845456928),(647,517946396431851546),(648,1139536064882999453),(649,1085493966584332461),(651,1080949678986199128),(652,106394769987741230205427744),(653,1585320400450560032),(654,827014676888993628745944915982),(655,1441251946517626912),(656,12684034080),(658,1139543212648308937),(659,96722330548284952574427168),(660,1441220604195176480),(663,132506252345520),(664,1585320401323032608),(665,1585320401054597152),(674,194620672491619),(675,111830250518335616813850679),(677,1441220604195110944),(678,15705358563),(680,16443482301),(705,1228939),(706,1085468127255675049),(711,37783174879837282938126358),(714,128108541313192),(715,5608467799828595417175),(717,199027308986435),(718,3449203),(724,1040428282691068039),(725,30225285546889652440727562),(726,1080990361923018823),(727,1058470170803470504),(729,1085463728806281351),(736,9335137990317962666160),(741,277331515939561726010775109666),(742,1630361895557537869),(743,1253511),(745,1080947479962943520),(747,1080987066341130273),(748,1139539913106366621),(751,50583642456090),(752,102264782405689),(753,76171219020333934464827560),(759,508960090112852000),(761,1058448728514551943),(771,63779392733266),(776,9335137998015282348220),(780,67707741789493700533157913),(782,4612203982416274448413),(783,1139543211641249949),(785,4280081524847844720672),(791,76473450479742294387597524),(796,113652751979875015265288244),(797,15200626076826246447136),(799,15101296721),(800,139100771729565),(801,4243215057748501389391),(804,3288653839),(813,53332488683552),(824,4237642504136466491768013975001586379390394402),(828,8892357563211104788655),(829,68727194976312),(830,30790016974870),(836,432),(837,14351864145614343323654),(839,14499438098204019736582),(840,14315123789751604543522),(841,14942159955973048975366),(843,15089887040847405711394),(844,80273879416966),(845,11806970149549589790752),(846,4169432579003828797472),(847,8634112177563386011744),(848,3547451),(849,14429593735),(852,420),(853,5387097863744825597977),(857,1693410641006223415),(861,3318049),(862,14499591230488700059682),(863,563012083009732650),(864,12483747926),(865,14499591248083033849922),(866,3187043),(867,11745312907),(868,3186983),(870,940939013525403965817992208413),(872,14429692051),(873,3186987),(878,111829881547431942942285874),(879,139103322202320),(880,3187015),(881,3383607),(883,3449143),(884,16980418780),(885,3547447),(886,1612416766616289350),(887,47832447205401),(888,96218610016391),(889,27808651491857247890653213),(890,66194370657973198062354454),(892,7785349176),(896,563013732679909480),(898,3547457),(900,416),(902,123155772538913),(903,14942313105852063088706),(904,1035908187906162790),(905,15052993570294320398402),(907,15089945614031377539106),(908,1080944184179867760),(909,702641815480746012),(910,1612345298024587305),(913,1013427577862815896),(917,1053922586415644778),(918,9335137998015148269772),(920,118209245290641),(922,2028466290842674116885172300431366),(925,428),(926,3416411),(927,96768768565387),(928,3514715),(929,424),(931,6980042808),(933,522465391034163225),(934,103367400792108542871592982),(935,1058466323049701515),(936,14942313108601580388418),(937,8265105198911530434592),(938,53332220182560),(942,132506252288153),(944,32989308665882),(945,8634112156672665083962),(946,12765561280206010277917),(948,1062978719373934731),(949,3416427),(950,3481963),(951,103375480398456633684475911),(952,13355924648406880313355),(953,8855446079355061403737),(954,517972787932479526),(956,4280081522648351703072),(957,63779258556504),(960,131956428898385),(962,8892393616199057277072),(963,55616786497414924738887814),(964,1139544862318485724),(971,1441184320109936669),(974,83568857112654),(975,9335151511563212128465),(976,68727195009084),(977,3691380768),(978,481935743771099215),(981,1657386792527913008),(983,139103322112157),(985,563003285842886688),(986,563012083009585200),(987,1080947483117223969),(989,4026925088),(990,32989308600346),(991,259998541189180248672323338274),(995,7896026202252887867535),(996,9298240006262598221958),(1001,579424854020289055635369484460),(1013,684627416971264024),(1030,98416626581638),(1046,12618090910408166268950),(1048,72846193360509895997751472),(1050,837749804301860922),(1051,86321730314382),(1054,626470506071762928445400178892),(1055,1693415589211209784),(1057,981864992377716826),(1061,125903880405126),(1063,1585320401323089952),(1065,63777580441625),(1067,4612203980767074123808),(1069,53330273763357),(1071,1135006073687965820),(1076,986391135013691527),(1077,62129319903288),(1078,123155772473377),(1081,111229809129352856005836879),(1082,846820508149126327687409426454),(1083,102814740168732),(1086,102266795671609),(1088,1053962721878532243),(1089,1085497268005109960),(1100,1008923976758140986),(1130,7261682063566961941832633420562511),(1163,12322861933837510909966),(1174,9335137998015014084826),(1175,508960090113040416),(1176,196819561537603),(1177,196819561537571),(1178,12282175630),(1180,106394770266968808303108128),(1181,1035951067181686880),(1182,72544035336753077767831608),(1183,8855139800491848597592),(1185,3449209),(1186,3088705),(1187,188030850195478),(1190,16174686381),(1192,10336018567),(1195,827014676889565655717609332750),(1196,1228945),(1197,1612350795918622790),(1198,3383611),(1199,10336018579),(1201,3481959),(1202,14429610126),(1203,113647882516881594819444832),(1207,1062978719844090060),(1208,120960977551547),(1209,1058448728514674830),(1211,8855419025868775497821),(1212,10537296014),(1213,68916852234211894783967389),(1217,6774919088359793276237139554197518),(1218,321),(1219,72845197015616696140071048),(1221,170427993702438),(1222,1441220604195176496),(1225,9335151511563212128460),(1226,2629947),(1227,1139543212648366288),(1229,1139543212648317130),(1230,123709018415257),(1232,14429659278),(1233,14429667481),(1235,76170222544830296958304288),(1236,963850593868234838),(1238,1013428123927216264),(1239,1134987380043858044),(1240,4169428079254035374094),(1242,132506252443793),(1243,2892097),(1245,3481935),(1246,132506252411081),(1247,3514703),(1248,4612208486565724749856),(1251,70730646931632084994351118),(1252,3416379),(1254,1134987379708313724),(1255,1008886590141939808),(1256,837755852756664378),(1257,1139536065151606984),(1260,842269349196734606),(1261,175930249486368),(1262,138546317779022),(1263,7822338331537795268742),(1264,71032878246906568029356166),(1265,12215058489),(1266,1026919682631098536),(1267,11585073225236054728730),(1269,9297861653862831292448),(1270,1008908581313396769),(1272,3449175),(1273,3383639),(1274,3088727),(1275,131953610063929),(1276,1441220604195168288),(1277,96722330548270654896406560),(1278,138550948626493),(1280,3416445),(1281,123157516910649),(1282,963869287847886934),(1283,14315123807345938333762),(1285,12550611091),(1286,120409073827982),(1288,102814740168794),(1291,12618036865563303231567),(1295,14698070163),(1296,1261713),(1297,8855274878243026100282),(1298,1896072624640409638),(1299,8486484121853924925523),(1300,1026944424528289937),(1301,4280162589091381567513),(1302,1035930179346415677),(1304,1026944424931295389),(1305,1135035759427665981),(1306,1612350795918393382),(1307,129758144512187),(1308,80273610948686),(1309,12322906976431257542670),(1310,108203104115611853010952271),(1311,125909115543766),(1313,3481969),(1314,963872585039945786),(1315,1135030266030686301),(1320,1053962723422060682),(1321,1666400589322010674),(1322,1400971),(1323,309519165665512367493443182626),(1324,13651108582383788974135),(1327,517964540790104090),(1328,16174686377),(1330,10537320595),(1331,8855274888140710928435),(1336,16174686353),(1339,14698602643),(1341,1711436585595797564),(1342,2028448957264014187361744988487686),(1343,12322888959833724805134),(1345,102816485294234),(1346,1693417238075727897),(1347,3416435),(1348,1008926723457204320),(1349,8633913992245169733770),(1351,1139543212648317098),(1354,1657386792527716369),(1356,129207784136843),(1357,1139543212178546904),(1359,1026944424864284817),(1360,139103322177693),(1363,53332153073696),(1364,1261591),(1365,15705268371),(1366,842269349196808334),(1370,8633913992245169840270),(1371,16617114724944771795730637837180223498),(1372,16980074653),(1373,8117522241875204046988),(1375,3449191),(1376,1035927981263085710),(1377,819754099772031033),(1378,131953543487632),(1379,1026944424058880157),(1381,1026944424662982860),(1382,851282596235452572),(1388,959382729375531144),(1389,4026990624),(1391,1085492869623087313),(1392,7342856270845887814182767992504394),(1393,10201186361),(1395,1135033560404377661),(1396,123709421101208),(1398,1932092074401251350),(1399,563013732679901244),(1400,522480784801194034),(1401,15101296841),(1402,1441281085924638752),(1403,7505070978808051422927532427984912),(1404,1085492869622636697),(1405,1932092624492707862),(1406,62126366629905),(1407,8633913992795529773222),(1409,76170997447705630625464474),(1410,1666400589322141778),(1413,66196437098682903925309578),(1415,1139536065151049873),(1416,12987016787981637378080),(1417,11745239063),(1419,940931148534666677370927677496),(1420,1053963273782313164),(1424,13356005721448725102666),(1425,8892393607395178643488),(1426,1026944424662892697),(1427,132502963167313),(1428,132505110650929),(1438,1228815),(1439,409871001766641678),(1442,13577312604388730871887),(1443,30225396254380090508771338),(1444,1058449279075868826),(1455,123709823844433),(1457,3514711),(1458,8486322025257252274310),(1461,123314123386407213708361757),(1462,1085463728604979342),(1467,221207),(1469,981868841540862042),(1470,12550643854),(1471,73753109108664451860971698),(1478,1058470171877130378),(1483,1049465169229701254),(1488,1139543212648267957),(1491,1135026960717471834),(1495,12617998490),(1501,98416425255046),(1503,788210208669253766),(1504,981902926401323098),(1510,810742502202146832),(1511,12765628834750780792858),(1513,11437499272096421175334),(1520,963870386017198219),(1525,1008892086827352125),(1526,12550643862),(1529,13208332681419566997542),(1532,120409074057386),(1533,11745304711),(1534,14698094739),(1539,842269349062525062),(1545,9298244509318241452204),(1547,99517547561103),(1548,846779546565034131),(1549,12282183833),(1551,986399381686542483),(1552,12282388627),(1557,1008891537675518010),(1558,6641602578040726118458),(1564,1080992561818869838),(1566,69519950030899164897984651),(1567,1053944578930204827),(1568,96217066496016),(1574,2028466291749516073564784185065478),(1578,8670987648018593210506),(1584,842274297670394003),(1585,15100256345),(1588,1026944424327389329),(1589,96768768532615),(1591,96768768688143),(1592,8892357587952868196564),(1594,990912328639144093),(1596,83568655515672),(1597,1693417239149862968),(1598,8855378519866314449039),(1599,123155503587415),(1600,123159664853081),(1605,96768768655499),(1610,100616790794378),(1614,1026944424528707788),(1615,8412728729038447386839),(1618,10268844167),(1619,1080994218401956011),(1622,810742502202245148),(1623,13208386729564038815782),(1625,1134986279256858705),(1629,14698340499),(1630,100616522383502),(1631,15772459226),(1632,16175112368),(1634,72846488521905530851418279),(1635,12282208403),(1638,15100256337),(1639,1135033558256984169),(1641,91819288445062),(1642,11745280145),(1643,824254949210833034),(1644,111829881506892948957519927),(1647,14698274955),(1653,8412728729038313152669),(1656,1062978719843836079),(1658,8412557571359201657000),(1665,594245071879327059109264850984),(1669,12618090910408098652182),(1670,8080516174183870578843),(1671,11437499272096421175318),(1679,8264979098121628237856),(1680,67707889381477186628796509),(1681,8265105214309727010905),(1682,47153494062834282639663137),(1683,702645114417979425),(1685,70729023428980979902242951),(1686,1080947480969617441),(1687,1035926881885814886),(1688,94911671576630870917136428),(1689,96723363782084074471358512),(1690,1103501220080320664),(1697,12617998493),(1702,1134990677303369817),(1705,1058470171944280203),(1708,837753100084912186),(1711,10537345171),(1712,11745312913),(1716,10537279627),(1723,1026944424595398801),(1728,10884029392041627942946),(1734,14698029195),(1735,12282110087),(1737,111230030877649032968880176),(1740,8855450582957910327440),(1742,1135030265761988697),(1750,842273747645841542),(1751,1080947480969551959),(1752,1035945572240769113),(1755,30225912763214154443350056),(1756,1080987070233444441),(1758,120407731585158),(1761,1058442681200550027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22820a7c2cd18f5 0x674129831108b6 0x220c660840d0342 0x1aa44a1814f121e) (w 0x222469783730f42 0x236c32a865100c6 0x217c2b0835f0296 0x134c0d181a1033a)) (q (w 0x3a401688a08297 0xa9c23283130342 0x79405188a081d3 0x23ac19c85b119e2) (w 0xd941b1855d01d2 0x16741b9814b0ac2 0x6840ce81a30d52 0x1dea0a7c01508ca))) (q (q (w 0x236c3288d2f05fa 0x6740d18373029e 0x21aa0a7c14b0342 0x6740d18ac305fa) (w 0x6fc69782a70342 0x68c0d0819d029e 0x19c463d414f8296 0x280452184810916)) (q (w 0x1c243a1877b1286 0xdcc6978a050d52 0x222414486530caa 0x22d44248553029e) (w 0x68c0d0819d10be 0x93c1d083dc829f 0x1d0c054836f1376 0x68c14486531a5e)))) (q (q (q (w 0x52c1b281a1033a 0x15842af85ff07ca 0x11940a7890f1192 0x62e166898c82df) (w 0xf741d089711142 0x17fc1f280a906de 0x330411a85610abe 0x26ec34487051192)) (q (w 0x89400a40a98e86 0xf7c1ee806d06d2 0x93c19c83a10b62 0x15841b283630aba) (w 0x66e0df88c907ca 0xdcc0cd80e911d5 0x26ec0548907037e 0x217c35487430b3a))) (q (q (w 0x52c0d181a1033a 0x15842af85ff1982 0x2224232814f121e 0x131445040a982de) (w 0x25bc0f280a301d3 0x15841b1855d0b62 0x28e32a888900c6 0x150c309826301d1)) (q (w 0x1aa42ce80a31216 0x18c4448d2f06e6 0x2a446d86550ca2 0x6840ce81a30296) (w 0x2f3c08b80e88147 0x1c2420f873d11b6 0x134c1af829b0f4a 0x28c08688eb0dd2))))) (q (q (q (q (w 0x2282054c8c91216 0xe840f286f3146e 0x68c05485af0b62 0xd7c14d819d0aba) (w 0x15842b186810612 0x43447586e909a6 0x2d429e40a98146 0x1a04184815908fe)) (q (w 0x281469785610ac6 0x6740d181a100c6 0x28c08686890e0a 0x196a051c0a9037e) (w 0x245c3ed40a99a46 0xe9c0b08d6100da 0x26ec05188f91192 0x23ac65f890b0e86))) (q (q (w 0x68c1998503029a 0x15842b186810342 0x2b6a05ac0150dd2 0x20840b883091586) (w 0x15842b18681065a 0x67405a80a311f2 0x2a2074c1a10346 0x1ba426980e90caa)) (q (w 0x1a04196882102e2 0x28c47c85610ac6 0x6840d1819d016a 0x2d62dd84848153) (w 0x23e448783f11191 0x3a61f284370146 0x1944086caa71409 0x23e40d0819d0346)))) (q (q (q (w 0x18c08641178146 0x68c0ce80a311f2 0x161c331410d8342 0x19544448ac303c2) (w 0x250c46d84970e26 0x2a9c3aa84e709d6 0x4341b983cf0d52 0x21242a981171a5e)) (q (w 0x217c05188f9116a 0x6840d1819d0152 0xb3437c40e981d2 0x19441b988891a46) (w 0x2a405181bf0ca6 0x4360d181a1033a 0xb8406080db0211 0x35a4652800f1096))) (q (q (w 0x5e441087ff179a 0x68c51f817102ee 0x28c47c81a1033a 0x1ffa086c10d01d2) (w 0x1aa44a18a850b9e 0x28c47c86551112 0x2a4086806306e6 0x45e0ce81a10346)) (q (w 0x268c08b805113bd 0xd8c1af86d11342 0x250c54287ff06ca 0x23e432a88890d52) (w 0x2a403183730146 0x4340ce81a10346 0x1cc616884a822f 0x2684072815f194a)))))) (q (q (q (q (q (w 0x208404a84ef003e 0x250c54287ff022e 0x18c44483730d52 0x28c47c810d0caa) (w 0x6840ce80a910be 0x31d204ac0e90346 0x121c2f740a389f6 0x128c1e740a9859a)) (q (w 0x43604a8b0e81d3 0x1cea08bc9f50ccd 0x98c529414b95da 0x53e04a8a28829b) (w 0x198c333862d1b39 0x5be04a836682b3 0x2b2a0cdc09513a5 0x25456f419d812a))) (q (q (w 0x68e04a8b248343 0x1cb2004c0950011 0x25425041a9812a 0x6e604a862e836b) (w 0x14420ddc095096d 0x25463441d3812a 0x7ee04a8c7083eb 0x3312112c09519e9)) (q (w 0x2541c34229812a 0x8be04a89e48457 0x28c2122c09519d5 0x254006424f812a) (w 0x94e04a82ec801b 0x2a7a138c0951aed 0x25454d429b812a 0xa8e04a897a853f)))) (q (q (q (w 0x172163c095081d 0x25457c405d812a 0xbb604a8c9c85d7 0x9b217cc0950fa5) (w 0x2541ea426d812a 0xc5604a83d685fb 0xa1a18fc0951079 0x25433c4287812a)) (q (w 0x77604a81dc865b 0x108a198c095158d 0x2540334359812a 0x81e04a820680cf) (w 0x20c20a9c09502a5 0x254073435f812a 0x86604a821881cf 0x2fa02fc09500bd))) (q (q (w 0x25406f40bf812a 0xd8e04a83d281bf 0x1342047c095011d 0x25464f4365812a) (w 0x25604a81bc86cf 0xd841ad824f0375 0x15e06980568377 0x178a0dec0630069)) (q (w 0xa0c1f0435b887a 0xd4c1aa8b048507 0x79463783e286c3 0xd3c39d821f137e) (w 0x1e8a1b9c35506a2 0x26fc1f183dd010e 0x1f3c1a8834f0e76 0x541b98235049a))))) (q (q (q (q (w 0x37a1bec8ad06e7 0xd3413d82350612 0xd5452c40df859a 0x134c3b2437f86a6) (w 0xd6429c88151162 0x22ca1c3c35305d6 0x34c3f98387090e 0xd3c23784b308fe)) (q (w 0x1e2c3a08b6306a6 0x22ba1c3c1bf06fe 0xd5a1c3c3870ca2 0x22fc2e881a9095a) (w 0x11bc3998a8706c2 0x22bc1a9834f08fe 0x20540b888b28353 0x1c141c884f901be))) (q (q (w 0x11bc0ec87391162 0x22bc1a98351069e 0xe1c44a81bf0ca2 0x766269837d1172) (w 0xd5e243805f1165 0x27cc3c4879909b5 0xb341ab846f03b2 0x19444578353069e)) (q (w 0x7661be88b9037e 0x134c1ac84b91161 0x11bc24388b30a72 0x1e2c3f98b630e82) (w 0x76445f836101f6 0xd3c32888af0352 0xdf445c835306a2 0xd3c0a540fb837e)))) (q (q (q (w 0xf8a0d4c8af06a6 0xd440b1806d0926 0x124c1ee41d9869e 0x6a406481d886af) (w 0xdfa0d4c063115a 0x20520a3c1a9028e 0x11740b683091a86 0x8d412687cf03fa)) (q (w 0x7dc67880330c0a 0xc6c1538147112a 0x22b2019c0fb0352 0xf941a8834f06ae) (w 0xce16688650066 0x22b401983731171 0x13e417484ca8067 0xd4c1aa825881f7))) (q (q (w 0x2194589894683b3 0x51e0a38894849b 0x1b42f489730b35 0x15d41f183dd034e) (w 0x2afc4dd876d0ade 0xd441a786a90e86 0x22ec45b886506aa 0x51e0a388ad0066)) (q (w 0xfd43e786510499 0xd441a788ad07ba 0x26fc0a380331176 0x7ea019c73b16c6) (w 0x51e1ae84f90392 0x726019865510fd 0xd4c1a781d108dd 0x22bc24381c9115e))))))) (q (q (q (q (q (q (w 0x22ba0e4c8b30392 0x196445d846f040e 0x2afc45f893112b6 0x181c35481d916c6) (w 0xd4c1aa834f0e76 0x194c45b81a90392 0x61a019c03310fe 0x6dc6a9820b0276)) (q (w 0x3cc07789cc830f 0x2ab4541800c8353 0x3a2049c1f70126 0x1e5a074c0330682) (w 0x27e445341c982d2 0x2e820ecc929111e 0x2241a641fb925a 0xe9c03c83e3010e))) (q (q (w 0x1a2438287431376 0x1041558a7c80f3 0x1cd459f84b9097e 0xcc20f848b0902) (w 0x6145f9884c810f 0xfcc14e408982fe 0x14ca103c9a713d6 0x7ec0ee420b890e)) (q (w 0x7ee0198ab683bb 0x246a126c42915b5 0x123c467843b037e 0x3244708bfd100a) (w 0x966031813302be 0x2c0038bbb143d 0x2c5858014853b 0x2cc50f42ab8266)))) (q (q (q (w 0x248214ec29d0556 0x32416542ab8a86 0x32ec5fe813302be 0x96612c829d114e) (w 0x202102c6b50409 0x2060058007021a 0x238214ec653009d 0x23c4144865514be)) (q (w 0xb2e4af811104b2 0xf440a4815b138d 0x31f425283e500aa 0x233c32985390a76) (w 0x1394494808115e6 0x58c03682cb09a6 0x36c478829d11fe 0x964003838f114e))) (q (q (w 0x1564af811f104e 0x2cf439d89bf0505 0x14ec25283e511c2 0x137c47f88cf0a72) (w 0x215404d84d312ee 0x96406d88f1121a 0x2064af811f104e 0x26b4081839508f9)) (q (w 0x6ac1a24149894a 0xfbc5038c4d0d8a 0x25643f08b3d14fe 0xe8c0fd81bf1236) (w 0x258c25e8bcf0752 0x1d0c20c89bf0e82 0x238425785df0e76 0x215404d88cf0292))))) (q (q (q (q (w 0x44406d88f1121a 0xe3c45380b70156 0x47c4138259000e 0x20402a888f12be) (w 0x81408d40558066 0x145c1e3824d10b6 0x15447f84290bae 0x47c45388270102)) (q (w 0x1c4af8111071e 0x964478890d10aa 0xb640e440558066 0xf1c37d88270103) (w 0x11cc0df85ac8237 0x23c439d8b63105a 0x1b4447081e3091e 0xa9c12c8055100a))) (q (q (w 0x56c663888e82b7 0x15408d880482b7 0x1314453411b82b6 0x19044bb415b8236) (w 0x34b43d9865b1252 0x96447882750393 0x1dcc47f811b114e 0x7220fdc05502b6)) (q (w 0x7ec0f182210542 0x23fc0ad88e10ee6 0x964478800b000e 0x56e08d88a700aa) (w 0xc0c18482d915b5 0x229c0988055100a 0x2c003880d0236 0x5a408d88a70262)))) (q (q (q (w 0x1e4138055100a 0x14f41f28283119d 0x26c110847f0906 0x2014478890d10aa) (w 0x2df403680c900aa 0x26fc5f680ef11c2 0x229c0ad80070e76 0x1eda0adc2590236)) (q (w 0xdb418484771442 0x2fb4076888f02b6 0x46c4538131000e 0x1d42003c055100a) (w 0xcc34940558066 0x56e019831c8237 0x1c4a0e4c0330e1d 0xcc36141e38066))) (q (q (w 0x816019868a83f7 0xc82110c0330d1d 0xcc3df42758066 0xa760198b6a8507) (w 0x295a001c0330005 0xcc19242a18066 0xc7601984e28597 0x7aa190c03307d5)) (q (w 0xcc12541eb8066 0x92e60380148067 0x209a192c43f0029 0x148c009434582da) (w 0xd3e6958afe8027 0x2702014c45b0051 0x2a2c00a435189de 0x7de0fb801486a7)))))) (q (q (q (q (q (w 0x520dbc1b70029 0x2a9c472435580fe 0x183c57d435787e6 0x34c429867d0e76) (w 0x1fc4d7436185a2 0x1bc400a407f802a 0x8ce119801486db 0x521b9c4f91741)) (q (w 0xeac3b842df85be 0x2f412e829086fb 0x1af418582d50c6e 0x6b4365822103f6) (w 0x4845fd8718817b 0x32c04688051346 0x1a44102809b01aa 0x243445384290616))) (q (q (w 0x11c17940cb90aa 0xb443fa41fb85e2 0x97610286908443 0x2efa094c1290029) (w 0x5ba148c01500f6 0x30606d80c1130e 0xbc640285ad0515 0x223a0fcc1f90ed1)) (q (w 0x15a430942f394ce 0x279c4ca827a86ff 0xcbc0e982a4870f 0xa9638b81e283a7) (w 0x90a197c4d300a5 0x262c185830d038a 0x521c7c27b0f46 0x3244ac407b80f6)))) (q (q (q (w 0xe5662080148723 0xe6624f82451575 0x59e3f281671055 0x73e41581cf104d) (w 0x521cdc0e512b1 0x5e447d422d845a 0xd540b143a38fba 0x52079c0f30753)) (q (w 0x23c29c42498492 0x1e840b3408f89f6 0x134c27a806303ea 0x59e02c85390a7a) (w 0x127c1b3829b00b5 0x3d4047821d02ce 0x23c4fe815f01ca 0x8740af80e501ea))) (q (q (w 0x440488958811f 0x1c6c0b6816902cf 0x3cc0478137024a 0x143c25a408f94ee) (w 0x49432a80390e36 0x29dc0798111026e 0x3fa0e5c08f0396 0x29dc079871b02d2)) (q (w 0x268c6c6805a81ff 0xd8c19840ff81fe 0x3fc4d184fb15e6 0x23e047842d0396) (w 0x273c0bc817702cd 0x3f40478a7701e6 0x1cc07589ce81ff 0x1c3443680e502ba))))) (q (q (q (q (w 0x23c53b80f301fe 0x4940758a8881ff 0x29dc04780ff026e 0x27f4061408f81e6) (w 0x1c341cd886c81d7 0x5208cc11901ff 0x58c36880c7818e 0x4c5e0415d81fe)) (q (w 0x464047815d01ca 0xa52009c0ff01fa 0x4c07e80f30da2 0x5cc3e6401381fe) (w 0x484032839881ff 0x129401886ab094a 0x3cc28586d10a7e 0x14f4252805a8063))) (q (q (w 0x19401882ec80cb 0x268c06e89a08063 0x5cc02c8091094a 0x3cc00881970326) (w 0xc601880fd0da2 0x4fc05b80ab0291 0x3944d0815f00a2 0x23c079803100b6)) (q (w 0x65c17040318026 0x10bc08480370caa 0x7d4081845715b2 0x39425280f30812) (w 0x18a01bc4a50a7a 0x1c6c3d781a90cf6 0x3bc07a89e302d2 0x256423f805901e6)))) (q (q (q (w 0x32b2028c0370a7a 0x6540c9816904e2 0x1ec4b280f3032e 0x144202819d00b2) (w 0x4e0188013006e 0x33546b086511879 0x4c00a865500e6 0xcfc23d40138062)) (q (w 0x2c5c33140318186 0x4e2628012806f 0x1a8c3688d690521 0x11ac51286a880a3) (w 0x57c06d837a80b3 0x48408f872a80cb 0x5c44128ca500ca 0x19629181ff0216))) (q (q (w 0x1d1a047c6c70029 0x9ea048c755164e 0x12410f40b78612 0x7bc00a4047808e) (w 0x30e2a086ec8093 0x5206ec32f0cb5 0xf9459140e59692 0x24e049801481df)) (q (w 0xaca079c1b10029 0x34c21d40f5834e 0x42e19e81428207 0x1c2454382f307d9) (w 0x4861fd87548233 0x1bec093810b0a51 0x42e38489c9078e 0x12620a1c6bb02f5)))))))) (q (q (q (q (q (q (q (w 0xdbc0ab4149883e 0xe8c06880d9142e 0xf1c3a487810eaa 0x34639d8b63137e) (w 0xac206cc2350f75 0x98c1c741579b02 0x59e188838682bb 0x5c643e867b1155)) (q (w 0x19820bdc2eb1011 0x8d42bf854b128a 0x67631686030bfe 0x250c2a58b290cc1) (w 0x19cc3d887ad0e0a 0x18b4188819d0b72 0x904200863a833b 0xf9c27585308353))) (q (q (w 0x27f427787a08363 0x224a0e5c8ab1026 0x55a0f7c1270f46 0x7fe186830b047e) (w 0x224c42e891502b9 0x155c2ac8b4482bb 0x7fe0ff827a843b 0x146c0f184910641)) (q (w 0x40d741b18362 0x1c5c348872f0d92 0x2d8c22e8239047e 0x1e7c36f40018e76) (w 0x6be27c821905fa 0x2294453802f1155 0xbe418480d8843f 0xd7422a81d30d06)))) (q (q (q (w 0x2c6430f86550672 0x37a06cc0150a06 0x125c0ad41d3930a 0x56a148c7770922) (w 0x24bc20a851b0922 0x7fa10ec21d07e2 0x222c13187a3059a 0x1bec48d8905109a)) (q (w 0x7fe35486e7078e 0xa6e0f385c30b45 0x234a170c6551b39 0x11f2170c2e1125e) (w 0x564064841708fe 0xb3433e86170bde 0xda4170889304c6 0x24a42a18ccf12b6))) (q (q (w 0xf1c3cc891f124a 0x566354859d157e 0x79e0f382110b45 0x84641182eb1001) (w 0x1d1c3f2847f04e1 0x1682138c587047a 0x16e42c384851b6e 0x2bfc0d38229195e)) (q (w 0xbe414088a5113e 0x197c00d843a8503 0xdbc3ba856f035a 0x84c1e141ad8a86) (w 0xb5c19e87ab0bee 0x17c2170c58105aa 0xcca176c5cd0b7a 0xdcc3088acd05fe))))) (q (q (q (q (w 0x1543604147828e 0xb5c2e385c90322 0x198c38089db10fa 0xf1c2c086fb0f32) (w 0x20cc45188a70ef6 0x52179c62d113e 0xb4c0f442318462 0x7d4579872283d3)) (q (w 0x53e286810d029e 0x18e2169c21111f5 0x1f7217cc6970f2a 0xbf647d8801021a) (w 0x265a029c47f00a5 0x21aa061c1dd0186 0x156433942ff88fe 0xa441e743218ab6))) (q (q (w 0x91a148c3c7125e 0x91e00980a70916 0xde16a8635006d 0x1f343f8810d1155) (w 0x21ac1a185f6865f 0x2a8429d847f07ca 0xd32198c5810a1a 0x288c44b4333847e)) (q (w 0xb2616483328673 0xcce2e883b10f09 0x42e484810b1249 0x105c4c984c70cfd) (w 0xcf630986170c56 0x61442886bf10b9 0x2e9c30943438302 0xd861b087f086bb)))) (q (q (q (w 0xd8e29d8af30821 0x482032c06511f9 0x45c1454121892e 0x8843ce883e86cf) (w 0x225a110c8cf1196 0xda6451889b0e9a 0x1d43f841d183a2 0x336203ac8a3114e)) (q (w 0x1e02038c0d700e2 0xdce2e983cf0e62 0x52062c1370189 0xecc1f4437b88c6) (w 0xd72005c00b026e 0xe721aec26319b2 0x160426b84d50242 0x231c46188cf0a86))) (q (q (w 0x4863548abf1196 0x18646589dd00c1 0x273a1c7ccdf0029 0xb44087439997fa) (w 0x1b343fc410f8ff2 0x81c14c42d18fce 0x35640ba420793d6 0x5d63f887cd112e)) (q (w 0xa2c02b856b0e8d 0x2f4c1bf86628533 0x1d21bfc2630c5a 0xa2c4014075948a) (w 0xcf6131833c873b 0x337c5fe8bfb0f91 0x35406b80868747 0x225c1b4864306de)))))) (q (q (q (q (q (w 0x1d045b189bf1136 0x53448f43698e76 0xbc20a6c8a3144e 0x26f412743b38b02) (w 0x520dac1b5048a 0x29141b042458746 0xaa4416424f811a 0x15143ab80550cf6)) (q (w 0x18b412f826115e2 0x2d8c45388ab1136 0x1f400a40558e76 0x89e113801480fb) (w 0x5212fcab50029 0x322c00a426198aa 0xd8666b80148553 0x52114c2290029))) (q (q (w 0x305c00a43a398d6 0xd3e1a78014876b 0x521e1cd0d0029 0x276400a43c598fa) (w 0xf4e2c2801487a3 0x52137c26f0029 0x318400a43d59b86 0xf762d4801487af)) (q (w 0x521f0c40b0029 0x3400a42bd857a 0xf8e39f8014801b 0x5202ec05d0029) (w 0x21a400a43e78b66 0x9b6136801487d3 0x52196c32d0029 0x2d9400a43eb96da)))) (q (q (q (w 0xfde210801487db 0x52111c2230029 0x17cc00a43fb9606 0x39e07380148803) (w 0x52101c2030029 0x25400a406f80de 0x76e0ed8014812b 0x52014c0290029)) (q (w 0x61c00a440595fe 0x10264f08014830f 0x52065c0cb0029 0xdcc00a41f983f2) (w 0x56140801486e7 0x31fa053c013014d 0x2bc34c843b01c2 0x1b40b081630192))) (q (q (w 0x3492070c0a714fe 0x20d2140cd270b9e 0x102e2e78d5f01fa 0x582207c18d1719) (w 0x4c208c15f0f8e 0x1066640893e882b 0x582168c2d11011 0x15c03681a704be)) (q (w 0x23d446988091476 0x118405382908837 0x8d41d181628843 0x229a1a6c6fb069a) (w 0x108e44e88a308c2 0x16e41d083a51b25 0x7941a085b10b6e 0x57c08882f713ce))))) (q (q (q (q (w 0x1ddc3a086a10192 0xf1c39d86890cfa 0x98c05382cd0636 0x69c11a82308853) (w 0x1a243758bd303fa 0xce42108896885b 0x227c44e88a3114e 0x56c0744339859a)) (q (w 0xe04225855b0fae 0xb1c4358c7b0482 0x1ec0c4878104b2 0xec4216822d06aa) (w 0x7fc1bd82350616 0x166415387a304f6 0x1bec166831b0cd2 0x69c1e387990eee))) (q (q (w 0x1a24375898b02fe 0x2ff414a40e984c6 0x2c0adc3a912b2 0x3a400980a704a2) (w 0x98c166867d0192 0x1f5c14887d081d3 0x1c63d82410ab6 0xd5403d81890f02)) (q (w 0xdec11a842d045a 0x166415387a303fe 0xf1c3cc82cd0cd2 0x1a24375898b034e) (w 0xce4074842904c6 0x74a074c6690b32 0x3a415383130026 0x35641cd87cc81d3)))) (q (q (q (w 0x21ac05380350352 0x228c44e8423078e 0x6a6153887d114e 0x8fc11c830b05f1) (w 0xf1c3d18adb0f32 0x96649d823f859a 0x3a415380a90379 0x1fec64083668523)) (q (w 0x23dc12c429591ae 0xa4444e8259908a 0xd32148c66901d2 0x1c64163c355078e) (w 0xdec1668291000e 0x26fc0704291854e 0x256406840e18e76 0x173c49e80db17fa))) (q (q (w 0xbe6063869881a3 0x5dc24380d100ed 0x25642194339814e 0x173c4e780db02be) (w 0x231449d836f052a 0xb3419c88fb11fe 0xdec1488013014e 0x3bc1054291854e)) (q (w 0x74c14840ef890e 0xf940ad80c283a7 0x38455f80c904a2 0xbe20adc6a90876) (w 0x11342e7811d1abe 0xe6208ec17700ee 0xf9463f80c30b9e 0x1aa4070815b157e))))))) (q (q (q (q (q (q (w 0x47447d88c506de 0x18c01a837b03a6 0x30e15380e90522 0x247a070c3090f75) (w 0x24a448188d3043a 0xf1c18887490eee 0x166416681a915b6 0xdec06840e98186)) (q (w 0xa9c0bb848700ee 0x34607482cd014e 0x18cc0adc6350065 0x259c12383790622) (w 0x23fc462893b1206 0x1e9c068884511ee 0xf1c37d87770f32 0x30c07482a70352))) (q (q (w 0x1d1c028889881a3 0x78411e85870f9a 0x2b6c3a489fd0362 0x22ac44b87a3078e) (w 0xb34419889f1146 0x1fc368835681d3 0xb34153842d02ba 0x1a2437583c70df6)) (q (w 0x1acc2c3824280ff 0x1fc031803506ae 0x8343cc89fd0616 0x247c3d183c715b6) (w 0x179c42e891511a6 0x30c07482cd01a2 0xc4456d415d854e 0x3a4166815d02ef)))) (q (q (q (w 0x5dc48140e98186 0x30c16680e9113a 0xa9c1bd811c8187 0x21b2074c0c301a2) (w 0x11344e7815d9abe 0x10ec46241778b9e 0xdec0bb82511902 0x23ec0538013054e)) (q (w 0x30e06880c301d2 0x1f32068c3f50d39 0x21ac120847f04a6 0x1e8c37d80df114e) (w 0xa9c451887d078e 0x143402940e98186 0xbfc51640539542 0x209c12087c304a6))) (q (q (w 0x1e8c56d879700a6 0x1bec07480c3059a 0xbac08940e9878e 0x3a2089caa1036a) (w 0x3a61e386fb01be 0x256451083a313a1 0x1ec21641b18f9a 0x245466787e5047e)) (q (w 0x27f40d8852910ba 0x1e8c56d82350482 0x3a415381d9059a 0x1a20e9c3c70df6) (w 0x1a605f835f0106 0x90a041c1bb0362 0x245448f827100d2 0x20c294830b10ba))))) (q (q (q (q (w 0xc244fe820d0376 0xb343d18adb046a 0xdec0e985e704de 0x1bec07480c3054e) (w 0x123c08b4069878e 0x90406840838516 0x229c44b87cd0b02 0xdbc04140d19146)) (q (w 0x1f443248a7e8107 0x17dc11c824100b2 0x156c129853d07ca 0x160463d847f1266) (w 0x1e643bb82cd10d6 0x2afc39d89bf078e 0x173c38c40598d52 0x16400382f101d3))) (q (q (w 0xdec2cc873b16c6 0x5a417e4059854e 0xe8c07b411782da 0xf144ac824912f2) (w 0x18ac0be81a306c6 0xe5c2ec8d2f0df2 0x1ebc28683fd08fe 0x16408b88231542)) (q (w 0xc4c0538523059a 0x1a400982a70186 0xcd42ca81b880b3 0x1642e881e90a4a) (w 0x1a400982a70626 0xdfc40440598186 0x1e64375859d1b62 0x1a24354838b0dde)))) (q (q (q (w 0x278c03a8263078e 0x29c00982a7048a 0xda207bc05900d2 0x21c47a41179066) (w 0x15b406a80d711a6 0x343c5e9837f030a 0xf1c3cc811706ba 0x1d044df86890dd6)) (q (w 0x35e354859d0e76 0xe2c2ce841d029a 0x29c00980f70d52 0x3de166805900d2) (w 0x2024188837902b5 0x31ec04184810ab6 0x1bec16683b310d6 0xf1c3d387990eee))) (q (q (w 0x22439d8b6305e2 0x2041c6a9157e 0xc440698057006e 0x20c482891f1002) (w 0x88417882470112 0x1e9c3758b63157e 0x1cec35486fb0f32 0x91403a83c70d12)) (q (w 0x1a405380130962 0x607b82cd00b2 0x4240ef80210a79 0x58c23f80ab020e) (w 0x1c06d886b02be 0x20a010c5cf0f92 0x1d411082f1048e 0x29c00980c30042)))))) (q (q (q (q (q (w 0xa9c1bd805900d2 0x2d8c1e38799059a 0x13840e440218e76 0x8e413a819109ba) (w 0x13044c68037048e 0x247c47688cb0622 0x228c42689051236 0x1bec3cc87a70042)) (q (w 0x1640348001078e 0x1ec04b4001859a 0x16c035840d14e2 0x4c1ac8ae906ca) (w 0x1d1a010c26f06f6 0x35c5e9835d0ad2 0x1bac2ce841d022e 0xb4a035c6890d52))) (q (q (w 0x289c316861d0e96 0x1ac451891f11da 0x634147406b8a46 0x114c22f80db1776) (w 0x6840d1853908b2 0x117411a852f0806 0xbac3ae85cf13fa 0x40c44b4075889a)) (q (w 0x29c00987f1148a 0x1fd43ce82988107 0x1cec5b186890dd6 0x29fc04287c08113) (w 0x8d429783e5081a 0xdbc1458809131a 0x2d8c03a80830112 0xf1c39d86fb137e)))) (q (q (q (w 0x2fa03ac2cd014e 0x1f72042c9b514e2 0x3e4226821102da 0x1f7404288228113) (w 0x224400817302d2 0x4c010806b00ea 0xb34153837b014e 0x30c03480590002)) (q (w 0x22ac31682148003 0x69c1c882b28043 0x8d412082310f9a 0x16634486eb03fa) (w 0x1a62ad85550c25 0x164120807b0f99 0xeec037405983fa 0x1f344e88a2080d7))) (q (q (w 0x27b427f81790b9e 0x4440374075913a 0x7406d80c680df 0x216510815f02c2) (w 0x2262e78d5f0e21 0x229c153887d00b1 0x7140bf815680b3 0x7f45e9830d0616)) (q (w 0x1a434486eb15b6 0xb3413186a90b3a 0x30e1c48d0a812f 0x35e2b2809700b1) (w 0x10cc17c40f78002 0x2aa42e7827d12b2 0x19f403b81a70192 0x29c16686ef1316))))) (q (q (q (q (w 0x1d413186890dd6 0xc54550410781ee 0xd9412780550213 0x29c00985650b32) (w 0x407b889f020e 0x43401c8054822f 0x173c0b687cd1442 0x227c08b80ad1026)) (q (w 0x3dc05385650b32 0x103a01cc1070002 0x2aa41d4811f025a 0x98c166867d0192) (w 0x14e202ac36501fa 0x1d844fe803b062a 0x2aa44ac811100b6 0x98c166867d0192))) (q (q (w 0xe408380f700aa 0x43401d85388073 0x2bc09f4055862a 0x16c4ac8a2117c2) (w 0x26dc07740af8026 0x63c69840ef806a 0x46c36786d90562 0x37c32880ee81ef)) (q (w 0x274206fc2a70ba2 0x225a077c9a30b9e 0x3bc6ac877907e6 0x21f444e80510f9a) (w 0x28841c14051854e 0x136444d8125112e 0xd444c86230ef2 0xa9c43e889d00a2)))) (q (q (q (w 0x27f41a8881280a3 0x37c455862d00a2 0x4153889d10fa 0x357c4e640518072) (w 0x25a06fc0fd0b9e 0x27c07b40978aca 0x343c0fd817f0036 0x1bec371895d17a6)) (q (w 0x204fc27b070e 0x4b2028c051012e 0x29c41b88a2107ba 0x3f408e8177003a) (w 0xe400080510a02 0x18b4515889a80a3 0x22ac3f88365006a 0xa9c08982eb036a))) (q (q (w 0xe207bc0510072 0x215a083c05100be 0x27f4455846918c6 0x21f407b8813020e) (w 0x30a083c051054e 0x30e0bd88f501a6 0x30c0b38b770b1d 0x6d44f18365006a)) (q (w 0x44e153811305d6 0x17c4fe82cd013d 0x98c00085650b32 0xe402881070226) (w 0x11340b687cc813f 0xe407b80ad1026 0xea409740ad813e 0x3f406480d302be))))))))) (q (q (q (q (q (q (q (q (w 0x18b42a383ca81a7 0x1e6415389e30186 0x343c37286e3150e 0xbac4f1836501a6) (w 0x5b43f240c3854e 0x13cc40d40f79056 0x4a411a8346820f 0x13d40b741138e0a)) (q (w 0x2bc57489b507c2 0x1e3208bc01300b6 0x41c16685470226 0x45c1ac844d01ee) (w 0x2b402f80c313fa 0x14404f8013014e 0xe601c8001054e 0x2028c10900a9))) (q (q (w 0x2462000c039037e 0x23f449088cd043a 0xe61e387770e92 0x1561b9884f0069) (w 0x17e354859d0679 0x134c28180550a4d 0xe40ff854300be 0xf1c3a486fb054e)) (q (w 0x17e00081a90cd2 0x28411c830b04b9 0x7f456d817f0356 0x1a243758bd31a1e) (w 0x1aa42ce826300d2 0x27e1e386fb0592 0x484588837d0cba 0x184c30b83c70e92)))) (q (q (q (w 0x1dac13186a90b3a 0xa9c0ff85430e12 0x79c68140a18152 0x233c38e86310a36) (w 0x1541d780a10f46 0x1dac55f83c70e92 0x184c30b84470e12 0x167415381ff0a86)) (q (w 0x27a02ac2630d52 0x23fc46280a186fa 0x150c30b80551406 0x1674153803903fe) (w 0x98c384876b0d52 0x6a4000866900be 0x44409280ea8073 0xe8426984c880ab))) (q (q (w 0xdfc0ff405f8c2e 0x1e6415382cd02b2 0x167434486eb078e 0x6a401c80010d52) (w 0x2b8402f816a815b 0x2b421389030d3e 0x1dac354859d00aa 0x6a413180010e12)) (q (w 0x2b4220405f8072 0x6a401c805f0216 0xe600087090ed6 0x2aac063806f0771) (w 0x255a02fc013071e 0x1ac036807b0f02 0x167439d89bf079a 0x17c13180130d52))))) (q (q (q (q (w 0xe6000803900ea 0x17e01c8001035d 0x16aa037c319168d 0x2b6c3dd82c50472) (w 0x2d4590804b00de 0x229c164805f1156 0x227c4518763114a 0x1c243b583c70df6)) (q (w 0xaac48d406f8002 0x247c21c87dc815b 0x18416680a0816b 0x150c30b87090ed6) (w 0x18613186a90b3a 0x185c20b838f14a1 0x288408580b50a86 0x1aa42ce826300aa))) (q (q (w 0x764037800100be 0xf1c37d82a700be 0x17b4070868680bf 0x10c5e783df09a6) (w 0x109431581eb008e 0x26fc30b8613088e 0x1aa42ce873b0e82 0x16f42df85b9086a)) (q (w 0x1c243b583a70b42 0xf7c22282ca80df 0x11c0218bcf097e 0x1bc12d85ab0d2e) (w 0x10d41d385a10b7e 0x1cec3a089bf112e 0x227c41987090ed6 0x226c45287631146)))) (q (q (q (w 0x1bec45382c900be 0x225a021c001078e 0x226c02188ab0176 0x1dac45188a5114e) (w 0x10e02f80010e12 0x141c167830900cd 0xa9c166869b15b6 0x11e00083c70df6)) (q (w 0x6ac1c2837d06ed 0x12744ad886b013e 0x2afc34886e1059a 0xb2403487090ed6) (w 0x150c30b83c70df6 0xc2c13186a90b3a 0x10d441c4067861a 0xf32034c1811082))) (q (q (w 0x19c23286dd11aa 0xa9c0ff8069039a 0x1dac354859d157e 0x11c13180010e12) (w 0x11e01c805f0086 0xdf468781ab0195 0x1c74166827b1316 0x1e8c46780ad03ce)) (q (w 0x1bec023891b1242 0x2afc34486eb078e 0x4384876b0d52 0x7fa023c04304c6) (w 0x11c08582a700c2 0x11c0ec80430002 0x10e1e386fb054e 0xdbc36e82ad0929)))))) (q (q (q (q (q (w 0x229444d81d1112e 0x2bda023c0011146 0x1ec4ab898307ea 0x17e1e6806b00da) (w 0x6bc08c804704c6 0x167439d89bf054e 0x4c01c80010d52 0x8201cc043014e)) (q (w 0xf1c3cc82a710fa 0x15455440218072 0x1bac16680479a1e 0xe601c80210d12) (w 0x233448c89b10fbd 0xe402f811880ab 0x4c053802104c6 0x1cec4df82a70086))) (q (q (w 0x8600086a90b3a 0x8201cc3db0f81 0x354001404381ae 0x28ec238876f0082) (w 0x14ec29c83e508fe 0xe9425c84d3028a 0x225c44d83a7083e 0x20cc4528075035e)) (q (w 0x1d045b189bf014e 0x72001c0010e76 0x10603d80c702ba 0x41c5bd8a651085) (w 0x19f202fc0a7021e 0x1861318aa9059a 0x12c06a859f00e1 0x1d0417b8031074a)))) (q (q (q (w 0x107c0c18cd90e76 0xc6354859d014e 0x17c018811100c1 0x6bc018c6890dd6) (w 0xd5403e807b0082 0x1594000800300d6 0x1aa025c0430042 0x19e03a80618082)) (q (w 0x11fc2698b5f0f69 0x87c0b880190682 0x19c1e387a7054e 0x229c00088a50086) (w 0xc200cc04b1156 0x842b282cd008e 0x1f403d86890dd6 0x64021806b06aa))) (q (q (w 0xf6c19740198096 0x20c3bb80f90b02 0x6fc4518897078e 0x1d445380190cd2) (w 0x18d4152402180b2 0x31ec12387ab06f2 0x227c419887d0b02 0x110c1e387990eee)) (q (w 0x2564064843b0296 0x225c1b78a950f9a 0x22ac2dd82a71146 0xf1c3bb88a5114e) (w 0x16405380010042 0x10e07a825e8043 0x288403d80478192 0x6fc010404b92b2))))) (q (q (q (q (w 0x160411f40218032 0x1f743ec87c500b3 0x6f2034c7a30482 0x962037c019054e) (w 0x19a4010806f0152 0x64031406f8032 0xf04227828280e3 0x82c35986f9013f)) (q (w 0x1c401a8db9109e 0x1e8c13d820d0616 0x215448d88ff13ee 0x1bec01082a700de) (w 0x1be1e387990e92 0x1a2437582cd0085 0x5840b180c90002 0x3a2021c06f0082))) (q (q (w 0x6fc021406f81fa 0x32407a40438032 0x8d438c84fd0552 0x1e8c12682c70dd6) (w 0x1c15389f70d12 0x1be003806e80e3 0x14a448a8ccf047d 0x7641a18019059a)) (q (w 0x415383c70df6 0x2b602180a18042 0x240c32880a90069 0x1c437d82cd0a52) (w 0x8415380ad078e 0x11c0b040438086 0xb34023c04102c6 0x402186890dd6)))) (q (q (q (w 0x11e00080468087 0x4438c8afd0e35 0xd940868bfd071e 0x43403440718b9e) (w 0x640df806f0cd2 0x932054c0210086 0x2a4086806913ee 0xa9c01081bf0cd2)) (q (w 0x162034c0190086 0x934516881f1016 0x278c56d879700a6 0x6fc1e386fb00d2) (w 0xa9c00c86690042 0x1b240d240598086 0xd434880570516 0x37c32882c91012))) (q (q (w 0x27f40ec885d122a 0x2d8c188830b061a 0x1cec56d86fb0dd6 0x2842b283c70d12) (w 0x8402c82a7059a 0x7d436f80ae80b3 0x222034c10d029e 0x2092050c0fd0662)) (q (w 0x1f42054c7df02da 0x208a056c7dd04d6 0x2b40b6881704d6 0x66c29d40ad814e) (w 0x2b41f2899d0177 0x1c405081070152 0x30e0df83c70eee 0x4c02d80451b31))))))) (q (q (q (q (q (q (w 0x1f842d68078808b 0x24844fb88f1119e 0x1a402280710186 0x6fc05383370042) (w 0x16400080190086 0xfc0f64019854e 0x36c088872b0f7a 0x1a444ac8a210da6)) (q (w 0x130411c82cf006e 0x24244928d330622 0x1e9c3cc86fb0686 0x1bac0254069878e) (w 0x642025c0010d12 0xdc11c82410286 0xc44190898d0982 0x1e6437d814101be))) (q (q (w 0xca038c0f90f4e 0x1f443e1824709e2 0x1174190844f0482 0x3dc0528aef006e) (w 0x1a4025807113fa 0xb3402185230b9e 0x1ddc37d80210686 0x1641e387a70f32)) (q (w 0x2022019c0010032 0xa8201bc7e502e6 0x36641b1838109a6 0xdc188832115d2) (w 0x4c02180330096 0x1e9c0108343059a 0x400c8059078e 0x1f8403783448033)))) (q (q (q (w 0x6402580218f6e 0x3da00cc059059a 0xc7c58c403381be 0xf3a021c4f90726) (w 0x1a5c14e81e307f2 0x96c3e6881304d2 0x125c4c5839b01de 0x69c44c8d590922)) (q (w 0x8d410684050122 0x1e8c56d86fb0dd6 0x6410b83c70d12 0x21f444f88330002) (w 0x12e03a889d054e 0xa7c29784030345 0xfbc18e8bce80b3 0xeac44d83df022a))) (q (q (w 0x33403688970086 0x33c102803f0402 0x64402c87f1049e 0x1f3411e83230d22) (w 0x99412d80c912b2 0x10140d382af0566 0x26fc3a08235041a 0xc3d18adb0dd6)) (q (w 0x85c33486890e76 0x229444f88330032 0x12c153887d0002 0x69c11a84048007) (w 0x85c000898b0f46 0xc13186890dd6 0xc030803f8032 0x2a41f287ae8087))))) (q (q (q (q (w 0x15942a183cd0a3a 0x1ec02f8cd90062 0x1674036835500fa 0x1aa403586eb137e) (w 0x4c13186890e76 0x10c01f8219014e 0xe00c80010006 0x82c4e780c10ff5)) (q (w 0x3242ed83e509fa 0xacc0ea86010c0a 0x69c0e08b9700ae 0x8d42098405069e) (w 0x1e8c3a486eb0612 0x41e3868915b6 0x18c01a81bf042e 0xb3415380190006))) (q (q (w 0x149c24380908063 0xf1c3d186fb046a 0xd41668019054e 0xc0318031054e) (w 0x58461f8ac08063 0xc40df804102c6 0x6410b8001054e 0x1643f840318006)) (q (w 0x1e8c1b782350516 0x18c01a88a3112e 0xc0df873b16c6 0xfe00c82a70062) (w 0x1641b7828b0fcd 0x1e5c2188235145a 0xb3402987a304f6 0xf1c37d8063006a)))) (q (q (q (w 0xc0df873b16c6 0xfc00c82a70062 0xacc17580d2807f 0x19fc2fd8405034e) (w 0x2a8423f86f90c56 0x1bac10b850d0f5e 0x10e00c80010d12 0x2a405683e50175)) (q (w 0x2bc08681070eba 0x6410c8001054e 0x29c16680428097 0xfc00181bf0096) (w 0x121c06e40038062 0xfe07e80888063 0x22646ac80ef0395 0xc1538171113a))) (q (q (w 0x240c03f88d28087 0x10c0e6831113fa 0x19c00180190bce 0x8d405f85388087) (w 0x9ec3d1847f13fa 0x6400182a702e2 0xf1c37d80430097 0x6d4377803480a7)) (q (w 0x73418889fd02f6 0x98c0018019054e 0xc4a021c04300a6 0x10e0218013054e) (w 0x1be2019c033006d 0x102c6ac8d1f0cda 0xa9c43e827b13fa 0xc45583c70df6)))))) (q (q (q (q (q (w 0xf941354037913a 0x14bc44b889b006a 0x27f411a8365036a 0xc153827b0f46) (w 0xdc00c8001114a 0x14e45183c70df6 0x1d1c3aa809f0cb5 0xc2c06f8d4d0792)) (q (w 0xb3413d830d13fa 0xa9c42e8903123e 0xc1e387990df6 0xf1c37d89f900a6) (w 0x106c01a405780a6 0x37c1b281b507ca 0x9ec11a89fd0a5e 0xf1c37d82a703de))) (q (q (w 0x1cec4df86890dd6 0x14c0008003124a 0x1bec4fc801900ae 0x1d4029c053078e) (w 0x166166804680af 0xac17a81e507d9 0x58c19f811104be 0xa9c020804702c2)) (q (w 0x434486a10dd6 0x204a023c05700a6 0x113417587cd02da 0x11c02988a30106) (w 0x113405440578032 0x23341b7839d05d6 0x14ba02fc0a71232 0xcc030c40d14e2)))) (q (q (q (w 0x114412b8b7e80c7 0x34c29c867d1a6a 0x101c15382eb017e 0x41a033c52f0342) (w 0x278c0334069815a 0x6840a9806905d6 0xa9c29783e5080e 0x2d8c02f80a70026)) (q (w 0x62a009c0610e76 0xf1c37d8013046a 0x18c000804300ae 0x640018053008e) (w 0xdc02581be8003 0xde1e386fb0002 0x401b8097037d 0x5b41758812806f))) (q (q (w 0x18407f87cd0fe2 0xb3408981be8087 0x16402180630622 0x6434480370dd6) (w 0x200a000c0010006 0xe92001c7df02e6 0x167439d874105de 0x107c384876b0d52)) (q (w 0x249416781268033 0x1fe40a487e6806f 0x425a40439012 0x21ac6528ae2808f) (w 0x121c465804f0f02 0x19540468653154e 0xfc4553404b808e 0x11c32a808d0096))))) (q (q (q (q (w 0x6dc1aa83528097 0x14e329804f000a 0x1e0416c8ca51009 0x9f438c8aa7058e) (w 0x14c02580070406 0x12e0238655011a 0x221a029c0e312b1 0x199a02bc0010caa)) (q (w 0x14c63f87fb05b2 0x166215893b0fae 0x231400088870ca6 0x2341e387990eee) (w 0x12e02588ff00ae 0x1b0202bc655008d 0xf1c521879900b2 0x231400088870e86))) (q (q (w 0x1eec17081fc80bf 0x8ac2f04063824e 0x12c17980d11156 0x1ae08087f480cf) (w 0x1ac2c081010071 0x27201cc4f9050e 0x27f40e787bb0102 0x1be1e386fb048a)) (q (w 0xa1c01c81011001 0xd241b2806f09f2 0xf1c3bb808d0096 0xe6023865500ce) (w 0x27744698c390e01 0x1d0c4b18581147a 0xe40d780b5006e 0x1954046804b00ce)))) (q (q (q (w 0x165c21d4037808e 0x3b409b87111472 0x288402980c901e2 0x1954046803712b2) (w 0x119c3e64037808e 0x18a01cc8971146 0x258c2c089331486 0x26c008404b8e86)) (q (w 0x6c0d3808704fa 0xdbc3a68643146a 0x12c12087d10faa 0x2d8c4dd859905be) (w 0x1604499873b0e82 0x2f2008c74312c6 0x84c1ff83ad06ea 0x17dc00c895b05da))) (q (q (w 0x150c24e87ab0f76 0x2334461824104d2 0x290c38480010fa2 0x24cc34487050eda) (w 0x663a189630b02 0x4400c8a3d10e5 0x1d0c4b18a430b02 0xfc400401192b2)) (q (w 0x7f43dd82d9145a 0xe400887dd0482 0x463a18a4312b2 0x66461879d0255) (w 0x641b78db110e9 0x324071801983e6 0x15c046841d0022 0x1cec3548b630b3a)))))))) (q (q (q (q (q (q (w 0x1c62008c047006e 0x2e003800b05be 0xaa411883550e31 0xb0c13f401b800e) (w 0x6c11a8ac503fa 0x10ea00dc00712b2 0x6c06480e31b5e 0x2c4908775034e)) (q (w 0x11c32a808d0b5a 0x2e008891b119e 0x32400d81b719a5 0x23c432a808d0e9a) (w 0x246c39d8b630016 0x11c0088007119e 0x2c14480468017 0x4632980468017))) (q (q (w 0x204402400b8016 0x35a40398827126a 0x363c027805e8037 0x740208934806f) (w 0xdc000800b096a 0x9f201bc001096a 0x1ec4ac8361057e 0xfc15f825e807f)) (q (w 0x12d44ac8a2100f6 0x144022403f8002 0x1ef40f28b8c8097 0x24d4122811100fa) (w 0x12c01983111836 0x331c07e87c880a3 0xe4025805100b6 0xdc18d87431486)))) (q (q (q (w 0x2c25a82df007e 0x425a82890002 0x1a401d863e8097 0x6bc02280a10152) (w 0x15201dc7431486 0x29c49a806d005e 0x1140178002808b 0xe401d80330622)) (q (w 0x2c25a87431486 0x12d402582890002 0x194c01f80370002 0x6a001c001096a) (w 0x229c6c78719130a 0x8400084b5000e 0x242001c0030016 0x221c4f187ef0936))) (q (q (w 0x347a003c0030002 0x77452389fd0f7a 0x20dc0b281110266 0xc6c1ea8c950312) (w 0x1c0db837103ca 0x29c403d8231089a 0xf8c65e400b8006 0xc11884e90402)) (q (w 0x860968a208037 0x29c411881b71b79 0xe32019c00300f6 0x844fe8033001e) (w 0x1c0db800b0036 0x1ec2268a710462 0x592003c00306e2 0x3254530800d062e))))) (q (q (q (q (w 0x2a3c0fc8333044e 0x13a42e881dd1336 0x172c339400b8006 0x18b44ed82d7046e) (w 0x1f5c1a5801f09e2 0x211440e890313f6 0x1d243d38519113a 0xc2f383c70df6)) (q (w 0x3c4e7400d93fa 0x13f42e78cc70037 0x34360402181c6 0x1bd2006c0470042) (w 0x1862019c1251552 0x240c3fd83110c5a 0xcc1034037913a 0x19540468c81006e))) (q (q (w 0xce2cc800d008e 0x227448181c70ff5 0xf1c37d87491272 0x1664005800d0066) (w 0x2e00380470636 0x3c16184d301cd 0xf1c3a48031109e 0x130c36481ac801b)) (q (w 0x23f43eb830f05ae 0x231440e88fb13f6 0x3444e88f7108a 0x1bec0008655011a) (w 0x843a18963078e 0xb7c007400d808e 0x364040881c8067 0xe4c019889d0ff6)))) (q (q (q (w 0xf1c37d80470006 0xce003800b001a 0x6dc1aa82010465 0x16e41144005800a) (w 0x7942d08235045a 0xb6421a83a703fa 0x1a7c3fd88e711fa 0x1400788c511f6)) (q (w 0xc274800d0066 0x1d0c3b68007008e 0x67465940058016 0x32040ba875507ca) (w 0x1d2400185190042 0x11c32a808d078e 0x134141856e801b 0xdbc53d829b075e))) (q (q (w 0x1a7c47e831113b6 0x211446288fb1206 0x1954046800d113a 0xf1c3d386fb008e) (w 0x143a1876d12c6 0x200a002c0070016 0x1e45288250102 0x184002c0110009)) (q (w 0xe4c58c400b8006 0x15ba006c003028e 0x150c50b87970cbe 0x1fc440087e706de) (w 0x1c20b810100d6 0x19540a3800d011a 0x11c1b284f90ca6 0x1bec002800306b2)))))) (q (q (w 0x2d8c3a18963078e 0x6b42e5400d8e76 0x7c364867309e2 0x23426182370c5a) (w 0x1fa43fa87c11012 0x82432a87fd1002 0xb5416b82d90bc2 0x27f456d87bb0ca6)) (w 0x1bec3d38963001a 0x179c00083c70e86 0xd6402383650016 0x6c0050006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1966266),(2,123157785501728),(3,11806970151751969341546),(4,98967590600839),(5,102264313110560),(6,120409006432288),(7,126456119214177),(9,596757829582516428895324397601),(10,33070466706073300909543417334423674307592965275692),(11,1139540460714762354),(12,846820508149572219236770308118),(13,8486511180838037700742),(14,123155504037921),(18,131953946189936),(20,1040434330475004019),(22,1040449174217523315),(23,563013182924087356),(24,1139464037877612576),(26,14362787926),(32,15033557025),(33,623987672013069417207678066712),(35,1523894),(36,12550774955),(39,1080990366688133217),(44,7627097204363441712693552322633807),(45,85772108693537),(46,851283145722757277),(48,16175079569),(50,128657893703713),(59,123155503128600),(60,3948013102775342137361),(61,1187983),(62,1171595),(66,15033647137),(69,842258351462817825),(70,14362820694),(71,1261707),(73,129205166882958),(74,1085494515870269575),(76,62871669594184056575180936),(81,1013430326775996573),(88,104581381609640741120475162),(91,175934544470048),(92,100065759166496),(98,129207784661131),(99,123155101376545),(112,12683968544),(114,129205234262170),(121,12282306727),(125,9335065931621728469106),(126,1286283),(129,3800425643785434095641),(168,347),(170,4612167953620597448730),(195,8670987648568349089959),(196,94018043199622),(198,124804368777350),(201,92918531571846),(202,95117554827398),(203,99515601338502),(208,132506252378321),(217,931000430673260010152024014902),(218,132506252402845),(219,12282290311),(223,1892466),(225,981870490875019297),(237,15503540359),(238,1139543212648317146),(248,16174653579),(251,15772115115),(254,3758489632),(257,12282290273),(260,85772107980828),(263,83016886444082),(272,113647882516842006025191479),(273,1135039063265132731),(274,842273747646120104),(275,11879669903),(278,11812552870),(279,98967590625448),(280,11812520078),(281,11409866894),(285,842266599142613106),(293,102815814008966),(304,1058470171877269642),(307,8264798946442770391065),(309,3948067152569081397327),(310,8892172917275649982630),(313,102816485367922),(315,842273747041992818),(316,102816350888050),(317,175925887426592),(320,5756041755717075214369),(322,856689267750810177992959418397),(324,1499250),(325,1540278906014588953),(326,139104664068210),(329,102816753819818),(331,7018293122932747845498288541982746),(337,8080516178031825715357),(346,129205167079578),(347,1666400589322141746),(349,842273747042099354),(350,129207247528119),(360,63145348291008882482235116636753846296),(365,124808731189362),(367,1499271),(369,15235440754),(370,1053962719663906930),(372,14161436786),(373,132506251927705),(380,1008886590141939745),(393,126458199982195),(397,15436898419),(402,846779544618713202),(405,1139535512979595432),(406,132503232209073),(426,1171591),(428,132506252435609),(429,76171219020333935068840108),(437,9003029042994028437618),(438,11342585991),(445,129208052793483),(455,1794187),(457,1139543211574403187),(458,9799065616),(463,6641602578040793202721),(465,11812397191),(468,1228935),(474,12147900559),(476,70730241085215083955568755),(478,6936818044912748806259),(479,9003065067944904376434),(481,986391134543888539),(483,413),(488,102815948218510),(489,132503433461929),(491,102816686727315),(492,9334894774494520754291),(499,132502493708423),(500,120409074098311),(501,132502292406414),(507,8670811972445465002098),(509,9298217461877927280794),(512,129205166858375),(516,8671005645374336647302),(520,963870386151424146),(522,819739804778512417),(524,72543814282078864727089244),(536,837755297832828960),(556,547234787217611050929297162374),(558,4026990640),(602,1490998),(610,1761467),(628,139104396034221),(640,132506184810529),(649,1085493966584332461),(652,106394769987741230205427744),(655,1441251946517626912),(656,12684034080),(663,132506252345520),(678,15705358563),(680,16443482301),(705,1228939),(715,5608467799828595417175),(718,3449203),(736,9335137990317962666160),(743,1253511),(752,102264782405689),(753,76171219020333934464827560),(771,63779392733266),(801,4243215057748501389391),(813,53332488683552),(836,432),(844,80273879416966),(847,8634112177563386011744),(848,3547451),(852,420),(890,66194370657973198062354454),(898,3547457),(902,123155772538913),(904,1035908187906162790),(908,1080944184179867760),(909,702641815480746012),(917,1053922586415644778),(925,428),(928,3514715),(929,424),(935,1058466323049701515),(937,8265105198911530434592),(942,132506252288153),(945,8634112156672665083962),(950,3481963),(963,55616786497414924738887814),(971,1441184320109936669),(989,4026925088),(1013,684627416971264024),(1057,981864992377716826),(1063,1585320401323089952),(1083,102814740168732),(1088,1053962721878532243),(1178,12282175630),(1190,16174686381),(1192,10336018567),(1201,3481959),(1236,963850593868234838),(1240,4169428079254035374094),(1255,1008886590141939808),(1265,12215058489),(1272,3449175),(1278,138550948626493),(1281,123157516910649),(1285,12550611091),(1286,120409073827982),(1288,102814740168794),(1296,1261713),(1302,1035930179346415677),(1305,1135035759427665981),(1308,80273610948686),(1315,1135030266030686301),(1322,1400971),(1328,16174686377),(1345,102816485294234),(1351,1139543212648317098),(1356,129207784136843),(1365,15705268371),(1372,16980074653),(1376,1035927981263085710),(1389,4026990624),(1393,10201186361),(1395,1135033560404377661),(1396,123709421101208),(1401,15101296841),(1402,1441281085924638752),(1457,3514711),(1495,12617998490),(1501,98416425255046),(1511,12765628834750780792858),(1525,1008892086827352125),(1526,12550643862),(1532,120409074057386),(1545,9298244509318241452204),(1548,846779546565034131),(1549,12282183833),(1551,986399381686542483),(1552,12282388627),(1557,1008891537675518010),(1596,83568655515672),(1610,100616790794378),(1618,10268844167),(1619,1080994218401956011),(1629,14698340499),(1635,12282208403),(1638,15100256337),(1680,67707889381477186628796509),(1716,10537279627),(1735,12282110087),(1740,8855450582957910327440),(1750,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457753 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x28e438885970c85 0xb7c07e808d1086 0xc17581b5198e 0x14e2008c00d000a) (w 0x14bc0d084a908b2 0x178200fc0e30eba 0x8d416c801f05a2 0x7744fe87bb15b6)) (q (w 0x1a24350800b05be 0x1cec3a080110636 0x3402383c70f4e 0x1e1a010c003000a) (w 0x298405581fd0586 0x1f400f813f046a 0x38c60d89350b9e 0x8dc00a40338006))) (q (q (w 0x228c3b181fd046a 0x258c00187cd0bc2 0x10c200ac7430eda 0x123c321403795c6) (w 0x1e5c51687e71036 0xdc1e386fb15b6 0x82414287f88073 0x1954046803905b2)) (q (w 0x8400384e9002a 0x2c01980370df6 0xc1e3873b0e82 0x3400280470022) (w 0x17840218c78800f 0x1c4fe8adb05b2 0x2c00080110066 0x194c0068005008e)))) (q (q (q (w 0x5cc3f54005808e 0x1a6417c839505d6 0xb7c0018cc701fa 0xe52003c001096a) (w 0x32ec38d869902da 0xa005c2df071e 0x412006c0070a02 0xe7c01e80ab05ba)) (q (w 0x1f44a68a61027e 0x306c3ae8935003e 0x34030805b01c6 0xc16f80070016) (w 0x60008005096a 0x1dc6c78d6904cd 0x18402d4003803a 0x11c0008288800b))) (q (q (w 0x2003c2e70003 0xc9c000400b84e6 0x460fb8000801b 0x200ac13d0001) (w 0x4e4000401d8276 0x8609a8000803f 0x2019c1230001 0xc0400040378262)) (q (w 0xee18280008073 0x201ec3030001 0x124000403f860e 0x11613c80008087) (w 0x2023c3290001 0x282c000404985f6 0x13650880008097 0x2028ca0d0001))))) (q (q (q (q (w 0x306400040538476 0x15e5d7800080ab 0x2003c0071855 0xa4c000405f84c2) (w 0x18e112800080c3 0x2033c74f0001 0xf0c0004069983e 0x1be1e8800080d7)) (q (w 0x2038c3d70001 0xaf4000407390ee 0x1de13b800080eb 0x203fc0e50001) (w 0x22040004081856a 0x21e15180008107 0x202ec05d0001 0x2bd40004025804a))) (q (q (w 0x23615d80008113 0x2048c32b0001 0x9b4000409787d2 0x2761ec80008137) (w 0x204fc3bd0001 0x88c00040a187ee 0x29e1fd8000814b 0x2054c4010001)) (q (w 0x2ae400040ab9506 0x2be5fc8000815b 0x2045c08b0001 0x144c00040b58496) (w 0x2f619280008177 0x2051c0a30001 0xa400040bf898a 0xb601680008053)))) (q (q (q (w 0x2060cbed0001 0x36b400040c3830e 0x33620480008197 0x2b6a000c0930001) (w 0x170426640939406 0xe4c11783b714c2 0x3652a8011001a 0x30a048c091151d)) (q (w 0x20403b809b0636 0x6dc16040778022 0xcec03081970152 0x253403180390122) (w 0x1dc00a801d00d6 0x5600883d3010e 0x341db80690771 0x8b2006c39314aa))) (q (q (w 0x13a432a800d011a 0x3cc160400d802a 0x308404185e306b6 0x10c52a86550772) (w 0x240a00ec00d002a 0x80c12b869f056e 0x3400e803f045a 0x3600a86a90b3a)) (q (w 0x298403180e10079 0xa240068235129a 0x5654c805e801b 0x1a2416687050111) (w 0xc61668030803b 0x201cc0bf0625 0x1861bd80a106aa 0xba41aa8189015d)))))) (q (q (q (q (q (w 0x32426580510b06 0x121c32d86f509a6 0x2fc01a801f05ca 0x14601c801f00c2) (w 0xa2c05e89510ff5 0x1aa404989f10612 0x221c01c80bf006a 0x23ec462836f00c7)) (q (w 0x7c05f803500a2 0x58455580c680a3 0xe400f806100a2 0x7600e84b480a3) (w 0x83c12b85210079 0xd544a8816513c6 0xc60188034807b 0xe401e80b70179))) (q (q (w 0x213a01ec3c70df6 0xdc01080331a42 0x2fc01884b480d3 0xa2c65287fa8063) (w 0x1e45b180070fae 0x280c1b7873b00c6 0x23ec47388fd118a 0x2fc01a8031110e)) (q (w 0x1d4a00ec01d00a2 0x1a428c8a47194a 0xd425a803d0066 0x14400e83c70e92) (w 0xcc0314031817e 0x24c481836f17d6 0x7401888fb118a 0x1a00ec0bf006a)))) (q (q (q (w 0x1c340b085cf0116 0x72018c0ad0082 0x2a4066403d810a 0x1340aa8a3880c7) (w 0xdc010811100e6 0xac1f5841880d3 0x1d0405880690b9e 0x291c08880bf0e76)) (q (w 0x19403d81630066 0xa0403d816300c6 0xf40198021006e 0x7600e803100a2) (w 0x173c003808f139d 0x2d8c14587fb0096 0x23ec462873b06de 0x2fc01a84b5003a))) (q (q (w 0x1ddc3cc8058800f 0x23141e380bf11ae 0x7c0068025009e 0x592006c007012e) (w 0x3c00ec0f106aa 0xdc16f801a801f 0x181a007c00f0042 0x107c321856f0cb2)) (q (w 0x1d0c144854312c6 0x23ec1b788e711fa 0x3c462807511ae 0x3600380bf001a) (w 0x24d407680030e19 0x1c006804102c6 0x19c17180c48007 0x29416d80a2800f))))) (q (q (q (q (w 0x8b410d832d014e 0x3ec00380a1004e 0x4040807f0156 0x8c2000c0030022) (w 0x1e60985e303ae 0x2234449802f111d 0x2d41b6822e801b 0x26c438c400f8086)) (q (w 0xd541ca8a390e22 0xe3c0b08aab00da 0xe400f8001003e 0x1042008c0bf006a) (w 0xd64172801b817e 0xe400080030022 0x2a40b14001803e 0xdc008c18d06aa))) (q (q (w 0xe41bd806100be 0x1b44d840018002 0xe5451c87110e32 0x12c2e7808f02c2) (w 0x2bcc2a883be804b 0x6c6cc80450166 0x288405f805702be 0x9e0d9888e8037)) (q (w 0x1a2438280b700ad 0x3334135402b896a 0x1cac51c8711179e 0xd400185cf009a) (w 0xdc0108111017e 0x165c0818710805f 0x8d428f40318fd6 0x1a2438283a90746)))) (q (q (q (w 0x278c01382210062 0xf1c3a08799005e 0x405f80350e76 0x9e01580370042) (w 0x28e2017c151005d 0xdac34140318062 0x7f411a8007051a 0xd541f380090016)) (q (w 0xd405c83090062 0xdc010854d017e 0xbc4f184b50176 0xe4000802b004e) (w 0x64c175839e8003 0x12c01283b5032a 0xc51080bf006a 0x1e047816106aa))) (q (q (w 0x14c00d82270025 0x1c20a80830032 0x2eec040873b16c6 0x57c0b080c906aa) (w 0x2fc01a8003011e 0x17a003c001096a 0xdc01780098022 0x2e003801f0042)) (q (w 0x1174519826b15cd 0x26411a801707ca 0xe8c024800f194e 0x70c02d8ac115d2) (w 0xcc001822113c6 0x8c1aa83c70f32 0xc41d480c90032 0x2439d8b63096a))))))) (q (q (q (q (w 0x7c0008021006e 0x2fc01a800b000e 0x1c0198003000a 0x52000c00b0002) (w 0x11c12a4003803e 0x148402a400580ba 0x304038805b0586 0x306c52a8c95016a)) (q (w 0x1e000801d1442 0xae41194009807e 0x24065858300fa 0x1e000801d000e) (w 0xb7c02682971351 0xdc001873b0e82 0xc6c00381110042 0x605f80010512))) (q (q (w 0xe10d857b0459 0xec184827b0019 0x2601481be800f 0xea005c0010086) (w 0x160cc8a21000a 0x2740528003013d 0x400580bf005a 0xf1c37d80068007)) (q (w 0x2fc016809d0006 0x16a001c0010016 0x288404781950096 0x2fc01680050006) (w 0x6fc000800b03b6 0x67c00440038002 0x652001c0010006 0x84000804303b6)))) (q (q (w 0xc0048005806e 0x1ec03740038002 0x278c290803a800f 0x2fc01680430096) (w 0xec023805a8013 0x2540ca80090096 0x10c0f88005000e 0x4016819f0332)) (q (w 0x40df8003017e 0x10ca6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h60 h61 h79 h80 h95 h96 h97 h103 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3934,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1074,Z2031,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z349 u103 103),(R Z4038 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1288,(R u60 Z2226 60),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,(R (R Z1495 u95 95) u125 125),Z2363,Z3617⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R u60 Z2652 60),Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),Z2077,(R u123 Z2952 123)⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),Z2253,Z3339⟩,⟨⟨(R u79 Z646 79),Z4158,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1519,(R u63 Z2399 63),Z3683⟩,⟨(R u82 Z912 82),Z1852,(R (R Z2721 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3997,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1202 32),Z2117,Z3010⟩,⟨⟨Z486,(R Z4103 u103 103),Z486,Z486⟩,(R Z1388 u95 95),Z2307,Z3491⟩,⟨Z671,(R u32 Z1620 32),Z2488,Z3739⟩,⟨Z967,(R u34 Z1916 34),Z2761,Z3895⟩⟩,⟨⟨⟨Z261,(R Z4017 u23 23),Z261,Z261⟩,Z1247,(R u98 Z2161 98),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u79 Z543 79),Z4120,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1442 u96 96) u124 124),Z2337,Z3564⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3791⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z2802,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1082 18),Z2055,Z2912⟩,⟨⟨Z363,Z4043,Z363,Z363⟩,(R u18 Z1299 18),Z2230,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z614 u80 80),Z4143,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1500,Z2369,Z3632⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R u60 Z2664 60),Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3958,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,Z2088,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1344,Z2262,Z3417⟩,⟨⟨Z651,Z4164,Z651,Z651⟩,Z1534,Z2450,Z3697⟩,⟨Z926,Z1867,Z2732,Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4002,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,(R u34 Z2128 34),(R Z3017 u124 124)⟩,⟨⟨Z512,(R Z4107 u103 103),Z512,Z512⟩,(R u32 Z1399 32),(R Z2324 u111 111),Z3498⟩,⟨Z695,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2513,Z3758⟩,⟨(R u18 Z973 18),(R u98 Z1932 98),Z2768,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4023 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1256,Z2177,Z3177⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,Z1452,Z2342,Z3578⟩,⟨(R u32 Z789 32),Z1746,Z2598,Z3801⟩,⟨Z1043,Z2014,Z2871,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3944,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1089 18),(R Z2060 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z386,Z4047,Z386,Z386⟩,Z1311,(R u60 Z2235 60),Z3321⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,(R u32 Z1504 32),Z2375,Z3639⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2680,Z3847⟩⟩,⟨⟨⟨Z146,Z3984,Z146,Z146⟩,(R (R Z1180 u95 95) u119 119),Z2096,(R u60 Z2969 60)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3439⟩,⟨(R u79 Z656 79),Z1546,(R Z2459 u64 64),Z3716⟩,⟨Z948,Z1886,(R (R Z2748 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4007,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1227,(R u98 Z2145 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z521,(R Z4111 u103 103),Z521,Z521⟩,(R u60 Z1404 60),(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1666 1) 34),(R Z2539 u97 97),Z3763⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2781,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z307,(R Z4027 u23 23),Z307,Z307⟩,Z1267,(R Z2193 u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4129,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1469 u31 31) u61 61),Z2349,Z3593⟩,⟨(R u32 Z793 32),Z1764,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z1052,Z2019,(R (R Z2880 u55 55) u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),Z2065,(R u123 Z2940 123)⟩,⟨⟨(R Z404 u80 80),Z4054,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1325 82),Z2241,Z3331⟩,⟨⟨Z637,Z4153,Z637,Z637⟩,(R u32 Z1513 32),(R u63 Z2388 63),Z3649⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2700,Z3858⟩⟩,⟨⟨⟨Z185,(R Z3993 u103 103),Z185,Z185⟩,(R u32 Z1197 32),Z2109,Z2990⟩,⟨⟨(R u65 Z452 65),Z4093,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1381,(R Z2297 u61 61),Z3458⟩,⟨(R u79 Z660 79),(R Z1550 u96 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3724⟩,⟨Z961,(R Z1903 u97 97),Z2753,Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4011,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,(R u98 Z2154 98),(R u60 Z3085 60)⟩,⟨⟨(R Z533 u15 15),Z4116,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u60 (R u32 Z1413 32) 60),Z2332,Z3524⟩,⟨(R u79 Z761 79),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 Z1007 82),Z1959,Z2788,Z3910⟩⟩,⟨⟨⟨Z332,(R Z4031 u23 23),Z332,Z332⟩,Z1280,Z2200,Z3220⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,Z1478,Z2358,Z3613⟩,⟨(R u32 Z797 32),Z1770,(R u123 Z2629 123),Z3827⟩,⟨Z1065,Z2026,Z2898,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3935,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,Z2051,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z353,Z4039,Z353,Z353⟩,(R u18 Z1290 18),Z2227,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z595,Z4140,Z595,Z595⟩,(R (R Z1496 u95 95) u125 125),Z2365,Z3618⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2653,Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),Z2080,(R u123 Z2953 123)⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1334 82),Z2254,Z3341⟩,⟨⟨(R u79 Z647 79),Z4159,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1525,Z2435,Z3684⟩,⟨(R u82 Z914 82),Z1854,(R (R Z2722 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3998,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1205 u23 23),(R u34 Z2119 34),(R Z3012 u124 124)⟩,⟨⟨Z497,(R Z4104 u103 103),Z497,Z497⟩,Z1394,Z2309,Z3493⟩,⟨Z674,(R u32 Z1623 32),Z2499,Z3745⟩,⟨Z970,(R u34 Z1917 34),Z2762,Z3896⟩⟩,⟨⟨⟨Z275,(R Z4018 u23 23),Z275,Z275⟩,Z1248,(R u98 Z2163 98),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨(R u79 Z544 79),Z4121,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1443 u96 96) u124 124),Z2338,Z3572⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),Z2804,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3941,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2056,Z2920⟩,⟨⟨Z369,Z4044,Z369,Z369⟩,(R u18 Z1302 18),(R u60 Z2231 60),Z3317⟩,⟨⟨Z615,Z4144,Z615,Z615⟩,(R u32 Z1501 32),Z2370,Z3633⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R u60 Z2665 60),Z3840⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,Z2089,Z2965⟩,⟨⟨(R u65 Z437 65),Z4064,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1349,Z2267,Z3422⟩,⟨⟨Z652,Z4166,Z652,Z652⟩,Z1535,Z2453,Z3699⟩,⟨Z937,Z1868,Z2733,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4004,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R u34 Z2131 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z515,(R Z4108 u103 103),Z515,Z515⟩,(R u32 Z1400 32),(R (R Z2325 u111 111) u125 125),Z3500⟩,⟨Z704,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2525,Z3759⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z2776,Z3901⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4024 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1259,Z2179,Z3194⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,Z1453,Z2343,Z3579⟩,⟨Z790,Z1751,Z2604,Z3803⟩,⟨(R Z1044 u23 23),Z2016,Z2872,Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u18 Z1094 18),(R Z2061 u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z395,Z4049,Z395,Z395⟩,(R u82 Z1316 82),Z2236,Z3325⟩,⟨⟨Z625,Z4148,Z625,Z625⟩,Z1507,Z2377,Z3641⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2692,Z3848⟩⟩,⟨⟨⟨Z158,Z3985,Z158,Z158⟩,(R (R Z1181 u95 95) u119 119),Z2097,(R u60 Z2977 60)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u31 31) u59 59),Z2277,Z3445⟩,⟨(R u79 Z657 79),(R Z1547 u96 96),(R Z2460 u64 64),Z3718⟩,⟨Z949,Z1898,(R Z2749 u119 119),Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1229 u96 96),(R u98 Z2148 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z522,(R Z4113 u103 103),Z522,Z522⟩,(R u32 Z1406 32),Z2329,Z3517⟩,⟨(R Z721 u80 80),(R u34 (R u1 Z1668 1) 34),Z2541,Z3764⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z2782,Z3907⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4028 u23 23),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1268,(R Z2195 u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4130,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1470 u31 31) u61 61),Z2354,Z3595⟩,⟨(R u32 Z794 32),Z1765,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z1053,Z2020,(R (R Z2881 u55 55) u64 64),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),Z2067,(R u123 Z2941 123)⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R u82 Z1328 82),(R u60 Z2242 60),Z3333⟩,⟨⟨Z638,Z4154,Z638,Z638⟩,(R u32 Z1514 32),(R u63 Z2390 63),Z3654⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2706,Z3859⟩⟩,⟨⟨⟨Z187,(R Z3994 u103 103),Z187,Z187⟩,Z1198,(R Z2112 u97 97),Z2997⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,(R u123 Z1382 123),(R Z2299 u61 61),Z3473⟩,⟨Z663,(R Z1552 u96 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3733⟩,⟨Z962,Z1905,Z2755,Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,(R u98 Z2157 98),(R u60 Z3086 60)⟩,⟨⟨(R u79 Z539 79),Z4117,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u60 Z1414 60),Z2333,Z3546⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R u82 Z1008 82),Z1963,Z2793,Z3911⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4033 u23 23),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1282,(R u123 Z2212 123),Z3222⟩,⟨⟨Z572,Z4135,Z572,Z572⟩,Z1481,Z2359,Z3614⟩,⟨(R Z799 u15 15),Z1781,(R u123 Z2635 123),Z3828⟩,⟨Z1069,Z2028,Z2901,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),Z2052,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z361,Z4040,Z361,Z361⟩,(R u18 Z1293 18),Z2228,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z612 u80 80),Z4141,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1497 u95 95) u125 125),Z2367,Z3619⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R u60 Z2655 60),Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3956,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,Z2083,(R u123 Z2954 123)⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1337,Z2256,Z3395⟩,⟨⟨(R u79 Z648 79),Z4161,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1532,Z2446,Z3686⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,(R (R Z2724 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3999,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,(R u34 Z2122 34),(R Z3013 u124 124)⟩,⟨⟨(R Z509 u66 66),(R Z4105 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1395 32),Z2311,Z3495⟩,⟨Z675,(R u32 (R Z1627 u31 31) 32),Z2511,Z3749⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),Z2763,Z3898⟩⟩,⟨⟨⟨Z282,(R Z4020 u23 23),Z282,Z282⟩,Z1251,Z2170,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨(R u79 Z545 79),Z4123,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1445 u96 96) u124 124),Z2339,Z3574⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1742 98),Z2594,Z3794⟩,⟨Z1023,Z2011,Z2805,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),Z2057,Z2921⟩,⟨⟨Z377,Z4045,Z377,Z377⟩,(R u18 Z1303 18),Z2232,Z3318⟩,⟨⟨(R Z616 u80 80),Z4145,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u32 Z1502 32),Z2371,Z3635⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),Z2670,Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3981 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),Z2091,(R u60 Z2966 60)⟩,⟨⟨(R u65 Z441 65),(R Z4079 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1355,(R Z2270 u124 124),Z3432⟩,⟨Z653,Z1536,(R Z2456 u64 64),Z3703⟩,⟨(R Z938 u23 23),Z1872,Z2745,Z3876⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1218,(R u34 Z2132 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z516,(R Z4109 u103 103),Z516,Z516⟩,(R u60 (R u32 Z1401 32) 60),(R (R Z2326 u111 111) u125 125),Z3503⟩,⟨Z707,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2537 u97 97),Z3760⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2778,Z3902⟩⟩,⟨⟨⟨Z300,(R Z4025 u23 23),Z300,Z300⟩,Z1262,Z2183,Z3196⟩,⟨⟨(R u79 Z550 79),Z4127,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1455,Z2344,Z3589⟩,⟨(R u32 Z791 32),Z1752,Z2610,Z3806⟩,⟨(R Z1046 u23 23),Z2017,Z2875,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3947,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1103 82),(R Z2062 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z401 u80 80),Z4051,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u82 Z1319 82),(R u60 Z2239 60),Z3327⟩,⟨⟨Z627,Z4151,Z627,Z627⟩,Z1510,Z2380,Z3642⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),(R Z2697 u124 124),Z3849⟩⟩,⟨⟨⟨Z174,Z3986,Z174,Z174⟩,Z1182,Z2102,(R u60 Z2978 60)⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1369,Z2281,Z3451⟩,⟨(R u79 Z658 79),(R Z1548 u96 96),Z2472,Z3719⟩,⟨Z950,(R (R Z1900 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4009,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1234 u96 96),(R u98 Z2151 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z528,Z4114,Z528,Z528⟩,(R u60 (R u32 Z1407 32) 60),Z2330,Z3521⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2783,Z3908⟩⟩,⟨⟨⟨Z329,(R Z4029 u23 23),Z329,Z329⟩,Z1273,(R Z2196 u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4132,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1471 u31 31) u61 61),Z2356,Z3596⟩,⟨Z795,Z1766,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z1063,Z2021,(R (R Z2883 u55 55) u64 64),(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1114 82),Z2070,Z2946⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1329 82),(R u60 Z2243 60),Z3335⟩,⟨⟨(R Z639 u15 15),Z4155,(R Z639 u15 15),(R Z639 u15 15)⟩,(R u32 Z1515 32),(R u63 Z2394 63),Z3665⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2707,Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3995,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1199 32),(R Z2114 u97 97),Z2998⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,(R u123 Z1383 123),(R Z2300 u61 61),Z3488⟩,⟨Z664,(R u32 Z1617 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3735⟩,⟨Z964,(R u34 Z1906 34),Z2756,Z3885⟩⟩,⟨⟨⟨Z249,Z4015,Z249,Z249⟩,Z1241,(R u98 Z2158 98),(R u60 Z3087 60)⟩,⟨⟨Z541,Z4118,Z541,Z541⟩,Z1423,Z2335,Z3553⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3787⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z2794,Z3912⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4034,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1285,(R Z2218 u111 111),Z3223⟩,⟨⟨Z584,Z4136,Z584,Z584⟩,Z1490,Z2361,Z3615⟩,⟨Z830,(R (R Z1794 u97 97) u103 103),(R Z2643 u119 119),Z3829⟩,⟨Z1070,Z2029,Z2904,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),Z2054,(R Z2911 u128 128)⟩,⟨⟨Z362,Z4041,Z362,Z362⟩,(R u18 Z1296 18),(R u60 Z2229 60),(R Z3229 u128 128)⟩,⟨⟨(R Z613 u80 80),Z4142,(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1499 u95 95) u125 125),Z2368,Z3620⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R u60 Z2656 60),Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,Z2086,Z2958⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1341,Z2258,Z3399⟩,⟨⟨Z650,Z4162,Z650,Z650⟩,Z1533,Z2448,Z3688⟩,⟨Z917,Z1866,(R (R Z2726 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4000,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,(R u34 Z2125 34),(R Z3015 u124 124)⟩,⟨⟨(R Z510 u66 66),(R Z4106 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u60 Z1398 60),(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨Z694,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2512,Z3756⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),Z2767,Z3899⟩⟩,⟨⟨⟨Z287,(R (R Z4022 u23 23) u103 103),Z287,Z287⟩,Z1254,Z2171,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,Z1447,Z2341,Z3575⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2597,Z3800⟩,⟨Z1032,Z2013,Z2859,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3943 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),(R Z2059 u103 103),Z2922⟩,⟨⟨Z383,Z4046,Z383,Z383⟩,(R u18 Z1306 18),(R u60 Z2233 60),Z3319⟩,⟨⟨(R Z617 u80 80),Z4146,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u32 Z1503 32),Z2374,Z3637⟩,⟨(R u18 Z890 18),Z1824,Z2679,Z3842⟩⟩,⟨⟨⟨Z139,(R Z3982 u23 23),Z139,Z139⟩,(R (R Z1179 u95 95) u119 119),Z2094,(R u60 Z2968 60)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u31 31) u59 59),(R Z2273 u124 124),Z3434⟩,⟨Z654,Z1545,(R Z2458 u64 64),Z3706⟩,⟨(R Z940 u23 23),Z1877,(R (R Z2747 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4006,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,(R u34 Z2134 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z520,(R Z4110 u103 103),Z520,Z520⟩,(R u60 Z1403 60),(R Z2327 u125 125),Z3505⟩,⟨(R Z719 u80 80),(R u34 (R u1 Z1663 1) 34),(R Z2538 u97 97),Z3762⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2779,Z3904⟩⟩,⟨⟨⟨Z304,(R Z4026 u23 23),Z304,Z304⟩,Z1264,(R Z2191 u59 59),Z3197⟩,⟨⟨(R u79 Z551 79),Z4128,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1464,Z2345,Z3591⟩,⟨Z792,Z1763,(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z1051,Z2018,Z2878,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3949 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),Z2064,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z403 u80 80),(R Z4053 u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1323 82),(R u60 Z2240 60),Z3328⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,(R u32 Z1512 32),(R u63 Z2385 63),Z3644⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),(R Z2699 u124 124),Z3854⟩⟩,⟨⟨⟨Z184,Z3991,Z184,Z184⟩,(R u32 Z1196 32),Z2103,(R u60 Z2981 60)⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u123 Z1371 123),Z2285,Z3456⟩,⟨(R u79 Z659 79),(R Z1549 u96 96),(R (R Z2482 u111 111) u128 128),Z3722⟩,⟨Z960,(R (R Z1901 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4010,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,(R u98 Z2152 98),(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z532,Z4115,Z532,Z532⟩,(R u60 (R u32 Z1412 32) 60),Z2331,Z3522⟩,⟨(R Z723 u80 80),(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2787,Z3909⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4030 u23 23),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1274,(R u123 Z2199 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z562,Z4133,Z562,Z562⟩,(R (R Z1473 u31 31) u61 61),Z2357,Z3602⟩,⟨(R u32 Z796 32),Z1768,Z2624,Z3826⟩,⟨Z1064,Z2025,(R (R Z2884 u55 55) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),Z2076,Z2948⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1331 82),Z2250,Z3337⟩,⟨⟨(R u79 Z645 79),Z4157,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u32 Z1516 32),(R u63 Z2396 63),Z3680⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2719,Z3861⟩⟩,⟨⟨⟨Z194,Z3996,Z194,Z194⟩,(R u32 Z1200 32),(R Z2115 u97 97),Z3001⟩,⟨⟨(R Z483 u2 2),Z4101,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u123 Z1387 123),(R Z2302 u61 61),Z3489⟩,⟨Z669,(R u32 Z1618 32),(R (R Z2487 u80 80) u128 128),Z3737⟩,⟨Z966,(R u34 Z1910 34),Z2757,Z3886⟩⟩,⟨⟨⟨Z250,Z4016,Z250,Z250⟩,Z1242,(R u98 Z2160 98),(R u60 Z3091 60)⟩,⟨⟨Z542,Z4119,Z542,Z542⟩,Z1428,Z2336,Z3561⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3789⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),Z2799,Z3913⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4036,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1286,Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z588,Z4137,Z588,Z588⟩,(R Z1494 u95 95),Z2362,Z3616⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u103 103),Z2647,Z3830⟩,⟨Z1072,Z2030,(R (R Z2906 u119 119) u128 128),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
