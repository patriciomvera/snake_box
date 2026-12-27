import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2563651 : Store4 := (node (node (node (node (node (lf 155655) (lf 837765199746654346) (lf 44535523106831) (lf 66527433523256)) (node (lf 114910844559497) (lf 63225475784723) (lf 14832804051) (lf 3260771)) (node (lf 6107144219) (lf 8120639529) (lf 123709890928797) (lf 1490998)) (node (lf 1482925) (lf 127007486189767) (lf 59380809351210) (lf 1482925))) (node (node (lf 13355786375) (lf 11879686285) (lf 62127843434569) (lf 3293443)) (node (lf 14161191059) (lf 133602945163411) (lf 5906153494) (lf 3252619)) (node (lf 120409073868939) (lf 32439015923739) (lf 1859683) (lf 136353267253326)) (node (lf 100616656707719) (lf 15638012103) (lf 132507057873069) (lf 100616656707719))) (node (node (lf 2885902347) (lf 96768768688294) (lf 132506252353743) (lf 3244331)) (node (lf 204823) (lf 12685090997) (lf 123709622395033) (lf 1179664)) (node (lf 8117414157133615939724) (lf 4094124077) (lf 128108608413863) (lf 131956831289446)) (node (lf 3825541129) (lf 12175328513094859710474) (lf 1085497268139327664) (lf 3825541129))) (node (node (lf 1140973579) (lf 91882494582086001678942224) (lf 12470512453668838203410) (lf 3162439)) (node (lf 48932092846103) (lf 828762948696850582) (lf 120960977617050) (lf 123155772080156)) (node (lf 270353) (lf 4026990624) (lf 13282196222757367775272) (lf 270353)) (node (lf 58827831877675) (lf 7315497035) (lf 66528306159701) (lf 58827831877675)))) (node (node (node (lf 1204363) (lf 1417261) (lf 43985767284750) (lf 16712016057)) (node (lf 936845489248239752) (lf 63225878437907) (lf 16443449557) (lf 3309929)) (node (lf 3959644171) (lf 136901614297269) (lf 1008927826794610844) (lf 126456320278586)) (node (lf 56628003282983) (lf 113263121064070) (lf 129207851638955) (lf 56628003282983))) (node (node (lf 891803995751907463) (lf 15906218125) (lf 62128917192781) (lf 3244303)) (node (lf 12013756563) (lf 1089973376486105234) (lf 8120901717) (lf 85771570872336)) (node (lf 981886983818403978) (lf 32438948806682) (lf 194621209395299) (lf 128657491050586)) (node (lf 127005875364007) (lf 14027399305) (lf 1974385) (lf 127005875364007))) (node (node (lf 11476770955) (lf 1450033) (lf 132505178579089) (lf 3277107)) (node (lf 3691175943) (lf 9002857885867424759956) (lf 1794139) (lf 113259898847256)) (node (lf 2214780943) (lf 11658617006051033448476) (lf 1044962122311188646) (lf 131957099724906)) (node (lf 11342766217) (lf 113813212455051) (lf 63779392733266) (lf 11342766217))) (node (node (lf 3154239499) (lf 132503030849705) (lf 133605361344659) (lf 3244363)) (node (lf 101715094462601) (lf 101167352037526) (lf 53332555817045) (lf 1277980)) (node (lf 6509830169) (lf 1679561) (lf 136904835915977) (lf 6509830169)) (node (lf 10994520702001000833034) (lf 7315628109) (lf 136905641320661) (lf 10994520702001000833034)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 114363102478534) (lf 1974497)) (node (lf 1812127763) (lf 102816619602099) (lf 16443416725) (lf 3309933)) (node (lf 50031738707979) (lf 136901614280857) (lf 53332287299617) (lf 136351925076026)) (node (lf 56628003266567) (lf 5973286983) (lf 129758144315562) (lf 56628003266567))) (node (node (lf 92919001391241) (lf 26941189316623) (lf 101553310987325458780586000) (lf 3227941)) (node (lf 86321931657363) (lf 7852171315) (lf 8120901705) (lf 113259361976336)) (node (lf 103914654638235) (lf 102816351084699) (lf 16242262243) (lf 1785946)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 62129655578672) (lf 1035923583082487942))) (node (node (lf 13624500363) (lf 3288719377) (lf 1728595) (lf 3277117)) (node (lf 100615582834835) (lf 31339772698647) (lf 50583642456138) (lf 128653061865496)) (node (lf 2147663886) (lf 103916332548252) (lf 66528037642343) (lf 136355548954736)) (node (lf 15637815465) (lf 129206509461643) (lf 134706483716307) (lf 15637815465))) (node (node (lf 5301985295) (lf 1080961229026328744) (lf 1744981) (lf 3342673)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 53332555702301) (lf 102266795671606)) (node (lf 123705863905425) (lf 1630279) (lf 1117024664621465768) (lf 123705863905425)) (node (lf 96218878664843) (lf 13758980237) (lf 136355885498548) (lf 96218878664843)))) (node (node (node (lf 4764917767) (lf 12684992683) (lf 1712209) (lf 3195139)) (node (lf 5570256915) (lf 133603213615283) (lf 5973270551) (lf 3228021)) (node (lf 102814874558603) (lf 1531963) (lf 53332220182560) (lf 126457662455886)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 62129722712109) (lf 10847144912192706764806))) (node (node (lf 1138699) (lf 26391433494542) (lf 114912858316945) (lf 3162407)) (node (lf 954862087250813074) (lf 12416622771) (lf 66526963769369) (lf 128652524994576)) (node (lf 121506572181645) (lf 103366643761306) (lf 57181517660230) (lf 133055940280416)) (node (lf 3825541159) (lf 58829979639883) (lf 16175177905) (lf 3825541159))) (node (node (lf 95118293082253) (lf 7583703085) (lf 7718264915) (lf 3227973)) (node (lf 100065759912070) (lf 30239925518358) (lf 121510733439179) (lf 1245208)) (node (lf 6509830173) (lf 4094107681) (lf 66527500754985) (lf 2031736)) (node (lf 8560118009301034123400) (lf 1053962173263995018) (lf 134156727894194) (lf 8560118009301034123400))) (node (node (lf 2951695242168969052168) (lf 1466419) (lf 6241853525) (lf 3244381)) (node (lf 7969822190145161576584) (lf 66524279136281) (lf 123709890977997) (lf 126456051843126)) (node (lf 368681) (lf 5302181895) (lf 1925227) (lf 368681)) (node (lf 102816082649227) (lf 15906611405) (lf 66527500640313) (lf 102816082649227))))) (node (node (node (node (lf 141838208024582) (lf 1053944579064430763) (lf 43435743043599) (lf 16712114393)) (node (lf 114910844690577) (lf 32439284424723) (lf 16443416787) (lf 3309923)) (node (lf 50031738724379) (lf 8120639513) (lf 123709890863261) (lf 113262180548666)) (node (lf 12081004712) (lf 113812943986823) (lf 59380809154602) (lf 12081004712))) (node (node (lf 11208417415) (lf 15906250925) (lf 62128917192783) (lf 3326211)) (node (lf 10403111059) (lf 133603213598867) (lf 5503500310) (lf 3187075)) (node (lf 837755303000948874) (lf 32989308665898) (lf 63229100089443) (lf 1687630)) (node (lf 127005875314855) (lf 13490512009) (lf 130307900154029) (lf 127005875314855))) (node (node (lf 5033385995) (lf 11812593834) (lf 123709085573265) (lf 3309867)) (node (lf 3691192343) (lf 16443187381) (lf 136903761928345) (lf 85772107743256)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 127008828350631) (lf 133056342933606)) (node (lf 7046897705) (lf 12175328519691929477130) (lf 1990771) (lf 7046897705))) (node (node (lf 1140973575) (lf 97318524526737) (lf 133605361361107) (lf 3293511)) (node (lf 119307280507029) (lf 101167352135846) (lf 120960977551514) (lf 126454307012636)) (node (lf 6509830161) (lf 4026925088) (lf 13282196226605859799080) (lf 6509830161)) (node (lf 32438747488267) (lf 5167996941) (lf 66528306159669) (lf 32438747488267)))) (node (node (node (lf 9799024774) (lf 3288703019) (lf 43435675926542) (lf 1121530463204868280)) (node (lf 936845490254913676) (lf 11289668611578937106450) (lf 14564368533) (lf 3342697)) (node (lf 6107127819) (lf 101717107875993) (lf 1843297) (lf 128655343566906)) (node (lf 56628540153895) (lf 126457260597382) (lf 129758144512202) (lf 56628540153895))) (node (node (lf 9740205152083657170950) (lf 1433647) (lf 62128917192777) (lf 3244315)) (node (lf 14161240211) (lf 1482805) (lf 6510288969) (lf 95667175669776)) (node (lf 981886983751221386) (lf 103916399648939) (lf 133606435250403) (lf 131956025983066)) (node (lf 127005338427527) (lf 15638143177) (lf 62129722695729) (lf 127005338427527))) (node (node (lf 13624254603) (lf 3288719405) (lf 123709085524113) (lf 3309875)) (node (lf 188423) (lf 1499191) (lf 51133398278219) (lf 119856968712216)) (node (lf 1812127759) (lf 103916399665309) (lf 127558852591782) (lf 136355146301546)) (node (lf 15637749927) (lf 129207314784459) (lf 63779392733234) (lf 15637749927))) (node (node (lf 5301723147) (lf 132503030849681) (lf 119860996235410) (lf 3293515)) (node (lf 119307280507017) (lf 100617260679318) (lf 53332555817037) (lf 131953073193006)) (node (lf 88521223381137) (lf 1745097) (lf 136904835915945) (lf 88521223381137)) (node (lf 10994736874783114616842) (lf 14027432139) (lf 136905641320629) (lf 10994736874783114616842)))) (node (node (node (lf 2617368583) (lf 7315267629) (lf 13960339658) (lf 16644964576)) (node (lf 3422740499) (lf 100617462112403) (lf 9003002018649834406036) (lf 3342701)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 53332488683600) (lf 1523770)) (node (lf 56628540137479) (lf 7047028807) (lf 129207784521898) (lf 56628540137479))) (node (node (lf 110511187435657) (lf 25841409253391) (lf 101553901283135817486237712) (lf 3260709)) (node (lf 99516339658901) (lf 4094107701) (lf 8120901657) (lf 119856431841296)) (node (lf 103914386186389) (lf 846779546229620890) (lf 1892455) (lf 126458870415456)) (node (lf 1035927981128999046) (lf 1663051) (lf 62129655382064) (lf 1035927981128999046))) (node (node (lf 909820593553113227) (lf 7583703087) (lf 6107603027) (lf 3350935)) (node (lf 100615582834823) (lf 30790016974886) (lf 50583642456090) (lf 131951596797976)) (node (lf 1745010702) (lf 103916332482716) (lf 62129454243913) (lf 1966192)) (node (lf 12416524425) (lf 129207314768011) (lf 134706483716275) (lf 12416524425))) (node (node (lf 81605370723237347941498886) (lf 1080961229026328720) (lf 5973385299) (lf 3342675)) (node (lf 7969714099905612644488) (lf 3825655849) (lf 12839352759550854397980) (lf 113261912113206)) (node (lf 123156108116120) (lf 5302198343) (lf 1080992019110232232) (lf 123156108116120)) (node (lf 129204361732267) (lf 14832771277) (lf 134706416484532) (lf 129204361732267)))) (node (node (node (lf 4765048839) (lf 11611234445) (lf 53331750412365) (lf 3227907)) (node (lf 10134659219) (lf 133602810945683) (lf 5570617367) (lf 3277173)) (node (lf 120407060603019) (lf 33539064487979) (lf 15101305049) (lf 128656685744206)) (node (lf 100617059377319) (lf 5973286921) (lf 1639370194860736556) (lf 100617059377319))) (node (node (lf 1812062219) (lf 25841342136334) (lf 123709085573321) (lf 3211559)) (node (lf 954862087519248530) (lf 12685058227) (lf 103972048137830297449857048) (lf 131951059927056)) (node (lf 6936696433977169445004) (lf 102816283967642) (lf 57181517660198) (lf 136354475212896)) (node (lf 2751782921) (lf 50033081278475) (lf 16175145169) (lf 2751782921))) (node (node (lf 112710479126669) (lf 3288670225) (lf 6107586579) (lf 3260741)) (node (lf 100065692762246) (lf 101717107957911) (lf 121510733373595) (lf 100066027552796)) (node (lf 2214797329) (lf 4094042145) (lf 66528037642313) (lf 2214797329)) (node (lf 1400875) (lf 1679437) (lf 134156727763122) (lf 1400875))) (node (node (lf 2951695242168969035784) (lf 32439284441139) (lf 7852466261) (lf 3342685)) (node (lf 7969822190145161560200) (lf 3825639449) (lf 123709890977949) (lf 128655075131446)) (node (lf 160532187676712) (lf 56630151012359) (lf 59930565173291) (lf 160532187676712)) (node (lf 129205167055019) (lf 15906480269) (lf 66528238960728) (lf 129205167055019))))) (node (node (node (node (lf 1138823) (lf 1053937981860438154) (lf 43985767317574) (lf 16712114361)) (node (lf 792721505079361672) (lf 63225878470707) (lf 14295916693) (lf 3342691)) (node (lf 3959644179) (lf 94300641405253634983526424) (lf 1008927827197329612) (lf 119859250413626)) (node (lf 1368103) (lf 127007083520135) (lf 58830449360938) (lf 1368103))) (node (node (lf 13355901063) (lf 12684992653) (lf 53331750412305) (lf 3350935)) (node (lf 12013723795) (lf 837769598330101906) (lf 1777753) (lf 3219847)) (node (lf 981870491076804746) (lf 32989308665882) (lf 194620672491619) (lf 123159932829786)) (node (lf 127004935774343) (lf 14564335817) (lf 130307833036972) (lf 127004935774343))) (node (node (lf 5033517067) (lf 11812593830) (lf 132505178595473) (lf 3211569)) (node (lf 3691175955) (lf 12685058197) (lf 1117015867454554312) (lf 100065759117336)) (node (lf 2214813719) (lf 4094074909) (lf 127558852821190) (lf 136354877866086)) (node (lf 11879653543) (lf 120410416455883) (lf 64329148555347) (lf 11879653543))) (node (node (lf 3154255887) (lf 132503030849709) (lf 120410819158163) (lf 3342663)) (node (lf 101715631349911) (lf 101167352135830) (lf 120410617757850) (lf 131951865233436)) (node (lf 794657) (lf 3758489632) (lf 132506789404873) (lf 794657)) (node (lf 58827831894059) (lf 6241787981) (lf 1675403390463148084) (lf 58827831894059)))) (node (node (node (lf 1105927) (lf 4094009387) (lf 114912858300615) (lf 2040049)) (node (lf 936845490254913672) (lf 11289920813158069854226) (lf 16443482325) (lf 3178861)) (node (lf 6107389979) (lf 136901614297257) (lf 53332555800657) (lf 131953878499386)) (node (lf 30239724199943) (lf 1646665) (lf 129758144512170) (lf 30239724199943))) (node (node (lf 84122371432583) (lf 26941189349415) (lf 53331750363153) (lf 3178789)) (node (lf 14161436819) (lf 3825639475) (lf 8120967257) (lf 100065222246416)) (node (lf 1286173) (lf 103916399648923) (lf 15705358563) (lf 133055537627226)) (node (lf 127005875298439) (lf 14564270217) (lf 62129454063665) (lf 127005875298439))) (node (node (lf 11476885643) (lf 3288719401) (lf 8855378520966094717072) (lf 3326259)) (node (lf 450583) (lf 31339772796967) (lf 51133398278171) (lf 123155503644696)) (node (lf 2147696662) (lf 103916399599773) (lf 127008761233574) (lf 1917034)) (node (lf 12416589993) (lf 129207314800843) (lf 63779392602162) (lf 12416589993))) (node (node (lf 3154239495) (lf 132503030833297) (lf 133055135768722) (lf 3342667)) (node (lf 119307280490633) (lf 1515577) (lf 53332555816989) (lf 136351119769646)) (node (lf 123705863938201) (lf 1745101) (lf 136904835670185) (lf 123705863938201)) (node (lf 10994736881380184383498) (lf 14832738507) (lf 134706483601589) (lf 10994736881380184383498)))) (node (node (node (lf 4764852231) (lf 7315365933) (lf 13960339654) (lf 3162371)) (node (lf 5570224147) (lf 133602945179827) (lf 5973368903) (lf 3285391)) (node (lf 102814874558611) (lf 1116994424628740264) (lf 53332488683552) (lf 119860592590926)) (node (lf 10846928735012546469894) (lf 5973352521) (lf 1941613) (lf 10846928735012546469894))) (node (node (lf 900812294115631238) (lf 26391433527334) (lf 123709085573325) (lf 3309861)) (node (lf 117108525703317) (lf 7852204085) (lf 66526963769429) (lf 123154966773776)) (node (lf 103914386186381) (lf 103366643826858) (lf 57731273482311) (lf 128657893703776)) (node (lf 1384489) (lf 50033081294923) (lf 62129386946608) (lf 1384489))) (node (node (lf 86321394720907) (lf 62125695688721) (lf 7718215763) (lf 3178821)) (node (lf 83573018345606) (lf 30790016974870) (lf 50583642390554) (lf 133051108442136)) (node (lf 1318945) (lf 103915929829532) (lf 62129454243881) (lf 136355683172466)) (node (lf 15637881001) (lf 981897982156300426) (lf 133605898215603) (lf 15637881001))) (node (node (lf 1187857) (lf 1080961229026295952) (lf 6241820755) (lf 3211609)) (node (lf 7969822190145161576596) (lf 3825655833) (lf 12839366271999003951132) (lf 119858981978166)) (node (lf 123156108116112) (lf 6912811079) (lf 1117020816129196200) (lf 123156108116112)) (node (lf 102815948431499) (lf 15906513101) (lf 136355885252788) (lf 102815948431499)))) (node (node (node (lf 10134560903) (lf 15906218155) (lf 62127843434573) (lf 3260675)) (node (lf 10403094675) (lf 102816619585683) (lf 5906251846) (lf 3309941)) (node (lf 120409073885339) (lf 33539064487963) (lf 15101206689) (lf 131955220676686)) (node (lf 96218610196615) (lf 14027399367) (lf 1639371844329504812) (lf 96218610196615))) (node (node (lf 2885804043) (lf 97318524510375) (lf 132505178595529) (lf 3309863)) (node (lf 1237015) (lf 12148170901) (lf 123709622493337) (lf 133050571571216)) (node (lf 8117288054694580748428) (lf 1548349) (lf 57181517430822) (lf 1835104)) (node (lf 3825606697) (lf 58829174300683) (lf 16175145137) (lf 3825606697))) (node (node (lf 918828891648401546) (lf 7583703081) (lf 7718199315) (lf 3293509)) (node (lf 1253401) (lf 101717107859607) (lf 120410684874907) (lf 102265050841116)) (node (lf 270361) (lf 3825606689) (lf 66528037642281) (lf 270361)) (node (lf 32438747504683) (lf 5436448843) (lf 133605831098546) (lf 32438747504683))) (node (node (lf 114908697043081) (lf 63225610018867) (lf 7852499029) (lf 3318163)) (node (lf 1269787) (lf 8120639541) (lf 121510733455517) (lf 131953610063926)) (node (lf 1417385) (lf 6912794631) (lf 58830516477995) (lf 1417385)) (node (lf 129204361715851) (lf 1695823) (lf 66528238960696) (lf 129204361715851))))) (node (node (node (node (lf 1204359) (lf 1053944578930204810) (lf 43985767317518) (lf 16712016089)) (node (lf 936836693155217544) (lf 63225610002451) (lf 14832836821) (lf 3211625)) (node (lf 6107127827) (lf 101717107974297) (lf 995415378645057692) (lf 123157785346106)) (node (lf 30239724216359) (lf 127007486173319) (lf 130307900137643) (lf 30239724216359))) (node (node (lf 13356032135) (lf 15906349229) (lf 62127843434513) (lf 3178761)) (node (lf 14161207443) (lf 1089971177462849682) (lf 6510288981) (lf 83572547584016)) (node (lf 981886983818403986) (lf 32989308600346) (lf 194621209362531) (lf 126458467762266)) (node (lf 100617059360903) (lf 15638077641) (lf 131957301805228) (lf 100617059360903))) (node (node (lf 10403029131) (lf 11745444006) (lf 123709085556881) (lf 3162419)) (node (lf 188435) (lf 16443220149) (lf 1117012018828214424) (lf 102264782405656)) (node (lf 2214813711) (lf 4094009373) (lf 127558852821158) (lf 1884262)) (node (lf 12416524455) (lf 129206509478091) (lf 64329148424243) (lf 12416524455))) (node (node (lf 5301739535) (lf 97318524493969) (lf 133604958691475) (lf 3162443)) (node (lf 119307817394327) (lf 828762948696850582) (lf 1810525) (lf 136349911810076)) (node (lf 6509830173) (lf 178126521466952) (lf 132506789404841) (lf 6509830173)) (node (lf 58827026554891) (lf 7315529805) (lf 1675405039931916340) (lf 58827026554891)))) (node (node (node (lf 2617319431) (lf 7315234859) (lf 114363102478534) (lf 2040033)) (node (lf 1204243) (lf 11289920815357093109778) (lf 14832803989) (lf 3244397)) (node (lf 50031738707987) (lf 136901614297241) (lf 53332555800609) (lf 133053390143546)) (node (lf 56628540203047) (lf 5436416071) (lf 1062978719843958954) (lf 56628540203047))) (node (node (lf 92919001325703) (lf 26941189349391) (lf 62128917192721) (lf 3195173)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 6510288921) (lf 102264245534736)) (node (lf 51131384569883) (lf 103916399583387) (lf 16242229475) (lf 136354072559706)) (node (lf 819750800968704134) (lf 15638012041) (lf 62129655578704) (lf 819750800968704134))) (node (node (lf 13624369291) (lf 62125695688745) (lf 8855446076609772716176) (lf 3211577)) (node (lf 3691175943) (lf 31339772796951) (lf 51133398212635) (lf 126454038577176)) (node (lf 2147696654) (lf 103916332548268) (lf 1908841) (lf 133057014022256)) (node (lf 11879653513) (lf 120410416439435) (lf 63228495937586) (lf 11879653513))) (node (node (lf 5301723143) (lf 132503030800529) (lf 133055538421906) (lf 3244369)) (node (lf 119309428007049) (lf 3825655861) (lf 53332555767837) (lf 1425454)) (node (lf 123705863938193) (lf 14228750536) (lf 1117024664621465800) (lf 123705863938193)) (node (lf 102816082665643) (lf 15906480331) (lf 136355885498580) (lf 102816082665643)))) (node (node (node (lf 2617434119) (lf 11879686315) (lf 13893189830) (lf 3187075)) (node (lf 3422773267) (lf 102816485367955) (lf 5973368855) (lf 3178869)) (node (lf 120407060603027) (lf 1116994424494424216) (lf 53332488618016) (lf 123159127523406)) (node (lf 10847144907794660253702) (lf 7047094345) (lf 62129722712141) (lf 10847144907794660253702))) (node (node (lf 900812294652502150) (lf 26391433527310) (lf 132505178595533) (lf 3326245)) (node (lf 117110136316053) (lf 7852236853) (lf 66526963769417) (lf 126453501706256)) (node (lf 121506572230797) (lf 103366643826842) (lf 56631493189671) (lf 131956428636256)) (node (lf 3288670247) (lf 58829174317131) (lf 16175177937) (lf 3288670247))) (node (node (lf 112709673787531) (lf 3288702993) (lf 63227623530515) (lf 3195205)) (node (lf 100065759912082) (lf 30790016876566) (lf 50033282596890) (lf 136349643374616)) (node (lf 270365) (lf 4094107697) (lf 66527500755017) (lf 1982578)) (node (lf 15637749897) (lf 1053955576194228362) (lf 134156727894226) (lf 15637749897))) (node (node (lf 44533509398543) (lf 1080961228892078224) (lf 7852433491) (lf 3178845)) (node (lf 7969822186296669536392) (lf 8120639543) (lf 123709890978005) (lf 123157516910646)) (node (lf 123156108083344) (lf 6912860231) (lf 1117024664621220008) (lf 123156108083344)) (node (lf 129205167038635) (lf 14027432077) (lf 2039929) (lf 129205167038635)))) (node (node (node (lf 11208302727) (lf 12685025453) (lf 53331750412361) (lf 3285391)) (node (lf 12013707411) (lf 133603213631667) (lf 5906251798) (lf 3342709)) (node (lf 120409073868947) (lf 33539064422427) (lf 1013430876934635680) (lf 133054732320846)) (node (lf 127005338443943) (lf 14564270279) (lf 132507057873101) (lf 127005338443943))) (node (node (lf 5033287691) (lf 96768768688294) (lf 114912858284177) (lf 3162411)) (node (lf 3691192343) (lf 16443154611) (lf 136903762026649) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 56631426072614) (lf 128658296356966)) (node (lf 7046832169) (lf 12175256455500821782538) (lf 16174948529) (lf 7046832169))) (node (node (lf 918828892453707914) (lf 7583703057) (lf 63228026183699) (lf 3342661)) (node (lf 48929945346057) (lf 100617327796375) (lf 120960977617098) (lf 119857237147676)) (node (lf 6509830169) (lf 4026990640) (lf 13282160193960348811304) (lf 6509830169)) (node (lf 58827026571307) (lf 6241755211) (lf 2007157) (lf 58827026571307))) (node (node (lf 114910844559501) (lf 63225878454323) (lf 14564368595) (lf 3162467)) (node (lf 3959660571) (lf 3825541145) (lf 121510733389981) (lf 136351656640566)) (node (lf 1482921) (lf 12027736546106405347334) (lf 59380809351242) (lf 1482921)) (node (lf 129205167022219) (lf 44535523139599) (lf 66528238829624) (lf 129205167022219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aae12f82530d55 0xdba3adc4230809 0x106420943a5874a 0x105c1ce84128ebb) (w 0x1d8603282368ebf 0x1d8e39985510e75 0xcda3b2c10d0299 0x10e420947678146)) (q (w 0x1dae08687068ed3 0x14623b6c52b0a89 0x15442fd476f82ca 0x197433e86348ee3) (w 0xb923b9c36702f6 0xf3426f4775838e 0x1de617682e48eef 0xe923bdc1cb0aed))) (q (q (w 0x16d23bec41507d6 0xda41ec477f8aa2 0x10e421f836e8f03 0x105c3af838a8f07) (w 0x18c4350868e8f0b 0x91a2cdc17b0b36 0x63c11a478783f6 0x1e2e07e83388f13)) (q (w 0xd923c6c29f0669 0x13b4372478f84a6 0xd0c37247918e56 0x1e561b884148f27) (w 0x1e5e1b083430dbd 0xb923ccc0d105c9 0x4340a7479b817a 0x1df63be84168f3b)))) (q (q (q (w 0xb8a3cfc3cf082d 0x1e860d1854b03aa 0x1ad23d1c1e5046d 0x16d23d2c16502c2) (w 0x17e61b285190bf2 0x2a3d3c1ab0a95 0x110c20a47a98546 0x18b435186468f57)) (q (w 0xb4a323c17b051a 0xb0c2fa47ad85ee 0x93c2ae85b08f5f 0x1ec600f8036849f) (w 0x1ece0f982650485 0x19623dac2b90549 0x6a42a347b78d42 0x1eee18580f08f73))) (q (q (w 0x1c1408b811b0015 0x45408c800a8f7b 0xdba3dec7bd0f7f 0x49a3e0c4f90876) (w 0xdba093c1290012 0x1a9432b4129886a 0x36a32bc3670cea 0x7c412146758146)) (q (w 0x1f160d482ea8f87 0x1f1e37b84ad0dfd 0x1f2637b82f70e75 0x5ec32786a50c5d) (w 0x1f2e18782e48c9f 0x18cc147861f0c91 0x1f3632a83668c3f 0x18960bd86250c6d))))) (q (q (q (q (w 0x18de19b804d0669 0x17723e7c52b0b19 0x6a42a547d18a56 0x1f560d482468fa7) (w 0x1f5e3a184590e4d 0x14f23ecc3430dd1 0x193c18247db8aa2 0x193e2918734860b)) (q (w 0x1c923eec2bd0175 0x90a3efc6e10202 0x168c2c747e183f2 0xb922c7c3c703e6) (w 0xec23f1c0d1053a 0x89c2c843b18aca 0xfd42d347e58432 0xdac1b6844e8fcf))) (q (q (w 0x1fae1c384148fd3 0xf623f6c25106c9 0x1fbe20a841707d6 0xc523f8c0490109) (w 0xf5a18ac17d0302 0x1fce27084e507da 0x1fd637a818f0e4d 0x1fde15c82c1066d)) (q (w 0x18b43fcc6a30c29 0x79c3fdc17b0006 0x17842ff47fd83be 0x20060f2823a8fff) (w 0xd2401c13301e1 0xbdc3a543ad875a 0x201e13c82e0900b 0x185630b86150005)))) (q (q (q (w 0x81a30bc0250829 0xbdc36b4207842e 0x794376480985ea 0x10f41b746ed8e22) (w 0x203614283289017 0x164a407c18f0a7d 0x105a408c04d009e 0x47c2704813879a)) (q (w 0x86410f8242902b 0x20660e28242902f 0x11b240dc2850649 0x10f420a481d8906) (w 0x20862918584903f 0x1f02333c6a30ccd 0xf3427247c189ee 0xe8c1d081d89047))) (q (q (w 0x1bac12886ba904b 0x209e11582530dd7 0x1052375c6ab0dd5 0xb0c18b48298a3a) (w 0x1dd63ba81b09057 0xdba416c4f909c5 0x13e426f482f89f2 0x20ce243836e9063)) (q (w 0x9da41ac0270821 0x12041b748378302 0x20be27b882e9073 0x9ce13a817d04e5) (w 0x6c2094c43b0251 0x1dd41754275838e 0xc3fc86549077 0xa0c3fd465586ce)))))) (q (q (q (q (q (w 0xb1c2fa427b84f6 0x20f629085d88ff3 0xcea41fc29f05d5 0xe7c1c44841853e) (w 0x211621785189087 0x118c270848d0bad 0x187e30f817a908f 0x212612482430dd5)) (q (w 0x1772425c0c10299 0x150c297484d853e 0x214614982e4909f 0x214e1da83bb0ca9) (w 0x21561d3839d0a95 0xf5a42bc52b0bad 0x216627084df009e 0x216e2c283210b9d))) (q (q (w 0x217601083a3006d 0x10c41b387b70cdd 0x116c22986548f6f 0x130425e836e90bf) (w 0xafc1638334897b 0x218e07f814c90c3 0x104a40cc819048d 0x74c01a4865809e)) (q (w 0x188c329866c90cf 0x1da2434c0030782 0xa7c2ec486b878a 0x21be033815090db) (w 0x532438c4230b5d 0x7fc4204873819a 0x68c2b3854690eb 0x21e620f851890ef)))) (q (q (q (w 0x21ee0d0830b05d1 0x15ca32fc65f06cd 0x1834227487d8c1a 0x220606684a090ff) (w 0x802441c1ff0f51 0x2a442c2a50012 0x5c428f488787a2 0x222e06682d49113)) (q (w 0x104a3c5c33d0f15 0x8c0d8488d8882 0x14e2447c2e305ca 0x73417448918aa2) (w 0x225605382e49127 0x151a44bc02505d5 0x226e2b588998346 0x22762f582950bb1))) (q (q (w 0xe2232cc65906cd 0x151444fc547004e 0x228e1c3854c9143 0x1dee2a2877b0a99) (w 0x104a452c2c7066d 0xf2c41848a7878e 0x22a608684d49063 0x17d232ec65d06cd)) (q (w 0x22ae2eb85dd057e 0xf52456c12109c9 0x2d424948af800a 0x162c02883d48927) (w 0x13dc3bb48b18b1a 0x22d61bb84049167 0x2a3adc3770eb5 0x19c0a748b7814a))))) (q (q (q (q (w 0x1ec60e487b09173 0x21ea3eec09f0fb9 0x1884001487b81a6 0x188e31180028c43) (w 0xa30cc6190005 0x1874001461b8c36 0x1876316817a8007 0x5ea316c62f02f5)) (q (w 0x18cc0bd462f8c62 0x5ee31a817a8c63 0x19fa1b3c65b06cd 0x1a8c33046338d46) (w 0x18e635186388c6b 0x186231fc6a30c7d 0x1a9431646198d4a 0x196e35086988c5b))) (q (q (w 0x18ba30dc6a10c35 0x1a8432c462f8d42 0x198634a86808cb3 0x18c2001c6950005) (w 0x1a541b346318d2a 0x198e33e866286cf 0x1882335c67d0cd5 0x19f432e46218cfa)) (q (w 0x1936329864c8cbb 0x1972311c6530c45 0x102a329c4b10952 0x19f626b84a30296) (w 0x1ed233fc3b91169 0x7c0d8468185b6 0x1a661a183608d2b 0x1a8623580ad0bb1)))) (q (q (q (w 0x1a8e2ab85590ee5 0x1a9600380a71075 0x8123dac21906a9 0x20ee19d83370432) (w 0x192a45ac0090156 0xf1420948bb8c42 0x176424185dc917b 0x23060638622917f)) (q (w 0x23160a888c38196 0x231e1bc83730ca9 0x19ca464c24906c5 0x9e441e48cb8c46) (w 0x233613c8778907b 0x164c467c21d0b4d 0x1e6a469c58b11a3 0xdcc429479b84f2))) (q (q (w 0x1a1c2af437386f2 0x137420943798c5a 0x188c332837e8d0f 0x235607e84e28ccb) (w 0x1a92469c3cd11a5 0x189434946a5815a 0x5a60b4836091af 0x162a46cc52b1155)) (q (w 0xad42f248db8a56 0x10122fdc5fb0c02 0x188a46ec3e507be 0x1024202803f0022) (w 0x196433c84f291bf 0x167c1e5858a8cf3 0x101401f83c291c3 0xf7c2bf48e38812))))))) (q (q (q (q (q (q (w 0x189434548e587d2 0x138c026859291cf 0xe842a348e987a6 0x92404643a18a9a) (w 0xce415d82a691d7 0x9e416a48ed8676 0x23c608c833891df 0x2c405748f383fe)) (q (w 0x138c055846c91eb 0x13e41e5883111ef 0xddc24e483186da 0x23ee228849c91f3) (w 0x11b445ac0ad1169 0x23fe1d984e291fb 0x2ac480c3d709c5 0x240e42c846d0012))) (q (q (w 0x2ea482c29f05c5 0x26e07c80fb0136 0x2ee27f84fd06dd 0x162c2c983f9119d) (w 0x18bc32081ea87f3 0x238c33387cc919f 0x241e14485cc8ccf 0x151c2a28027035d)) (q (w 0xba415c82a89213 0x31c251490b85d6 0x167c2c5490d88ba 0x168c0268200921f) (w 0x15122d1c58b0b26 0xe7c45049118ad2 0x12fc1b749138a8a 0xfcc1d249158986)))) (q (q (q (w 0x23dc26f43a5890e 0x1e406f815091ef 0x245e08b84e081bf 0xa9a403c2ed100d) (w 0x246619a83390152 0x1ac03786230cd9 0xddc486840911c6 0x246e2a7854491c7)) (q (w 0x17ca48ec29d05d5 0xc407c491f858e 0x248622c88f88063 0x248e14f81f70669) (w 0xdba492c4690bb9 0x139c46a492787e6 0x24a614f833691ab 0x24ae2f582990bb5))) (q (q (w 0x175a496c0590109 0xa7c44746a18d42 0x24c61e288f6925f 0x802499c3c706dd) (w 0x18b43224935843a 0xac42f3493784c2 0x1dda158c5c90b9e 0x24c2241c48d0906)) (q (w 0x2ec271493986da 0x127400c837e9277 0xf44209493d893e 0x25061c0840e927f) (w 0x138a487c3c7121d 0x1a1e1e687770d0e 0x250e12c825d0c49 0x62e2ac818b0a75))))) (q (q (q (q (w 0x20ca2acc0cd02a1 0x48443a483387da 0x251e2f485d6928b 0x2526234811f09c9) (w 0x202a3b4c3c70ed1 0xdb42624437886e 0x3343b2480b86d2 0x20e61f688389297)) (q (w 0x1612324c6490515 0x173a4a6c52103b6 0x197434e494f84f2 0x254e1c3841692a3) (w 0x245a4aac46509c1 0xe1c2a5495788d2 0x1dea4adc1ad12b3 0x24424aec5450756))) (q (q (w 0xfd41b749118702 0x18042d6836492bf 0xe0c20a45ad8a32 0x258e22c849e92c3) (w 0xcda4b2c4590939 0x193432f49678f52 0xfc402e428b8516 0x25a608184d28c9b)) (q (w 0x169a4b5c52b0ef5 0x2a4b6c5f50302 0x14b24b7c023014e 0x25c60fd82450356) (w 0x25ce2c885b90485 0xd8a4bac1f90671 0xc0c37f49778686 0xc04159817a92f3)))) (q (q (q (w 0x7ec19d497b842a 0x25fe295859292fb 0x260620b843907b1 0x260e08281090c45) (w 0x2616125824d0c39 0x261e083810b0c41 0x2626281850106dd 0xd824c5c3e70b39)) (q (w 0x5ea17dc33f05f6 0xcea4c6c24b049a 0x175a4c7c3390576 0x2646295848908fe) (w 0x91a4c9c47f08d5 0x21a24cac8190366 0x9c1234997807e 0x91410382469333))) (q (q (w 0x138c05584de840f 0x26760cf85469337 0x267e2c683ef07a9 0x25442fd49a18b26) (w 0x268e151833692a3 0x21c04581cf10b9 0x6ce0e581b290bb 0x234646d852b11a1)) (q (w 0x264448983ab06dd 0x17ac2ec49a58a56 0x2a419a49a78532 0x89402e49a98672) (w 0x53a4d5c13d027e 0xe041b749ad8202 0x26c60c2854c935f 0x103a4d9c43d081d)))))) (q (q (q (q (q (w 0x18bc33449b58766 0x138c24089268c5f 0x249e1ce866989ca 0x17742eb82bf0549) (w 0x26de10687fa854b 0xba24dcc1f911d9 0x72c0d749bb8352 0x3d20d7c5450a9a)) (q (w 0x111435a49bd8162 0x94c1288737137f 0x164c49a858a9383 0x270e1d5854a926b) (w 0x249e20b89270825 0x5fc0e382a905c9 0x1fea4e2c90b0362 0x18720c4c1910312))) (q (q (w 0xfcc227463f8c7e 0x272614282d2938f 0xc8a4e5c3b30b09 0x89c2d349cd845a) (w 0x2746012854c939f 0x22b4236848109c5 0x275601382e893a7 0x1cca4ebc48108d9)) (q (w 0x29c2ed49d9831e 0x207e1c1881e93b7 0xbaa4eec3811385 0xfbc2c949df8662) (w 0x19435849e18b1a 0xddc20449e380e2 0x279e038815093cb 0x127a4ecc9d90ded)))) (q (q (q (w 0xf2c41649e9819a 0x1c3407f86e4905b 0x27b62d0858c93d7 0xce24f7c423080d) (w 0x273e4f0858d139e 0x7a44f8c6210c85 0x69c06982ea83d3 0x176445f87ae93e7)) (q (w 0xcec10c833693eb 0x27e605684e493ef 0xe224fdc3870051 0x14ac2a649fd8742) (w 0x2806295854693ff 0x176a501c2c10669 0x71c1204a058156 0xdc42a64a07839a))) (q (q (w 0x282e240846a9413 0x283612381f3040d 0x283e0f788170671 0x1c72501c2b91405) (w 0x1ba2508c425085e 0xae41754a1389da 0x285e1dc8404942b 0x28663fb82a7066d)) (q (w 0x1d1a509ca130e61 0x1be250dc5e30d46 0x7ec4d04a1d8a46 0x287e0fd85929343) (w 0x28861b4836b0a0d 0x268a511ca130e79 0x6ac1224a05940a 0x289e0ce8244944b))))) (q (q (q (q (w 0x28a6133819d047d 0x111e223844b06dd 0x138a515c0230489 0xaa516c3d30236) (w 0x145a007c39b001e 0x71c122402b8846 0x15442d8439b839a 0x3ca518c253145f)) (q (w 0x13c0914a338066 0x28de1dc84d4946b 0x160251cc11d09c1 0xe7c3b64a3b83ca) (w 0x15ac2a343ab8756 0x24262bb8908947b 0x11aa51fc17d03e6 0xba2520c389000e))) (q (q (w 0xdb41ea4a438c12 0x167c2b2836e948b 0x291e1e684128b3f 0xd4a524c4430825) (w 0x14fa1a8c3510302 0x116426843538a46 0x40e08184d49497 0x1b32526c3a70aed)) (q (w 0x1cea527c4ad0966 0x293e52786d7095e 0x29461b5836d0899 0xaa2529c3b90e99) (w 0xaa617482e3014a 0x29560e881cb0489 0x295e1b483d90ebd 0x288a52cc297066d)))) (q (q (q (w 0xd252dc4e709c2 0xfc40a040358746 0x2976025805e8747 0x1bca52fc0b301f5) (w 0x123448f4a6180e2 0x1936025864c923f 0x286a007c1bb001d 0x1c06c41bb8bc2)) (q (w 0xa8c50240d781ae 0x26e600489b881b3 0x281630d862900e5 0x286e02784db07b1) (w 0x298e45f85f50bb1 0x152a532c1a71215 0x139c2704a67804a 0x1db4295889e94d3))) (q (q (w 0x29ae291853a913f 0x6ca536c5970ee5 0x1b020d9c0270a82 0xb22537c723084a) (w 0x6141224a7186a2 0x29d61bb874694e7 0x2ac2ee4a778e46 0x29ee52b838a94f3)) (q (w 0x15da53ec04d0485 0x1d6253fc5470742 0x802540c7470aa2 0x2a0e2c6858b00a2) (w 0x1582542c63b0329 0xdd442f48e791ce 0x1ad42138716950f 0x16344f085a69513)))))))) (q (q (q (q (q (q (q (w 0x1cfc2a8874a9517 0x27f64fe854c951b 0x2a3e00283d10f09 0x2a4629885d509c9) (w 0x2a4e39c89630e49 0x49254ac3b90b09 0xfbc2d24a978146 0x2a661fd805e87df)) (q (w 0x14b254dc29f13e9 0xa7c4828a630346 0x2a7e1488182953b 0x492318c6310ca1) (w 0x19464d48339009e 0x17f2550c0c112c5 0x27e419b4aa38aa2 0x47427149f9823e))) (q (q (w 0x2a7c1a68338954b 0x2aa61358242954f 0xba2553caa70675 0x8c1724aab804a) (w 0xb92556c29f120a 0x2abe01181a1153e 0x1942558c9430cbd 0xa442f94ab389b6)) (q (w 0x69c12345f3853e 0x2ade40b8334956b 0xb9255cc0a30675 0xcce14e83330146) (w 0x2aee54582230b19 0x1392542c62d1509 0x6a41714abd8766 0x2b062288a68957f)))) (q (q (q (w 0xb9417481a3153d 0x2b1614282d49587 0x281e5018a070305 0x2b1e184830d0305) (w 0x26a2452c8a510d9 0x63c3794ac983de 0xa4c1714acb8e32 0x2b3607f86de8527)) (q (w 0x2b3e38b83b90e49 0x2b32224c44906dd 0x63c29e4acd821a 0x2b4e08086dc95a3) (w 0x2b5606680c10d89 0x2b5e37f818f0e89 0x26da56cc0cd05ad 0x2b6e11c8235007a))) (q (q (w 0x1eb429d85df1079 0x1624426483d8bfa 0x47c4a484690676 0x2a6c302886c9293) (w 0x2b7e129836295bb 0x2b8617a815d06c1 0x16e62c685b91575 0xb92571caaf05d1)) (q (w 0x276a572c2a113b6 0xfec2d349db916e 0x2b9e038871687f7 0x1cfa574c0710471) (w 0x102420383770772 0x2bb60e6827095d7 0x22c04381cf04e1 0x2bc60ae86ce95df))))) (q (q (q (q (w 0x176a579c2f706c9 0x1940a74af5853e 0x1d8257cc10d15ef 0xc0c0b44afb83ca) (w 0x16e62dc824282d3 0xa8c4924afd83f6 0x2c0601e81ec95ff 0x8e2581c3d30b25)) (q (w 0x21e2580c2351602 0x34c1744b05896e 0xaa2584c1ad160f 0x6ac4514b0b8b86) (w 0x8dc0098198961b 0x159c4ce4b0f846a 0x296608a8a589623 0x29fa589c017032d))) (q (q (w 0x2c5e2a38b1594aa 0x2c5255bc1f9156d 0x2a58ac7b90352 0x18e45874b19822a) (w 0x76c4e54b0f8c3a 0x2c6e1f285ae9397 0x266a58ec1fd0485 0x69c1224b1f879a)) (q (w 0xcec4e584e29643 0x2c8e1e784129397 0x28f2592c1090c29 0x2c9e2958a3d833e) (w 0xd82594c54f0a8d 0x22fc2354b2b82ca 0x10d445e4b2d8bba 0xdb427c8930965f)))) (q (q (q (w 0x24c6064861489f3 0x2ac221ac4350979 0x11dc2f34ab18852 0x179e31c861c88ef) (w 0x271e3af89c70825 0x14ec29f83930ac5 0x2c960828b248a7f 0x3144984b318c3a)) (q (w 0x2cce0f283229263 0x11de2e584770b9d 0x1894319869f0a4a 0x11f42f24b358c3a) (w 0x14942f185ca966f 0x188259cc68302f6 0x135a59dc06d00d2 0xe5c2b04b3d807e))) (q (q (w 0x84410a85b30b62 0x2cfe4fa82e48ac3 0x249a5a0c52b13f9 0x16425a1c593009a) (w 0x1640454b4583e6 0x2d260d48244968f 0x2a5a5c5230b9d 0x75444c4b4d81a2)) (q (w 0x2d3e01980f69133 0x17925a8c18505cd 0x17962fe860108f6 0x167246bc8d70b39) (w 0x1a2c29f4b5387c2 0xaec16082e296ab 0x2d6659d898c96af 0x1b6a5adc19b0551)))))) (q (q (q (q (q (w 0x22ec1474b5d85ee 0xd2c1a68182851f 0x23c60fc88f09177 0x1ed619b87b50675) (w 0x44e30d862b0225 0x8c4315c2450ddd 0xa3a5afc249030a 0x96c1b24097812e)) (q (w 0xd263188348851f 0x44a318c2ef0c39 0x1aea5b0c06b00de 0x284650886b10846) (w 0x152a25dc6570975 0x1b44c346578ad6 0x2d9624685f296c7 0x7bc5b3c2630485))) (q (q (w 0x20244bc86c496d3 0x20260fb89ec8d8b 0x25e6133819b0489 0x21a25b5c49709a5) (w 0x63c11c486987be 0x2dbe0d283a096db 0x532137c26f0305 0x127a5b5c51516d6)) (q (w 0x133628a814d099a 0x1ab25b8c4230a31 0x26325b9c6bf05ee 0x13bc32f498d8cba) (w 0xbf44c644f189e2 0x2dae0868b6a96eb 0xaa25bbc8c50cbd 0xd040bd42a98346)))) (q (q (q (w 0x2de632e82fd0602 0x2dee0c282ed05d1 0xd925bec31f046d 0x1bd25bdc23916f6) (w 0x9b45a34b7f819a 0x2d1e1c8837e84db 0x13525c0c16506c9 0x13ac28b8b8387ba)) (q (w 0x34c0d689fa970b 0x1c09249fb805a 0x1e3c3a94b87800a 0x2e2e0fb858c9713) (w 0x4845c6c11f0015 0xafe15f8182971f 0x2e4600280070255 0x4f25c9c10d0de1))) (q (q (w 0x2d409e4b9580b6 0x2cc0784b9789fa 0x2bee1288afa9733 0x10ca5cdc1170015) (w 0x1d2a337c6590cde 0x31c0a646ed8dda 0xc61858030973b 0x2e725cfc25315e5)) (q (w 0x2e860368b3b130e 0x2e8e4c286390331 0x21a5d2c30b0305 0x14845044ba780aa) (w 0x14b40d6800a9413 0x2eae01e86209753 0x1b9a5d6c34b0305 0xbdc3904b5d96ba))))) (q (q (q (q (w 0x2d407a4baf8de6 0x59c4bb4bb1897e 0x21e6255887892ef 0x4f20e4c1c90d29) (w 0x272234ac34f044a 0x18824e6c285139a 0x21c2087c10f0222 0x1532088c3711236)) (q (w 0x115432a41a5834a 0x127c54384a090e3 0x197c2ab85fa9237 0x2e8431184e90d3a) (w 0x246c0a480c70a2a 0x155e256806d00d2 0x145428981471705 0x144e256855709d6))) (q (q (w 0x29aa2abc2170305 0x3fc0a7491b831e 0x2e0e01180f2950f 0x2e8638681e50e91) (w 0x1c0a5d9c79d0e25 0x5644314bb580e2 0x23be06688ee976f 0x133625780c10999)) (q (w 0x2ee64bf821d11b5 0x1d625ddc0650d5d 0x1b6225cc6d90972 0x123c05c4bbd895e) (w 0x24d205cc13b0282 0x11f44a84bbf879a 0x2ece5d9873092a3 0x2f06389810d0e61)))) (q (q (q (w 0x1aba5e1c0650d81 0x53403286b3021a 0x7943a64bc582a2 0x293420a4bc78e26) (w 0xaa60bf82a89793 0x25425e5c1ff0b25 0x14543b884290856 0x210a4a8c5510a32)) (q (w 0x4043824843804a 0x3444284bcd8dba 0x6c601381b090a3 0x2f3e43187650dbd) (w 0x2f460d181d10a8d 0x14625e9c3cf0015 0x12bc3694bd594de 0x106420a8a1097af))) (q (q (w 0x2f6e25786c697b3 0x21404583a9006d 0x286e1f68a1a8753 0xfea54cc2291531) (w 0xd2c52c42298452 0x1d9e052876687f7 0x2522452c2911149 0x1c4ed49498546)) (q (w 0x5e60bc856093b7 0x2a722b0cab30671 0x56c06f4a5982fe 0x56e212840681bf) (w 0x11b4240836d1201 0x8740c149018fe6 0x2a7610b8204843b 0x2ace35f84b30d4d))))))) (q (q (q (q (q (q (w 0x18025eec0c110c5 0xddc3934bdf9502 0x2a2e1138a8a97c3 0x29fa5f1c29d0015) (w 0x12b43834be58352 0xe001864897cf 0x1d343a38a7706a5 0x1d4a5f4c7570c93)) (q (w 0x12b439e4bdf97be 0x2fb6291874c97d7 0x2d6a5f7c42f0d81 0x2a1c3744b5b82fe) (w 0x40cc4bf18e26 0x631686470c76 0x191e3a884ad0e6d 0x1a8a5f3cbe70e21))) (q (q (w 0x6141034bf38bc6 0x218e43186e297eb 0x60a422c1631089 0xc0c3c74bf783de) (w 0x2fee129823497f3 0x2ff629688a514c5 0x20fa43ac29f10ea 0x10523bac29f0eea)) (q (w 0x88c3f34bff94f6 0xf4412185910826 0x12342ed422383fa 0x1f8c13a891c8fcf) (w 0x2b44854c0181a2 0x142c3094c0385d6 0x301e5f18336980b 0xcea581c1fd1605)))) (q (q (q (w 0x302e0fd8c09853a 0xeb607a83ad01e1 0x18a443c842d00e5 0x31c311861b0cbe) (w 0xd0435140738022 0xc0c0b482fb0c02 0xd8c5bc83648c37 0x21a03bc077085a)) (q (w 0x445d5442d8066 0x1554182462982f6 0x21e61508924860b 0x2cac19280bd1199) (w 0xdd432a48cd829a 0x258c4b280cb018e 0x13ac2748757124b 0xe3c32a4b798a2a))) (q (q (w 0x258c4b280cb018e 0x13a428c8b790e86 0xe4256851509d6 0x104a43ac73110ea) (w 0x9940c14b7980a2 0x303625685149757 0xa2a607c50b1446 0x17242e7838f0bc6)) (q (w 0x148c22c849d011e 0x1d343ab87470016 0x145428c84e909d6 0xa2e28582cb17d6) (w 0xa2a5a5c4591695 0x2dd41b0428b8632 0x127419e838f06c6 0x13ac3ab8c0708b2))))) (q (q (q (q (w 0x2fac28a851909d2 0x2dd643a86ef0a16 0xa2c605cc0b0015 0xd82145cb7510ea) (w 0x1d5c0dd83650422 0x145430085ff09d6 0xcec0fd8bfc8377 0x133436c4b75853e)) (q (w 0xa2c5ba800b1802 0xc9a145c73110ea 0x161446b8215099e 0xbf418085231476) (w 0x1d5c0dd874d0e8e 0x14542758713178e 0xdf41c7885e90eb 0x258c3a184a1093e))) (q (q (w 0x1c4c05e876486fb 0x27161458009138a 0x1c3c039c0730f39 0x145427584e9124a) (w 0x1c225bac22b0072 0x13ac1be8b7500e6 0xe428a851909d2 0xa3a039c4ad0456)) (q (w 0xa2c039428f8602 0x13ac03b4073938a 0x1c4c3608bb309d2 0x2eca03bc5150a32) (w 0x1bbc2e1837d8a26 0x144e14580730e8e 0x186c045816b0db1 0x288c20c826b00aa)))) (q (q (q (w 0x146403b84e909d6 0x271628587470a2a 0x1a8c31283010bc9 0x197c1a0833f0d36) (w 0x4345c288cd06ce 0x271425a84b70e8e 0x301428985c30e26 0x16e2039c0730516)) (q (w 0x12b45ea436783fa 0xdc420a8a768a27 0x146420c875712ca 0x9b40c145b9895a) (w 0x1dc183830b02d6 0x186c36c80d105ca 0x13a42758a230832 0x142c28a85190e8e))) (q (q (w 0x1c4c602800b0542 0x12b414580730b72 0x9a40cd824080e7 0xa2e18382e480ef) (w 0x274a039c0730e61 0x301a2dcc0510012 0x29dc24e45e592ea 0x233600583cf0c37)) (q (w 0x13842718451116a 0x90a4bac51509ce 0x244e980511192 0x148c27389ca938b) (w 0x1d5c3a68515053a 0xcf44e2800b0e8e 0x25d603989750bca 0x16e660385b90671)))))) (q (q (q (q (q (w 0x138c22883cd0c35 0x186e28a84e709c2 0x25d6256807312ea 0x7841b0830111ad) (w 0x16142bf85e30636 0x11441d985c90b9e 0x139c1f284e109c6 0x1d3428a85190a46)) (q (w 0x16a43a387570e26 0x2b444a461b8c36 0x1cc4ba861a912b 0x233230dc4ad180a) (w 0x138c2288469095a 0x1ce039861b09c2 0x1cc30dc4e71819 0x1cc3df8c0e80e7))) (q (q (w 0x12b443a8730919b 0x30142d488cd0dde 0x13c3c28be890eb 0x13443a8247030a) (w 0x2ffc5f4487580e6 0xb840c285190832 0x28c05481bb05da 0x1cc403988750016)) (q (w 0x48400541bb895a 0x1f645e3832690eb 0x106443249758e26 0x1bbc554851917aa) (w 0x3f4026811b12ea 0x9240ed8242938b 0x1c4c3ec8363064e 0x2c08b89750dde)))) (q (q (q (w 0x12b45c780fd138a 0x6ee0398c050376 0x1cc4088b8d1199 0x2cf2466c1bb0a5e) (w 0x1d5c492897588b2 0x53c39884e90e8e 0x3f428a851907ca 0x2fc2492c4ad00e6)) (q (w 0x5ec32282611676 0x82c15683010c5a 0xd8c192836100ea 0x1ddc3ec8a6f064e) (w 0x145428c871309ce 0x2c04780ab022e 0x12b4297881101fa 0x16a40dd88cd124a))) (q (q (w 0x1e120ddc073180a 0x21845314261809e 0x21b4055800b009a 0x6ec039829f109a) (w 0xdf43a346458a5a 0x1bbc39885c306fb 0x2aa41308bd4919b 0x2cfa492c00b009a)) (q (w 0x233449280a90146 0x6ec0398c05095a 0x29e2322c6450a5a 0x271400548cd8152) (w 0x14b44668875095a 0x301432281bb00e6 0x5fc501892e8c8b 0x46431b87e506aa))))) (q (q (q (q (w 0xa7c005804f009a 0x1bbc1be87308c6f 0x19142e180730c6e 0x1de42ff437d8376) (w 0x176c2ef80a3095a 0xdf431bc0a90156 0x25ca1bec1bb00e6 0x60a3bcc04f009a)) (q (w 0x176c161819b0f66 0x28c05582e505d6 0xdf43bc800b0152 0x6ec3228c0500e6) (w 0x137c53a88fa86fb 0x12b428a84e70e46 0x1cc005804f151e 0x1cc31b837d0c8a))) (q (q (w 0x2a52039c1650376 0xcc1c541bb8a46 0x22c019844886fb 0x2aa402a87f1172e) (w 0x111420a444984d6 0x19161768b508c6f 0x1d623d9c45d10e1 0x111459147e580e6)) (q (w 0x21d61e6892690e3 0x204c49a83870a5d 0x228a47dc005079a 0x11fc23648a3835a) (w 0x24be54d8aac924b 0x81a4b9c29f0f41 0x57436449c5834e 0x91c0e68bf69397)))) (q (q (q (w 0xf2c2d14a6f848a 0xcf41af45a3905a 0x29d60fc833a905b 0x274a53cc2470ddd) (w 0xaa24e9c0090242 0xf3c4e942a99132 0xdb423188589133 0x2cf6110805e9647)) (q (w 0x265259fc087011a 0xf6420b4b5183f2 0xfd61fa858a96eb 0x1d343918a370e61) (w 0x5840ab86a8971f 0x2f5603386c0972f 0x1cd25f4c1650e2d 0x5743664bf182ca))) (q (q (w 0x2ffe0ab86de97fb 0x8ea361c15d0d85 0x5943924c01831e 0x29605286809823) (w 0x1caa340c1570d85 0x1ac2361c7150846 0x55c3704c1382c2 0x9ac1224c1582ca)) (q (w 0x306617e861c982f 0x1ba260dc25306bd 0x1c46004c1d82ae 0x1adc0c786ac983f) (w 0x2fde14c8bf69843 0x1f9a4b3c8f112cd 0x2fdc19b47e78902 0x13458c4bf78672))))))))) (q (q (q (q (q (q (q (q (w 0x1c1a611c78d1252 0x2c644b34c2582ca 0x67c32b48f191e2 0x259e0fc800a8caf) (w 0x20f258cc2490485 0x63c37e483d85ee 0x307c37e4c278e82 0x2c641b24c1f8e82)) (q (w 0x30a60b2873a9633 0x30ae494804d0f19 0x2aaa616c2430ddd 0x30be20a8aab804e) (w 0x30c635085eb0305 0x2b4a619c1850c55 0x239a569c14d0eca 0x30d62da85b3042a))) (q (q (w 0x4f261bc06502a1 0x2d243774c3980aa 0xd8c56f82491877 0x145c1f485b2987b) (w 0x13ac28b4c3f8852 0x10bc03c4c418836 0x310e08e8aa680f3 0x352622c1cd16b5)) (q (w 0x1952623c0050012 0x8d2624c4750132 0x6e44db4c4b8372 0x8dc0488041002e) (w 0xacc0a8814f0472 0x239e0e188e6936f 0xd8a626cc4b161d 0x50a4dbc365136e)))) (q (q (q (w 0x89c0a14c4f80fe 0xca2113c5a70452 0xcf41b14c5183ca 0x1634427841498a7) (w 0x1d82427c1fb048e 0x69c3c3476184aa 0x2ae614e8ab898ab 0x1fca55acab501a9)) (q (w 0x2f8a62bc11f014e 0x316617482e5034e 0xb9262dc6050bb5 0x6a42a64c5d861a) (w 0x16342d089ce98bf 0x318e22c84d298c3 0x1d2a632c45909ad 0x9a43774c678a46))) (q (q (w 0x31ae11c86ee98d3 0x104c044804b1531 0x2de41ec84129533 0xc4c188818298db) (w 0x31c6142870c98df 0x1672639cb7900a5 0x1444e94c758d1a 0x2bcc35f49d3840a)) (q (w 0x80e4e9820298ef 0x1c121cdc39b0ddd 0x128a387c70f1496 0x3f40a649d388b2) (w 0x31ee176836498f3 0x31f628b87df0299 0x2b4e5e78ad30e09 0x2f3e37b8ae10d99))))) (q (q (q (q (w 0x127a63fc33d06c1 0x16ca640c4b30182 0x3345624c8384be 0x7ce0f98b66990b) (w 0x102a5b3c15d1095 0x173224dc1530936 0x1c40a94c8788b2 0x54c20184a29913)) (q (w 0xbb41b0440389ae 0x140e2818b949917 0xbe01780d30f75 0x104c20a83c5135d) (w 0x2b415347bb8f06 0x32362178516972b 0x91a30fc2af0c3d 0x6fc1bc4c8f8356))) (q (q (w 0x32461e58aa486f3 0x1952649c3b909ad 0x22a404a8473007e 0x53c0088b8512d2) (w 0x14541ca80ff029a 0xf741df49698a2e 0x129c255865e992b 0x32660338406992f)) (q (w 0x326e210841d0cbd 0x128264ec25f06c5 0x96c60c4c9f86ee 0x95e1b1836104ae) (w 0x104c20a839f1065 0x137c51a84e084b7 0x32860b28736946b 0x1b92651c1570d31)))) (q (q (q (w 0x9241b24ca582ae 0x32a61838ba4994f 0x6a44b7852d1099 0x32ae0fc81fb120a) (w 0x276c3ab8a4b0e61 0x297c5d3800b0586 0x13ec019838301e6 0x12f428f84e71312)) (q (w 0xecc0c180b30a06 0x140e22184151492 0xcc1e7805f010d 0x2ba5d3c3ed1442) (w 0xb22656c0f50572 0xd4465680e9116e 0x2c1c58857109e 0xd4620a802107b2))) (q (q (w 0x36a427c33b14e1 0x2407a884f05be 0x1d5c5258bfe909f 0x91c42782b90bb6) (w 0x21c010835100a2 0x1234247818314ba 0x169c417883906de 0x139c1f6825b174e)) (q (w 0x110c20a8a490766 0xa6c3ab4a4b8a06 0x114422c80af0537 0x3b4075800b093a) (w 0x60c5ff80870042 0x12f443583c907e2 0x140c525851f094a 0x110c20a83711492)))))) (q (q (q (q (q (w 0x12f450180f4815f 0x2182076c76903f6 0x1d342ed85dd129a 0x3b426b84590eae) (w 0x60c054809d0156 0x4945ff8127152e 0x219407e8a490766 0x12f428f45038886)) (q (w 0x21ae26d83c510c3 0x25364b28b7f0941 0x1d5a525c2f70e21 0x214405585db129a) (w 0x3bc15d82c70016 0x16c04381430042 0xdc4252851b097a 0x29244358865082a))) (q (q (w 0x262215dc0b30886 0x147c09bc137085a 0x21ac28181830576 0x2be5248443015e) (w 0x49c54b809d01d9 0x286c0c18137024a 0x110c4328a490a3e 0x49e439870081db)) (q (w 0x3bc0c1800b10a2 0x12f41f880870042 0x292407e886501da 0x3b60578443082a) (w 0x214409bc8810e01 0x8407781830016 0x12f41e483f1010e 0x10541b88a49094a)))) (q (q (q (w 0x31ec42742bb8886 0x26241b7848d091e 0x12c12380870066 0x2bc1ec8c6d000a) (w 0x110c28f83ed01da 0x9ac15d81831492 0x140e13382630492 0x12342478351010d)) (q (w 0x2e9c2838a5d1072 0x31ec52f435187da 0x24fc1a889890066 0xfb40c185a70a06) (w 0x292407682bb0a3e 0x98c13580af0886 0x20ba057c24904ce 0x12f428f84fb174e))) (q (q (w 0x98c0578443078a 0x129409b40af9492 0x6145e3823481db 0x3bc4d480ed05d2) (w 0x85c10f800b01d6 0x2bbc04383710042 0x1bbc2218249082a 0x12f430883c707e2)) (q (w 0x262402f40eb815e 0x105404383830442 0x1b7202fc443005a 0x1e5a076c6df1152) (w 0xd8a077c70517fe 0x1c3c1a1810317fe 0x85c10f856101da 0xe2c42b8b3d15de))))) (q (q (q (q (w 0x262441c836f091a 0xf6427383b30492 0x2bb2081c51f07da 0x2c404380fb0442) (w 0x2bc0818a210066 0xfb4308805f0016 0x105422180eb0a3e 0x40426a405f8886)) (q (w 0xbb407780ed01d7 0x3b40758bfe81df 0x3bc07a80bd15a6 0x123c577821f0ac2) (w 0x147c4c4836f09ce 0x21c25e80330c22 0x17c028804b0792 0x17e1d980af0886))) (q (q (w 0x13ec4178b3d0859 0xf141e784bd0a3e 0x17e524844300be 0x2be395810d0e19) (w 0x1852075c97d0ddd 0x11cc23040ed807e 0x5ea077c4a10946 0x2cc40a74103867e)) (q (w 0x32417782f30682 0x4de0a8836506c6 0x24c4192833f0c39 0x2c9431842bb8296) (w 0x9ec15d814d05aa 0xf440fe85928577 0x1ac03782ba86a3 0x4dc1a082f307db)))) (q (q (q (w 0x2d0a09bc36306ca 0x22d43f9442d879a 0x28ca281c009023e 0xf343af451b82d6) (w 0x90c0e287868ac3 0x34c5a6463183f6 0x1c3e2a88ad08dbf 0x102a3cbc083189d)) (q (w 0x58461b483980e2 0x21ae1d988d4909f 0x22a612482530c55 0xa4403b8bab0481) (w 0x1c6c5a5871891ab 0x2ff238dc7150e3e 0x193c399471f82ca 0x25f64f387168c9f))) (q (q (w 0x127a257c4af0d4d 0x2ef44d4c5151582 0x2f40b2814d01fa 0x286e39e8be301a6) (w 0x258a510cbbd0a31 0x1cf43ab8731177a 0xa7c50d80d3017a 0xddc4e94a1b97c6)) (q (w 0xfc61f88a5c93a7 0x28ce044821b0409 0x127a50dc60f1435 0x1cda3ebcc9f0fae) (w 0x1f5c38d4a5d97ae 0x297e27685168faf 0x16e600281210b71 0x279a538c2530ea5))))))) (q (q (q (q (q (q (w 0x279c38e4ac1817a 0x279c3914aed95be 0x30e25a1c0bd167b 0x55460a87a50232) (w 0xb7c0fc8246969b 0xcf45764ba79436 0x17cc3054aed8672 0x35416d80b501c6)) (q (w 0x2f5e50d8005053a 0x1f5a5fec1650e79 0x2ffe29781211022 0x1f5c27088331159) (w 0x130c2368bff139e 0x152c29780d5097e 0x1405e84a51086 0x2d0c2488b4c9067))) (q (q (w 0x183c50d8b650be6 0x2122f9cba70dde 0x2a9c02a81d703a2 0x55460a87a50232) (w 0x210c57686ee9087 0x2a2439b48ad8c1e 0x2f44564a119422 0x31e450d8ba70c1a)) (q (w 0x183c50d80bd1086 0x22b4419860a915b 0xb6c14e829f04f2 0x17cc3068a1b05be) (w 0x22b64f181509067 0x151c25285b90fad 0x16e629880bd0c16 0x1f5e0aa80850f49)))) (q (q (q (w 0x25f40b58a130a2d 0x22420c866901aa 0x14402480bd0fe2 0x7443eb88ad000a) (w 0x16e40c1856d03ae 0xcc40fa81ff0092 0x1bbc2f988330656 0xa7c13c860f174e)) (q (w 0xb6c05e8291053a 0x1cf2024ca1b05be 0x16d43a7456d8a2e 0x14f429c82310a46) (w 0xdc40a8874d0e8e 0x60c20b84190ad6 0x7d40ff805116f2 0x286c05e8291053e))) (q (q (w 0x2e9c37780490c1a 0x1e2c56f453d8a9e 0x288a2dcc753029a 0x16e22f9c1210232) (w 0x14f4377878b817a 0xce229ecba70c1a 0x1f5e0ff80bd18f2 0x8a43eb832d00a5)) (q (w 0x286c0ff83d10b22 0x1bba029c0490c1a 0x2f43068ba70b72 0x17cc20c8c7c8453) (w 0xcb6090811910ca 0x1419c80510f09 0xcb429e85310a8e 0x286c024860f00a6))))) (q (q (q (q (w 0x14e14f80bd05be 0x14e029832b0451 0x2d3448f83a50c15 0xd344218aef17ae) (w 0x183416d829f0656 0x1e9402a8155174e 0x286c3078053182a 0x123c10185048453)) (q (w 0x4ec0fa8b7907e6 0x8a419c88f30282 0x30543d2811900aa 0x183c5d3805302aa) (w 0x1260248a1b053e 0x273a029c3f70821 0xa2a0a0c1ff1022 0x121423641f5852a))) (q (q (w 0x1b345ee86e08407 0x94c2da42298e0e 0xb6e13186ee8517 0x30c2196c39711cd) (w 0x29c44a87af18ba 0x21b44268b2d117e 0x1fdc0c143a5853e 0x20d417443f7838e)) (q (w 0x14160028260891f 0x98602687d504c1 0xfae20b83eb0829 0x2aca0d8c1b10829) (w 0x1e6c192453d80ca 0x12417445b9829a 0x183425687588be7 0x20fc05e84a08f37)))) (q (q (q (w 0x105c45f83710a86 0x2de402887d7886e 0x13c3eb4833853e 0xa7c419833b10ca) (w 0x177c2ff87588faf 0x2ac1728af505da 0x20ce005829f0146 0x6a448282ed1655)) (q (w 0xe9241ac929067a 0x20d441d89490a56 0x21044948219053e 0x18343eb800b1066) (w 0xe9630687e50f36 0x1e6e5bc88650675 0xbaa1d2c3a50e79 0xa7c4ed8ae507ee))) (q (q (w 0x2ac49488410432 0x16ec3f547d795ea 0x20ce0d683870a96 0x20d60138025107d) (w 0x210e20a84190a31 0x22b641a80d3149e 0x106448fc4ad0a31 0x6840d381b112fb)) (q (w 0x1d640b288ad05d6 0xe943068833053e 0x1624416878c915b 0x6c437784171382) (w 0x2ab417681a1034e 0x1ad2416c8350a5a 0x57422286ef0fda 0x34c36684150f0e)))))) (q (q (q (q (q (w 0x20d4456882d107e 0x24bc17688330a5a 0x183439183a5155a 0x18242bb43a58c22) (w 0x20b63d0854b10aa 0x20ce556852d15b9 0x2a5c1a68ac70c25 0x2cb42c4878d0676)) (q (w 0x105c41688331026 0x1414f8023082a 0x22b641a8aad000e 0x276e0c1834d170d) (w 0x16243c6833b1406 0xbac40981a1155a 0x20cc56e8835053e 0x22b417581ad082e))) (q (q (w 0x22b641a8aad053e 0xa7c17581a113b5 0x1bbc413835e93b7 0xcf44ed80d3156a) (w 0x16243c6833b1406 0x20d4003829f1026 0x20b24edcaad05da 0x1eac4ed8833035a)) (q (w 0x20d414f8415082e 0x1c8c55688ad15ba 0x8643b3482d874a 0x1d9c00548339572) (w 0x8645d28c46915b 0x276e6158b57120a 0x286e60a8443172d 0x276c19d811906c2)))) (q (q (q (w 0x30ac19e890505da 0x145a4edc29f0f36 0x1bbc4e08adf0f22 0x9244248a7d0886) (w 0x286c026841906c6 0x48408c8c2b067a 0x60a3c8c29f0f36 0x1e140d18543114a)) (q (w 0x210410c8051082e 0x1e4661589db0f22 0x1e6e420821907ed 0x150c0c18ab704e9) (w 0x1e6c027841715ba 0xbac17281c70582 0x9d614f8c2b0f22 0x1dd43e8854316e9))) (q (q (w 0xb0c0c185d1102e 0xbac3cd811f038e 0x1f5c30287af06da 0x9d414f82e50016) (w 0x1dd42a187ee8ba3 0x24a45648923023e 0x1f5c16181830ba2 0xb940e382750016)) (q (w 0xb9456e829f05d6 0x25bc48245d1853e 0x1e123bac84d15ba 0x68c10287918b12) (w 0x60c55c89051956 0x2c3eb82c71066 0x9d42e888ad0eea 0x81429587909093))))) (q (q (q (q (w 0xb1c42482dd14de 0x2c3eb8ab91066 0x9d42e888ad0eea 0x9d61d2882d0e46) (w 0xb94175879b1251 0x212c36942dd853e 0x90a1d2c0fd0f1e 0x17cc17145d1865e)) (q (w 0x1dd60d0830d0be7 0x22b23c8c30710a1 0x2462b479b9856 0x17e0b8805e8faf) (w 0x11220afc15f0999 0x17dc039444982d6 0x986002826080e7 0x3182224c11b0891))) (q (q (w 0x17dc5ef44cd83f6 0x20ce1c1836e905b 0x29d2424c01d03b1 0x7445e448518242) (w 0x7461c387a7144a 0x912456cb5f15b1 0x257c20949c18492 0x177c2ff495f8ebe)) (q (w 0x2bac5f0840893b7 0x29d605e81509437 0x14ea0cdc19b0ddd 0x2a2639987390c9e) (w 0x1cca052c0a50bb5 0x169c4584aa782ca 0x2ad65e08b8e9567 0x1c4234ac695027d)))) (q (q (q (w 0x1bba55bc6c70606 0x4343814ab996d2 0x4346494ae58e2a 0x224e0e2889295d7) (w 0x145a529ca530e61 0x25a0b1c163084a 0xb6416b8097855a 0x292e52586f0855b)) (q (w 0x2bb637e82f70ea1 0xd92244c4890be9 0x31dc3564aef8606 0x2d36038871c9687) (w 0x2eaa3ecc7d90e25 0x275c2724b6584d2 0x7f412349d789c6 0x26ec55f81a9116e))) (q (q (w 0x162c10e859296eb 0x173c13c87c4843b 0x162e2e185210a5e 0x1c325c7c0cd0df1) (w 0x98c3d24ba58846 0x10141ef8666974f 0x1bae37583628ccf 0xc8c020820b119d)) (q (w 0x8143c64323864a 0x38425148cf9856 0x1d2a070c45912ca 0x15442aa855314da) (w 0x2242536c5b50b66 0x2f325d5c3770a46 0x22e43564acd959a 0x2f260a680cd0de6)))))))) (q (q (q (q (q (q (q (w 0x1bba5e6c1e5064d 0x5843594bd792f2 0x2e4e5c986f497bb 0x2bb25efca550ddd) (w 0x135a5f0c36115be 0x126e03883b90936 0x1cac3a48b4b0e81 0x94c2d94b4b8e9e)) (q (w 0x1ca45d5872697ff 0x21c1394c378e5e 0x13b44b442218442 0x1dbc25584f092d3) (w 0xf9c2bf4c4f8a2e 0x6e429d43dd87ba 0x12f435341c38386 0x189a62bc7a502ba))) (q (q (w 0x1e40078017164a 0x37c11c8151029e 0x1f12007c06504aa 0x233203cc2a10146) (w 0x148c38440df8a56 0x287437d42558e16 0x28760f287888c4f 0x7b22b1c68b0ac5)) (q (w 0x11044134c5d8c86 0x2a7c1754c618886 0x31de0b086ba98db 0x1b02583c30f160d) (w 0x10ec28f4c7d82c2 0x181c4ae44c18982 0xeac1b746078a8a 0x2ec48b43ab9322)))) (q (q (q (w 0xb45c1491788ca 0x13ac0a58b7692bb 0x128c28784ab0216 0x11644b284d709a2) (w 0x116408684d68a1f 0x2dde1fe82749323 0x1fdc08e8b9706c9 0x91412482ed14de)) (q (w 0x1b3c57787449707 0x1d2c57786d09927 0xecc3d28c931042 0x9430b84170882) (w 0xa4413b82e101a6 0x91c0f781db02fe 0x14c445182450492 0x17cc1fe827518aa))) (q (q (w 0x941704c93834e 0x9d44eb84170662 0x32b60d3824707fa 0x1d143678af115dd) (w 0x10642da8a8d1042 0x1d4c57180d30c2e 0x76c649818304d2 0x914124824703de)) (q (w 0x9d462a85311146 0x1d5c0d385f307fa 0x69c5c18cad0766 0xefa546c3fd04ea) (w 0x18be1f082150c5e 0x148c62683470dc5 0xfc0dc862f0b02 0x18be1598237046a))))) (q (q (q (q (w 0xefc35b83e300f5 0x19b40e181c1192a 0x173c22e86230ffa 0x15f40f3833504f2) (w 0xd94159862f03b6 0x26da03dc363067a 0xefe35e81c180ca 0x253a03dcb9700f6)) (q (w 0x76c3fe833508ba 0xf8e29188210386 0xacc1df81c10d6e 0x1ec1b1833d06ca) (w 0x1ee264811d172e 0x82462683e3077d 0xcf419c81db040a 0xb2c1b283630566))) (q (q (w 0x80c4d542098dde 0x1e945cb84fb09c2 0xecc1e2820902aa 0x34165807b13ae) (w 0x2a3437785311146 0x230203dc3fd04ea 0x5340a7820380d2 0x10645cb86a9189e)) (q (w 0x104c07e811d0d6a 0x82600689d7111a 0x1bbc03d82510d81 0x9440e0407b951a) (w 0x1ec35c81610383 0x2c0203dca8d0dde 0x190c35b83450312 0xe1c3758827068e)))) (q (q (q (w 0x204c10486a90c42 0x53c063806500d2 0x1bbc0068319029a 0x4745cb80fd0af2) (w 0x204a104c3cd13ae 0x82403d4345870e 0x1ee1fe8275151a 0x9c01289df0b25)) (q (w 0xd1440989d70a5e 0x8261fe8275079a 0xb40e98291062d 0xc5e01482eb05d2) (w 0xd1639b86470a31 0x12b407b830f0eb1 0x121451080d3005a 0xefe28c84a509be))) (q (q (w 0xc3c07b84910c15 0x2ef41f1c0d3005a 0x15f625287750ae6 0x2ffc159820f14d9) (w 0x1e3c5fd825315be 0xa40c281a70dde 0xd1452780d3005a 0x1d1c28c84710afa)) (q (w 0x1e0c21f83bf081a 0x228c20c84450886 0xefe1fe82750a62 0x2d42bec47f01e5) (w 0x3054069802d1472 0x1e0c1df81550e3e 0x145a1dfc4430e7a 0xefc27380bb182a)))))) (q (q (q (q (q (w 0x106421f84430e7a 0x249427043bf8412 0x47439e84fb0a3e 0x18be1fe827502aa) (w 0x1a0427c802d167d 0x5540b2862f182a 0x1ec1df83fd04ea 0x18be010841489f3)) (q (w 0x1eaa323ca9d1465 0xbb4323878b13aa 0x19b631786ef1712 0xd941768a9f05c1) (w 0x2da430b82670492 0x184433681a7048a 0x13e403d83bf0412 0x1aa61768ca68cdb))) (q (q (w 0xcf412286470671 0xbb41b283610492 0x9c010802505d2 0xefc104811d082a) (w 0x170235cc4f900f6 0x15d41b282491532 0x5cc174887b05da 0x105459f8027004a)) (q (w 0x228c40f860d117a 0xff413a862f0a62 0x1044012848e8c5f 0x123e1768aaa8823) (w 0x1c03d83bf082a 0x2c8437746bd800a 0x18bc1b282491712 0x1af427c866d0d72)))) (q (q (q (w 0x1c0028209077e 0x1ee003800500f6 0x258a104c6090be5 0x1cac3a880bd0966) (w 0x16d456186d30e9e 0x209c0be81d510f6 0x153c20c85bb149a 0x1cc21dfc1ad0412)) (q (w 0xefc3f544f988b2 0x228c2988c550dde 0x1ec1fe827512b6 0x15c440f8574877f) (w 0x15c61df81d50c12 0x16ec2b787750ae5 0x15c45558415074e 0x31dc0e0456f877e))) (q (q (w 0x2a7c5c5859517fe 0x105420c852f0d82 0x223c1fe82750dde 0x1ec1f583d918aa) (w 0xefc0028aab082e 0x6844248ae28ae3 0x15bc139857102fa 0x1ec1f583d918aa)) (q (w 0x9ce0028aab082e 0x7417181d9153d 0x16fc4048ae3155e 0x105420b83d904e6) (w 0x1ec0028aab07d6 0xff413a83bf0a5e 0xa4444b41d98ade 0x69c62a8a6f0fde))))) (q (q (q (q (w 0x1fb43604273800a 0x184413986ef0f4a 0x31f41b2429185da 0xa4413986ef104e) (w 0x76603d81d905da 0xce41d980fd18c9 0x19435d42738b26 0xefe28c8a928523)) (q (w 0x15be3a2891f0e65 0xba417581d5153d 0x164e3c787368ae3 0xd1439d8bf90d99) (w 0x110c38f8a4f0a32 0x1bbc0ec8419088a 0x1b3418185928b77 0x11f45f945938e76))) (q (q (w 0xd942ff874f0422 0xc0c3008bf902d2 0x5a628c851507ca 0x1ec0b4815f0e5d) (w 0x10ac32e897a82d3 0x13a456f8a310b5a 0x5a436586d70da6 0x164c28c851507ca)) (q (w 0x5a6527871f00f6 0x1ccc36783030b59 0x293c0b487450e82 0x2fe436741698e3e) (w 0x1d4a2c9c7450e82 0x2a8436b462f97f2 0x1eda336c7550e5e 0x1dc41ba83e70bc2)))) (q (q (q (w 0x2594129877f1462 0x1b2c36a86d30d73 0x142c03a866d0c5e 0x1ec2c981d902d2) (w 0xf9c3db462f87fa 0x12a4129877f1462 0x12cc336c6d30962 0xc29b85ce8d77)) (q (w 0x38401d810715b6 0x2d9c4db82b305fe 0x11641298adf0f1e 0x1d5439786d70ea2) (w 0xb2c2c9862f0d76 0xff403a8319001a 0x7640b4850b00f6 0x14de0ae86d681c3))) (q (q (w 0x1b2c369866d0d71 0x1d5c578853702ba 0x1d40b4850b01c2 0x2ddc1fe86ef03b2) (w 0x184438f40e180f6 0xf94274866e82d3 0x259428c851506ea 0x5a43088a4f0d9a)) (q (w 0xff436586cf0daa 0x16a403d81d900ea 0x164e3ca896482d3 0x13a410882b70d45) (w 0xd942ff860109d6 0x1d0c39c851506c2 0x1dca2c9c3030b26 0xf94108824d0bc6))))))) (q (q (q (q (q (q (w 0x17fc300847d072e 0x145428c836106ca 0x164c317c72d0e4a 0xc0c03d871f149e) (w 0x57c39d459382d2 0x5a430885930e5e 0x1ec37785bb01c2 0x129c28740e196ee)) (q (w 0x1d54397873b12ca 0x26dc0b588ea82bf 0x128c0a587df028a 0x5a639c845918ca) (w 0x5a425689650ead 0x10541b883b302be 0x1114209802d088a 0x18ba0b4c07b03b2))) (q (q (w 0x1c940b284ad091e 0x104c1d9815f02d2 0x764222841506e2 0x3845bb86ef00f6) (w 0x17c046415f8c22 0x123e221817102d3 0xa4405848b1065 0x9c40e2802f0062)) (q (w 0x123c069808d0442 0x224c13841c5805a 0x886070815f01a6 0x104411082170ca1) (w 0xd941b182ed067a 0x5ac0aa807b0492 0x3840ec815f038a 0xfc465484108443)))) (q (q (q (w 0x89410d833884e3 0x2e1c110808904e2 0x57c03d81c502d6 0x22607081d9005a) (w 0x1dfc2da82b30609 0xd141298adf0f1e 0x1d8a0e2c2cb0ade 0x328412985b502ca)) (q (w 0x88610a8bfe8437 0x86c1a281c515be 0x57c24780890832 0x76407080dd005a) (w 0x25cc1df40898dde 0x110c526871f149e 0x256c03d8419088a 0x6b418b80bd13f6))) (q (q (w 0x1fac0ec8089070e 0x2a7c17140898112 0x2da438f836505da 0x69c4bc82450492) (w 0x31b2070c1d90112 0x69c4bc84430c2e 0x764070815f96d2 0xc1c17040e18112)) (q (w 0x3840698557153e 0x91c4bc824516d2 0x2260ec8089034e 0xfac3c1891507c5) (w 0x21f2070c9fb0362 0x3dc0b587dd06d6 0x12fc3be41c581f2 0x27ec3ba80e1038a))))) (q (q (q (q (w 0x31642f981d9005a 0x2aac06982e5000a 0x1cda10dc089061e 0x2e2c2ca8a2117fe) (w 0x105c38f841907b2 0x1eac30681b107d6 0x17cc555852f155e 0x76403d8005155a)) (q (w 0x1bbc10d80890eea 0xcf40fb8272844b 0xd845a5874f0e56 0xa7c29782790f1e) (w 0x9ce307871e84e3 0x1ec30682710ddd 0x60c176821b04e6 0x2243ba82250612))) (q (q (w 0x86c1d289f680f7 0x60c03d80890c1a 0x1dd411282ed0612 0x22410d82730dde) (w 0x6b4104895a80f7 0x31ea03dc08900f6 0x57c2f982490e3e 0x86c03d81a7048a)) (q (w 0x60a03dc1d90112 0x69c002807b141a 0x288c28a82288113 0x57c64e8a5c82bf) (w 0x1720ecc6c10fb2 0x76405c864d00a6 0x5dc409834f1722 0x73413489791556)))) (q (q (q (w 0x81c50680070112 0x69c122800500f6 0x1fc09d40538e3e 0x91413b86170106) (w 0xaf41748b5702fe 0x18340d3830905c6 0x2aac4098b91141a 0x14c18481a7040e)) (q (w 0x8a203fc07b000a 0x1c7c03f815f177a 0x14c1848aab1026 0x140d3807b040e) (w 0x24d2029c1a7160e 0x714070407f878e 0x6840d6830f01a6 0x1d4a044c01f004e))) (q (q (w 0x1b043898519001e 0x183444780890e7a 0x3e40aa81b10832 0x1bbc0d681a1122a) (w 0x14c01383eb00f6 0xc3c0698b07003e 0x26145928b66801f 0x1b4c386808985f6)) (q (w 0x1bbc006836504a6 0x30ba070c2ed0173 0x2f6c0afc5190832 0x5de03d800f0e0e) (w 0xd0430e8b251095 0x1cdc17d82ff15be 0x26da0d8c00d0d9a 0x30fc32f814d0406)))))) (q (q (q (q (q (w 0x71625384ab14ba 0x71461f8983192d 0x341ab815f14ba 0x57e00780530dde) (w 0x2b7c1b180890da5 0x5dc05c81b102be 0x14c377800f001a 0x14c00780e100f6)) (q (w 0x2f1c626405380f6 0x2e60038a648113 0x38636c8bc11095 0x14e306860f00a5) (w 0x183c029800f0e3d 0x14e1838b98801f 0x2d407984870f2d 0x16410f80870f06))) (q (q (w 0xe0c2624059925a 0xbc0188029016a 0x14c02c81830342 0x5543d2802d182a) (w 0x15f2018c0d3001e 0x144e24059890a 0xc6018871e82bf 0x2cb405580a705b9)) (q (w 0x30220bbc29f109a 0x208a0d0c00b023e 0x2d42051c0a70146 0x15c63941b1800a) (w 0x5a202bc8650792 0x30520b4c443005a 0x28ac37741c58c1e 0x80e06684a283b3)))) (q (q (q (w 0x82612482531859 0xd9210dc7d906c1 0x5fc41b422584be 0x9c612985f88453) (w 0x6ac12285bd0a8d 0xc1601189d084e7 0x15da18bc1ab162d 0x15620ebc3af03ae)) (q (w 0x185a1a2c365115a 0xbdc44543a5888a 0xf1e545858c875f 0x2cb2052c0a50c15) (w 0x58411243c9852a 0xbee17d8b30844b 0x2efa1f1c1611171 0x25426b4411885a))) (q (q (w 0x166a216c107029a 0xc7416a43e787ce 0x122e05f814d090f 0xb5a262c0230f0d) (w 0xc4416442f985f2 0x31c20142c98166 0xae43e2440388b6 0x59e0b38a5e88b7)) (q (w 0x143e20b80510fdd 0xe2c3c2805114ad 0x16361cb83788afb 0x6a403945938b5a) (w 0x6cc20a459b834e 0xe044d941b3848a 0x18be10f8a068b77 0x121e0a6848706c1))))) (q (q (q (q (w 0x90455f862f0669 0xa545b2462f8352 0x20aa326cabf1692 0x173a328c5db0c0a) (w 0x185432c828108ae 0x167446b868d0d1e 0x5410981bf0b56 0x8ec11a8393007e)) (q (w 0x148c2c283e114d6 0xa0612086ee8427 0x16d222bc2070ddd 0x1d5a32cc5fd06ba) (w 0xd6c11a466d93fe 0x13ac3e6466f864e 0x16c42e44e989d2 0x2eea21cc43907d6))) (q (q (w 0x1a3e0a6815101fe 0x1e8a2eec5dd0ead 0x283c0c146a380e2 0x18c60fd898f0c62) (w 0x176445f87f91345 0xd8a151c2a3119a 0x1ae63868793194a 0x75c2bb81d501f5)) (q (w 0x16d41ae860083ab 0x75e258855b0842 0x1c8c210c071029d 0x1aee0b086b68ab7) (w 0x1a9e0b0815d0d4d 0xf8a35ecc5f0ddd 0xf8e39186c11782 0x16d236ac0710811)))) (q (q (q (w 0xeec26b46d796be 0x41c20143bb8216 0xdce1b984068807 0x17b646c85ed10ad) (w 0x1d5a371c7cf0ead 0xa643ab4295852a 0x17ae2f587568533 0x1d5a2ecc5d90ead)) (q (w 0x176c3ab45d78bae 0x14ae29587568bb7 0x1d5a2f7c5c30bdd 0x170c29846eb8f52) (w 0x174e2e987568a63 0xa9a2eac5d50ead 0x118c3ab42a78b86 0x119e233875688c7))) (q (q (w 0x11ba236c5c308d9 0x11a43ab446f8b86 0xa7e14f875688d3 0x1d5a2f8c5c30be1) (w 0xa843ab45e98bd2 0x1cb62e1881c8543 0x1d5a297c5c30a5d 0x211c3ab4739909a)) (q (w 0x1d3e45587568e87 0x1d5a3aac8830ead 0x23643ab478b907e 0x1db63b687568f2f) (w 0x1d5a3d4c8bf0ead 0x170c48147cf91b6 0x1f7e2e188f68fbb 0x20c2350c6a10ead)))))))))) (q (q (q (q (q (q (w 0x25ac3ab47ed8b86 0x20ae4ab8756903b 0x1d5a418c5c31215 0x269c3ab483391a2) (w 0x20fe2e189b8906f 0x1d5a423c9a50ead 0x170c50c48499346 0x36606c87569097)) (q (w 0x1d5a426c9f50ead 0x298c3ab48579536 0x21f644f875690bb 0x1d5a441caad0ead) (w 0x1e343ab486d90da 0x223648287568f1b 0x1d5a449ca590ead 0x24ac3ab489795ea))) (q (q (w 0xa961528756913f 0x1d5a452c8a50ead 0x2b743ab48ab9246 0x22f64a48756915b) (w 0x1d5a45fcaff0ead 0x2cb43ab489d913a 0x23464bf87569183 0x246246bcb270ead)) (q (w 0x2ee43ab48d98b86 0x23ae2e18b5a91b7 0x300a43cc8790ead 0x170c47d48f78b86) (w 0x240e497875691f7 0x2262154c5c30551 0x23343ab48998b86 0x23c64788756919b)))) (q (q (q (w 0x1d5a482cb230ead 0x308c3ab490b9856 0x248e5fb87569233 0x23f241ec83d0ead) (w 0x21043ab48fd8b86 0x24962e18c449083 0x1d5a480c5c31201 0x30c43ab492b98b6)) (q (w 0x1f463e88756925b 0x1d5a497ccab0ead 0x24a43ab49499402 0x24e62e189389253) (w 0x1c6a13ac2750ead 0xb743ab471b8b86 0x1e6e3cd875685bb 0x2a22476c5c311d9))) (q (q (w 0x20d43ab494f8b86 0x251e4a38756906b 0x1d5a4abc5c313ad 0x233c3ab495b92e6) (w 0xf261e48756919f 0x1d5a06fc0df0ead 0x170c05c43ab8756 0x29605287568173)) (q (w 0x1d5a4a2c9450ead 0x170c5ca407980f2 0x5de0bb875692d7 0x1d5a1dfc5c3077d) (w 0x2d043ab45c38c9a 0x194632887568c9b 0x1d5a3f3c7e70ead 0x7d43ab42a38546))))) (q (q (q (q (w 0x17b62f6875683eb 0x1c32355c6ab18d5 0x130c5a747578f26 0x21244b383388987) (w 0x99c13181828f27 0x25ce36283649093 0x1cba4bdc5230b01 0x2dfa4bfc725095a)) (q (w 0x1c224d1c0bd0f8a 0x29aa4d2c70b06a6 0xcb42d849a78aa2 0x246c378432d8b66) (w 0x2ac24d9c70b0e12 0x139c28a49b98856 0x1c1c5b88702938b 0xa1462849d18e1a))) (q (q (w 0x275e4ed85da93ab 0x1f7a4edc06f02a5 0x53a4efc4df08fe 0x13a430a810b12ea) (w 0x32c28c8515071e 0x147a4fac963018e 0x2d409c89f7888e 0x16c03e88608273)) (q (w 0x3ca430c0331312 0x16e02d84bd0272 0x23fa09cc4510bad 0x76c10448ff89f6) (w 0x14ac57e49fb864e 0x110c430808a93ff 0x1702247c05f091e 0x111420981b307de)))) (q (q (q (w 0xfbe0f782428367 0xb4a2fec2f70bf9 0x270a500c2d51626 0xd6c4e6439f873e) (w 0x115423e85c89387 0x24f622c893c939b 0x60a1cbc3970cf1 0x27c1534a1994aa)) (q (w 0x27e19b813f057a 0x1ad2504ca090b9d 0x2f45bd44af895e 0x28ce17b83609463) (w 0x16e252cc20f03d9 0x13ec51c45b985da 0x298e0c28ad894bf 0x16b2532c15f00e5))) (q (q (w 0x145a536c2f7095a 0x10bc6414a899372 0x9d444c846e9517 0x4f45cb489987fa) (w 0x1e3c3864a8d82aa 0x14f42218a4e9527 0x57c3778151093e 0x3c03d86171026)) (q (w 0x29c22880bd01aa 0x1eac527453d8dbe 0x2a66377849f178a 0xd8a54dca4f093d) (w 0x2a6c414813d0fb2 0x31ec171482980ba 0x20a44bc8183052a 0x2a641228a0d0492)))))) (q (q (w 0x354007807b1722 0x282c4b78451017a 0x11bc235848506da 0x2a06ac53d014e) (w 0x29c06a853d81a6 0x2154231836e81ab 0x204c30b83eb0a62 0x1eac35348298a9a)) (q (w 0x29c06a853d0e3e 0x12c027813c81ab 0x55460e84170a7b 0x1e7c505846b090a) (w 0xb7c29688c092df 0x29c23787d5048e 0xb7e06a805107a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,136903090692231),(21,508960090381475872),(23,6752269527285920596103),(24,1008920128266493985),(26,896308694488260742),(36,1121499123834839191),(41,55315034689386229911437448),(43,936862535705043083),(44,7859263322892843270280),(45,557121380504172481232485064840),(47,1013423727491358865),(57,1035928528602734689),(59,1085468127255675049),(60,8523220017003292156018),(61,113812004331655),(63,71032730763038616022532234),(68,4746544391778816612886336520970284),(75,34456525938062699905761286),(77,534854176828936409132123234440),(79,544750443698991235197847158899),(81,1058466322848080019),(82,616567892599378012461369319538),(87,1080983769819512859),(92,6863013050369096867955),(93,121510733349021),(106,7785458353092229783690),(107,12215058583),(108,1098981675721973874),(111,1058472916428152946),(112,119859250921504),(117,1058448728715903022),(118,1751941487941246982),(119,12470512453667898179602),(129,1819487788522111016),(135,1824007880823758854),(136,69823804520032289587585095),(137,27202970889757340920266758),(147,12214075418),(148,123709286916303),(155,355816809846669344),(156,134155586125907),(160,1080993118353318027),(173,436892599530430478),(175,1053944579668435079),(177,53332488609809),(179,53332421509149),(180,8301967166263362986119),(187,1017933375104016498),(188,13282196227155414196269),(189,222104838832168),(196,31131758528153741401669642),(197,544992186337779753),(205,100616656707630),(208,8080516178031825469574),(210,1040455772025462919),(215,8523413684433464967302),(216,1035930730847658123),(217,596757828733772546724802691217),(221,4243233078744281899050),(224,3154378769),(225,56631425966121),(226,16711385121),(228,126455515504777),(232,9150666051477992497287),(234,614090803631881119930512515220),(235,544997682620997665),(236,96767157788718),(244,17531121683048928624328710),(249,129204361732241),(250,824258247879999602),(257,5503500343),(259,1053944579131490442),(260,11409432625),(265,284759156212289103443089768486),(269,102265050824736),(270,1058470170803470504),(272,508950742452002861),(273,1080993117078151307),(274,7583760401),(275,72544293924472767756083348),(276,131953543487632),(295,544997684566941737),(298,8634112156672665083962),(299,1747463179900026897),(301,121510599196879),(304,932345739924955275),(310,8892267487368991449233),(311,1085466478122467473),(312,4464621025927287398432),(313,1085494518957334663),(314,102816619053134),(317,17833685210871661313736710),(320,96768433111086),(325,62129386946607),(327,66523205206033),(328,1080943082922696719),(329,828762948898177171),(330,100617462112370),(332,102816485367922),(333,99517816004722),(335,102816619585650),(336,100617327632498),(337,1117016964952383602),(338,8338874179505261527154),(339,819754100241612915),(340,8523413677836462268531),(342,282267860410764114538807771142),(344,13724918086023686815826),(349,146093548989188213653976989702),(351,134702188298408),(356,75264635128894884081279129),(365,97318390079534),(366,842273745968218226),(367,539805635603276857649027997847),(380,544965794031935510),(381,17833279332955845860466694),(386,127008760848519),(394,136351858475181),(395,9150666051479267565703),(401,262461424392744853085664690216),(406,297139765567851497672801648684),(409,6936818046012461760659),(418,3758546976),(420,2250764014361208225820),(424,1058470171138973835),(425,517972787932479526),(435,129207784300683),(441,27506161809568602593050638),(444,33853797224871843798065196),(446,8486398574354611904646),(459,31737734264651877200789532),(461,12416524334),(463,127008157278374),(464,127008761258150),(465,66498484158208914712928410),(466,1085481319784390791),(468,53198934889711963091337350),(469,1058472920589369458),(470,455612715245090992391564951686),(471,8120623154),(472,72846304000435343800713352),(477,50033282637835),(479,67707889196797712176250902),(483,1080993118353334442),(484,8338910206652945940594),(494,58830449418317),(497,119860593377424),(499,4021867634162894471208),(501,13893214406),(502,23878461900911795373342735),(503,102816149790893),(504,111611974221965),(506,1058470171273437386),(507,842274846687944858),(508,1080993118353596618),(509,102816485187731),(513,6107553811),(520,8670987648569691291822),(528,43433863675930),(534,50032745381907),(538,1013429227197423769),(539,132505379938511),(540,7637875372410832879761),(547,123709286916241),(548,72845861093901949281116299),(555,1053944578527281198),(557,8523229028602338467990),(561,120410819158130),(563,117112149532786),(564,120410684416114),(566,116562393710707),(567,119860928594035),(571,13724918086023686553650),(577,1103511116020621519),(579,265743168031686678),(580,136355885293748),(581,2250768520160596983833),(583,8301967166263631487121),(585,73752592536779443454320793),(589,481935193209692186),(599,1008889889079107600),(604,136349643186265),(605,36271316764167578900299800),(606,123709622419609),(608,8302025738900263403673),(609,75263048690874751508447377),(610,1058448728514551943),(614,8670987630975357657242),(628,1747449987975569480),(632,1837521980522823709),(636,14630674515),(641,8634062628076712738963),(642,126457729998987),(647,1053962173465280683),(649,927820696196489248),(653,65289410557456870878118033),(661,129208120270962),(663,15436898419),(664,15705333875),(667,136349643374625),(670,8117481711128026448011),(671,108807751488354105707266086),(683,98967926169768),(684,3691249678),(685,113252852039706),(688,129207314800841),(689,15053083657681976754216),(694,123151476981792),(695,9150621011626380886048),(696,8597025012095827361942),(702,70730646931628244690362502),(709,8375646064413279936594),(710,33853797224876791600390188),(711,8670987641972487217325),(713,164714113776224859876553575772544569802784),(717,824254950284402785),(719,8892398125847945208020),(721,71032730844111107171762350),(726,4464621025927824343072),(732,6751778579394756608026),(733,1085494517682487497),(737,8892371076209278574706),(744,851283145722814619),(745,134705409581170),(746,124808731189362),(747,134155586912370),(748,134155586650226),(749,134154512908402),(750,124258908258418),(754,6936818045462168944774),(755,162181455118376),(756,136905641074802),(757,136905640812658),(758,9150643533480057020530),(759,136355885252723),(760,136355884990579),(761,1121499123901980838),(764,4464621025927287406624),(765,13724922589073961058388),(766,66528238960695),(771,1080990919330308294),(778,213856219643910),(779,114363102060679),(780,216055242899462),(781,121504155836448),(782,213308745809960),(783,34456636623030742931537938),(784,222652312666118),(785,224851335921670),(786,224853617901608),(787,8634112154473641828406),(788,15717659162145441464860687),(789,11812519982),(790,216057524879400),(791,8523238035801391882410),(792,129205167055002),(793,3187043),(794,3187015),(795,132505044304017),(796,3186983),(799,164380478373928),(802,824256598410469415),(803,70729835076710823032340616),(804,1053968770467258406),(806,8671010159418250674290),(807,8634112177563386011744),(808,7748465774756885626994),(809,222659225526348),(810,3099395317538511470598),(811,1121523314097250473),(812,4464634545523873415201),(813,3252597),(814,222656742391880),(815,224306009833544),(816,3285347),(817,3318087),(818,30830486416546749686562822),(819,262471399174598938029111967814),(820,986403230916870298),(821,3318091),(822,1058472919313989746),(823,2176927492972508094490),(826,100065961238662),(828,3431499767861029175324),(830,409872651369660486),(831,481941791085035599),(832,10470228001),(835,1058466873409667279),(839,6862837339606965526550),(842,66497783078335928956305556),(844,32439351377949),(848,1099002568523808882),(849,481928594797756463),(850,1035943925054292115),(851,10201727009),(852,12416589856),(853,783705507583279118),(860,1080966175620202544),(861,126453501706273),(862,1040455772025577518),(865,8855419053355559501905),(866,136351656902713),(874,43985767284783),(875,508963937866539023),(879,100615582834826),(881,1062978720179241074),(885,842271545871089778),(886,9150639005139001606187),(903,4464621029225151258671),(909,70730646931627689296642098),(911,15033630753),(918,134704335569011),(924,1017928977057505394),(929,1017933926604423282),(935,1117016966630621298),(938,8670811986191574941810),(939,1080966175620202557),(941,508963389251903562),(942,13893189713),(943,13893189833),(944,62125561430033),(945,9150621011627119288416),(946,50031738748950),(947,103366643605651),(948,129206509478033),(949,1008908577555570715),(950,1058473471284658290),(951,6510280784),(952,544999334170386520),(953,3099395317540793450536),(954,1121499123834757255),(955,1058466873409683663),(956,1085496714557874315),(957,9150666051479267770566),(958,119311240388806),(959,544997684231667760),(960,1053962173196869770),(961,116562259992721),(962,126457730384006),(963,129205167055014),(964,463901001410535466),(965,842273746773524594),(966,846779546565165170),(967,62126165450784),(968,100617461899411),(969,6936818041062712983666),(970,13960339527),(971,9150643533480191475826),(972,828762948696744083),(973,6936818045460558168178),(974,50031738748942),(975,120410416398475),(976,1040440377856114857),(977,481917598943272974),(978,15033565217),(979,1044962120431952007),(980,124259109585010),(981,123708951281809),(982,66524144877606),(983,136355885252793),(984,109962371203209),(985,4243124977508542398470),(986,842272098311438490),(987,29017319088589939268976656),(988,1044962122311065775),(989,1040451924674601105),(990,707150362641645626),(991,102814874558598),(992,1013431426891784399),(993,96768768712843),(994,1040432131183337622),(995,1117015865104736310),(996,1117015865104793657),(997,1121496924475826326),(998,213310893555784),(999,1062978720179503218),(1000,1058472920119394418),(1001,1044962120432017583),(1002,127005875364010),(1003,8634062628076712550547),(1004,12483526717),(1005,544997684231585830),(1006,70730278001253119375802483),(1007,990912328773484659),(1008,102816149790859),(1009,842274297670213779),(1010,1117019163707097185),(1011,121510330515570),(1012,1080987070167130256),(1013,127007553347719),(1014,1058469622188712051),(1015,1053962173465280650),(1016,6494024117452704669832),(1017,8634062630277010899082),(1018,8486484158686758821927),(1019,102816753819802),(1020,136355885252797),(1021,1918659564040838266886),(1022,32340684347767820887670790),(1023,544998782736703544),(1024,481917598876090382),(1025,467996951341241270804879163528),(1026,1117021357562339383),(1027,824250001340702771),(1028,1085496717980688557),(1029,136354476007629),(1030,517946396431958042),(1031,463924642386993199),(1032,129207784136843),(1033,129207314800838),(1034,990912328639144083),(1035,12685009069),(1036,11745444009),(1037,517946946456313882),(1038,74962256311735308865028210),(1039,132505044328583),(1040,517972787932512298),(1041,1058466323049865370),(1042,7416487435123968778406),(1043,131951059410991),(1044,571994494623927941041799487623),(1045,990912325082046578),(1046,1080990362527006776),(1047,123709890977992),(1048,6863013045421294633075),(1049,8855495628300301713522),(1050,896319142465953906),(1051,1121520564580032626),(1052,43435675926575),(1053,8633918497494601515146),(1054,4464625533376749035558),(1055,6899902034917157068915),(1056,842273747041992818),(1057,932353981027123232),(1058,62128917250065),(1059,8671010165468249555058),(1060,98967926202513),(1061,56826413437437135541125235),(1062,1117016964818419826),(1063,3154296849),(1064,986391134678147211),(1065,27506161805062804009533446),(1066,127007620407462),(1067,9150602976892477169778),(1068,8634067138824709456076),(1069,34760565358550211042435099),(1070,1117016964482875506),(1071,3357681261970483920902),(1072,68007981018575742002372745),(1073,8486204891527316242454),(1074,114363102093451),(1075,900821639964467334),(1076,32039965665507386935296006),(1077,120402764980251),(1078,1099002566443196530),(1079,43432856961041),(1080,1085487920612253835),(1081,3691249690),(1082,129207314800794),(1083,1085494518957400233),(1084,1017933924591100018),(1085,100616656593031),(1086,8671014676764458287218),(1087,9187487469936544645264),(1088,5906153527),(1089,842274297670066290),(1090,56221766037669437796352171),(1091,1058459725509836934),(1092,8302025743848535433361),(1093,3758546994),(1094,842274297670320242),(1095,8486331036855090659496),(1096,544997684231815238),(1097,74962034734607802572284018),(1098,116010826260627),(1099,1098993770350174322),(1100,7785458347044915789963),(1101,1121523315976364201),(1102,1121520564311597170),(1103,1121511768487010418),(1104,1044962122311254216),(1105,1040455772629557383),(1106,8338770595064497520754),(1107,129206576603341),(1108,11140997169),(1109,8670816494190054449266),(1110,1017916332539568242),(1111,981897982156300423),(1112,8707921672962785788108),(1113,8670983144970466771151),(1114,1053958323832209555),(1115,98416425255046),(1116,43432856993809),(1117,103916399558813),(1118,8670956105778502721650),(1119,1017933924859535474),(1120,1017933374499733618),(1121,27447713802),(1122,224852275478538),(1123,3099408830539973672970),(1124,11878760480),(1125,186368428949510),(1126,124255217016946),(1127,70729097265501268822294642),(1128,1058472919582457970),(1129,8855495625552529318092),(1130,72844680538322124993282214),(1131,9187537021625127215218),(1132,6936818044912748806259),(1133,1058472919582482546),(1134,51132592922694),(1135,15089796983700009967634),(1136,1085496717980950733),(1137,34760528487584460209512524),(1138,58830449516621),(1139,36271648864101102483046444),(1140,1058470172011749515),(1141,6863017558368448749683),(1142,6899902032168378056819),(1143,12012945463),(1144,6936818041062914310258),(1145,1058449279075721355),(1146,63475173277808086433841299),(1147,7785363769252576936051),(1148,56630755082319),(1149,71032472508611137922719859),(1150,8634031105628100214899),(1151,1013430323218956363),(1152,70730241049186286936604787),(1153,9150602976892342558834),(1154,8634067138824910782578),(1155,522480784196984851),(1156,614090803558139179633424580776),(1157,846779546564911218),(1158,7718092819),(1159,1085496717980852429),(1160,1121523315976560841),(1161,1044962122311344334),(1162,136903761952921),(1163,986405429805555859),(1164,6936818045460960821362),(1165,4243233079294842822703),(1166,842273746773524627),(1167,66526963695648),(1168,517970588104065103),(1169,6936818041063652671602),(1170,6863013051470286495859),(1171,120410416431258),(1172,846779546565034098),(1173,1121511768352768114),(1174,75263971181233261386203250),(1175,56524071293057989585592434),(1176,213858702778378),(1177,1058462474557808840),(1178,8670987639222433071242),(1179,33851841631294956146851856),(1180,990912328437964915),(1181,986399382491603098),(1182,98531697509146426612498504),(1183,129206576603275),(1184,1040445877025063113),(1185,224857711607857),(1186,8670956105778502656114),(1187,1121520566325100658),(1188,1058473471284396146),(1189,50031738937376),(1190,981884782043136070),(1191,70730646958599258543751206),(1192,36574212409954727564607520),(1193,127007486197895),(1194,990912328840200339),(1195,986399379404505203),(1196,1044962121035858055),(1197,8523287577596651708530),(1198,65288156192370657376477319),(1199,130306356666570),(1200,114363102470279),(1201,63228026224662),(1202,63228026224710),(1203,842269349062525062),(1204,436899195593687069),(1205,950359589014364275),(1206,9150688574425945243852),(1207,7785458353089746657313),(1208,8375664079363223412871),(1209,1116992773346951200),(1210,517963986671624203),(1211,53330273763357),(1212,100617059377297),(1213,517973337956999210),(1214,114907086069792),(1215,1117015867520663641),(1216,70730204169238078947467402),(1217,224854087524358),(1218,213308745850927),(1219,222657211752454),(1220,123709890822301),(1221,1639371844329545772),(1222,3099395317540793491503),(1223,102816485294234),(1224,63228026110011),(1225,119861331779730),(1226,1035927981598785670),(1227,32039412254177976394047494),(1228,109413152407687),(1229,120960977551507),(1230,1044962122311000233),(1231,71032730812578762820239498),(1232,71032730812578761746538634),(1233,8523377644640859275287),(1234,70730646787462470421659686),(1235,4464630041924447559718),(1236,8080367511959618453526),(1237,544755278406032920444406988938),(1238,50029926785038),(1239,1040448076048335047),(1240,127008761233447),(1241,579425458483194323611368767535),(1242,114363102445643),(1243,26391433445390),(1244,4169401056007138213937),(1245,1040432681274695830),(1246,65288783381671362860073107),(1247,8892339564757392293904),(1248,11745411121),(1249,34758794281953105491124257),(1250,121502545149984),(1251,8855446083207043825808),(1252,517946396499173414),(1253,113259898847265),(1254,63228496027733),(1255,8855495625550381531290),(1256,72543814246066556087255072),(1257,517970588103991318),(1258,4243233054552609906714),(1259,7748434218219788238904),(1260,8486511180284925698087),(1261,43432454307847),(1262,1040450824827379878),(1263,990912329109028979),(1264,129207784546474),(1265,113259361722383),(1266,56630218186766),(1267,43433863675926),(1268,5906251831),(1269,1080966175620202523),(1270,1085496717980573866),(1271,508960089509019662),(1272,164378196393990),(1273,824256600088977543),(1274,4243188036150737035296),(1275,8302025743848803926161),(1276,986399381686542483),(1277,508939747201523738),(1278,1040455772562309254),(1279,1058472918575865970),(1280,88859811129698100147765288),(1281,102816753819818),(1282,23575750664013640577925126),(1283,842274846889312426),(1284,8523143422819378454578),(1285,121510666330258),(1286,837765749569536138),(1287,102816082665626),(1288,1080987069696835665),(1289,119857237205085),(1290,833266548525547670),(1291,481935193277063238),(1292,128105185665196),(1293,8634112174262502154254),(1294,3948067134974747607087),(1295,1058470170803527855),(1296,83569393926176),(1297,123159933321309),(1298,127005405601927),(1299,96768768680071),(1300,788223404620783751),(1301,96768768532615),(1302,1058466873409249419),(1303,544997684567400496),(1304,6751724529600480600078),(1305,66524480462880),(1306,8117553796211801292946),(1307,481935743771074586),(1308,990912328639144093),(1309,486447590205251631),(1310,1121523315976298665),(1311,5030631863957386563715866889134251),(1312,8043735295270669844679),(1313,1121524412602171542),(1314,981901830581215370),(1315,129207314809039),(1316,123708951314577),(1317,1116994974383554617),(1318,1117024664621293736),(1319,136354475475033),(1320,1080981022584717456),(1321,128657490829387),(1322,15637799081),(1323,1053962173465305226),(1324,10994750418568285085706),(1325,1008921775722152029),(1326,1080987066072694873),(1327,1013430326775996573),(1328,927841582420713487),(1329,11207639095),(1330,70730646787499860863950945),(1331,1044962118284271751),(1332,120410617364573),(1333,517972787999858726),(1334,544997683828809760),(1335,842274847224881318),(1336,16106528815),(1337,11812593703),(1338,10133700622),(1339,15436726343),(1340,11409866798),(1341,70730646931628244690092166),(1342,96768768565387),(1343,9150666051479267508390),(1344,136354877808745),(1345,8707921672960638042284),(1346,16322417233370934451429382),(1347,32437740740622),(1348,34155733486840922534977568),(1349,62129655521297),(1350,8117261028148343046177),(1351,129208052998283),(1352,8634098664021563957402),(1353,8855274856800871374880),(1354,481939042305957930),(1355,981870491076845706),(1359,842273747646120104),(1361,544999334170386488),(1362,990912328102273181),(1363,126458870415393),(1364,132502896590993),(1365,109413756493959),(1367,6899911046515666509959),(1369,72544220164525770350887084),(1370,1053962173398073436),(1371,1116994972370288697),(1372,102815948218414),(1373,1080993118353236138),(1374,120410617364555),(1375,1040432681274720431),(1376,83018429882400),(1378,517946396499173398),(1379,136901614297260),(1380,846779546028318867),(1381,8486430115490425069607),(1382,119859250954267),(1383,8265123242997524987979),(1384,468430990793433135),(1385,981886983817396246),(1386,12215058455),(1387,9150620988537844391975),(1388,3758546982),(1389,151044402599570505968350543878),(1391,62126433886240),(1392,4026982425),(1393,6899911046515666370695),(1394,981897980947316763),(1395,1008919572671488015),(1396,43433930907686),(1397,481935193411280955),(1398,1117024661197946937),(1400,126454038577185),(1401,66524144861216),(1403,25840670949393),(1404,409860004838113297),(1405,58827831894033),(1406,129207784399023),(1408,90068884532268669761585190),(1409,1058470171944280203),(1410,544988886527975456),(1412,1040432681274515591),(1413,6863017558368784269427),(1414,1040455772629491847),(1415,252556090431459955862663413800),(1416,1085494518957334697),(1418,9150666051479267631279),(1419,9150666051479267565734),(1420,96218676396064),(1421,508966138500849741),(1422,129204428857483),(1423,1058466873409659027),(1426,213858971246598),(1428,127008760971369),(1429,6510051384),(1431,123709756661965),(1433,481918149437308975),(1434,297140369956974325943637475368),(1435,1675403390463221812),(1436,1000292125991859179243174199336),(1437,222654258888719),(1438,113252852039702),(1441,9150404794860177719312),(1442,1062978718233125037),(1443,12027736552154121953286),(1444,127005875372207),(1446,1080977167783157775),(1449,1639371844329496620),(1450,123314861323729655803740198),(1451,103916131229862),(1452,234214121812410383),(1454,1116992773615460380),(1455,3288653839),(1456,27203745788116975902408719),(1457,1824007880018452495),(1458,132503232192687),(1461,436899747497205792),(1462,463901001410535438),(1463,1040455772226789511),(1464,508960090113040416),(1465,1116992772810154000),(1466,8671010147324763955334),(1468,114363102224523),(1469,6752183897313234911246),(1470,2250768515762013560846),(1471,119858981978135),(1472,6510018608),(1474,436899196801646618),(1475,119857237680263),(1476,131945153814560),(1478,986391133134340230),(1479,126456051843095),(1481,981886985562406939),(1483,10470162465),(1485,986374640459923590),(1486,2147696659),(1487,544997681010171936),(1488,8855491099955487432747),(1489,252556090431464459462022324230),(1490,8855274878243026100282),(1491,1008903635055517729),(1492,8634098644228005576842),(1493,4464630041924447559759),(1494,851283145454321821),(1495,1117005969499996217),(1496,75263491412736369298186390),(1497,119859249938446),(1498,927843781712404495),(1499,53330273607702),(1504,14631256091),(1505,9664061455),(1506,8043618164836046995478),(1507,128655343083563),(1508,927841588460388378),(1509,1058470170803527819),(1510,481918149437284378),(1511,1008906382290452540),(1512,1040455771018895529),(1513,986402131471908998),(1514,9664323599),(1515,100616656527406),(1516,1080972771884539985),(1518,119856431841313),(1519,15637749806),(1520,9150666024530091565088),(1521,842273747645841542),(1522,74962256293718160435437736),(1523,1117015865373171770),(1524,123159127375905),(1525,15033376857),(1526,128650578813027),(1527,79172421296209),(1528,128657893703713),(1530,1053944579131260967),(1533,62125561430054),(1534,1835041),(1535,62129655382063),(1536,463901001343385614),(1538,16644964449),(1539,6936818045460759527558),(1541,71031291808897980798419078),(1542,66526963793952),(1543,981870488794701856),(1544,123159932780577),(1545,113259361976353),(1546,15033663521),(1547,132502896558225),(1548,1747463179698798632),(1549,62126433959983),(1550,1277985),(1551,72544035498868367010684970),(1552,8486322008206566809616),(1554,123157785034785),(1555,8855473083357954695207),(1556,136354475212833),(1558,11812552750),(1561,11811536935),(1562,2434168957717639150333346605039656),(1563,614088990132480194011349073999),(1564,66496823744058005491163275),(1565,127005875372078),(1566,1040432126820319264),(1567,508960089374588960),(1568,436899196936232992),(1569,8080516178031825715357),(1571,10201784459),(1572,28110587807869520008265734),(1573,256731570193645609),(1574,252556997199629658077849288746),(1575,1837521979650080797),(1576,481917599077490714),(1577,12683968544),(1579,977393278989377552),(1580,6899911046515867697290),(1582,14905446625006609326090),(1583,1040455772025577647),(1584,1013424829015400495),(1585,63228093358106),(1586,63228026109978),(1587,9150638968851158327395),(1588,132503030800430),(1591,136901614207129),(1592,8855274888140710928435),(1594,1747458235386396716),(1595,131951059927073),(1596,10402136086),(1598,1179681),(1599,12684034080),(1600,8120844313),(1602,63225878478903),(1603,63779392675890),(1604,43433863626774),(1605,12415631392),(1606,508960090381090833),(1607,127005338452103),(1608,8670960626971792859293),(1610,12175256457150223441930),(1611,224306882355276),(1612,43985767317521),(1613,1837530776011939919),(1615,56630755057686),(1616,131956428636193),(1617,3959881757),(1618,131951865233441),(1620,101717107900569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563651,get4 s2563651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4c29e816b1789 0x25bc05e82df0dde 0x11ac2428a0b188e 0x105c05380d51132) (w 0x128a06ac0d50f3e 0x2f41b882df88a2 0x5ac61c40d581aa 0x222622188888f3f)) (q (w 0x110c63080651685 0x1fdc347862a9133 0xe6c0c1468f8452 0x1ba40a8868f1132) (w 0x3ec4d58315172e 0x110426e84850a3a 0x1f0421a84430252 0x2f430b841707d6))) (q (q (w 0x74011800501ae 0x35405380db004a 0xdac43f43158c1e 0xfac18a861708da) (w 0x35405380db004a 0x110652a8572886b 0x182c103831114dd 0xa9a220c0050882)) (q (w 0x23b441d82050302 0x1a5460a8b88840b 0x182c17680e50622 0x1d246138a6a81cb) (w 0x5540b5828b10c6 0x15cc4d9831301f6 0x1bbc10280e50a9e 0x121421a84450882)))) (q (q (q (w 0x2f4236872d06d6 0x204c00e8023000a 0x137430b8419062a 0x35c48a841709b2) (w 0x29c06d802507d6 0x2f0c0a840e581aa 0x19e2102c7a50dde 0x26a461f8479025e)) (q (w 0x13242b6814d06c6 0x1b043a9825f0e7a 0x1e0c21b838d0f4a 0x2f4072846306de) (w 0x185c20c83eb062a 0x36c012841709ba 0x1d62072c0d5014e 0x16fc515412f97d6))) (q (q (w 0x4bc24f428b8c2e 0xc540728451017a 0x36c01280231052 0x12ea072c0d5014e) (w 0x13441f485510aa6 0xc462d985b5093e 0x2a3407d816d15a5 0x9dc095805d039a)) (q (w 0x28ac12384c5042e 0x740118005017a 0x30845b982d680bb 0x174377884f0d5a) (w 0x8c33684850c1e 0x1420b836d07b2 0x11bc23580db004a 0x39405389931416))))) (q (q (q (q (w 0x17605e80d501ae 0x36c02e844f0c2d 0x11ac1b6836b01aa 0x81202ec0a701ca) (w 0x17430880bd0516 0x17606a80a701b6 0x3ec0b58a230a2d 0x5944548b8105da)) (q (w 0x10643a9801d0046 0x22a4188401d8c2e 0x7439287330e6e 0x10641d983d90cda) (w 0x114405e8617082e 0x3740128023000a 0x1214238836d08de 0x282c44483a508d6))) (q (q (w 0x35c072805d1326 0x7606a80a701b6 0x121a02ec3b3082d 0x2f1c3b040d585ee) (w 0xbb417140d78ea6 0x37626c8a0a81b7 0x1802072c7f90bb5 0xf2c3ef412b825e)) (q (w 0x2cc09d420586da 0x30e06182f88517 0x11cc04c88cb08c1 0x1bc1bb8c9f0946) (w 0x2660a8814d0076 0xcf41ac88ef066d 0xc461b9840885f3 0x6041848aaf0be5)))) (q (q (q (w 0xc562d08b448627 0xc5618a80770305 0x208a134c2690489 0x2f400e814d01fa) (w 0xe364798c0686e7 0x302a1d2c9c106c9 0x10260d38b03171a 0xc4e18987750305)) (q (w 0x20741b5846b0f2d 0x10d600386110c1e 0xda4419841507a9 0x183c1b38577149a) (w 0x19b43b681cb0c22 0x110621a852b035e 0x183c40e836b0f2d 0x175c2ee82bf13da))) (q (q (w 0x19b43b681cb0a56 0x183c4f6881c857f 0x14ac1b583c90306 0x1104336876d0396) (w 0xafe00482bf08d6 0x167c2bb83691065 0x87414a889d0f52 0x14ac15f80510f9e)) (q (w 0x1104336876d0396 0xa840c0885c857f 0x14ac0bb800b0402 0x19b422081a9086a) (w 0x2a100c60f057e 0x1a82227c7a90542 0x1b8c4f0859f12da 0xafc227860f0402)))))) (q (q (q (q (q (w 0x14ac3b684350882 0x11ac30787968403 0xdbc1c083d50012 0x80429589e111a2) (w 0x2c1e8887c857f 0x5f453f8577004e 0x18441eac52b0b4e 0x8044f088d10dc6)) (q (w 0x183c29582bf06d6 0x90c0be8908886b 0xa8430885a71576 0xdac4f086e3086a) (w 0x183c29582bf0f52 0xafe1c089328487 0x10d63078a410f2d 0x14ac15f88b106d2))) (q (q (w 0x267215fc7cf0402 0x28fc44281831432 0x2c30782a10536 0x22c430883870eaa) (w 0xafc1b5836d0f52 0x80429587cf00a2 0x1844419429b8486 0xa6c2c3836d057f)) (q (w 0x10d4100436d8486 0xda415f420186da 0xafe121829b0b0e 0x161c15f895f0401) (w 0x8061b682430536 0x90e0bf856b0be9 0xa6e035810b029d 0x248a134c19f04d1)))) (q (q (q (w 0x1a9c1b042bf975a 0xc2c0e681d3010a 0x1efc441818305da 0x4c409a834b069a) (w 0x8fa042c78d067a 0x13ec28f413184c6 0xf341fa8a46826b 0x2abc005423f91a6)) (q (w 0x48a131c1ff03ee 0x2b2a091c4e31336 0x312424f436d80e2 0x2b6401d809687eb) (w 0x25e439855905b2 0x10d628c8bef0ea5 0x288452e842f095d 0xd6c5444435886a))) (q (q (w 0x96412e834909da 0x11061b8888086b7 0x113e38e8baf0f1d 0x1872230c5590df9) (w 0xb5c1698931055e 0x934230823100d2 0x1bf45f08af30496 0x2ea2230caed0ea2)) (q (w 0x5dc3c581150a56 0x11be069890b1252 0xd940368231012d 0x532239c0cd02a2) (w 0x321a25dc15116c6 0x199226cc2af056e 0x12ac01d8107002a 0x258c0a8814d0946))))) (q (q (q (q (w 0x237432a44dd88b2 0x102c26884d70076 0x116425884a910a6 0x154e2dc83608a3b) (w 0x13a22b9c425123d 0x107c14d85879262 0x285a2cfc5190a2a 0x143628684e90722)) (q (w 0x18c22d0c2931615 0x23622d3c87301fa 0x273a2d9c34d03ee 0x7fc468852b009e) (w 0x16fe3ab83608b73 0x1ae4193822f150d 0x32943ab86e50e1a 0x2a1a2fac0fd045f))) (q (q (w 0x9fc10581bd0c52 0xc9419385bf0d72 0x1d5c372870d029a 0x23c4377427f994a) (w 0x18a63078ca08b7f 0x100625084010a31 0x81a13fc9eb04fd 0x2d6411a46658352)) (q (w 0x148c3a4468f9002 0x16e430805a8d73 0x23e2371c35d1385 0x106418844cb8996) (w 0x30e0c780c28dcb 0x1bba396c4a51101 0xa843e547558382 0x214420475781a2)))) (q (q (q (w 0x6060c085b2810b 0x20c20acc15912d1 0x17d437745b3835a 0x1f6456f45f584c2) (w 0x46c60e85f50ec3 0x98437783fd04ea 0x17d421b84128beb 0xd8a2fac463079e)) (q (w 0x1f3e0a7877596fa 0x1d7a409c3cf124d 0xc94389475f879e 0x176c13c87d901fa) (w 0x104c1f9836f091a 0x46c51a875f079e 0x17d41fe82750012 0x18443d243f39026))) (q (q (w 0x17d657b86c0891b 0x46c1308b970dde 0x24438895701fa 0x29f21f9c3f3079e) (w 0x2b7c117475f9192 0x1d7c37780fd07e6 0x17c04543f38fb2 0x30545cb86810886)) (q (w 0x11e02383f302aa 0x249a13bc92504ed 0x204a023c3cf008e 0x204a023c0470236) (w 0x3d2023c0470242 0x11fc242805910ce 0x204c08d8c1c879f 0x1d7e07e812687e7))))))) (q (q (q (q (q (q (w 0x11e023881307e6 0xfce0238b1f0015 0x237425584a70cf1 0xde23b7c5170ede) (w 0xd9420f82b70422 0x247c2ff86011656 0x1c0417b837982ca 0x3cc050846a9027)) (q (w 0x111c0198c1d026a 0x5541b781610d82 0x2ac09e40a1897a 0x1b04016807d0016) (w 0x121428f8c1d02c2 0x554050848100b2 0x8241af407d897a 0x74c0c1833d0432))) (q (q (w 0x3cc161814305da 0x124c02d875301ea 0x307430880b50a02 0x31f403e84bd02aa) (w 0x307402d808680fb 0xdbc63e84470066 0x1a8c377403382aa 0x205c38982090e9a)) (q (w 0x1c8c2c882c1069e 0x89c0a18119009a 0x14f43cf80f51112 0x2d4280805b0ea6) (w 0x12f40aa8c1d0c22 0xce63e803300fa 0xcc03ec15d0db1 0x15fc10781e88067)))) (q (q (q (w 0x1082050c3b9152a 0x9d456082dd01fa 0x183c449413d8e26 0x98c1a6834b0306) (w 0x223444187e31232 0x47423741d3810a 0x86429689291232 0xc2c42e818303ee)) (q (w 0x2140e9830f060e 0x59460e86d90e7a 0x233a0e9c29f02ba 0x4f437741e998fe) (w 0x8240f7862e8413 0x1c4c42b852d053e 0x8660d483a4841f 0xbb410781e90a5a))) (q (q (w 0x281a0f4c71310ae 0x1bbc0fd8335102e 0x7a4389829f027a 0x7a618c8208827b) (w 0xa7c441879b05c9 0x24bc63c88408413 0x7a414f82e5017a 0x7bc63f8334841f)) (q (w 0x4f4184830d0306 0xa7c18c820f05da 0x279209ec1d303d2 0x74e212807517aa) (w 0xbdc2ff85c705a9 0x83e200815083d3 0xc92113c1a9182d 0x60a185c361100e))))) (q (q (q (q (w 0x285412282e9039a 0xba40d38005141a 0xbea1a7c1a70f0e 0xd0436c814d05fe) (w 0xbec3078ab685f7 0x924006836306ca 0xd3c06980bd048a 0x34c03e81a70f0e)) (q (w 0x27ac11742fb869e 0x23e42ef8138845f 0xb3c0a641398ee2 0x2bc43942cf864a) (w 0xa9629582a485ff 0x318a1a7c81b0e01 0x84c4bd440189ce 0x11be1bb840a8427))) (q (q (w 0x239a240cc710df9 0xd945b882b30732 0x116c4dd439986c6 0xa6c582858688b7) (w 0x101c1ef85168a03 0xdec20545878836 0x1854274440b80de 0x101420380150722)) (q (w 0x101614d8107099e 0x24c42cf84b50f99 0x6dc49b44cf8536 0x2bcc3d6833f0682) (w 0x1084377459f9466 0xb0c15c85da8b8f 0xb0e0e886ee8573 0x7760ee81e30ff5)))) (q (q (q (w 0x1c1a0f1cb3b02f5 0x16d2351c7350f46 0x7342ab47719502 0x104a123c245048e) (w 0x73c01b479f8f06 0x2b1201bc0870116 0x1872043c81b06b2 0x2aa4377408b84ba)) (q (w 0x207607e880c900f 0x2dca414c26b0ddd 0x94c4db483382c2 0x55402c846a909f) (w 0x1fac1c3898090af 0x18d41bf4861800a 0x2fd416c437f8f9a 0x218e083814c8f9b))) (q (q (w 0x219e009801506a5 0x21c602080430b09 0x312a43fc28505b1 0x126446f4885837a) (w 0x9943774499818e 0x7be0f786ee9127 0x1bba44cca0f0ddd 0xd0462646578cae)) (q (w 0x232e1a083629163 0x1bba467c3170ddd 0x2c6437748d38b4e 0x18c631886ee91cf) (w 0xafe15f834d1245 0x1bba0f4c1e9093d 0x27d44b248ef93fe 0xec1f283f491e3)))))) (q (q (q (q (q (w 0x54428a838f002a 0xefc39284a1029a 0x118c4a343bf92c6 0x24f431a84e887eb) (w 0x145428c8965071e 0x53c021846e89d3 0x107c47c87b300d6 0x145428c80cb11ba)) (q (w 0x1bba20fc377193e 0x188431e4635943e 0x1c920cbc19711e7 0x265c0a7476b8ed6) (w 0x2f92484cb8518ca 0x33443f42a98552 0xddc46e88e290ff 0x23c2471c02b0846))) (q (q (w 0x230c64b48f1895a 0x13a627484dd170a 0x1952132c26507dd 0x24341de89e500de) (w 0x1d6c21188e311ba 0x1eca1dec02b06ee 0x10ac28c43ef987e 0x1c044a587128cab)) (q (w 0x1c042d3875b8e62 0x514200851e8b4f 0x5544b284a3094a 0x25d43ce440188b2) (w 0x1bdc3788b9309d2 0x21cc26e876a9187 0x26ea461c8c3019a 0x12b44a848e3848e)))) (q (q (q (w 0xd9440286fa9217 0x45c47a46fb8b0a 0x23d623482a101a2 0x83a48cc0cd0e01) (w 0x179c5004925895a 0x126624c8c968bcf 0x238a494c35d15b1 0x135222dc1a908b6)) (q (w 0x116a1ffc51707fe 0x1c4a471c14d017a 0x24be39888e3021a 0x1c443788b05099d) (w 0xa142cf44cf9882 0x1d6428087008b3f 0x1cf40a7814d07fe 0x6621ffc92f1782))) (q (q (w 0x18ec2af85e10bfa 0x188c30c868b0cbe 0x20e2280c24d002e 0x19ac31083c30032) (w 0xc8611d83211672 0x317c1d082730711 0x1c1a1e1c52b0352 0x1c45d944cf899e)) (q (w 0x1cc45fe83ff0dde 0x184460843ff8c22 0x31c4348c648abf 0x1e74034806d18c6) (w 0x104a2fec10d0eca 0x31941d984e9137e 0x14cc3ce806900ca 0x156c377468b821a))))) (q (q (q (q (w 0x2b94499c8e310d3 0x1a2c389493d87fe 0x24f41ff892f0dde 0x1844461468b8c22) (w 0x1a2e1ff85330d16 0x95c14783410205 0x17d2081c6150c42 0x192a12bc6ef088a)) (q (w 0xabc146c28d1676 0xffe1ff8722851f 0xf441e488db0305 0x1db21e4c52b0012) (w 0x1ea41b783810aca 0x243c1e4800b0542 0xf2629588771146 0x8662e182ed0431))) (q (q (w 0x3144216828f1799 0x111420983b3021a 0xb2c3ce8afb0d82 0x1c4c10c86ef0e9a) (w 0x86634583ff0792 0x864147c10d024d 0x2fa210cc7310e26 0x18445fe43c98c22)) (q (w 0x6ca10cc21907ff 0x9ae222826b04da 0x4342e3810d11c5 0x7941e0842c8acb) (w 0x108447186ee8783 0x17d6498861c8b8f 0xd0419f803d04ba 0xca409b879d0eca)))) (q (q (q (w 0x1bfc3a88285064a 0x97415d4325821a 0x1c4c2b287228c97 0x236e10c87528d17) (w 0xd04380864b15e5 0x1e74035806f069e 0x1c4c086832511b6 0x1cc439182190d16)) (q (w 0x97c21785f8864b 0xff429984dc8bf3 0x24be22d86ee8c97 0x192c05e814b109e) (w 0x1bbc03484e88c97 0x192c471814f127b 0x1c3438383fd0a66 0x2d241148b0a8c97))) (q (q (w 0x89437782ed0352 0x8a638686af0382 0x14c44a5c5890fa9 0x1f624a8ca490552) (w 0x1e3c55b8171091e 0x30f411489510dde 0x864382864b0e1a 0x238c49e4229864a)) (q (w 0x4341fe85330f3a 0x24f60f28c4c8c97 0x94c2fe82fd0682 0x238c377878f15be) (w 0x43416583fd0a66 0xc9411487530eb2 0x1bf2114c7310432 0xbfe114821905fe)))))))) (q (q (q (q (q (q (q (w 0x1c4452585ad0e0d 0xff429988c28bfb 0x17f24a8c229064a 0x29b437a45fd97ce) (w 0x1cbc395895f8e4a 0x2546114821912a2 0xdc4101c4590405 0x8943578443082a)) (q (w 0x254417f86f11496 0x8a414783250452 0x273427a42298e62 0x188c33b86850a4a) (w 0x5407642ff8c2a 0xa2425181530cee 0x27342e780bd09ea 0xf7c15485210b16))) (q (q (w 0x434631845909ae 0x54254837e81db 0x128c4b181530722 0x116426b83df1912) (w 0x11417f432598c6 0x32c06382370f46 0x1bbc12983250292 0x135c1ef875901da)) (q (w 0x55c0b2821918c6 0x236c389810d08b2 0x11639885330452 0x334389810d010d) (w 0x1cbc17b8ac4810f 0x1c0406680870e0a 0x16d2022c229008a 0x2c52043c4230732)))) (q (q (q (w 0x159438840ed8a56 0x101428b42298e42 0x1c1c21185c716e2 0xf0459d42ff8aca) (w 0xd040bd8b0f0cd6 0x94c03482fd0602 0x2e14377878f15be 0x2b9438b879d11c6)) (q (w 0x14cc11482ff0e06 0x247c39742298596 0x8a611487250d86 0xb5425a82af06b5) (w 0x2dc42678af306c2 0x292c38386f10e22 0x247c06686fe85ff 0x22a1adc7650846))) (q (q (w 0xd944988341067e 0xd6c3e486f706c2 0xbfc3ce876500d6 0x22e10c88db0452) (w 0x1c8438b8a6d0de5 0x86446d82290116 0x22c4af872e8117 0x22e46d82190452)) (q (w 0x23ca114c68b0e61 0x187c16a8a010192 0xee412c825d085a 0x1c2c5798a33173e) (w 0xa6c38886f11496 0x8a43988723051e 0x14cc46d808b0402 0x31c3fd408b808a))))) (q (q (q (q (w 0x1d9417e83010682 0x94c3e7806d00d2 0x238c377878f15be 0x1d4c389810d0eb2) (w 0x1c32114c7310432 0x1f1c2d642ff8bfa 0x187c445435b8dee 0x1abc52483b3085a)) (q (w 0xd84112825904ba 0x292c38685fd15e6 0x11410c87110de2 0x8a414782290116) (w 0xbdc5bf84868117 0x22c382872f0dea 0x2784457408b8452 0x6140ed864d11a2))) (q (q (w 0x94c0388239046e 0x3b45f487370dde 0x8a60b282010a56 0x1546238b570515) (w 0x1f5422d8849009a 0xa2e0d48245040e 0x3074114815507c6 0xa3e10c808b008a)) (q (w 0x1bbc3a6849b0e45 0x1c4c0868229051e 0x1cc404580450432 0x614003864c8453) (w 0xb5413c8ad91182 0x114100852b0f92 0x285a147c701019a 0x11d464d89d7092a)))) (q (q (q (w 0x1ac575862308a2 0x1c8a1bfc723156a 0x4c1bf439980e2 0xb5456c82790506) (w 0x1d4c3a6875905ee 0x114389810d02a6 0x8a41478701019a 0x1cc410c808b02ca)) (q (w 0x1141008bfc8453 0x12a43db428f8116 0x18042da85970962 0xcfc000855d049e) (w 0x2f3433783590682 0x1bbc12981e518a2 0x1cdc3b58bf10516 0x14cc6128c290f4a))) (q (q (w 0x11460e81550432 0xff4045816102ca 0x614782290596 0xe0401b804b07b1) (w 0x1eac24784390826 0xde63e84430fd6 0x30740aa828f0002 0x81a000c2290116)) (q (w 0x1161158a050072 0x1a40c3834104f5 0x4c02286ef1836 0xb541418ad9030a) (w 0x1cdc3b587c902a6 0x3340b08165184a 0x55401b40458e02 0x41478045183a)))))) (q (q (q (q (q (w 0x864045822907fa 0x58c435815a8003 0x1c1c35785c700ce 0x2aac3d340378e06) (w 0x16840fe800b0b7a 0xe9417687d5048a 0x140419040458352 0x9340a88109020a)) (q (w 0x2c142c384210496 0x1ad435886bf0097 0x1bbc4f187cf04a2 0x13242998037008a) (w 0xde2d480010af2 0x1cf43ba804b0e45 0x1bbc49980458732 0xdc3898759044e))) (q (q (w 0x15e400084c90a66 0x2bcc38040378b52 0x7aa045c7590097 0xa141d7415b93e2) (w 0x1c4c3ac81638e02 0x108201bc03703d7 0x252c1544045808a 0x241a10cc0710dde)) (q (w 0x197c0a680950bc2 0x18743128b250c2a 0x10ac03680690682 0x2b7c17e83010852) (w 0x8a63c78271109e 0x184a127c42304e1 0x9742f34037806e 0x3062128c341067e)))) (q (q (q (w 0x9341258379164a 0x83c21087cf0196 0x1bbc107c4ad00e2 0x1c4c29987590786) (w 0x1d6201bc0370b52 0xde01b8919124a 0x83e2568b71041d 0xfb201bc0370c25)) (q (w 0x4dc0a8825904ba 0xa0e465808684f7 0xa3e37f827b0ea1 0xde39180370e79) (w 0x23dc41880a91045 0x95a054c1a90f8a 0xfcc07e801d0172 0x2ec49d87770d0e))) (q (q (w 0x271409140b9879a 0x16ec02384ad0172 0x43ac873d079a 0x28c00540b9806e) (w 0x28e02380a903a2 0x1b9c49388fb1735 0xf34377825312ee 0x1d440518711008e)) (q (w 0x2e401b80010e76 0x9c420c8a468153 0x28c37780a90ea6 0x2a600080370172) (w 0x249c47d8b9b0dc1 0x1c1c39b8adf0686 0x2e405186ef0152 0x401b8047079a))))) (q (q (q (q (w 0x1b9c2b080ba8147 0x254c1f980cd176e 0xf3438886ff0e76 0x2e606681e88153) (w 0x186c091c95307e5 0x28c054873d079a 0x208a051c001006e 0x2c34005846901be)) (q (w 0x11c051852b0822 0x184401bc001006e 0x1ba407f85c68147 0x2a600084fb0e46) (w 0xbec005804d0fa9 0x138c4cd80fd10d2 0x401b87130152 0x90435485a0809b))) (q (q (w 0x6a417d85890016 0x29c43e740a98552 0x86405486ef03a3 0x1341e980a3006e) (w 0x13639187130002 0xb54096828716c1 0x33410d814d02a2 0x132438186f11496)) (q (w 0x7a606680d48153 0x1343ac81630151 0x3743cb404d8002 0x2a629584f707f2) (w 0x29fc1ea817d1505 0xf2c0d6866d0742 0x14ac43c89350016 0x2a447480dd81da)))) (q (q (q (w 0x401b88790146 0xa92026c04d0a56 0x14ac3a1846301be 0x1bc452583448147) (w 0xa3c06a87008153 0x13448c86110152 0x2502026c723006e 0xf34091882f0f82)) (q (w 0xde0008037009a 0x1f24642404d97fa 0x10fc20740a98e02 0xb402c40d58702) (w 0x37e1c283b080b3 0x6143ef82190d55 0xe7442a8a510fa6 0x315c28f844d074e))) (q (q (w 0x5840aa8c1318ee 0x55c37484fb0c22 0x13400080370fda 0x2c06985b281db) (w 0x147c2258447122e 0x1f401b4219897a 0x13ec51682188437 0x1ba40aa80ed0436)) (q (w 0x401b87ed02ae 0x2b1435740ed809a 0x2b1210cc7011066 0x299c079421b8d8a) (w 0x754005802d12ba 0x112c22380b5122e 0x13ec51684bd0a3e 0x33410c87130436))))))) (q (q (q (q (q (q (w 0x5840aa80ed0e02 0x1fb40ab86e90c22 0x3b60268001006e 0x13ec07683cd0245) (w 0xdc02681570dd2 0x26c456c40ed8002 0x14ac41984a306e2 0xa9422889190e02)) (q (w 0x20ac516861101ba 0x55c02686e909f6 0x3ce0768001006e 0x147c42383170b45) (w 0x28c00580f3088e 0x1844516815501ba 0x13437484fb1056 0x14ac000803702ae))) (q (q (w 0x118c09440a381da 0x3b405187770d0e 0x55c02686e909f6 0xd3a01bc0370002) (w 0x1f641b08b5d01fe 0x303439e404d8e26 0x28e5fe84e70eb2 0x81a06ec36b0fb9)) (q (w 0x662076c7d500a2 0x1e8c0db801711e6 0x279c4008109020a 0x14cc02285c700e2) (w 0xe2200bc7230596 0x1bbc1768c5f1556 0x153c3ac80170256 0x14c42d484c91142)))) (q (q (q (w 0x5e00080370e26 0x400b836901b9 0x1c0200bc0a3006e 0x167c38040459466) (w 0x1cf4107891f084a 0x5c39187590e26 0xa0a00bc5330b52 0x1c4439d875104a6)) (q (w 0x1c32051c6ef0e42 0x3763818707049e 0x94c3a485011001 0x1f3c2c38109020a) (w 0x1c42e389e7160a 0x8a438e40f38a66 0x2b9c42740f381e6 0x28c06e80f30e6e))) (q (q (w 0x14c429982a90dde 0x9ea051c017006e 0x1c4437f8751019a 0x2f9c4e840dd8e42) (w 0x2c942108a0081e7 0x3240db861d0c72 0x121c4e48341067e 0x2bb42408af31466)) (q (w 0x2372091c71d0dfa 0x19e2088c3e90222 0x11e4088804d025a 0x1324582802b16e2) (w 0xdc09185310002 0xa14128404d8a66 0x1bcc2278b2b06ca 0x14cc091804d175e))))) (q (q (q (q (w 0xa141288a32809b 0x1bdc3e48b9f15e6 0x3740798123009a 0x5e29980170146) (w 0xd740c28b290255 0x1bbc03886a31002 0x1360b28531044e 0x1a8a051c0a91849)) (q (w 0xaa4377807104a6 0x594051804d0e6e 0x30a43d28bf117d2 0xdc2988017184a) (w 0x26dc1a381e2802f 0x18f40cc404d86c6 0xd8c0368b3b15b6 0x11c33240dd8f9e))) (q (q (w 0x3745d1868e81e7 0x4460f2830105fa 0xf9434c83970255 0x127406584550222) (w 0x10541b8890d0942 0x10643a680f30dde 0x14cc256891f181a 0x1d6438982cb0992)) (q (w 0x1cf40008037002e 0x8442f1858c8247 0x2bcc51985ff0c02 0x2f9c3788a4b0a32) (w 0x1c020eac5330e0e 0x75405484ad0172 0x7562d487590246 0x1bbc38886ed1161)))) (q (q (q (w 0x115424e41e38566 0x10ac20a867906e2 0x30342568c3f0832 0x26e44bb8219923e) (w 0x247c26487bb08e2 0xd6c2fc82fd0d5a 0x2a425680b90dfa 0x75409182ff0eb2)) (q (w 0x2a00bc0170002 0x5a054c1a90b42 0xb3c651401797fa 0x144a05cc0ff0686) (w 0x83c3914123844e 0x1c4c29981230dde 0x2ff4309873d0eb2 0x75606481508247))) (q (q (w 0x48c29988130e45 0x1c02107c759095a 0x48c3ac820f14da 0x1c1c0f486f6841f) (w 0x48c3ac820f0437 0x3f44d4412397fa 0x4443a6420f829a 0x14cc17685c30dde)) (q (w 0x11f41cb42278596 0x89c2ff86011946 0xf9410780c70196 0x12b4264891f0a2a) (w 0x1cf400080370e26 0x1b72113c0170eb2 0x1bbc005804d1056 0xbf41ab89bb0fd6)))))) (q (q (q (q (q (w 0x16b461e82ed0602 0x247c20c80470e1a 0x31c05e851509ce 0x372026c4ad041e) (w 0x16b4129830105fa 0x164c30040dd8e92 0xcfc1a0811106ca 0x1bbc06e81111656)) (q (w 0x31c065804d01e6 0x14cc256891f041e 0x48c1658001006e 0x1cf41138759002e) (w 0xc447a800a809b 0x5c026871f182a 0x5e0008123008e 0x42568919041d))) (q (q (w 0x5c10d80170eb2 0x184400bcbfd0eb2 0x1c345da884e809b 0x1c8c4f585c681bb) (w 0x3ce27d87d9187a 0x238c07e80ed09c5 0xe640e841118352 0x3cc08886ef01ba)) (q (w 0x400b80370c22 0x55414586c081bb 0x1e8c3a640f3983a 0x1c4c3a9839904a6) (w 0x18440b080f30dde 0x37601b80dd002e 0x2f4c1c08917098d 0x147c30389df097a)))) (q (q (q (w 0x3ce27d89391146 0x3ca091c0d70d81 0x1f64091844302de 0x43a9801715be) (w 0x37429882a90dde 0x1b62091c04d006e 0x55407941d1897a 0x86e22186c081e7)) (q (w 0x184460e816101e6 0x5c01b81230a62 0x1052079c0dd0002 0x5c3e0882f0702) (w 0x8ba091c00101ba 0x48c08886ef187a 0x1f640008037009a 0x1b1c584800a844f))) (q (q (w 0x8a41a080888453 0xbb415981e30606 0x1d4c61e82530f1e 0xb2c29981110dde) (w 0x48c113882b008e 0x407980dd006e 0x1fac005404d809a 0x11c27d882b0436)) (q (w 0x3cc0268c1d02c2 0x13600b800101ba 0x1c4c38081e90eb1 0xbdc3ac4089809a) (w 0x3ce02681ea81bb 0x152c2ed82430aed 0x22044f4837108a2 0x111c09a84a5073e))))) (q (q (q (q (w 0x9e456c81850d82 0x584066890505aa 0x307427d861101ba 0x2240aa870101e6) (w 0xdc0268001002e 0x13ec10d851e8223 0x58400b8155183a 0x600081110112)) (q (w 0x15dc2ed817f0911 0x11044f4854b08a2 0x9e456c818513ba 0x22625280cd05aa) (w 0x184406e81110002 0x5c026870101e6 0x31c1ef89968003 0x5e0088c631322))) (q (q (w 0x2812026c97d148d 0x105c01c83b3085a 0x3ce1fe822b0fde 0x1b02088c93d0e7d) (w 0x166c60b812383a6 0x1c41d9846e83a7 0x14bc0e986ef126a 0x1c8c0398747000a)) (q (w 0x2c9445c41d38eb2 0x6dc0c789370c3a 0x1eb419f83410326 0x1d1c38082851466) (w 0x74c39187590096 0x1cf400085a90e26 0x13447887308097 0x3014025873d0eb2)))) (q (q (q (w 0x92c2ce404b8e7a 0x1c459287cf0d1a 0x1114209404d8842 0xf841d9804d0e46) (w 0x70451d85850d82 0x3453286ef178e 0x1d3429185a900e6 0x1c4c3ac81630e8e)) (q (w 0xa2026c0010096 0xc0c36c802d01a6 0x1d64039812f0c02 0xbdc09541639502) (w 0x6141b881630e02 0x17e44d388910d82 0x1d343a985231502 0x402687470eb2))) (q (q (w 0x1612025c73d0096 0x11dc18d858116a6 0xd0431286930d3e 0x6dc535404d867e) (w 0xd841b2804d037e 0xfc310404d8a46 0x5340a785850022 0x11dc144831d0636)) (q (w 0xd04312817b0d3e 0x1844025412b867e 0x16d410a83e682c7 0xbf41808357145e) (w 0x12cc36c41b78aa2 0x146c4c4814283a7 0x2c06880b100b6 0x53a02dc16f05f6))))))))) (q (q (q (q (q (q (q (q (w 0x27240c98b5f164a 0xd9c0e9805b0e02 0x129437786c10c3a 0x20b43c7822504ba) (w 0xcfc1a081b706ca 0x1c4c297833d0fb2 0x16e2bc87530e8e 0x9e458e87990015)) (q (w 0x1bbc19186d905f6 0xc0c18082490e02 0x28cc56f82ed05fa 0x15e402d836106c6) (w 0x1c4c00087590096 0x10c202dc1630ea6 0xe3c0ca842101ae 0x19c431d8b250b2e))) (q (q (w 0x18b430e8a2f0b6a 0xbdc18083570c4a 0xcfc00d874d0ea6 0x16ba06bc7130682) (w 0x197a0a1c3dd0b2e 0x2a8c4a1847b0722 0xcfc06b8365105a 0x148c44889a70e26)) (q (w 0x35e3a987470e9a 0xbf418082591509 0xd841b18a3315be 0x224400d814301ae) (w 0x16c3a68523134e 0x43a387531502 0x58c3ac804b0a16 0x12d432e86908037)))) (q (q (q (w 0x14541ee83951316 0x1844399404b8a2e 0x35e066848680b7 0xf3453287550865) (w 0x23e424e872306ea 0x231438084510ce2 0x52c06684e109c6 0x30344d484e707ca)) (q (w 0x3f4285812f123e 0x1cf20a1c7470b52 0x4240a181638c22 0x45e087130eb2) (w 0x5be2cd82e88287 0x64e237814b0131 0x1c8c1e284c106dd 0x320436c816d0326))) (q (q (w 0x138c22884630766 0x301439e84fb09c2 0x1d640a187470dd2 0x2f04264871301fe) (w 0x50e07e801b0002 0x1ac12e82590575 0x1840814137826e 0x5bc2cd824680c3)) (q (w 0x40c14a82ea8207 0x6543ed41038b36 0x5b655183770602 0x1e141c580390f01) (w 0x8ac0af80f3140a 0x14c137403987fa 0x5ac016826d011a 0x247c03086c10832))))) (q (q (q (q (w 0x56437480e1018e 0x44308873d00e6 0x53405e87310f3a 0xcfc59b8a3680a7) (w 0x18ec185852902da 0x18640c286850d3e 0x1ac3ed88910c46 0x1cc42ad872314ee)) (q (w 0xd8a0acc2cb0e8e 0x56424787d913f6 0x18439e86c102e2 0x1d4c07080c71216) (w 0x1e74008801b00a6 0x53405e87130e62 0x50c3ac80010e8e 0x40c0b140538eb6))) (q (q (w 0x9c42682e68207 0x21e4628800b04f2 0x291c20a852d0e9a 0x1c8c3608047088a) (w 0x40c377807115ee 0xba2081c14f0eb2 0x1b640c281f5048e 0x1bbc53b80c10fb6)) (q (w 0x1d4c05e87470732 0x2340b4837c82b3 0x110c02f81710f56 0x1b64030873d0d82) (w 0x56406080c71216 0x53c00881030ea6 0x1d1c3ac814d017a 0x50c00d80010e26)))) (q (q (q (w 0x6e0a1812700a6 0x14e43980fd10e9 0x100c4e980cb0a39 0x1e1202fc92106ee) (w 0xecc02f8be90062 0x455380a318ca 0x1dac00d81651852 0x18600d81651822)) (q (w 0x100423c81490dc9 0x318c4e984031242 0x1d14397872106ee 0x28e0008746811b) (w 0x234051805f0e61 0x400d80611782 0x86c209408d8e46 0x1cc463283b302c2))) (q (q (w 0x18400d808d1782 0x327c258885e80c3 0x11bc0a4806f00d6 0x194c2fd408d89ae) (w 0x134c26a8453076a 0x306330869b0d06 0x237404686530995 0x3061bb86830182)) (q (w 0x28dc1dc88dd0119 0x165c58d408d86ee 0x50e5fe801a8207 0x224404680c10a51) (w 0x1d4c2a8872314ee 0x28c3ac8bc10c22 0x400d80610286 0x1b0424786d880c3)))))) (q (q (q (q (q (w 0x30740ae816102aa 0x1cc4030801b0286 0x171420e865880c3 0x276c251806b0f66) (w 0x2a051c1d702a6 0x23fc237405980b2 0x51c3a38723183a 0x18400d800101fa)) (q (w 0x81405e80328183 0x2eac448874d0146 0x184427d87530aa2 0x1d1c3918c1d14ee) (w 0x400d80610eb2 0x2792051c1430182 0x129409a84190dae 0x22443ed85210272))) (q (q (w 0x1d1c3918a771502 0x307430887530eb2 0x6c03081550146 0x4d2051c1430002) (w 0x2cbc360844303a2 0x5540a186e90146 0x6c0ae815702c2 0x186306801b80c2)) (q (w 0x13ca051c06f026d 0xd92060c67b0b0e 0x2e94381413984ba 0x4e617981388287) (w 0x2b320acc06f03a9 0xef20afc0fd0d2a 0x12645b841638956 0x13ac3a984230eca)))) (q (q (q (w 0x184389872316d6 0x7cc4bc818282db 0x1cf40b6873082df 0x64e1fc84e282db) (w 0xc74043825d1669 0x1d4c61e833f0682 0x1c4c29985f70af2 0x21e00d85c700c2)) (q (w 0x1d341db83e90b05 0x129c255831f0cf2 0x1d4c5b88c3d0056 0x21c2e380ff0992) (w 0x1c8c030871302da 0x19b40128a42810f 0xf4c00581ad1292 0x226c43c889d043a))) (q (q (w 0x155c3ea41958a56 0x18245a48abf052a 0x1410341ad8ad6 0x6a40d687d30712) (w 0x213c3a941ad832a 0x74e377807103a3 0x21c00d860d035a 0x2a4455f41ad82da)) (q (w 0x81c10b811b158e 0x142407687d5048a 0xc3c623411b8352 0x17540058abf0f8a) (w 0xe1408d885908d2 0xdac1b487b90fa6 0x18340d681d30ad2 0x5b4043801b032a))))) (q (q (q (q (w 0x325c20f40878e46 0x146423c81628237 0x1c2438681430a2e 0xc3447541438992) (w 0x32c4c1811a82c7 0x6562c38151029e 0x46c096841b0edd 0x46e1bb890d04fe)) (q (w 0x46c2118c4f0edd 0x1bc035862306ee 0x1d1c1bb890d032a 0x5b426480610286) (w 0x325a08dc723010e 0x26446e80c711be 0x2dc4015874706ee 0x21c26487530846))) (q (q (w 0x6c0b6811b0c1a 0x4aa043c73d0e46 0x53a08dc5390aaa 0x50e0ac81371306) (w 0x42403683410575 0x4e44ea884f15be 0x50c23c80c0832b 0x2e45b8802b026e)) (q (w 0x21c38040c182b2 0x1c4c0608752826f 0x18409b80c18992 0x1c0209bc72302da) (w 0x65a060c7230182 0x2b1408282d90372 0x11044214143850a 0x6b661f8c96832f)))) (q (q (q (w 0x17720dcc80b0755 0x20720e9c01d116e 0x117415a882303ba 0x172c0c6818708a2) (w 0xa1416a887f0b9e 0x1df407c4187819a 0x6bc011801f1762 0x51c5be40238a9a)) (q (w 0x105c4cc899483ab 0x239429a810283bb 0x19ec64680ef09e6 0x3fc4c18a050ce6) (w 0x43404c81050212 0xf4106815a81df 0x4440d880d018a 0x3fe25b8654807b))) (q (q (w 0x24c157828d029d 0x40e6288bcd029a 0x1452086ca7305b1 0xe4c278415b88ea) (w 0x44c4d28a6b191a 0xa1c0c28a050c46 0x132402387cd040e 0x219c12a88710456)) (q (w 0xff4384870b02a2 0xa1c13e87fc83c7 0x7a60a882d900da 0xec0c7806d0559) (w 0x82c3108c5c83d7 0x52c6008b6d0082 0x27ba0f9c0c50192 0x10e035814f0086))))))) (q (q (q (q (q (q (w 0x1ae0a681eb02a1 0x108c01583770ccd 0x16120f5c4ab094e 0x8162e78451157a) (w 0x30e06185510da5 0x1bba0fec1fd0ddd 0x69c37741fb83f6 0x6ae0d586ee834f)) (q (w 0x1bba0cec19d0ddd 0x7e437742078f4e 0x6a60d486ee83f3 0x1bba0cfc19f0ddd) (w 0x8f4377420b84ce 0x7c60f886ee842b 0x1bba10bc7e10ddd 0x205c377421b8b1e))) (q (q (w 0x8a640c86ee844f 0x1a92117c22b1169 0x25c4377423d8456 0x90e4ca86ee8483) (w 0x6ba122c83f0ddd 0x28a437741af8456 0x9464d086ee849f 0x1bba12bc9f30ddd)) (q (w 0x1f54377425d8f0e 0x9b651386ee84cf 0x1bba137c22b111d 0x281c37742719592) (w 0x9fe58886ee84f7 0x1bba144c8d70ddd 0x8ac208428d97ca 0x1de03b86ee851f)))) (q (q (q (w 0x1bba111c2230ddd 0x1de437742a58bca 0xab622486ee8553 0x1bba0e4c22b0391) (w 0x28f437742af9246 0xb3e115883a856b 0x23f2173ca250ddd 0x316437742ff8456)) (q (w 0xc5e26686ee8617 0x140a18dc3510ddd 0x323c377431d8456 0xc8e42886ee8643) (w 0x1bba130c2610ddd 0x2afc37743438ba2 0xd4646a86ee869f 0x1bba1accb750ddd))) (q (q (w 0x305c377435b96ca 0x6c60d886ee86cf 0x1bba1bac22b0c8d 0x2bf4377407980f2) (w 0x1fe115807e86fb 0x1bba139c2730ddd 0x18bc377437f898a 0xe2e2cd86ee870b)) (q (w 0x1bba1c7c9670ddd 0x2c5c37743919346 0xe5e50c86ee872b 0x1bba1cfcb0d0ddd) (w 0x99437743a19092 0x6ce0d986ee84cb 0x1bba1d2c7c30ddd 0xc5437743b18f26))))) (q (q (q (q (w 0xed620486ee862b 0x1bba134c2690ddd 0x4c437742bf857e 0x9de13b86ee8263) (w 0x1bba123c2470ddd 0x2e9c37743b78f9a 0xf062d386ee877b 0x1bba17dc2fb0ddd)) (q (w 0x43437741e383c6 0x5be0b786ee821b 0x1bba0b1c1630ddd 0x3cc37740398072) (w 0x3b607686ee81e7 0x1bba054c0a90ddd 0x9ac37741dd83ba 0xa2e14586ee84d7))) (q (q (w 0x1d02011c22b0045 0x61453c40c38186 0x1a403682ba8457 0x2b7c09c83411766) (w 0xf40a643c38ea6 0x1d6a01ecbb31782 0x2dc21eac0530596 0x1d1c3a9872303d6)) (q (w 0x7ae26485790e7a 0x6c30783d502da 0x18400d860f17fa 0x1d1c066809887ab) (w 0xbd42458ae08133 0x267c46843d98db2 0x71e0e3818287bb 0x1c1a01bc03707a9)))) (q (q (q (w 0x309402943df826e 0x8ae11582d887c7 0x1c1201ec5790079 0xf5429982cb1186) (w 0xf965fe83fd0786 0x33408b8bb70dd1 0x2c1f1873d10ea 0xf5402383cd12a6)) (q (w 0x1c4a01ec713007a 0xf941478521030e 0x4dc01b860d007a 0xdc3078bfd0e7a) (w 0x61e2338946807b 0x61c496821b06dd 0xa241cf831b0016 0x86e2958911047e))) (q (q (w 0x14ac11f87130786 0xf61ea803d006e 0x54439b80a30e2d 0xf41ef80cd026e) (w 0x28e23485dc807b 0xf601b860f0079 0x240c3807f06dd 0x183c5fe803c8013)) (q (w 0xde01b860d006e 0x1c1c06681e310e5 0x208201ec0370e1a 0xaec0a183b303c2) (w 0x21fc08480130f0a 0x1fe066855910e6 0xbbc34b852308ed 0x222c59281090286)))))) (q (q (q (q (q (w 0x1d3414280cd10e6 0x61c06783b6830f 0xdc023803d050a 0x1cf201ec01b0bee) (w 0xf601e82cb0182 0x4e403f800d030d 0x17dc01b874d0ea6 0xf40b687130036)) (q (w 0x1ae43a0403d97fa 0xf4307801a80ff 0x28741ab89c8807b 0x1d1c1428b33031e) (w 0xdc01e87130e9a 0x4240098142807b 0x21fc066855910e6 0x2ff401e87130a66))) (q (q (w 0x183c000803c8027 0x6543a640018026 0xdc00087130ea6 0xf601b874c8027) (w 0xf44ea81d51665 0x438982850026 0x400987130dc6 0x4e0628ada8003)) (q (w 0x13f425f84630925 0x130a01ec7bb0bd2 0x2c0e986c10162 0x3bc1b7800d00c6) (w 0x1d0c49384a7078a 0xbb407e8047041e 0x33406b88730eb6 0x430982cb0ab2)))) (q (q (q (w 0x1d4c3a3874d0a5a 0x1c4c1ec80b90dd2 0x132404c4063806e 0x4031816d0e46) (w 0x10bc61a836280c7 0xf425586c104be 0x35c3ad819705de 0x4dc05c83d90dd2)) (q (w 0x17dc38980010596 0x4e403185330c26 0x1d1a01ec73d0ea6 0x1d4c129874d143a) (w 0x18e01b803d0e26 0xec0878c950a31 0x149c1948c970b0a 0x19ac319818d059a))) (q (q (w 0x5ec30e862517f6 0xbcc3a68bc70f46 0x30fc141833f0682 0x1c4c0008adf0f1e) (w 0x14cc01b86130bee 0x1d4c01e825300c6 0x6c3078bfd0e7a 0x1b045298c988003)) (q (w 0x18400040378e46 0xf60d589588003 0x1cc2031c0010e01 0x1c4c3c283b31322) (w 0x184c297823f001e 0x4ac1b140b180c6 0x2e62bf85550b56 0x30622c885b18c9))))) (q (q (q (q (w 0x3cc2a983710235 0x2ecc3988bc110ce 0x8940e1812a819f 0x2fb45e080cf0aa6) (w 0x148c05c40cf8e9a 0x6143a6874714d6 0x17dc023875308ae 0x1cac06787268173)) (q (w 0x1e141d989910172 0x18c389800f0bee 0x2112058c6130162 0x2e6360825f035a) (w 0x1e141e6875701c1 0x3c05882230016 0x2a067c0630c26 0xe206bc04710f2))) (q (q (w 0x10b40088497108a 0x1cc45d9814d09ae 0xecc39e87531782 0x33c29680d70f0a) (w 0x184c0588063001e 0x155c18480a88073 0x58c133862b03fa 0xe4031800f0352)) (q (w 0x12fc07d40a98c26 0xc3c05b80810106 0x311c2ab82770f06 0x115c31581f116f2) (w 0x6a40b1892f04ce 0x184c01c80630152 0xd3c1cd86508103 0x2c15084690eae)))) (q (q (q (w 0x532041c00f008e 0x29407180e702be 0xe5c15a89c70ba6 0xd3c14a81830742) (w 0x740f88c47061e 0x18ac22b80ed017a 0x86c041892f04ce 0x20401c80630352)) (q (w 0x1e440b740398c26 0xc43d2871f0016 0x401c8701151e 0x1e441de81828103) (w 0x30440ed8bd3185a 0x1e141d980c11042 0xc438f8aa70a46 0x30b42be87ee8107))) (q (q (w 0x22740c183bd074a 0x1e945eb808301ae 0x2045f8801b0a5a 0xe43808031184a) (w 0xc1c1ac40818002 0xc43d2871f02de 0x1e941458c148107 0x4380808302aa)) (q (w 0x6c30780390102 0x20653d87ee8073 0x1e3a01cc0610071 0x2fea041cbe1036e) (w 0x22c2052c78f0c8a 0x94c56f878f067e 0x1dec21d84148153 0x1cc400b814c8163)))))))) (q (q (q (q (q (q (w 0x15e41fe8bb31782 0x1c4c01c852f051e 0x208c08b8760802f 0x11c3a9800b08d2) (w 0x2de00d800f0072 0x2c0b589151379 0xbb43b48a8f01c2 0x1e3c36080bd0fb2)) (q (w 0x1cc457c876515be 0x6c031800f0ea6 0x18c00b80b70072 0x1d7428b40178e26) (w 0xf341f984e70e7a 0x2de00d8063001e 0x18c39e864b0e61 0x2de38980b7002e))) (q (q (w 0x227400488870439 0x2dc295889b1222 0x18c0078039002e 0x2ff400d860f0036) (w 0x11da004c01b0c1e 0x1a459d80030d3a 0x62411a400380da 0x4440478069178e)) (q (w 0x1c4c00587cf0682 0x456f878f0566 0x1d4c004803904a6 0x11c031801b001e) (w 0x117c04985ce802f 0x213c159800310c6 0x954549870515be 0x6c2fb80010e1a)))) (q (q (q (w 0x1ca205bc0390012 0x79418f894f1212 0x6240bd82350aaa 0x306034806d1676) (w 0x442067c1051739 0x1f3c15983410182 0x41298adf0f1e 0xc9a060c03907fa)) (q (w 0x2bc02688850256 0x1d045d0874900fe 0x6c2fb80cf0182 0x5c05b80390012) (w 0x6c00780d6802f 0x40c3a6404d8a5a 0x402687131782 0x5c00480630072))) (q (q (w 0x13a40a584dc802f 0x1d4c5e380a8809b 0x1c4c01c85330002 0x26ba004c009002e) (w 0x5e3c1841500ae 0x2ff400d860f0011 0x26030801b0c1e 0x2400081370ded)) (q (w 0x400480868003 0x2ffa000c01b0c1e 0xba2004c5950832 0x201cc0d3034e) (w 0x600d860f17fa 0x255a00dc38b06cd 0x1d1a02bc4e5047a 0xc6400040618246))))) (q (q (q (q (w 0x7ec1e681dc80c7 0x14bc1be407f8002 0x14bc13a807e810f 0x41fe83cd0c6a) (w 0x21e043800080ff 0x18c2054c07f03d5 0x40548c1d023a 0x2084606874a8153)) (q (w 0x2b440a83b309ce 0x249a057c00113f2 0xecc380887301fa 0x24c434b40b79042) (w 0x3f4228814d0562 0x16141d984e309be 0x10c29184e708f2 0x1c8c3a38b710056))) (q (q (w 0x25ac3f940438e02 0x44c7833b048a 0x2de05b87468183 0x1614067c5230e8d) (w 0x1d340ed80b681af 0x3865fe80a9016f 0x2071c2970001 0xd2c00040e78532)) (q (w 0x3be0fb800081db 0x207dc1ff0001 0x1bac000410383f6 0x4260908000820b) (w 0x2087c11f0001 0xcc40004111823a 0x46608c8000822f 0x208ac1150001)))) (q (q (q (w 0xce4000411b866a 0x47e19b8000823b 0x7b2090c33b0001 0xa7c000412380c6) (w 0x4de0f780008257 0x209cc1f90001 0xcac0004143853a 0x57e1a680008297)) (q (w 0x1ef20b1c32f0001 0x1f8c000416b80c6 0x5be10b800082db 0x20c3c7390001) (w 0x8bc00041898f16 0x6b61208000832b 0x20dbc8150001 0x20dc00041d3939e))) (q (q (w 0x776122800083ab 0x20f0c91d0001 0x94400041e39096 0x36606c800083cb) (w 0x20f5c25d0001 0x28e400041ed9132 0x7c63fb800083df 0x20fbca030001)) (q (w 0x1d9c00041f9953e 0x7f6436800083f7 0x20ffc78d0001 0x18c580420f911a) (w 0x86e44b8000842f 0x210ec89f0001 0x2294000422395c6 0x8d64558000845f)))))) (q (q (q (q (q (w 0x2120c3330001 0x22b4000424584e2 0x95613d800084a3 0x212ec3fb0001) (w 0x22fc0004267917a 0x9de031834884e3 0x2089c0630225 0x1efc000427b9572)) (q (w 0xa1648180008507 0x2144c2a50001 0xabc000428b8b7e 0xa563da8000851f) (w 0x214bc2cf0001 0x2a94000429985fe 0xa7e5e58000853b 0x2150c8410001))) (q (q (w 0x236400042a58616 0x3ae0758000855f 0x2158c3170001 0x310c00042bb8fae) (w 0xb3e45d8000859b 0x217fc31d0001 0xc8c000427584ea 0xc5e1a180008617)) (q (w 0x218cc5f30001 0xd4400040498092 0xc761fb80008637 0x216ec2dd0001) (w 0x23b4000431f8f36 0xc9e40480008647 0x2194c8350001 0x15c4000432b92b6)))) (q (q (q (w 0xcc64a28000865f 0x20d8c1b10001 0xdf400041a18342 0x5de0bb80008667) (w 0x203dc07b0001 0xa8c000433586fe 0xcde1c280008547 0x219cc98f0001)) (q (w 0xe3c000433b9106 0x27e04f8000867f 0x21a0c06314b1 0xec4000426584ca) (w 0xd2652f80008687 0x21a5cc910001 0x23bc00042f985f2 0xd461da8000869b))) (q (q (w 0x21abcbe30001 0xafc00043138626 0x2160428000857f 0x2131c2630001) (w 0x18c04b43598c62 0xdf60318472812f 0x21bfc38d0001 0x604000438591a6)) (q (w 0xe362dc80008303 0x20a0c1410001 0x18c050413d827a 0x610480008143) (w 0x1aa0f9c06303e5 0x18c001406b80c6 0x18e054874c8007 0x18c39e80430ea5))))) (q (q (q (q (w 0x3840ed86130bee 0x8a40c1404397fa 0x25431385ce80c7 0x18a049c0c50126) (w 0x3f404ac33903da 0x10c062c70110e6 0x414051404397fa 0x29a428b40a3867e)) (q (w 0xe0c0148bd9003a 0xa649383c506de 0x2f456a860301f1 0x4440a685d902ea) (w 0x1cf2070c0fd022e 0x7341fa80e10052 0x9b40ce81cf0416 0x7540c182710016))) (q (q (w 0x10c054852d0c26 0x9b2014c139026e 0x29dc25140438416 0x21cc07e87f308a2) (w 0xa409c8701019a 0xb52014c0c50152 0x2ff401440c585ee 0xbb400e82e08053)) (q (w 0xcf41d9836109ca 0x253c08f8585030a 0x43c39a87630c9e 0x1ec19f8c0506ae) (w 0x76c3a983fd04ea 0x2eac39940e18272 0x3204366419d8e6a 0x61c005825708a2)))) (q (q (q (w 0x1c5c0ce812b10f2 0x14b40708c050e76 0x4e401487530152 0x11c03d81a081c3) (w 0x1c5c5d58734833b 0x1d4c602873b0e66 0x23e412b8a4e839b 0x114460287330016)) (q (w 0x4ac43c81870616 0x3840ce81cd04ea 0x2a605480290a5a 0x386186819b0631) (w 0x145421783a9095d 0x139452d8a2107e2 0x225439e8173042a 0xc2412e87910526))) (q (w 0xc4c19f810f0306 0x2a40708753026e 0x43c00541738052 0x11c00781a0830f) (w 0x4c45088a20839b 0x2c18981a704ae 0x734090830b021e 0x4c601480a902e6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,103366442541170),(1,297140369661610247981969326095),(4,130306154569775),(7,136903090692231),(9,1237363174944880041803451889541126),(11,1040448076047851659),(13,8892154881982526660654),(14,14161666199),(17,338959623495970136505510162163166673575983),(20,8855473106454880632878),(21,508960090381475872),(23,6752269527285920596103),(24,1008920128266493985),(25,123708749561889),(26,896308694488260742),(27,1053962173397729360),(28,828762947018874926),(30,1044962121035604014),(33,92918464438318),(34,100063678791712),(35,14698537099),(36,136901480046743),(37,2454448893557828675615709634854944),(38,284757040223115857019598397450),(41,1058466322847293472),(43,69521315211573202707701807),(44,527426233476203905599208038538),(45,132506587021408),(46,13893156939),(47,544998783743385679),(48,126453501665359),(49,98967590617134),(53,4206321549807121072150),(57,1035928528602734689),(59,1085468126920122414),(60,8523220006007638736942),(61,13893034119),(62,1245217),(63,1058472370967797806),(64,8634112174271025463430),(65,5030631847935060661167373980917792),(66,100616723734642),(67,129208052244526),(68,614090803558098651080504574007),(69,136351656050720),(70,36573954110495101079003162),(73,8634112154473641205779),(74,11409768494),(75,4206105367678151737350),(76,8486015733747239280672),(77,534854176828936409132123234440),(79,66497856874319423049252979),(80,264948790447315168318869028870),(81,68312389252322244730699822),(82,55314923963861595010187296),(84,74962256289213463711301664),(87,337598992346760887304291461239552050806816),(88,74962256293718163254272198),(91,579425459700792059305019727904),(92,1837547820388458528),(93,121510733349021),(96,579422134675060176569446064174),(97,594280737699965568671438790703),(98,66524144877590),(103,126451555590243),(106,1040445326933696657),(107,1035891143395065898),(108,134153036259442),(109,100617260679225),(110,16643465271),(111,72846304000435343800205447),(112,136901479964718),(113,12148170899),(114,9150539939142346096754),(115,12148170866),(117,129204562903086),(118,12685058205),(119,15772000427),(121,38884340954569406796321739557623160838),(125,15771984011),(127,544997683828957216),(129,15771983918),(130,98415552807026),(132,14698111115),(134,792663774342791190),(135,14698111123),(136,14698127515),(137,3320540048901900681222),(138,10537361555),(139,12013887643),(140,10537361547),(141,12617924778),(142,12617859226),(143,12617924762),(144,11946770586),(145,1342130966025822218),(147,12214075418),(148,123709286916303),(149,12282388594),(151,16644833369),(152,594280740356738104332443303968),(154,8302021240248908120221),(155,11611234350),(156,11476754478),(158,1499250),(160,131957167767691),(161,12282388627),(165,12685041835),(172,43434400546823),(173,436897548071493664),(175,12684992669),(177,12684976283),(179,53332421509149),(180,8301967166263362986119),(181,86322065752154),(182,101167351931027),(183,11812298798),(185,72544035688078381406339104),(187,124259445170290),(188,13282196227155414196269),(189,222104838832168),(192,1058445979601313907),(195,120406926246022),(196,100616455241842),(197,544992186337779753),(201,8855495625552529277082),(202,128657021624367),(203,932298455085670432),(205,100616656707630),(206,120410416275626),(207,127004935774254),(208,986388935117717638),(210,1040455772025462919),(211,100616522227758),(212,127005875298350),(213,127004801294382),(214,1022413883913068590),(215,8523413684433464639535),(216,126456052146222),(217,596757828733772546724601143342),(219,120960977617043),(220,9150643533480996839538),(221,4243233078744281899050),(224,3154378769),(225,56631425966121),(226,16711385121),(227,101716906573991),(228,126455045496879),(232,131944549711886),(233,1080993118353178778),(234,136904365744242),(235,544997682620997665),(236,96767157788718),(238,819739803905843246),(240,100616455241875),(241,6936809037711749038195),(242,8670987648019867975726),(244,2332742040212813377453618920423446),(245,15771942958),(247,120960977617053),(248,12416622746),(249,3911173644627768205335),(250,824258247879999602),(251,12416622762),(252,100617327837352),(253,12617703571),(254,134155586691186),(255,103366375325810),(256,1058472921126355058),(257,63228026077239),(258,66194370739048437453832234),(259,1044962120431624238),(261,97318121644078),(263,101167352037490),(265,34760565381062160053256230),(267,10994736875882827579430),(268,4198758404206189554763498835410972),(269,134154512949362),(270,136903292002418),(272,508950742452002861),(273,828762948294066311),(274,7583760401),(275,12684992558),(277,765642176578568214),(279,1017914133247639666),(282,1058449278807416946),(286,1035943925054070831),(287,1080993118353580239),(288,846777897297723539),(289,1035927981262946350),(290,103365704048686),(291,101716906524718),(295,765704855117422638),(296,124257230577778),(298,101716369686574),(301,121510599196879),(302,12147990675),(304,932345738582646830),(305,8670798477591716356242),(306,16174653486),(307,1058466321237434482),(308,132506654679086),(309,596757828733772537927501488174),(310,96768365748270),(311,8486331036855090610223),(312,124259511984242),(313,1085494518957006894),(314,12281856078),(315,274748167525040156),(317,11611021358),(319,1085494518957285422),(320,96768433111086),(321,10537361542),(322,1117016964683849842),(324,846777345595457582),(325,846763050601955374),(326,74962256293718160435380270),(327,846769099258085422),(328,1080943082922696719),(330,98967993155738),(331,1053940179675463727),(332,1053958875198152751),(333,50033080926219),(334,120960977551517),(335,129207784521867),(336,100616723710066),(337,136354609651826),(338,828762946817572910),(339,819754100241612915),(340,1085496713215565870),(342,72845861012834956428271662),(343,846776797584769139),(344,1058470168857100334),(346,1121523315976249390),(348,115461137539186),(349,1053962723153600659),(351,756691059396722734),(353,9150666051477992169518),(356,75264635128894884081279129),(358,986388935117963421),(359,12684951709),(365,97318390079534),(366,100615649935474),(367,14160543766),(371,127005405274158),(380,84666489430049),(381,1058469619772219438),(383,1053962723153567791),(386,127008760848519),(392,3357685767769604374542),(394,72846451511323793389076526),(395,103915661254702),(396,136901547188390),(397,8892154900677513232430),(398,101716369662106),(399,846777345394131058),(400,127005002620974),(401,819748601005752435),(402,36574249253896678656917526),(403,132506923581613),(404,109413688991858),(405,1040440377856041074),(406,297139765567851497672801648684),(407,1049439330035351702),(408,1058466321237368946),(409,15772434478),(410,129202750808110),(411,1040432131183296558),(412,12148097178),(413,101167351783538),(415,94018043166766),(416,1342132619454013450),(417,846761401334513710),(418,3758546976),(420,123709756686493),(421,1058466873409642653),(422,129208119345198),(423,1040432681274720302),(424,8670987648568080523310),(425,517972787932479526),(427,100617327558790),(428,15771844654),(429,132503232192558),(435,132502292406318),(438,8486430115488344629263),(441,1058466322848079904),(442,70729835063185730029289519),(444,36574138573435537686388792),(446,513441147537186848),(447,8670816491989286207622),(450,129196307628064),(453,824250549150687278),(454,1080993118688469106),(456,8523377644635154661399),(458,9150666051479267491886),(460,13824811023),(463,1040455772629164078),(465,66498484158208914712928410),(469,1058472920589369458),(470,455612715245090992391564951686),(471,8120623154),(477,50033282637835),(479,8265123192968470331414),(480,1058465771413684256),(483,1080993118353334442),(484,132504976212001),(487,527426234951974958342899630214),(494,581901642269121693334019063922),(501,13893214406),(503,2332756908188334204152617969467398),(511,1974305),(512,8301971645119817367585),(513,6107553811),(517,56630151036935),(528,43433863675930),(534,50032745381907),(538,8855446045269663948832),(539,132505379938511),(547,123709286916241),(551,74962256181103973447884832),(560,9150666024533581226016),(561,120410819158130),(563,117112149532786),(564,120410684416114),(566,116562393710707),(567,56630151036942),(571,13724918086023686553650),(577,1103511116020621519),(582,16174415905),(583,8301967166263631487121),(585,73752592536779443454320793),(589,481935193209692186),(604,136349643186265),(605,1824007880018493462),(606,123709622419609),(620,63228026003509),(636,14630674515),(642,126457729998987),(646,117269752542751101043810383),(647,1053962173465280683),(661,129208120270962),(663,15436898419),(664,15705333875),(667,136349643374625),(670,8117481711128026448011),(671,108807751488354105707266086),(684,3691249678),(687,132505781616673),(689,15053083657681976754216),(694,123151476981792),(695,9150621011626380886048),(697,544988886527639569),(707,436892599731879950),(747,134155586912370),(748,134155586650226),(749,134154512908402),(757,136905640812658),(758,9150643533480057020530),(759,136355885252723),(760,136355884990579),(762,2029376059480614297610),(771,1080990919330308294),(778,213856219643910),(779,114363102060679),(784,222652312666118),(785,224851335921670),(787,8634112154473641828406),(788,136905304703009),(789,11812519982),(795,132505044304017),(796,3186983),(799,164380478373928),(804,1053968770467258406),(807,8634112177563386011744),(811,1121523314097201198),(813,3252597),(814,222656742391880),(817,3318087),(820,986403230916870298),(822,1058472919313989746),(826,100065961238662),(830,409872651369660486),(831,481941791085035599),(832,10470228001),(848,1099002568523808882),(851,10201727009),(861,126453501706273),(862,1040455772025577518),(865,8855419053355559501905),(866,136351656902713),(874,43985767284783),(879,100615582834826),(893,614088988361052308435596820512),(903,4464621029225151258671),(909,70730646931627689296642098),(911,15033630753),(918,14563196983),(929,1017933926604423282),(935,1117016966630621298),(943,12215083040),(950,1058473471284658290),(952,1117019159009034288),(953,3099395317540793450536),(957,9150666051479267770566),(959,544997684231667760),(964,463901001410535466),(967,62126165450784),(968,100617461899411),(970,13960339527),(975,116562125734033),(976,1040440377856114857),(978,15033565217),(980,124259109585010),(981,123708951281809),(983,136355885252793),(984,109962371203209),(995,1117015865104736310),(997,1121496924475826326),(1000,1058472920119394418),(1005,544997684231585830),(1010,1117019163707097185),(1011,121510330515570),(1012,1080987070167130256),(1013,127007553347719),(1015,1053962173465280650),(1016,6494024117452704669832),(1017,8634062630277010899082),(1018,8486484158686758821927),(1020,136355885252797),(1022,32340684347767820887670790),(1023,544998782736703544),(1025,467996951341241270804879163528),(1026,1117021357562339383),(1027,132502560841774),(1031,463924642386993199),(1032,129207784136843),(1039,132505044328583),(1040,517972787932512298),(1042,7416487435123968778406),(1043,131951059410991),(1044,132503030603822),(1049,1116992772810154017),(1052,43435675926575),(1054,4464625533376749035558),(1058,62128917250065),(1063,62125561348110),(1065,27506161805062804009533446),(1067,65894242384129611611045921),(1070,1117016964482875506),(1072,8634116677870652891271),(1073,50029926727699),(1074,114363102093451),(1075,517972787932028935),(1079,43432856961041),(1080,58830448975883),(1081,3691249690),(1082,129207314800794),(1083,1085494518957400233),(1085,100616656593031),(1086,8671014676764458287218),(1088,5906153527),(1092,8302025743848468324497),(1093,3758546994),(1096,544997684231815238),(1097,132503030833198),(1098,116010826260627),(1105,1040455772629557383),(1107,129206576603341),(1108,11140997169),(1113,8670983144970466771151),(1120,1017933374499733618),(1123,3099408830539973672970),(1124,11878760480),(1126,124255217016946),(1127,9150666051479267237934),(1136,1085496717980950733),(1139,93462246834208),(1144,544998783340732448),(1152,70730241049186286936604787),(1158,7718092819),(1159,1085496717980852429),(1160,1121523315976560841),(1161,1044962122311344334),(1164,1490967),(1165,4243233079294842822703),(1167,66526963695648),(1168,517970588104065103),(1171,120410416431258),(1172,30239858409505),(1173,1121511768352768114),(1176,213858702778378),(1181,986399382491603098),(1183,129206576603275),(1190,981884782043136070),(1194,990912328840200339),(1200,114363102470279),(1201,63228026224662),(1202,63228026224710),(1205,950359589014364275),(1209,1116992773346951200),(1213,517973337956999210),(1215,1117015867520663641),(1218,213308745850927),(1219,222657211752454),(1220,123709890822301),(1222,3099395317540793491503),(1235,4464630041924447559718),(1236,8080367511959618453526),(1238,50029926785038),(1239,1040448076048335047),(1242,114363102445643),(1243,26391433445390),(1253,113259898847265),(1257,517970588103991318),(1260,8486511180284925698087),(1265,113259361722383),(1266,56630218186766),(1267,43433863675926),(1268,5906251831),(1270,1085496717980573866),(1275,8302025743848803926161),(1278,1040455772562309254),(1282,23575750664013640577925126),(1284,8523143422819378454578),(1288,1080987069696835665),(1289,119857237205085),(1291,481935193277063238),(1293,8634112174262502154254),(1297,123159933321309),(1304,6751724529600480600078),(1305,66524480462880),(1314,981901830581215370),(1315,129207314809039),(1316,123708951314577),(1319,136354475475033),(1321,128657490829387),(1323,1053962173465305226),(1325,1008921775722152029),(1328,927841582420713487),(1329,11207639095),(1333,517972787999858726),(1336,16106528815),(1338,10133700622),(1340,11409866798),(1344,136354877808745),(1349,62129655521297),(1351,129208052998283),(1354,481939042305957930),(1355,981870491076845706),(1363,126458870415393),(1369,72544220164525770350887084),(1381,8486430115490425069607),(1383,8265123242997524987979),(1384,468430990793433135),(1386,12215058455),(1387,9150620988537844391975),(1388,3758546982),(1391,62126433886240),(1395,1008919572671488015),(1396,43433930907686),(1398,1117024661197946937),(1400,126454038577185),(1401,66524144861216),(1410,544988886527975456),(1431,123709756661965),(1436,1000292125991859179243174199336),(1437,222654258888719),(1438,113252852039702),(1443,12027736552154121953286),(1446,1080977167783157775),(1450,123314861323729655803740198),(1451,103916131229862),(1462,463901001410535438),(1463,1040455772226789511),(1464,508960090113040416),(1468,114363102224523),(1469,6752183897313234911246),(1471,119858981978135),(1474,436899196801646618),(1475,119857237680263),(1479,126456051843095),(1483,10470162465),(1487,544997681010171936),(1493,4464630041924447559759),(1495,1117005969499996217),(1508,927841588460388378),(1511,1008906382290452540),(1512,1040455771018895529),(1515,100616656527406),(1518,119856431841313),(1519,15637749806),(1524,123159127375905),(1525,15033376857),(1526,128650578813027),(1528,128657893703713),(1533,62125561430054),(1534,1835041),(1536,463901001343385614),(1538,16644964449),(1542,66526963793952),(1543,981870488794701856),(1544,123159932780577),(1545,113259361976353),(1546,15033663521),(1549,62126433959983),(1550,1277985),(1551,72544035498868367010684970),(1555,8855473083357954695207),(1556,136354475212833),(1558,11812552750),(1561,11811536935),(1563,614088990132480194011349073999),(1565,127005875372078),(1567,508960089374588960),(1571,10201784459),(1574,252556997199629658077849288746),(1577,12683968544),(1584,1013424829015400495),(1585,63228093358106),(1586,63228026109978),(1587,9150638968851158327395),(1588,132503030800430),(1591,136901614207129),(1594,1747458235386396716),(1595,131951059927073),(1599,12684034080),(1604,43433863626774),(1605,12415631392),(1611,224306882355276),(1620,101717107900569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd84176816f0549 0x12408e833d043e 0x29e2024c0e103f2 0x4241ab816f834e) (w 0x2a409881730092 0xcfa024c73d0052 0xc3c166816d0072 0x1c7c60a861301c2)) (q (w 0x1d62014c0290092 0x47c19e87011466 0x126634826c8073 0x1d12054c75f0071) (w 0x139c28a84ad015e 0x432057c0ad036e 0xd6c05786f7019a 0x76c014833f01c6))) (q (q (w 0x40c054814b04f2 0x436410874a815f 0x189a098c91f0ade 0x25cc37d80f70e5a) (w 0x105412483710042 0x4c420c86170b82 0xaf40f1810303b6 0x16941d9817f0aea)) (q (w 0x1c153814b103e 0x2bc49383c50206 0xa413280a9022e 0x1cd432782048043) (w 0x3de6338744815f 0x11442e78bed0e8d 0x76c05780210fe6 0x45c13c81390206)))) (q (q (q (w 0x12414740218152 0x45c0a58021020a 0x8601481390152 0x48419e88c9062d) (w 0xce403140498236 0x84014875f04ca 0x2a640387a48043 0x6ca057c0290206)) (q (w 0xddc16f41319052 0x3340988be90fe6 0x1e945538111055a 0x1c04057871f182a) (w 0x8601482650042 0x18639e80610e45 0x86010860d0051 0xa8418d852f06a1))) (q (q (w 0xb82057c10301d6 0x7dc0058335034e 0x224c0fc811b06aa 0x2bc084810f185a) (w 0x1de0818077059a 0x293c05e89a90e79 0x18ac18e816d054a 0x67409b80470016)) (q (w 0x84014860d00f6 0x1e945eb82ce815f 0x1ec14480af182a 0x1e941b140af8042) (w 0xcf405782491052 0xa4010807b0512 0xcf46458894815f 0x1fcc48080070512))))) (q (q (q (q (w 0x1cf20b9c0770272 0x5cc3ac82810716 0x8bc42e41738c1a 0x47a0cec60d0256) (w 0x31a40fc81b398a6 0x6740b982491126 0x2bc5fe80770a5a 0x2a03bc0210052)) (q (w 0x76417540af80f6 0x30b408b833f034e 0x5ce0108077021e 0x2bc0b9882900c1) (w 0xa403b8109021e 0x9c3f740218042 0x472014c62b004f 0x9c53c4061867a))) (q (q (w 0x1de08d8105004f 0x1caa057c81103c9 0x2dfa0b9c715186e 0x1caa0cec14d18ca) (w 0x924251845907de 0x1fbc006802906e2 0xefc01d84ab0102 0x21120dbc0cd0ab2)) (q (w 0x28143118b85192e 0x2dfc06380cb0dfa 0x534439814f007e 0x6dc380403f833a) (w 0xccc0d883fd007e 0xf0201fc0210a5e 0x188c05c419d8042 0x42c040800d0086)))) (q (q (q (w 0x1c043a98873020e 0x4dc0c187310362 0x18a05cc52d03aa 0x1dc466812502be) (w 0x14b405c81d5012a 0x840d8803f033a 0x10b4050403f8c26 0x2e61c2870080ef)) (q (w 0xac21686150a19 0x294c5b8829b02b2 0x1d4c398874d0e46 0x8401f80b90e02) (w 0x672015c73d02ca 0xfe01581030152 0x12b42ff82b704ed 0x4b412e8183036a))) (q (q (w 0x28cc579821105ee 0x148c025897a8153 0x2a4509874d0e8e 0x9241088029067e) (w 0x16a40ed8af31466 0x239a025c2650362 0xac3ac804b05ee 0x12e3808021007e)) (q (w 0xcf4014828b181d 0x1d645798a330492 0x12c010803f0362 0x1cf4015860d0e02) (w 0xac13281310f4a 0xbdc1a2404b807e 0x2e638087590153 0x1d34529852300ed)))))) (q (q (q (q (q (w 0x2e203bc29b0e8e 0x1cea092c02b0c1a 0x14440a3860d011a 0xddc1dc888108de) (w 0x2a9c6088be90cfe 0x12c092870117e2 0xae010802b007e 0x1f9201fc07b0fc9)) (q (w 0x1cf401f81e5000a 0x1601580210a5e 0xb043d78a450629 0x2a5c05582e50436) (w 0x2e1c30982a90016 0xa840ff808507fa 0x40c00282750256 0x1cf2002c02b0042))) (q (q (w 0x1aca01fc02b007e 0x6c47887150ae6 0x30143ac801b0f4a 0x6e01f802b0042) (w 0x1c9439d805f0e2d 0x8401f801b0e66 0x84002852d02ee 0xccc3a640058056)) (q (w 0x219c079401b8a5e 0x2f41a9815106e2 0xc2418c82e5030a 0x1d413d818303f2) (w 0xacc13b403f81c2 0xd8c0b385990386 0x97c2178a8b044a 0xfe01f85230d82)))) (q (q (q (w 0x7e409c82610241 0x3c070827b0102 0x1d4c01f87308097 0x1d1c00d852f0666) (w 0xfe02587a48037 0xccc01f860d0035 0x8401580050a5e 0xdec03b401b8e7a)) (q (w 0x1cc43918423142e 0x843a987470e9a 0xfe29783330036 0xee4291840b0141) (w 0x14306803e8097 0x11641dc867c800b 0x2a9c6088be906ee 0xa6c025403f97e2))) (q (q (w 0x1cd45678717085a 0xfc00287330e4a 0x8429783330036 0x1d12002c02b027a) (w 0x13b4631401b821a 0x90c03f80b68043 0xecc06b874c8057 0x1c191892703b6)) (q (w 0xe2015c07f0056 0x40c19f87f3015a 0xd2201fc02b03ba 0x484158835512d6) (w 0xfc0608339055e 0xae015852f000a 0x47c13c80cf0409 0x1d343ac8045067a))))) (q (q (q (q (w 0x1c19181db0206 0x25841b7402b8056 0x118c270403f8252 0x2cbc01f404b89ee) (w 0x1fc04a852d0146 0xfe002804b008e 0x1c0203ac7f90bb1 0xfc26487230132)) (q (w 0x1564380402b8056 0x23609c808080ff 0x22a04cc02b010e 0x286014808b8492) (w 0x4e401580870132 0x1d340dd87468133 0x21c0ed87230e62 0x11204cc02b0132))) (q (q (w 0x264022c75900c2 0xac081808c80c3 0x40c01581390142 0x25c0ac8bae8057) (w 0x25e61980cd15b2 0x1c0204cc14b00e9 0x22c0158061012e 0x9c121402b808a)) (q (w 0x7c0f540278362 0x18603a811a803f 0x3072015c75f0055 0x31438040758222) (w 0x1d6407580cd04f2 0x200c08d408b8e02 0x2b6413c82ed0d8a 0x40c0f5818505b2)))) (q (q (q (w 0xcd43808155019a 0x22c60e8283003e 0x741a4401f8056 0xce5978c1d0066) (w 0x116425183710a1d 0x22e3808731019a 0x14015801f0066 0x48413c83ae8067)) (q (w 0xce38080330eb2 0x12f452484db1111 0x2cbc0888681172e 0x22c0134097800a) (w 0xac00f8033012e 0x175c248874e8067 0x26243538857027e 0x295c0e7820b004a))) (q (q (w 0x52c01481830fde 0xa8c460800b01ce 0x25401f8137183a 0x6c400f852d02aa) (w 0xa601980050056 0x4544608117004d 0xcc0148c1d0222 0x9e00f852d0056)) (q (w 0x1d4c3ac8bab0e8d 0x14308874d0e46 0xf5a014c01f004e 0x25409c80990746) (w 0x1402584fb053a 0x9c60e852d02aa 0x9e0158029003e 0x4dc19f80430305))))))) (q (q (q (q (q (q (w 0x9e406e888a8067 0x1c0401382a31182 0x9e014801f0a5a 0x230413c81170455) (w 0x30740888115019a 0x7c2968029004e 0x1d1a00fc02b0e02 0x9e398872313a6)) (q (w 0x7a014c1db0239 0x1200fc0050c1e 0x21c13a402b8c1e 0x2a01fc01f07fa) (w 0xbec043c10f0212 0x22e1ac801f000a 0x22c057852f0279 0xfe1ac803f003e))) (q (q (w 0x66c00e8c8b05c1 0xcf400282cf0692 0x1ec02383570512 0x1e4419f408b803e) (w 0x1ec02383570242 0xc0c36c4097803e 0x225427283b30036 0xa540f88361012e)) (q (w 0xcfc0ed8289067a 0x1ec02383570242 0x22c00f83fd04ea 0x740f0401b807e) (w 0x307416783490336 0x48419f860f0036 0x14023828906ae 0x23200dc01f00f6)))) (q (q (q (w 0xfc00d809500f6 0xc74175401b803e 0xcfc1ab82bb112a 0x4e43f98137003e) (w 0xa12045c01b007e 0x4e404580071202 0xfc00d852d003e 0x36c1b0408b812a)) (q (w 0x26b40378620811b 0xb3c15586e902f6 0x66c0de82590306 0xa6c046836106c6) (w 0x1cc439181370ea6 0x294c26b406f867a 0x1c8c0138459028a 0x5dc03780278e62))) (q (q (w 0x1cc408f84030a5a 0x286a037c01f0e46 0x5da033c067084e 0xfc296801f00ee) (w 0x6c045806e811b 0x34046406f807e 0x1c8c013806f06ae 0x14b409c81770e62)) (q (w 0x22c00f803f0036 0xa840c28648801b 0x82c16d81f880df 0x2340378280811b) (w 0x9e438d80670d82 0x22c00682a10242 0x7c3a9803f0036 0x1430880050c1e))))) (q (q (q (q (w 0x53c008814c801b 0x53405e82ea8023 0x43c19f81a700ea 0x7c006811701fa) (w 0x7c03d80808037 0x1da033c139007e 0x19c39180270022 0x3407e801b0e62)) (q (w 0x2334005401b807e 0x14b400f801b050a 0x6e0068139007e 0x105c1b887db0e8d) (w 0x1ec3a9800b009e 0x9e0c28759003e 0x1a9a024c01b0091 0x60c005824f005e))) (q (q (w 0x7c09980ed02be 0x3408c811502aa 0x1240ab86e90236 0x9c53c402f8036) (w 0xbc0a1801b001a 0x1dc3914027803e 0x5bc1ab810902e6 0x3400d80fd0022)) (q (w 0x7c01f802f004e 0x1c6c5298c648023 0x9c008807502e6 0x3407e802f04f2) (w 0x1ea4030400d807e 0x14b400f800d0256 0x14308801b007e 0x232431540058056)))) (q (q (q (w 0x25fc10187c6801b 0x67c1ca4011929a 0x4dc002825d0306 0xe40758c1d0a62) (w 0xe9c5ef85768037 0x6ac1c384150a92 0x14298801b067e 0x11a4072401b81d6)) (q (w 0x150c287401f8096 0xa8c19e80eb001a 0x20cc1af4027823e 0x67c31588a90416) (w 0x7c0138c1d057e 0xcf419f86130ea6 0x1400d811f0586 0x14467833e8037))) (q (q (w 0x27f200fc0eb0a62 0x143ac82f714c6 0x1c38080eb0a62 0x1fca00fc01b003e) (w 0x294c2c2402788d2 0xcc013802b8e9a 0xbdc1af825f0d82 0xcf409c81db0eb2)) (q (w 0x217429080eb0e02 0x1d4c08f8c1d01da 0x6c00f80390e46 0xebc380401b8242) (w 0x6e00d82790eb2 0x40c31585410a1d 0x40c09c8900803f 0x1cc4478873c805f)))))) (q (q (q (q (q (w 0x38c139833e807f 0x6c298827f0306 0x40c01c8137000a 0xcfc12e81828093) (w 0x1e9441482e704fe 0x14c40248611182a 0x6c0028103026e 0x11600d83ff008a)) (q (w 0x140a58269051d 0x148454a855e8093 0xcc42e83c9004e 0x2fc43d280ed04d6) (w 0x47c01c8155183a 0x76c08181390092 0x25400d80450c22 0xe52013c75f0037))) (q (q (w 0x1d6417b8ad9030a 0x40c29880050e02 0xe7c1b38bc88067 0x14087833f0356) (w 0x40c298801b01fa 0x8437b40398066 0x53406683910db6 0xfe01f87588043)) (q (w 0xcc01c80458c22 0x20a4173833e8073 0x184460a87a5022a 0x6c00280330072) (w 0xb0c1458c1c8067 0xac3914039800a 0x76c08a88c10a42 0x58c01c8103022e)))) (q (q (q (w 0x9c60e801b00ea 0xd9c3d2402b8066 0xa2c0d5802b0c22 0x58c0198027183a) (w 0x81a015c01b000a 0xc8414140338b7a 0x1400d8027183a 0x2f4461d401b8056)) (q (w 0x7ac2984027851a 0x1400d80270352 0x83c0f88246804f 0x1d41b2402b8352) (w 0xae42bb836b08d6 0x91c454832b0a96 0xac03c800b0652 0x83c19b82ed0272))) (q (q (w 0x6a43a980270256 0x2a013c0050036 0xcbc0128b5703f6 0x21dc2a386bd0306) (w 0x40c09b81390a62 0x1400d80270352 0x224c12a834e804b 0x6a401282810636)) (q (w 0x96002801b004e 0x2c194803303b1 0xcdc09c802b00f2 0x9c012812b0312) (w 0x6e002801b0352 0x15b2012c4a51299 0x10641b7846514b6 0x151400f841507d6))))) (q (q (q (q (w 0xad40c1825d0c1e 0x1400d8911026e 0x2552013c1030a62 0xf14305836f04b6) (w 0x18ac4938541081a 0x47c16381f1000a 0xad40c1833f01c6 0x1400d8911026e)) (q (w 0x9400f860a8057 0x7c401383710056 0xcfc071811f058e 0x40c29882b50306) (w 0x7e09b80050036 0xec3118c970e79 0x128c24f814d002a 0xdbc1ed807f1232))) (q (q (w 0x5600d80050ad2 0x119400a89130c15 0x23c09c87f308a2 0x47c16381f10c1e) (w 0xad40c1833f01c6 0x4dc002801b0a62 0x1b0a00ac103003e 0x84012c5170202)) (q (w 0x7c00a8a230e7a 0x38c307825d0dd2 0x14c415a8183067e 0x4dc002801b0206) (w 0xcfc07181b2802b 0x92409b82b50306 0x40c298801b002a 0x13e42514015800a)))) (q (q (q (w 0xbc1b88701019a 0x1c0d5839f0a9a 0x7e0818531000a 0x60c307825d1829) (w 0x140818531056a 0xcfc00a801b026e 0x7e3af8015803e 0xb4059830501e1)) (q (w 0x1c7c3d2828318de 0x183c00f8155182a 0x14c415a8183002a 0x6c0028103026e) (w 0x53200fc095002b 0x318c5bf402195aa 0x183c51180fd029a 0x6c00f80870506))) (q (q (w 0xae13d8062804f 0x9c00f82830389 0x1400d80150642 0x7e105862a802b) (w 0x541a1833d0019 0x1409b8183033e 0x1c8c43786c0801b 0x10c013c701019a)) (q (w 0x195c0068387005f 0x1400d81370306 0x3d4010400d812a 0x3640ba892b0c06) (w 0xa2c33a80ab013a 0x183c01e801f067e 0x15ac0cf816301fa 0x1400d8015022e)))))))) (q (q (q (q (q (q (q (w 0x9c1058824803f 0xcfc055892b0712 0x67c00d8657022e 0xbc00a801f000a) (w 0x3409b8183003e 0x9e0af828a803f 0x180c302809b0041 0x1fa42a180350d42)) (q (w 0x4240278865082e 0x89c122800b14f2 0x18c0be802702ea 0x6c30783210056) (w 0x3407e8005002a 0x42401b4021803e 0x87c50882450016 0x183c0318c2d05b6))) (q (q (w 0x34002834d0036 0xc8400a8021003e 0x183c5fe8005003e 0x1344398400d8036) (w 0x119c228879f0766 0x183c10e84691446 0x54006817f057e 0x10d45e7401f8036)) (q (w 0x49a010c175075a 0x8400f873d004a 0x2c23480a71446 0x4e40f8821d0c1e) (w 0xa3c162833d0672 0x340bf82bf0dd2 0xa3a00fc0150036 0x9240d6402198a6)))) (q (q (q (w 0x5fc19c801f0042 0x5400d800d03aa 0x3b4164401f8ebe 0x17ac00f8c1d0e3e) (w 0x54307800d01ce 0x3600d860d0036 0x6c18c8309048d 0x16002800d0352)) (q (w 0x1d1c3a68a811235 0x20c37c400d8e02 0x2fec3c78ad705ee 0x309c5768ad8802b) (w 0x55409d8c148037 0x2fec1b68236803f 0x307c38e402184a6 0x14297823f0042))) (q (q (w 0x5600a84608043 0x1fd45c781470649 0x2fec11b878915ae 0x6c002870104a6) (w 0x15e401080150e02 0x1d4a00ac1db000a 0x5600a8005001a 0x860a881f3029d)) (q (w 0x6c006852f03a5 0x3600280150e02 0x56106863f042d 0xa412987890e8d) (w 0x6e3808adf067a 0x9613e82ef05a5 0x6e002801b0ea5 0x2762013c1db0241))))) (q (q (q (q (w 0x9a014c0050c1e 0xa416c8bfb04f2 0x1438080cd02ca 0x36006801b0c52) (w 0x6441f0861518e9 0x6e11d897b0b0a 0xb5c03489311309 0xbdc5798021004a)) (q (w 0xb5a013c18f0eb2 0x9457989851262 0x960348071175e 0x1d1c2bc80270009) (w 0xbc416940278e02 0x17d40f4402984fa 0x62c10981e703be 0xa43a6852306a6))) (q (q (w 0x188c5aa4029831e 0x24c06481bf03ce 0x14ec0a88b6d1802 0x18dc390402b831e) (w 0xac35f837100e2 0x3dc3a581c1101e 0x143a385a90052 0x9e00680270e02)) (q (w 0xe4c0df86230ac5 0xd4c53582390032 0x3430680268033 0xa61ae8b6c804f) (w 0x21d420a83710021 0x1c41e484450c22 0x33416b848d0052 0x18343808005031e)))) (q (q (q (w 0x16a008c00d004e 0x34008802b82ca 0x70c29f4011804e 0x16a4402852305ee) (w 0xa459d86890c1a 0x63c16b82d9050e 0xac0028701019a 0x36013800d0022)) (q (w 0x1e3c179801517f5 0x1612008c25315be 0x8cc1b88419136a 0x564d388910efe) (w 0x1c0400680fd10e5 0x1a240bc817a804f 0x941188af28053 0xb5a012c0710e42))) (q (q (w 0x2d1c4f4402f8462 0x198c59d845d121a 0x2b7c17982ef0052 0xce5cf806d0f1e) (w 0x156201ac9e70009 0x1201bc0050732 0xe6002839903a2 0x156201dc7fd0475)) (q (w 0x1401c860d004a 0x1d4c0198558804b 0x941fe8533000a 0x65c39e4027804e) (w 0x18443068033825e 0x963808025004e 0x9e18681a30631 0xe60388a3113cd)))))) (q (q (q (q (q (w 0x1d4c00282530e46 0x3bc0c1403d804a 0xbac09081f10346 0x29d45bd404385ca) (w 0x13e306803c8093 0x21c400d822d0031 0xea00cc0910a46 0x9344c286390332)) (q (w 0x12d40ad85cc8077 0x2c1459c865d0bc2 0x9e439e87590b0e 0x3f4125824d0086) (w 0x279c2108039017a 0x142bc80710a66 0x32c17e803a8087 0x1d643a68beb06f2))) (q (q (w 0x24401c80710e7a 0xb2c02189e70842 0xf4299804f0b52 0xf43088005004a) (w 0x17844c640398e46 0x21ec25c403b8bc6 0x7c401d85ff0306 0x2c144db822305da)) (q (w 0x10842c380bd01fa 0x1d64193807313ce 0x1cf4297800500e2 0xf401287230c22) (w 0x192201dc039009e 0x92c438801b045a 0x1d1c3a689b70a46 0x1c44f384210122)))) (q (q (q (w 0xec39180050b52 0x11da00dc039007a 0xd5c32d81410a42 0x48c08d864104f2) (w 0x6145fd81db041a 0xacc19e80690632 0x1e3c56f89b705da 0x15e42fb875314e2)) (q (w 0x1caa01cc0050c1a 0xe201dc737009a 0xe6012801b001e 0x94c3a080190e91) (w 0x5440a780490496 0x29c402440198bee 0x31c431403d800a 0x15ec02380030e62))) (q (q (w 0x77c120832d0016 0xc640c28bfb03b6 0x2b7c17682b3067a 0x1d4c3a68a710f1e) (w 0xf400785f70596 0xe43068533000a 0x47201ec0250036 0x2fec00581db0a0a)) (q (w 0xc640018185011e 0x148c17682b3067a 0x1d343a3878f15be 0x642fb82cb0ea6) (w 0xf43068005001e 0xe01c80250036 0x30341a384ef0ee5 0x86418080ff187e))))) (q (q (q (q (w 0x3e159872f0e4a 0x2c1ab81fb05c9 0x24fc00485908033 0xcf400c83d101f6) (w 0x143c78adf05da 0x6c012807b0ea6 0x11c1ab82968013 0x13641b04019800a)) (q (w 0x32c4c3817b05fa 0x1d44395824b049a 0x3f400c884f136e 0xe60028151029e) (w 0xf602381870031 0x2de462684190441 0x10e159825303b6 0xb9452780bd077d))) (q (q (w 0x126005835702da 0x94c56f800f0f1d 0xdc40978964801f 0x1b0400b836b0ef6) (w 0x1e3c1768049001e 0x19403483fd0076 0x14cc4518039007a 0xdd2007c0050a62)) (q (w 0x5b412082e30f62 0xee002800b06ae 0xec02188650239 0xbb419e86c10886) (w 0xe04165878f15be 0xe4032800f0162 0x1429885331146 0x9400d80090ea6)))) (q (q (q (w 0xf4414f40098006 0x2c0fd80a4801f 0x2b7c19e811b03b6 0x3c3a98357000a) (w 0x5201cc07b0a5e 0x1d1c3ac874d0a46 0xe4002884f04a6 0x6c00180090ea6)) (q (w 0x43c18e4009804a 0x3bc00582e505d6 0x11c1b981a106ae 0x5603d8611007e) (w 0x5201cc03d0089 0x24012801b0006 0x5403d8038802b 0xc00d80250012))) (q (q (w 0x26307873c8007 0xa1c22e8a091219 0x1040c2818d0226 0x2b9c64482370472) (w 0x132430780cd17d2 0x18a4129815702ca 0x16c200ac0050006 0x152c321854f0682)) (q (w 0x6140c683710c42 0x8dc11c810b0946 0x2b9c64484590806 0x183c0668be91822) (w 0x18a40b28253002a 0x15e400280030e02 0x231c20e8310802b 0x1c425183bb0952))))))) (q (q (q (q (q (q (w 0x1c8c22c89630806 0x6e39887530eb2 0x9638a83250e41 0x6ba01cc2f906bd) (w 0x4842c48183034a 0x604076837112d6 0x114414e809f0946 0x444309834909f6)) (q (w 0x1c0406681550dd2 0xc0ab8015000a 0x94c17b80388077 0xe6002872b0e5e) (w 0x33400a803b0035 0xc8a00ac0050e02 0x44411b81db05fe 0x94c3078c1515ce))) (q (q (w 0xc00a81650c52 0x144191403b800a 0x13ec0ca829d1202 0x1ba408886130692) (w 0x55c00a80050076 0x59400440158006 0x1400a801b0006 0xa004c701019a)) (q (w 0x26004801587fe 0x2eba01dc1110dd1 0x2b9c5658ad90c1e 0x3340b2815300e2) (w 0x3f400280030e02 0x184a004c009001a 0x8dc0ed82cd004e 0x305439b8ae704a6)))) (q (q (q (w 0x1c4203403d82ca 0x4d420c8723007f 0x11440aa849f094a 0x13ec14e83b30692) (w 0x11b40a181208083 0x181c23f85310b12 0x101c1b884190a3e 0x1c8c1d981551072)) (q (w 0x13ec14e80410292 0xec01e86e90692 0x14004800302ae 0x1061878318807b) (w 0x94c11c81850c26 0x59438f873715ce 0x1400180090c1e 0x11660e80028087))) (q (q (w 0x214c17684a90ffd 0x32c0c282e909ae 0x75c11c80bd028a 0x29c400d84590806) (w 0x6e39887530eb2 0x24002803d0086 0x92024c7230006 0x1240388149028e)) (q (w 0xc002803d0086 0x9600183ff0a66 0x1c423783b300ad 0x2a9c60a8be90222) (w 0x21ec01f89ca807b 0x14f420c82cf0016 0x11fc2428135027e 0x15c11e846d0766))))) (q (q (q (q (w 0x114088834909f6 0x240018155007a 0x3e201ec005004a 0x129418780410392) (w 0x274c4908c29017a 0x2fa438f8c1100be 0x6a01fc155154e 0xf401f80710c1e)) (q (w 0x140018009004a 0x100401f401b8e46 0xf42af86d50832 0x6c01583c906ee) (w 0xc0028009004a 0x44406a893a8013 0x119400e80588037 0x55405d836f03de))) (q (q (w 0x1c7c60a87a5008e 0x744888612803b 0x6c1e683c50a62 0xc60a87a50012) (w 0x8fc01880188037 0x44400d852f001a 0x6e0048003182a 0xdac00583870ef5)) (q (w 0xf342988299032a 0x183c1a484fb053a 0x240238005008a 0x1ec00c401b8036) (w 0x8fc0228111001a 0x36004801b0a5e 0x3b4305856b0305 0x177c13c811f18de)))) (q (q (q (w 0x6629085c90b9e 0x6401186090a89 0x128c1b881550302 0x17426b401988b2) (w 0x14c443081ae8037 0xdc400d80fd0032 0x3344f484a3094a 0x30543d280090e02)) (q (w 0x1460884590e3e 0x7a00cc00d0006 0x5c02a8119016a 0xc3c0b682cf0016) (w 0x2400c8031004e 0xc38f8c150f4a 0x1fac0b540178c26 0x665ee84430072))) (q (q (w 0x162411b8c61081d 0x173c13c812103b6 0x51c05885310a42 0x128c1b8801b01fa) (w 0x334002801908b2 0x24307800d0e02 0x6600b80450006 0x57c0058ca902d9)) (q (w 0x5741bf893f0d96 0x1ec5ee816b0886 0x1a9c1e784928037 0x2f425284430252) (w 0x128c24e84011312 0x240aa83710702 0x1e8200ec00308b2 0x14840c185cf04f2)))))) (q (q (q (q (q (w 0x15340d18182803f 0x3b42f8801d003e 0x1ec307837f02be 0x11400c801b08b2) (w 0xc004800d002e 0x6403d80450506 0x3b409f401b8012 0x26242f785f10922)) (q (w 0x183c0aa8381003a 0x2c414180030012 0x3400d85310e62 0x1ec00b80450c1e) (w 0xa00bc0190012 0x94c11b401997fa 0x10041b887aa8037 0x1e54200401d8886))) (q (q (w 0x209c63b87710832 0x643078731003a 0xc00280170012 0x8da001c015001a) (w 0x3f416e4009904e 0x144f3814f017a 0x14038800304ea 0x2cf2006c00304ea)) (q (w 0x1c7c00ac00515aa 0x60c2b3887c802f 0xc9c3a785ed06d6 0xd422740198a56) (w 0xeac4fb401d800a 0x44427d834b0e86 0x14ac0aa8c1d0d4e 0x7200fc0030402)))) (q (q (q (w 0x5c307801f0c22 0x84367401795aa 0x1c43808005017e 0x7e2bc800513ce) (w 0x1bcc38c80bf00d5 0x14001801f0d92 0x8600b871f003f 0x30a00fc017003d)) (q (w 0xddc568870f0c22 0x272c307853715e2 0x5c010801f0e02 0x27b40c14017800a) (w 0x98c0d182c7078e 0x94444a820f0002 0x4ac29587d103fa 0x1c7c00640018006))) (q (q (w 0x3400b401f802e 0x57400d86d28043 0x76c002827500e2 0x8460e8003010a) (w 0x5e00b801f0c22 0xa5a00ac07d0029 0x4ac00282dd188e 0x1084002401b8006)) (q (w 0x1b2a00fc00304ea 0x55c01d86d10936 0x9d4002801f02ba 0x5400d80fd0006) (w 0x2dbc0c14015802e 0xf2c077800b06de 0x74c0ea82710e86 0xc295838d0326))))) (q (q (q (q (w 0xda42b5887c802f 0x7540778ab30306 0x14ac1c683dd0a56 0x7e295823e8037) (w 0x1400182f506f9 0xff413a87010db2 0x26ba010c003002a 0x1408281af0f52)) (q (w 0x8e00183fd04ea 0x19b407381cb0305 0x1c1c388c10eda 0xe044c440078046) (w 0x1844044851f082a 0x110c3808c1d02aa 0x1c7c30786c50d4e 0xc00a83fd04ea))) (q (q (w 0x63c56c40238042 0x1c04002802315e2 0x8438f860f0d8a 0xc00a83fd04ea) (w 0x279c0358718802b 0x12010c0050006 0x1562011c00300d6 0x29844274025969a)) (q (w 0x9400240278dfa 0xae27f834a804b 0x5a010c0cd0041 0x8401340178ebe) (w 0x5e3098017000a 0x5e00b80530e01 0x2a406689e70e41 0x9e00b860d000a)))) (q (q (q (w 0xdba018c3d3053d 0x64016846301be 0x109435680310016 0x1bfc379891f0832) (w 0x9c447080270dee 0x54001852b0372 0x1c0200cc0170c1a 0x176a00cc0190042)) (q (w 0x118c2418591022e 0x10f421b85b70cd2 0x5c00c83cd0826 0x31fc11a40178006) (w 0x21ec17683070306 0x99c198800b0676 0x5e00a8003002e 0x12ac253865d0051))) (q (q (w 0x65c17982ef187e 0x14cc129878f15be 0x17dc00287530033 0x1cf438080030036) (w 0x12ec014401b802e 0x44168818f0fea 0x1e3c56f82f305de 0x1d4c00285f70af2)) (q (w 0x4600d80170e02 0x1c8200dc0cd0039 0x94c5cf8ad715d2 0x145cf8758803b) (w 0x4600887530e02 0x5fc0be808506a9 0x34c18f826f04c6 0x1f2c187804101a2))))))))) (q (q (q (q (q (w 0xc0958015000a 0x600886130002 0x1a008c0370e01 0xc9c008890f001e) (w 0x400b80030a56 0x33401187468003 0xc09e80010e02 0x92003c60f0003)) (q (w 0x6a007c005003a 0x184400f8701000e 0x22ca008c0010006 0x1844007401788c6) (w 0x4a4523400f8e02 0xc008800f002e 0x3a008c0070002 0x400180110402))) (q (q (w 0x2e7c35f400f800e 0x1f9c2478506802f 0x229c08284bd1112 0x5c42218a8f02d2) (w 0x6e0018201002a 0x54403280170521 0x4400780050036 0x18440668001000e)) (q (w 0x600687010002 0x1b7c00a400797fa 0xb940fa81c6801f 0x3ec077800f0312) (w 0x54001812b010a 0x5e30780068023 0x304c03889e50d75 0xe7420c84470eda)))) (q (q (q (w 0xf341b78135074e 0xac14e804b097a 0x55400284fb0222 0x460e8015000e) (w 0x3f417c401b8006 0x1c4129815306be 0x1d1438c874105ee 0x6c1008005019a)) (q (w 0x1c040038611002e 0x40018c1d0022 0x1c44948b6c803b 0x154441e401f831e) (w 0x63c00f87210e3a 0x184400b8005003a 0x30740088701000e 0xbe200ec0010006))) (q (q (w 0x2a3c1af800b022a 0x1adc17b825302d2 0x4438087450e82 0xc308820102aa) (w 0x2e00a8161000a 0x63c56c848f1065 0x1400d801d0016 0x55400880070e02)) (q (w 0x5c00a8001183a 0x1d4c00c87228003 0x142fb80cd13ce 0x8a003c60d0e7a) (w 0x1b43a3818f0026 0x2b7c4db82f305de 0x1d4c00282530f1e 0x1e380860d000e))))) (q (q (q (q (w 0x1c845d7802f15e5 0x33401989e702a2 0x343808007000a 0x1fc4007400797fa) (w 0x9240c4820f01d2 0x1411d8237030a 0x2e0ed80150006 0x2e4007c60f000d)) (q (w 0x278c2038c128023 0x4d420c8129088e 0x118c1d9849f094a 0x13ec1a4829d08a2) (w 0xc0088c1d02aa 0x1ff2009c005000e 0x201417982ef031a 0x94c60d82370472))) (q (q (w 0x18440a981070ea6 0x3340078001000a 0x306a000c0070e02 0x4397872b05ee) (w 0x4c0a980fd05f2 0x184438080cd001e 0xe6400280070022 0x55460e848f000a)) (q (w 0x1b0400380150022 0x34000c01102c2 0x40058008801b 0x184404281db000a) (w 0x1c40068155183a 0x40018275000a 0xe 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h71 h79 h95 h96 h97 h107 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u43 := (R (R (R Z4123 u62 62) u107 107) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2563651 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1070 u81 81),Z1965,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z398,Z1245,(R u98 Z2148 98),Z3771⟩,⟨(R u15 Z622 15),(R u32 Z1412 32),Z2368,(R (R Z4049 u62 62) u126 126)⟩,⟨(R u82 Z910 82),Z1778,(R (R (R Z2722 u55 55) u61 61) u181 181),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1114 82),Z2017,Z3325⟩,⟨(R u65 Z441 65),Z1277,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3854⟩,⟨Z664,Z1464,Z2488,Z4112⟩,⟨Z951,(R u98 Z1828 98),Z2783,Z951⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),Z2045,Z3521⟩,⟨(R u43 (R u15 Z519 15) 43),(R u82 Z1325 82),Z2267,(R (R Z3917 u62 62) u126 126)⟩,⟨Z721,(R u32 Z1502 32),Z2630,Z4154⟩,⟨(R u18 Z984 18),(R Z1875 u33 33),(R Z2908 u119 119),(R u18 Z984 18)⟩⟩,⟨⟨(R u15 Z302 15),Z1205,(R Z2089 u33 33),Z3642⟩,⟨Z575,(R Z1388 u95 95),(R (R Z2325 u111 111) u125 125),Z3952⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z2671 u50 50),(R u32 (R u15 Z785 15) 32)⟩,⟨Z1032,(R u34 Z1911 34),Z2968,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1076,(R (R (R Z1983 u47 47) u55 55) u167 167),(R u128 Z3115 128)⟩,⟨(R Z402 u71 71),Z1254,(R u98 Z2157 98),Z3799⟩,⟨(R u15 Z632 15),Z1424,(R Z2381 u126 126),Z4059⟩,⟨Z924,(R (R Z1794 u97 97) u107 107),Z2745,Z924⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1121 82),Z2025,Z3385⟩,⟨(R u65 Z449 65),(R Z1286 u81 81),(R u43 Z2226 43),Z3896⟩,⟨(R Z668 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4128⟩,⟨Z961,(R u98 Z1838 98),Z2859,Z961⟩⟩,⟨⟨(R u65 Z226 65),Z1182,Z2053,Z3559⟩,⟨(R u15 Z529 15),Z1337,Z2276,Z3928⟩,⟨(R u15 Z729 15),(R Z1525 u62 62),(R Z2643 u119 119),Z4158⟩,⟨(R u82 Z999 82),Z1882,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u82 Z999 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1215,Z2109,Z3665⟩,⟨Z599,(R (R Z1392 u95 95) u123 123),Z2330,(R (R Z3960 u62 62) u126 126)⟩,⟨(R u32 Z796 32),(R u98 Z1735 98),Z2681,(R u32 Z796 32)⟩,⟨(R Z1044 u17 17),(R u34 Z1922 34),Z2994,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),(R (R Z2006 u71 71) u111 111),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u1 Z417 1),Z1262,(R u98 Z2163 98),Z3816⟩,⟨Z638,Z1436,Z2453,Z4063⟩,⟨Z936,(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z936⟩⟩,⟨⟨Z184,Z1135,Z2033,Z3491⟩,⟨Z486,(R u18 Z1297 18),(R u43 Z2231 43),Z3906⟩,⟨Z700,Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4132 u62 62) u126 126)⟩,⟨(R Z966 u81 81),Z1850,(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1190 32),Z2064,Z3602⟩,⟨Z541,Z1349,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3935⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R Z1549 u96 96) u126 126),Z2652,Z4163⟩,⟨(R u82 Z1009 82),Z1894,Z2946,(R u82 Z1009 82)⟩⟩,⟨⟨(R u15 Z320 15),(R Z1230 u96 96),Z2117,Z3696⟩,⟨Z612,Z1398,Z2344,Z4034⟩,⟨Z821,Z1746,(R Z2695 u114 114),Z821⟩,⟨Z1052,(R u98 Z1938 98),(R (R Z3013 u114 114) u126 126),Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1107 82),Z2011,Z3319⟩,⟨(R u1 Z424 1),Z1268,(R u43 Z2179 43),Z3845⟩,⟨Z652,Z1447,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4108⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),Z2757,(R Z941 u17 17)⟩⟩,⟨⟨Z194,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2041,Z3498⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),Z2242,Z3913⟩,⟨Z715,(R (R Z1497 u95 95) u125 125),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4138⟩,⟨(R u18 Z972 18),Z1866,(R u128 Z2900 128),(R u18 Z972 18)⟩⟩,⟨⟨Z287,(R u32 Z1197 32),(R u43 Z2076 43),Z3635⟩,⟨(R (R Z563 u79 79) u107 107),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2307,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u15 Z781 15),(R u32 Z1618 32),Z2656,(R (R Z4167 u62 62) u126 126)⟩,⟨Z1021,(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z1021⟩⟩,⟨⟨(R Z378 u136 136),Z1235,(R u34 Z2128 34),Z3745⟩,⟨Z616,Z1404,Z2357,Z4044⟩,⟨(R u18 Z890 18),(R u43 Z1764 43),Z2700,(R u18 Z890 18)⟩,⟨Z1063,(R u98 Z1948 98),Z3091,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1071 u81 81),Z1971,(R u128 Z3109 128)⟩,⟨Z399,Z1247,(R u98 Z2151 98),Z3773⟩,⟨Z628,(R u32 Z1413 32),Z2370,Z4053⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,(R (R (R Z2724 u55 55) u61 61) u181 181),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),Z2019,Z3327⟩,⟨(R u65 Z443 65),Z1280,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3866⟩,⟨(R Z665 u79 79),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2499,(R (R Z4113 u62 62) u126 126)⟩,⟨Z952,(R u98 Z1829 98),Z2789,Z952⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2046,Z3524⟩,⟨(R u43 Z522 43),(R u82 Z1329 82),Z2269,Z3918⟩,⟨Z723,(R u32 Z1503 32),Z2636,Z4155⟩,⟨(R u18 Z985 18),(R Z1877 u33 33),Z2912,(R u18 Z985 18)⟩⟩,⟨⟨(R u15 Z305 15),Z1211,Z2096,Z3649⟩,⟨Z595,(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3955⟩,⟨(R u15 Z786 15),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R Z2673 u50 50),(R u15 Z786 15)⟩,⟨Z1037,(R u34 Z1912 34),Z2969,Z1037⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1077 18),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3121 u123 123)⟩,⟨(R Z403 u71 71),(R Z1256 u17 17),(R u98 Z2158 98),Z3800⟩,⟨(R u15 Z633 15),Z1428,Z2435,Z4060⟩,⟨Z926,(R (R Z1796 u97 97) u107 107),(R (R Z2747 u119 119) u125 125),Z926⟩⟩,⟨⟨(R Z165 u2 2),Z1129,Z2028,Z3445⟩,⟨(R u65 Z450 65),Z1288,(R u43 Z2228 43),Z3900⟩,⟨(R Z670 u79 79),Z1478,Z2525,Z4129⟩,⟨Z962,(R u98 Z1839 98),Z2872,Z962⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1184 32),Z2055,Z3560⟩,⟨(R u43 (R u15 Z530 15) 43),Z1341,Z2281,Z3930⟩,⟨(R u15 Z735 15),Z1532,(R (R Z2645 u119 119) u123 123),Z4160⟩,⟨(R u82 Z1000 82),Z1886,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u82 Z1000 82)⟩⟩,⟨⟨(R u15 Z315 15),Z1218,(R (R Z2112 u97 97) u107 107),Z3668⟩,⟨Z600,(R (R Z1393 u95 95) u123 123),Z2331,Z4030⟩,⟨Z814,(R u98 Z1736 98),Z2682,Z814⟩,⟨(R Z1046 u17 17),(R u98 Z1932 98),Z2995,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1089 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨(R u1 Z420 1),Z1264,Z2166,Z3817⟩,⟨Z643,Z1440,(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R Z4064 u62 62) u126 126)⟩,⟨Z937,(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z937⟩⟩,⟨⟨Z185,Z1141,Z2034,Z3493⟩,⟨Z497,(R u18 Z1299 18),(R u43 Z2233 43),Z3908⟩,⟨Z703,(R Z1494 u95 95),Z2594,Z4135⟩,⟨(R Z967 u81 81),Z1852,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z967 u81 81)⟩⟩,⟨⟨(R Z244 u71 71),(R u32 Z1191 32),(R u43 Z2065 43),Z3613⟩,⟨Z546,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3936⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z1550 u96 96) u126 126),Z2653,(R (R Z4164 u62 62) u126 126)⟩,⟨(R u82 Z1010 82),Z1898,Z2947,(R u82 Z1010 82)⟩⟩,⟨⟨Z323,(R Z1232 u96 96),(R u34 Z2119 34),Z3706⟩,⟨Z613,(R u32 Z1399 32),(R Z2354 u62 62),Z4038⟩,⟨(R (R Z826 u79 79) u96 96),(R u43 Z1751 43),(R Z2696 u114 114),(R (R Z826 u79 79) u96 96)⟩,⟨Z1053,(R u98 Z1942 98),(R (R Z3016 u114 114) u126 126),Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1108 82),Z2013,Z3321⟩,⟨(R u65 Z434 65),Z1271,(R u43 Z2185 43),Z3847⟩,⟨Z653,Z1452,(R u128 Z2473 128),Z4109⟩,⟨Z948,(R u34 Z1814 34),(R (R Z2778 u50 50) u62 62),Z948⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2042,Z3500⟩,⟨(R Z510 u66 66),(R u82 Z1319 82),Z2249,Z3914⟩,⟨Z718,(R (R Z1499 u95 95) u125 125),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4139⟩,⟨(R u18 Z973 18),Z1867,(R u128 Z2902 128),(R u18 Z973 18)⟩⟩,⟨⟨Z288,(R u32 Z1199 32),(R u43 Z2077 43),Z3637⟩,⟨(R (R Z564 u79 79) u107 107),Z1370,Z2311,Z3944⟩,⟨(R u15 Z782 15),(R u32 Z1620 32),Z2664,(R u15 Z782 15)⟩,⟨Z1023,Z1905,(R (R Z2961 u123 123) u125 125),Z1023⟩⟩,⟨⟨(R Z379 u136 136),Z1236,(R u34 Z2131 34),Z3749⟩,⟨Z617,(R u32 Z1406 32),Z2359,Z4045⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1765,Z2707,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1064,(R u98 Z1950 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1072 u81 81),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u128 Z3110 128)⟩,⟨(R Z400 u71 71),Z1248,(R u98 Z2152 98),Z3774⟩,⟨(R u15 Z630 15),Z1418,(R Z2376 u126 126),Z4055⟩,⟨Z917,Z1782,(R (R (R Z2726 u55 55) u61 61) u181 181),Z917⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1119 82),Z2020,Z3328⟩,⟨(R u65 Z446 65),(R Z1282 u81 81),Z2223,Z3868⟩,⟨(R Z666 u79 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4124⟩,⟨Z953,(R u98 Z1836 98),(R (R Z2804 u114 114) u126 126),Z953⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2047,Z3546⟩,⟨(R u15 Z524 15),(R u82 Z1331 82),(R Z2270 u107 107),Z3923⟩,⟨(R u15 Z725 15),(R u32 Z1512 32),(R (R Z2641 u119 119) u123 123),Z4156⟩,⟨(R u82 Z997 82),Z1880,Z2920,(R u82 Z997 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1212,Z2097,Z3651⟩,⟨Z597,(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3957⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2679,(R u32 (R u15 Z787 15) 32)⟩,⟨Z1038,(R u34 Z1916 34),(R (R Z2990 u50 50) u62 62),Z1038⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1081 18),Z1985,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R Z404 u71 71),(R Z1259 u17 17),(R u98 Z2160 98),Z3810⟩,⟨(R u15 Z634 15),Z1429,Z2446,Z4061⟩,⟨Z934,Z1799,(R (R Z2748 u119 119) u125 125),Z934⟩⟩,⟨⟨Z172,Z1130,Z2029,Z3488⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u43 Z2229 43),Z3901⟩,⟨Z671,Z1479,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4130⟩,⟨Z963,(R u98 Z1840 98),Z2878,Z963⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1187 32),Z2060,Z3561⟩,⟨(R u43 (R u15 Z531 15) 43),Z1343,Z2283,Z3931⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1534,(R (R Z2646 u119 119) u123 123),(R (R Z4161 u62 62) u126 126)⟩,⟨(R u82 Z1007 82),Z1892,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u82 Z1007 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1224,(R (R Z2114 u97 97) u107 107),Z3670⟩,⟨Z606,Z1394,Z2333,Z4032⟩,⟨Z816,(R u98 Z1739 98),Z2693,Z816⟩,⟨(R Z1048 u17 17),(R u98 Z1936 98),Z3001,(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1094 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3317⟩,⟨(R u1 Z421 1),Z1265,(R u43 Z2172 43),Z3823⟩,⟨Z650,(R Z1442 u96 96),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4104⟩,⟨(R Z938 u17 17),(R u34 Z1810 34),Z2753,(R Z938 u17 17)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2039,Z3495⟩,⟨Z498,(R u18 Z1303 18),Z2235,Z3909⟩,⟨Z705,(R (R Z1495 u95 95) u125 125),Z2597,Z4136⟩,⟨Z970,Z1854,(R (R (R Z2884 u55 55) u64 64) u184 184),Z970⟩⟩,⟨⟨Z275,Z1192,(R u43 Z2067 43),Z3632⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3937⟩,⟨Z777,(R (R Z1552 u96 96) u126 126),Z2654,Z4165⟩,⟨(R u82 Z1011 82),(R Z1900 u97 97),Z2958,(R u82 Z1011 82)⟩⟩,⟨⟨Z353,(R Z1233 u96 96),(R u34 Z2122 34),Z3726⟩,⟨Z614,(R u32 Z1400 32),(R Z2355 u62 62),Z4040⟩,⟨(R (R Z827 u79 79) u96 96),(R u43 Z1754 43),(R Z2697 u114 114),(R (R Z827 u79 79) u96 96)⟩,⟨Z1057,(R u98 Z1943 98),(R (R Z3017 u114 114) u126 126),Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1109 82),Z2014,Z3323⟩,⟨(R u65 Z437 65),Z1273,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3848⟩,⟨Z654,Z1453,(R u128 Z2481 128),Z4110⟩,⟨Z949,(R u98 Z1826 98),(R (R Z2779 u50 50) u62 62),Z949⟩⟩,⟨⟨(R u1 Z206 1),Z1156,Z2043,Z3505⟩,⟨Z512,(R u82 Z1322 82),Z2262,Z3915⟩,⟨Z719,Z1500,(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z4140 u62 62) u126 126)⟩,⟨(R u18 Z981 18),Z1868,(R u128 Z2903 128),(R u18 Z981 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1200 32),(R u43 Z2080 43),Z3639⟩,⟨Z565,Z1375,Z2320,Z3945⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1623 32),Z2665,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1025,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z1025⟩⟩,⟨⟨Z392,Z1239,(R u34 Z2134 34),Z3756⟩,⟨Z618,(R u32 Z1407 32),Z2362,Z4046⟩,⟨(R u82 Z906 82),(R u43 Z1766 43),Z2719,(R u82 Z906 82)⟩,⟨Z1065,Z1958,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1074 u81 81),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u128 Z3114 128)⟩,⟨(R Z401 u71 71),Z1251,(R u98 Z2154 98),Z3794⟩,⟨(R u15 Z631 15),Z1423,(R Z2380 u126 126),Z4056⟩,⟨Z922,Z1791,Z2736,Z922⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),Z2021,Z3351⟩,⟨(R u65 Z447 65),(R Z1285 u81 81),(R u43 Z2224 43),Z3895⟩,⟨(R Z667 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4127⟩,⟨Z960,(R u98 Z1837 98),(R (R Z2805 u114 114) u126 126),Z960⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2052,Z3553⟩,⟨(R u43 (R u15 Z525 15) 43),(R u82 Z1332 82),(R Z2273 u107 107),Z3924⟩,⟨(R u15 Z726 15),(R u32 Z1514 32),(R (R Z2642 u119 119) u123 123),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u82 Z998 82),Z1881,Z2922,(R u82 Z998 82)⟩⟩,⟨⟨(R u15 Z309 15),Z1214,Z2100,Z3661⟩,⟨Z598,(R Z1391 u123 123),Z2329,Z3959⟩,⟨(R u32 Z793 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2680,(R u32 Z793 32)⟩,⟨Z1039,(R u34 Z1917 34),(R (R Z2991 u50 50) u62 62),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z406,(R Z1260 u17 17),(R u98 Z2161 98),Z3813⟩,⟨Z637,Z1430,Z2448,Z4062⟩,⟨Z935,(R u34 Z1800 34),(R Z2749 u119 119),Z935⟩⟩,⟨⟨Z175,Z1132,Z2031,Z3489⟩,⟨Z455,(R u18 Z1293 18),(R u43 Z2230 43),Z3902⟩,⟨Z681,Z1481,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4131⟩,⟨(R Z964 u81 81),(R u98 Z1841 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1189,Z2063,Z3582⟩,⟨(R u43 Z532 43),Z1344,Z2285,Z3934⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R Z1548 u96 96) u126 126),Z2647,Z4162⟩,⟨(R u82 Z1008 82),Z1893,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u82 Z1008 82)⟩⟩,⟨⟨(R u15 Z318 15),Z1227,(R (R Z2116 u97 97) u107 107),Z3691⟩,⟨Z611,(R u32 Z1395 32),Z2342,(R (R Z4033 u62 62) u126 126)⟩,⟨Z818,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2694 u114 114),Z818⟩,⟨Z1051,(R u98 Z1937 98),(R (R Z3012 u114 114) u126 126),Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1103 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3318⟩,⟨(R u1 Z423 1),Z1267,(R u43 Z2174 43),Z3842⟩,⟨Z651,(R Z1446 u96 96),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4105⟩,⟨(R Z940 u17 17),(R u34 Z1811 34),Z2756,(R Z940 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2040,Z3496⟩,⟨Z501,(R u18 Z1306 18),Z2240,Z3912⟩,⟨Z706,(R (R Z1496 u95 95) u125 125),Z2610,Z4137⟩,⟨(R u18 Z971 18),Z1855,(R u128 Z2899 128),(R u18 Z971 18)⟩⟩,⟨⟨Z277,(R u32 Z1196 32),Z2074,Z3633⟩,⟨(R (R Z561 u79 79) u107 107),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3938⟩,⟨(R u32 (R u15 Z780 15) 32),(R u32 Z1617 32),Z2655,(R (R Z4166 u62 62) u126 126)⟩,⟨(R u82 Z1012 82),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),(R u82 Z1012 82)⟩⟩,⟨⟨Z363,(R Z1234 u96 96),(R u34 Z2125 34),Z3742⟩,⟨Z615,(R u32 Z1401 32),Z2356,Z4041⟩,⟨(R (R Z828 u79 79) u96 96),(R u43 Z1763 43),(R Z2699 u114 114),(R (R Z828 u79 79) u96 96)⟩,⟨Z1058,(R u98 Z1944 98),Z3071,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1113 82),Z2016,Z3324⟩,⟨(R u65 Z440 65),Z1274,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3849⟩,⟨Z663,Z1455,(R Z2483 u111 111),Z4111⟩,⟨Z950,(R u98 Z1827 98),Z2782,Z950⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1176 u71 71) u95 95),Z2044,Z3517⟩,⟨(R u15 Z518 15),(R u82 Z1323 82),Z2265,Z3916⟩,⟨Z720,(R u32 Z1501 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4153⟩,⟨(R u18 Z983 18),(R Z1874 u33 33),(R u128 Z2905 128),(R u18 Z983 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1202 32),Z2083,Z3641⟩,⟨Z574,Z1381,(R (R Z2323 u111 111) u125 125),Z3951⟩,⟨(R u15 Z784 15),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R Z2670 u50 50),(R u15 Z784 15)⟩,⟨Z1027,(R u34 Z1910 34),Z2965,Z1027⟩⟩,⟨⟨Z395,Z1242,(R u98 Z2145 98),Z3765⟩,⟨(R u15 Z621 15),(R u32 Z1411 32),Z2364,Z4048⟩,⟨(R u82 Z907 82),(R Z1769 u33 33),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u82 Z907 82)⟩,⟨Z1069,Z1962,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
