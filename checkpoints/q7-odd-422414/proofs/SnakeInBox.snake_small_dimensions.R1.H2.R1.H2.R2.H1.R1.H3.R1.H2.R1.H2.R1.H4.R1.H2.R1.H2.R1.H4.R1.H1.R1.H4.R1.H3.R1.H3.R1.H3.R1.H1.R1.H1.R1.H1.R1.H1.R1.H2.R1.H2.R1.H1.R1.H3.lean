import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2500068 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906349229) (lf 48934106603545) (lf 3178813)) (node (lf 81605370723237347941498886) (lf 100617260679318) (lf 53332555800657) (lf 3506547)) (node (lf 119307280507029) (lf 5973352521) (lf 139104396091597) (lf 128655343566906)) (node (lf 1482925) (lf 123709085573321) (lf 14020102025498824900700) (lf 1482925))) (node (node (lf 10134610055) (lf 62125695688721) (lf 123709622509769) (lf 3440975)) (node (lf 1204243) (lf 102816351084699) (lf 1884387) (lf 3506559)) (node (lf 221203) (lf 7181262859) (lf 1080992568866095278) (lf 131955220676686)) (node (lf 1035923583082487942) (lf 8855446076609906933904) (lf 8658034801) (lf 1035923583082487942))) (node (node (lf 5033287691) (lf 3959840787) (lf 6241804315) (lf 3539291)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 66527500754985) (lf 117657945423896)) (node (lf 121506572181645) (lf 15906480331) (lf 203417436569682) (lf 136354877866086)) (node (lf 58827026571307) (lf 6241820755) (lf 3162383) (lf 58827026571307))) (node (node (lf 112709673787531) (lf 12148170901) (lf 53332555767837) (lf 3457387)) (node (lf 3691175943) (lf 56630151012359) (lf 1630361895557480490) (lf 1425454)) (node (lf 2214830105) (lf 1504245711217672206) (lf 138554908508340) (lf 2214830105)) (node (lf 1053937981860438154) (lf 48934106488855) (lf 3162411) (lf 1053937981860438154)))) (node (node (node (lf 9799024774) (lf 26941189349391) (lf 66526426882121) (lf 3547567)) (node (lf 927837190347636870) (lf 11511025036863824265240) (lf 12987084341976316444752) (lf 3375481)) (node (lf 720660063086346376) (lf 13490512009) (lf 1080994218401956012) (lf 1687630)) (node (lf 56628003282983) (lf 132505178595473) (lf 139104664527069) (lf 56628003282983))) (node (node (lf 13355901063) (lf 132503030849705) (lf 119311441666201) (lf 3244369)) (node (lf 3422773267) (lf 103366643761306) (lf 1612345848116297798) (lf 1179664)) (node (lf 3959644179) (lf 113263389532298) (lf 62129722695729) (lf 126458199326806)) (node (lf 3825606697) (lf 5839167571) (lf 3187075) (lf 3825606697))) (node (node (lf 9597722763) (lf 102816485367955) (lf 190221686292506) (lf 3375457)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 136904835915945) (lf 136349643374616)) (node (lf 8117414157133615939724) (lf 14027432077) (lf 2007157) (lf 138554169589866)) (node (lf 58827026554891) (lf 14564368595) (lf 3359007) (lf 58827026554891))) (node (node (lf 112710479126669) (lf 1499191) (lf 139103322218709) (lf 3244397)) (node (lf 100615582834835) (lf 12027736550504451858438) (lf 62129722712141) (lf 117659958689846)) (node (lf 6509830169) (lf 53331750412365) (lf 13872528070710125068344) (lf 6509830169)) (node (lf 4094009387) (lf 1540278906820018198) (lf 3408175) (lf 4094009387)))) (node (node (node (lf 4764852231) (lf 1360113478899417102) (lf 53332287332377) (lf 3260741)) (node (lf 114910844559501) (lf 33539064422427) (lf 123709890961617) (lf 3375485)) (node (lf 972865490711117960) (lf 15638143177) (lf 1974479) (lf 1917034)) (node (lf 56628003266567) (lf 132506252353737) (lf 139104597409980) (lf 56628003266567))) (node (node (lf 92919001391241) (lf 1080961229026328720) (lf 136903762026649) (lf 3473751)) (node (lf 10403094675) (lf 68723570860085) (lf 128108608643271) (lf 126453501706256)) (node (lf 85772310036618) (lf 5436448843) (lf 13577380161132188991536) (lf 138552827412566)) (node (lf 11342766217) (lf 5839151123) (lf 3326211) (lf 11342766217))) (node (node (lf 10403045515) (lf 1482805) (lf 6510321749) (lf 3424615)) (node (lf 1677910035) (lf 1745101) (lf 1080992019110232232) (lf 1277980)) (node (lf 2214813711) (lf 8707854109071898132620) (lf 8389566549) (lf 2214813711)) (node (lf 10994736881380184383498) (lf 14832836821) (lf 3490079) (lf 10994736881380184383498))) (node (node (lf 3154255887) (lf 1396146674501828630) (lf 139103322218653) (lf 3375473)) (node (lf 118209782161559) (lf 118211393151111) (lf 68727060930637) (lf 131953610063926)) (node (lf 123705863938201) (lf 53331750412305) (lf 16712106216) (lf 123705863938201)) (node (lf 7315365933) (lf 118761685926086) (lf 3244337) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 792729753094504590) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 7674638247921714299016) (lf 1414163272302936090) (lf 123709555343520) (lf 3383707)) (node (lf 3959660571) (lf 5302231115) (lf 1925295) (lf 117661569302606)) (node (lf 127005875314855) (lf 8855446076609906966728) (lf 3129472) (lf 127005875314855))) (node (node (lf 900812294652502150) (lf 3959857203) (lf 136903761928345) (lf 3391835)) (node (lf 14161207443) (lf 103916399665309) (lf 66528037642343) (lf 85772107743256)) (node (lf 1286173) (lf 7315529805) (lf 16175145169) (lf 136354475212896)) (node (lf 15637749897) (lf 14228807826) (lf 3482023) (lf 15637749897))) (node (node (lf 13624369291) (lf 4094107701) (lf 8389369941) (lf 3178857)) (node (lf 47832447000599) (lf 56630151028807) (lf 59930564976683) (lf 126454307012636)) (node (lf 157232310468622) (lf 43435743043599) (lf 139104933028021) (lf 157232310468622)) (node (lf 102816082649227) (lf 16443416725) (lf 3195173) (lf 102816082649227))) (node (node (lf 3154239495) (lf 100617260679318) (lf 1008927826794610844) (lf 3539313)) (node (lf 963853893275631750) (lf 1646665) (lf 13429788193594314162220) (lf 113262180548666)) (node (lf 123156108116120) (lf 62128917192721) (lf 2072701) (lf 123156108116120)) (node (lf 12685025453) (lf 118211594469526) (lf 3522871) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 53332287348809) (lf 3244349)) (node (lf 96216999387275) (lf 66524279136309) (lf 53332555800609) (lf 3539315)) (node (lf 119307817394327) (lf 14027399367) (lf 139104396091565) (lf 131953878499386)) (node (lf 12081004712) (lf 114912858284177) (lf 14020102025498824900668) (lf 12081004712))) (node (node (lf 11208351879) (lf 11216124826914660876304) (lf 136904298930391) (lf 3457359)) (node (lf 1812127763) (lf 846779546229620890) (lf 1917155) (lf 3539327)) (node (lf 3959644171) (lf 113813212455051) (lf 1974385) (lf 136353267253326)) (node (lf 1384489) (lf 8855446076609772716176) (lf 8658034785) (lf 1384489))) (node (node (lf 2885902347) (lf 11289668611578937106450) (lf 6241738779) (lf 3244381)) (node (lf 86321931657363) (lf 139100905971869) (lf 13282196226605859799080) (lf 123155503644696)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 203417436569650) (lf 138553901154406)) (node (lf 58827831877675) (lf 7852433491) (lf 3244303) (lf 58827831877675))) (node (node (lf 112710479093899) (lf 16443154611) (lf 68725987057741) (lf 3506539)) (node (lf 5838659591) (lf 56630687883271) (lf 1062978719843958954) (lf 102266795671606)) (node (lf 2214830097) (lf 14027448523) (lf 2039929) (lf 2214830097)) (node (lf 1053944579064422538) (lf 1540279456911474758) (lf 3244331) (lf 1053944579064422538)))) (node (node (node (lf 1105927) (lf 26941189316623) (lf 48934106505241) (lf 3178821)) (node (lf 1187857) (lf 1531963) (lf 12987084341976316444704) (lf 3449251)) (node (lf 7969714099905612644488) (lf 14564335817) (lf 1135039063399170220) (lf 1753174)) (node (lf 56628540153895) (lf 132506252353741) (lf 139104664527037) (lf 56628540153895))) (node (node (lf 13356032135) (lf 132503030833297) (lf 136903762043033) (lf 3359063)) (node (lf 5570256915) (lf 846779546229620890) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 3959644171) (lf 128656552321162) (lf 70926084186193) (lf 128657222615126)) (node (lf 7046832169) (lf 696403) (lf 3227907) (lf 7046832169))) (node (node (lf 10403029131) (lf 102816619585683) (lf 190221686226970) (lf 3490145)) (node (lf 954862087250813074) (lf 178126521466952) (lf 136905372803273) (lf 138548666662936)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 8389599349) (lf 136355548954736)) (node (lf 58827831861259) (lf 14832804051) (lf 3408159) (lf 58827831861259))) (node (node (lf 918820095555379338) (lf 31339772698647) (lf 123709890928797) (lf 3309933)) (node (lf 118207768879251) (lf 118211393167559) (lf 62129722712109) (lf 123157516910646)) (node (lf 6509830161) (lf 62127843434573) (lf 13872528070709319761976) (lf 6509830161)) (node (lf 7315234859) (lf 119311441748119) (lf 3457327) (lf 7315234859)))) (node (node (node (lf 2617434119) (lf 1360113478899384334) (lf 66526963769417) (lf 3293509)) (node (lf 114910844690577) (lf 32439015923739) (lf 123709823844560) (lf 3391869)) (node (lf 1269787) (lf 14564270217) (lf 1974447) (lf 1966192)) (node (lf 56628540137479) (lf 123709085524113) (lf 139104597278908) (lf 56628540137479))) (node (node (lf 110511187435657) (lf 1080961229026295952) (lf 136904298930377) (lf 3490135)) (node (lf 12013707411) (lf 68723570860077) (lf 128108608413863) (lf 128652524994576)) (node (lf 102265051635858) (lf 6241755211) (lf 13577380161132188794928) (lf 126458870415456)) (node (lf 15637749927) (lf 679955) (lf 3350935) (lf 15637749927))) (node (node (lf 11476787339) (lf 3825639475) (lf 6510321741) (lf 3457383)) (node (lf 1677910023) (lf 14228750536) (lf 1117020816129196200) (lf 113260167282716)) (node (lf 2214780943) (lf 1695823) (lf 68727597867061) (lf 2214780943)) (node (lf 102816082665643) (lf 16443449557) (lf 3522847) (lf 102816082665643))) (node (node (lf 5301739535) (lf 1396146674501730326) (lf 139103053717661) (lf 3457393)) (node (lf 118209782145171) (lf 127008023044231) (lf 68727060930605) (lf 136351656640566)) (node (lf 123705863938193) (lf 62127843434513) (lf 16712106200) (lf 123705863938193)) (node (lf 11879686315) (lf 972895731106496662) (lf 3277107) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 1450033) (lf 123709622509781) (lf 3342663)) (node (lf 7674638256168252850316) (lf 1414162721943142426) (lf 1013430876934635680) (lf 3408255)) (node (lf 237595) (lf 7181295691) (lf 1892559) (lf 123159127523406)) (node (lf 100617059360903) (lf 8265082710607389065360) (lf 8658067577) (lf 100617059360903))) (node (node (lf 1138699) (lf 3557187603) (lf 9150593986187843240136) (lf 3440987)) (node (lf 12013756563) (lf 139100906021045) (lf 62129454243913) (lf 102264782405656)) (node (lf 51131384569883) (lf 7315628109) (lf 16175145137) (lf 138553498501216)) (node (lf 1044931881915957384) (lf 14363025554) (lf 3514795) (lf 1044931881915957384))) (node (node (lf 13624500363) (lf 7852204085) (lf 8389369933) (lf 3342697)) (node (lf 3691175955) (lf 56630687899719) (lf 1630362445917470794) (lf 128653330300956)) (node (lf 157232310435854) (lf 1504246261309063238) (lf 139104664330421) (lf 157232310435854)) (node (lf 129205167055019) (lf 1761367) (lf 3227941) (lf 129205167055019))) (node (node (lf 5301723143) (lf 12282380454) (lf 1135030266232471708) (lf 3391859)) (node (lf 1253401) (lf 5436416071) (lf 139104396091627) (lf 117660227125306)) (node (lf 160532187676712) (lf 101553901283135817486237712) (lf 68727329366109) (lf 160532187676712)) (node (lf 11879686285) (lf 1777753) (lf 3211577) (lf 11879686285))))) (node (node (node (node (lf 1204359) (lf 8707709976289488486540) (lf 66526963769431) (lf 3309885)) (node (lf 113809185431691) (lf 66524279136297) (lf 53332555735073) (lf 3178869)) (node (lf 119307280507017) (lf 14564270279) (lf 132507057627309) (lf 136351925076026)) (node (lf 1368103) (lf 132506252353743) (lf 14020102025498824769596) (lf 1368103))) (node (node (lf 13355835527) (lf 97318524526737) (lf 123709622509721) (lf 3490127)) (node (lf 3422740499) (lf 103366643826858) (lf 1892455) (lf 85771570872336)) (node (lf 221195) (lf 129206375243915) (lf 70926084186217) (lf 138552290541646)) (node (lf 3825541159) (lf 1728595) (lf 8657969249) (lf 3825541159))) (node (node (lf 5033385995) (lf 102816619602099) (lf 5570650139) (lf 3277149)) (node (lf 117108257235091) (lf 139100905906333) (lf 136905372803303) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 203417436438578) (lf 131957099724906)) (node (lf 32438747488267) (lf 6241853525) (lf 3162391) (lf 32438747488267))) (node (node (lf 112711552835723) (lf 16443220149) (lf 53332555702301) (lf 3539307)) (node (lf 5838921751) (lf 12027664488512367419398) (lf 1941613) (lf 1490998)) (node (lf 6509830173) (lf 936862535504150670) (lf 13872528070710125199448) (lf 6509830173)) (node (lf 1417261) (lf 1540279456911474710) (lf 3309867) (lf 1417261)))) (node (node (node (lf 1543626759) (lf 25841409253391) (lf 66526426882073) (lf 3195205)) (node (lf 44533509398543) (lf 33539064487979) (lf 12987084341976316379168) (lf 3187075)) (node (lf 972865490711134356) (lf 15638077641) (lf 1974507) (lf 1835104)) (node (lf 30239724199943) (lf 123709085556881) (lf 139104664395965) (lf 30239724199943))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 136904298930389) (lf 3408215)) (node (lf 5570453523) (lf 102816283967642) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 102814874558611) (lf 128656686538890) (lf 70926083956785) (lf 131955757547606)) (node (lf 7046897705) (lf 5704933395) (lf 3260675) (lf 7046897705))) (node (node (lf 11476770955) (lf 100067639189650) (lf 190221015138330) (lf 3514795)) (node (lf 954862087519248530) (lf 1679561) (lf 136905372803241) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 8121131093) (lf 138554572243056)) (node (lf 10994520702001000833034) (lf 16443416787) (lf 3440927) (lf 10994520702001000833034))) (node (node (lf 1171471) (lf 30239992635415) (lf 139103322218701) (lf 3342701)) (node (lf 100615582834823) (lf 127008023060679) (lf 68726792478797) (lf 126456051843126)) (node (lf 10625756950164750401552) (lf 53331750412361) (lf 136905641238745) (lf 10625756950164750401552)) (node (lf 4094042157) (lf 119311441649815) (lf 3506479) (lf 4094042157)))) (node (node (node (lf 4764917767) (lf 1360112928808026126) (lf 53332287234073) (lf 3342661)) (node (lf 6493974569610265067656) (lf 1414163272303001642) (lf 123709823844512) (lf 3416479)) (node (lf 1946378259) (lf 15638012041) (lf 1925351) (lf 2031736)) (node (lf 100617059377319) (lf 132505178546321) (lf 139104060407996) (lf 100617059377319))) (node (node (lf 900803498022609030) (lf 1466419) (lf 123709622395033) (lf 3539287)) (node (lf 10403111059) (lf 68723570860061) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 102265051635850) (lf 7315497035) (lf 13577380161131920359472) (lf 128657893703776)) (node (lf 11879653513) (lf 118211795902611) (lf 3416479) (lf 11879653513))) (node (node (lf 13624270987) (lf 4094074931) (lf 8389402717) (lf 3506535)) (node (lf 3691192343) (lf 1630279) (lf 1925227) (lf 117658213859356)) (node (lf 1812127759) (lf 44535523139599) (lf 13724936103172250435636) (lf 1812127759)) (node (lf 102815948431499) (lf 16443482325) (lf 3277089) (lf 102815948431499))) (node (node (lf 3154239499) (lf 1396146124410372118) (lf 139103053652125) (lf 3482023)) (node (lf 118209782145159) (lf 1035941177416278150) (lf 13429734148749316948012) (lf 138550679928886)) (node (lf 123705863905425) (lf 62128917192781) (lf 136905574121688) (lf 123705863905425)) (node (lf 12684992683) (lf 118761685926038) (lf 3326259) (lf 12684992683)))) (node (node (node (lf 11208302727) (lf 62125695688749) (lf 136903762043093) (lf 3359055)) (node (lf 7674638256168252850312) (lf 103916399648939) (lf 7181492323) (lf 3441023)) (node (lf 3959660571) (lf 5302214667) (lf 1892527) (lf 126457662455886)) (node (lf 127005875364007) (lf 8855378520966094717072) (lf 8658067569) (lf 127005875364007))) (node (node (lf 1812062219) (lf 3959873587) (lf 8265118743802991411352) (lf 3473755)) (node (lf 14161240211) (lf 103916399599773) (lf 62129454243881) (lf 1245208)) (node (lf 121506840682651) (lf 14027432139) (lf 1085497268139327664) (lf 128658296356966)) (node (lf 1400875) (lf 1744981) (lf 3547567) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 7852236853) (lf 8389369885) (lf 3391851)) (node (lf 5838659603) (lf 56630687948871) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 157231907782670) (lf 1504246261309063182) (lf 138555110105268) (lf 157231907782670)) (node (lf 129204361715851) (lf 48934106587207) (lf 3309861) (lf 129204361715851))) (node (node (lf 43433863536647) (lf 12282380438) (lf 1135030266232406172) (lf 3424627)) (node (lf 88520954929301) (lf 5973286983) (lf 139104127639757) (lf 123157785346106)) (node (lf 1417385) (lf 123709085573325) (lf 68727329366077) (lf 1417385)) (node (lf 15906250925) (lf 53332287348821) (lf 3506491) (lf 15906250925))))) (node (node (node (node (lf 1204363) (lf 1433647) (lf 53332287348761) (lf 3350935)) (node (lf 113809185431687) (lf 66524279136281) (lf 53332287299617) (lf 3252619)) (node (lf 119307280490633) (lf 15638012103) (lf 139104127393965) (lf 138550948364346)) (node (lf 30239724216359) (lf 123709085573265) (lf 14020102025498287898684) (lf 30239724216359))) (node (node (lf 11208417415) (lf 97318524493969) (lf 136903762043081) (lf 3539279)) (node (lf 5570224147) (lf 103366643826842) (lf 57731273252903) (lf 102264245534736)) (node (lf 483355) (lf 128656686547147) (lf 62129722695761) (lf 123159664394326)) (node (lf 7046766631) (lf 5839167571) (lf 3162371) (lf 7046766631))) (node (node (lf 5033517067) (lf 100617462112403) (lf 190221686292554) (lf 3318163)) (node (lf 99516339658901) (lf 1135011022429913260) (lf 136904835915977) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 203416228479026) (lf 136355146301546)) (node (lf 58827831894059) (lf 7852499029) (lf 3277079) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 16443154581) (lf 105181121531399715324264476) (lf 3178861)) (node (lf 84023517546404981246148614) (lf 12027736546106405347334) (lf 68727060930667) (lf 113261912113206)) (node (lf 2214797329) (lf 1712209) (lf 13872528070710125199416) (lf 2214797329)) (node (lf 3288703019) (lf 1540279456911376406) (lf 3326251) (lf 3288703019)))) (node (node (node (lf 2617368583) (lf 1360113478899417126) (lf 66526963769429) (lf 3227973)) (node (lf 114908697043081) (lf 33539064487963) (lf 12987084341976047943712) (lf 3219847)) (node (lf 972865490711134344) (lf 14027399305) (lf 1974503) (lf 1884262)) (node (lf 56628540203047) (lf 132505178579089) (lf 139104597410012) (lf 56628540203047))) (node (node (lf 110511187370119) (lf 1080961229026328744) (lf 123709622493337) (lf 3424599)) (node (lf 10134659219) (lf 1548349) (lf 1612345298024710182) (lf 123154966773776)) (node (lf 102814874558603) (lf 1679437) (lf 13577380161132188991568) (lf 136353804124246)) (node (lf 11879653543) (lf 712787) (lf 3293443) (lf 11879653543))) (node (node (lf 13624254603) (lf 102266662445202) (lf 1810525) (lf 3309923)) (node (lf 1237015) (lf 1745097) (lf 136904835670185) (lf 102265050841116)) (node (lf 2214813719) (lf 15906480269) (lf 8121131061) (lf 138555109113976)) (node (lf 10994736874783114616842) (lf 14295916693) (lf 3473695) (lf 10994736874783114616842))) (node (node (lf 1140973579) (lf 1396146674501828646) (lf 123709890863261) (lf 3285391)) (node (lf 118207768879239) (lf 127008023109831) (lf 68726792478765) (lf 128655075131446)) (node (lf 88521223381137) (lf 62128917192783) (lf 136905574121688) (lf 88521223381137)) (node (lf 7315267629) (lf 118211661586583) (lf 3522863) (lf 7315267629)))) (node (node (node (lf 4765048839) (lf 11879702699) (lf 66526963769369) (lf 3162439)) (node (lf 7674566190327676371080) (lf 1414163272303001626) (lf 123709823778976) (lf 3359103)) (node (lf 1946378251) (lf 1663051) (lf 1925327) (lf 2064508)) (node (lf 100616656707719) (lf 132506252353681) (lf 1139544861982818492) (lf 100616656707719))) (node (node (lf 900812294115631238) (lf 3691421747) (lf 136904298930329) (lf 3211609)) (node (lf 12013723795) (lf 11658900734476825231388) (lf 1908841) (lf 138548129792016)) (node (lf 102264984453258) (lf 6241787981) (lf 16175177937) (lf 131956428636256)) (node (lf 15637815465) (lf 14363033811) (lf 3449251) (lf 15637815465))) (node (node (lf 11476885643) (lf 7852171315) (lf 6510321693) (lf 3539303)) (node (lf 5838675991) (lf 47834058006599) (lf 59930565173323) (lf 123155772080156)) (node (lf 157232310468630) (lf 44535523106831) (lf 139104933028053) (lf 157232310468630)) (node (lf 129205167038635) (lf 14832803989) (lf 3178789) (lf 129205167038635))) (node (node (lf 5301723147) (lf 100617327796375) (lf 1135030266232471756) (lf 3506545)) (node (lf 819738705199775878) (lf 1035945575462789254) (lf 13429788191944845393964) (lf 1523770)) (node (lf 88521156264080) (lf 62128917192777) (lf 16712007896) (lf 88521156264080)) (node (lf 15906218155) (lf 118761685827734) (lf 3424567) (lf 15906218155)))) (node (node (node (lf 13355786375) (lf 62125695688745) (lf 119311441764505) (lf 3408207)) (node (lf 7674638256168252833928) (lf 103916399648923) (lf 194620672491619) (lf 3473791)) (node (lf 3959644179) (lf 58829174300683) (lf 1695919) (lf 128656685744206)) (node (lf 127005875298439) (lf 8855446076609906966672) (lf 8658067553) (lf 127005875298439))) (node (node (lf 2885804043) (lf 3691405331) (lf 9150593986187708924056) (lf 3490139)) (node (lf 14161436819) (lf 139100906021037) (lf 66527500755017) (lf 113259898847256)) (node (lf 121508719730843) (lf 14832738507) (lf 7852417075) (lf 131956831289446)) (node (lf 32438747504683) (lf 5973385299) (lf 3383707) (lf 32438747504683))) (node (node (lf 86321394720907) (lf 12685058227) (lf 68725987057749) (lf 3441003)) (node (lf 47832446984211) (lf 47834057990151) (lf 1630362445917274154) (lf 138548935098396)) (node (lf 1318945) (lf 1504246261309030414) (lf 136355885252788) (lf 1318945)) (node (lf 129205167022219) (lf 48934106587159) (lf 3326245) (lf 129205167022219))) (node (node (lf 5301985295) (lf 12282282134) (lf 1843297) (lf 3473779)) (node (lf 84122774184073) (lf 7047028807) (lf 139104127639725) (lf 126456320278586)) (node (lf 1482921) (lf 114912858316945) (lf 68727329235005) (lf 1482921)) (node (lf 12684992653) (lf 66526426882133) (lf 3522875) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4635482210dc1 0x14d23a9c30b05a5 0x1c410847558ea2 0x172634c85c88eaf) (w 0x55a3acc4170d89 0x1d64399475b824e 0x10a416947598e82 0x1d7e25c85648ebb)) (q (w 0x56c3b0c5c90c91 0x16fc34b85988ec7 0x1d9634c86488b7f 0x19243b3c6990d2d) (w 0x123c3b5c5990ed3 0x194e2dc86528edb 0x1d9c344476f895e 0x19c23b8c5990ecf))) (q (q (w 0x14d43b9c6970d32 0xe0c16947758b32 0x16f42e9477786fe 0x183c34386688ef3) (w 0x83a27bc2cb09ee 0x66c13f477b831e 0x1dfe08982a88efb 0x1a8a3c0c6a10b31)) (q (w 0x174e2e985990b7a 0x1e0e2f586750b9d 0x9f23c2c0e50eb5 0x49c0ac4787819e) (w 0x1d5625c87548f13 0x160a3c5c1c70421 0x154e2cd85530562 0x16423c1c78302b1)))) (q (q (q (w 0x15da3c6c1f503ee 0x10dc2bb478f8856 0x1c5c16086f68f23 0x1e561d783e88f27) (w 0x192a3cbc2c1054d 0x19d431147998c9a 0x12623cdc69f0c47 0x1934312479d8722)) (q (w 0x17da2f6c5ed0c4b 0x16ec2fe45b78b6e 0x16cc30a45f78c7e 0xb4a2fec5df0596) (w 0x126423684690702 0x1a742cc479f892a 0x11b41be84968d3b 0x1e7c21a842f05a6))) (q (q (w 0x11b423482d28f43 0x1d7620f875c8f47 0x4ca3d2c5b90bd5 0x1b82099c135000e) (w 0x1e9e38481358a3e 0x1c243d4c37d05a5 0x18be345862e8f57 0x1a6431547ad8b9a)) (q (w 0x14d42de86788c57 0x17ac33a869e8cf3 0x1ebe10985eb8b32 0x84c3d8c5bd0bdd) (w 0x1ed631786208f67 0x1bca3dbc19d0501 0x1ba637586e9080a 0x17423dcc6950d25))))) (q (q (q (q (w 0x10ac2b945bb8b76 0x1ef630582ca8f77 0x16ce0bd85b30bbd 0x16d62da867b0a89) (w 0x1e8a2efc6990c39 0x1a5431c461d8722 0x1efe2cd87148d33 0x1e8c169838b0925)) (q (w 0x15cc2bb85570996 0x1f0e1d784488f83 0x173a3e2c5a10e29 0x1f261af87c78c46) (w 0x1f2e39684c50e51 0x1f3638685a30e29 0x18823e7c6530c61 0x12e425646218d16))) (q (q (w 0x1f4e24e87348fa3 0x1b5a3eac2610199 0xed41fa47d78236 0x98c12747d9883e) (w 0x1f7608c86d88fb7 0x1744350c64d0d41 0x1f7e2e9815a8ba3 0x3a43f0c24b04f9)) (q (w 0x16e62dc86728fc7 0x19ce36b845d0e75 0xe8e16782d10745 0x2523f2c68b0cf9) (w 0x16123f3c04d00a6 0x1a242b547e98a96 0x1fae34685a68ad7 0x1fb60bd80010bae)))) (q (q (q (w 0x19ea3f7c1c10392 0x71c10a47f18d2a 0x1fd618b84da8fe7 0x169e2d485a70001) (w 0x17a22d4c54b0a89 0x16f42ff47f78d2a 0x17fe0c784ae8b7b 0x1fe61bc82210a69)) (q (w 0x157a3fdc4fb0b1d 0x3ac1f947fd87a6 0x1fdc33d47ff8eba 0x1fde33a86608cf7) (w 0x20062ca82650b1d 0x16542c782650abd 0x20160e384de9007 0x197a32ec6950cb9))) (q (q (w 0x136c33ec67d0d16 0x16f414a48078a82 0x202e1ea85949013 0x124a406c4b70951) (w 0x139c2c3480f870a 0x204e14387149023 0xfe41fa830505e9 0x205e00283b8902b)) (q (w 0x194240cc4e70a65 0xe043d5468b8d16 0xad436847ab8e12 0x20761e882d29037) (w 0x207e1e9831305a5 0xb4a410c0590655 0x1b92411c41b0842 0xfe2143c28704fe)))))) (q (q (q (q (q (w 0x10cc169482585e2 0x20a611a8280904f 0x1282415c1c70ded 0x8c2416c4e30a2a) (w 0x1c42118c23302fa 0x15da119c70f093a 0xf2c1dc482f896e 0xe061c087a89063)) (q (w 0x17ba3d4c7a50421 0x1fac30545ef8cf2 0x1252305c2cb0002 0xee233cc3f50796) (w 0xe4416947eb817a 0x20d61e483b89067 0x20de01283f907ee 0x20e624c83450929))) (q (q (w 0x12522fec5fd02f5 0x163a41dc4970616 0x14dc169883d87a6 0x133c2b7483f8716) (w 0x210e2cf87169083 0x11ee23d82d108f9 0x19da23ec379091d 0xd3404c46778c9a)) (q (w 0x1d842454845868a 0x35c0ab476182ae 0x212634a85ca908f 0x1d9e2cc87670ad1) (w 0x1dac245484b8a96 0x213e34c869a909b 0x182a428c599088e 0xe72429c319063a)))) (q (q (q (w 0xb3c249849502e6 0xa4c2a3485585a2 0x139c26d429389c2 0x7c184803890af) (w 0xc264248638803f 0xe9e1d883a70c15 0x18e621a842f05a5 0x20ca413c42d104d)) (q (w 0x46c22548338716 0x19d431e48498636 0x18f627084470cc2 0x27c04d80190071) (w 0x198617783f88033 0x17462cc85d102b1 0x1934340467580fe 0x192a42cc63f0a82))) (q (q (w 0xddc297464b8cee 0x1eb40ad46778976 0x115c42647ad87ca 0x21761b6848e90b7) (w 0x18ca42fc1af0341 0xf9c350c5990d42 0x218e34d859890c3 0x2132432c19704fd)) (q (w 0x1a5434d486788aa 0x1a562cc86938d26 0x1854165469b8b02 0x1a5c3b284888c2b) (w 0x18ce32686328d2f 0xa6c3b2c5bd0d45 0x18242fc48698b32 0x166413886a30bf3))))) (q (q (q (q (w 0xfc401483f484e3 0x166434985828c13 0x21ae15a82968d27 0xfc2436c5f904e9) (w 0x15ca437c60905ea 0x108c24948718846 0x1dc63b8875e90e7 0x9ec13e80270341)) (q (w 0x21de1fd848890eb 0x124a43cc0e502ad 0xb4c43dc34b068e 0x21fe1e6857290fb) (w 0x12a23b9c7730b31 0x2e413e48818972 0x221626485769107 0x15ba307c60f0595))) (q (q (w 0x49c14d4887879a 0x222e0d984d09113 0x10fa446c1270895 0x10fe1f883f901e2) (w 0x13da309c6130595 0x69c26144f783de 0x16620d3c4a9095e 0x193431f46978d2e)) (q (w 0xa5c3b285988c7f 0x18863108650852f 0x19362cc87690919 0x213c224465188aa) (w 0xb741ad47658b32 0x213e17783f08ed3 0x9ea3cdc79b0b31 0x562447c27d004e)))) (q (q (q (w 0x1f52448c0730f92 0x16843af40b38166 0x1f5607587d88ebf 0x11f23ecc0ed10c9) (w 0x11ac42a447d8b4a 0x1246248883e90ab 0x22d7c5af0001 0x16ac00045b18b62)) (q (w 0x62d680008b57 0x5ea2d6c5d702f5 0x176c0bd45d78bb2 0x5ee2ee817a8bb3) (w 0xb2a2edc60d0595 0x1a8c2cc42cb8c22 0x166634f85988bbb 0x1702306c68d0c2d))) (q (q (w 0x1a342e245c18d1a 0x178634685e08b8b 0x176a2ebc68f0bad 0x1a1c2d545db8d1e) (w 0x176634385d88b57 0x2307c6870c1d 0x19bc16540018cde 0x16be32385ae8597)) (q (w 0x179a308c6470c25 0x181c2fa45e78c0e 0x16c630385b08beb 0x1242303c5a10ea9) (w 0x167c43343918722 0x184e2cf86508923 0x185e20483ff0c21 0x11341f4815506c1))))))) (q (q (q (q (q (q (w 0x166434c862f0c46 0x1da2323c8630d3a 0x47443546518636 0x1a1e00e81a08cdf) (w 0x1a3625f84c10bf9 0x782347c05703c1 0x7d615682a703ea 0x56234fc7730a65)) (q (w 0x1ed41b046a38612 0x1da63e381588eab 0x20fe08d87c786c2 0x21962c982010a11) (w 0x56c07180dd0b61 0xb7c16b860a90cf 0x224e34c886290d7 0x125a44ac45d1091))) (q (q (w 0x225e237838d02e6 0x1cc1b9876906b9 0x226608d88468ed3 0xfd234fc4e70d3d) (w 0x6bc13d489b81e2 0x1e042dd8156913b 0x228634a8584913f 0x214a451c1631121)) (q (w 0x18fc32a48a58766 0xc6c16e84a9088e 0x229e18484488cab 0x1122454c4e70d35) (w 0x19be2c2866f0a7e 0x1d9229fc53f0b09 0x33c44f48ab875e 0x22be06783f6915b)))) (q (q (q (w 0x214a458c0d707c9 0x1742459c2df05ae 0x184433545d18236 0x18c227ac1f109ea) (w 0x12741f184db0fee 0x19ae1d7831b05ba 0x17f245ac167108d 0x15ca279c4f309e2)) (q (w 0x15da45bc5410a92 0x1dcc29748b9898a 0x221e29c88869177 0x163a45ec5570ae5) (w 0x22fe2ab886590ca 0x19ba460c3a507e9 0x9c2337c45d023a 0x117422448c3847a))) (q (q (w 0x2fc44148c58236 0x231e13285949107 0x111a464c7e50c75 0xee41fc485990b2) (w 0x214618d88509197 0x1a5a174c01105d1 0x127426d48cd86de 0x186e2d8861a919f)) (q (w 0x2346239847505a5 0x20f2336c5b30cd9 0x234e401883d87a2 0x160246ac54b0d35) (w 0x2e41dc48d789ce 0x16c246cc3f707e2 0xba41ad48db80f6 0x3c41fb42e986ba))))) (q (q (q (q (w 0xcdc199835a91bb 0x10400685b091bf 0x13da470c35f06b6 0x12e429785350676) (w 0xcec19984da89ef 0x235e2a588d691c7 0xab4154825f0499 0x239e09782a891cb)) (q (w 0x2ec13e48e983be 0x23b6419849691d7 0xf8a477c4e50a79 0x106c24a48f185ba) (w 0xc0c46c48f391da 0xbb446c48f5859e 0x12dc47742ed859e 0x23de06788c091df))) (q (q (w 0x8d447cc3a50a89 0x23f6280880291f7 0x43c08880af0199 0x17642f181ce815f) (w 0x178e280858e839f 0x23fe213841d05a5 0x10c621c843105a5 0x1d4e1e883450ea5)) (q (w 0x15da480c4cb0aed 0x15842b94903898e 0xfdc259827e920b 0x241e07885770967) (w 0x1652484c5590ae1 0x164a485c4ff057e 0x243e2ac890d8576 0xa9415480bb0499)))) (q (q (q (w 0x16b42f081cc9223 0x1a743f285408bc3 0x245613285609227 0x43a48bc4cd0aed) (w 0x5fc2b049198062 0x15642b9491b89a2 0xb0c1628182923b 0x20be41784a8923f)) (q (w 0x23c2452c3ab1149 0x1a863508921875e 0x14f2491c7e50d39 0x8042c949258456) (w 0x24a606a8156924f 0x1642495c0670129 0xad4337492d8a06 0xf940a784488cdf))) (q (q (w 0x24c624e84a8925f 0x49c224493385aa 0x22fe45f82d2926b 0xf941f1801505cd) (w 0x24de093815c85cf 0x236249cc4fd1005 0x30249dc2cf05d6 0x176c30c40c5818a)) (q (w 0x24f616784788c33 0x62e260818b0955 0x12a249fc0e502b5 0xcfc40e494185aa) (w 0x1e0431f844a9287 0xb34168843a928b 0x17ce2f982428877 0x19824a3c2350a8d)))))) (q (q (q (q (q (w 0x1a02330c0bd016a 0xb4447e49498c66 0x252e168850891fb 0xde423e864b0a69) (w 0x25361d783e48c97 0x14d24a7c3af07c5 0xebc3d649518972 0x17dc14c47ad81ae)) (q (w 0x90c2fa86148bef 0x10cc3d1424384ae 0x15ba2fac499092e 0x189433149538b12) (w 0x46c351889492ab 0x46c3518848912b 0x255e2de82988d47 0x16424acc37d104d))) (q (q (w 0xf4c2b0495b83fa 0x11224afc57112bb 0xbc41fb4961823a 0x25960ec82a892c7) (w 0xb4a4b3c54b0de5 0xab24b4c46f08d6 0x164a4b5c2a904be 0x1d54490496d84be)) (q (w 0xe1c24b475585ba 0x25c6319894c92df 0x25c04d81b5003d 0x524058814c803f) (w 0x6e418a801892e7 0x2140044019813e 0xaa405d82a4862b 0x1924315894c92eb)))) (q (q (q (w 0x25de08d81588c57 0x246e2bb891b0ae5 0x15d24bcc4e509b9 0x98c126497b8a92) (w 0x17be2f7821292fb 0x160a4bfc0b70011 0x7a43f6498189de 0x6760ce827e9307)) (q (w 0x4324c2c23d04dd 0xf241fb49878186 0x9f2178c2f1104a 0x9fc0d0817f049e) (w 0x6440c487ec9313 0x263611e85449317 0x83a30cc61905c9 0xc1c1fb498f8f62))) (q (q (w 0x63c24f49918622 0x24562c689149327 0x265624c846b0701 0x16524cbc943092d) (w 0x25642fa45078a0e 0x20a60c288289333 0xbda406c80d0add 0x97c127499b860e)) (q (w 0x267e18282f6933b 0x1aaa4d0c49d0a85 0xd7a4d1c07f00e2 0x1fc3ef49a585ba) (w 0x26a607283e4934f 0x26ae386816b0d51 0x26b637c81190da5 0x26be0af809f1355))))) (q (q (q (q (w 0xd824d8c36f06b9 0x26ce390873f05ba 0x17724dac36f0e11 0x1fc38448099012) (w 0x7342d785e4936f 0xa8e12682a29373 0x157a4ddc1d90011 0x26f62ca859107aa)) (q (w 0x1c2a4dfc3af0e15 0x24424e0c70f05ba 0x202c2af49c3857e 0xbe017810a9017) (w 0x128e25a85150945 0xfdc17a82cf0771 0x1576405855c896b 0xdc61b883790e41))) (q (q (w 0x1b7e22a84570dbd 0x1b3a25ac8350969 0xd6a405c6fd08ae 0xc6c1ae49c58636) (w 0x272616e86e6938f 0xaa24e5c49d0dd9 0xc641d349cd83e6 0xd2c28449cf863a)) (q (w 0x19ce36f867293a3 0x1b7e2c889d10b25 0x27461c6839305a5 0x23441a287a308f1) (w 0xc44445447987aa 0x15da4e9c5710ae6 0x15841e982cf1116 0xb341d049d593a6)))) (q (q (q (w 0xdbc246439f873e 0x275e25c85308743 0xd6a4ecc0330215 0x1fea4edc3e30f6a) (w 0x14f227dc4fb118e 0x11e42ca48c78996 0x143c26944798b22 0xaec2c844d38a7a)) (q (w 0x20cc24949dd8ab2 0x278618d844a93bf 0x12a24f1c39505a5 0x1417a46218c42) (w 0x22ea4f2c3b911b2 0x137245dc59d09ce 0x17b410949e7838e 0x27a626382d28bdb))) (q (q (w 0x1c324f5c059026d 0xb142cb48439086 0x1dbc2cc49ed91a2 0x4744a2476f893a) (w 0x101420686c2928b 0x1b24203873893df 0x105c36046c993de 0xb441ce46c18e4e)) (q (w 0xebc22649ef859e 0x1b24360872e93e3 0x1b2618d87488d83 0x1cbe35f84070e31) (w 0x21ba4f9c6710a5d 0xee24fac3f1060e 0x2dc12749f7879a 0xda4fcc27f04f6)))))))) (q (q (q (q (q (q (q (w 0x18e43ce4037861e 0x25242a349fb859a 0x1b024a4c3af129a 0x1b9a360c3fb0aee) (w 0x12624fec6f106de 0x31c08849ff9046 0x280e03f86e69403 0x281630a80750b61)) (q (w 0x24522adc55b05a5 0x167440c491587aa 0x1fa62cd87e89033 0x23d2408c59d1021) (w 0x58444c48f58616 0xe862d283a09133 0x212a3b8c5a10ee1 0x1694466484b8b36))) (q (q (w 0x19de2d28676919b 0x235a49dc4271275 0x168427b48d78b42 0x14260fb850889ef) (w 0x16ae2d585c30101 0x12b22e1c49d0955 0x140d04a0785ba 0x139c26e4a09849e)) (q (w 0x2dc4ce4a0b8e2e 0xa224cec27f04f6 0x124a144c5d70bf6 0xb3c16883cb073a) (w 0x17ee0cc89f88baf 0xe9a506c1850b85 0x98c13e4a0f85b6 0x25343934a118ae2)))) (q (q (q (w 0x285618d844c9427 0xfd250bc31b09c1 0x140984a19879a 0x257e4af85769437) (w 0x9e250ec0b5054d 0x9e600280b50342 0x165250fc0f104f9 0xebc2a04a218a06)) (q (w 0x140c2ae892c9447 0x24b603582048abb 0x1582512c2450305 0x1640984a27879a) (w 0x2532514c9750552 0x12744404a2b81ae 0x28be1ea891a945b 0x16c2518c4b90acd))) (q (q (w 0x16c208ac117022a 0xde4246411781a6 0x226e1d2889a86f3 0xab415482bd1449) (w 0x28d6014827e9467 0x9c0cb8a2504f9 0xfe4182881c946f 0xdcc40c430587ea)) (q (w 0x26f44a5855e9033 0x8413f481d8dbe 0xc2c2bb40238046 0x10dc07c430d861a) (w 0x9142b0494b8846 0x28ee05a827c9473 0x9f232ac3af0ca9 0x6645124a3d81e6))))) (q (q (q (q (w 0x1fa251fc27d04fe 0xa9a34ac59b0d2a 0x18941b04a418576 0x174c3c44a438f02) (w 0x25d2523c073148b 0x91c13d4a4983a6 0x279c33e8542848f 0x292e11e867d893a)) (q (w 0x19ee2a1867b041d 0x1b82526c31b0e35 0x78c4964a4f8a26 0x24b606783f483c7) (w 0x1db2528c5a30c99 0x49c4944a538b46 0x1b3e08d86ce9253 0x63c4c24a55824e))) (q (q (w 0x296611a887494af 0x1d8a4c7c98f0bb9 0x166252dc3a100fe 0x1fc1b04a5d8b3a) (w 0x2986072827294bf 0x5ea285c34f0a15 0x1f3212dc1a504b6 0x1c6a531c8430ab2)) (q (w 0x1fc49b4a6580fe 0x50c0348476926f 0x1d42d74a67828e 0x26361d7898c94d3) (w 0x8ba535c7510e25 0x8be04d8097036a 0x5622fbc5f70895 0x1842536c12700e2)))) (q (q (q (w 0x152c3b8461188be 0x118c22f861494df 0x2176209885c94e3 0x9fa308c4630c21) (w 0x16ca0cfc19f01da 0x50a142c2850506 0x4b415345b380be 0x91e12389f894e7)) (q (w 0x137253ac45714a1 0x48c2d34a778fee 0x29ee21b857294f3 0x297253ec0cf0fbd) (w 0x177253fc4e714ee 0xe1c24c495792ae 0x161c26c844a9503 0x2a164e884989507))) (q (q (w 0x18e2543c0e10b4d 0x1404413437d86fa 0x2a2e22b89609513 0x23e21e1c3c30aa9) (w 0x274424d45558a92 0x125247cc4370aae 0x2742546c8ed085a 0x2a3e24a8497085e)) (q (w 0x1c62548c23d052d 0x16845184a9386de 0x2a563bc875a9463 0x130a54bc0e102b5) (w 0x2a6625584af05fe 0x29e200cc0190a79 0x36c5434a79823e 0x2a6e2098488950f)))))) (q (q (q (q (q (w 0x161254ec4550d29 0x71c4044a9f88aa 0x21b643685dc9013 0x11bc1c088270931) (w 0x11bc413446b88d6 0x151a237c4970932 0x29a21e1c5430786 0x248c2a14a6980f2)) (q (w 0x174e2e9815c9247 0x1062550c7a30929 0x278a20cc5db0c6e 0x71c14a45db871e) (w 0x278e11581828c6f 0x127453f4aa3845a 0x274c13189d494ff 0x2a9e24e8546954b))) (q (q (w 0x1772554c44f1099 0xc442b94a95952a 0x5fc484855909a2 0x19b633684f89213) (w 0x1dd2555c31706c9 0x10e42bb4aad8972 0x19742704439898e 0x2ac624e8aaf90c6)) (q (w 0x2a62559c19513f1 0x1fc3c44ab58cb6 0xe1c0b9846e956f 0x201618d88049573) (w 0x165255dc8270929 0x5d45474abd88e2 0x1d3e22a874e951f 0x151255fc4550915)))) (q (q (q (w 0x1d8c2474ac1875e 0x239e0ec88e68ec7 0x1f7a561c12f1465 0x19cc2454ac580da) (w 0x133c2bb476b8ed6 0x1b844db87de958f 0x1aac1b786b49593 0xf841af46ab86e2)) (q (w 0x1d8608d87609597 0x15ca566c3d51471 0x167439b4acf922a 0x228622a88a095a3) (w 0x56a409c8130d79 0x2b5606b8ad380fe 0x218c560c7f11581 0x2b062a48ac095af))) (q (q (w 0x112256cc62f1299 0x1eba56dc63f07be 0x1e450247af831e 0x25dc1d983bf0662) (w 0xc043bc84490896 0x19342ee884d0d32 0x281608d845710c6 0x253242dc40510b5)) (q (w 0x2b6c44f4add8f0e 0x1d8256dc84d0f02 0x11041f2476188ae 0x1e04426889f0c66) (w 0x2b7e1b7876c8883 0x2c605883d90199 0x2ca066c1810499 0x14409840b387b2))))) (q (q (q (q (w 0x2b8e2d3866695c3 0x1852572c90111a1 0x4c2230c46508c2 0x2b6a232c2a912ea) (w 0x17b44d24adb824e 0x26b444f45ed831e 0x71c43449ad934e 0x28861628a2095cf)) (q (w 0x9fa4abc1c712ad 0x8d450f4ae981e2 0x2bae090860a943f 0x16042c2833909e9) (w 0x1a64198844a89eb 0x160622988630c9a 0x286a2c2c0670291 0x28945204a1b8006))) (q (q (w 0x2aa40a44a418306 0x2ce05981109553 0x1612576c0690289 0x25cc4f54585858a) (w 0x3240a2497386a2 0x2bbe063810893d7 0x1e3a578c45515b5 0x17ac10a4af3899a)) (q (w 0x29ce1258a728bd7 0x434084831311a1 0x2bde02f809695eb 0x11224b9c9730291) (w 0x2a6a452c44b114a 0x63c5034a9b86da 0x2be622a8742940f 0x2bee38f84e70e41)))) (q (q (q (w 0x151a57ec0c90219 0x185257fc23d075e 0x2c0e2298b0188a2 0x1d22343c1b10d0d) (w 0x18404a4b0588aa 0x1b42583c1050862 0x152c48947938f26 0x2c2e2a489129613)) (q (w 0x10144a64b0d8ae6 0x2b762028adc961f 0xf9a588c9b70dc1 0x1b42507c3e5141e) (w 0x71c4444b1382ca 0x2c5622b86d09113 0x1b44502c1651409 0x24be1d7892e962f))) (q (q (w 0x2c6609283210899 0x60a58dc12f0011 0x63c2e14b1d83e6 0x1c7c490873c963f) (w 0x2c8e24e8a169643 0x1da2592c11902b1 0x1a923b4c31b0236 0x1d32352c16502d6)) (q (w 0x1be2593c5a50b3e 0x6bc13f4b2980fe 0x1da60b187689657 0x58c36b4b2d8d5e) (w 0x5a60b486bc965f 0x110620380d70881 0x1c2a598c2c30305 0x105c3824b338882))))))) (q (q (q (q (q (q (w 0x101c39846bb8d76 0x46c36946cb8d96 0x2cd657d87248e63 0x161e3928afb0b0d) (w 0xc260ac830913c1 0x50c0a483d70195 0xfe4015881487af 0x49c3834afb84fe)) (q (w 0x1c409386a68e0f 0x257a353c15b02ae 0x269c3904b37898a 0x9fc01589889673) (w 0x5fc2fd4b3b9106 0x1fc1b787628bf7 0xb3c18889048ec7 0x2416122895f09a2))) (q (q (w 0x15aa177c2ef07ed 0x49c594456b8b7e 0x1b7a59ec15b02ae 0x12e42b5495b92b6) (w 0x1ff450c855e8ad7 0x16fc2bd89f29433 0xdbc25c8771119a 0x87610e817a8af7)) (q (w 0x1fe24f9c1ad0511 0xac0d047f98972 0x21d450489f8967f 0x241e21589069413) (w 0x842325c2210c95 0x1dcc3fc47838f06 0x1b1c203872c9683 0x1cb619f88208d8f)))) (q (q (q (w 0x2c2101c2030a15 0x81c53540b184ce 0x2de05b8a1c8a17 0x2a6a410c5a113ad) (w 0x16843fc49d78b46 0x15760c0855c8ff3 0x9e21e4c3c90bad 0x167c45042798176)) (q (w 0x21762d1885c8baf 0x1a7a450c59f153d 0x5943b0469f8b3a 0x40e0818b068ec3) (w 0x287629884e70d65 0x29ae41685170651 0x126254dc44f151d 0x10bc4764a9f8c72))) (q (q (w 0x1b82583c49511db 0x92c0044b438a3a 0x1bec20286fc968b 0x17ce00085f28df7) (w 0x1a963528b2f0d5d 0xde24c80370221 0x1abe25580170c31 0x8621e4c3c90771)) (q (w 0xb544574b2f958a 0x27e40d78a08915f 0x2ace0bf8ab2968f 0xe344e888230cf1) (w 0x19e603f87b2871b 0x9ea3d9c3fb1181 0x227443a48c1832a 0x227637d870490eb))))) (q (q (q (q (w 0x9fc16a81850fa1 0x20a42574b4987ee 0xfdc1d282d50a8e 0x92c51e482987ea) (w 0x5ae0b5847c9697 0x20a25a6c2d51101 0xdbc4d24b4f893a 0x26402f817896a3)) (q (w 0x6c40d04b53813a 0x29be53787168363 0x1c4a5aac9b70429 0x1af2537c70f14de) (w 0x1c2a5abca6f082e 0x23ec13e4b59929a 0x1c2c2a580f107ea 0x23ee20283fb0e2e))) (q (q (w 0x29bc5ab88630fe2 0x287e50f854494df 0x13ca5a7c0f1169d 0x152c50f44f384b2) (w 0x3c41fd83f5074a 0x290250fc4050e16 0x225abc2a9057e 0x29ce16088e714e6)) (q (w 0x114c1bb807915d5 0x294c3ef889f0a9a 0x33c3708771109a 0x1af420b80090076) (w 0x2d6c0798b3296b7 0x2d4a5adc6bd0e1e 0xd9c42f81b1010a 0x2b7c52982870e12)))) (q (q (q (w 0x192c354847f0ad6 0x1af420b870f0972 0x6c65ad80090dc2 0x2cca143c12f162d) (w 0x5a435e81b11696 0x5bc02f8aa88363 0x2450286d10582 0x1c3c25c864b0d52)) (q (w 0xa9c1608b168ad7 0x15ae370856b0496 0xa1c004812d162d 0x1aa22b5c6e10ad6) (w 0x16ca325c6e11682 0xf3c36882c102de 0xa1e14383b9140a 0x28165ab81d51481))) (q (q (w 0xfd400482870c95 0x101438587e301e2 0x1c3c370856b07f6 0x23a40ea881c850f) (w 0xa9c12582450012 0x59436882c10552 0x1b440968b1a8ad7 0xa1c2b5864b82ca)) (q (w 0xa9a0d8ca6f0362 0x6c43894287968a 0x33c54a86f68363 0xddc580456b8362) (w 0x123c24585b11483 0x2622554c41701a2 0x23442c24b01800e 0x2c5e04b822f0066)))))) (q (q (q (q (q (w 0x15ae0d8856b1601 0x2c0606780f116b1 0xdfc46889eb05a5 0x17c0428b170706) (w 0x2c5e22884f693d7 0x2c5c067887707ed 0xb544e082d90636 0x5741b7835f1362)) (q (w 0x1b444f589b70e12 0x1aa40b48165024e 0x19c42dd86250ff2 0x1bdc2df87810c92) (w 0x57c37085790e1e 0x15ae0d88a6f0ad6 0x101456d8a41091d 0x16c400085c701ce))) (q (q (w 0x1e2403c80751552 0x1e042c086490b76 0x171e0938a950b7e 0x28437b86e104d2) (w 0x2cc40a348778012 0xc401988d10b0a 0x27ae06181090b0b 0x26ac07481650da2)) (q (w 0x2443b815f02d2 0x15ac0d88a6f08fe 0x30c0b781088ad7 0xd94499871090ef) (w 0x2b7c1b387090a2e 0x1a7434584b914a6 0x14bc26b84f69267 0x12e422684490902)))) (q (q (q (w 0x262226bc413081e 0x105c38586bd01e2 0x1c3878933080a 0x171a520c05900a2) (w 0xfd438545c78142 0x22554c3fb080a 0x1b841348a410b8e 0x2c044c445c78dee)) (q (w 0x1122520c7810c66 0x1014241870b1136 0x1e0431f8a4107f6 0x171c089800702d2) (w 0x21dc01882789137 0x1aa405a81690266 0x242df86710ff2 0x1b8438785c71136))) (q (q (w 0x6c638981b10ad6 0x147c384836f14e9 0x76415482c10da2 0x11442e087bc84f3) (w 0x213423e808106ee 0x16fc3248adf14a6 0xfdc26b8b4c8103 0x1014554870b074a)) (q (w 0x342c0808107f6 0x2a543c48127019e 0x16ec2df86710dee 0x1a7434587810c7e) (w 0x20601d85790e1e 0x33c078875b0d75 0x9e4103808088fb 0x1c72040c1b114de))))) (q (q (q (q (w 0x2d2438542798a3e 0x33c49983fb080a 0x1c3c34e889f0d16 0x204089805900a2) (w 0x135e56f87a68103 0x135a2b5cb4b0011 0x3cc5a444d7840e 0x135c1fd84050e16)) (q (w 0x135e34e868b0012 0x28f213ccadf04f1 0x1c2c0788aa9017e 0x2413c84050eb2) (w 0x2040d8847f09ae 0x342e280e68103 0x16044bb889f0f7a 0x39e3c085bb0daa))) (q (q (w 0x2c4a13cca731625 0x97c130815f0b66 0x33c58744d7849e 0x26ac26b8adc8b67) (w 0x1e04319870b08fe 0x3c426b827c8b83 0x26ac0b482790b82 0xa1a13cc00908fe)) (q (w 0x161443b44d78582 0x11fc4f589aa8b0b 0x57c0b480e91626 0x2040d88a6f04f2) (w 0x17060978b1284f3 0x1c2c3c086330b65 0x98457a814c8b67 0x57c13e824f04be)))) (q (q (q (w 0x16cc5898169000e 0x1c4450a8708849f 0x147c28c83a504bf 0x61425682d507f2) (w 0x93c0b480f104fe 0x1e0434e863f0d16 0x12c2e0870f0972 0x2ec51d424f8226)) (q (w 0x9e4127800904c3 0x20604081b114de 0x1c4a0d8c06d14f9 0x29c22640818102) (w 0x21343d98448849f 0x227c06787810c7e 0x206040871484f3 0x1b422d9c3d90295))) (q (q (w 0x2c0a2e0c70b10b6 0x253c24585b105b6 0x10144a680e301ba 0x1e64319870f0e16) (w 0x37416d860a8b8b 0xb6e4a6894f01c6 0x5fc4de81bd12f1 0x171e50282c10552)) (q (w 0x171601d85c50f01 0x1ae436c8b4f0db5 0x9e41fd84170236 0x1a2c3f28b15109a) (w 0x1714040850d0d3a 0x1c5c24e85c684f3 0x12442e2c70f0e22 0x1af22e3c8630cba))))))))) (q (q (q (q (q (q (q (q (w 0x171c20b85c5143e 0x1a7443187e50cba 0x144c040427984f2 0x105c47d86bc8b8b) (w 0x20428682788b8f 0x269c398889e84f3 0x1c5c2e384908d77 0x2a9a2e3c69d0fca)) (q (w 0x135c2e34731875e 0x9e613c856b0b82 0x15ae387876f0e21 0x1e042dd8b3d0dc1) (w 0x1c4c480cf0a22 0x171e13c85c18102 0x171a25ac4b51029 0xbec12145c58b8a))) (q (q (w 0xebc4a785471226 0x1a743f287810c66 0x220c28888148487 0x90c38585c781e6) (w 0x122c247845108a6 0x2842df864904d2 0x20437f8701093a 0x227423e88288487)) (q (w 0x16ec23f824307f6 0x1a743f2868b0f02 0x1bfc380849d0012 0x2c8458c82da8487) (w 0x114431f8511075e 0x16fc324848b08a6 0x2043c086330e16 0x4ac18f844c8eb3)))) (q (q (q (w 0x1ef430685a705ce 0x25344a7801505f6 0x241d7873d0142 0x18fc319870b0eb2) (w 0x123c2e282430f02 0x1924245845308a2 0x22095c2790b7e 0x2042e2812b0b8e)) (q (w 0xfdc59d8aa88257 0xfec202870b08fa 0x9e43c085bb0256 0x20428980810a1a) (w 0x90e28687108257 0x25b213cc965050d 0x2704384426384c6 0x1b5416d86d8850f))) (q (q (w 0x1e04319845108ae 0xb6e426876d066e 0x22b4173c5110969 0xec09782db063f) (w 0x4ac04080090226 0x112216dc12b04c2 0x115c44f863f014e 0x39e36a878101ce)) (q (w 0x9a4004812f063e 0x1014040812b0226 0xb6c209840f082e 0x4b41fa80e6863f) (w 0x9a418f80b5017a 0x10141fd812b0226 0xb6c209840f082e 0x20428985c0816b))))) (q (q (q (q (w 0x2d605a812b026e 0x39e38786a10e11 0x2d609582610169 0x1c2a095c5131311) (w 0x1c2a130c51101ce 0x98404042db880a 0x1444073426185b6 0x3c417340e7880a)) (q (w 0x2a7438b42db82d2 0x26ac0af8a67055e 0x1612173cb1308fe 0x1f5417380c301e2) (w 0x2c4c13082db0186 0x20423f81691356 0x1c2a130c0b502be 0x192c09540e781ce))) (q (q (w 0x3c4475816901e2 0x204130816901ce 0x2c8c38440b5816a 0x1c8a095c71101cf) (w 0x2d438a42618a22 0x141dc882485b7 0x1441b42e785e2 0xc7e186839c85e3)) (q (w 0xfc223ec30705e9 0xbac3d14585879a 0x1706517857285d7 0x23622e2c15f0931) (w 0x841fb45c785aa 0x58435e464b804a 0xa4440841618da2 0x18fc34884df13c2)))) (q (q (q (w 0x29743c085bf0fee 0x17aa3acc4e70b3a 0xc6c3ac45eb831e 0x1fe62ce87128eb3) (w 0x1262408c31b10ad 0x1c4a412c39302ea 0x2c4c38647c58f8a 0x30c075810a9053)) (q (w 0x216e166893c906f 0x1e8a44dc5a50e25 0x1efc38b44218842 0x17c03381e08f7f) (w 0x22b62128498913b 0x21ba3fcc7f90e2d 0x842475c3cb07a2 0x2b4439d48fb9346))) (q (q (w 0x1a8c388473b964e 0x2cb439b46a38da2 0x279236bc6d70e6a 0x14f2499c86f11d6) (w 0x24f641989df1512 0xd824b2c02b1469 0x1aa2310c2dd0c42 0x4742fb496d82ce)) (q (w 0x25e616e83e88bef 0x1b3a4e0cacf0925 0xee2367c1570eb6 0xb743ca475b90fe) (w 0x27ae039815a90ff 0xd7a178c02105e1 0x17c0a248af915e 0x104420a8614943f)))))) (q (q (q (q (q (w 0x26403381788823 0x258e07a8962882b 0x1232517c07f06bd 0x134251ac36908a6) (w 0x2ac30544d19322 0x69410740ab8782 0x4c0d289829323 0x84c10880a30086)) (q (w 0x1de43d8815b02b2 0x105404e498384b2 0xc1c445827e882b 0x222e21583f70aee) (w 0x1a5e2d184050d2d 0x28ee0a287530221 0x20b2048c0910299 0x21457b4a3d868e))) (q (q (w 0x514083809e9483 0x8843ab4a5380d2 0x28a6514882c8eaf 0x1af252ec2351291) (w 0x23242264a6782ce 0x66c5a24a6f8a8e 0x24820cdc27f04fa 0x1cb23dac9a50f6a)) (q (w 0x1c3a396c3650a2e 0x15c43e64a738256 0x49c08d879294eb 0x29f644c86d08f27) (w 0x27a451c3731145 0x1d1a544c1f903fe 0x2b8c27c4a9d893a 0x27ac03887a6954f)))) (q (q (q (w 0x225c0af86a90f5a 0x1de444c86d108de 0xfec06b894d0c6a 0x10dc35e84230e16) (w 0x1fe43df88270716 0x225c354438b9086 0x1efc1c585768f5b 0x2b4628887f8959f)) (q (w 0x1b82194c33f0651 0x113c32a4adb8426 0x2b3c25b85390926 0x14343878711093a) (w 0x1c2c56887090a1e 0x19561c588430ff2 0x24cc4ef88870925 0x221e288850f10de))) (q (q (w 0x1f2603987c913d5 0xe2c32a8901110d 0xe2e42187f90f7e 0x236232ac89b0e19) (w 0x19541c0849305d6 0xe2a3dfc38b0a22 0x1fe628887c5117a 0xafc0c147bf8f7e)) (q (w 0x210e1c589dd0b22 0x108c443c5110ca9 0x14443e247bf8f7e 0x19523dfc7bf13bb) (w 0xe2c45e87ab8f56 0x13344214acf86a6 0x27742888ace9087 0x14944a08364959f))))) (q (q (q (q (w 0x1fdc10884dd00da 0x1a0c33f87b10ca6 0x127431e8317116e 0x6f438887130e1e) (w 0x1b8432a8493089e 0x1b8428589bf0a3e 0x277456785110a3e 0x137628b851b0f7e)) (q (w 0x15ba292c5f70da1 0x266c1b245f794c6 0x146c0018049009e 0x15dc2c4820503c6) (w 0x11c423685731382 0x12c03541e38926 0xaa42b98589040a 0x1efc11881e3057e))) (q (q (w 0x124c238846d09ba 0xe2c4ee85110caa 0x2582035c5170a3e 0x1e8a0f1c98d1192) (w 0x27740358183158e 0x144432a84930716 0x1ae1c589dd123a 0xd4c03587f90f55)) (q (w 0x10cc32a406b8a22 0x26ac0ac44dd8f8a 0x172c32e88ce8c7b 0x12ac3e783e48f57) (w 0x29723e7c18f01b2 0x1b9413f827b019e 0x274c2b884b70f9e 0x1f3e1d7870f0f8a)))) (q (q (q (w 0x150434086331455 0xebc24e87cf0a92 0x145c38787a70e22 0x1efc38583fb06a6) (w 0x1ac32a84370d7a 0x1ae28d85110f8a 0x173431789bf07c9 0x1c2c08d80d7108e)) (q (w 0x277421186d10d7a 0xfec0af817302ea 0x221c0358493092e 0xe241c386548d03) (w 0x26fc22447cf80d6 0x1c2c42385cb0d32 0x1efc3fcc6bd089e 0x17d4412815f0236))) (q (q (w 0x1f1416986d109ba 0x11a423684710a22 0x1ac1c58681110e 0x18fc4f0406b8f9e) (w 0x1c24095811d0cc6 0xe2c47f84750da2 0x71c22787cd00d6 0x1ac384412b8e22)) (q (w 0xecc1208a6e8cc7 0x72c0e18aa68d03 0x4a609486808387 0x1c2c33183fb0cd5) (w 0x1efe28088ff0d03 0x1c3c3e684270d01 0x195428687110a1e 0x23fc09585e2884f))))))) (q (q (q (q (q (q (w 0x1c3c3e6838b0d02 0x1b8428687110a1e 0x4ae37b86550a26 0x14f411a88750dc9) (w 0xb4c2808a4b0cfa 0x4ac2a485570ada 0x1c3c3e6838b0dee 0x1b8428687110a1e)) (q (w 0x4ae21386550a26 0x72403e82d90c15 0x1a2c1078213095e 0x199432f83ab0f62) (w 0x127418d84db100e 0x1c44287870f0cc6 0xcbc28986e10a1a 0x63c11f821b0caa))) (q (q (w 0x144c370850f0e1e 0xd6426d465f8caa 0x194c3fb8213095e 0x150c341867f0f62) (w 0x21d4372818f0cbe 0x127428986e10cc6 0x1434388850f0e1e 0x136a32fc21b0caa)) (q (w 0x150c33f87f70636 0x127429e865f046a 0x155c2b682d30a02 0x198c3e6838b0a92) (w 0x1434388850f0e1e 0x29d2213c4270caa 0x14f232fc6550a76 0x199632a87cd1086)))) (q (q (q (w 0x4ac213865f0f7e 0x143c38787cd0716 0x4ae32a850d0e22 0x1bdc0e3831b0a49) (w 0xb4c157844f08ea 0xc442c8858f0cca 0x198c3e6853d0ada 0x144c370850d0e22)) (q (w 0x4ac272883d0caa 0x8f433d44278716 0x2d1c3724525831e 0x1b8437b81c70a4a) (w 0x1496387849d0436 0x150c34187b111f5 0x195403582351546 0x197450b46658436))) (q (q (w 0x1b940c7820f0bd2 0x1b84331866510ea 0x15642a4821b0a26 0xe2c213865f093a) (w 0x1c44287870f0f9a 0x1c2a2f4c6550a1a 0xce403e88ff0bda 0x8dc33687ef065e)) (q (w 0x15e42a08543015a 0x127410d86630a46 0x1b9437081c10e1e 0x6f44e181830346) (w 0x1c442a485250bd2 0x195428785130a1a 0x4ac213865f0ab2 0x84a03ec38b0f9a))))) (q (q (q (q (w 0x1f434187b11346 0x270c0c78183045a 0x1b84387806b0dca 0x1f342ac85250436) (w 0x109c32f85490716 0x143c289850d0e22 0x1f62f481bd0caa 0x2b4a095c06b1345)) (q (w 0x61413f80cf1356 0x1ec43bc812b0426 0x8d455185430d06 0x156424e807d10ea) (w 0x109c10d865f0a92 0x144c38787110dc2 0x1f341c5850f0a1a 0x1c3a03ec6630caa))) (q (q (w 0x198c32a850f0f6a 0x176c20e870b06ce 0x1f432a83fb0f9a 0xd744aa84e0865f) (w 0x1c4424e831b038e 0x198c32a86f70a1a 0xab4089863c883b 0x13842a181bd046a)) (q (w 0x187c3bc865d0fe2 0x127418d835d0c4e 0x163c2a4850d0e22 0xd1c287870f083a) (w 0x1ac1c5832f0736 0x1d4c1b386630caa 0x1f2197c07d0616 0x176c41e86550a6e)))) (q (q (q (w 0x4ac32a838b00fa 0x1f632a8a4f065e 0x19ac095c50f0e1d 0x198c1fd88d309ca) (w 0x143420d870b0e22 0x1f4216838b07a2 0x234c2278446865f 0xebc31684e50d32)) (q (w 0x1c2c18d89210cd6 0xfec1c588230e1e 0x1c44035870900fa 0x106e23688fc8737) (w 0x106c286850f0735 0x209c1cdc07d0716 0x1274121441b80fa 0x18b43f885410e1e))) (q (q (w 0x36413f86e6883b 0x33c0c186bf035e 0x36413f86ec884f 0x24840c186c5035e) (w 0x10744a680cf084e 0x7e4385806b075e 0x16542a4856d127a 0x11b428085e31002)) (q (w 0xfec1c5841b0a1e 0xe6c21b8423065e 0xa1c4ed41af80fa 0x108c38583fb00d6) (w 0xc6c0d7807d0f8a 0x3c05489b8865f 0x2524270829303d6 0xb7433584af007a)))))) (q (q (q (q (q (w 0x188c39f89b3093a 0x1fc431887f70ca6 0xf943168699089a 0x1c3a149c31b075e) (w 0xcbc149852b0cd6 0x81c1fd806b0a3a 0x1f14211870b075e 0x1c2c06b81af00fa)) (q (w 0x1f1421b86bd0846 0x1af2149c1af00fa 0x108c385843701ae 0xcbe0d7807d0f8a) (w 0x60c2a484c90ae1 0xaa411a82bf0a8a 0xf9431687f1055a 0x44c1fd84230e16))) (q (q (w 0x10b4169846d121e 0x1f40d784dd0f8a 0x6f40e386f70716 0x1a6422682930dc2) (w 0xfec19783e50c5a 0x1f14211870b075e 0xe6e18d81af00fa 0x1ac29589b706b9)) (q (w 0x1fdc1cd84df0e26 0xcbc1f286310c46 0x108c38583fb075e 0xc6c03e81af0f8a) (w 0x1d52197c2930dc2 0x1c2c1fd806b1346 0xc6c03e87c50846 0xcbc38782930dc2)))) (q (q (q (w 0x26dc41f439b835e 0xe6c44b86d102c2 0x10b4169843700d6 0xa4c370831b09ba) (w 0x1c2c197870f05ba 0x6bc03e87c50846 0xcbe28c86e08527 0x226445a87ad0da1)) (q (w 0x1e4c4a686350ef2 0x1c4427e859501ae 0xb4c23686630526 0x10dc216870b0d7a) (w 0x6bc3e284dd0846 0xe2c2bc83fb00fa 0x11c40b9849480fb 0x1af454d8448835f))) (q (q (w 0x18b43bc86991132 0x46c1d7894d0c6a 0x1f41c581af0da2 0x273c1ae42938caa) (w 0xb5c317862307ca 0x1f242e685cf05be 0x1b421cdc07302b6 0x57c0b1849508e2)) (q (w 0xa4c35483730736 0x1c4c32a807d0716 0x1da428a87108527 0x1e8c24a81710da2) (w 0x1cc3da870f0872 0x1af4389865506e6 0xe2c149807d01ae 0x20943d1439b8f8a))))) (q (q (q (q (w 0x1af41cd86a9151e 0x1f41c5829301ae 0x5843fc42938caa 0x46c1ed87a3104a) (w 0x1f432a81af0da2 0x22f44e841af8716 0x19540d787c50926 0x15ca0d7c38b00fa)) (q (w 0x1454143439b80fa 0x46c3b488a30e22 0x1aa41ed871300d6 0x119c224441b835e) (w 0x214c30781210c86 0x1a64311835d0632 0x172c2e783dd05be 0x102c200815b0f92))) (q (q (w 0x1b440b886bd01ae 0x15e424a815f0836 0x195444d807d0716 0x1cc38983730526) (w 0x229a18cc1af0d52 0x46c451897707ba 0x113c23886d102c6 0x6bc35480730632)) (q (w 0x1c4c32a838b0526 0x1b8428c8710835f 0x5642a0807f093a 0x190431d87790fca) (w 0x1b82149c11b0892 0x6f428c852d0f06 0xc5c03d84e306be 0x278422588a50e22)))) (q (q (q (w 0x172c2e786990c46 0xe941fa80cf02ae 0x15bc2a485890526 0xb54183811b02be) (w 0x1b4425085f50e1e 0xbe447a82ed11b2 0x113c3d1846908e2 0x1c4c32a807d0716)) (q (w 0xa4e3e281af0e16 0x274435485c71145 0x124c0d7870b0e26 0x46c32a807d0526) (w 0x1f43e2838b117a 0x1c2c2e388908633 0x57c2498367035e 0x5cc354806b10aa))) (q (q (w 0xa4c24a83190da2 0x1652200c65500fa 0x10043c988f510fa 0x124c18c86d110aa) (w 0x15e40d7870b0526 0x195403e806b0716 0xa4e464898c835f 0xeda18cc79d1541)) (q (w 0x102e2ab840193ca 0x1a8a20dc8c90891 0x57c227841d8a1a 0x1f40d787cd0632) (w 0x16143fd44278716 0xd7418d84398e22 0x22442e782d50c46 0xc640af811b12ee)))))))) (q (q (q (q (q (q (q (w 0xd9c4ef80730716 0x1f340d7807d0926 0x1aa43688073084e 0x6bc18c817502e2) (w 0x12863e6838b00fa 0x144c370807f084d 0xe2c0d787cd08e2 0xb0429b8594884f)) (q (w 0xc6c16a8438895f 0x173c311835d06be 0xd9c4ef815f0f12 0xe5c0bb84af0dee) (w 0x109c03e84930632 0xe2c0d787cd0942 0x124c1cb86a900e6 0x1f40d787cd084e))) (q (q (w 0x1af40b886d0884f 0x1f340ad897701ae 0x2694095443982be 0xd9c21c85cf0c46) (w 0x1f40d787cd0632 0x4ae213870b0716 0x1a8c213c50d035d 0x4ac249844f08e2)) (q (w 0x6bc3e6831902be 0x293a095c38b00fa 0x4ae0d7812b00fe 0x1fc3708513035d) (w 0x12864a9853c8873 0x4ac0d7807d122d 0x1f418c838a895f 0x128226ec15f035e)))) (q (q (q (w 0x132c1ca85f713c6 0x6bc03e838b11a2 0x20a44d584af0256 0x28840c1452589ba) (w 0x288448e81828a57 0xe2c26e88290a4a 0x12bc09581af00fa 0x1e2427287aa89bb)) (q (w 0x1c4437b85970636 0x298c27d890f0586 0x1314510870f0306 0x10e409581af0716) (w 0x17da292c4dd095e 0xe2c292852b00fa 0x1496257812b035e 0x136c27088e30385))) (q (q (w 0x127432e82e10252 0x49c2e583090f8e 0x1c4437b831b0f12 0xe2c2bc84fb121e) (w 0x1c3c26e84390a46 0x4a609581af098a 0x1c2c437840b0b1d 0x1c4418d849d0c42)) (q (w 0x4a40c185030a1a 0x12dc26584c50e1e 0x6bc03e806b0716 0x1ae25784390256) (w 0x1c2a094c11b0da1 0x11341d7840b91b2 0x1a6403e87c705aa 0x149409481590b96))))) (q (q (q (q (w 0x90a094c4dd0872 0x15bc2ab81290636 0x4ac0d7807d0716 0xe6c095406b80d6) (w 0x6bc468841c8253 0x1ac22784dd0872 0x273425042438716 0x21641d7870b11ea)) (q (w 0x1f4287870f093a 0x15640c1858d0a92 0x6bc12184cb095e 0xc6c095838b0252) (w 0xc2409386f70226 0x113c26e84270e22 0x4aa035c43900d6 0x1f40d7806b0f82))) (q (q (w 0x1f7c035c6630716 0x1f9452c854280fb 0x1c7c24e85130d3a 0x152448b871d0a1a) (w 0x144403588b90ae6 0x1e8c01980ae8253 0x6be20688b08257 0x218a121c06b10d1)) (q (w 0xe2e34c830980d6 0x1e021cdc59d0e49 0x18cc1f4441d80d6 0x10e615f8506884f) (w 0x1caa250c06b1225 0x218a257c9e11156 0x2c6457544c58b6a 0x1a6422d8459089a)))) (q (q (q (w 0x218c42882df05ae 0xb5e1d7831b0c8e 0x1b8416fc07f02b9 0x5741ac83e888b3) (w 0x25a458344dd889a 0xe3c04f44e193f6 0x144c044450780d2 0x139c2ce86928a4b)) (q (w 0x2fe05f824c8a57 0x9363d184351049 0x1ac2df452d951e 0x155c09588f88a6f) (w 0x4ae0ba891d0ae6 0x15660c085590dbd 0x16643fb831b09bd 0x13860b884e08b0b))) (q (q (w 0x5640ad80e10229 0xa9c34782a4822b 0x16d61d7825e8b1b 0x1b9c37783af1429) (w 0xefc020860a8b8f 0x16044b0888d014e 0x16ec0ac800d0c7e 0xc0408c889f0f02)) (q (w 0x1c3a1dfc64d109a 0x100c30a45cb9102 0x1e6c32845cd87fa 0x101c315848e8b9f) (w 0x17a616e8860880f 0x17b643984231265 0x9dc4bf80510431 0xfec41745f781da)))))) (q (q (q (q (q (w 0x127434e85e90d16 0x10d44cb461f85ba 0x212a310ca81070e 0x1c5c38a86951306) (w 0x1c2a313c06b0bba 0x1a643198627125e 0x113c03588630f02 0x10941fd821b0f42)) (q (w 0x1b45478a81086e 0x267a313c51f0dc2 0x25c1b2851b005a 0x109431c834d0c4e) (w 0x18841c38a81151e 0x189e11e88688c43 0x2762315c0d51529 0x21541cc462d82de))) (q (q (w 0x18d609882a88c63 0x18ee2388171092d 0x50a31ec0bb15c1 0x24c0484641825a) (w 0x3e2048c77707b2 0x1f7a049c42314f6 0x22321c59d1356 0x33c04986430106)) (q (w 0x1c4c4ae802100da 0x257c0d9827f099a 0x6ce122824b0e2e 0x9e448d89ef1381) (w 0x9144af84cf0366 0x147c04180510042 0x1ac0d841b38a26 0x2412321c0831356)))) (q (q (q (w 0x6ca328c5130a3a 0x6ce32186510a3a 0x5e2321c49d1245 0xaa42ca8097027a) (w 0x105458e81fd03f6 0x227a09ec245057e 0x142c47d41fb80d6 0x194603589a6882b)) (q (w 0x1c7c38e87310e31 0x197e0b4870c8cab 0x1b12331c7d30e65 0x110639487330882) (w 0x1732332c9a70e35 0xdd40908abf0b62 0x227c3098abf0d8e 0x1f7c03a87810f32))) (q (q (w 0x25320b4c06b02d2 0x1a7431781690d96 0x101c385416980d6 0x7ea335c06b0d7a) (w 0x15e42ca867b8f26 0xcfc1a0843d1236 0xd9419582cd05a2 0x1954288866b06ce)) (q (w 0x1ac34e87e50ca2 0x1d41ba8a0e8683 0x1f7c390872f0e32 0x143428b866b134e) (w 0x110434e862f0682 0x2a4c3e5434180d6 0xd9c355813d02d2 0x3b4011800b019e))))) (q (q (q (q (w 0x9140c1801b01ea 0x1afc2038718827b 0x146c264813d134e 0xd04252850f0946) (w 0x3b432f806b0016 0x2d1401180f50052 0x4f611a80cf04ee 0x151c28b851b0cc5)) (q (w 0x1a744d387e50e36 0x8d409e8727075e 0x197c03580f5019e 0x1cd209ecb4501da) (w 0x2c120b4c7270c3e 0xa742ca86cb1176 0x14d4272821b0432 0x113c36084b70a5e))) (q (q (w 0x5a41b783a115be 0x16e43f287990caa 0x11042cc869d0f02 0x144c28f851d0e26) (w 0x197c09e86e10a32 0x9dc067823500d6 0x2d1407a80ed0046 0x225c0b98aba827b)) (q (w 0x58444f416992d2 0x8c4154811302d2 0x2c740fc84c70a3a 0x33c0db8183120a) (w 0x257c5a2806b01da 0x1c42118c245027a 0x1ac3b9434189ce 0x1ac1a08530880f)))) (q (q (q (w 0x5cc08d86d4887b 0x1e52220c6ad013a 0x147c28e865506ae 0x2b2455584de8a63) (w 0x14c437082090e22 0x227c3ef808d0882 0x18bc18487f10cba 0x2361b3806b0d3a)) (q (w 0x11060af846f02c1 0x1ac2978367011a 0x1c5c203843d0682 0x8c06782350e26) (w 0x3d4014801b01da 0x4f44af84b7168a 0x1e7a046c231048a 0x256445e42319332))) (q (q (w 0x11b419543418702 0x1a743178b58880f 0xd94203849307f6 0x101e03585210682) (w 0x60c3d18439117d 0x10f625184c9098e 0x1dfa21cc46d0871 0x57c0dd889f042e)) (q (w 0xd1c43d85f50ada 0x10e423686df0b2a 0x5843c9889e842f 0x10e40c182170582) (w 0x18d210bc57900d6 0x27040c1847103a6 0xb4c18684cf0926 0x85c4138577117a))))))) (q (q (q (q (q (q (w 0x92c046843d080e 0x8c13b80cf048a 0xa400d80f501da 0x20b2014cb45027a) (w 0x60c2c4832903ae 0xb4c18684cf0926 0x209c2b98577117a 0x85e0b08ac8811b)) (q (w 0x11b427e85950582 0x56a046c06b011a 0xd0c41643299346 0x57c19442038406) (w 0x28f21a1c4970132 0x25a40b0433d867a 0xcf404c83430652 0x5a410b40998406))) (q (q (w 0x1de404c81bd082a 0x1b8403585dd0f62 0x257c48284cf036e 0x146428a8517011a) (w 0x8c076801b0052 0x91409e80cf168a 0x8e0358ac88037 0xb4c413885502c2)) (q (w 0x257c48284cf0036 0x33c28c8515011a 0x4f40148517048a 0x195200dcb4501da) (w 0x110418487f10ca2 0x144c28885390dc2 0x91411a895f166e 0x2d1407a80ed019e)))) (q (q (q (w 0xa609e801b0a1a 0xb0429e822d02ed 0x17d42ca856d0306 0x1e8c28085e30872) (w 0x1f0421988270722 0x3b409e801b0052 0xda00dc245168a 0x57c4148161086e)) (q (w 0x814115806b113e 0x44c025812f0162 0xafc0ea8a050b22 0xa6001817d0a06) (w 0x57c4d588330be9 0x1acc32186b0811b 0x8b4046807d00e2 0xe3c29e408d80d6))) (q (q (w 0x41440f80350a02 0x1b8201ac1bb0626 0x152401a8229011a 0x133448b857107a6) (w 0x91411a80290306 0x6c0018277019e 0x3e2014c50d0a1e 0x199201ac8ff0862)) (q (w 0x33c15e88290ed6 0x24c1fd86e100d6 0x1444266818312ba 0x92c00d80030a26) (w 0x236122802912be 0x14ec04685050409 0xc125803500ca 0x257c266818303aa))))) (q (q (q (q (w 0x19600d82450052 0x57c41485390935 0x1ac40786ba811b 0x1fc428886548133) (w 0x1b8406786510612 0x1acc4d086b0827b 0x44c15481ff012a 0x227c3f8806d00e2)) (q (w 0x5e403583090fbe 0x26409e80f10072 0x133426580cf011a 0x15cc2a4850d0dc2) (w 0x15cc5668ac30a76 0x754001823500ca 0x2cdc4af84cd0306 0x6c28982450052))) (q (q (w 0x46c4d086da8053 0x19408d86d880cb 0x1ac184889f0fe2 0x2b342d98a3880cb) (w 0x1ac56f86d6811b 0x257c1fd82c10e12 0x60c0db82270aee 0x914014871303f2)) (q (w 0x9dc00d81d90432 0x4f62a480648133 0x256a0bbc1b70ae2 0x5dc48281bb827a) (w 0x147410c809911ce 0x76413b80cf046a 0x1f20bbc0290036 0x197c067817700da)))) (q (q (q (w 0x14744fa41778a32 0x108c2b9857713ee 0x6c00180f902ee 0x6ea0bbc6e10496) (w 0x8d413c85f70a3a 0x7640bb8003019e 0xa4370801b0a32 0x8640db89048377)) (q (w 0x9144af81b30a3a 0x6c0ec802904ee 0x239c41481ba8367 0x80e37081b30036) (w 0xd4204cc5190131 0x162c04c80550092 0x15c41cf8035122a 0x92c0db82270aee))) (q (q (w 0xa7c50280290006 0x80c16088290036 0x20a459786e10366 0x9dc06782030582) (w 0x6cc00d81d900d6 0x57c03240998dc2 0x245424a851d0a32 0x6cc06782350582)) (q (w 0x10dc53d85490dc2 0xda101c1770132 0x2c40dd81b702be 0x9e4473852d0bee) (w 0x29ec21b85770406 0x1b840ec81b30132 0x26600d800302ee 0x4ac2b980b1006d)))))) (q (q (q (q (q (w 0x10e4097803502c2 0x9141258183140a 0xde0af801b0006 0x155c2bb81b9015d) (w 0x57c0b08a7b086e 0xaa41a78508815f 0x11c409785950292 0x91401b80af11d2)) (q (w 0xde0af80290036 0x17c01a831f0935 0x4bc4b4814900c6 0x10dc05940638006) (w 0x6e4031816114f6 0x1252058c15f099e 0x29ec21b80b3959a 0x2414263806302c2))) (q (q (w 0x92c01b895f0162 0x57c014801b048a 0xc245608572806f 0x1c2c02f81430202) (w 0x20a44d580f1025e 0x8d40af80370cbe 0x2b1c46840378036 0x50c0a483d70202)) (q (w 0x2c60ef8a2880c7 0x812095c0cf03f5 0x4f42b9417783aa 0x6ee4ae8092827b) (w 0x80e38480cf0ca1 0xaa201bc0370132 0x2b0c23d4205809a 0x20b429084c9140a)))) (q (q (q (w 0xd4049833f0696 0xc48a85730ae2 0x8a641a875a842f 0x7fc4148ac500b9) (w 0xc9c29088850306 0xa7c14e873b019e 0xa404c8207006e 0x28e416882450036)) (q (w 0x5f416442798ae6 0xdc13c8515120a 0x20b213cc2450052 0x148416982c9864a) (w 0x162c18fc885099e 0x6c13c8a050aae 0xa7404c82070052 0x15dc2b98037053e))) (q (q (w 0x1cdc3b086dc84f3 0x1ac3b1870c864b 0x1b4c3b0871a864f 0x20a40358325064e) (w 0x264067827907f6 0x296c38442798052 0x1944392871b08aa 0xe62192c06b1672)) (q (w 0x17c04f8521067a 0x6dc192815f1356 0x257c26784c90372 0x91413c82c11466) (w 0xdc14e829f019e 0x6c0148099040e 0x85c0af849484f3 0x81c01b829d053e))))) (q (q (q (q (w 0x9e40dd80290132 0x92c122801b0006 0x22f2101c0990406 0x24c2b94217885a) (w 0x252c18f85768127 0x281410b80930b16 0xa7414f82790406 0x92c04c8207006e)) (q (w 0xde014801b0006 0x20a44d5812f143d 0x6dc04a409982be 0x4bc519805f0372) (w 0x80e0af88291356 0x85e0af80951355 0x1c34582893115f1 0x9e616a869d0d16))) (q (q (w 0x24e049894b0165 0x257c0dc81b7042e 0x14c0af80030496 0x6c0ea8183009a) (w 0x2bc41440b3848a 0x60c0598063015f 0x92c15081d5009a 0x18e0af801b048a)) (q (w 0xaa409782311051 0x92c04940b382be 0x15ca049c01b0006 0x17c04681430202) (w 0x197c41489ab025e 0x6c03180b30126 0x80a031c15f006e 0x257c04989ab010a)))) (q (q (w 0x57c01b801b048a 0x2812046c063053a 0x91404682c1015e 0x18e031829f0036) (w 0x133c183872d1409 0x2344032408d861a 0x15dc28b851b011a 0x192046c5730a92)) (w 0x44c154804d0296 0x32c026c06b113e 0x93819e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,596758433233548811791408177292),(13,9187320822455002652810),(15,62871485144761566481203340),(17,113261374865430),(20,9187564019034172579991),(23,65289410570967669760229511),(26,9187455941986816770182),(27,9187406393047214612631),(38,318542515205472852913946342554730638868502),(49,9187320822455002652705),(50,70730646652355030013968406),(53,129),(62,2147663886),(64,74962256289190918019350625),(70,2821383225575881978710267930740598684518711318),(72,606657117881586510604610543761),(73,175120599704748011079764909039253455311078579866320928),(76,8265132239754171080737),(85,28110587807869520008265734),(88,8707921652069984075915),(90,74961887142613322904313953),(91,103366643605651),(95,116010692018355),(98,64383048328715367900954771),(102,100067572031634),(115,1630416321987272746),(129,616559730283776518244101374091),(138,15090724712026558668814),(139,1841985993033531402),(148,1121528812863414350),(149,10133700634),(153,12483526811),(154,1695790),(158,616564870211041969897652617238),(176,10470228001),(180,1121520015696437393),(181,1585329197751664657),(187,71333560175304735051579531),(189,222104838832168),(197,13208413748962376736809),(205,842273747377504394),(206,127005875363990),(207,127005875183751),(211,891425031574052344718489616454),(215,1540297598853333017),(216,83022725513248),(217,76171513956544093009338519),(221,623997043734114882469902827654),(225,2515296122368783587787465577086982),(231,32038452888361113923944458),(241,35062243361592060141821981),(250,8633918497494601515146),(253,2147696662),(258,846779544618770571),(267,8264934056631018258465),(270,14905478146905801613352),(276,16711835794),(279,594274089419844137426158207116),(281,15705358435),(289,32438948806682),(291,102266863665299),(294,1139534415615172753),(295,1558286154745438227),(301,1819518574713471015),(303,1558374127755739162),(304,136355616063566),(305,139102986346675),(312,576491542320398358),(316,623992510446790303988801405021),(322,1842038771873669164),(323,126458200178759),(324,2103172047373022330904),(329,1562812848210927671),(331,576493741612089370),(337,56826413423925238221193362),(356,1062978718434410635),(357,220457719136328),(363,576529478961520719),(365,9150620989088540393569),(367,1288072927291588630),(371,118211392749703),(372,827042477460455760500823244872),(373,9335065932723656450247),(374,127008090284233),(375,1040450275608486038),(376,14429577351),(386,995413729243398294),(388,416),(390,16711819465),(394,932325396946477190),(396,1139543211977146528),(407,1925166),(414,129206643695786),(416,1139547610023600335),(440,1080977166776803345),(444,106390195001530327400448017),(446,1013429227197423769),(448,123709286916303),(453,347),(454,8302003221998886633617),(461,1135020364452995150),(464,12987016787981905813536),(465,1080987070167130256),(467,3210107309380807507974),(479,4722803382614994714653),(481,112443752373287389384572978),(484,8855450581309045489808),(512,8486475167988299972808),(517,118761484501078),(520,1837521980254421017),(524,36271058496239748084465688),(525,203965581639706),(526,428),(528,1139534415615697111),(531,1932092074401251350),(536,136903761952921),(540,1139534414541709485),(541,1117015867454570701),(543,614085967264501865862003212471),(556,1288125156241391638),(560,1837521980522823709),(562,846779545692635274),(565,9187491980133442781341),(567,1121520016233332893),(572,1139540462124204220),(574,1049465170840576134),(584,68725987016736),(592,7785431122),(593,127558852591782),(599,104580717436732614858367002),(601,8597223188624259342486),(602,8486470661086043586694),(610,70376529477682),(616,8855486620552029077654),(617,74962293209714411527602344),(619,76471457997153916479946886),(622,856757880894989669439354650646),(624,132506251927705),(633,309519165997517732022860587048),(634,63140926257732844179407098236942032968),(635,61147003124512628533347499552801423432),(637,1139543212648267957),(643,72845344589573134576918664),(645,131951059410991),(658,1085480769491648646),(661,563013732679901244),(662,139103321661585),(667,413),(671,114852675792873177769017395),(681,14020088512500382261301),(682,203426094538802),(684,9335174029561348718773),(685,1139545409590984885),(686,1139547061341356205),(693,1053968765232398374),(701,316950433453541336762848837711),(704,576514083785015322),(706,576520133112619050),(707,7707939643711617773674649356976188),(710,8633923006042299809964),(716,3473536),(723,213856219643910),(724,1666400589724663858),(725,23575750664013640577925126),(726,213308745809960),(727,222652312666118),(728,224851335921670),(730,1558374127755780122),(731,3449143),(733,3514655),(734,3547451),(735,3383424),(736,76171514195260714602135752),(737,1612347497450889254),(738,123709555343393),(739,104580717400733504317603866),(740,3383583),(741,13208904651218371756102),(742,1837521980254511180),(743,4722848424660461813839),(744,70370891898894),(745,70370489188366),(747,68727262158908),(748,218256548134952),(749,132505379938449),(750,3539072),(751,3383631),(752,17531343052985563827470346),(755,3350827),(756,4722830402015615115286),(757,4722830383870988599310),(758,75264118786712700137881800),(759,316946806048744545341571121166),(761,17531416866987303042629638),(762,1139547610023592096),(764,3547447),(765,127006076756137),(766,3099395317540793450536),(767,13208332681418425950255),(771,111227595520068409375907920),(772,118761685926023),(773,3099395317538511470598),(774,3187015),(775,218258695880776),(776,1824026575072108616),(777,68725986951200),(778,224306009833544),(779,1824024375511933004),(780,25995004526041467670028294),(781,179771359182854),(782,1139543211977187537),(784,8301967175609681649809),(785,3481935),(786,3514703),(787,576493191587774490),(789,576493191587692569),(790,65289410557456870878118033),(791,3449175),(792,594276508710496062912792690845),(793,3514711),(795,11585037196439035723823),(796,123709622419609),(797,1139534414742790297),(798,98416760938639),(799,3514715),(800,56826413324833400558870668),(801,576524531159326770),(803,4722758341122505392198),(805,118761685377159),(806,576514084792041504),(808,43433863675926),(809,3481959),(810,111834272426525270594928690),(814,3416427),(815,15033630753),(816,1040449725315375251),(817,1053968771675086944),(822,37480832969660159670714408),(823,114860719424489438734409757),(825,138553498763357),(826,576504186167099418),(827,13577312604388663763017),(828,1950102072582332454),(829,103912170586134),(835,126455515504777),(837,3449191),(838,36573880323514957748928556),(842,68727597662268),(843,544988887400505424),(844,3416411),(845,576529479565672540),(846,3440768),(847,563012083009585200),(848,576517383058546767),(850,123155772473377),(851,10552375358860546015254),(855,59485062437019035034756677438475403335),(868,1135035757279961163),(871,1288131758478589974),(879,9335151511563211866284),(884,9150593984536427307062),(893,8265105217604838694970),(899,138550948364315),(918,8154397743114857177230),(920,1666390692912095282),(935,1135043453593067613),(936,95667176218673),(937,14832836817),(939,1360149213027319825),(940,4612194984015327518779),(942,119311441690777),(943,13872496542763753201752),(946,70374918864922),(947,576527280542253112),(950,576514084523606048),(951,576519583088295974),(952,544999334170386520),(954,576522881690370096),(955,116562259992721),(956,3547423),(957,11142297321521979711530),(958,100617059221639),(960,3506304),(962,1288077326143643680),(963,12282380311),(965,11142315338119512449038),(966,139104596893867),(967,136904768675993),(968,136904768757913),(969,12684591131),(971,1139513522008596634),(972,3514721),(973,2744448),(976,1139534414675706009),(977,139103322218696),(978,3481903),(979,639022),(980,1914056233065988110),(983,4722830383871055749134),(984,3547439),(985,118207567044691),(987,1040432131183337622),(988,3416445),(989,136905573982361),(990,213310893555784),(993,190221686333466),(1000,13208413754460270542886),(1002,118211795427475),(1003,123155772080155),(1004,100616656593031),(1005,134702658117778),(1006,1035913683047768091),(1007,70370891841550),(1008,102816619348115),(1009,102816619372691),(1010,3449203),(1011,6494024117452704669832),(1012,1711436585998450748),(1013,14228807835),(1014,1918659564040838266886),(1015,32340684347767820887670790),(1016,3416435),(1017,11142315338119445266446),(1018,1630414672786972770),(1019,3481963),(1022,136355885293748),(1023,7933045819780329840787),(1025,1139547061006074068),(1026,13355929156954645553199),(1028,4722848401019082522671),(1029,1008908581582118970),(1030,108208048433055081740124230),(1032,13356005721448725102671),(1033,136349642858551),(1034,8486470663288824971398),(1035,14228807815),(1036,111225787599529898527817745),(1037,85770296074299),(1038,76473708756678421285077164),(1040,13577348635934797389872),(1041,123709622509772),(1043,136904298930380),(1044,15033663521),(1045,102261762416683),(1046,129758144315562),(1048,14832787602),(1049,132506252378321),(1050,14564352146),(1051,65289927079803932852248712),(1052,123709555318944),(1053,123709823721632),(1056,1121530462131003561),(1058,8154384215269987958920),(1059,1288077324331466777),(1060,1558304301116940317),(1061,68727597629496),(1062,576514084792107040),(1063,1040450275608510671),(1065,3099408829990284967942),(1067,13356005721448725102666),(1069,123160135016604),(1070,12987052816778052313120),(1071,1035925232752582790),(1072,576509136654090262),(1073,3408000),(1074,9335151511563212128460),(1075,15090724729618744590346),(1077,26297235985448724523532298),(1078,576490992228941846),(1080,136905574064343),(1083,5792966772361025167496),(1084,1288077325875019802),(1087,1540287703248658454),(1088,13208413754460270772294),(1089,14161469587),(1090,136904701575337),(1092,1414189110826254383),(1093,75264487744112170787610774),(1094,190221686227003),(1095,12282380423),(1097,2842752),(1098,4612167947020373565454),(1099,123708816728209),(1102,8633859946850014077069),(1103,70370891874326),(1104,1711436585662947388),(1106,12765561273608269152262),(1108,4722929496602325114972),(1109,70374918905882),(1110,1013428127618302105),(1111,100953275899579284265820174),(1113,3210111814629904146450),(1116,136905372786904),(1118,139104932790485),(1119,76473745650166570851860680),(1120,100617260753065),(1121,576493191654989846),(1122,190223900885021),(1123,9187564045973885362352),(1125,968390481405984914),(1126,508960090381549647),(1128,139103053611165),(1130,576529479901216860),(1131,14020088512500718198876),(1132,118761685942470),(1133,1842015679511912458),(1134,972895730301067417),(1135,1504253408134668358),(1136,123624987840968476690931730),(1137,1630361895557636173),(1138,842273197286178962),(1140,1058449279075721355),(1141,8486497687635838484680),(1142,8892344074405005230233),(1143,1085481871217631337),(1144,12618036865563303231567),(1145,1085491220020125856),(1146,14430118089),(1147,118761684885527),(1151,136903762043084),(1152,136905372664009),(1153,136904701575369),(1154,623997044287575755326783643816),(1155,1121523315238166681),(1156,1139547611030405301),(1157,1139539913106481325),(1158,1139544860908806325),(1160,846779546498138282),(1161,70376529608786),(1162,16443482301),(1164,7969754636150751019153),(1165,76171514195260714266558664),(1166,139104932790453),(1167,139100905865373),(1170,8892393620597372199057),(1171,1139544862049927341),(1172,1288061932712230937),(1173,53199119357155448965939336),(1174,118761685925911),(1175,12766687180663011598369),(1177,8486497688185728516296),(1178,190221686292539),(1179,1288072928097067030),(1180,9335169523212002951373),(1181,136903627759817),(1183,1288077325875019790),(1185,121510599155912),(1186,576511334804840477),(1187,203421664428114),(1190,188022394642454),(1191,188022394642502),(1192,111225898316026437949849648),(1195,4722848401019082498074),(1199,138555177107636),(1201,972895730905047175),(1202,13356163207),(1203,1116992771535577142),(1204,123709890822301),(1205,102816485294234),(1206,9663946777),(1207,1013430876330262673),(1208,235851150450710),(1209,4787193422950786419182440184782988),(1210,103366643761299),(1211,157232310493198),(1212,12618036865013211848726),(1213,136904768684149),(1214,134702389682322),(1216,114852675792886373519163437),(1218,1396148323836420134),(1219,7969714102104837243027),(1220,69520097640890996886749318),(1221,31131758528153741401669642),(1223,576487143736950822),(1224,11142090152090762821673),(1225,13060772240176380764199),(1226,8302030247448095752349),(1230,103916332572838),(1233,113259361722383),(1234,12322888959833724805134),(1236,1540279456911474743),(1237,15033565217),(1238,62266542601580736218923030),(1239,8265078190510791786529),(1240,12322934001327489499150),(1242,113257281757265),(1243,13824811023),(1244,17531121683048928624328710),(1245,842269349062525062),(1246,1139547061005811892),(1249,9334894774494990540970),(1250,1504261104783188038),(1251,1504261104783187982),(1252,7600878270131204579382),(1253,1035927977034801206),(1255,3210107311030276784134),(1256,123709286916241),(1257,1121530463741853863),(1258,9298280541413661114535),(1259,12987052816778924777545),(1264,1558304301116940314),(1267,13355929156955920621615),(1268,1121524415823773900),(1269,1288072926284922897),(1270,9335151509361906786461),(1271,1080981022584717456),(1272,190221350682650),(1273,3874072990348069928984),(1274,8597218685024632193230),(1275,16443400338),(1276,102266863780006),(1277,1085491218744606873),(1278,8855364996965891448886),(1279,1013428127618662560),(1280,7969808679346547925128),(1281,927841582420713487),(1282,9334894775043940892811),(1283,108202698242195238399959087),(1284,8486340044054479618216),(1285,13356577678601401155626),(1286,1612380483001057383),(1288,1121523862846480534),(1289,12618581870388051640342),(1291,1630361895557521450),(1292,1117027412192166038),(1293,10470252679),(1294,7464506133608252709602844006023184),(1295,66496823744058005491163275),(1296,1139543211641249949),(1297,203417436569687),(1298,842273747646120104),(1299,138554908500148),(1302,13208413754460539248710),(1303,1504246261309030447),(1304,13872496542763753201720),(1306,12987084341975443939360),(1307,842273747176317063),(1309,517507299247044817684809220232),(1311,1040434330542112918),(1312,62871780292669494613074056),(1313,576504187979350030),(1314,70372703862798),(1315,576504186972405777),(1316,846779546028318867),(1318,1008919573410086987),(1319,1974318),(1320,544988887400448032),(1321,36558171682014199202284711022618157201),(1322,12483526683),(1323,11437445228900892729391),(1327,1504245711217672239),(1328,1396163716999208998),(1330,1008919572671488015),(1331,10200817681),(1332,222654258888719),(1333,1062978718367301770),(1334,1288061932175360017),(1336,1837537373954220104),(1337,1630431723405295658),(1339,1914089222441812010),(1340,213858971246598),(1341,136905574064281),(1342,157240632467481),(1343,563012083009773610),(1344,1013428677307007121),(1345,7708172342585058639872488351555610),(1346,1013428677642551441),(1347,213858702778378),(1348,7674696810111240904840),(1349,1558298802887548957),(1350,1121528813467697312),(1351,123709823328401),(1352,576493741612130330),(1354,70372703862806),(1355,1288059732145324039),(1356,891425031574052344718489354278),(1358,1117021358502240355),(1359,1013424279059169433),(1362,9298280541413661106343),(1364,945838393240854617),(1365,936862535235256395),(1366,4722911480553876881456),(1367,576519582752784426),(1368,576519583088328746),(1369,102266863739049),(1370,1010267275345448851108805279782),(1371,1288072928097067040),(1372,1121520016166199441),(1374,1139540463197847709),(1375,12987084357369814777888),(1377,6899906535768945041547),(1378,78623671582742),(1381,100948589850123809736286222),(1386,10551929466763308433433),(1387,70376529518642),(1388,231453103939606),(1389,1360182748199043086),(1391,4722875442959758254112),(1394,9335174030110232346781),(1395,4722848400468722704410),(1396,118209782268057),(1398,66498483964537087903039633),(1399,6678442016945168629896),(1400,4722929486155219427360),(1401,1121528812796190873),(1405,8486470663288825241750),(1406,7969952794534623781014),(1407,1666385744035799095),(1410,1135035756072149085),(1412,576529479901134930),(1413,134698765140050),(1414,1121515063061790802),(1416,13825851407),(1418,10469777501),(1420,190222692925451),(1423,13208350699117684908079),(1425,1630361895893065770),(1426,1288061931168702478),(1428,927843781712404495),(1429,100617193595030),(1434,9298240005716868702286),(1439,1035937327380496551),(1441,1892398),(1442,842273747645841542),(1445,118210050842771),(1448,100949475365906288218857486),(1449,554660008236408864685138469000),(1450,1360200340318011430),(1452,188030850367510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500068,get4 s2500068 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500068 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f409782050291 0x234049804d00ca 0x8d42b985490aae 0x146c28b8063019e) (w 0x92c00d8037048a 0x2361f682f6809b 0x2341b2834708f1 0x13401a82cd0646)) (q (w 0x6c01b80030a36 0xd241b2404d8496 0xb34191808d00ba 0x146c09e8003006a) (w 0xa7c16080cf0a2e 0x18c11a804d053a 0x2b14125801b006e 0x1360358063019e))) (q (q (w 0x17603580630361 0x23642280350b81 0x6ec01a837f16a5 0x124c5a940358006) (w 0x9e4246870c8127 0xfc40498367070e 0x257c25b80f1006a 0x8a4035841d0f32)) (q (w 0x4440b78064806b 0x15cc48d854907b2 0x23401a80f90206 0x1ad201ac003019e) (w 0x1f7c03886b7143a 0x16fc33880350a16 0x24140db84cf0372 0x6c067824b046a)))) (q (q (q (w 0x257c25b806b00c6 0xdc28b86e1048a 0x174014804d0366 0x9fc00dc0370a36) (w 0xd61b9835e8053 0x9ea01bc39b0e41 0x2dc13e40298052 0xa9c02b888f0012)) (q (w 0x1cc4385404d854a 0x1c3a02bc7110e1e 0x17603587110c86 0x1d7a031c1811385) (w 0x3340f04065880a 0x1b440b186a8811b 0x2be2d283788127 0x2d2059c59f157d))) (q (q (w 0x5d431040b58b46 0x3e616788ea819b 0x161a07ec06b05b5 0x16744544037806e) (w 0x4f62d08aac8207 0x18c20b1c16f14a5 0x16942bd41b1859e 0x2c647480b08367)) (q (w 0x15aa05ac5630169 0x166c46a41b780d6 0x6ee2d28ade8373 0x222a0d8c2d10361) (w 0x3944bc420381e2 0x8c61598980840b 0x88e2ec85f10445 0x660ff82010031))))) (q (q (q (q (w 0x27520cac1950dc1 0x1ac3b6417f82fe 0x4cc025814c83ff 0x249c2c74279826e) (w 0x1b0c31586fc853b 0x14409b42a18dd6 0xb3602a832c826f 0x20a2081c4550205)) (q (w 0x21da16dc15f0292 0x1d7441b42f781d6 0x1aa452386f6863f 0x1c92191c06b0e12) (w 0x9e40a3432588aa 0xc9e31e872c84f3 0x2282175c2eb07e1 0xca6207841309e6))) (q (q (w 0x1c4a196c0e50dd9 0x2724196433f936a 0xcb61f283e31352 0x14aa1a1c2c102c1) (w 0xe4c0b4434b8a96 0x30c320416988de 0x27441cb81b0869f 0x225c4ff8823070e)) (q (w 0xe3e3dc830886f3 0x15721c8c0f10965 0x254438a439783f2 0xe6e03587130e1e) (w 0xe7e0fc81fd0b29 0xe7c236846913d1 0x244c2a4859087a7 0x7e40fe806b075e)))) (q (q (q (w 0x1f7415486fe87af 0x127403588ab0226 0x113c0f981f907ae 0xf4e1e9839f08e2) (w 0x1c021ebc06b1155 0xf5c089811d0552 0x11c40f983d30db6 0x102c1cf844f03f2)) (q (w 0xe7c23487a3060e 0x1b9c1d781e287a7 0x25120f1c6f90da6 0xf6636686e300d6) (w 0x63c50386790cad 0x1bfc149844687c7 0x78c1ec83e3075e 0x2c4504870b0dc2))) (q (q (w 0x1464535851711b2 0x15243d184c7060e 0xf4c4168591062e 0x5f40c0821b096e) (w 0x11a4238844f03e6 0xe7c0fc81fd08da 0xb7451641e38aee 0x1b5456a86b883e7)) (q (w 0x16d2149c07f12ee 0xe9a183c06b1126 0x10721cfc07700f6 0x1ac46143d38b76) (w 0xeee05c83ba87b3 0x1b820ccc1990051 0x2b5c39543e39182 0x2b5c38c44078b0a)))))) (q (q (q (q (q (w 0x1c2456a86bc8817 0x16643fb84da882b 0x10b603587110636 0x22fc413830d0925) (w 0x1654281890b0872 0x6c450d4433857e 0xa4a0d8c05d0a36 0x146c4f7840b0a5a)) (q (w 0x1e042dd86e100ba 0x26e4203429380d6 0x56403d84c50766 0xa4c103851f0816) (w 0xec56187810b76 0x7940be81b10012 0x13942a4828b00d6 0x44c152823512ea))) (q (q (w 0x140c48581f70552 0x124c2af82bf0b2a 0x10cc3fe849502be 0x28620d8c181053a) (w 0x12540af81b10256 0xa740c084330ffa 0x16540fb82a90226 0x22ac385412b857e)) (q (w 0xaa4089844f00d6 0x6c609581f7057e 0xc1417583ed064d 0x11a41dc84390362) (w 0xafc4ba82a9054a 0xe04095847103ee 0x1720d8c12b08d2 0x16442a4804d046a)))) (q (q (q (w 0x145c28d82bf0362 0x75c0588a6a809b 0x2c615f843909fe 0x12c41381e302ed) (w 0xaa409882bf0872 0x26f42908a4903a6 0x4ac23882bf0302 0x12ba025c04d0162)) (q (w 0x2bec098c3090d32 0x1ac290821904ee 0x14408982a5089e 0x25d41dc84650552) (w 0x12c0fe81f708d2 0x4ac23880b1009a 0x12e0268709057e 0x102a028c82305d9))) (q (q (w 0xa9c3c682350a92 0x1c6445581130552 0xafc21c87a300a2 0x209c4814177889e) (w 0x11a421c81810abe 0x6c609587a30096 0x1e3415481130261 0x5dc22782bf0362)) (q (w 0x1ac02680b10096 0x1443d1404d8256 0x4ac21c804b009a 0x1e8c41988c68097) (w 0x140c41381e308d2 0x10e4095804b0aba 0x1abc254404b857e 0x1aa42858818809b))))) (q (q (q (q (w 0x1ac1df40518e26 0xce426d40b188ae 0x694255412b8662 0x272c3774131835a) (w 0x6b6202876c82ef 0x17720d8c1c70ef5 0x196c26141d780d6 0x7462f281d083c7)) (q (w 0x7961c383850a15 0x299a0fbc4b9163d 0x1bda0fec6a909c2 0x8d402b42778f0a) (w 0x1fd41b242818502 0x242149c3670a4e 0x24ac2b8809703f2 0x57c414844f00ce))) (q (q (w 0x1ac23f848f0912 0x72427483a68123 0x35c55884db07ca 0x1e441b286bd062e) (w 0x2c048870d070e 0x18cc38585bf0c92 0x1dbc17f801d0f02 0x12e438a8a110306)) (q (w 0xa4c0cb84b7004e 0xac32981850b86 0x127403585990fee 0x7604387110e26) (w 0xfec1ee8b0b0add 0x12dc25c8715003a 0x1c2c0c285c30ede 0x194c388849d0e26)))) (q (q (q (w 0x288a00ec06b0b32 0x1c4424e856f0a92 0x2c32013c3fb0e1e 0x9c25b84a907ba) (w 0x146c3878711093a 0x218c3f885990ca6 0x9e1fd806b0a2e 0x1c3435e81751501)) (q (w 0x9c38a8405081a 0x33c5ac402787f6 0x146c28b82808057 0x1fc400e80270056) (w 0x1c3c3c088630c66 0x145c28d85110f4e 0x1c2c004806b06a6 0x14443ab8712803b))) (q (q (w 0x16643d281c70d52 0x1e9c38886f700d6 0x572013c51706a6 0x2c642f980a901ba) (w 0xebc489825700e2 0x146c387849d00ae 0x218c2dd863f0fe2 0x1ac13486e1083a)) (q (w 0xa2c35480090016 0x1c44385801d004e 0xc002851f0a2e 0x26ac0fe8092804f) (w 0x21e22a81b88057 0x9e01380f505cd 0x1262048cb3f07ed 0x1094049815f071a))))))) (q (q (q (q (q (q (w 0x3c406bc82902c2 0x295420d419782c2 0x7f611a824b0b52 0x4ca12bc5c51051) (w 0x41c0fe80c10fc6 0xedc38a809f075e 0x18e42178437069a 0x65c385815f04ae)) (q (w 0x1c5c06680e9070e 0x24c0b088290a5a 0x20a40b08a8f089e 0x18454f40c18126) (w 0x7404280cd0136 0x20a40af83870182 0x760cb809302c2 0x21624b837d0929))) (q (q (w 0xde2060c4230931 0xdb430a40cd82e6 0x1044426876d08a2 0x4ce3c08799146a) (w 0x18fc090824f113d 0x12c03141978f02 0x37426e41fd83a6 0xdbc565424f8762)) (q (w 0x6f410c42578376 0x8ec1d685468503 0x199c33485a70c1e 0x6ac29484f90cda) (w 0xbfc020801103de 0x1ec42e18215131e 0x1fc42cc86530bba 0x1274557833510c6)))) (q (q (q (w 0xa4e3cd89c48477 0x2042153c4710929 0x22bc4f542e7893a 0x273c1ad42eb80e6) (w 0x17a41f48403090e 0x1e04319862505ba 0xd6c242844a864f 0x114422987bc866b)) (q (w 0xd360de89108673 0x36636180d91425 0xde618c842111e5 0x27ec18c87a311d9) (w 0xe0606a86bc86fb 0x1c5c388834b0e25 0x1d94348853e871b 0xa5e03585bf052e))) (q (q (w 0x1c5c15a811908ba 0x20a40b080930a5a 0x1ac33a41198da2 0x8941138182875b) (w 0x46608c86f6844b 0x1dd21d8c06b1359 0x21e42e343b780d6 0x1ac1d78b08877f)) (q (w 0x116c278869a87bb 0xc7422643ed80d6 0x484127431d824a 0x100e2e58712849f) (w 0x21b2203c8b306b9 0x1ac313823d041a 0x1036035848a8817 0x1592208c06b0ad1))))) (q (q (q (q (w 0x1ac2b3441b80d6 0x10be03585328843 0x160a219c06b0a5d 0x1ac246443980d6) (w 0x11060358488887b 0x9c2229c06b1099 0x1ac323427180d6 0x1196035876688b7)) (q (w 0x1662234c06b0d39 0x1ac337447980d6 0x11fe03586a088f7 0x1932242c06b0edd) (w 0x1ac34d448980d6 0x12360358a428917 0x2022247c06b1505 0x1ac4c744af80d6))) (q (q (w 0x130e03587ae8967 0x1602263c06b09e9 0x1ac54844c980d6 0x133e0358a44899b) (w 0x2a52040c06b0101 0x1ac2f544dd80d6 0x13c6035876489bf 0x28d2279c06b0bdd)) (q (w 0x1ac31344f580d6 0x13fe03585e889f3 0x174216bc06b05ad 0x1ac557450580d6) (w 0x149e03585ce8a13 0x2182295c06b0ba5 0x1ac578452f80d6 0x131603584c48a63)))) (q (q (q (w 0x2b9a118c06b0461 0x1ac150453380d6 0x14d603589568543 0x65a099c06b0265) (w 0x1ac0d6419780d6 0x8ee035823a835b 0xc9a149c06b0525 0x1d4456d406b80d6)) (q (w 0x1bdc4448710864f 0x80e48382028a73 0x15d2073c0e70e1d 0x123c14c453b87f6) (w 0xa6608e845d056a 0x16542c985010ab5 0x11e424e8a76856b 0x14fe38e871f091f))) (q (q (w 0x8e431b825d0989 0x170a2adc1d70b7a 0x2c7c37145658972 0x1722b3c7010dfe) (w 0x1b922b4c6e5047a 0x15ae3878711163e 0x22922b6c07b02b9 0x107431f879913ae)) (q (w 0x10ee236843a8adf 0x25a236c9710839 0x7e41634571820e 0x15d63118478858f) (w 0xbaa2bdc9950929 0x1652175c5c90bbe 0x1606160863b068e 0x87c25e818909e5)))))) (q (q (q (q (q (w 0x160e1b3869689e7 0x11921cac3951249 0x9c411e87050df6 0x200c162885a8b0b) (w 0x161e16785030aba 0x1bec1ef823d0989 0x1c2c38a84650b0a 0x20a21efc15f0632)) (q (w 0x57c18c850313da 0xc642c383df0a92 0xb142ae431982be 0xc441cb853c87bf) (w 0x1d4c1e8843b05a6 0xc643fe829d0a06 0xafc4de429d8302 0xa76281829d0302))) (q (q (w 0x134a188c2c51051 0x5f400c8a890066 0xde4188401983f2 0xa742ae831182be) (w 0x6458a8582853b 0xdf438a870d0d4a 0x204c162815f0a06 0x1574188870b053a)) (q (w 0x2a3430e85f48033 0x132c1ca429d82be 0xc444688a208623 0x6441489ab0a06) (w 0x2af200cc019053a 0x288214ec2c50a06 0x18bc06c42c595ca 0x10c4385846908a6)))) (q (q (q (w 0x11d416283fb11fe 0x6414e8a21089e 0x1c4261401987be 0xa760c784b281b3) (w 0xb16388834d142d 0x127416285110e11 0x143437b8711057e 0x11e43fb818104d2)) (q (w 0xc46288871c858b 0xafc2ca844f1092 0xb1437f873d0db2 0x140c18486990a1a) (w 0x15242b442c58032 0x1334157850d0b22 0xb142818269023a 0x6628780190da2))) (q (q (w 0x1c2c1fd80cf08d9 0x57c17b8a0110ee 0x197c4d588d10066 0x8ac033809e823b) (w 0x8b4292809c8457 0x144408e822b0306 0x197c46885db0066 0x1c002815f1356)) (q (w 0x60a08ec82908e6 0xcc115822d1402 0x22115c15f1052 0x50402f810b0042) (w 0x57c11589af013a 0x26ac2ed865f0066 0x11cc23a811d05a6 0x18fc49740339052))))) (q (q (q (q (w 0x10a4385841d0c66 0x197c169803307f6 0x20a423a8473089e 0x476205852a8067) (w 0x8ae0b084710cbd 0x25c00f831307e1 0xb160898142803f 0x8ae049824d0455)) (q (w 0x16b40c3821f0425 0x842126c153150e 0xa4412c82b703da 0x127c12d854283db) (w 0x7b414a84af037e 0x6342d7864f0c0a 0x48c0a8811f031e 0x8f408e827104ea))) (q (q (w 0x75c2de85f90f62 0x150a08fc4690fca 0x96412e89851326 0x7142d7824d0c9e) (w 0x14cc26684f9037e 0x47c07080db029e 0x11a43d885f90fca 0x20a208fc23d03ae)) (q (w 0x128c38741ed8456 0x12dc1938035094e 0x10741db87b10c4a 0x1b84291850b03ae) (w 0x1282115c6a906e6 0xd2126c3a9078e 0x109c20e403585aa 0x9c61c6871484b7)))) (q (q (q (w 0x131214ac81b0e2d 0xebc26683d70afe 0x81c5044313847a 0xc9e18d8a5e8633) (w 0x36207ac0f50ef9 0xb5419340d98442 0xc9e18a89aa8443 0xf342b980810e19)) (q (w 0xd9428d83870eee 0x2e418a89630a22 0x1f218ac3eb12c6 0x1c403e434d819e) (w 0x1b8435e86a902ce 0x3c406783150a3e 0xc5624c865e82cf 0x124c386437982be))) (q (q (w 0x236411483cb01fa 0x2e428d836312c6 0x59e1dd816707d6 0x13e02780590289) (w 0x1660b383ef0775 0xe6a0b3c16f143d 0x19c41c2836703ca 0x2340fa41e58a6e)) (q (w 0xa5437b408d91ca 0x57c027882883eb 0x1a9c0b386ce852b 0xd9428883a286c7) (w 0x5140b3804f0092 0x1124205880a8093 0x1b940248a5502ba 0x1d3a024c36302be)))))))) (q (q (q (q (q (q (q (w 0x21942b984f10972 0x1bfc37e85670e06 0x57428886e50816 0x18fc34580490226) (w 0x1b8420e84690b76 0x33c00180f70a3e 0xb4405c89f7074a 0xfbc46c83cb079e)) (q (w 0x145c1dd851b07d6 0x3bc32f404980b2 0x1241dd804f8012 0x184c38343638172) (w 0xd9c0fd82a110ca 0x8407783650a22 0xcac1b18009019e 0xb4405c89f70092))) (q (q (w 0xfac1f788d90796 0x8602c85170776 0x147c0fd81130119 0x8402c80b9019e) (w 0xeec05c804f0a2e 0x44c02d88e48093 0x2194339404f83f6 0xd942888367087a)) (q (w 0x14dc32487d7009e 0x13e03e806d03f6 0x1c402781670d51 0x2640fd807d0226) (w 0xc28f80f70dc2 0xf3c1e580210092 0x33c46c89f705a2 0xfbc1f580590172)))) (q (q (q (w 0x124a001c5170776 0x146c0f240219062 0xc05c80210dc2 0x2e411483bb07d6) (w 0x33c29540038a3e 0x126203835e8043 0xbba027ca370051 0x11e2001c84f0006)) (q (w 0x13841ce40598ca6 0x14b43d08581092e 0x56202dc4711076 0x45a046c077024a) (w 0x48446d40b981a2 0x23405c815700fa 0x1af432f80b98266 0x3de0eb87790e1a))) (q (q (w 0x45e26a82330a11 0x312099c3070e15 0xf2c18240c5876a 0x25b435e41e588ee) (w 0x1c442a581028543 0x106a081c7150e2e 0xbbe25f84a905fa 0x113401e88df0c15)) (q (w 0xffc429848d088e 0xce2182c3af0812 0x16ec1b6808d150e 0xc1e20e81ff08a6) (w 0x120419c82fd0525 0xd8e16b87428657 0x4321bec575145d 0x436061842502e2))))) (q (q (q (q (w 0xd5e297835703fd 0xe161b3821b013d 0x25a21c6c49d0e89 0x18940244395886a) (w 0xe540424397883a 0x135a042c1710af6 0x5c60038005025a 0x4321cac44f07ad)) (q (w 0x1bc1bd43a381d6 0x183c5438629011a 0x2c2037c4510672 0xf4c59240b182ca) (w 0x1b920b2c6f70da2 0xea637b837b899a 0x28321dbc23f04e9 0xeee2bb8247096e))) (q (q (w 0x285c26d81eb1371 0x1642e141eb8636 0x238446f85cc80b3 0x2aa06fc0df07c2) (w 0x1f217dc2fb066e 0x2a1c2d6433786ae 0xf1e415871086af 0x123a088c4310221)) (q (w 0x33c43f43cb8476 0xf462228946879b 0x5444a6848307ad 0xb74246415182a6) (w 0xeac209860a82a7 0x103421e83310082 0x1e640ac888d1516 0xcc622b85bb0c7e)))) (q (q (q (w 0x2e620e85bb0171 0xda41ae83330911 0x17ea1e9c41d0c4a 0x1ec45241998332) (w 0x3442d743df82b2 0x1ec170836081a3 0xf8609386f686c3 0x7ec0ac806f07bd)) (q (w 0xbf42d3833880df 0x110c1ad835d0022 0x1ef21adc08d0242 0x2345438307081e) (w 0x1ba1aec41d0b76 0x16ec1b4836d06de 0x43a037c41d0c7e 0x1a5438a4369805a))) (q (q (w 0x126447a896887bf 0x14aa1f5c425092a 0x14aa08ec11d1652 0x10ac48e43ef950e) (w 0x16b453c83ee880f 0x7140df8187031a 0x75c3d882110426 0x10a4077802e831b)) (q (w 0x2741a48094805f 0xb43258096812b 0x12644d5409d82be 0x57c18a815f013a) (w 0x25a40a0802e813b 0xda44d5402f8936 0x2741bc80ef005e 0x1264414402f82be)))))) (q (q (q (q (q (w 0x25a017c15f005e 0x1a40af802d05e2 0x10944d588290eba 0x334150402f805e) (w 0x50632f809d82c2 0x25a424a402f805e 0xa844d58093084a 0x6fe017830f02be)) (q (w 0x71632f80cd02c1 0x43a0dfc1bf005a 0x57c04e80ef084a 0x205c304430f837e) (w 0x6fc077810b0192 0xc3c0af88290cbe 0x1b844db84c28217 0x1b940638183044e))) (q (q (w 0x197c0af89650212 0x1c3c10d89ab1052 0x94179809503f2 0x1d7407781bf02be) (w 0x197c085841f0eee 0x96017830f1356 0xc3c32f80ef07f1 0x4260d9870c812b)) (q (w 0x1401288350129 0xbcc46540258216 0x165438b81090e1e 0x1c541fd80ef000a) (w 0x176c38983470856 0x26ac20f87770e12 0xbc3ae8753004a 0x16187865f0216)))) (q (q (q (w 0x59c0a480c7058d 0xe14109402580be 0x75c31287b106be 0x6d401c402f883a) (w 0x46201cc0970136 0x841f94095819a 0x20e41ce83b90606 0xf84354807313de)) (q (w 0xe8c270842502be 0x25438482a10126 0x1ce10c86e08043 0xd140a280bd07e9) (w 0x20dc316808f05a6 0x25606180eb02be 0xb5417a837d1685 0x10a43848367000a))) (q (q (w 0xea2077c0210cbe 0xabc05e80ef087e 0x1d4c1a4814d028a 0x254214842b0eba) (w 0x20a432f815f0186 0x25601089ab07c2 0x9e42cb80c70abd 0x11541d48717055e)) (q (w 0x57c41a88cd087e 0xfec1f0870d1052 0x1c4c32f842b0852 0x26ac04a87090bb6) (w 0x197c3ae83470ea6 0x77419e40ef8042 0xa4c1be87110dc2 0xd9c3ae80ef05aa))))) (q (q (q (q (w 0x25400487090cbe 0x9d2077c0050042 0x9642fc81cf034a 0xf640f481d70526) (w 0xea411e811d09f2 0xfd406780f10dca 0xb54084c3e10772 0x1c2437b865f06ce)) (q (w 0x8404a80090076 0x3bc46c80ef000a 0x1c4998278812b 0x1ffa077c82902be) (w 0xabc0778009076a 0x1417a88dd0752 0x107c16882cf07c2 0x3be414865f0192))) (q (q (w 0xecc209856d10a5 0x112c2208715019e 0xcc45c81e5126a 0x42e3cc85bb089e) (w 0xe941fa80f10751 0x47637b865f126a 0x247c018822d042d 0x4dc08e84550e2e)) (q (w 0x57c13c8145055e 0x17c1f0870d0cbe 0x26ac41480050012 0x59c085841c82cf) (w 0xe2c1f0870d0dee 0xb4438480ef0faa 0x197c064841f077a 0xb3c16883991052)))) (q (q (q (w 0x861b38021012a 0xa5c15785c104f1 0x22f43ea871708aa 0x197c06486f702be) (w 0x2561f0870d1052 0x3be38685170205 0x9e40a6808f063d 0xea415780ef11a2)) (q (w 0xf8438980950102 0xe24002815f0e1a 0x20a43bb80c90706 0x26ac1bf875d0006) (w 0x24a047c0210cbe 0x23c1c382a1010a 0x22b44d540218042 0x1712047c15f0542))) (q (q (w 0x3ac4c340958042 0x61457440ef82be 0x12e458f85650dca 0x1c4437087130d16) (w 0x145c28f851108d2 0x23c0e287150e1e 0x57c456408f8042 0x42e0a080210207)) (q (w 0xca2043c0870e19 0x1c344db848709e6 0x152c38785190dc2 0x1a243b88a31010e) (w 0x23c38785370d22 0x59e08587150a96 0x1c5c0b3850d0e25 0xa342eb870c82cf))))))) (q (q (q (q (q (q (w 0x1c4424e8b230a86 0x152c18487f10cba 0x1c3c38b81670e2a 0x42c37b808f0e12) (w 0x153c2a685fc82cf 0x1b9411e818b0a86 0x220416a82d911ba 0x1a2c24e84e909d6)) (q (w 0x127418d84db08d2 0x6d6085870c8367 0x6d405a811f0dc9 0x1bdc00285190dc2) (w 0x59c2bc88290272 0x6cc388810b0e2a 0xc243f8865d0e2a 0x50437b87090e1e))) (q (q (w 0x293a0d9c713011e 0x14343888b23038e 0x1c2438783090cba 0xb34112809a836b) (w 0x1b844b983510586 0x2c8c26d81c709ca 0x57c388849d0636 0x26ac03487090dee)) (q (w 0x1d7446889391052 0x6d40d9841f0852 0x1c3c184865d02ce 0x8408588290dee) (w 0x1702047c141011e 0x20a449d88d10a22 0x57c060865f0856 0x236423e85768217)))) (q (q (q (w 0x10ac002810b01f2 0x3e60af80c10cbe 0x10ac11489f50f1d 0x205431684008217) (w 0x42c07580c30faa 0x10ac4d58829000a 0x2f4576410b8cbe 0x30c3ea83f505a6)) (q (w 0xb54406416781d6 0x6ce1fa83f713ee 0x9e4132891f058d 0x1a2c0d980ff0f76) (w 0x1c44018849d08d2 0x17c28b8a410136 0x24ec0b38009064e 0x26ac41480050216))) (q (q (w 0x3e432f842b0e1e 0x84047815f0182 0x106c0c689f2811f 0x7c41588689136e) (w 0x6e434a85370436 0x1b84044809b1096 0x10ac38a854b0a3a 0x1a428d80ef07f6)) (q (w 0x234416986f70e2e 0x3ec010800502be 0x113c04787d5000e 0x3be214862c8183) (w 0x22438b8501045d 0x133437287b7010e 0x140af84e50402 0xcd45324089855e))))) (q (q (q (q (w 0x107424686250c7e 0x1b843db837a81f3 0x2241a8831701f2 0x1c541fc870905aa) (w 0x2ec33082af0dee 0x10942158113017a 0x1a40b38145029a 0x57c07782d30182)) (q (w 0x1f5407580070042 0x26aa044c0c3011e 0x35c0758089021a 0x24b40ae408981d6) (w 0x13c403d85bb074a 0x1c3438a856f083a 0x139425884e28177 0x112c21983f1062e))) (q (q (w 0x18fc33883a50e22 0x14dc2788759037a 0xe4437284f9083a 0x1c4c19f8577096e) (w 0x1c341f080bb0a1e 0x113c17688d10e2e 0x25438486f71052 0x42205dc08f0006)) (q (w 0xabc16a814d0192 0x18fc1d2811d07e2 0x1bdc0af841d09e2 0x2402f803b0e12) (w 0x26ac41480050112 0x1c3419f83e10176 0xe0478003012a 0x47c04d82250dc1)))) (q (q (q (w 0x53422a8137018e 0xea4157800305b6 0x840af870d07c2 0x2402f81390dee) (w 0x26ac41480050112 0xe37280950176 0x3c41fa8afd0771 0x22404a882902be)) (q (w 0xec00187128077 0x15c2001c08f0a1e 0x57c16d814d026e 0x131a01dc9ab1052) (w 0x1c341be836f06da 0x13c418d87b90756 0x44c37080f90612 0xfe40a1851d05aa))) (q (q (w 0x113c0af8105020e 0x1c5c2a5851b0e12 0x1c54414842911a2 0xba04ac4250856) (w 0xf8416f856f0026 0xfe42dd82d50e1a 0x1b840a18101083a 0x25c0368083026e)) (q (w 0x146c38483b9012a 0x840af803b089e 0x10ac38a841f011e 0x14044800900be) (w 0xc21289ab1052 0x23443f487168027 0x1c42017c829089e 0x9427284fd100a)))))) (q (q (q (q (q (w 0x1ee4017835102c6 0x1bdc0af83090cba 0x1b844d5882900be 0x20c09b8709004b) (w 0xb4c010832700aa 0x10ac38a841f0852 0x26ac00280890012 0x4c1578003084a)) (q (w 0xee2728086805f 0x20a402f829506a1 0x147401240559356 0xec02a8943027e) (w 0xc4083891f0e2e 0xbc28d80970e12 0x1c5402f8013055e 0x20a44d5800905a6))) (q (q (w 0x109420f84290856 0x140af80890006 0xe0a0808f0042 0x4e06382b90285) (w 0x4bc0ea8ac30545 0x19c15e834f0012 0x140af818102fa 0x26ac414865f0006)) (q (w 0x2cac3a9809e8043 0x52415180f11232 0xc40af80030026 0xbe1168506804b) (w 0xd2c388803b0591 0x1d7438a802f0e26 0x60c018815f0856 0xabc4d5865f0042)))) (q (q (q (w 0x20a400182c10e2e 0x13941c784388077 0x152c1a587110592 0x1542b9871480ab) (w 0x197c018802f0e26 0x20a44d580210306 0x3c448c402f82be 0xb442b0802e80ab)) (q (w 0x32404c402f8e2e 0xb0432f89150ac2 0x113c1ef40839052 0xc40af80990222) (w 0x1c32043c9ab0cbe 0x1c52044c69508aa 0x32416980891082 0xec0178083010e))) (q (q (w 0x9415782c10e2e 0x4c0c180071356 0xc32f8829025e 0x1c3a003c02102be) (w 0x1b94259818f05da 0x197c0af830b00aa 0x1a7c38b40259356 0xb4c1a282db0582)) (q (w 0x28ec38980c9004a 0x25c10d822d06ce 0x14c3f386e10e22 0x1c0de81d903be) (w 0x4bc00981830062 0x20a432f800302be 0xbda003c0211356 0x4b400981830062))))) (q (q (q (q (w 0x140af80070012 0x26ac414865f0006 0x92406240078042 0x18b401882d30306) (w 0xc7c09680eb0186 0x17c03480090eba 0x20a44d58021000e 0xc002815f0cbe)) (q (w 0xc07d809c8007 0x1e0668002800b 0xc00281030d79 0x33c28e84588027) (w 0x46c2dd80d71266 0xe1c1c98709083a 0x1c36884250026 0x2a3c00180050d7a))) (q (q (w 0x1e00180050d7a 0x1af400383eb0125 0xe0af8003000a 0xe2002c52d0125) (w 0x23dc2784007803e 0x13d41ae401383f6 0x7e29b864909ba 0x3e00780110909)) (q (w 0x8602180450a11 0x1b82012c1a91321 0xf841eb402f83a6 0x114c17d81fe8063) (w 0x7ec03e803d0022 0xf9c20e863307ca 0x107427f86330e36 0x1c7419b87328073)))) (q (q (q (w 0x442d540398072 0x56402281528077 0xdb447883a700ee 0x1de4317862311be) (w 0x11e422981ff01c6 0xb7427f81d708d2 0x14e067819c807b 0x156072803d0dcd)) (q (w 0x1a638e81bb0e7d 0x1a2041c37703fd 0x8aa01cc03900aa 0x189438986a9006a) (w 0x142c1098185083a 0xd60eb87b10dc2 0x126a02ac0e510fd 0x96c1fd814f072a))) (q (q (w 0x1074319815f129e 0x2adc3844087875e 0x12241aa844a8113 0x14e02981fa811f) (w 0x1ef418d81970b4d 0x10742dd808d0dde 0x25e2968380812b 0x14e1d680530dc1)) (q (w 0x7e00f8413060d 0x59c1dc83cf04f1 0x26e0b783f505da 0x276238817312dd) (w 0xbb40fa89690135 0x1c2c386852d084a 0x39400f82af0d7a 0x33c37283a91252))))))))) (q (q (q (q (q (q (q (q (w 0x137402983230ef2 0x1bdc1f0870903ae 0x1144024401f8a36 0xc385836f02a2) (w 0xdcc126804880a7 0x1754327816d093e 0x24dc07180010b5e 0x14c1d7831d00fe)) (q (w 0x18fc0eb8779049e 0x189431980030e16 0x18cc0d78b43083a 0x4cc26a841d0062) (w 0x1bdc1f084a50e12 0x4e4001870b075e 0x1c4c28d801f0232 0x268a000c7150a1e))) (q (q (w 0x16ec0ad83b1019a 0x25bc150401f883a 0x1b8204dc15f010a 0x3d405a409f8efa) (w 0x136c0cb81c28177 0x1374267800d0a12 0x2f626d888d0676 0x12d2060c2810dc1)) (q (w 0x31607a88151106 0xe8442e840f09ed 0x1862064c36f0376 0x29441de841311c6) (w 0xd9c3bb81ff035a 0x13a421940d786a6 0xd5c14440eb8256 0x11c14881e903f6)))) (q (q (q (w 0x1a2c09884db091e 0x342077c25908d2 0x7a40fd817b01a6 0x123c07780470522) (w 0x11a4345813109b6 0x10b4384404784b2 0x39a068c2330a22 0x34405e84d90a22)) (q (w 0x107431f85230dee 0x411983090cba 0x2c4205ec50d0e22 0xf840ac85170a32) (w 0x1b92068c41d0b76 0x21741ae86e10176 0x192438489b7050e 0x104c0b540bb8a6e))) (q (q (w 0x72c2d383390b56 0x45c0cb888d038e 0x107431f85370c92 0xd9c06b860681a7) (w 0x34c18b83650a3e 0x3ac37b80bb06a6 0x19c4184865d0e22 0x12ac00b82d50a6e)) (q (w 0x1a2c38784b90466 0x1e9a05dc06d08d2 0x10412082391316 0xd4c38781170486) (w 0x1c4c05d840281a7 0x5640fd84690d16 0x10742dd823307c2 0x123c10d80c08177))))) (q (q (q (q (w 0x252060c82113ce 0x14b41e080c50702 0x97c16c89e10dc2 0x1c244db82870646) (w 0xc2432e80eb0c7e 0x12ac00b85370ce2 0x11a4345870f0972 0x33c20e85bb02b2)) (q (w 0x8cc38883e103f6 0x34c0e387a6802f 0x304275801706a6 0x16ec1f0815900da) (w 0x12e42558185083a 0x197411984690d16 0x1c3c29b86710612 0x2ec38687110dee))) (q (q (w 0x1a2c06882330806 0x1c5c05e871308d2 0x237200bc0010e2a 0x69437284ad05aa) (w 0x29c435e817b050a 0x104c20b870b0c22 0x108420d83fb080a 0x118c22f82b30d1a)) (q (w 0x1bdc0dc84390aa6 0x14dc34886890a96 0x1a5204ac4690d16 0x2ee091828f0156) (w 0x103420d845f0d19 0x2ec0fd80cf1552 0x25405a84ed0016 0x8c434486490e1e)))) (q (q (q (w 0x8e429b86910a96 0x1b8204ac3a50dee 0x334354851314da 0xa641ee86d10e16) (w 0x16f431f87110dee 0x15a404a870d03ae 0x1a2c34482ef0e22 0x8cc250870f08d2)) (q (w 0x1a442a580d100ba 0x1bdc38a80170a6e 0x256000841d0b76 0x9c451884e7008d) (w 0x8cc38880950e26 0xc24344865d01a2 0x438786f70a6e 0x1c5400b854b0af2))) (q (q (w 0x11e1ad83a0802f 0xfec009409586de 0x23a05ac4550922 0x1c24267841d0c7e) (w 0x21fc07183048177 0x16ec23f82dd049e 0x107431f86330c4a 0x119c1658644817b)) (q (w 0x31605e870a8183 0x9c07e40d18006 0x39456c40d38e1a 0x34438480d30dca) (w 0x1014000870f08d2 0xc38587150e1a 0x31438a40d1802e 0xc062c7090e1e)))))) (q (q (q (q (q (w 0x26a000c001002e 0x4643858031089e 0x5c001800101a2 0x5e2ab82d28003) (w 0x1002068c07b152d 0xfd420c88bd05f2 0xf62e6803c81af 0x1074312825700f9)) (q (w 0x3be3c5871081d7 0x1d0a078c5af0c09 0xcc415b40f5816a 0x97430086850786) (w 0x7a40e58543150e 0x133411e84f9093a 0x36c20e84690fca 0x1f4207cc1fb01c2))) (q (q (w 0x3840c9807d0022 0x15ca07dc4690d16 0x104c04140fd944e 0x3fe1e084528107) (w 0x38406d861b05c9 0x8dc3f7410181ca 0x9d403c8103847e 0x41623485b700fa)) (q (w 0x10c0f385af03a1 0x3840aa84df0986 0x1144d8404381b6 0x17fa022c07702b2) (w 0x111414d40778476 0x75c2de82390ab6 0x1de03b89e6820f 0x426195860d05d1)))) (q (q (q (w 0x1b82085c6130de9 0x81c0f0410d83b6 0x46610385208223 0x262208ec2070341) (w 0x2924370411f840e 0x8e10380228257 0x1a1a096c20710bd 0x81c44e4137840e)) (q (w 0x5060cd86e0827f 0x2420a1c2070b19 0x7f43704091840e 0x5364dd86e0828b) (w 0x1b8201ac2070069 0xc385414f9566 0x5e00b857282a3 0x57c15381ed0929))) (q (q (w 0x15cc2aa89f482ab 0x23fc00b415b8aee 0x56c38540179276 0xe8413a83fb01be) (w 0xcfc11e818f0376 0x1c3c38687130e12 0x17e429b86490dee 0x1f9420e862503ae)) (q (w 0x4197851708d2 0x1c244db8b5081bf 0x1894387870d0e26 0x37c0a8832f083a) (w 0x225c0b040df8a2e 0x55421b88270542 0x9d404b86a882b7 0x1c3c389818f01b2))))) (q (q (q (q (w 0x1bdc11e81d70bf2 0x25ea04bc32f01be 0xe9425684c5096e 0x33c1fb83f505aa) (w 0x1a2c0eb85f904ea 0x10ac35e40d988d2 0x137413580d501b2 0x1de411e82770e16)) (q (w 0x295c387800103ae 0x1bdc0eb85f90e1e 0x49c18940d9865e 0x25c37b871702a2) (w 0x5cc0b4409781b2 0x57c235809a81b3 0x39403d806a8137 0x544386871316a2))) (q (q (w 0x25a035c41d0c4a 0x115405d40978a1a 0x2ee38683e10e2e 0x25a06fc7a30925) (w 0x115401840978a2a 0xf8407c41278e1a 0x25c387870d0e22 0x1bdc05d86f70af2)) (q (w 0x127457f40bb826a 0x544388870f0dee 0x25c23487e50176 0x1c7c064873c8177) (w 0x192439a87450e8e 0x1cfa064c5370ce2 0x21c438540f9871a 0x42a187310a92)))) (q (q (q (w 0x1f9438787110466 0x8f405d809708d2 0xb9c38840bb8dee 0x1c3c38b87130e12) (w 0x6c429489e682bb 0x1c4c38882330ad6 0x1ec437b82690e1e 0x1974234868b03ae)) (q (w 0x2d0c05d80970612 0xfec16a83f68177 0x1bdc11e853882c7 0x25c05d81d70b7a) (w 0x59e21b84988177 0x2ea032c0650e19 0x63c03b416b949e 0x1c443878233038e))) (q (q (w 0x11a4184865d0d16 0x2ee28780ba80ef 0x1dc257857d13cd 0x1974388805d0466) (w 0x5ac37b823d0612 0x1c2a03bc0bb012e 0x1c5c1f080b50a62 0x8cc42b40978dee)) (q (w 0x1c3205dc7110e2e 0xd0406f4097812e 0x58206fc4231276 0x57c3d082a1013a) (w 0x5ae03b86e4813b 0x11ec3548ab90da1 0x1a442de80710d32 0x14dc0eb84cf0612))))))) (q (q (q (q (q (q (w 0x1bdc09a80010e2e 0xadc03c80f082db 0x133c19084eb0482 0x14d429981070162) (w 0x8cc1f08509091e 0x1c3c38883c70e1a 0x4d428b86f70e26 0x5ea04bc0970af2)) (q (w 0x1fcc1078a69043e 0x146c04b40b19316 0x13ac06e80b0812f 0x1c2c0fd81070f62) (w 0xf8419081d7091e 0x25c08b870f01be 0xf1c38886f70002 0x37628d81350a2e))) (q (q (w 0x1c4c06e816d012d 0x17640c48214812f 0xadc058860300ea 0x14cc29a82410472) (w 0x15e40eb87b107c2 0x4d40e3848f09d6 0x5ac00e81390e1e 0x1c4c28b86f70e22)) (q (w 0x542058c51b012e 0x25c0588717024e 0x40b5801d0136 0x1c2a00ec511012e) (w 0x33c1fd82d507ee 0x8c0dd837d01d6 0x8e00e89b70e12 0xcbc389870d067e)))) (q (q (q (w 0xeec3ed4097803a 0x7ec067857304fa 0x1a2c1fd800107c2 0x7fc5a1870f08d2) (w 0x8c00e833f0e22 0x5ac389870d067e 0x15da011c01d012e 0x5ac211814f09a2)) (q (w 0x15da04bc0230002 0x1b3c06683c913ea 0x3cc00e80230846 0x75c3bc8097019e) (w 0x1af204bc00102d6 0xc4423844f151e 0x1de4385802307c2 0x74191809703ae))) (q (q (w 0x26dc59286d08063 0x1bda04bc01d0dee 0x10742dd801d0112 0xd2018cb430062) (w 0x1c244db809701b2 0x420e85bb0046 0x13fa011c01d0062 0x12dc06787db0a76)) (q (w 0x12a413f827b048e 0x1c44242849d030a 0x194c38482dd065e 0x740a8870f08f2) (w 0x1dc01186e50002 0x1b941e6811e8063 0x18cc00e870900ee 0x2260a8870f083a))))) (q (q (q (q (w 0xb43ec8aef0631 0x1dc372815f01da 0x3a409b8876805b 0x20a40168089048e) (w 0x8c03b86e50cbe 0xf54542402d8062 0x58421b8a7b151e 0x57c016803182d2)) (q (w 0xb4a016c0230002 0x10dc4f7830d1072 0x26ac04982a108de 0x8c000815f003a) (w 0x2245a1802c8113 0x22428a802c812f 0x17c16285328137 0x91c0638009046a))) (q (q (w 0x6144ce89f904f6 0x26c38881c716aa 0x224016815f033e 0x1b9432f86f71052) (w 0x11e43d2809700ee 0x2240188023003a 0x8e011800102be 0xd3413f402d949e)) (q (w 0x2bcc048827e8063 0x3fc47840898856 0x219c1b685cd0c2a 0x48c044870b134a) (w 0x33c3bc86230c66 0x11e420e83ad07a6 0x1c3c011865103ae 0x1c24372870d136e)))) (q (q (q (w 0x22600e80770dee 0x138400e89b702c9 0x8c000802d0112 0x7438480f70113) (w 0x108c09480228123 0x7448085ec812f 0x1b9a04dc4230046 0x7403b86e3156e)) (q (w 0xdf41b3809a80ef 0x10742dd8077012e 0x7c06783f705aa 0x244211802d003a) (w 0x7420a40018002 0xb4044841d0b76 0x8a000c0010e16 0x12a2000c0010a1e))) (q (q (w 0x12744f3821b11de 0x1bdc011871101de 0xb744d283670a1a 0x197420e86250e1e) (w 0x1ec423c86530612 0x1c2403f815103ae 0x7401680230002 0x59a000c0230a1e)) (q (w 0xa2c000401d82ea 0xd6408a8460803f 0x1b44201885d0742 0x1c3411981170e12) (w 0x192438a86e50e26 0x194c0eb87790a6e 0x179c0e6402388f2 0xe6c219846103de)))))) (q (q (q (q (q (w 0x11404184b90742 0x1c2419f80230da2 0x1c54389870d0e1e 0x1de429b86710c92) (w 0x20a423c862303ae 0x9140004023803e 0x1de15d8000805b 0x2044c10d0001)) (q (w 0x4bc0004091853e 0x26e1528000812f 0x2058c2a90001 0xb0400040dd8556) (w 0x3b6156800081d3 0x2017c02f0001 0xafc00040ef8496 0x3ce3f1800081e3))) (q (q (w 0x26e207bc9750001 0xa8c00040ff803e 0x4365128000820f 0x178205bc0b70001) (w 0x28fc0004115803e 0x47e0958000822f 0x2091cb4b0001 0x1f840004127940a)) (q (w 0x4ae0a080008253 0x2097c1430001 0xa400040998132 0x6e00d80008053) (w 0x20a0c8e50001 0x12c000406380c6 0x50e1a180008097 0x20a7c01f0be5)))) (q (q (q (w 0x25ac0004145828a 0x5360a6800082cb 0x20b3cb450001 0x16c000404f809e) (w 0x5a60b8800080b7 0x20b5c01f03d5 0x2434000416d8f2e 0x7e00f80428003)) (q (w 0x13ac0f3833f085d 0x151a021c5370ce2 0x36c05280a702ee 0x10e02180fe814b) (w 0xa2053c1950051 0x81439140ff954a 0xcb437484050e82 0x259c2a041718e16))) (q (q (w 0x1d020bac1770dea 0x39c0644189953a 0x25f436f418d8af2 0x1fdc0de8a728327) (w 0x66e09a832f08f2 0x3a441480230191 0x4d4197819b0162 0xebc0b840238af2)) (q (w 0x11e43fb815c82e3 0x57609a815c833b 0x8c19784790fee 0x10406d85aa8047) (w 0x2bc4bb844b03f6 0x2c5436880fb0f26 0x75c3bc86e50e1e 0x107431f85370c92))))) (q (q (q (q (w 0xe82057c57901d2 0x192407480af162a 0x42a057c7130a6e 0x2c8c39040fb93fa) (w 0x6340ce410b8e7e 0x11e43fb81bd0112 0x64c04d4089826a 0x18c05780f781ee)) (q (w 0x114052816a80c7 0x1c8c0c481fb01c2 0x324031874b0de6 0x75c3bc81130af2) (w 0x11e43fb841d0c4a 0xcbc04484690fca 0xcbc0ce8023026a 0x18cc0b84023826a))) (q (q (w 0x8c0018151083a 0x1422011c70d026a 0x1b4c24e816d07a2 0x18e23487e50e3e) (w 0x11e1b780470375 0x14dc32481d70ef2 0x18a044c41d0c4a 0x3a4058871d037a)) (q (w 0x34437840638da6 0x22407c874502d6 0x484092811b00c6 0x1fdc0eb8779065e) (w 0x5b436940af88f2 0x4c1fa8457017e 0x33c35f842b080e 0x4e0eb877902ae)))) (q (q (q (w 0x6ec22883fb01ad 0x18fc2b18013011e 0x33c0ac83db083a 0x13240eb877902ae) (w 0x35405c86e6811f 0x3e40b587448173 0x2e4009808f011a 0x55c0ac80a5001a)) (q (w 0x75c3bc832f015e 0x11a43f284790fee 0x1cfc02a86f0801b 0xefc08d8063012a) (w 0x18fc006870b0072 0x1de432486250c66 0xcbc0eb8537083a 0x1faa006c023026a))) (q (q (w 0x1afa009c3f5117a 0x1b9421581ff00de 0x1c2c05c801307f6 0x44c0ab83bf019e) (w 0x107431f81d70ef2 0x8c0068135065e 0x40432c81a6801b 0x65c0b54013950e)) (q (w 0x127402280d10047 0x1d0c3a487250d92 0x75c3bc832f0e9a 0x11e43fb841d0c4a) (w 0x15659a853e8073 0x1541b7810b0e89 0x45425e804c80c7 0x12740f4825d0aa2)))))))) (q (q (q (q (q (q (w 0x2cd438f80370916 0xcbc04483750e3a 0x11e432985370d22 0x13609284550c26) (w 0x1c843a280d102d5 0x484092804d01f2 0x1de419783db016a 0x1be23c87f703ae)) (q (w 0x111c1f483550075 0x39449f8121024a 0x1bc38583bf075e 0x11541b8830100c6) (w 0x1fdc01c80b30c26 0x1de432486330c7e 0x14dc20e847901f6 0x3409a832f03ae))) (q (q (w 0x1c3c03587a6801b 0x5aa006c00d0dca 0x23406881970cc6 0x1fdc09a871b149a) (w 0x1cd40eb84790ef2 0xe600686eb065e 0x116c180836b073d 0xb7429384ff02a6)) (q (w 0x1cd409a871b149a 0xe40a880e5065e 0x3437587370e66 0xe6468814a801b) (w 0x8a006ca4f0019 0x1d0c3a486c9093a 0x1de404684790fee 0x65c021403b83ae)))) (q (q (q (w 0x1c2418d8b23008a 0x107431281d70ef2 0x2c38984790fee 0x101408440438102) (w 0x1a418d83a106de 0x192404180430e3a 0x14dc389841d0c4a 0xc6c02280228087)) (q (w 0x1de402187230312 0x1fdc20e862503ae 0x204005871308f2 0x8e2bc80c90017) (w 0x10e38f8b050741 0x14dc32480230016 0x7cc38a400b8e26 0x544388870f0e12))) (q (q (w 0x11e432987130016 0x4d4197800d149e 0x1ec170848c8017 0x5440cb808d02d6) (w 0x198c526871b017a 0x2c39987350e72 0x75c23c87790fee 0x372005c32f026a)) (q (w 0x8e0de82af0226 0xbe017804f0299 0x6c0fd811301d9 0x27c25a401b819e) (w 0x47a022c02f0036 0x114027c18301e2 0x2382022c0a71212 0xb7443f803d049e))))) (q (q (q (q (w 0x1c7c395836f09ea 0x19240eb87790e7a 0x107431f86330c4a 0x44c099403d8a6e) (w 0xbc00d812b024e 0x242419780a7009e 0x19dc026401b808a 0x1c9459a8055016a)) (q (w 0xbe29b867107b6 0x204414982e10075 0x1fdc24e802f06de 0x14dc324804308f2) (w 0x1c7404480f4805f 0x8c3e1402f805e 0xc9402a8235006e 0x169a011c7190caa))) (q (q (w 0x271c19581970022 0xc6c149808d0742 0x1f94011836f0376 0x192434886250c7e) (w 0x11a4017803d0ef2 0x6c0eb8537083a 0x2c19781350e26 0xd840b5400b801a)) (q (w 0x2a006c31b093a 0xc6c22d400b949e 0x1c3c38482dd075e 0x3200dc1510e22) (w 0x18943fb8023811a 0x10740cb84790b76 0x1ccc39a8a4d0e36 0xcbc09a801b0016)))) (q (q (q (w 0x1c3c01187108017 0x66c0a080a10e12 0x1fdc20e86250b76 0x6e09a832f08f2) (w 0x1c44384803f0019 0x10743128a730e1e 0x29419784790fee 0x10742dd81fb02b2)) (q (w 0x44c19784690fca 0xa82006c1350036 0x2c8c1b1401b810a 0x554527871100aa) (w 0x2c0728ad907f6 0x11a400686e502a2 0xcbc09a84790fee 0x3a400281428047))) (q (q (w 0x2c0a28a4f01ee 0x8c0de832f001a 0x293c09a832f033a 0x361f18182800b) (w 0x8e00180cf0cf5 0x12d459582f100e5 0x43402b81950046 0x2c4076823501de)) (q (w 0x1f9400585790096 0x4d4002819b08d2 0xcbc09a819d065e 0x24440e4023949e) (w 0x1dc006402d805a 0x66c011802d0136 0x2c002804b065e 0x44c3c381fa801b)))))) (q (q (q (q (w 0x572016c0050046 0xcbc23c87f7001a 0x4d4099400d949e 0x44c197802d0006) (w 0x12c07f40238046 0x29c0058023021a 0x165278005001a 0x12005ca0b0e21)) (q (w 0xb5c38440059686 0x562006c7170e22 0x26da00fc07d003e 0x1c3c372801f0a2e) (w 0x8e20e85bb09aa 0x7dc388402d800a 0xbe38787150dca 0xb438984790ca6))) (q (q (w 0x145c1434037800a 0x1c54017818f0fa2 0x1c4c23c86530e1e 0x1401b80030dca) (w 0x1c2c21583f6805f 0x33c06a80e50d7a 0x12f416a83cb020a 0xb4388856b036e)) (q (w 0xbc38786e5031e 0x1423c86530af2 0xb9c080402f8e26 0x12ec25e81c9020a) (w 0x15ac0c78a7f090a 0x194c38787170e22 0x1974372803788f2 0xbc38980230612)))) (q (q (w 0x29a410e4023800a 0x1e9426f84b3004a 0x3b2012c18f08f2 0x8fc11b8025037a) (w 0x63c5308275046a 0x39423485b70e1e 0x1c4c00286e502a2 0x9d41718102804b)) (q (w 0x63c53f8485097a 0x1c3c38b87110ad6 0x1b940a8800501ca 0x11a42db84790ca6) (w 0x5f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139104597278901),(1,1761313),(2,46),(3,4361238062471655263555288283840646),(5,13356577745122257289258),(6,138554170261591),(7,58830784421895),(9,59485386977857125768589656700469043210),(11,1139547609352495308),(12,139104395567159),(13,1013423726149107745),(14,1121520016233275537),(15,86442107276090613759737870),(16,58830448975883),(17,131956831862816),(18,1080990366621188129),(19,13893034119),(20,16711606438),(21,16174415905),(22,129208052793376),(23,9298212981918470643745),(24,100616454275086),(25,1139543211910078497),(26,1080943080708104206),(27,7342856269032351294574425517973536),(28,76471937635017831065223308),(35,871610743514892105316443619355),(36,100948516049636716015927310),(37,139103321907373),(40,111230030490288337657126959),(41,846851936346538990521895100434),(44,58830852251686),(45,1139534411521564825),(46,128658296438834),(50,113647291730119498471891031),(59,16980091061),(62,2147663886),(67,1013424271206694945),(73,10470162465),(75,10537361547),(76,1008927272743297057),(78,139103322103841),(82,13651644583313924087827),(85,28110587807869520008265734),(88,12617859226),(91,12617703571),(93,13356577745130109149258),(94,66527366406223),(95,116010692018355),(96,37480242601796606584487964),(98,136354878636238),(102,123709487816849),(105,1117019166459158711),(108,136904298438801),(110,103366039781530),(111,1139547610023649487),(115,1630429522770616362),(116,16980091037),(117,4169401057656271273998),(120,16980091053),(121,12282175635),(124,1080992568865325155),(126,1135044009792266420),(128,2878016373708214689802),(130,264935792871278699685022531606),(131,6936795525814429106322),(134,100617327837352),(136,1053936882281431087),(139,127005875339414),(140,1080992568866095151),(142,1035920284480225327),(145,14429905043),(147,1139511322314227851),(148,12282151059),(150,1035925232282550319),(151,1053945678844493871),(152,1612345298024603689),(155,126455045496879),(158,544997684231667760),(159,8633846428353745231919),(167,1992482575180009390086),(168,704545),(173,139104932864033),(176,10470228001),(177,118207567044679),(178,12148097178),(179,100617327558790),(180,139100503122067),(186,916151800548456154392152391734),(187,1053968768856514614),(189,222104838832168),(191,9298280541413661024423),(196,1117021365884354659),(197,13208413748962376736809),(204,136904701305001),(215,1540297598853333017),(219,128658296061990),(221,508960090113040416),(235,432),(241,15053083657681976754216),(246,139103053250593),(253,2147696662),(257,1121528263040491673),(267,8264934056631018258465),(272,1504311684130005039),(273,4132304886632550826000),(281,15705358435),(295,12766687287315572318227),(301,47834259308566),(304,136355616063566),(305,139102986346675),(312,1135043461647253564),(334,463901001410535466),(346,9335137989766931775669),(363,68726658097231),(367,1288072927291588630),(373,124829560836968210466340881),(375,113652235457531251960594505),(388,416),(392,132506587021390),(398,190221015179275),(403,8265073670418691309601),(415,131955220553809),(427,2029376059480614297610),(446,43985767284783),(459,3210111815179927961614),(470,43433863675930),(475,1396146123604934675),(485,37480648475195075696345126),(488,1666430274995052571),(494,68727597711447),(502,68727262289997),(520,1693419988130136120),(526,428),(540,1711436585663037500),(564,420),(566,5906292758),(572,424),(575,56630755123279),(578,58830784872486),(583,59380809392170),(592,7785431122),(609,463901001410535438),(623,463901001343385614),(632,6174687258),(637,1139543212648267957),(642,2147721230),(644,58830449360938),(645,131951059410991),(661,1745010702),(662,139103321661585),(667,413),(684,9335174029561348718773),(690,13208413754460539248678),(693,13208922725544895512623),(701,1013428677307007133),(727,222652312666118),(728,224851335921670),(731,3449143),(733,3514655),(767,13208332681418425950255),(779,1824024375511933004),(786,3514703),(793,3514711),(799,3514715),(808,43433863675926),(809,3481959),(814,3416427),(815,15033630753),(837,3449191),(842,68727597662268),(879,9335151511563211866284),(956,3547423),(969,12684591131),(978,3481903),(980,1914056233065988110),(984,3547439),(985,118207567044691),(993,190221686333466),(1010,3449203),(1014,1918659564040838266886),(1015,32340684347767820887670790),(1019,3481963),(1044,15033663521),(1053,123709823721632),(1077,26297235985448724523532298),(1087,1540287703248658454),(1088,13208413754460270772294),(1090,136904701575337),(1098,4612167947020373565454),(1122,190223900885021),(1131,14020088512500718198876),(1175,12766687180663011598369),(1181,136903627759817),(1183,1288077325875019790),(1203,1116992771535577142),(1207,1013430876330262673),(1234,12322888959833724805134),(1236,1540279456911474743),(1237,15033565217),(1243,13824811023),(1251,1504261104783187982),(1257,1121530463741853863),(1272,190221350682650),(1281,927841582420713487),(1328,1396163716999208998),(1342,157240632467481),(1347,213858702778378),(1356,891425031574052344718489354278),(1365,936862535235256395),(1370,1010267275345448851108805279782),(1386,10551929466763308433433),(1388,231453103939606),(1423,13208350699117684908079),(1452,188030850367510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500068 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1434011c0250045 0x8dc2a7805c804b 0x41405280e10fde 0x63c26084850796) (w 0x1c5437287110ad6 0x1f9423c86530e1e 0x15e4012803b88d2 0x2a1c32c403d800a)) (q (w 0x68c08281c91532 0x642ff81830796 0x1b943888233031e 0x194c2bc85230e1e) (w 0xf42b1850d08f2 0x7a00cc023000a 0x9ba00fc41d0b76 0x5ea01ec2370506))) (q (q (w 0x70424e85af0316 0x7c05280e10392 0x11e4329807d09be 0x16dc0c7803d0fca) (w 0x16c455a403d88d2 0x29407081ab0392 0x1f9403e84c309be 0x194c0c784ab08d2)) (q (w 0x14444db403f88f2 0x98201ec03d0087 0x6243a3803f00fe 0x143878523007a) (w 0x13bc02087ec807b 0x137c2478509001e 0x10e419d80aa801f 0x2b40a782550d2a)))) (q (q (q (w 0x64400a84848083 0x1f40ac80210082 0x150c348841d0b76 0x194c17784690fca) (w 0x10629b868908f2 0x1bbc02085111405 0x1bd40bb86f312ce 0x1f9401e86ed02ea)) (q (w 0x8c002802508d2 0x1fc18840458032 0x7c24e803e809b 0x3e3f7800e803f) (w 0x9d405482530262 0xbfc00981fb04e6 0x1c9424e8b1f090a 0x1fc03a85110e3e))) (q (q (w 0x148c0c7801f00f2 0x16dc23c86530ac6 0xfd2009c00508d2 0x1c2c362842b01fa) (w 0x1f449f80cf01aa 0x134009841d0b76 0x6401280050026 0x78a009c023008a)) (q (w 0x5417f81ab0b62 0x5624280590426 0x88a009c0130dc9 0x130c26f81a903ce) (w 0x66291802b0116 0x9cc13a82370086 0x54437280e5031e 0x1c3c00284690b6e))))) (q (q (q (q (w 0x592009c0130046 0xbfc0804025837a 0x1dc2ac803a8057 0x1fdc01b403b8af2) (w 0xde01d871308f2 0xb541b38aab0a11 0x1594440813d041a 0xee03684790ca6)) (q (w 0x1401680370dc9 0x1ea423c40378026 0x1162868036807f 0xa72026c0db076d) (w 0x61c1ab4025804a 0x84c03e81c10392 0xfe23c87a5007e 0x158c2918043003d))) (q (q (w 0x1c3c0228037007a 0x1c3a00fc6e5000a 0x4c3728005004a 0x64008800e804b) (w 0x8cc0db87110e2e 0x63c530804d0352 0x11a42db81510e1e 0x944012850d000a)) (q (w 0x3e00f86e50026 0x46019847103d9 0x99c41d80990221 0x98c00082b501ba) (w 0x3c03b801109f6 0x57c0098181000a 0x402000c023003e 0x3e58f84850976)))) (q (q (q (w 0x3e42ff802b0955 0x460c784790ca6 0x1c7c58f802b0909 0x661e584848027) (w 0x3a009c18f0025 0x14440088711031e 0x56403a870f0026 0x1de408981fb075a)) (q (w 0x14234868b03ae 0x3e372802d0002 0x4600289b70a36 0x4e29680470e19) (w 0x14dc32486bd0e26 0x56406a841d0c4a 0x140eb850b0ef2 0x1ec4109870900fa))) (q (q (w 0x37200fc00503ae 0x221405f818301e2 0x1042011c42b07ea 0x1c542a785450f66) (w 0xfc0de82510046 0x33c29b86890422 0x1de40ac81130f62 0x1f94072870b03ae)) (q (w 0x1f406a86bd08d2 0x8c009850a8047 0x192438486bd0e26 0x35420e86250a6e) (w 0x75c3bc8159000a 0x1f400f826d04d6 0x4428787110a36 0x8841fb4011801e)))))) (q (q (q (q (q (w 0x145400886e48027 0x14540074011801e 0x1af42158012803f 0x1420e86250e22) (w 0x10742dd893f0e16 0x7c03e80cf01aa 0x4e00289b70e12 0x31c061813f020d)) (q (w 0x1b440b781470292 0x235c157844f0276 0x1c4c35e805104e2 0x1c5c08987150e22) (w 0x35429b86910ce2 0x10742dd815900fa 0x4c4db8709000a 0x143c00f80050022))) (q (q (w 0x1b94007851b001e 0xdf40678162801f 0x1c341b786510376 0x4600287130e12) (w 0xd428280cd0da1 0x440028709136e 0x1c34075870a8023 0x143898709136e)) (q (w 0xd9c00e40138022 0xd456a89a50d7a 0x1c3c38489b70e16 0x1420e86250b76) (w 0x31400985150022 0x60a008c5150022 0x12c086812f00ee 0x36444a86d0803b)))) (q (q (q (w 0x7e388800500fe 0x1aa4338837305d5 0x1c5c211801f00a2 0x1c440028199003a) (w 0x7c006870a803f 0x440098199003a 0x4643848005001e 0x45a00ec011000a)) (q (w 0x194406780130096 0x7e002800f0e12 0x5cc0a48067022d 0xabc227813b0da2) (w 0x7c38b827111ae 0x14dc06781130d22 0x1c5432883ad006a 0x1438489b70e22))) (q (q (w 0x3c00e80130022 0x4600880050232 0x1c4a009c0410941 0x1dc2ac40118022) (w 0x7e2878010803b 0x8400a81850051 0x19441d687b10146 0x1c44387823303ae)) (q (w 0x148c2b18709136e 0x14008800f0a1a 0x1e4c0584015803e 0x44c32e80e7037a) (w 0x143438883ad0612 0x4a010c709000a 0x152c28687110466 0x26dc38787150042))))) (q (q (q (q (w 0x14008800f04d2 0x62008c015003e 0x42009c2090416 0x1e4c36f40158a2e) (w 0x49c02e817d0a92 0x4a413e8009046a 0x1f40ac80cf0226 0x15e420e85bb004e)) (q (w 0xe200cc51b0a22 0x1c0bc80e9012e 0x2406583b900c2 0x48c49d82d106fe) (w 0x14440138203002e 0xa2003c011001e 0xebc2a0854913a6 0x11a43f280070e16))) (q (q (w 0x146c1198511003a 0x6403886a900da 0x3c0028011002a 0x1c2c53e86bc800f) (w 0x1c06f852d01b2 0x1400c80710d52 0x3c20e85bb002a 0xf4413e40078022)) (q (w 0x16ec03e8159019e 0x5623487e5083a 0x47200bc51b0021 0x9c002802902fe) (w 0x4400380170a22 0x4c01d4007801e 0x15940c285790062 0x1a2c38987110e2a)))) (q (q (q (w 0x83400a401388d2 0x159400980bb0016 0x1c4438787130466 0x1974234868b0e2a) (w 0x5c28b80050612 0x1e0078011000e 0x59c00480b704f9 0x4428880068017)) (q (w 0x96c1b5886a800f 0xebc1278125072e 0x1c4c56c82df07fe 0x39438489b70e2a) (w 0x107431f86330b76 0x121c4e3400f88d2 0x1c445ac815b0e1a 0xc0068709136e))) (q (q (w 0x189437280e502a2 0x54428a841d0c66 0x1b940078005000e 0x143c002800702a2) (w 0x3944db852a8007 0x1400381510dca 0xe00180010226 0x14c02483fd125d)) (q (w 0x1c4c3848151067e 0x14b44628716801f 0x460b080930da2 0x5440ad85150019) (w 0x185c071846c801b 0x127c1f6864f0b5e 0x1c5c16b854b07ba 0x1c540d786bd00b6))))))) (q (q (q (q (w 0x3c3868011001a 0x1c4c1d7824f063a 0x12940af8709136e 0x18fc31986250b76) (w 0x1c0a88005083a 0x4dc087400d8a1e 0x1c5406783fb0052 0x197c05e887f08fe)) (q (w 0x18cc0af870f0e12 0xd9c0438151083a 0x1c3c38482dd06fa 0x5440028003001a) (w 0x3628d8003800e 0xebc08d845d09e1 0x2740a887170da2 0x302007c0070006))) (q (q (w 0xbf424183c50666 0x44c12d87c313e2 0x1b9400080e51352 0x3420e863f0c66) (w 0x60038151075e 0x4b4193805f042d 0x5a40058011826e 0x3a400080270052)) (q (w 0x3400180050af2 0x1c41481391356 0xc28b802e8017 0x2c0038713001a) (w 0x3cc00880088017 0x1400580270052 0x20a44d5800d0006 0x2002c0070cbe)))) (q (q (w 0x34001857901a6 0x1c00288290272 0x1c5c2a580648003 0x1c4c00287150002) (w 0x3429b86890e1e 0x25ba000c00702a2 0x15ec1fd892f089e 0x107431f863302be)) (q (w 0x4007801b02a2 0xa000c0070006 0x10a22 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500068 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1120 82),Z2227,Z3598⟩,⟨Z323,(R (R Z1393 u95 95) u123 123),Z2446,Z3840⟩,⟨Z595,(R u34 Z1810 34),Z2793,Z4060⟩,⟨(R u82 Z910 82),Z2042,(R Z3198 u61 61),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1192,Z2254,Z3683⟩,⟨Z406,Z1490,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3885⟩,⟨(R u45 (R u15 Z631 15) 45),(R u45 Z1872 45),(R u119 Z2855 119),Z4110⟩,⟨(R Z966 u81 81),Z2062,(R u63 Z3269 63),(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R u57 Z1254 57),(R u45 Z2283 45),Z3741⟩,⟨Z455,Z1536,Z2656,Z3929⟩,⟨Z715,(R u98 Z1937 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4156⟩,⟨Z1027,(R u34 Z2122 34),Z3382,Z1027⟩⟩,⟨⟨Z277,(R u82 Z1322 82),Z2342,Z3806⟩,⟨(R u15 Z529 15),Z1765,(R (R Z2726 u55 55) u61 61),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u15 Z778 15),(R (R Z1984 u47 47) u55 55),(R (R Z3016 u114 114) u121 121),(R u15 Z778 15)⟩,⟨(R Z1072 u81 81),Z2179,Z3517,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1132,Z2231,Z3620⟩,⟨(R Z352 u79 79),(R Z1415 u32 32),(R Z2456 u47 47),Z3858⟩,⟨(R Z612 u92 92),(R u98 Z1829 98),(R Z2802 u114 114),(R (R Z4067 u32 32) u96 96)⟩,⟨Z924,Z2047,Z3220,Z924⟩⟩,⟨⟨(R u65 Z129 65),Z1215,Z2258,Z3691⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u45 Z637 45),(R (R Z1900 u97 97) u109 109),Z2872,Z4118⟩,⟨(R u18 Z981 18),(R u57 Z2067 57),Z3318,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1267,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3758⟩,⟨Z498,(R Z1552 u96 96),Z2682,Z3938⟩,⟨Z721,(R u98 Z1944 98),Z2965,Z4161⟩,⟨Z1039,(R u98 Z2145 98),Z3460,Z1039⟩⟩,⟨⟨Z288,Z1341,Z2367,Z3813⟩,⟨Z541,(R Z1770 u33 33),Z2756,Z4039⟩,⟨(R u15 Z784 15),Z2013,(R Z3094 u59 59),(R u15 Z784 15)⟩,⟨(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),Z3538,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1153 u31 31) u55 55),Z2236,Z3637⟩,⟨Z395,Z1455,Z2472,Z3873⟩,⟨(R Z617 u92 92),(R u98 Z1839 98),(R u127 (R u119 Z2840 119) 127),(R (R Z4074 u32 32) u96 96)⟩,⟨Z936,Z2054,(R (R Z3225 u125 125) u128 128),Z936⟩⟩,⟨⟨Z184,(R Z1232 u96 96),Z2265,Z3721⟩,⟨(R u65 Z437 65),Z1507,Z2623,Z3912⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1906 34),(R Z2881 u55 55),Z4123⟩,⟨(R u82 Z999 82),(R u45 Z2077 45),Z3327,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1288,(R u45 Z2330 45),Z3787⟩,⟨(R u15 Z513 15),(R u98 Z1739 98),(R Z2696 u114 114),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u15 Z726 15),Z1955,(R u57 Z2971 57),(R u15 Z726 15)⟩,⟨(R Z1048 u17 17),(R u98 Z2154 98),Z3465,(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1364 u31 31) u59 59),Z2371,Z3826⟩,⟨Z548,Z1790,Z2767,Z4046⟩,⟨Z816,Z2020,(R (R (R Z3119 u92 92) u123 123) u128 128),Z816⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3547,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1176 u95 95),Z2247,Z3644⟩,⟨Z402,(R (R Z1471 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3881⟩,⟨(R u15 Z621 15),(R u45 Z1854 45),(R u127 (R u119 Z2847 119) 127),Z4103⟩,⟨Z952,Z2058,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z952⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1242 57),Z2269,Z3735⟩,⟨(R u65 Z447 65),Z1532,Z2652,Z3918⟩,⟨Z671,(R u34 Z1917 34),(R u119 Z2891 119),Z4139⟩,⟨(R u82 Z1012 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3335,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),(R u45 Z2335 45),Z3793⟩,⟨Z522,Z1752,Z2710,Z3955⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1971,Z3004,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1063,(R u98 Z2163 98),Z3489,Z1063⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1388 u92 92) u95 95),(R Z2377 u109 109),Z3832⟩,⟨(R Z560 u79 79),Z1799,(R Z2779 u50 50),Z4053⟩,⟨(R (R Z826 u79 79) u96 96),Z2031,Z3177,(R (R Z826 u79 79) u96 96)⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3579,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),Z2228,Z3601⟩,⟨Z329,Z1398,Z2448,Z3841⟩,⟨Z598,(R u98 Z1826 98),Z2794,Z4061⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2044,(R Z3199 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1208 u32 32),Z2255,Z3684⟩,⟨(R u1 Z417 1),(R Z1494 u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3886⟩,⟨(R u15 Z632 15),Z1882,Z2859,Z4112⟩,⟨Z970,Z2063,(R u63 Z3270 63),Z970⟩⟩,⟨⟨(R u1 Z211 1),(R Z1256 u17 17),(R u45 Z2285 45),Z3745⟩,⟨Z486,Z1545,(R Z2673 u50 50),Z3931⟩,⟨Z718,(R u98 Z1938 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4157⟩,⟨Z1032,(R u34 Z2125 34),Z3385,Z1032⟩⟩,⟨⟨Z282,(R u82 Z1323 82),Z2343,Z3808⟩,⟨(R u15 Z530 15),Z1766,(R Z2751 u125 125),Z4034⟩,⟨(R u15 Z779 15),(R u119 Z1987 119),Z3071,(R u15 Z779 15)⟩,⟨(R Z1075 u81 81),(R (R Z2191 u47 47) u59 59),Z3521,(R Z1075 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1135,Z2232,Z3632⟩,⟨Z353,Z1447,(R Z2458 u47 47),Z3861⟩,⟨Z613,(R u98 Z1836 98),(R Z2805 u114 114),(R (R Z4068 u32 32) u96 96)⟩,⟨Z926,Z2051,Z3221,Z926⟩⟩,⟨⟨(R u65 Z130 65),Z1224,Z2259,Z3716⟩,⟨(R u1 Z424 1),(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R u45 Z638 45),(R (R Z1903 u97 97) u109 109),Z2873,Z4119⟩,⟨(R u18 Z983 18),(R u57 (R u45 Z2070 45) 57),Z3321,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3762⟩,⟨(R Z509 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2690,Z3939⟩,⟨Z722,(R u98 Z1948 98),(R u57 Z2966 57),Z4163⟩,⟨Z1043,(R u98 Z2148 98),Z3462,Z1043⟩⟩,⟨⟨(R Z295 u66 66),Z1349,Z2368,Z3816⟩,⟨Z542,Z1777,Z2757,Z4041⟩,⟨(R u15 Z786 15),Z2014,(R Z3096 u59 59),(R u15 Z786 15)⟩,⟨(R u18 Z1083 18),Z2200,Z3540,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1154 u31 31) u55 55),Z2240,Z3639⟩,⟨Z399,Z1464,(R (R Z2482 u111 111) u128 128),Z3874⟩,⟨Z618,(R u98 Z1840 98),(R u127 (R u119 Z2841 119) 127),(R (R Z4075 u32 32) u96 96)⟩,⟨Z937,Z2055,(R (R Z3226 u125 125) u128 128),Z937⟩⟩,⟨⟨Z185,(R Z1233 u96 96),Z2266,Z3722⟩,⟨(R u65 Z440 65),Z1509,Z2630,Z3913⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1910 34),(R Z2883 u55 55),Z4135⟩,⟨(R u82 Z1000 82),(R u57 (R u45 Z2083 45) 57),Z3328,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),(R u45 Z2331 45),Z3789⟩,⟨(R u15 Z517 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3949⟩,⟨(R u15 Z729 15),Z1958,Z2978,(R u15 Z729 15)⟩,⟨Z1051,(R u98 Z2157 98),Z3467,Z1051⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1366 u31 31) u59 59),Z2374,Z3829⟩,⟨Z554,Z1792,Z2768,Z4048⟩,⟨Z818,Z2021,(R (R (R Z3120 u92 92) u123 123) u128 128),Z818⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),Z3559,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1182,Z2250,Z3651⟩,⟨Z403,(R (R Z1473 u31 31) u61 61),(R Z2487 u128 128),Z3882⟩,⟨(R u45 (R u15 Z622 15) 45),(R u45 Z1866 45),(R u127 (R u119 Z2849 119) 127),Z4105⟩,⟨Z960,Z2059,(R u63 Z3265 63),Z960⟩⟩,⟨⟨Z194,(R u57 Z1245 57),Z2270,Z3737⟩,⟨(R u65 Z449 65),Z1533,Z2653,Z3924⟩,⟨Z681,(R u34 Z1922 34),(R u119 Z2892 119),Z4140⟩,⟨(R Z1021 u92 92),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3337,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R u45 Z2337 45),Z3800⟩,⟨(R u15 Z524 15),Z1754,(R (R Z2721 u55 55) u61 61),Z3956⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3010,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1064,Z2170,Z3491,Z1064⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2378 u109 109),Z3835⟩,⟨Z565,(R u34 Z1800 34),Z2781,Z4054⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2034,Z3194,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1114 82),Z2223,Z3582,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1126,Z2229,Z3603⟩,⟨Z330,Z1403,Z2450,Z3842⟩,⟨Z600,(R u98 Z1827 98),Z2795,Z4063⟩,⟨Z917,Z2045,(R Z3200 u61 61),Z917⟩⟩,⟨⟨(R u65 Z127 65),Z1211,Z2256,Z3686⟩,⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),Z2594,Z3896⟩,⟨(R u45 (R u15 Z633 15) 45),Z1888,Z2870,Z4113⟩,⟨(R u18 Z972 18),Z2064,(R u63 Z3272 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1262,(R u45 Z2294 45),Z3746⟩,⟨Z489,Z1546,Z2678,Z3934⟩,⟨Z719,(R u98 Z1942 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4158⟩,⟨Z1037,(R u34 Z2128 34),Z3422,Z1037⟩⟩,⟨⟨Z283,(R u82 Z1332 82),Z2344,Z3809⟩,⟨(R u15 Z531 15),(R Z1768 u33 33),Z2753,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u15 Z781 15),(R Z2006 u111 111),(R Z3092 u59 59),(R u15 Z781 15)⟩,⟨Z1076,(R (R Z2193 u47 47) u59 59),Z3524,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1141,Z2233,Z3633⟩,⟨Z363,Z1452,(R Z2459 u47 47),Z3866⟩,⟨(R Z614 u92 92),(R u98 Z1837 98),(R u127 (R u119 Z2834 119) 127),(R (R Z4070 u32 32) u96 96)⟩,⟨Z934,Z2052,Z3222,Z934⟩⟩,⟨⟨Z172,Z1227,Z2261,Z3718⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z650,(R (R Z1904 u97 97) u109 109),Z2879,Z4120⟩,⟨(R u18 Z985 18),(R u57 Z2074 57),Z3323,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1285 u81 81) u121 121),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3763⟩,⟨(R Z510 u66 66),(R u98 Z1735 98),Z2691,Z3944⟩,⟨Z723,(R u98 Z1949 98),(R u57 Z2968 57),Z4164⟩,⟨(R Z1044 u17 17),(R u98 Z2151 98),Z3463,(R Z1044 u17 17)⟩⟩,⟨⟨Z300,Z1355,Z2369,Z3817⟩,⟨Z546,Z1780,Z2761,Z4044⟩,⟨(R Z803 u32 32),Z2016,Z3111,(R Z803 u32 32)⟩,⟨(R u18 Z1087 18),Z2205,Z3542,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1155 u31 31) u55 55),Z2241,Z3641⟩,⟨Z400,(R (R Z1469 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3875⟩,⟨(R u15 Z619 15),(R u98 Z1841 98),(R u127 (R u119 Z2843 119) 127),(R (R Z4077 u32 32) u96 96)⟩,⟨Z948,Z2056,(R (R Z3227 u125 125) u128 128),Z948⟩⟩,⟨⟨(R Z189 u66 66),Z1235,Z2267,Z3724⟩,⟨(R u65 Z443 65),Z1510,(R Z2644 u123 123),Z3914⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1911 34),(R Z2884 u55 55),Z4136⟩,⟨(R u82 Z1008 82),Z2094,Z3331,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R u45 Z2332 45),Z3791⟩,⟨(R u15 Z518 15),Z1746,Z2700,Z3950⟩,⟨(R u15 Z735 15),Z1962,(R Z2991 u50 50),(R u15 Z735 15)⟩,⟨Z1057,(R u98 Z2160 98),Z3472,Z1057⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1367 u31 31) u59 59),Z2375,Z3830⟩,⟨Z558,(R Z1795 u97 97),(R Z2776 u50 50),Z4049⟩,⟨Z821,Z2025,(R (R Z3121 u92 92) u123 123),Z821⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3561,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1186,Z2252,Z3680⟩,⟨Z404,Z1478,(R u57 Z2499 57),Z3883⟩,⟨(R u45 Z628 45),(R u45 Z1867 45),(R u127 (R u119 Z2850 119) 127),Z4108⟩,⟨Z961,Z2060,(R u63 Z3266 63),Z961⟩⟩,⟨⟨(R u1 Z205 1),(R u57 Z1248 57),Z2271,Z3738⟩,⟨(R u65 Z450 65),Z1534,Z2654,(R (R Z3925 u32 32) u96 96)⟩,⟨Z701,(R u98 Z1932 98),(R Z2911 u128 128),Z4153⟩,⟨Z1023,Z2117,Z3339,Z1023⟩⟩,⟨⟨Z244,(R u18 Z1306 18),(R u45 Z2339 45),Z3803⟩,⟨(R u15 Z525 15),Z1763,(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1982 u47 47) u55 55),(R (R Z3013 u114 114) u121 121),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1065,Z2172,Z3495,Z1065⟩⟩,⟨⟨Z319,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2379 u109 109),Z3837⟩,⟨Z592,(R u34 Z1801 34),Z2787,Z4056⟩,⟨(R u82 Z906 82),Z2039,Z3195,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),Z2224,Z3595,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1129,Z2230,Z3613⟩,⟨Z333,Z1404,Z2453,Z3854⟩,⟨Z606,(R u98 Z1828 98),Z2799,Z4064⟩,⟨Z922,Z2046,(R Z3201 u61 61),Z922⟩⟩,⟨⟨(R u65 Z128 65),Z1214,Z2257,Z3688⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),Z2604,Z3902⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1899 u97 97) u109 109),Z2871,Z4115⟩,⟨(R u18 Z974 18),(R u45 Z2065 45),Z3317,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1264,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3756⟩,⟨Z497,(R Z1548 u96 96),Z2681,Z3936⟩,⟨Z720,(R u98 Z1943 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4160⟩,⟨Z1038,(R u34 Z2134 34),Z3427,Z1038⟩⟩,⟨⟨Z287,(R u82 Z1334 82),Z2355,Z3810⟩,⟨Z536,(R Z1769 u33 33),Z2755,Z4038⟩,⟨(R u15 Z782 15),Z2011,(R Z3093 u59 59),(R u15 Z782 15)⟩,⟨(R u18 Z1077 18),(R (R Z2195 u47 47) u59 59),Z3525,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1151 u31 31) u55 55),Z2235,Z3635⟩,⟨Z392,Z1453,(R Z2460 u47 47),Z3868⟩,⟨(R Z616 u92 92),(R u98 Z1838 98),(R u127 (R u119 Z2837 119) 127),(R (R Z4073 u32 32) u96 96)⟩,⟨Z935,Z2053,(R (R Z3224 u125 125) u128 128),Z935⟩⟩,⟨⟨Z176,(R Z1230 u96 96),Z2262,Z3719⟩,⟨(R u65 Z434 65),Z1500,(R (R Z2620 u55 55) u59 59),Z3909⟩,⟨Z652,Z1905,(R Z2880 u55 55),Z4122⟩,⟨(R u82 Z997 82),(R u57 (R u45 Z2076 45) 57),Z3325,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1286 u81 81) u121 121),Z2329,Z3773⟩,⟨Z512,(R u98 Z1736 98),Z2693,Z3945⟩,⟨(R u15 Z725 15),(R u98 Z1950 98),(R u57 Z2969 57),Z4167⟩,⟨(R Z1046 u17 17),(R u98 Z2152 98),Z3464,(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1363 u31 31) u59 59),Z2370,Z3823⟩,⟨Z547,Z1789,Z2762,Z4045⟩,⟨Z814,Z2019,(R (R Z3118 u123 123) u128 128),Z814⟩,⟨(R u18 Z1089 18),Z2211,Z3543,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u119 Z1159 119),Z2242,Z3642⟩,⟨Z401,(R (R Z1470 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3880⟩,⟨(R u15 Z620 15),Z1852,(R u127 (R u119 Z2846 119) 127),(R (R Z4078 u32 32) u96 96)⟩,⟨Z951,Z2057,(R Z3229 u128 128),Z951⟩⟩,⟨⟨(R Z190 u66 66),(R u57 Z1239 57),Z2268,Z3726⟩,⟨(R u65 Z446 65),(R Z1526 u32 32),Z2647,Z3917⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1916 34),(R u119 Z2888 119),Z4137⟩,⟨(R u82 Z1009 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3333,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R u45 Z2333 45),Z3792⟩,⟨(R u15 Z519 15),Z1751,Z2706,Z3952⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1965,Z3003,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1058,(R u98 Z2161 98),Z3488,Z1058⟩⟩,⟨⟨(R u15 Z315 15),Z1381,(R Z2376 u109 109),Z3831⟩,⟨(R Z559 u79 79),(R Z1796 u97 97),(R Z2778 u50 50),(R (R Z4050 u32 32) u96 96)⟩,⟨(R (R Z824 u79 79) u96 96),Z2028,(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3575,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1189,Z2253,Z3682⟩,⟨Z405,Z1479,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3884⟩,⟨(R u15 Z630 15),Z1868,(R u127 (R u119 Z2852 119) 127),Z4109⟩,⟨Z963,Z2061,(R u63 Z3267 63),Z963⟩⟩,⟨⟨(R u1 Z206 1),(R u57 Z1251 57),Z2275,Z3739⟩,⟨(R u65 Z452 65),Z1535,Z2655,Z3928⟩,⟨Z707,(R u98 Z1936 98),(R u57 Z2922 57),Z4154⟩,⟨Z1025,(R u34 Z2119 34),Z3341,Z1025⟩⟩,⟨⟨Z275,(R u82 Z1319 82),Z2341,Z3805⟩,⟨Z528,Z1764,(R (R Z2724 u55 55) u61 61),Z3960⟩,⟨Z777,(R (R Z1983 u47 47) u55 55),(R (R Z3015 u114 114) u121 121),Z777⟩,⟨Z1069,Z2174,Z3496,Z1069⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2435,Z3839⟩,⟨Z593,(R u34 Z1802 34),Z2788,Z4059⟩,⟨(R u82 Z907 82),Z2041,Z3196,(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),Z2226,Z3596,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
