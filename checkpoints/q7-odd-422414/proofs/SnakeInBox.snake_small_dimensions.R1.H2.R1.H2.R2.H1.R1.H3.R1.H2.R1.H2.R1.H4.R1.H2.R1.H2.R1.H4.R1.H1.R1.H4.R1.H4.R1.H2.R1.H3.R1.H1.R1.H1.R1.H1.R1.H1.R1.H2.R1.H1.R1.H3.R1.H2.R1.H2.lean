import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 548871) (lf 16443154581) (lf 130307900137643) (lf 15033172003)) (node (lf 97317584773263) (lf 1646729) (lf 1117027413064843444) (lf 128656685744206)) (node (lf 15100813457) (lf 8265082710607389065360) (lf 3547567) (lf 15100813457)) (node (lf 129204361715851) (lf 123709890896033) (lf 3408255) (lf 129204361715851))) (node (node (lf 1171591) (lf 8120639529) (lf 1067481769849749676) (lf 11677491246)) (node (lf 954862087250813074) (lf 1053962173263995018) (lf 16846315739) (lf 131956428636256)) (node (lf 1482915) (lf 2007253) (lf 3318163) (lf 1482915)) (node (lf 97318524510351) (lf 860261) (lf 9664503824) (lf 97318524510351))) (node (node (lf 11476885643) (lf 137451504287898) (lf 62129454063665) (lf 12214640694)) (node (lf 102814874558603) (lf 12322848423588720623630) (lf 3219847) (lf 133056611369066)) (node (lf 127005875364007) (lf 16846135515) (lf 3359083) (lf 127005875364007)) (node (lf 7583703081) (lf 16040911015) (lf 123155503644696) (lf 7583703081))) (node (node (lf 11745239183) (lf 125358554317000) (lf 203417436708914) (lf 16241868914)) (node (lf 10738679950) (lf 62128917192777) (lf 3162411) (lf 10738679950)) (node (lf 15637749927) (lf 1008927827197329612) (lf 3424627) (lf 15637749927)) (node (lf 102816619602099) (lf 136904835915945) (lf 15436316774) (lf 102816619602099)))) (node (node (node (lf 1138823) (lf 1396146674501730326) (lf 8781713157805590528170) (lf 15435874339)) (node (lf 114910844690577) (lf 1663051) (lf 66527500640313) (lf 123159932829786)) (node (lf 123705863905425) (lf 1745043) (lf 3293509) (lf 123705863905425)) (node (lf 8633859947400709554314) (lf 15101198496) (lf 3539327) (lf 8633859947400709554314))) (node (node (lf 900803498022609030) (lf 136901614297257) (lf 16175194319) (lf 11677769774)) (node (lf 48932092846089) (lf 7315529805) (lf 16846119099) (lf 15705350250)) (node (lf 1482925) (lf 66526963769429) (lf 3473761) (lf 1482925)) (node (lf 131403384971407) (lf 1908965) (lf 131951059927056) (lf 131403384971407))) (node (node (lf 86321394720907) (lf 401441) (lf 1657386792259289136) (lf 131953610063926)) (node (lf 14698111123) (lf 16040714383) (lf 3482023) (lf 136355683172466)) (node (lf 8486285992611741450374) (lf 1126020867820175514) (lf 3506539) (lf 8486285992611741450374)) (node (lf 97318524493969) (lf 62129454243913) (lf 131951596797976) (lf 97318524493969))) (node (node (lf 13892706443) (lf 1892559) (lf 16443662515) (lf 15033172035)) (node (lf 1310862) (lf 132505178595533) (lf 3522863) (lf 1310862)) (node (lf 15637749897) (lf 1008927826794610844) (lf 3252619) (lf 15637749897)) (node (lf 102816619585683) (lf 8855486620552901755048) (lf 16644276344) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 12349530278) (lf 1941613) (lf 16107044899)) (node (lf 1204243) (lf 99740291233316286277107722) (lf 1693419987324829752) (lf 128657491050586)) (node (lf 417827) (lf 1794195) (lf 3457359) (lf 417827)) (node (lf 15906250925) (lf 106993846205060452603936802) (lf 10939924496) (lf 15906250925))) (node (node (lf 2885804043) (lf 1116994424628740264) (lf 16040943791) (lf 131953073193006)) (node (lf 828750302635262088) (lf 14832738507) (lf 958557) (lf 16242221170)) (node (lf 1368103) (lf 53332287234073) (lf 3342691) (lf 1368103)) (node (lf 1071953480082833550) (lf 196819561537634) (lf 10200834072) (lf 1071953480082833550))) (node (node (lf 43433863536651) (lf 811075) (lf 1085498367919587536) (lf 13825949774)) (node (lf 120409073868939) (lf 62127843434573) (lf 3293449) (lf 120409073868939)) (node (lf 3825541159) (lf 6510321755) (lf 3375473) (lf 3825541159)) (node (lf 797232803100295312) (lf 66528037642313) (lf 11678220334) (lf 797232803100295312))) (node (node (lf 113811198697607) (lf 126457663258758) (lf 2007157) (lf 15704342595)) (node (lf 53328528744465) (lf 123709085573265) (lf 3424567) (lf 53328528744465)) (node (lf 1342130965958639626) (lf 1843297) (lf 3449251) (lf 1342130965958639626)) (node (lf 6863008549520194945170) (lf 59930565173323) (lf 12215148598) (lf 6863008549520194945170)))) (node (node (node (lf 9597689991) (lf 3825655833) (lf 132507057873101) (lf 16643981347)) (node (lf 1466515) (lf 120410416439435) (lf 16712106168) (lf 15033213024)) (node (lf 1466531) (lf 6241853525) (lf 3359067) (lf 1466531)) (node (lf 1360113478899417102) (lf 1089997568963535010) (lf 9664225296) (lf 1360113478899417102))) (node (node (lf 11476770955) (lf 138001260109979) (lf 8855513644349823500462) (lf 12214362166)) (node (lf 12550643867) (lf 15906611405) (lf 2056431) (lf 131956831289446)) (node (lf 96218610196615) (lf 1558297154291458122) (lf 3539303) (lf 96218610196615)) (node (lf 3288719377) (lf 15638257891) (lf 12483493912) (lf 3288719377))) (node (node (lf 113809185431691) (lf 1876169) (lf 1085497268139327664) (lf 1876154)) (node (lf 990879889489084564) (lf 53331750412305) (lf 3260709) (lf 990879889489084564)) (node (lf 7046897705) (lf 123709890977997) (lf 3506545) (lf 7046897705)) (node (lf 1080961228892078224) (lf 136905372803303) (lf 13825704014) (lf 1080961228892078224))) (node (node (lf 44532435656719) (lf 7047159881) (lf 13724918087124272316500) (lf 119860592590926)) (node (lf 10805813393) (lf 132505178579089) (lf 3440961) (lf 10805813393)) (node (lf 102815948431499) (lf 12986944728738600517712) (lf 3391869) (lf 102815948431499)) (node (lf 12148170901) (lf 1630362445917274154) (lf 13825064995) (lf 12148170901))))) (node (node (node (node (lf 548875) (lf 1499191) (lf 138004481532075) (lf 15033720928)) (node (lf 114909770817679) (lf 15638077641) (lf 2039929) (lf 131955220676686)) (node (lf 88521223381137) (lf 8855378520966094717072) (lf 3178821) (lf 88521223381137)) (node (lf 129205167022219) (lf 15101296848) (lf 3441023) (lf 129205167022219))) (node (node (lf 1368199) (lf 8120639513) (lf 1080994217999302828) (lf 113261375242286)) (node (lf 954862087519248530) (lf 1679437) (lf 16846315707) (lf 133055940280416)) (node (lf 1417385) (lf 16443482325) (lf 3375457) (lf 1417385)) (node (lf 131403519221931) (lf 893029) (lf 15369109520) (lf 131403519221931))) (node (node (lf 13624369291) (lf 137451504222362) (lf 1657386792527921232) (lf 15369420854)) (node (lf 120407060603019) (lf 1504253957957607438) (lf 3285391) (lf 136355146301546)) (node (lf 127005338427527) (lf 14832853147) (lf 3391851) (lf 127005338427527)) (node (lf 7583703057) (lf 1071984270166999206) (lf 15369175064) (lf 7583703057))) (node (node (lf 13892722831) (lf 1695945) (lf 203417369460786) (lf 16644522104)) (node (lf 10738679950) (lf 53331750363153) (lf 3359023) (lf 10738679950)) (node (lf 12416589993) (lf 1008927827197329564) (lf 3277173) (lf 12416589993)) (node (lf 100617462112403) (lf 136905372803273) (lf 15704752234) (lf 100617462112403)))) (node (node (node (lf 1204359) (lf 101717107957927) (lf 9224444023324234301610) (lf 15436374118)) (node (lf 7674638247921714299016) (lf 50033081294923) (lf 1693419988130267224) (lf 14630559834)) (node (lf 1008894837687255184) (lf 14698586259) (lf 3342661) (lf 1008894837687255184)) (node (lf 8633913990596238000266) (lf 123709823778976) (lf 83572547584016) (lf 8633913990596238000266))) (node (node (lf 900812294115631238) (lf 136901614297241) (lf 16175194287) (lf 15369355310)) (node (lf 87971199090824) (lf 7315628109) (lf 1130536563082215610) (lf 16107044965)) (node (lf 1876141) (lf 53332287332377) (lf 3490145) (lf 1876141)) (node (lf 792729753094504590) (lf 1941733) (lf 133050571571216) (lf 792729753094504590))) (node (node (lf 95118293082253) (lf 3825606689) (lf 132507192074449) (lf 133053121708086)) (node (lf 12550627467) (lf 1071971074416656526) (lf 3514795) (lf 12550627467)) (node (lf 8486322021408760414342) (lf 1810525) (lf 3244397) (lf 8486322021408760414342)) (node (lf 132503030849705) (lf 62129454243881) (lf 133051108442136) (lf 132503030849705))) (node (node (lf 113811198697611) (lf 1695879) (lf 16846315699) (lf 827459)) (node (lf 1261710) (lf 123709085573321) (lf 3162419) (lf 1261710)) (node (lf 8560118009301034123400) (lf 6510338139) (lf 3375481) (lf 8560118009301034123400)) (node (lf 133603213631667) (lf 9150634525732254580904) (lf 11677319203) (lf 133603213631667)))) (node (node (node (lf 1335443) (lf 12282380454) (lf 7584194667) (lf 16107462768)) (node (lf 3422740499) (lf 129206509478091) (lf 136905641238713) (lf 131956025983066)) (node (lf 811043) (lf 1990803) (lf 3490127) (lf 811043)) (node (lf 1433647) (lf 106994141352965631956762658) (lf 95667175669776) (lf 1433647))) (node (node (lf 5033287691) (lf 1116994424494424216) (lf 16040911055) (lf 133052584837166)) (node (lf 1269787) (lf 15906480331) (lf 893021) (lf 16643981413)) (node (lf 56628540203047) (lf 66526963769369) (lf 3359079) (lf 56628540203047)) (node (lf 1071952929991475342) (lf 1612345848116297766) (lf 10939990040) (lf 1071952929991475342))) (node (node (lf 43433863536647) (lf 11953940565911115726914) (lf 1085498367919587504) (lf 14631256154)) (node (lf 8043618171440365453450) (lf 53331750412361) (lf 3490065) (lf 8043618171440365453450)) (node (lf 7046766631) (lf 6510321749) (lf 3408241) (lf 7046766631)) (node (lf 1080961229026328744) (lf 66528037642281) (lf 12215091254) (lf 1080961229026328744))) (node (node (lf 13892968591) (lf 1646665) (lf 8121131123) (lf 16107044931)) (node (lf 6509830169) (lf 132505178595473) (lf 3522871) (lf 6509830169)) (node (lf 102816082665643) (lf 53332555800657) (lf 3187075) (lf 102816082665643)) (node (lf 8929043885775664726162) (lf 59930564976683) (lf 1523747) (lf 8929043885775664726162)))) (node (node (node (lf 11208302727) (lf 8120639543) (lf 132507057873069) (lf 16644333688)) (node (lf 86321931657363) (lf 129206509461643) (lf 136905574121656) (lf 15369764960)) (node (lf 1859747) (lf 7852466261) (lf 3391835) (lf 1859747)) (node (lf 1360113478899384334) (lf 1089999767986790562) (lf 113259361976336) (lf 1360113478899384334))) (node (node (lf 10403045515) (lf 138001260044443) (lf 1974385) (lf 113261912113206)) (node (lf 14698127515) (lf 15906480269) (lf 2048238) (lf 133056342933606)) (node (lf 127005338443943) (lf 1558297154291458074) (lf 3211625) (lf 127005338443943)) (node (lf 7583703087) (lf 16040927463) (lf 10201096216) (lf 7583703087))) (node (node (lf 9731956871) (lf 1745101) (lf 1990771) (lf 15436562534)) (node (lf 990879889489084556) (lf 62127843434513) (lf 3309861) (lf 990879889489084556)) (node (lf 11879653543) (lf 123709890977949) (lf 3539313) (lf 11879653543)) (node (lf 1466419) (lf 132506789404873) (lf 14631010394) (lf 1466419))) (node (node (lf 82209907429036952849072140) (lf 5973286921) (lf 136905641320661) (lf 123159127523406)) (node (lf 15100813469) (lf 132506252353737) (lf 3473729) (lf 15100813469)) (node (lf 129205167038635) (lf 12986944728738600517664) (lf 3416479) (lf 129205167038635)) (node (lf 16443154611) (lf 1630361895557480490) (lf 13825761358) (lf 16443154611))))) (node (node (node (node (lf 548883) (lf 31339772796967) (lf 9224444023324234498250) (lf 1876003)) (node (lf 114910844559503) (lf 14027399305) (lf 66528306077785) (lf 133054732320846)) (node (lf 123705863938201) (lf 1794261) (lf 3195205) (lf 123705863938201)) (node (lf 6862972516324592599178) (lf 15101296800) (lf 3473791) (lf 6862972516324592599178))) (node (node (lf 9740205152083657170950) (lf 101717107974297) (lf 16175194347) (lf 119858445107246)) (node (lf 30238247673875) (lf 5436448843) (lf 16846250203) (lf 136354475212896)) (node (lf 1482921) (lf 14832803989) (lf 3408225) (lf 1482921)) (node (lf 96218744414351) (lf 958565) (lf 126453501706256) (lf 96218744414351))) (node (node (lf 13624500363) (lf 1126002723126591642) (lf 1657386792527921200) (lf 126456051843126)) (node (lf 120409073885339) (lf 1504253957890457614) (lf 3350935) (lf 133057014022256)) (node (lf 127005875298439) (lf 14698504347) (lf 3441003) (lf 127005875298439)) (node (lf 97318524526737) (lf 1908841) (lf 126454038577176) (lf 97318524526737))) (node (node (lf 113811198713999) (lf 1892553) (lf 138005152948451) (lf 13825065027)) (node (lf 1310874) (lf 62128917192721) (lf 3457327) (lf 1310874)) (node (lf 15637815465) (lf 1008927827197264028) (lf 3309941) (lf 15637815465)) (node (lf 133602945179827) (lf 136905372803241) (lf 16107405424) (lf 133602945179827)))) (node (node (node (lf 1335431) (lf 101167352135846) (lf 9224435015574619766954) (lf 15704342563)) (node (lf 7674638256168252850316) (lf 58829979623499) (lf 1693419988130267192) (lf 15369715802)) (node (lf 319523) (lf 16309198995) (lf 3244363) (lf 319523)) (node (lf 11879686315) (lf 1859683) (lf 10470162448) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 136901614280857) (lf 16040943847) (lf 126455514972206)) (node (lf 101165338624136) (lf 6241755149) (lf 7852630109) (lf 16108003440)) (node (lf 1876149) (lf 66526426865689) (lf 3514795) (lf 1876149)) (node (lf 1071953480082866342) (lf 2007269) (lf 136349106503696) (lf 1071953480082866342))) (node (node (lf 1171471) (lf 175925618933792) (lf 132507057856689) (lf 136351656640566)) (node (lf 14698111115) (lf 1712209) (lf 3547567) (lf 14698111115)) (node (lf 8486322024707295297670) (lf 53332555817045) (lf 3309933) (lf 8486322024707295297670)) (node (lf 132503030849681) (lf 66527500755017) (lf 136349643374616) (lf 132503030849681))) (node (node (lf 11745222791) (lf 15503843463) (lf 16309313715) (lf 1876035)) (node (lf 1318945) (lf 132505178595529) (lf 3277107) (lf 1318945)) (node (lf 1400875) (lf 6510338127) (lf 3408249) (lf 1400875)) (node (lf 133602945163411) (lf 9150666052578913616040) (lf 11678277678) (lf 133602945163411)))) (node (node (node (lf 89070240874630) (lf 1515577) (lf 7584194637) (lf 16241279011)) (node (lf 12013756563) (lf 129207314784459) (lf 16712106216) (lf 133055537627226)) (node (lf 1368227) (lf 133055538430098) (lf 3539279) (lf 1368227)) (node (lf 26941189349391) (lf 133606435250403) (lf 100065222246416) (lf 26941189349391))) (node (node (lf 5033517067) (lf 102816351084699) (lf 16040911023) (lf 136351119769646)) (node (lf 10537361555) (lf 14832771277) (lf 208914994790492) (lf 16644874360)) (node (lf 88858040197222780681601030) (lf 12691900403601361141784) (lf 3424615) (lf 88858040197222780681601030)) (node (lf 1450033) (lf 196819561537574) (lf 95667712540696) (lf 1450033))) (node (node (lf 9731956875) (lf 1679561) (lf 1085498367919390896) (lf 15033909344)) (node (lf 121506840682651) (lf 62127843434569) (lf 3178789) (lf 121506840682651)) (node (lf 3825606697) (lf 6510321741) (lf 3457393) (lf 3825606697)) (node (lf 1080961229026328720) (lf 108807456308923179341512744) (lf 1523868) (lf 1080961229026328720))) (node (node (lf 7600842263877932630150) (lf 5973352521) (lf 7852679253) (lf 16241279043)) (node (lf 6509830161) (lf 132506252353741) (lf 3375425) (lf 6509830161)) (node (lf 96218878664843) (lf 53332555800609) (lf 3219847) (lf 96218878664843)) (node (lf 8929061900174174208146) (lf 1630362445917470794) (lf 1523875) (lf 8929061900174174208146)))) (node (node (node (lf 1122439) (lf 66524279136281) (lf 132507057627309) (lf 100067235512366)) (node (lf 99516339626131) (lf 129207314768011) (lf 16712007864) (lf 126458870415456)) (node (lf 160535408869410) (lf 7852499029) (lf 3473755) (lf 160535408869410)) (node (lf 1360112928808026126) (lf 1876069) (lf 119856431841296) (lf 1360112928808026126))) (node (node (lf 11476787339) (lf 102816283967642) (lf 62129722695761) (lf 119858981978166)) (node (lf 102814874558611) (lf 1695823) (lf 3162371) (lf 136354877866086)) (node (lf 127005875314855) (lf 12765570287955624935450) (lf 3309929) (lf 127005875314855)) (node (lf 62125695688721) (lf 15638257831) (lf 113259898847256) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 1876173) (lf 203417436708962) (lf 15704997994)) (node (lf 990878240020267148) (lf 62128917192781) (lf 3326245) (lf 990878240020267148)) (node (lf 12416524455) (lf 123709890928797) (lf 3359091) (lf 12416524455)) (node (lf 1378131176212152338) (lf 132506789404841) (lf 15033663584) (lf 1378131176212152338))) (node (node (lf 82209907429036952849072136) (lf 1712329) (lf 136905641320629) (lf 15369617486)) (node (lf 10805780625) (lf 123709085524113) (lf 3506497) (lf 10805780625)) (node (lf 102816082649227) (lf 12986944728738600452128) (lf 3359103) (lf 102816082649227)) (node (lf 12416622741) (lf 131407546245347) (lf 14630469667) (lf 12416622741))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828646) (lf 9224444023324234498218) (lf 1876131)) (node (lf 114909770817677) (lf 15638012041) (lf 66528305946681) (lf 136353267253326)) (node (lf 123705863938193) (lf 1990869) (lf 3227973) (lf 123705863938193)) (node (lf 8633913991695816810658) (lf 123709823778976) (lf 3506559) (lf 8633913991695816810658))) (node (node (lf 84122371432583) (lf 136901614297269) (lf 16175194343) (lf 123156980039726)) (node (lf 1253401) (lf 6241787981) (lf 16846250171) (lf 15436914790)) (node (lf 1876137) (lf 16443416725) (lf 3440993) (lf 1876137)) (node (lf 131403384971431) (lf 1876195) (lf 128652524994576) (lf 131403384971431))) (node (node (lf 7453250302387237781643) (lf 466993) (lf 1657386792527724592) (lf 128655075131446)) (node (lf 12550627475) (lf 14027448463) (lf 3449251) (lf 136355548954736)) (node (lf 6715398561535624495238) (lf 16846119067) (lf 3457387) (lf 6715398561535624495238)) (node (lf 132503030849709) (lf 66528037642343) (lf 128653061865496) (lf 132503030849709))) (node (node (lf 11745222795) (lf 1646727) (lf 16443662563) (lf 14630469699)) (node (lf 10738679950) (lf 123709085573325) (lf 3506479) (lf 10738679950)) (node (lf 15637881001) (lf 995415378645057692) (lf 3342709) (lf 15637881001)) (node (lf 133603213615283) (lf 136904835670185) (lf 16241623154) (lf 133603213615283)))) (node (node (node (lf 1204363) (lf 12349530290) (lf 9224444022773874507946) (lf 15704809578)) (node (lf 7674638256168252850312) (lf 58829979639883) (lf 1693419988130136120) (lf 126458467762266)) (node (lf 352291) (lf 1990875) (lf 3359055) (lf 352291)) (node (lf 15906218155) (lf 63229100089443) (lf 9663963152) (lf 15906218155))) (node (node (lf 2885787659) (lf 833265998702641304) (lf 16040943823) (lf 128654538260526)) (node (lf 101165808427144) (lf 14027432139) (lf 958573) (lf 16241279077)) (node (lf 1026919682631073954) (lf 66526963769417) (lf 3539297) (lf 1026919682631073954)) (node (lf 1071953480082866318) (lf 1892455) (lf 10470227992) (lf 1071953480082866318))) (node (node (lf 43433863553039) (lf 614467) (lf 132507057660081) (lf 1523779)) (node (lf 14698373275) (lf 53331750412365) (lf 3383707) (lf 14698373275)) (node (lf 3288670247) (lf 53332555817037) (lf 3285391) (lf 3288670247)) (node (lf 132503030833297) (lf 66527500754985) (lf 1335452) (lf 132503030833297))) (node (node (lf 13892706439) (lf 1892487) (lf 1126034063570518194) (lf 15435874371)) (node (lf 2214797329) (lf 132506252353743) (lf 3359031) (lf 2214797329)) (node (lf 1342097980609806346) (lf 6376087631) (lf 3424633) (lf 1342097980609806346)) (node (lf 133603213598867) (lf 1925227) (lf 12214255651) (lf 133603213598867)))) (node (node (node (lf 2617319431) (lf 3825655849) (lf 13429734148749317144652) (lf 16241680498)) (node (lf 1269907) (lf 129207314800843) (lf 136905574121656) (lf 136354072559706)) (node (lf 1400995) (lf 1744981) (lf 3211609) (lf 1400995)) (node (lf 1360113478899417126) (lf 1053968771944571042) (lf 12483428368) (lf 1360113478899417126))) (node (node (lf 9597722763) (lf 138001260109995) (lf 16040714415) (lf 12483739702)) (node (lf 10537361547) (lf 15906513101) (lf 3129438) (lf 128658296356966)) (node (lf 100617059377319) (lf 52233044189259) (lf 3457383) (lf 100617059377319)) (node (lf 3288719401) (lf 196819494387750) (lf 100065759117336) (lf 3288719401))) (node (node (lf 96216999387275) (lf 1745097) (lf 1085498367650955440) (lf 1523813)) (node (lf 121506572230805) (lf 62128917192783) (lf 3195173) (lf 121506572230805)) (node (lf 7046832169) (lf 123709890978005) (lf 3482023) (lf 7046832169)) (node (lf 1080961229026295952) (lf 108807751456828358694338600) (lf 1278019) (lf 1080961229026295952))) (node (node (lf 1187857) (lf 7047094345) (lf 8121131093) (lf 16643981379)) (node (lf 10805813401) (lf 123709085556881) (lf 3408193) (lf 10805813401)) (node (lf 129204361732267) (lf 53332287299617) (lf 3375485) (lf 129204361732267)) (node (lf 12416622771) (lf 1630362445917470762) (lf 1335363) (lf 12416622771)))) (node (node (node (lf 11208351879) (lf 3825541145) (lf 1080994218402152620) (lf 12483674158)) (node (lf 99516339658901) (lf 981897982156300426) (lf 16846315755) (lf 128657893703776)) (node (lf 1417379) (lf 1810645) (lf 3490139) (lf 1417379)) (node (lf 97318524510375) (lf 827491) (lf 123154966773776) (lf 97318524510375))) (node (node (lf 13624270987) (lf 137451504287914) (lf 62129722499121) (lf 123157516910646)) (node (lf 120407060603027) (lf 1504253957957607498) (lf 3187075) (lf 131957099724906)) (node (lf 100617059360903) (lf 1558297154224209946) (lf 3342697) (lf 100617059360903)) (node (lf 3288670225) (lf 15504007335) (lf 119856968712216) (lf 3288670225))) (node (node (lf 113809185431687) (lf 1876181) (lf 1666395641519816754) (lf 16107651184)) (node (lf 10805797007) (lf 53331750395921) (lf 3260711) (lf 10805797007)) (node (lf 11342766217) (lf 123709890863261) (lf 3391859) (lf 11342766217)) (node (lf 1378164161560985618) (lf 136904835915977) (lf 1876124) (lf 1378164161560985618))) (node (node (lf 82209907429036952849055752) (lf 1908937) (lf 1103514964915290292) (lf 126457662455886)) (node (lf 15100813465) (lf 132506252353681) (lf 3522881) (lf 15100813465)) (node (lf 129205167055019) (lf 12986944728738332016672) (lf 3383707) (lf 129205167055019)) (node (lf 16443187381) (lf 138004616011947) (lf 14631067738) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b2e0e181bb0b25 0x1b3616b836d057d 0xeca367c2510761 0xb2a368c10d0226) (w 0x15fc29946d384fa 0x1a9236bc4f50dab 0x171236cc69d078e 0x1b761e386db8666)) (q (w 0x172236fc57f09e9 0x1b8636386a10666 0x1a7227fc4cd09fd 0x15ba36dc6bd0db6) (w 0x70c12646e38ae2 0x138e2bf84e28dcb 0x149e2b785710a4d 0x122a2b7c48f06fe))) (q (q (w 0x15f425b46e7878e 0x15fc2be44cf899e 0x1ba625b85230afb 0xb942d246eb86fe) (w 0x148426d46ed8d72 0x1bbe129811d0a12 0xedc378c4c90a6d 0x1bd60ae820e8de7)) (q (w 0x12dc2bec57d0ad5 0x1be610a820e8def 0x134a37dc57f0aa1 0x1bf62ac84d38a5a) (w 0x65a37fc17f0365 0x6ec12647018266 0x161e2c384b68e07 0x4c410944cb8996)))) (q (q (q (w 0x1c1e24484488e0b 0x148c2a8824d06fe 0x7bc00a470989ea 0x9a434741ef8232) (w 0x1c3608080e88e17 0x81a275c57309d5 0xef41f5470f8436 0x7fc240471184fe)) (q (w 0x14ce37d85328e27 0x9f413882e904c1 0xf061e084ba8df7 0xf0a0f8c1f703e1) (w 0xf6424e47158282 0x1c6617783888e2f 0xcd626085170669 0x392260c4370975))) (q (q (w 0x1cc31d451781fe 0x14b4295461d8c3a 0xdf438ec4fd0e37 0x14462ab85108e3f) (w 0xbec1c447218b0a 0x144e29685128e47 0x131c27844e789ce 0x2fc0618014898f)) (q (w 0x13c62bf8518817f 0x2fe2fa80bf0ca5 0x3042ffc5ff0029 0x2fe05f80c5017a) (w 0x52301c6030029 0x2d405b85f58bea 0x160e2c184b68e4b 0x1c9e2ff80690cf1))))) (q (q (q (q (w 0x66c394c4c909c9 0x1a433d472b89f6 0xb9c130472d8c06 0x181e30380148e5f) (w 0x15fc277473184c2 0x17c62f8801489df 0x1394399c5570b09 0x1cd60cd84e5896e)) (q (w 0x84a266c4cd09d1 0x10d425d44e98282 0x1ce62bd85788e6f 0x1cee31f821b0d49) (w 0x6ba39ec06901cd 0x130c276473f80e6 0x94a261c4d903be 0x131426e45038a06))) (q (q (w 0x12a425d44c5823a 0x1d0614c834889bb 0x3923a1c06701cd 0xeb42374745818e) (w 0xf41224747874e 0x180c1b585fe8e93 0x1d3606780ea8e97 0x1d3e08a81190425)) (q (w 0x33c06580c70bfd 0x1d4e03380ea8ea3 0x5fc20547558196 0x1cc0754757894e) (w 0x1d6e06480e48eb3 0x148c287c57f0a1d 0x146e2bd851a8ebb 0xcd612983350a09)))) (q (q (q (w 0x11223afc3c70769 0x17b400a45338a66 0x1d3e3a780148ec3 0x1a7a2fdc5fb0029) (w 0x1bec22b4763871e 0x52608a81488ecb 0x1154229828307d5 0xea41d684968ecf)) (q (w 0x1dae0f4820e8ed3 0x108a3b6c4c90aa9 0x15023b7c3ab056e 0x1dc62b585418afe) (w 0x9323b9c1b90499 0x1582395c1b90e56 0x15fc2ae45618ae2 0x3dc072455d89ea))) (q (q (w 0x18f4099868e8aff 0x1dde099872a8eeb 0x15b23bcc3ab0841 0x15b624684b50e72) (w 0x1dee33d836f0d11 0x1df632880630b2d 0x1a2afc57b0abd 0x154a003c4bf097a)) (q (w 0x11cc23044bd8e72 0x154e0c6818a897f 0x17321b4c31f06d1 0x19e22e6c2190436) (w 0x1dee3bd836b06da 0xeda3bfc2ed04c1 0xe9c1cc47818266 0x1bc07443998236)))))) (q (q (q (q (q (w 0x104021840e8f07 0xf401f840e8f0b 0x1e2610d824c8f0f 0x13262aa84c909f5) (w 0x6ba2a3c5570a8d 0x15ec2a1478b82b6 0x180c1b685fa8a87 0x19441b686548f1b)) (q (w 0x1cb41b587268f1f 0x1c9e3bd82bd00de 0x1cb6329836b0ca9 0x11423c8c0c9018e) (w 0xdac34747938822 0xdac34847958d3a 0xbbc1c147978d3e 0x1bc03987608f33))) (q (q (w 0x18c40dc85a88f37 0x1e7e0c981bb0f3b 0x111a3cec6cb0f39 0x15c429a47a18826) (w 0x15c637a81488a6b 0xb2a37ac35904c1 0x3aa3d1c073086e 0x4a40ec47a58192)) (q (w 0x11540b283ea8f4f 0x25c069416588a2 0x1eae13e82608f53 0x9823d6c1230465) (w 0x7fc23f47af863e 0x1bd23d8c495093a 0x48c0ea46f586ae 0x11c424a41d583ae)))) (q (q (q (w 0xf1424e41d7878a 0x8ba3dac2150f67 0x59c1f447b783ee 0x6ca3dcc4950932) (w 0x151c1fc47bb8302 0x1cbe175872e8f7b 0x5223dfc4a70809 0x15c410947c182ba)) (q (w 0x16ce2d980148f87 0x1f1633e836f0d19 0x1f1e21a8431072d 0xf1c09985330765) (w 0x1a1c1b786968a67 0x1f2e18f83848f93 0x1f362ff836f0bf5 0x1ec23e7c2fb04c1))) (q (q (w 0x39a3e8c495075a 0xdbc31d47d380aa 0xdbc2df47d58c7a 0x7ac10947d78b7a) (w 0xe2415a83848fb3 0x1f760f582448fb7 0x10a42cd81b90c45 0x40407347df8f3a)) (q (w 0xe9c1cb47e180aa 0xd8c12d8364872f 0xd96172837e86c7 0x15623f1c06901d1) (w 0x3fc3a245598a5a 0xf9e1f384948fcb 0x1f9e24a81670931 0xe62261c4c30239))))) (q (q (q (q (w 0x15f424743bf877e 0x1fa6239857d896e 0x16023f5c6e906f5 0x12dc19c87ed8a36) (w 0x1fc61b583510fdf 0x902210c2b90841 0x104c1fa47f3819e 0x74140802c8feb)) (q (w 0x1fe61ec84568fef 0x1f3a3fdc3c508ad 0x64421047cf85ea 0xc523fec45708a2) (w 0x8fa3ffc4a5093e 0x128c25d480183f6 0x984182829e9007 0x201e1a8833c900b))) (q (q (w 0x1e2e21b878b0365 0x2026021803b0595 0x14aa405c0fd01d1 0x704222452b8ab2) (w 0x136c08e83cb0ab3 0xc6c12985090a42 0x20362a88577096a 0x110a407c1eb08dd)) (q (w 0x1562408c3c905c2 0xc3c312455987a6 0x15407e80e09027 0x127c0c187dc81c3) (w 0x4f41ee83c28fbb 0x205e169837e902b 0x12da40cc33306f5 0xd443f5481b8b02)))) (q (q (q (w 0x15e42bd8580903b 0x15ee25a8579896e 0x12ea285c50b04a5 0x207e2178581893e) (w 0x14da410c42f0975 0xf1c1d884b70e66 0x1a407545378c62 0x208e07680e48e67)) (q (w 0x13ca412c18303dd 0x3cc3f544f38a02 0x209e01082ca8a03 0x10b425d482985de) (w 0x20b6238857a9057 0x1272417c0630b25 0xb5c22348318452 0x20d637483789067))) (q (q (w 0x1b9a41bc62b0f71 0x11a441b48398dee 0x20b425d83fd08de 0xdac1a88411093e) (w 0x20b6183826087fb 0x155c2c2c585096d 0x155e22185558aaa 0xdac217862305ae)) (q (w 0xf1c208849f0976 0x18c431383fd0c6a 0x106441643fd8c5a 0xff6409862b07fa) (w 0x20b615c82b70705 0x18ac1fe830704c2 0x1bde37b849087fb 0x160241bc3c70761))))))) (q (q (q (q (q (q (w 0xff61fe883b885a 0x94a41ec13d0785 0x12f425a45078a0e 0xf6424a44bd8886) (w 0x2106291837c907f 0x210e1c1835f0ba1 0xe14422c0fb0ba1 0x210e42182b5108f)) (q (w 0x164a424c16107d1 0xb3416d838b020e 0x142628482528717 0x20ba425c4250b01) (w 0x16c00a482f81ea 0x164c05b80e9016a 0x3b407a80e50ba2 0x109425d45ed8bda))) (q (q (w 0x14b6296851e909b 0x18b228cc6df0a31 0x10940b245378a6e 0x1014022829e8dbf) (w 0x1ba41be484f880e 0x214e059833a90a3 0x1fb625b87ed0675 0x147a42ac3d908a1)) (q (w 0x2cc3f644cb8996 0x215e01d80e88a3f 0x1c8425b485981ca 0xac415783828e43) (w 0xc1c421826090b7 0x864126485d8c56 0xe5e08d839690bf 0x51a0fac11903e9)))) (q (q (q (w 0x4540a64147822a 0x11fe1d6847e829b 0x7ca1cdc11b0735 0x45c0c241f38232) (w 0x61e08b8186830b 0x6220c5c1170315 0x4540a54189822e 0x1c461d487108297)) (q (w 0x1202389c3ad0e25 0xea41f44481875a 0xfb61d483ec87d3 0x107a211c3ab0845) (w 0xea41f5441f8756 0x7c608c81f087d7 0x154a3cdc0690f35 0x46c3e34553822e))) (q (q (w 0xf561d083d48f8f 0x5c2148c24f0521 0xe841eb4171821e 0x11e61d2847887af) (w 0x7720efc11103bd 0x43409a41dd8222 0x105e1d18416826b 0xe4a0b7c10f02dd)) (q (w 0x44c1c843938226 0x1eee03387ba8723 0x2072403c36b100d 0x135408e481d86d6) (w 0x135e26b811c89ab 0x47226cc4d90239 0x1414129411d89b6 0x12de2c484b684a7))))) (q (q (q (q (w 0x135a26dc57309c1 0x15d412944d78aea 0x13862b4850684a7 0x136226fc54f09bd) (w 0x148426844d98a9e 0x1416290850889a3 0x5208ac1150029 0x46c00a41218242)) (q (w 0x45e08b80148237 0x5208cc1190029 0x17dc00a411f823e 0x142630580148a0f) (w 0x52290c6170029 0x173c00a454f8c26 0x15ce30d80148ad3 0x522bac60f0029))) (q (q (w 0x3409740158b22 0x46008812e801b 0xe4a009c013025d 0x9441c8412f84a2) (w 0x4be1cf812e8723 0xe6a1c8c39f0721 0x5843884393874e 0xe6e1d387c682c3)) (q (w 0x20a22c4c4310f75 0x104c22145918852 0x112e22584948b9f 0x64409183eb08ad) (w 0x182e0b285f78ef2 0x1114307c2470919 0x1614267876d0ad6 0x6e00d81488c27)))) (q (q (q (w 0x185e008800d0231 0x1fba30dc4a30c3d 0xae422a4711851e 0x1f1e13a86ee8f77) (w 0x1bba3f7c2230499 0x622414c3cd079e 0x2c3e148618082 0x219604b824090c7)) (q (w 0x111a433c4cf09e9 0xc8423748698aaa 0x21b621384ba90d7 0x114422b81910ef1) (w 0x1fd42a3858490df 0x111a438c62f0c62 0x11ec41f48738386 0x21de134862290eb))) (q (q (w 0x932390c7210581 0x2c069487990ce 0x21f60f6820e90f7 0x21a23fec3d90ff9) (w 0x10a425d48698826 0x2206208845490ff 0x1eba441c5110589 0x63c21148858c56)) (q (w 0x1014444c40f110f 0x221644283849117 0x14f2446c01f0229 0x14142a6453d8a0a) (w 0x14ec1ea454d882e 0x211444244d789ae 0x223e02d80e8910b 0xe3c37387710fe9)))))) (q (q (q (q (q (w 0xc14130477188e6 0x224e07f80e89123 0x222a44ac4150ddd 0x1324224488b852e) (w 0x12a430f4897849a 0x218e04c88629133 0x16d2421c8431109 0x3b408286cb0fde)) (q (w 0xb5c41a47ef820e 0x122c0ac83d4906b 0x1c4431743d58afa 0xb5c2f6837c9137) (w 0x227e1448338913b 0xe5421688a1880a 0x22961b982be9147 0xf4c22481550919))) (q (q (w 0x1054282811d114f 0x1db41978329096a 0x161441a86e30e72 0xb5c23985831036) (w 0x22ae20984b49153 0x17ac31a83511151 0x12d2454c6290c42 0x13842a58473082e)) (q (w 0x18a42f6837d059e 0xcbc40d87390c42 0x22a438886350652 0x1e4a20bc5870e36) (w 0x122c25a854b878a 0x1ce42c186e308e6 0x1c6c1bc82cd1036 0x105c44d84250b0e)))) (q (q (q (w 0x105e45486310c6a 0x105a3c9c4a70975 0x1c6c44e441786a2 0x22a6318889d8b0e) (w 0x18cc388884b0c5d 0x228a20bc4171152 0x17b43f548a3893e 0x22b61ca84049153)) (q (w 0xf5220bc351082d 0x94c29d85830dc6 0x122c1e886ee84a7 0x160c3718473114e) (w 0x10121e8c5850eda 0x1d821eac419052a 0x30e1a483110186 0x94c16985ed06fd))) (q (q (w 0x1c6c310862908e6 0x14ee1d7843b0b0e 0x18d429d830f0c65 0xd4c1aa84170c4a) (w 0x17ac314811c8a77 0xafc01982908bdb 0x17b2019c38f0586 0x122c1e783cd0a0a)) (q (w 0x1b8c310862908e6 0xa461a983550b06 0x18a416982d704a6 0x11cc1a983550c42) (w 0x14ec148862c84a7 0x189418786330c6a 0xf443184291882e 0xc3c31982530522))))) (q (q (q (q (w 0x1884314835506a6 0x105c31286350bd6 0xa2413780c284a7 0xcc1a5862d114a) (w 0x18a4270850d06e6 0x189419783290c42 0x18942e883551132 0x161c2b0851308ba)) (q (w 0x94c20b84730b06 0x189418786330c6a 0x131429f4033882e 0x109c44c84ba8187) (w 0x99c3b042538c4a 0x18ac1888291900a 0x1094202829d052a 0x12d420882bd094a))) (q (q (w 0xe3c22e43cd88e6 0x158439c83cd0c5e 0x18b41cc85831036 0x1894319847304a6) (w 0x105c3128033061e 0xcc44e42538c6a 0x22aa019c2530c62 0x9fc1e1425388e6)) (q (w 0xf46389820e879b 0xe5445682b1109d 0x122e0608242882f 0x13d412644e18306) (w 0x14ee04a820e8a1b 0x219229fc41108b1 0x9f442e45ed8132 0x1fbe3f785d0900b)))) (q (q (q (w 0xb44432c4150885 0xbec17a8884913b 0x1fbc1c248a58706 0x12dc27f88a50c62) (w 0x22be31a80330c4e 0x189c457835b0ba1 0x1c8c42148b18066 0x6d41e2853e9167)) (q (w 0x1ce4126848d096a 0x160c40d84ff0dc6 0x4142da8223096e 0x210c12a825706ce) (w 0x189c45980ed0702 0x18d431984730066 0x9f41c441058696 0x17441af88850a7f))) (q (q (w 0x18c425b84ff0fde 0x18d445888af020a 0xe22082c0330c4e 0xcc3138105100a) (w 0x109c1ed886e8fdf 0x3ec1b343db84aa 0x95c12a88b1100b 0x22bc3f7810510ba)) (q (w 0x1182019c0330c4e 0x70c224410583b6 0x7ac10647ef85b6 0x22c6252882a915f) (w 0x101420782b9110d 0xa5414e8290910f 0x174405d83490622 0xa4625282bd0c56)))))))) (q (q (q (q (q (q (q (w 0x22ce41180bb0ba1 0x213431882d710a1 0x189c148834b094a 0x22d41a18822916b) (w 0xf5a148c6250522 0x9e41a983550a7a 0x111c1be837f02ae 0x161c3b6871b0886)) (q (w 0x18c416b84130b0a 0x188431483af10da 0x14f631780330906 0x117414484ad07e9) (w 0x22d62e880bb0692 0x2ec45bc0f901c9 0x22e616c85930ba2 0x1c6c45a837d0c4a))) (q (q (w 0x206c2c385610a86 0x14f4316838f0b06 0x18cc44c862f0c4a 0x22cc14886270c4a) (w 0x8c0a342918c4a 0x7dc0fa453d8786 0x51444cc2130422 0x1ff621387fc916b)) (q (w 0x161c38d88b906f9 0x932459c34b1166 0x22cc14848b9842a 0xb0a148c6250c4e) (w 0xf52459c0eb009a 0xf8c13043d5894a 0x22f619187b09177 0x22e245fc3d9107e)))) (q (q (q (w 0xf8c3d848c1836a 0xf7c3d848c384ae 0x2316216839887bf 0x231e12b82830f61) (w 0xe22423c8470521 0x221431588c7108a 0xa44312884706b2 0x136c0b742918066)) (q (w 0x158422e416f89aa 0x211e1c788458b06 0xdf4429c8531045 0x2134464c63105ae) (w 0x133c2c385230a5a 0x232e313829106a2 0xed2466c1e90425 0x75c22148cf878a))) (q (q (w 0x1ce4294876d096a 0x89c24c41d78a4a 0x234e05980e491a3 0x232c46ac4a70c3d) (w 0x235e1f088309197 0x221246cc18d03a1 0x174246dc25704b6 0x104415c84430716)) (q (w 0x1ffa1c5c4cf0aa2 0xe6413884050016 0x22941ec84190562 0x9fc44288db084a) (w 0xe2c3df861e8fff 0xaf43ff8631078a 0x221421683b910b6 0x236c31587b104fe))))) (q (q (q (q (w 0x11fa1c5c8cb0066 0xee63dc83e9024a 0x1ec413f87ff0716 0x236c01982bd0c56) (w 0xd4444d438b9196 0xa461c586270522 0xcc31583df1085 0x1f421efc29111b6)) (q (w 0x160c29a83b1078a 0x18cc1ef862d071e 0x236c019838b0c5e 0x3cc40e42918522) (w 0xf7e23e88d08717 0x1ffe20e81cf08b1 0x1b32421c4390975 0xad413046cd8a1e))) (q (q (w 0x232e0f58240914b 0x228a2e7c2d70b9d 0x173c221862f0822 0x18c42a8852d05ae) (w 0xf141ec84cf0b0e 0x189c1a882910066 0x1044451889a8b9f 0x14b424a8471096a)) (q (w 0xa4426785870aee 0x173c31383510066 0x189c1a888c88b9f 0x161c29684cf0a46) (w 0x10141c683b09147 0x10941fe83390512 0x228c1f1889b093e 0x189c1a880330522)))) (q (q (q (w 0x160c29a85870a5a 0xff61e285cf0c5a 0x127c21284671141 0x161c29688528b9f) (w 0x133c29182d706fa 0x173a429c62706a2 0x18c444d829106a2 0x11c425a841110a6)) (q (w 0x15dc29683fd092a 0xd4401984cf0b0e 0xce14888130c4e 0x83a1fec5550891) (w 0x20141c4455583d6 0x95446d827d0706 0xc3c019829110ba 0x3e407340338522))) (q (q (w 0x18c073429180c6 0x20160c781848b9f 0x9a4316838f0761 0x214e46a84ba9027) (w 0xcc31188130c5e 0x18cc2c18535078a 0x11d40a786ee9137 0x11144088443054a)) (q (w 0x104c43883b3096a 0x18bc3168631071e 0x226c21784330852 0x160c2a885770a6a) (w 0x17ac3108629099e 0xf1431980330c46 0x18ac19087b088eb 0x93223ac475092a)))))) (q (q (q (q (q (w 0xc8413048718882 0x11d623a86269137 0x17e02f80590ec1 0x125243bc03310ed) (w 0x10bc42948a18506 0xb2a429c0330c46 0x149c1bd48a3807a 0xa2441782ca8a4f)) (q (w 0x98c0b2841107ea 0x1fac29b84290c56 0x150c1c780330c46 0x14de31a862d1036) (w 0x14dc409848508b9 0x14d41c780330c46 0x18d431685830ac2 0x12141d845378c66))) (q (q (w 0x14dc166837908ba 0x14d42678523071e 0x18d431685830ac2 0x214c43b862f0c66) (w 0x13121bcc4750c4e 0x52410844758382 0x14142b284788a6f 0x204e45486268acb)) (q (w 0xb742b2c31b0ac9 0x104c0eb8811096a 0x1884314842f0c5e 0x1ce4294876d0c6a) (w 0xcc31184bb0a4a 0x21dc316863108b6 0x189c1bc88130c36 0x149614d82ca83af)))) (q (q (q (w 0x164c217805f0ec2 0x17e16682e504d6 0x1f62294c5650969 0xdf22b2c1eb0ae2) (w 0xcec059805f1046 0x18942c3852d0626 0x189c0198623061e 0x75c02fc63106f2)) (q (w 0x158c1e584d883af 0xc6c16e84790886 0x15dc40884b50a52 0x18bc20984cf0aa2) (w 0x18a443b862d03ae 0x116c31385eb0c42 0x75e409863106f2 0x12d42a884850885))) (q (q (w 0xc6e2098579099e 0x203202fc6e900bd 0x133c2a8844305ba 0x18a402f862f0826) (w 0xf1c19785eb0c42 0x189c40988770c5a 0x114202fc1d70c62 0xba43bf41d78566)) (q (w 0xbb41f1886e89b3 0x115a2b1c42904c2 0x21fc311457182c6 0x17da2bcc61b0066) (w 0x75c43745938566 0x164e2c9816483af 0x17e02f857906f1 0x1e6a1bcc2b10f5d))))) (q (q (q (q (w 0x188c05d80eb0622 0x17441a886250066 0x98202fc62700be 0xadc130457984c6) (w 0xdfc43884908bd7 0x133c38d86e309ea 0x1122248c5870b06 0x2d407145f78a56)) (q (w 0x236c39783888c37 0xce31580330c46 0x17a314c1ef0481 0x174402f80fb0066) (w 0x17e19182608067 0x2252316c4a10f61 0x136c0b8463188ee 0x5f4121476189aa))) (q (q (w 0x1e6e05a85f08eff 0x912406c2230c99 0x2dc3cd481182fe 0x204e0c182448f37) (w 0xb2a264c4c90f41 0x6dc26a482f80d6 0xd7c1ae826090a7 0x21b243bc38310e3)) (q (w 0x6dc08e48a98946 0x4c00885f09193 0xd7c2e948d18c86 0x234600688d091ab) (w 0x90a46dc1cd035d 0x6ba46ec4a702fe 0x52c0d948df889e 0x154c0d948e18f16)))) (q (q (q (w 0x25c1a445538362 0x2e407d80e691c7 0x32c06385f091cb 0x101c159829e91cf) (w 0x1b5c1d948e9881e 0x234632188d08daf 0xe5645683951111 0x22260f3847d08dd)) (q (w 0x8fa456c02101d1 0x1252475c243012a 0xee43d848bd917a 0x23b60fd81f28773) (w 0x662477c3470975 0x8643bb48f1899a 0x1e34188877a91e7 0x23d6033806d00e6))) (q (q (w 0x23d407588ef0ef5 0x32c135860291ef 0x23dc47a80eb0f22 0xc7c45247918caa) (w 0x8ac10748a58692 0x23de115810a91eb 0x23e60d980410aa5 0x1b447dc3110f19)) (q (w 0x23f621b877b00ce 0x177247fc0cd01d5 0x23f4480c0eb0176 0x1e463c884370ef6) (w 0x1b407580cf0ca1 0x240e3bd879106da 0x23f43d288ff0bf5 0x1e441b6877b1206))))))) (q (q (q (q (q (q (w 0x17ec02080ea91fb 0x1e441b687a50366 0x23ea3d2c9030ef6 0x240c3bd87a500ce) (w 0x3243c647a591fa 0x45247dc77b019a 0x240c3d2877b0622 0x1e9648188fb0ea6)) (q (w 0x6ca47ec1410421 0x1e9247fc117022a 0x9ac47f49038eb2 0x1cc48180cd0192) (w 0x17fa481c7a5086e 0x3ac0218905812e 0xdac481826b00e6 0x2412483c7a50f22))) (q (q (w 0x1e9403980eb04d6 0x24163c8836b1206 0x7d40fc80ad0215 0x1d4410584bb08d6) (w 0x23840d980b7001e 0x6bc044802b04d2 0x98c07487a3086e 0x1043c5826b120e)) (q (w 0x1e9403980eb120a 0x1a4a0fcc79106d6 0x1b540e383b5078e 0x93411284f50022) (w 0x85447b810b0d2e 0x6d404481f9041e 0x1e2c47081af0262 0x241405b80410366)))) (q (q (q (w 0x241c3d1870b04d2 0x1cc07480eb01da 0x240c346826b086e 0x7e63d2879106d6) (w 0xb2c134804511c1 0x25c393446b886e 0x16fa385c0e501d2 0x2543e1475181e6)) (q (w 0x1e9607786e48f23 0x23de072802111f5 0x201620788050809 0x1c2c07280cf0be9) (w 0x1c2c3ad806f00d2 0x125a385c0e911ee 0x9f445248f787d2 0x33407348a58596))) (q (q (w 0x334064856891f7 0x7d410749038176 0x22640a4812502ba 0x241e0dd8196920b) (w 0x1d2c05b836b0bb5 0x32c32a49099206 0x25c48489030e96 0x10bc3c9474b84d6)) (q (w 0x24263b486b49207 0x65a299c1bd0a65 0xdac2ce490b899a 0xdac312490d8b3e) (w 0x9a435346278c4e 0x217e0dd885e921f 0x244631f836b0c79 0x1a52313c1f90c4d))))) (q (q (q (q (w 0x196a489c6a306d6 0x1d2c07549158266 0x1d2c480877a8e97 0x24041b685d89203) (w 0x1d2c3bd80eb0176 0x240613282608e97 0x90a231c56108c5 0x1e3c3bd84a901be)) (q (w 0x1e32385c74b0e16 0xc44385803d0042 0x2262385c77b0e96 0x12323bdc905003e) (w 0x12a4121478d88e6 0x1d2c164870a8f1f 0x12a42fa49178976 0x1c2c03780690e4e))) (q (q (w 0x245c18887278e96 0x246e0f687c29233 0x14e426681b90335 0x18c486804d076e) (w 0x189c099874b0e16 0xe3c04c87c31222 0x1e5c39684a31226 0x1bc0fc89190f2a)) (q (w 0x245c393874b0e16 0x1294253872c83f3 0x1c2c134891703f2 0x11e0b6804683f3) (w 0x21ba29cc1330d39 0x10a4176862784fe 0x1c2e1ec83c285db 0x1cba393c2cd0ff5)))) (q (q (q (w 0x7e2396c38906ba 0xacc207474b870a 0x13940ce4795880e 0x4cc39a47978266) (w 0x14e629c863e8e6b 0xa5614a83590691 0x6123fdc0b901c9 0x49447b490d8252)) (q (w 0x109420d840691ef 0xe2406a83669223 0x9fc3dc49138706 0x7c40bd8911085a) (w 0x1f9c24c81f70c2e 0x12541d4846f0132 0x6ec222417b8976 0x44006852083e3))) (q (q (w 0x342fa49118d62 0x91248bc6590022 0x3a248cc0cf0952 0x4540d6491d80da) (w 0x247e008800d022e 0x6bc0d6803b1119 0x245e0098916911b 0x90c11e84a303e5)) (q (w 0x248e475888c9243 0x90a48fc013123d 0xc7c18a49239246 0x21ac38949258686) (w 0x10ac0d6471388de 0x115c15b8778924f 0x31c075492988a6 0x149e293848e9257)))))) (q (q (q (q (q (w 0x24b6109809501c9 0x154a497c0fd111d 0x176a498c1b302ee 0x12a41a4493386a2) (w 0x24de2188792926b 0x6aa49cc1f7047d 0x1a0a0aec16302ba 0x180a49dc2d905ca)) (q (w 0x24f632a80cb018e 0x11ba49fc14100e9 0x16ba4a0c4b90736 0x16fa4a1c5e90666) (w 0xfaa4a2c6970666 0x1f3c22b43eb84fe 0x25261a8837c928f 0x4ba4a5c50f0581))) (q (q (w 0xafa097c4c50a62 0x2d4072494d851e 0x1840338014929f 0x1b4075495180da) (w 0x254c188811692a7 0x12ea4aac17d019e 0x14724abc0eb0352 0x84a441c3391106)) (q (w 0x129c4744959827e 0xc2413048e98862 0x15402d874e92b7 0x257e11c84ba92bb) (w 0x3aa4b0c0cf0f1d 0x1d407549638042 0x259e239868492cb 0x16aa4b4c4730d81)))) (q (q (q (w 0x1f6c1b3496b88e6 0xe3c322496d870a 0x12ec11d81b292df 0x12e40d1893892e3) (w 0x24e63a285b28347 0x1bfa474c17f11d1 0x5fc20746ff8862 0x95412b836692e7)) (q (w 0x25de49985dc92eb 0xe224bcc9750709 0x50c0d8497b859a 0x1740d5497d8042) (w 0xf0a02ec1c90272 0x4e625384a30726 0xbde17b82fd04c1 0x102c204849f0731))) (q (q (w 0x55415387c692ff 0x55622284b50886 0x923e3c0ed12f5 0x472012c27b002e) (w 0x9603e802509a2 0xdf2268c25b0601 0xf40c5497b85ae 0xf1c22249818362)) (q (w 0x114a4c2c1bb1307 0x1c824c3c3d9084e 0x1402390c36f051e 0xe0a4c4c37103f2) (w 0x10ac25d498b8f9e 0xcf6147833c931b 0x263e18a800b04e1 0x13522abc4130aad))))) (q (q (q (q (w 0x86443c44eb89d6 0x1bcc2c2499181e6 0xa0c02f46f3871e 0x17e1c487db070a) (w 0x7ec234809903e9 0x95c12d83029327 0x22f43d889958706 0x3240668114932f)) (q (w 0x266e0fd820c9333 0x6b2221c5510885 0xa14015499d807a 0x11ae035846a933f) (w 0x5ea4cec99d0361 0x25c4075417b893e 0x32c063874e92e3 0xbb24d1c0eb1343))) (q (q (w 0xf9449442ed84aa 0x192416b863a934b 0x249604b8924934f 0x2122210c3ab0841) (w 0x10941ea48498752 0x1d5e218875687ab 0xa5242ac42710a9 0x129c2704295894a)) (q (w 0xbe617c87fe89c3 0x222230bc0130c2d 0x12e409c47ff8946 0x222612c88c28273) (w 0x22d2445c4a51115 0x10dc47048b58016 0x11ae004846a9187 0x17a1cac49f0729)))) (q (q (q (w 0x48c4d2405f8752 0x105e24f841691c3 0x18c244ac3a31129 0xe8441446318746) (w 0x25ee1b6897a9053 0xe52445c42f1115 0xdb441a4395885a 0x1c461b78710906b)) (q (w 0x245a20bc42d082d 0x120423749178cb2 0x4fc44c448190d6 0x21ee004887a90d7) (w 0x17624d2c2971149 0xa7a4d4c58d05b2 0xeac42749ab855e 0x114a427c3a704ba))) (q (q (w 0x1d9a4d6c3a90756 0x1d9e2158141026e 0x22324d7c1ed0425 0xf341f649b18082) (w 0x14ec07243cd8786 0x19c05b80e687db 0x26d625084ba9367 0x96c18f83030705)) (q (w 0x30c1eb49b784ae 0xf5e1ec84968187 0x26e6108813f0229 0x26ee2cf82db0cf5) (w 0x83a4dec0610e19 0x108a4dfc49703f6 0x1b22211c4070f2a 0x23fa3cac6bb078e))))))))) (q (q (q (q (q (q (q (q (w 0x4c2b949c18026 0x270e35a800d0022 0x27164dc853b0eb1 0x249a4e3c42b0f25) (w 0xa1c016492782ee 0x272e21287929393 0x1c4a4e6c4a3047d 0x11cc358471383d6)) (q (w 0x11cc48849cf8d6a 0x3400880130ae6 0x1bf403e49d1939e 0x44009811a8dfb) (w 0x185a4e9c3a7001a 0x4c08a49d583c2 0x2766190847e93af 0x12ea4edc4730d89))) (q (q (w 0x11cc32649dd8862 0x216c15049df8c96 0x278e19183b893c3 0x248a4f2c3c70919) (w 0x248e253817f0862 0x279e25480c50691 0x231620588c50819 0x8f24e6c1eb1399)) (q (w 0x11d428549e9817a 0x27b6253882a93d7 0x101a4f7c01f0421 0x8324f8c4230322) (w 0x128c12049f38282 0x161c28982c493eb 0xd5c1ac857893ef 0x13d436a83b08af3)))) (q (q (q (w 0x27ee07d85ae93f3 0xe224fec1f90712 0xd742d749ff81f6 0x7e42e189fd0e5e) (w 0xd641ab87aa93fb 0x7e41ad85ae8f57 0x45a4fec9fd0fae 0x18ea500c013001a)) (q (w 0x1a22501c67f0266 0x14f2502c67b051e 0x281e1ec853d884e 0x1faa504c04f0d09) (w 0x19542dc8a0b8666 0x282c2e54a0d83f2 0x1422505c1f90d46 0x1a9c0088013001a))) (q (q (w 0x24460098910941f 0x139e0cc84e70581 0x1af2485c90b096d 0xf0a508c64d0266) (w 0x17c24e4a13884e 0x285607f805f8932 0x285e1d683a90929 0x26e243cc21b10f1)) (q (w 0x18446d4a198ed6 0x286e07f838891b7 0x14123d6c1290f59 0xb744324a1d86a6) (w 0x287e0b683f890cb 0x142a0b8c03102e1 0x66a510c35506a6 0x205a0b8c19702e2))))) (q (q (q (q (w 0xd5450e4817865e 0x4be239812e943b 0x392511c0b90521 0x289e05c8a2581f6) (w 0x39a514c2211129 0x151c1fb4a2b80c2 0x28be03581ae945b 0x28c6038813f0361)) (q (w 0x209a3e9c0b70fa5 0x63c4944827852e 0xa4c2054a33930e 0xbc41c44a358832) (w 0xe141ae82f6946f 0x159c23c4a398712 0x159e172894888f3 0x251a1c8c5310721))) (q (q (w 0xb94223453187c6 0xd161a2840e928f 0xe1e08082ff070d 0x103c3c380411149) (w 0x6340c8840a8f0f 0x115c20e88ba914b 0x59c41e441d88aa 0x20f609b821082cf)) (q (w 0x179a45dc1090709 0x86c2e9494988e6 0x1e260dc87889477 0x1b1a245c17d0915) (w 0x6fc12648819102 0x28fe035878a947b 0x5ee234846d02f5 0xaa520c0710365)))) (q (q (q (w 0xb5c2d44287850e 0x19e249dc93b0b36 0xdec1bf835105b2 0x165410c858a9487) (w 0x291e0e281ae948b 0x20342db4a4982e6 0x4dc0d845cd8b9a 0x4450041c98392)) (q (w 0x24463588910901b 0x28062d6821b0b29 0x832419c1bb1065 0x14ac4bd4a4b822a) (w 0xd442ce452b9066 0xc0615a8300949b 0x1c0a527c8670ee5 0x232238ec97b0e3a))) (q (q (w 0x8842624a518a0a 0x295609e821094a7 0x93409882150421 0xaa42a64a578336) (w 0x1c0c2f242a9896a 0x29662628a208a9b 0x292a52dc1fb0c2d 0x7941074a4b8232)) (q (w 0x6ec43c4225844a 0x297e16b886894bb 0x163228cc5190671 0x11f424c4a6181ea) (w 0xc94055447d845a 0x28ee51d85e8864b 0x298e31d821b0d0d 0x2346468821b1385)))))) (q (q (q (q (q (w 0x4400680130a9d 0x6e0af801a94cb 0x12f20afc3510d21 0x63440644bd8826) (w 0x1afc4f286c294cf 0x27943314a698d6e 0x5aa4f2c65b0cbe 0x3cc2e4416b8262)) (q (w 0x4400685fe94d7 0x1ab45324a6d8026 0x16f4199868694cb 0x29c616b86ea94df) (w 0x198a536c68d14d9 0xccc2c54a738666 0xdf453782d90b5a 0x29cc2dc4a7586f6))) (q (q (w 0x29de1a88a7494e7 0xdf453782d70dc1 0x1ba6374837106f6 0x29dc52689451485) (w 0xb642d54a4394ea 0x1fa43624a758d0a 0x2264011890494ef 0x29dc3634a7990c6)) (q (w 0x274437386a694ef 0x78453289c313aa 0x16a44b586e69387 0x252a376c5ad0dda) (w 0x275a4a5c52305b2 0x1bda4e8c011001a 0x12b422149d5878e 0xf1c41c8835099e)))) (q (q (q (w 0xf74494444385ae 0xff61e383fc93af 0x1e824b4c41312d1 0x104c2bd4a6585ca) (w 0x29f608b840e94f7 0x251e2d689470d8d 0x292a53fc00901a5 0x2dc39e4a818532)) (q (w 0x27be4f78a4a8e7b 0x21f407280e9016e 0x23ee02a88fa90fb 0x2a0e52581450421) (w 0x3a2542c4731071 0x25c3a74a8792ba 0x2a2e01f80749513 0x16aa546c94f150d))) (q (q (w 0x5a44e44a099412 0x205621388149393 0x203a316ca170c59 0x10d438a480f8946) (w 0x236e21588da8e2b 0x28d24a6c36f1299 0x10dc5204a35885e 0x1f4e07c87d29483)) (q (w 0x27d24dfc227137d 0xdb440b49f583c2 0xdae1b5856686db 0x1c4a2b3c259118d) (w 0xe8406147138946 0x5be087816e8187 0x14c2097c113025d 0x26b43b2453184ae))))) (q (q (q (q (w 0x1076095841c8ecb 0x9240bc36f13ed 0xdbc19e4025821e 0x4be1d2812e867b) (w 0x1342463c2d90581 0x259c37344d184ae 0x1bb2373c6830cfe 0x1a408c46ed85ca)) (q (w 0x37c01189a293ef 0x2a460c7880c951f 0x622540ca810691 0xfb44f74a93831a) (w 0x27be07280e90076 0x2a0a54ac4130d3d 0x10bc14f4a9787da 0x260a14fc8c5080e))) (q (q (w 0x10d41e648c58826 0x1fa43ca43cd8282 0x5542464a998dee 0xe244cf80b082ab) (w 0x267e54c8a768163 0xc5253bc4310b01 0x250c2ee4a99936e 0x25fc0d082ca9287)) (q (w 0x8c0a44a9b8862 0x2a76189874e8293 0x20324c0c9810359 0x104c4a34a9f82e6) (w 0x1baa4a3c6c70d86 0x1bb62c186e30dda 0x1e324cec1371339 0x1b842b585cb078e)))) (q (q (q (w 0x267c26783330db6 0x108e08b84228db7 0x17242e28a850b95 0x2a8e4cf8aa18446) (w 0x2002552c0f512a1 0x1c4c24088af034e 0x128c0f5839b1282 0xe5c4fa8480834f)) (q (w 0xe6e0f584a30fba 0x22be21b89b50ca5 0x10e24a0c81d0ca5 0x194214cc29d0532) (w 0x1f04496429d886e 0x2a8436d47c187da 0x7a43e1492d86e2 0x1b6c514861293eb))) (q (q (w 0x16c42dd85cb08e6 0xca419786e10dba 0x16c61b8892d0666 0x1f0a2ddc8590e9d) (w 0x1b6e40181eb034e 0x29cc55145b18b62 0xb2c0c8876e8dbb 0xa6c03581af12fe)) (q (w 0x2502370c4310302 0x21662d886dd061e 0x216407687c10b75 0x16fc11189d48b77) (w 0xa744da83510d1e 0xa763f5865f14e2 0x3a407280971549 0x1b742dd829d01da))))))) (q (q (q (q (q (q (w 0xa762d88a730b62 0x16c60768aa501d1 0x16ee2908a850a11 0x208c06580e10dd9) (w 0xa744fa85bb0196 0xd2414c84ba81c3 0x1a4c1a580c10952 0xa6640e87eb0bca)) (q (w 0x3d42f287d30b51 0x27d4070854f0532 0xa6607e874481c3 0x28fc52489c30479) (w 0x15c37384371012 0x1bb4538856b059a 0x15e0be84cf0dd6 0x16ec3b58215133d))) (q (q (w 0x16c202bc0e100ae 0x38402b80ed0e8a 0x1ae442386be80af 0x16ee4ed86c5126e) (w 0x1f0a02bc0e100ae 0x19c444a40e1820a 0x13842ec41058c1a 0x111453d81051206)) (q (w 0xb5c24484870442 0x6ec384870306e6 0x13d4019832f0652 0x27d43a784cf0aa2) (w 0x182433786ee8c1b 0xe841e383d3082a 0xddc0dd8449088e 0xcc19783290c1a)))) (q (q (q (w 0x1b121e9c4cf0aa2 0x157c1e989db01c2 0x260a070c0571036 0x185433a86bb13d6) (w 0x1214239896910ca 0xe961978329074a 0x1e5436084130c25 0x11d4510825287a7)) (q (w 0x83c10a824d14d2 0x44c128839f03b6 0xe941e9845d08c2 0x15ac2a884f5065e) (w 0x206c2af84cf0aee 0x229c0824113926e 0xca41d28a7b096a 0x15dc2b58551065e))) (q (q (w 0x24dc1bb8375099e 0x15c07085bb0226 0x46c3898a4a80af 0x15e36d805681c3) (w 0x111432785f31129 0x13d438184890442 0xcbc19484cf0aa2 0x18440541058376)) (q (w 0xa5c25288e28227 0x84c04c889886eb 0x14d43af865a874b 0x15c1d281310b06) (w 0x196a1e9c0570cbe 0x1fac2a884b3130a 0xb843184415899e 0x1b4441c89830892))))) (q (q (q (q (w 0x133c2a883c70d9e 0x142222ec5830a6a 0x17842d287c10fa6 0x2754110845c88c3) (w 0x3b407a846108bb 0x15c01981bb082a 0x20744578650882b 0x1172221c65b0886)) (q (w 0x1692125c9d50496 0x110c07a824b0226 0xa7402b83d3082a 0x1182125c0570cbe) (w 0x3b41bb80f507fa 0x92c01981050376 0x11d445c410580ae 0xe7c098850b0422))) (q (q (w 0x1b441d8875f10ca 0x196c2d883c70d9e 0x160c27a85510a6a 0x4141978329099e) (w 0x15c1e9824b0626 0x42a02bc0570cbe 0x154075410580c2 0x9040f481168497)) (q (w 0x2e42b4429d8486 0x116c4824377818e 0xa5c217880487a7 0x110e064874e882b) (w 0xfdc02c8289008d 0x297c1c786870fea 0x251c36180490826 0x15442a185e909c2)))) (q (q (q (w 0xe6c36484cf1036 0x18d436381bb0d7a 0x11c4fa8572808f 0x22ca023c0570cc6) (w 0x144c3ac868705ae 0x15c36380470b0e 0x15c34b851f008f 0x12602b869706a2)) (q (w 0x1221cdc047019a 0x15c1cd85730192 0x32c2b94047808e 0x71c5364049818e) (w 0xc5412b82708737 0x1d4c034856507ef 0x228a22ec00f01d6 0x27d43a74461808a))) (q (q (w 0x1d92244c45d090b 0x1386433824d036a 0xfac3b582150612 0x10ac3a788cd026e) (w 0xfae22e80470912 0xfac22ec00f1209 0x157e1108a3c8913 0x1022244c7530911)) (q (w 0xa6c03582cb11be 0x9322ddc1810856 0x142c28288c914a6 0x133c27a87f1051a) (w 0x195c32785f30cba 0xfac019832f0652 0x20bc328428d903a 0xb343f887110512)))))) (q (q (q (q (q (w 0x10ac32e835110a2 0x18261f58047051a 0x141424388c90499 0x1fc442882a50552) (w 0x133c2bb84f506a2 0x17cc40e832f0652 0xfbc21d86570c9e 0xfac3048033008e)) (q (w 0x121e0e5899c854b 0x12243048a770549 0x12261f58a78854b 0x46c09081190901) (w 0xa34244891b093e 0x8542704121854a 0x2641d2820f02c2 0xa941f5874f0612))) (q (q (w 0x2a7402381210856 0x4dc0d64121854a 0x194a0b0c42b0396 0xa72090c3eb0242) (w 0xf4075428d8efe 0xa962548243053b 0x12a414684850242 0xa04138428d8242)) (q (w 0xfae43189048503 0x264107428d851a 0xc443a9874e8913 0x4841878121051a) (w 0x4ac0e889ac8243 0x4840658484851b 0x268409044e187d6 0x1824255898c8c13)))) (q (q (q (w 0x110a270c04709c2 0x4842708443819a 0x1e1449b848489c3 0x13840238425094e) (w 0x117622e81210732 0x3c22e85bb07ed 0x2a241cc84e1008e 0x45c1a2445d8242)) (q (w 0x117425287850622 0x48402384e1084a 0x2dc3a743458732 0x104400848088bb) (w 0x128c40780970e9e 0xe5c1a2812103d6 0x2cc1a887ec8903 0x110c24086530242))) (q (q (w 0x212c02341218242 0x162a090c3450242 0x4821a2c0f501e6 0x32c1bb44819046) (w 0x1216076885686ef 0x48424287910e9d 0xc7c1b044858902 0x3a40308a6089c3)) (q (w 0x120407685b1016a 0x223a090c4850242 0xee2240c1f90202 0x99c50b81f91316) (w 0x9bc1878343060a 0x34c07d80e8890b 0x16c6005800903f2 0xc8425d844b0f71))))) (q (q (q (q (w 0x249418a82390706 0x99c2d887d90426 0x121450b80230042 0x258c0fc800b04de) (w 0x112e38985548473 0x4fc03884370aa5 0x6cc0b18a9e80e3 0x8c44c44858362)) (q (w 0x258a2a9c30f0016 0x1b922a9c553019e 0x16ee11183c713f2 0x112e075844b0b61) (w 0x16c62a985b101d5 0x1826347836f0cfd 0x8e41cb80210895 0x1dec2d8444b8aa6))) (q (q (w 0x257c109460d8016 0x10e407580e9151e 0x32306c60d04d6 0x1eb40f0823502ba) (w 0x16c430689b912b2 0x112c01080eb1126 0x8e4005800903f2 0x183413587c48c1b)) (q (w 0xdbc341460d8aa6 0x8c3ec46138d26 0x18d601085b10c63 0xa7c33fc25b0629) (w 0x13ec3b689830822 0x1e7410a8235049a 0x129c47482110426 0x12042d88a8f01da)))) (q (q (q (w 0x182430980eb01d2 0xe6413580210f92 0x2c004860d0c6a 0x164214fc5530472) (w 0x7e412e87c50542 0x157425f42a18012 0x12fe2ce86950ee6 0x221425f836f0bb1)) (q (w 0x19fc0ed87c903f2 0x8d430b816104ce 0x84c3d6821503c2 0x2a3c07680ff0422) (w 0x3a42d884810172 0x112c135802101d6 0x154c11c800b0542 0x16c20b0c1f9053e))) (q (q (w 0xa7c0b089cb0042 0x334399416184de 0x10dc03988fe83c3 0xf1c11188968473) (w 0xa8623d87b8853f 0x1cba050c0a101b9 0x268c2ea444b860e 0x1d3c03480eb016e)) (q (w 0x165a240c1610626 0x57411944bf8dca 0xe2407d89748aa7 0x9c40fc855d8706) (w 0xc3c0b084810b23 0x183613e82708b63 0x120624081610b62 0x1b8c2a8857702a9)))))))) (q (q (q (q (q (q (q (w 0x1fd419685450a82 0xe3c20983c70ee2 0xcb6131895a82ab 0xe3c2bb86d5106d) (w 0x16c630683828a8b 0x1d02129c54504a5 0xa944824545819a 0x110c188874f0ea6)) (q (w 0x218a306c48102c2 0x5843a780970eb2 0x19fe19083b88c6b 0x7640c8897f0955) (w 0x1e2c21b84bb111a 0x10c02089050202 0x1a407589a301d2 0x5840fc8635001e))) (q (q (w 0x1d7a0ecc60d0902 0xee231ac4f50daa 0x1b460fc899704fe 0x1f2431a823d097d) (w 0x4c40d280ed0da2 0x26f410a80eb01ca 0x218c24480970426 0x184c1fb83090132)) (q (w 0x18340ec87c50c12 0x7660b081f90902 0x12062c983a903ad 0xae443783a90c15) (w 0x12fe214826302ca 0x164e1d483ab08a1 0xb2c3e1886313ed 0x164c3cc83790f46)))) (q (q (q (w 0x584177842904c6 0x7e22c9c1f903b2 0x9fc138460b8706 0x1b461b786528c6b) (w 0x164c0b0860d0b21 0x183618287ce8b23 0x164c2c882fb04e1 0x7660b081f903b2)) (q (w 0x14922c8c2230e55 0x9a40ec452580d2 0x10d454583488b27 0x49c11946d58972) (w 0xf041308211025a 0xd641ab834104ca 0x110c07280ff0c16 0xf060ec816103f2))) (q (q (w 0xe0c1ac83571201 0x7640fc83c1142e 0x188c1b786248783 0x1b4636885d88db7) (w 0x1d2236ec93f0425 0x1b9e4d181eb0196 0x3ac00780990db9 0x404492831f062a)) (q (w 0xf040ec816103f2 0x7e41c4860b0b26 0x3ec37386d08dbb 0x58436e83130f9a) (w 0x1bb62c983c103f2 0x3ec37684a30da1 0x164c1e086dd03f2 0x1f321e0c1f90712))))) (q (q (q (q (w 0x39407480970076 0x17641b785da8b27 0x1b46487844a86df 0xa360fc828d1315) (w 0x1b76266819b0c3d 0x171c2d385910c5d 0x198c36e855b0f42 0x18b4146865f0f3a)) (q (w 0x2264098813d077a 0x1b541a484a9094a 0x9a41828753007e 0xe0407f83110e9e) (w 0x394026808301da 0x5840fc844301d6 0xfe0ec83c1059a 0xe14146c0fb06dd))) (q (q (w 0x164601f83bd83f2 0x16420b0c1610b25 0xf040fc81610702 0xfe0ec8269007e) (w 0xfa0b3c16714a9 0x1b441de8591861e 0xfc1e083af03f2 0x16440b0459383b2)) (q (w 0xf040fc85930702 0xebc1e0803f0da2 0x12f201fc1f903b2 0x273c35386a9078e) (w 0x12fa0b0c6ad0d6a 0x9a40b241d984d2 0x278c3dc43c18572 0x10242308184897b)))) (q (q (q (w 0x4a415882b90f7e 0x10bc191847f04c2 0xc8e01f86368253 0x16dc0e182db053d) (w 0x18ec32686450b2a 0x404076803f0c92 0x3ec2f2447f83f2 0xb6c26444bf83f2)) (q (w 0x16bc2f181c30f4a 0x16462f285d90b1a 0x9821a1c34301c9 0xd641ab835b0bbe) (w 0x181a1abc1f90c16 0x3b41c443598eb6 0x182c438836e8b27 0xdbe0fc83570f8a))) (q (q (w 0x13419189150335 0x181e25c84a30596 0x182e38781330bc1 0x29a425a84130bc9) (w 0x7e407f85cd01f6 0x182c2e9462d807e 0x18b4238846f03b6 0x13bc39c86e30c0e)) (q (w 0x13d427b84f909c6 0xe5c42e879d049a 0xac40ec82690f46 0x3b41a5836f04ba) (w 0x3fc2e6810101f6 0xd9a277c03f03f2 0x3ec27784f9863e 0x3bc2c644ef83f2)))))) (q (q (q (q (q (w 0x7e427783888c0f 0x1ad443885e889df 0x7e41c181f909de 0x104c1e3856c89df) (w 0x25242f285e30bc2 0xd2c0ec82690adb 0x7e407f85cd01f6 0xdbc0fc8383007e)) (q (w 0x7660fc838909de 0x7e4277c0fb0bd1 0x7660fc838903b2 0xe240fc80fb0bbd) (w 0x168a0ecc1f903b2 0x3fc08085c30b76 0xdba2ddc1f901da 0x1004461460b903e))) (q (q (w 0xfc03987a304d6 0x1ce44a484b48803 0x12d2316c78909ee 0x13dc39c862d13be) (w 0x104420088850ee6 0x9a421783c10dbe 0x3fc2e6836f0b1a 0x3b407d8101007e)) (q (w 0x7e41c1834b0712 0x230a1e0c1d90c16 0x1cc3d184c10806 0x66430f4401807e) (w 0xb2c204804d02da 0x7e41c182b1105a 0x10bc13584010732 0x221c1b384a704d2)))) (q (q (q (w 0x13d42718379063e 0x9ac200879d049a 0x3ec0768383085e 0xe640fc83890202) (w 0xfc2e683c104d2 0x182c0fc838901fe 0xe220ecc36f03b2 0x7660ec81f909de)) (q (w 0x76412e825f06cd 0x7e41c1838901f6 0xdbe08f842283b3 0x15740ecc35703b1) (w 0xd041c1435783f2 0xd0625d835703f2 0xa7a1abc04f0eed 0x46c1b7429f8386))) (q (q (w 0x7e407d85d886df 0x17441ab85e08783 0x40407d80ed0b1a 0xfc2e9435783f2) (w 0xd5a201c1f901f6 0x100c2c8842b084e 0x3ec01f85cd0782 0x7e450d81f90202)) (q (w 0xd5c1e044038682 0x10b4212843108fe 0x286c01f85cd0806 0x7e41c4834103f2) (w 0x7e20ecc1d904c6 0xd06187828d851a 0xc8c00a88f30a11 0xb2c42e804d00d2))))) (q (q (q (q (w 0xc1c1b3885b0f46 0x3ec4ba810101da 0x9a418980ff13fa 0x200c0fc834104d6) (w 0x1ce445585e286af 0x3b412684f70bca 0x174a1e0c1f901f6 0xfc1e084038432)) (q (w 0x3fc4fe834b01f6 0x1f7c3dc847103f2 0x10a4219842f086e 0xd0415e810106ae) (w 0x7e450b80fb12ea 0xd060fc838303b2 0x12643f387b708dd 0xd06187834086af))) (q (q (w 0x4b4093822f0ed1 0x22f413f86f48783 0x7e407f828d0782 0x1fbc324428d807e) (w 0x762211c63b0b2a 0x7e41c18341051a 0x1e8c23589e0851b 0x1dca219c03f03f2)) (q (w 0x17441c781330dae 0x16342f185e70bc2 0xf1408080fb01da 0x3fc1e088bd117e) (w 0x7e41a081d9007e 0x7e401f80fb0ba6 0x27f407d84330806 0x7e401f80ff051a)))) (q (q (q (w 0x240c48684088807 0xd9c24c882d045e 0x10041bc831f0252 0xf941cc84030a4a) (w 0x9ac07d8429117e 0xf041468263117a 0xd040ec803f01fe 0x9a425e412983f2)) (q (w 0xa341a082630252 0x7640fc80ff0782 0x15e41464129807e 0x7e407f83c10252) (w 0x2382094c03f03b2 0x281c1ec8a1302b6 0x7e4094838283b3 0x1eba094c1f90712))) (q (q (w 0x9f409482b50f8a 0x13243d2422f8252 0x4a4166829e851b 0xd0618387ce853f) (w 0x4a416681c30519 0xef611783bc851b 0x7e4200c0ff0709 0x4a422581f88807)) (q (w 0x243c14f86ac8867 0xbbc07784330d6a 0x112a235c12903f2 0x4a40fc82f10b46) (w 0xa7e14f86b688ff 0x11ae1de846b08fd 0x7e41de82ef0bc9 0x15b4361447f8252))))))) (q (q (q (q (q (q (w 0x173423f858d051a 0xef417882ef007e 0x21c4053812903f2 0xb34235826902c2) (w 0x7e41a582eb05de 0x2c20b0c3bd0252 0x4b409380d70462 0xb1c397836701c6)) (q (w 0xfc0b089fd063e 0x9ac1c082f105ce 0x2c61de812903f2 0x1734146829f0d85) (w 0x225a053c03f014e 0xac05740e381da 0x170c11880ff04d6 0xfc219812d024e))) (q (q (w 0x4a40fc82eb05e2 0x1632015c3bd08d6 0x3b407d847f014e 0x4a40fc83bd05e2) (w 0x153c39e847e82c3 0x4a40fc83bd05de 0x29e07780a68463 0x1694129833702a9)) (q (w 0x16742d085ab12d6 0x16b42c785990b4e 0xac13482f1014e 0xae09481f9077a) (w 0x1ab4196826b0461 0x9a417381610056 0x4a40fc83bd05de 0x3ec07f85ae8057)))) (q (q (q (w 0x7e4015838503f2 0x32c2a7402b8162 0x21c41c240a7818e 0x4a416685328163) (w 0x58613483bc82ab 0x1b94118c2190b5d 0xb343d0855b09fe 0x230a129c1c30252)) (q (w 0xc843dc428d82fa 0xbbc1758161053f 0xac0fc8a170e5e 0x4a2015c129077a) (w 0x17940fc802b0c1a 0x3ec2ef81f901f6 0x1bd41c2416183f2 0xcde09481f905f6))) (q (q (w 0x1d2c0fc835b0bc9 0xcde0b0802b066e 0xe140fc835b0bbd 0xac0fc8161066e) (w 0xfc2e6859082c3 0x7e408080ff01f6 0x7e219bc1610876 0xac219c1290f56)) (q (w 0xd6219bc3370e96 0x7e408088fb111e 0xcdc12c825d0606 0xac09481610876) (w 0xbac173889084b3 0x964015812903f2 0xcde03980e88607 0xe3c2dd81550c56))))) (q (q (q (q (w 0xc3c48882690d4e 0x190c35486ad0b46 0x4b4093812b0d6a 0x96417782f10606) (w 0xac094803f03f2 0x285c3d5812882ab 0x94c2f1425983f2 0xd2425483230b2e)) (q (w 0x3b420183bb11de 0xabc1c2810101f6 0x1f3c1dc87b104c2 0x4a42b38305142e) (w 0x5540158259061e 0x21c2015c16103f2 0x177c219415584fa 0x5860fc822f06b6))) (q (q (w 0x1752129c96304e1 0xe140fc825981f6 0xe120b0c16103f2 0x1b6c1e381bb01c6) (w 0x182421284310c26 0xb340fc883b1006 0x1f5410e802b0252 0x1f5c3e4822f007e)) (q (w 0x4a2071c30f02c2 0x902117c26104fa 0xfc117812d03e6 0x7e40678295094e) (w 0xef418883050056 0xef2071c16101c6 0x19fc3dc41f3861e 0x285c0948567109a)))) (q (q (q (w 0x38c0f9802b1056 0x38e0158161094e 0x586071881f0055 0x7e41c082c701d1) (w 0x12fa0f9c0e30252 0x93427d876d088e 0x230c4bf879d0822 0x37c020829b04d2)) (q (w 0xac21782cd01a6 0xfc09482f105de 0x37e0fc80fb01da 0x37c2b4873301c5) (w 0x7e42e680fb01c6 0x1964196403f807e 0x38c173826b007e 0x7cc1c281f90252))) (q (q (w 0x1bc075403f83f2 0x1cbc134829e80df 0xbac177803f142e 0xfe09481f901c6) (w 0x1514471826d06dd 0x222c1d383990dea 0x58401f84a5052e 0xbbc173802b085e)) (q (w 0x4a40fc80e305d6 0xac48180e2807f 0xfe201802b807e 0xfc0fc80ff0685) (w 0x7f4051403f8056 0xef2057c0ab015e 0xb1c449403f807e 0xfc0fc802b0252)))))) (q (q (q (q (q (w 0xfe04c82448057 0x128c06fc2590711 0x25b418480d281c7 0x3a401087308253) (w 0x4a41ae80b504fa 0x16ba094c2b50702 0x215c09441618c0e 0x38e07183810946)) (q (w 0xcf2094c02b099d 0x128c2ea41f38996 0x2532071c0e3144a 0x3b41be41f98a1e) (w 0x7e4420422f8056 0x22b42fa41f98056 0x7e214ac0f90fa6 0xa520fcc2d901ea))) (q (q (w 0x7e42cb84a30626 0x194432983630696 0x38c32a849f0cba 0x3cc2e340e38946) (w 0xa5601587ea83f3 0x1c8a14fc04f09cd 0x1fb2157c87101f6 0xae427c42eb8056)) (q (w 0x1c4435442f1882e 0xc8e07184ba8607 0xd0e12a825706c1 0xb64027894b06f9) (w 0x3bc2cf43598056 0x1e5a1a2c3450b82 0xae4270435d8056 0xad43dd4381882e)))) (q (q (q (w 0x19ec0f9869e877b 0xae436f41f38056 0xf944184403856a 0x94c53f8270882f) (w 0x8422e443392ea 0x10cc07d80e901ca 0x9c406a88ac88bb 0xb5c18d883481ab)) (q (w 0x227c1ca431b8056 0xbf41c443958056 0x11fe132887088d7 0x10cc43880fb0a7d) (w 0x35606a8252897f 0x2142264ca170f71 0x38c43644cb8056 0x13be54a86a089cf))) (q (q (w 0x13de33c82d70d25 0xe2227cc28f0fe9 0x171a084c2fd0212 0x1c6c34f86c31032) (w 0xbf601585870e22 0x251428045338696 0x14fe01586890b7e 0x14cc38881f90d3d)) (q (w 0x16f20fcc34b0a7e 0xc0c33e45339312 0x14fe2e6824c8607 0xd2c32887110cb9) (w 0x203c0f583d08a8b 0x4cc38886b687a3 0x173446a82071406 0x2cc12081db0696))))) (q (q (q (q (w 0x12dc28d84f30676 0xf44015834b1036 0xe5c0b2842b10ba 0x25d4071854510da) (w 0xd9c15c82b504ba 0xd8c4b680ff06c6 0x29742f44165863e 0x3b401585e511aa)) (q (w 0x9bc37380e08ab7 0xd9c4b6855b0626 0x38c2ea873710ba 0x181a070c97506c6) (w 0x16bc2b480cb0fc2 0x3a402d81608ab7 0x3822adc7450ab6 0x70c2c640e182ca))) (q (q (w 0x179425b84ff049a 0x69c2aec02b0b9a 0x3b408084bb0872 0x17541b180e112da) (w 0xdda070c0e302ca 0x3fc44980e50042 0xc7c1b185d501c2 0x213c20187ae81c3)) (q (w 0x12fa0b2c0e3084a 0xbc41b183130cb2 0x13fc29f41a781c2 0x1592201c02b096e) (w 0x100c29fc7d90046 0x3b407f81010f3e 0xae4158875710ba 0x5941b1897506ce)))) (q (q (q (w 0x384178831f034e 0xd8c18f896d12ea 0x596015881a81c3 0x902070c0e10bb5) (w 0xd5c23481a78a3e 0x25b4015839701fe 0x263429f85db060e 0x285c3e787fd0baa)) (q (w 0x38c070834b060e 0x1464381435786c6 0x17942d7828f0432 0x176401585e30ba6) (w 0x1b9c3a7440381da 0x9bc2ea84030a33 0x1cdc42e80ff0626 0xd8c1ab89750696))) (q (q (w 0x1752201c5db01c6 0x1324234802b034e 0x38c1a584030bb6 0x25b41ab80e112ea) (w 0x21340d3c363063e 0x4cc2ca435781c6 0x13c1ae44038b4a 0x17642e985e10b1a)) (q (w 0x147c29f84328a3f 0x25d41b1885d0202 0x1014206843102da 0xae41ab84c908ce) (w 0xc4c1bc836712da 0x285c0d382f1063e 0x38c4ba836301c2 0x79c0b9861681c3)))))))))) (q (q (q (q (w 0x109c09189d6834f 0x79e24586288247 0xbc633d8a6f0a65 0x9021abc02b09c9) (w 0x220a0d3c243034e 0x5143ec43638056 0x10405e8116828b 0x1a7a1b3c9cd1196)) (q (w 0xc0c15743798e22 0xbc2181c34b01c2 0x2cc1a5857f03f2 0xc0c40d851b0676) (w 0x7e601580e10696 0xaba181c28f0fe1 0xd0c06a42af942e 0x38427381f9055e))) (q (q (w 0x77c1e784ea83f3 0x24c2378471091a 0x131c387820903b6 0x160c10d81330ad6) (w 0x18941e8863d099e 0xc7c22d8697131a 0x1a3c32985fd0d16 0xf941cd41df8056)) (q (w 0xad42158451077a 0xcac528433b8572 0x16fc4c885010662 0xac2fe868b0cce) (w 0xf3e05c857e8737 0x11621cdc6530736 0x1554249823f031a 0x7ac407841714da)))) (q (w 0xcec312839b0c7a 0x1a2415182b50572 0x77c3ff82af06c2 0xe5c18f81f90ca6) (w 0x384071834b09ce 0x31b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14351864145614343323654),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,126455515504777),(18,3033037474736217287364965454484466727792025614),(21,95),(25,11677712430),(31,1126002722589589651),(35,74962256289190918019096670),(36,1116995522328051832),(43,614090803521052000414050558046),(46,788223404620783751),(47,136904298660000),(55,13892796551),(56,70729798237272470224715911),(80,544757696995541912651406917772),(83,1080966725309087856),(87,7822140148965404983432),(88,1026944423521681565),(95,86322065752154),(97,4427691511731091472418),(106,1035949424156147869),(111,15101198522),(112,1094496220117319836),(113,1130537111965614286),(130,8264929563477825224847),(132,123708548259985),(137,11745304721),(138,91819019944070),(139,94018043199622),(140,98416089710726),(141,124804368777350),(142,222108060024866),(143,95117554827398),(144,74961887142613322434355294),(145,1085496168560328873),(148,413),(151,544999883187970088),(154,10846928735012546469894),(156,1130531065322496166),(162,1094501715594895495),(163,819750800968704134),(164,126455515512999),(165,1035927981128999046),(166,1035927981531652230),(170,1026944424931369117),(174,833262149740863630),(175,1053962166686457949),(176,85772108693537),(178,416),(179,1071983720075288745),(181,8560118009301033877543),(183,450385254390497290),(184,11143175551486863466534),(189,1121529913650102451),(194,837765199746654346),(195,1053944579064430763),(196,1053937981860438154),(197,1053944578930204810),(198,8966203115990731669710),(209,8818385942080457679023),(211,75566829870457677384319130),(228,8781474434036165386382),(234,131953275027600),(235,8892402628897749467339),(236,616566986126455306714852278446),(238,168228903346194),(240,14698537099),(243,75566829685803494384287878),(247,1094477525801844870),(248,1657386792527921199),(249,70730425516595134570651674),(250,1089973376486105234),(274,133602945179801),(279,1585355586030764112),(280,85772107980855),(284,932341339932147846),(293,10335953035),(297,126457663258778),(300,15101018273),(320,126457662742662),(323,1049431081818857606),(326,569514986882342018429739950214),(328,113809990828177),(330,53332488683552),(332,102814606057617),(334,11476877451),(335,232756908816962640674497576977),(336,75264598469620858676224200),(338,120409073860747),(340,63140682836628136580608174587552268354),(373,6174760986),(374,132506856317129),(376,9150593980136367554638),(379,1026944424327389329),(380,1085495067303846033),(382,614088989910822014905567797280),(384,8265136755452319170704),(385,58830382391375),(397,4464621031425986756687),(401,1094505566167580878),(402,995412626375909512),(406,125358218772627),(410,297135835857880420980431011864),(411,13892968608),(414,12765628834750780792858),(416,1094507215904841937),(417,123160135155913),(418,123155504037921),(427,303),(428,29319845682389375690997777),(430,463901001343385614),(433,414381198799355918),(434,106389641527148872540094481),(435,9224466514380846243974),(436,123160135041180),(437,12987016787981838319633),(438,12987052816778052313120),(439,75566719235055617733378182),(442,1058466873409659027),(443,12550627462),(444,8634085085595334041679),(448,73450914551758039910400206),(451,132506252443793),(453,53332421574681),(456,224307486441571),(457,16242262243),(458,856727958284520367252858175579),(459,15705358563),(460,16242229475),(461,539789311045928404999620452399),(466,133053390708902),(476,75264561576132711257112776),(478,1085498366912733360),(479,16242204839),(480,136904567079064),(486,74962256293718160435437736),(487,12550643865),(489,69520097640890996618215539),(490,1085496717980950733),(491,1121530463808970936),(493,1085496168560591049),(495,136905506611381),(499,136905573867689),(500,1080992019110232232),(501,8929260061856581927046),(502,101167351988371),(507,8929260079450311245958),(510,4464621029226762076208),(512,15101296793),(513,8486322008206566809616),(522,619041052373507220360624717962),(526,75264524673627467636146349),(527,131957302050988),(528,130307833176236),(529,111230030769542853118722102),(545,120408805433478),(549,1094500068877803727),(558,569520428303071027905244356754),(560,1071971074416402571),(561,231454915969074),(565,123708548317329),(570,1842034376712790050),(572,1837534626517499988),(574,136905506594969),(575,1040456873349456029),(576,614091106047884545614090428616),(578,589328374371474593181169139854),(579,8892402600856377434251),(580,12349530259),(581,1126002722925158539),(584,36574175444404037701009440),(603,3539038),(606,75264561576132711257186504),(607,569521335145023208864095879314),(608,16778911919),(609,4206308036808745959442),(610,224856839094306),(611,3449143),(612,1121530463741853896),(613,53332488618016),(614,3547439),(615,3383390),(616,1008923428546789520),(617,3514641),(618,213311967002658),(619,33853797224887238302957602),(620,1085492868750647503),(621,3186987),(622,15973703867),(623,3285287),(624,123160135155916),(625,3383599),(628,127005875388591),(631,1080992568462647392),(632,3383643),(633,3547447),(635,8855419053355559501905),(636,13355951674954057736271),(639,3547457),(641,14315123807345938333762),(642,14942313105852063088706),(643,80273610948675),(644,1035908187906162790),(645,15052993570294320398402),(646,226503153811488),(647,3383631),(648,3481935),(649,3514703),(651,15100756121),(652,9224466514380846153862),(653,3416411),(656,1089951383434608754),(658,1071985917890781323),(659,299616551934922590019721297952),(660,63140763971218915807341201539184787522),(661,34156139337732942140399648),(662,3514715),(664,75264524673636264870224048),(666,3449191),(667,8486331036854822174854),(668,8486511180284925698087),(669,101167351947411),(670,72846340961487379959759016),(671,1094501165839081646),(672,3383659),(673,3416427),(674,1053963822665515099),(675,3481963),(677,1085498366039531625),(678,11806997156850347401248),(679,1080944184179867760),(681,74960226922158432969752718),(683,508965588745044048),(684,1657391190910009385),(685,8301877094271016960033),(686,74962256073003293706682400),(687,1441218403963764753),(688,3449203),(689,75264524655621865488376012),(691,136905439715529),(692,85771705991302),(695,299616551934922587820161171488),(696,8892402627796627038377),(697,1116972981198831736),(698,1053922586415644778),(701,63778922938460),(702,544999332895195192),(703,10537353369),(704,16309403883),(705,3440734),(706,3473502),(707,3506270),(708,129204361674891),(713,15101198369),(728,1035951624118976646),(729,684627416971264024),(742,136351656902713),(743,113810192154769),(757,1067478470241165512),(758,16778748051),(760,819735405792378934),(762,102264380407942),(763,1589832797848731696),(765,927821796849270862),(767,981864992377716826),(769,1008886590141939808),(775,1693419988130267185),(781,87971467518094),(782,819733752497750062),(787,8892402628896138821833),(788,9224466514378899931270),(792,133603213631623),(794,128108541362310),(869,95667176218673),(870,1860048775021191242),(871,196819561537603),(873,1071970524325290126),(876,9150621011627119288416),(880,8855495627750747005067),(881,3449209),(884,614090802635468652944766500896),(885,436900846807679008),(887,30226244885683271100596258),(888,3481959),(889,517972787932676134),(890,1026944424931451080),(891,544992735825428536),(892,12282380345),(893,8892366596800853450886),(894,111526358554691710335696904),(895,1058448728514674830),(896,11142297321521979711530),(897,1441214006924009504),(898,12282380327),(899,111225640025567413313937456),(900,1020099166546597750554042433568),(901,9187564047074940698790),(902,15100682382),(903,1396182408629731366),(904,58830046847055),(906,1044962122311065775),(907,136905372786872),(908,132506252337312),(909,3514721),(910,34155733486838174024327200),(911,11843246596168608251936),(912,481935193277063182),(913,132506252288160),(914,102265118744710),(915,1085498363892015185),(916,3481903),(918,8412728729037641613469),(921,13892796555),(922,3800452647788931833870),(923,16779108527),(924,3416445),(925,1117015865104793657),(926,113810192179339),(927,1071970522580246698),(929,96218006110347),(930,12550668435),(931,137455262802098),(934,14698373262),(935,100615112966278),(936,981868288160776225),(937,11745312907),(938,12550791307),(939,1062978718233223343),(940,13892968602),(941,14698152083),(942,2892111),(943,1612355194636263462),(944,3911160127231346622474),(945,8634085096041432768608),(947,614091105974070521880817033383),(949,102816686727315),(950,3481969),(951,131957301846188),(953,1441182670238515217),(954,8486484158686758821927),(956,130307833036972),(957,73148498426729119146459279),(958,102264178589712),(960,1612345298024587311),(961,13892845703),(963,5071191731404422082588666576322699),(964,11806461172968749006865),(966,1693419988063158328),(967,120409073991834),(969,15973834939),(972,132506252443855),(973,819741454247182390),(974,131953073455153),(975,131951059410991),(976,1657386792460615728),(977,114363102478511),(979,1080963428250878096),(980,981886983818403978),(981,1026944424931451089),(982,136351858401432),(983,125359158296776),(985,16711614569),(986,16710967353),(990,1914089222441615402),(991,8781713157805590528187),(992,8486326528306452783238),(993,1035928531555958918),(995,15100157985),(997,15101239456),(1000,136905439903956),(1001,10537279627),(1004,133603213631654),(1005,15101173920),(1006,8966176068551893532811),(1009,13892845707),(1010,123707608735891),(1012,544998783139381304),(1015,1657386792259280913),(1016,6510305354),(1017,137453651845298),(1018,1630365194696540234),(1019,11275534473),(1020,9187564047074940551344),(1021,12550668445),(1023,1121529913046163637),(1027,1558298803491651610),(1028,1071971074416271499),(1029,10268844174),(1030,1026919682631098536),(1031,1099011914909311159),(1032,9224430485583491883162),(1033,9224430485583491711115),(1034,1085494518957400233),(1035,50033081270286),(1037,3407966),(1038,53332421574688),(1039,16309379279),(1040,16779141327),(1041,1261601),(1042,8966176068551625236614),(1043,8781708645408662216839),(1044,36573880323514957749043234),(1045,16779141351),(1049,13577312604388260962351),(1050,508960090381549647),(1051,1612355194636263522),(1053,16309379303),(1054,101167352111273),(1055,136905574195431),(1057,9224453029423641903278),(1058,63779392733278),(1060,1080992019110232231),(1061,16309428459),(1062,16779190507),(1065,1747451634289860642),(1066,1121528814205984976),(1071,11806425144171730042905),(1072,1053937981860438171),(1073,126456119541907),(1076,508965588073840688),(1077,8929061901823173083271),(1078,16779190503),(1080,1026944424931295389),(1081,1657386792527724561),(1082,1121529914053157077),(1083,1026944424058880157),(1084,544987235649716256),(1085,981886983818403975),(1086,1094475876803018909),(1087,16779190479),(1088,74962182403131582148640877),(1092,136905439977673),(1095,10738606215),(1097,15100747918),(1099,4169432579003828797472),(1100,1089973376687325330),(1101,134705476894920),(1102,1657386792259280973),(1104,136905573933257),(1106,9224444022772263690413),(1108,133606837903547),(1110,1310855),(1112,15772475611),(1113,1504286944245973071),(1114,1089998115900416135),(1115,10537353361),(1117,123709823328401),(1118,1121529363693338845),(1119,9187568552323835527389),(1120,175934277034016),(1122,13577348635934730281008),(1123,100948885029553636389298190),(1124,1819509228327788578),(1125,1126033510056255642),(1126,102816619479187),(1127,196828218581030),(1128,9150404814659709632569),(1129,1310747),(1130,1013431425952038966),(1131,136904701305001),(1132,797232803033186448),(1133,132502896590993),(1134,129205167055002),(1136,9187564047075141615785),(1137,1126020867820175507),(1138,123707608768654),(1139,842273196279382070),(1141,137451504222355),(1142,1103514961828012178),(1144,1950085030084952078),(1146,136901480038553),(1147,75264635363109004216041653),(1148,71939720181062681064857742),(1149,120407261847691),(1150,127005942538415),(1151,8781438389294415822982),(1152,127008895566028),(1153,15772278971),(1155,1360149213027319846),(1156,15369437304),(1157,423364756406353958),(1160,1089970077414260850),(1161,8302016734450257854619),(1163,102266662387880),(1164,120409074057386),(1166,11745362055),(1167,71939498793112749145948328),(1168,6899902037667010003090),(1169,129205167063215),(1171,8892389086209204658342),(1172,8892402628897749205164),(1173,12550561934),(1175,10268844167),(1176,71937949244090909535092874),(1177,119857237205085),(1178,990912328102273178),(1180,6899802943079897415704),(1181,1080977169931051089),(1182,123155705282656),(1185,1117015863360421977),(1190,1504261105521393743),(1191,10738704531),(1192,96217066496016),(1193,11745312903),(1194,120409074032811),(1195,137450698924186),(1196,100617260753031),(1198,100615113023631),(1200,14698373290),(1201,1261703),(1202,7600842269375557877894),(1203,1089984367642452046),(1206,1013429777154179228),(1207,8486321992267675230262),(1208,1071959527396786318),(1209,75566645434563579969233071),(1211,123159933321309),(1212,1013429776415981724),(1213,12987016787981905813536),(1214,1071983716719779975),(1215,8781713157805858963626),(1216,71939720181063231424790694),(1217,13577348635934797389872),(1219,1121528814205984944),(1222,16779190447),(1223,8929260079450714390728),(1224,436900844592824345),(1225,16443195571),(1226,8855450586257318068368),(1228,120407731691654),(1229,1103483076057931942),(1233,102816619282566),(1234,619041959399953863654402900110),(1235,8855364996965891448886),(1236,927827294809759825),(1237,981899631557959818),(1238,132507124932784),(1239,133602945056915),(1240,8781442908837834277003),(1241,96218006134923),(1242,16309403867),(1243,1080987619922919568),(1244,828762948495360138),(1245,8265069165717538734161),(1246,15100928145),(1247,136904768413877),(1248,4827778040735130712100415426609286),(1250,932346290217803914),(1251,132506923262127),(1252,128103306305670),(1253,16175161531),(1255,136355684065397),(1256,1026919682631073959),(1257,124806650757288),(1258,4464621029226762141752),(1260,16443654324),(1262,16779141295),(1266,113648177709826069249294392),(1267,990912328102273181),(1268,842270998262947987),(1270,15772475579),(1271,12349530272),(1272,75566719235055623102406826),(1273,1040432681274720431),(1274,8486344547653704114310),(1277,123705863897112),(1279,15101198493),(1280,1116992772810154000),(1281,8486430115490425069607),(1282,8265123242997524987979),(1284,8929151952371149299727),(1285,73148276912643758413807648),(1286,8264979098123574673440),(1287,1035926881885814886),(1288,9150620988537844391975),(1290,136904298659993),(1291,2040037),(1292,842274297670393994),(1293,15101198489),(1294,14942313113000029519938),(1295,1630397080600928330),(1296,15052993577442286829634),(1297,113812004118673),(1299,15101026461),(1301,96218006110353),(1302,1914089222441812010),(1303,8781582520977380950155),(1304,8781582524825738797191),(1305,616566986126455307264943587499),(1306,9224457533571481575594),(1307,123708950970513),(1308,1026944420837302417),(1309,136351656935481),(1312,932341341542989959),(1313,7140022264638931450027755482890272),(1314,819738704729284624),(1315,8781438404139701903502),(1317,828762946549137542),(1318,981863890114289680),(1319,423369154452783121),(1320,247613398103517356856688631842),(1321,1842038774759366690),(1323,96725208226775977787916302),(1324,30226724577590381214236706),(1325,1103507265045233832),(1326,4464621024276342235168),(1328,85771571437601),(1329,1117005969499996217),(1330,13577312603838504894481),(1331,1026919682966642856),(1333,1080947480969617441),(1336,4169401061505166336032),(1337,1116994972370608217),(1338,8929151952371149709393),(1339,16309379247),(1340,1089997566144602286),(1341,522479686363365468),(1342,619041959399944847105205551238),(1344,5071147160726529578018178591768710),(1345,1040432681274458250),(1347,100616052555921),(1348,100615716946054),(1350,100616052646033),(1351,842273746840723611),(1352,1067478468093370536),(1353,1053939631262097546),(1355,1040432681274572938),(1356,73148867537270222405910672),(1357,584378731421040985658298343599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e425a8559025d 0x13c43b685470aee 0x104c14783390a3a 0x197c331812f8056) (w 0xebc1a586510cba 0x1ab409786b483bf 0x1f1c434412f8d52 0x1a0c31d81bb14ba)) (q (w 0x7e601586870d02 0xcc0fc812f08fd 0xac39b83af0696 0x5160a28366825f) (w 0x2f408d412f825e 0x3cc3e985b283f3 0xbc41bc82fd068a 0x4bc18983cf04de))) (q (q (w 0x384071834b03be 0x285c23f412f831a 0x25ec12487a083bf 0x15242a0871b0aa2) (w 0x45c11f424985ae 0x122c0f381ef017a 0x79e0718736817b 0x197c32a824909f1)) (q (w 0x7e2124c6510cba 0x11b413782410182 0x4bc0ef838d0492 0xd2c0c680e301c2) (w 0x1e8436685508183 0xcc14781bb05ae 0x194432e865f0caa 0x1c7c42f41f98056)))) (q (q (q (w 0x3e42de80ed1276 0x1a0c05c83cf01ca 0x188c33d863b0056 0x5160ef834b028a) (w 0x167c14789bb053d 0x926015869f0d42 0x9340cb821502d5 0x8bc29784ff099a)) (q (w 0x20341f082491276 0xa40f7816d02f2 0x90c07681d50f3e 0xf3c07280f90482) (w 0x1ffc01580330172 0xd2c0ef81f9028a 0xc7c1b0826f04ba 0x77c1a181e70182))) (q (q (w 0x63407080e3025e 0x306346847e8053 0x304344831b0d2d 0x30634986910696) (w 0x1d42097c26f0179 0x4bc312852b079e 0x104c06081df0d12 0x19e432986910d26)) (q (w 0x384071834b0052 0x2e40754029831a 0x4be05c89528183 0x38c0708545017a) (w 0x63401480e31086 0x289c18d8688817b 0x194c34886930d2e 0x3841a580bd0cf2))))) (q (q (q (q (w 0xa0c4894145831a 0x11c41f38495034e 0xd2c1af887114f6 0x6343498691063e) (w 0x51405e86530d1a 0x5ae01580e301c2 0x155c39c83c90a51 0x1a2c333881b106a)) (q (w 0xa8c01582d70826 0xd2c0b583610d12 0x19e4241831f08b6 0x1a3c0c686930d22) (w 0x2f60148145017a 0xa405e84390645 0x22742854029831a 0x12bc1e3898308ea))) (q (q (w 0xe544f2865b08ee 0x133c28d85510ad6 0x17cc31b821b1036 0x197c331864f0cae) (w 0xd7c1a5884d0056 0x2f632c887104e6 0x2f4189826508b9 0xa407080e310e2)) (q (w 0x38205ec6510cb2 0xa41c0834301aa 0x1d5a05ec0bd01ab 0x2f20a2c2b90562) (w 0x3020b5c0e1144e 0x11b420688250042 0xae415880b90482 0x2f4070831f06c2)))) (q (q (q (w 0x2f60b580e30052 0x30601483810a7d 0x14c424e80ed1181 0x109450b83e30e46) (w 0x3ec235859682d7 0x197c0dd8735009e 0x13fc4ee803302d6 0xac31b8651096e)) (q (w 0x38c0ef80290cb6 0x289c0708a1710e2 0x12fa0b5c0e1017a 0xc4c07081df142e) (w 0x5ac1338367017a 0x3840718a1710e2 0x4cc32440bd817a 0x2f406a40e38d72))) (q (q (w 0x194c51380e0817b 0xe6c31240d5817a 0x194c1a582a3028a 0x38406a868909c2) (w 0x35605e863d0052 0x99c05f87dd0bfd 0x194c34688710626 0xd840a280c0817f)) (q (w 0x35418f80e1017e 0xa605e80290ca6 0x21e205ec02b0b05 0xac37440bf8056) (w 0x35609485228183 0x386072810501d5 0x41621283e508a1 0x516014831f131d)))))) (q (q (q (q (q (w 0x149a0b5c9670d0d 0xac1bf418d8056 0x69e015837a832f 0xdf20eac02b0671) (w 0xac19f41df8056 0x7e6015870883cf 0xb0a117c02b0581 0xac15f42498056)) (q (w 0x99e01582c484bb 0x1fa2141c02b06c9 0xac2be429f8056 0xac601584b6855f) (w 0x161215cc02b0b0d 0xac45942bf8056 0xce01580328583 0x155a161c02b0dd5))) (q (q (w 0xac37942c58056 0xbf6015884485e3 0x264218dc02b0add 0xac2bd43238056) (w 0xcee01588688673 0x1cd219fc02b1215 0xac52e43438056 0xd9601589d486c3)) (q (w 0x290a1b3c02b118d 0xac37b43798056 0x486015812086f7 0x11a1bec02b149d) (w 0xac02b40478056 0xdfe0158a7080af 0xff21c0c02b0921 0x1bd40a2402b8056)))) (q (q (q (w 0x106c4528454828b 0x7e00f814a872b 0x12ea0a5c6f50705 0x7fc4ec439b8956) (w 0x142a1e8c83f0e2e 0xca1f3c32b0662 0x266c24c43fd91fa 0x78c1074405844e)) (q (w 0x77c155844683c7 0x105e16e85230aa2 0x226a219c7b30889 0xf8e24e849907c6) (w 0xd3e167834f03bd 0x16aa1f4c27f07d1 0x7a44f444598386 0x89c4cd83d688bb))) (q (q (w 0x11b621387f888d7 0x22da237c8550322 0x106c4c344778172 0x30e0ac80c28837) (w 0x133452b4491888a 0x154290449389fe 0x129c40944b580b6 0x1fec33044b78196)) (q (w 0x13d225fc0ed0bce 0x3c4d844cf8252 0x13960b6823c89c3 0x2042273c0cf1269) (w 0x8a410744eb894e 0x77c3ae836689e3 0x2a3c10844f985b2 0x14760cd80328a03))))) (q (q (q (q (w 0x147e008800d1381 0x1432293c1b90b59 0x14c6076850d8252 0x14ce32d83430c6d) (w 0xafa29fc0ef06f9 0x1db438345418eda 0x291a2a2c2bf0a1a 0x10a422a417782ee)) (q (w 0x128c465454985e6 0x155e3de82be8aab 0xafa058c7230161 0x7c0d645598a8e) (w 0xb940ef401f835e 0x15b604984c28acb 0x29922b7c2d7032d 0x55c26b45798386))) (q (q (w 0x135e28982b882af 0x8fa2abc28f0aad 0x79a2bdc24110c2 0xb4428541e7851e) (w 0x11cc19c457d85aa 0x161617d86f48b07 0x14322c3c1450705 0x15641fd458f836a)) (q (w 0x164610d866287f7 0x19c22ddc1830485 0x1746127825107ea 0x1e1a2fec0631015) (w 0xda41a44607852e 0x1826218897286d3 0x1e82305c7630d39 0x109c385460d8376)))) (q (q (q (w 0x1a8427781f08c27 0x126419083148c2f 0x24ec4dd86a08c3f 0x240688a808c47) (w 0x18960dd850c81a3 0x922315c6e30179 0x9dc061462d85b6 0x138404488088c5f)) (q (w 0x4dc4c044e1886e 0x32c08a4137923e 0x84c2aa83130c62 0x10ac22b41eb83d6) (w 0x3460688a4a8427 0x254a109c3e50425 0xeac5484555819e 0x121e21584868cf3))) (q (q (w 0x182233fc4370e7d 0x12a43f94609894e 0x1a3e00589f48d17 0x22da292c42f0a49) (w 0x10941ca46b7816a 0x1b3650b88bc872b 0x1f02150c2570541 0x3b42ad46d18016)) (q (w 0x146625185188ab7 0x17b20abc3a102ad 0x10bc30346d58952 0xa9606582a48c0f) (w 0x28e2314c4a30c51 0x285c1dc46d781f2 0x12f650b84bc8773 0x48236dc101146d))))))) (q (q (q (q (q (q (w 0x97c15041218906 0x105625284148543 0x762280c50113dd 0x129c2dd41d9884e) (w 0x15e24180568b77 0xca36ec0bb0afd 0x8740c6467f8cfe 0x1b4c2f582ca831b)) (q (w 0x17ae21b8a2e843b 0x1b4e2dc82230cc5 0x48e0a3815b0245 0x19ec34f84ef0aad) (w 0xb6426541478d12 0x13be0e1854482b7 0x1b1a2c8c5910c6d 0x1b1a36fc6490436))) (q (q (w 0x1b8e34386a506fe 0x1302372c82902ad 0x3e444746e78946 0x1bae10f824c8dd3) (w 0x1414285811d08ea 0x1341ae4335866a 0x103c10e803302da 0x10bc25387bf0c12)) (q (w 0x1cf210ec29304b6 0x40c3fb435d81f6 0x1772046c08d0116 0xb5c32f410394c2) (w 0x84e0e58212881f 0x2882082c4190209 0x1bb60d3819705a6 0x512379c4210705)))) (q (q (q (w 0xa3c11746f58e32 0x1c1e16d88728def 0xb0a384c1bb088d 0x116c444470b9352) (w 0x10bc25289a48e27 0x261c15b846c8e33 0x9ec37e84488e3f 0x3cc2ee427b84f2)) (q (w 0xe3c32d46fd8b5e 0x25bc323472b8cba 0x1cc640487328e5f 0x6c20b4c169050d) (w 0xb0a143c42b0ece 0x112239ac2d901e2 0x231436045418a82 0x143239ec6bb0d92))) (q (q (w 0x6d419f473f8f3a 0x2c435474182da 0x1d2e21b8a308e93 0x209a038c00900e1) (w 0x11842054751885e 0xa3214dc42f0536 0x1e9a146c00900d6 0x1514161440b824a)) (q (w 0x124c15845458376 0x2dc05a85728eaf 0xb341c186228ebb 0x1c7c43a89008ec7) (w 0x184a3b2c427135a 0x28d23b3c9d113a6 0x2a6c0c24769893e 0xa4c20c839508aa))))) (q (q (q (q (w 0xba4214849f0ed2 0xf942b8849c830b 0xf9607d894e872b 0x152a2b8c02312e1) (w 0xd44265454b859a 0x17de2fb81de8ed3 0xe223b8c1c30a19 0x14822c2c3850b0a)) (q (w 0xd5c0cc47778196 0xb340e1833a86af 0x1ac451c83890b56 0x1e1636b85e68eff) (w 0x1312083c10708b1 0x1e1e35784598c2a 0x248a3c5c0fb0bcd 0x129c0bf843113e2))) (q (q (w 0x50c03681b28f23 0x46a3cac17f0862 0x23ac1cc87950196 0x1e56253817f0486) (w 0x1052073c77701cd 0x18ca20ac4a50c0e 0x181e11180f30c4a 0xdec18e82770dc9)) (q (w 0x65c153850d055e 0x19d430a80d5034e 0x181c199822301e6 0x105c19a40d58b96) (w 0xcac198819789ea 0x18540dd82950252 0x3cc31986af0cea 0x12a443f41a78b96)))) (q (q (q (w 0x232437584c484ef 0x141431986af0c2a 0xcc427a82cf07ce 0xa5409484cb0656) (w 0x1abc33a82770d0a 0x69c36285cb01e6 0x139a06ac66101aa 0xae4289822f0512)) (q (w 0x69c026874c834f 0xdcc33082770d0a 0x1bb20d3c0d50696 0x3cc35786750f0e) (w 0xa9c13b8684854f 0x18cc0db82b90e36 0x5b44b042778cc2 0x8541088131067e))) (q (q (w 0x9dc191824d0c96 0x172c07981a70cc2 0x69e31982b109fe 0x1a14135876b01a1) (w 0xd2c25484b31066 0x198431982bf0eda 0x189419182150c96 0x18cc0d386c50376)) (q (w 0x34606a85cb01e6 0xcac19882cf14a1 0x185414a84cb0646 0x3cc31986af0cea) (w 0x11e419c40d58b96 0x6dc2a48411098a 0xa54191832b036a 0xdc435786151416)))))) (q (q (q (q (q (w 0x18cc10c86250d8a 0xd4406a868501e6 0x35606885cb0d2a 0x65a0d3c38b0d29) (w 0x19d430a81bb0252 0xcac07986330d5e 0x14da0cbc3330662 0x16408f42778e2e)) (q (w 0x179c025868f0116 0x133c12681b50cc2 0x854113891108de 0xbcc1ca802d04ee) (w 0x9ac0cb86c50852 0x69c19986c904c6 0x192c06885cb01e6 0xb4c285404b81aa))) (q (q (w 0xf9c14a82c3069a 0x16615c871b069e 0x1a5433a86af08b2 0x3cc068804b0d0a) (w 0x87c286404b8b96 0x18cc02580d1836e 0x1fa025c5cb01e6 0xb0c05483e7055a)) (q (w 0x1fe15c84d30996 0xf9c28283530529 0x47403f82df05c6 0x19d430a837d098a) (w 0x16ac0dc80f30d5e 0x1fe02585cb0c66 0x87c079837d0b55 0x18cc2e5804b00fe)))) (q (q (q (w 0x1fe1be86328097 0x192a054c9030cc1 0x282403f82190eae 0x3bc31981b90152) (w 0x1ac43c285cb0b56 0x39a03fc04b0d46 0x2824080876b111e 0xac4266819b009a)) (q (w 0x4c402586a30c66 0x192c10a86610422 0x23a054c5cb0432 0x40400d86d1096a) (w 0x1b142d582ff08da 0x2a40da81bb0372 0x88c32586c90422 0x172c31982150432))) (q (q (w 0xcf200dc04b0d46 0x4041c3834b11a6 0x1dcc31285ab0d8a 0x13fc25f82bd0036) (w 0x1b0415c852d0562 0x12c351807f0c66 0x1dcc36d85aa80ff 0x13fc02586a3097e)) (q (w 0x179a047c6330562 0x9ac1f6852106ba 0x85410c864b0f16 0x1fc342808f811e) (w 0x172c02586a30d2a 0x2a63c586a280ff 0x12c351808f0b95 0xe1c1ad85e6811f))))) (q (q (q (q (w 0x1dcc31285ab0d8a 0x12fc03f808f0036 0xac427f804b0d46 0xf3c2f3401b8c66) (w 0x277400dc01b0cc2 0x1fe0cf89288097 0x1bdc02688e50bcd 0x23f4325408f8d2a)) (q (w 0x7dc27440d58436 0x47e25f876881cf 0xb0c13c84751441 0x1e8416286750996) (w 0x12fc36081290aa2 0x12a0cbc6150d5e 0x47c34a8197094a 0x47e1ec8a328097))) (q (q (w 0x12ec0cbc4a90cc1 0x12c362801b0856 0x12fc26583510d2a 0x84401181208097) (w 0x9ac0b441a791fa 0x192c19185cb015a 0x12740fd8201041e 0x72c53a89110932)) (q (w 0x12c00d81cd038e 0x5a625f850d042a 0x1b040fdc7950f21 0x1b1420b85290826) (w 0x15dc00d86af0cea 0x9d425f81290cc2 0xce2100c04b06e6 0x126422a84710822)))) (q (q (q (w 0x143410a82cd02d2 0x10ac0258373097e 0x5a624182010036 0x1b2405f81a70c95) (w 0x143410a801b02d2 0x287c3604169897e 0x31414488dd0486 0xd2c25989e70952)) (q (w 0x5a440e82950d2a 0x151c00d85e70cc2 0xa52062c4bf057e 0xb7c08e8a1d0a52) (w 0x6c403285ab05c6 0x19d430a8131029e 0x4a42bb84bf0d5e 0x10ac22a84110906))) (q (q (w 0xb3406281b50036 0x2f429a83b50096 0x115c1e2846d0d76 0x12c166801b0856) (w 0x6c20a7c0c5036a 0x29d41da813100c2 0x115c35d83c5029e 0xb3405e853508da)) (q (w 0x10ac06281b50096 0xca414a414f8036 0xb7c08e8a1d0a0a 0x4a427a855f05c6) (w 0x179c23b866082d3 0x53c36481690b56 0x19d435784bf0096 0x1e44330414f8c2a)))))))) (q (q (q (q (q (q (q (w 0xefc0b683f90d82 0xb2c0d881af0512 0x1a142d5843700ca 0x1b1416b82e5087e) (w 0x6c06281b5029e 0x12c16682bf0a8e 0x644227876e8097 0x1963d183bf0812)) (q (w 0x1cda062c2c708d9 0x35400d414f894e 0x1c5c36440d5842a 0x12fc286821501aa) (w 0xb542484169836a 0xcec209855101aa 0x185436081290a1a 0x1a140fd83af097e))) (q (q (w 0x198436281b50036 0x253206ac26902d2 0x129c330416989ae 0x12aa0c8c01b0e6e) (w 0x1b0402586a3011e 0x6440cb82bf0a22 0x1e641c18685059a 0x6c02586a30e6e)) (q (w 0xef413287ae811f 0x6c21a86b1011e 0xefc0d6408f81aa 0x179a0bfc79102fe) (w 0x12c35186b108fe 0xb3408387a08323 0x12c35183830efe 0x23c36282bf0eda)))) (q (q (q (w 0x6a0c8c5e70322 0x644360866102fe 0x23c06a801b086a 0x3563918870811f) (w 0x1a8c35888710bcd 0x6461c2817f8096 0xbec0c8804b0151 0x189a054c04b0d46)) (q (w 0x6c21586610f26 0x2a41c1817f04aa 0x10ca054c04b0d46 0x1e44360873d0826) (w 0x6c2868661042a 0x4a42a88399097e 0x6e04780a90d8a 0x1ac42f381071471))) (q (q (w 0x70c2d5804b0d46 0x6e00d80a90d8a 0xd0a025c42b0065 0x3ec058408f809e) (w 0x6a054c5c30b5e 0x18c454c40b18b02 0x2a42d9826b0aaa 0x41e2db89bd0eaa)) (q (w 0x85408385310e89 0x26f42c581c31432 0x16dc3aa80a90b92 0xae428982c0820f) (w 0x162c3ac85bd05b6 0x5fe05485c9137a 0x143410a861f0b99 0x171c16d81688323))))) (q (q (q (q (w 0x1b9c25189dd0b7a 0x31c2ad85bf0322 0x70c0bf80b9019e 0x41c10189bd0b16) (w 0x16f2083c0a90b92 0x16dc0dd826b011e 0x9bc2e280a90b92 0x140410a8624811f)) (q (w 0x16d405485c9011e 0x16cc05c855b020e 0x9a4347408f818e 0x5a6010874f00ea) (w 0x1d413483430b89 0x17242da81bb0016 0x5a42db804d0152 0x41c03b808f01d6))) (q (q (w 0x1dc01085b280ef 0x24e203bc08f01d6 0x1dc2c58101111e 0x1dc06580e480ef) (w 0x145203bc5b913f6 0x39416080ed0926 0x41e3d58028811f 0x5fe05b80b5022d)) (q (w 0x1f4c447894f0b65 0x64607683450b5e 0x6a0cbc30f0035 0x128c00d41a79096) (w 0x7ee454801a835b 0xe6a100c3ad14b5 0xbbc165420f88b6 0x20ec00d421f8852)))) (q (q (q (w 0xa9e066874284eb 0xe6417886090d85 0x6cc0f581310036 0x10dc0358043051a) (w 0x9ac2b942ad8d7a 0x2902156c269055a 0x31c3ac42c78046 0xab612182ad05a7)) (q (w 0x1af2163c2c70ae5 0x6cc098826905e2 0x6c36182c700d6 0xb4c15684a3094e) (w 0x1c8434b406b886e 0x254c0f742ad8d86 0xb1e25182450eaa 0xe3c169c4630179))) (q (q (w 0x76c12184a70d86 0xb7e16386bd0036 0xfd438884ad05f9 0x1a5c14782bf0a8e) (w 0x91436184a9071e 0xb1c00d82df09d6 0x1ae03586870d7a 0x6be0d7804d04cd)) (q (w 0x2374122c06d0091 0xb3416d8880858f 0x1a2c34b82ad0aae 0x5b434380990d86) (w 0x1cc02681a90342 0x19c0368573058e 0x246216fc0610b5a 0x21dc2f442e38132)))))) (q (q (q (q (q (w 0xb6436386a507b6 0xb8c15682cd05b6 0x1ad402682df00d6 0xb1c0398687048a) (w 0x16b4033806d0ae6 0xc4c00d406b80c2 0xab60e38926848b 0xb1e201804f1405)) (q (w 0x6a0fac45b03e9 0x79400d42df8942 0xb8e24f801a83cb 0xe4a0f7c1ef0035) (w 0x119400d42fb88b6 0xc3e233801a85ff 0x6a189c45b0629 0xc3400d4307860e))) (q (q (w 0xc56234801a861b 0x6a18ec45b0955 0x7b400d432b88f6 0xcc622d839883db) (w 0x6a19ac45b0fa1 0x116c45f43398fb2 0xd3e22d88b4869b 0x6a1a9c45b0acd)) (q (w 0x207c00d435b87be 0xdc622d889886bb 0x6a1b9c45b0771 0x116c3bd438b8ffe) (w 0xe6622d86cc8727 0x273a1cdc9b50035 0x203c00d43b988b6 0xefe22d89d8877b)))) (q (q (q (w 0x6a112c2250035 0x116c53c43db94ee 0xf9e43e801a87bf 0xfaa150c2a10035) (w 0x116c1d243eb88b6 0x1026225801a874b 0x6a1fbc45b07ed 0x146400d40298052)) (q (w 0x10fe22d84bc8867 0x6a0bdc17b0035 0x116c0b5444b8c52 0xf4622d83d082d7) (w 0x23b2227c45b131d 0x7ac00d445988b6 0x118e22d861e83d7 0x6a232c7470035))) (q (q (w 0xd0400d44678c62 0x11a622d87488683 0x6a238c7650035 0x26bc00d4185830a) (w 0x19622d806488eb 0x6a083c1070035 0x1b2c28e401b88fa 0xaac13c86ee88b7)) (q (w 0x18643b687090892 0xaae0dd86b30cee 0x1b403384890c05 0x2c49e80ea80cf) (w 0x5cc22e80e088f3 0x4c0058655127a 0x19c1158229044e 0x8ca033c69b08f2))))) (q (q (q (q (w 0xefc0ae83e9092a 0xce44ac81f7046a 0x10d421589530422 0x38603688930046) (w 0x2c0aec9b70625 0x3a408084370856 0x8ce4a980cf00da 0x17944a681c30b39)) (q (w 0x144c28685e30bb2 0xf1421143398572 0x154410a849d0432 0x15743b181290672) (w 0x1dc07082330052 0x3b409788930202 0x10dc215806d01d2 0x3864a980cf0862))) (q (q (w 0x25dc26581f30d11 0x10ac31184310166 0x3a4076812f086e 0x3844a980cf00da) (w 0x7dc11a855283e7 0x6aa0fbc21112b2 0x3040a342338b1e 0x1734119816d12ee)) (q (w 0x10ac076812f03ee 0x254c0678431086e 0x7cc08980e10046 0x13da060c06d01d2) (w 0x25dc0a384cb05d6 0x5b421b84310856 0x33c097823f0166 0x38425c80ed12a6)))) (q (q (q (w 0x125a070c06d01d2 0xfa4100800d0346 0x8d40d5805d038a 0x10ac4a983c101c2) (w 0x7cc0898023086a 0x8ca006c0c100da 0x8444ac8215046a 0x3b44a98023001a)) (q (w 0x15c2006c06d01d2 0xddc006c00d00da 0xb344ff860280bb 0x1344a8822f06ce) (w 0x23fc00682390bf6 0x144c2b4800d0972 0x8e42fd828f0572 0x45c12140c1801a))) (q (q (w 0x306006805d0182 0x3042ff89550f1d 0x15d2060c05d001a 0x17400680c111ba) (w 0x38602e82428183 0x386070805d12ad 0x24a2097c62d0b4d 0x1a0409786bf0c6a)) (q (w 0x5cc0d082b90a26 0x1340068099047a 0x1743ac80eb00c2 0x1ac10d878c825f) (w 0xf143f786bf0c26 0xbec03085a70272 0x15ac2a884a7035a 0x69404c823c8273))))))) (q (q (q (q (q (q (w 0x1a0407581290272 0x129c097805d0eb2 0x38606080e10972 0xb1434186f70d25) (w 0xa3c2ed412f8c46 0x1764075804d04ce 0x3ac026812f01f6 0x4be15c85130952)) (q (w 0x1d1409783d90c69 0x5ac246412f878a 0x15ac3c6413994c6 0x1ac10d81738252) (w 0x1d6400683c5025e 0x1740d680eb00c2 0x70c1c78156825f 0x123c13c80bf05fa))) (q (q (w 0x166c0b5862b0272 0x1d1407687590bf2 0x80c0d680eb00c2 0x1a4a09cc48300ba) (w 0x11041338457051e 0x3ac02682c1059a 0xae405f8513036a 0x1d14076813902e6)) (q (w 0x1740d684a90972 0xc2419a4139825e 0x3ac09c806b80d6 0x4e6097805d035a) (w 0x4bc09c821b00d5 0x1ae02e80eb035a 0xfe25d81a9007d 0x30407580e100d6)))) (q (q (q (w 0x1d3c2f8406b80ba 0x38607d85d28183 0xd8c07083510c7d 0x64c30e828f009a) (w 0x38631e805d01d6 0xfe02e803f01d5 0x129c32384a901c1 0x8f201fc745007e)) (q (w 0xfc0f488cd034a 0x3403580c101d6 0x77a006c75500ba 0x2dc3a9403f859a) (w 0x254c3a9811480bb 0xafc1c78a2c80d7 0x4be254844e81c3 0x160c1a883830d3d))) (q (q (w 0x4ba09cc4a90d22 0x63c3bc825b04aa 0x1d4c0c3412f87fe 0x4bc0c7818b0082) (w 0x10141e6412f87fe 0x59c0d88679089a 0xbec25c81410e2a 0xffc0c78187007a)) (q (w 0x76409c86c282cf 0x5f415b89a305f6 0xc742108779083e 0x63c2088009007a) (w 0x37209cc3ff025e 0x45c04ec5e3013a 0xf74226867912fa 0x8ec17d84b90786))))) (q (q (q (q (w 0x1de415d841f0842 0x4e40c781890316 0x19e20b5c3ff025e 0x4ec0a18115013a) (w 0x10843bc82bb02d6 0x4e40c581890476 0x2761ff812f031e 0xffc04e84a90cb9)) (q (w 0x184c0cf811e813b 0x18ac246411f8972 0x12e403f83c28273 0x11cc2c8813880ff) (w 0x47c03f83c50cc6 0x4bc17d841f02ce 0x1fe1ff818f030e 0x47e32885570ca5))) (q (q (w 0x17a209cc8e51409 0xe0c09dc9770b06 0xde41c18a048287 0x37404f808d01da) (w 0x1c6c254814301b6 0xafc2a383f90572 0xf0c1ee844d0cf2 0x104425c81d90246)) (q (w 0x27409782fb02da 0xf401c80410012 0x1de415b842102fa 0x63c1ff807f083e) (w 0x1de415b86f2811b 0x4ea0a1c18f07fe 0x9da09dc4a90822 0x4ea0b3c815044e)))) (q (q (q (w 0x205433c81670286 0x5f40c7841f011a 0xbec097800900fe 0xde409c413b87fe) (w 0x6d42a3808b07f2 0xae438d833f057e 0x83425480330262 0x27c07681fd005a)) (q (w 0x59c09d80db01ba 0xadc04688150cf2 0x10843bc841f04aa 0xf403f823702fa) (w 0x104400480410072 0xffc17d818f02da 0x622016c09d025e 0xffc016818b001a))) (q (q (w 0x47c32e402d831e 0x6b416f816d0822 0xb2a016c02d07fe 0x11840c482b300e6) (w 0xffc016877905d2 0x63c20f818f0972 0x18bc222402d87fe 0xdfc3284041888e)) (q (w 0x17c203fc65f0caa 0x16544a787d3111e 0x100431f408d81e2 0x15402d85f0813b) (w 0x3b43218a38813f 0x3b407440db8ba6 0x2ac04d809f01e3 0x39204dc5d301da)))))) (q (q (q (q (q (w 0x9c2e980ed0f36 0x3d404e40278136 0x27601385950137 0x21c450d82850155) (w 0x3b432180f50c7e 0x27401385950ba6 0x39406b809a813b 0x274013859501da)) (q (w 0x3bc2ca40278ba6 0x26e01385b701b6 0x3b404d808d0c7d 0x9e01385b70ba6) (w 0xe2432181550709 0x1cb41c2408d81f6 0x2760ac8a588137 0x113a04fc20508bd))) (q (q (w 0x5d42f540ab84fa 0x36e116891681af 0x1d9a08fc21906f9 0x71c38b883f03fe) (w 0x3342fa412f8396 0x3432c40c98192 0x4ee00680328273 0x177a0a1c41301c1)) (q (w 0x1d3a0aac659144e 0x4cc1784159911e 0x12a4095857a82cf 0x117c19a83b882d7) (w 0x2f42b0816b03b6 0x109c3548a0f071e 0xea412f84250856 0x4b40958127032e)))) (q (q (q (w 0x3d42d1416b89ba 0x26b416681cd0ed2 0xeac1d4842b08a2 0x5ac34681550d36) (w 0x97c347831282e7 0x5ae1d7817302d6 0x109420387411359 0x5d61d583a7094e)) (q (w 0x4cc0ba82f10d51 0x5cc019816b0c86 0x22404280e882d7 0x109c22889ad03a2) (w 0xeac1d4816b0d4e 0x2160b9812b024e 0x81c38782151211 0x283c09980bd098e))) (q (q (w 0xe9c4c680330a7a 0x4ac09681270752 0x11941de81db0c86 0xeb41d38085035a) (w 0x11a402340858cb2 0x170c1e785de8113 0x19640aa869b01e6 0xd44209852a82d7)) (q (w 0x2344135805682e7 0x19f424d82690d6a 0x1a6c1d483ad12f6 0x49c312821502aa) (w 0x148c0b5812b025a 0x1ab409c80330252 0xb8404e4057810a 0xe742598709088a))))) (q (q (q (q (w 0x55434d866d0c0a 0x15440b586250376 0x1ab409c80330252 0x77a02bc057010a) (w 0x1432042c59f149a 0x59c2ba409d8432 0x1b5a093c5f10a12 0xb1c478412b80ae)) (q (w 0x982096c33f0562 0x15c37d413980ae 0x4e02b801282ab 0x158a008c0570021) (w 0x15c1a6416780ae 0x5d602b82f682d7 0x10220bec05709b1 0x15c196418780ae))) (q (q (w 0x63e02b84848317 0x5120cfc0570a3d 0x15c1f1414580ae 0x68e02b8a668343) (w 0x161a09bc057026d 0x15c0a541a580ae 0x6a602b86f48297 0x8720d5c0570e31)) (q (w 0x15c3b341c580ae 0x7ce02b82868397 0x16120fbc0570681 0x15c20a41fd80ae) (w 0x35602b80d483ff 0x26a083c057020d 0x15c097409b80ae 0x4be14487a280af)))) (q (q (q (w 0x94412785590fe9 0x94423982fc8403 0x144c0b681ae840b 0x94412782b907f6) (w 0x215433b41af884e 0xb3403c8411017e 0x150c133825d0ba2 0x93c15c81650a26)) (q (w 0x6d40e6859907de 0x3c405f4079835e 0xb3420888550cee 0x9742e8804d032a) (w 0xfec289854304ce 0x94412782b902ca 0x199403c803307de 0x27b4327407984d2))) (q (q (w 0x193a03cc0790ce2 0x1bc415f40f1938e 0x6563108133076e 0x1e4337825101e2) (w 0x14d43d983b081e3 0x94410d8677017a 0x6be10a80790cde 0xec412e854b07e9)) (q (w 0xafc29a85110a8e 0x19bc128824f017a 0x10ac078867100f2 0x6bc07a824c841b) (w 0x114c0da82b109fe 0xbbc33482f30b32 0x14d41d883c508a2 0x151c1fa8411017a))))))))) (q (q (q (q (q (q (q (q (w 0x3c43388251057e 0x10ac12780790cde 0x19bc0ca820d0cca 0x1e0203cc25100f2) (w 0x80433940f184a2 0x20ac33740f580f2 0x129c05e853501e2 0x193c31080f50ce2)) (q (w 0x19c40b783fa81e3 0x14d41d883cb1206 0x19ac128824f017a 0x19cc07881930006) (w 0xe337864f00f2 0x13421e86ff0ba1 0xedc133825d0262 0x14d428885470762))) (q (q (w 0x94412780bd057e 0x1e4339866f01e2 0xe32780030cca 0x151c12887f50ce1) (w 0x93c03c8673057e 0x3c4001864f029e 0x18e40f5864e8007 0xa41c140798006)) (q (w 0x18840dc808e81e3 0x199c18885070ea6 0xb6427c802106a2 0x13407680f90b32) (w 0x18e412780eb01ca 0x8c283408f8006 0x2e405b80b506e2 0x3d6001863900f2)))) (q (q (q (w 0x6e43ab408f811e 0x23c33280730c42 0x166407680eb009a 0x18e407a80e501f2) (w 0xb4a047c6690006 0x175a07ac07904a2 0x9a4332408f811e 0x93c26b8266829f)) (q (w 0x13c3868598832b 0x53c0478195009a 0x1c141db408f8c42 0x3d405e81db0a6a) (w 0x18e4047866f04a2 0x81403c408f8006 0x54c09a414f8cee 0x412883b70d9e))) (q (q (w 0x604781930006 0x10d44f98227031d 0x137c000866f0282 0x99c0ee804d09da) (w 0x2f428981db0a6a 0x1412782b901ea 0x53c04780030c72 0x1742000c6650c9e)) (q (w 0x146c2a181d5095a 0x944127816505fa 0x240c21b84dd0cce 0x403c864f011e) (w 0xe13281388003 0x3aa002c1750705 0x3e4546405b80b6 0x23e40e863e80f3))))) (q (q (q (q (w 0x3c00586b712c9 0x3bc3b940f5816a 0x1a0c531862481df 0x22ec46a8138826b) (w 0xc5c29c81098212 0xf1c2be82d70846 0x190432284c50056 0x4340a88a11017e)) (q (w 0xafc394876d0336 0x18942e681350376 0xc5c084414f8002 0xb5c16a85050c7e) (w 0x884015811d05a2 0x17bc320864d0c8a 0xae00085cd0376 0x42633188e51475))) (q (q (w 0xb5c4bd83190555 0x85c084873b0dc6 0x13c500802b06c2 0xafc312814f009a) (w 0xae09a82b90e36 0x40298051000d 0xd4419e85e280a3 0x1a4c25380b30172)) (q (w 0x14e4b0823f047a 0x14c3508a270bc9 0x1440ce816d0cbe 0x2fc0ed809310a6) (w 0x1b1c36f8209040e 0x1aac308864901c6 0x59428d81350056 0xafc39480bd098e)))) (q (q (q (w 0x197c51185e48057 0x64c36f873f00a3 0x24e07c861a80a7 0x402c80d10989) (w 0x426268833480b3 0x64c3e1411d88da 0x2763cf809c829f 0x54604b857f0bc9)) (q (w 0x28aa0a9c14108e9 0x864077418f81f2 0x65623b85e481df 0x3ac007800b00ea) (w 0x6be32f800d018e 0x17240d780630139 0xcc06380eb02a2 0x197c3a280ed001a))) (q (q (w 0x1334272819c813b 0x7a446681310562 0xcc026809d0c92 0x197c063800d01d6) (w 0x4ae09585a8813b 0x142a0a8c0010a05 0x400341af8002 0x7560008528800f)) (q (w 0xaa20edc0011441 0x437641dd8002 0x60008a588403 0xcc29f81950b51) (w 0x363248219001a 0x10cc006419588ce 0x362e4809d032a 0x340cb80290801)))))) (q (q (q (q (q (w 0x4e407f87da840b 0x34183820504c6 0x17941e78a6a801b 0xfc40ea42058d42) (w 0x207413c83510fe2 0x71435f80530906 0x38c1db83b5071a 0x2f401987390a6a)) (q (w 0x192414682a302ca 0x7ac35c854f0272 0x1aac134826b04c6 0x81435081970d26) (w 0x9d418186be80a7 0x1a840cb869304e2 0x3418380530d06 0x122c2f241c5848a))) (q (q (w 0x836023802b0066 0x1044206830f0929 0xa2c35f81d50306 0x1fc438887390512) (w 0x120c0d686ab02ca 0x9fc106881d06a2 0x153c0e2827304ca 0x8143508693035a)) (q (w 0x91418380530d06 0x1d8a0c1c197001a 0x1a8434987691016 0x17240cb8029040a) (w 0x14c0c18021032a 0x360068245060e 0xe12010c43102ed 0x48c0a6405381aa)))) (q (q (q (w 0x100c17885a48247 0xdd453e414d8b4e 0x78408d81e1094a 0x5420bbc4a511c6) (w 0x13c0cc4007800e 0x50423541518372 0x106414d81848307 0x2dc2ea418585d2)) (q (w 0x3fc0fe40cb8196 0xf6402b811c832b 0x7164c68032823b 0x67a0fec3db0065) (w 0x8160d8821102c6 0x5de3a8829702ed 0x1432089c1130065 0x9e4061420d842a))) (q (q (w 0x13d4291824d0ade 0x39e07388fc8187 0x198c539818d0b71 0x8760ab848c831b) (w 0x22b2061c0c30891 0xa41c2422181da 0x6cc0b181a2845b 0x88406441638362)) (q (w 0x3943d481a39046 0x15407441b381da 0x6ce07681030366 0x884076872501c9) (w 0xc7c09c41b38366 0x8ce076838504fa 0x224c072803b0f51 0xd7c119423582c2))))) (q (q (q (q (w 0x8d42c980ed070a 0x68e0d981a301da 0x5d2119c8db0065 0x68c0d980ed0f96) (w 0xca0bac1b30b26 0xddc07241a3839a 0x5d60ba822101da 0x223c4a787d30be9)) (q (w 0xdea0d9c47701f2 0xca0e6c2c30e4e 0x84c01941c7838e 0x43c086819c8427) (w 0x39c0b188fc833b 0x164414f40e78282 0x5041d242218cc6 0xb940fc42358066))) (q (q (w 0xe0432a42378386 0x39a11dc6630b22 0xe8c22240e7886a 0xd540ef424f8742) (w 0xcbc10e4251859e 0x17cc09482210ad6 0x2fc33184730b22 0x80210ec6550c6e)) (q (w 0x9441b681af0652 0x4344838610835f 0x7ce0f98032821b 0x4c61d281310ebd) (w 0x772044c0890065 0x1da440e8329065e 0x776094857706a2 0x58a100c1c3112d)))) (q (q (q (w 0x4fc4ac821103ca 0x79c31d41638862 0xca0f2c63d0c8e 0x1d2c019407180e2) (w 0x10a4240821e83cf 0xca10fc2ef05da 0x85424e42518982 0x7060e0824c84ab)) (q (w 0x1942126c7690ca5 0x85c0e0425d881e 0x78e11381e28383 0x8601081c9033d) (w 0x9320cfc02d08a9 0x85438b41c984ba 0x8a6114883c84bf 0x30a010c4310041))) (q (q (w 0xa061c1290aa2 0xcac24c4003860a 0xe841cf83b284c3 0x9de131813884e7) (w 0x201a078c1f701e1 0x194c12682cd025e 0x77623981dc825f 0x38e201836b01c5)) (q (w 0x194c2cb836b0cbd 0x1fe539807e83ef 0x66a13cc7690c79 0x178402781bd0266) (w 0x6f62ec85e50b1a 0x1cd212bc2570669 0x16e42cb865114e6 0x1d6c48e836e850b))))))) (q (q (q (q (q (q (w 0xa1e1538431094a 0xca0c0c1810065 0x1b4019413f827e 0x1d60c9807480db) (w 0x6220d8c1b10065 0x64c0e841898326 0x5060a0803283a3 0xca030c0610065)) (q (w 0x64c21c407380e6 0xa2e21b80328513 0xca0e9c19303a5 0x64c1e9428d8b12) (w 0xa6e47f8032852f 0xca14fc1930725 0x24c401942a3923a 0xaa63ac8032854f))) (q (q (w 0xca155c9b90065 0x26f401942b3938a 0xaee38a8032856f 0xfaa162c19307bd) (w 0x64c36842cf8326 0x7fe0c981fe85a3 0xca169c6e10065 0x64c0ec42d5890e)) (q (w 0xbb60c988d883b3 0x218a178ca2b0065 0x7c01942f38326 0xbde0c98a92803f) (w 0xca17ec4e10065 0x4dc01943138bd6 0xc5e4a98032826f 0x1cfa091c1930245)))) (q (q (q (w 0x64c0a4431f8326 0xca64d980328293 0xca032c0650065 0x64c0b442ad855a) (w 0xcae0c9845a82d3 0xca035c06b0065 0x35c019405780ae 0x19e033803281af)) (q (w 0xca11cc2390065 0x23e4019405d80ba 0x3d60c980f4865b 0xca0a9c1530065) (w 0x474019418f831e 0x60e0c18032823b 0xca0c9c2050065 0x840194205866e))) (q (q (w 0x8a611480328043 0xca073c0e70065 0x4bc019432f88d2 0x58e0b18032825f) (w 0x812019c2870065 0x44c2cb420581ee 0x8dc5398361050f 0x1954094836502ea)) (q (w 0x1644331865f0cb6 0x8042cf42378406 0x8c0bf42018c46 0x175433f81b10552) (w 0x8dc21280bf036a 0x2ec0d5417f80e6 0x6cc2ea41ab80e6 0x5fc1be81b18b2e))))) (q (q (q (q (w 0x6cc2cb417f8436 0x6bc26281bf046f 0x2fc09485230baa 0x6fe2f986570ca2) (w 0x6fa19bc1b30b49 0x198c0ba865502fe 0x6fe07d805282ff 0xce60e182b70b2d)) (q (w 0x5fc05fc65f017e 0xd060df85d4867b 0xd8419ec17f067a 0x165c06a8386869b) (w 0x3561be85d501f6 0xcf41a6865f0436 0x5fe331817502fe 0xd0c38080310ec1))) (q (q (w 0x6ec0e085f30cb6 0x4a427a86570cbe 0x8da018c2b1099a 0x86e28685d50386) (w 0x1752102c2050ba9 0x8140e4803301ee 0x197c10d82190b72 0x5d41f780310caa)) (q (w 0xe141a9843e8067 0x26a102c2590712 0x814019409b81f6 0x1752019c1fd02fe) (w 0xc401941ab8356 0xaa2018c17507de 0x14b40d5812f0166 0xf1419a40338572)))) (q (q (q (w 0x9ac2fa8309076a 0xb3429280bd0a6a 0xcc0ff8133049a 0x5fc19886550cb6) (w 0x61418382768067 0xce018803305c6 0xca0c2c3090271 0x26c2ea403382ea)) (q (w 0xc1409c40338066 0xcc40bf83d50e26 0xb640d841ab8062 0x6ac32a8651049a) (w 0xc40d381750066 0x81612c83848357 0xcc0188713028a 0x1094058817f0356))) (q (q (w 0xce13480318062 0x8ec03f84ef050d 0x1fe12e865f0cc6 0x1dc42cf41458caa) (w 0xcc101814482ff 0x2fe05f8662828b 0x1941894145828a 0x10e0218181051a)) (q (w 0x1c92032c1750289 0x51607b857f0546 0xb6432981770ca1 0xc6c1a58351059a) (w 0x165c0a28a73031a 0x1954018842d0366 0x175410185910cc6 0x5de0ba866308e6)))))) (q (q (q (q (q (w 0x17540bb81bf00c9 0x198c1b0865e80cb 0x198a0bbc17500ca 0xc41d78203043a) (w 0x3520c0c1770876 0x5dc03282030b22 0xc2032c1750302 0xc2032c06504ea)) (q (w 0x72432a40d59162 0x1df404985f482ef 0xb94292826d0b2e 0x194c3b485d5059a) (w 0x195415e80310cbe 0x3540ba817702ea 0x37404380d88127 0x20fc08e846d064e))) (q (q (w 0x1c4c0b5813900ae 0x21c12d8334810f 0x11b2043c5d507b2 0x15e12682cd00ae) (w 0x1754043826f0e49 0xcc01880650126 0x1c5c06d85b8810f 0x132c1668059072a)) (q (w 0x1954329865106a2 0x10b401985f30cae 0x24c06a80650062 0x27a02cc175010e) (w 0x136c0208171095e 0x13542a884cd0ac2 0x85c09482b1017a 0x195c32f86250376)))) (q (q (q (w 0xc41d783ef0be6 0x165a043c0650906 0x6ec0e180bb031e 0x194412e80c30baa) (w 0x120c2f9865f0caa 0xc40328033075e 0x422049c03302ee 0xf64237841b039e)) (q (w 0xc403280330126 0x16e2019c17500b2 0x16610a8219142a 0x16602c83390a19) (w 0x24e32f80650066 0x24c2628391010d 0x197c09484f50382 0xebc1f785f30cae))) (q (q (w 0xe6410240878062 0xcc018808707b2 0xc413a817500ca 0x1fd401a816e8063) (w 0x197432f81c10286 0x13d432b865b0e56 0xc40b285430252 0x1cac3c0403382ea)) (q (w 0xc405e85350cb6 0x5da019c033006b 0xbc405980c9025e 0x165c2dc80fd125e) (w 0x195410d85790432 0xae429681290aa2 0x19632f80310cba 0x197c0328059017e))))) (q (q (q (q (w 0x432032c17500b3 0x104c0204087821e 0x197c0dd870306c2 0xcc1d785f30cba) (w 0x194094855109ea 0xa52019c1750062 0x85c2bb800103aa 0x189409482e105ba)) (q (w 0x104c1b081bb0676 0x17cc01986550003 0x197c018865d0cae 0xb3406f403380b2) (w 0xc40dd865d0676 0xce32f80590066 0x13c16d83f3045d 0xca020c1510e0e))) (q (q (w 0xb40e2403382ea 0x14340da847080b3 0x24e0a285d480cb 0x80c110865514e6) (w 0x198c3c481b0813f 0x4a427a809f017f 0x12cc01f8454813f 0x7c0b680e10822)) (q (w 0x148c28681b511c2 0x16e201fc04b0252 0x196c01f82190126 0xc4101865d0caa) (w 0x5d401a8033013e 0xfe1a08032806b 0x71c20e4035806a 0x12c415740938096)))) (q (q (q (w 0x17540a28a73141a 0x195410186630b22 0x12c0cf801e813f 0x6c2dc401f8426) (w 0x6d40e38323122e 0x1da41668213003e 0x27c1cd81c50ca6 0x12c01a82030caa)) (q (w 0x6e01983410066 0x81c10481b70ad9 0x7e15884f30a1a 0x5f416588cf03ad) (w 0x13c11b40c98852 0x14cc02680c90ca2 0x2fc13085d5048e 0x4a427a80330406))) (q (q (w 0x7c10a80bd0a6a 0x6c01a86570266 0x5d42f980310cb6 0xcc1a0809e8037) (w 0x4a427a80be806b 0xa01ac175006a 0xcc28681b50e3e 0x15c12f80350036)) (q (w 0x6c01a80330caa 0x194019400382ea 0x21b202bc0350036 0x15c10a83d705fe) (w 0xcc00181d905f6 0xc401a82030036 0x5f2001c03f02ea 0x454309401b8616)))))))) (q (q (q (q (q (q (q (w 0xc31b40318236 0xa9c20581928067 0x2d411c813f03ce 0x1cc074828b01f2) (w 0xcc2ea80358552 0x1cbc41b403f85a6 0xc324864d0c8a 0x15e01f80bd0a6a)) (q (w 0x1a7430586d90761 0x15c03880470d42 0x15e01f80bd0a6a 0x7f201ac05d0069) (w 0xd42ee405780ae 0x15c0198071008e 0x84085405784d2 0xb4c159822b044e))) (q (q (w 0x1cc01980e9006a 0xc4414d402180ae 0x1cc145806583c2 0x8404fc26b041e) (w 0x35c09b40218516 0x264c24d40b58516 0x23d411582111092 0xd413182fd0216)) (q (w 0x914075823901d2 0x84019826b00e6 0xdca010c26900ae 0x1dc201ac2630612) (w 0x15e32f85970da6 0x1c414580650639 0xcc0398251007e 0x8e40c3873080cb)))) (q (q (q (w 0x1c4032828b048a 0x9a401f80210066 0xfe38981848043 0x302021c28b0085) (w 0x10c001826b012e 0x10e145809f0552 0xb5400881c70169 0x91414d40118042)) (q (w 0x84c00940658516 0xd6c186817d0126 0x17417e810a813f 0x1cc075822501d2) (w 0x1c410f80650022 0x196039802106ba 0x7f411c835b0021 0x10c032826b013e))) (q (q (w 0x4613480330042 0x8602d86e910f5 0x3ac0a78095052d 0x1963cf84928087) (w 0x53a038c04d00c6 0x40402b407383da 0x11c32a80e91126 0xcc15880710066)) (q (w 0x11e0ba826b0022 0xd1430187d30bb9 0x2560dc849280e3 0x198c09083410ca9) (w 0x9a41358033008e 0x27e1838166808f 0x2d617787130295 0x17540fb87250521))))) (q (q (q (q (w 0x2fe135801103fe 0x15e439282910b2d 0x154405f865d0baa 0x9ac15c81290e36) (w 0x2fe198865f0caa 0x17d403480cb01d5 0xcc135807304d6 0x1a61348011017e)) (q (w 0x41422a82ed12fd 0xfc149841905d2 0x9a4021829700c6 0x10a4058826b0022) (w 0xcc0348043808e 0x9ac167801080e7 0x11bc0e840b18066 0x3ac00d8063018a))) (q (q (w 0x184c46b8999022a 0xbec18e81e10162 0xcc25d826b0022 0x1cc02380690852) (w 0x27c17487308037 0x9ac21482450182 0x1a4039801b013f 0xa5a00dc003008e)) (q (w 0xd4008803304d6 0xc542644035808e 0xcc1358263029e 0x460238011006a) (w 0xc7400880430065 0x11c21484bb016a 0x27a00dc01b0022 0xc008801b06ba)))) (q (q (q (w 0x460ba8269008e 0x8d4044401b80fe 0x95c138401b8036 0x6c11483e90022) (w 0xcc11a8033065e 0xc44221806a8037 0xcbc1b8814107ee 0x4c434e40358022)) (q (w 0x5fa021c0030c7e 0xff4073821500c2 0x1a9405e85350086 0xc31f803500ce) (w 0x150200dc01b0d42 0x19340dd86250f6a 0x4400d89a70a8a 0x842021c0030c92))) (q (q (w 0x11e31282150292 0x49402380cb1505 0x134075853b03ea 0xac410a86f90926) (w 0x6c0dd80430c4a 0x151430c80c28037 0x192021c2d70376 0x197a023c04d12ba)) (q (w 0x7da00dc6550036 0x25ec0cb897700f2 0x4a4291801b0ca2 0x58a00dc0330022) (w 0x6c32f406580da 0x19e066824a8037 0xd200dc01b0ca9 0x1ae01980698622)))))) (q (q (q (q (q (w 0xfdc04b851700ad 0xcc00d832f056e 0xcd202bc01100d6 0x8a401a830907d2) (w 0x1202bc0570066 0x65a002c2a10052 0xa8c3a7406b80ae 0x1ce07d83e50652)) (q (w 0x34c03cc3170e9d 0x6c019806b00e6 0x2401485b080ff 0x6c02b806b0022) (w 0x1ac122807e80d7 0x23ec0ac405780ae 0x2a1a035c1010eb6 0x15c019810105a2))) (q (q (w 0x8c1b8407f8036 0x8e00882f307ee 0x19442cb804f0c59 0x3ec02f40898022) (w 0xafc288808880bf 0x15e32f805700fe 0x6c01980730ba9 0x3a401d8a9680e7)) (q (w 0x85436980ff0a2e 0xcc02b801b0c4a 0x175202bc65f00e6 0x6c312821500be) (w 0x6e32f807300ae 0x15e35b87d30e9d 0x3a41f6803b1495 0x1c201dc22b01ca)))) (q (q (q (w 0x64437e86b701e6 0x17e076888f0076 0xaac1f38a97053d 0x15fc05b822b01d2) (w 0x17c0818345129e 0x9e001802701da 0x274a00dc1750035 0x50411482fb055a)) (q (w 0xf6401982bb0306 0xccc0e6405f8036 0x18fc32685cd0b6e 0x7ca038c01b0006) (w 0x68c038801b00b2 0x12c11980610226 0xfbc0ee40598036 0x2cc1a381e50c7a))) (q (q (w 0x12ec288852d0582 0x165415f82b905b2 0x190431f863b0c9a 0x12c21d80110006) (w 0x1a603480618036 0x253c3ae81210c05 0x17407b857f0546 0x1952039c5d500e3)) (q (w 0x1fe008852306f2 0x1cc03f40898252 0x164030812900d2 0x164162803280b3) (w 0x66c01282c280b3 0x6e416c855f02a2 0x195c3288597009e 0x13d415c84d30022))))) (q (q (q (q (w 0x9615884cd0252 0x442ea86dd0509 0x16411a803280c3 0xc44033874e80d3) (w 0x1840198059069e 0x15c2ea40618caa 0x19e02c8033069e 0x1d3c05b857f00fd)) (q (w 0xd3c034801101ea 0x4a403380590066 0xccc012405980c2 0x164008870b0cc6) (w 0x9632a806700d2 0x175401281bf0035 0x165c3698772804b 0x165c027809480b3))) (q (q (w 0x92030c0110ca2 0x3dc01d402582ea 0x4c0aa80928077 0x17c01a81e30612) (w 0x6c019832f0452 0xb641244013804a 0x18fc0d98595009e 0x6fc00180110c76)) (q (w 0x4c15f85110036 0x134418080a0806b 0x26fc01b81cb08de 0xf64132813d01d6) (w 0x1d3c14b8371016e 0x4407a801b0366 0x9400d81bf0076 0x8a012c013006a)))) (q (q (q (w 0xd3c14f80eb0176 0x4c01a80f5004a 0x65c009c5d50022 0x1fc03080708047) (w 0x8c0d981290562 0x21ec4b140258066 0x9432a86630242 0x15a012c0330046)) (q (w 0x19419640218042 0x1d3c03c806d027e 0x4c00d804b00ba 0x4a427a8058806b) (w 0xb7c0e2819500d6 0x6c01280130066 0xee07d822c806f 0x4c01b8011004a))) (q (q (w 0x54c01a40258baa 0xd60198013004a 0x2a5c10a837d0b2d 0x2242bf80f7016e) (w 0x940118021006a 0xd62010c5d50066 0x19742cb828f06a2 0x4401d40358ca6)) (q (w 0x6c00984270736 0x5d42ea80250042 0x1b409f832c8043 0x69c00180c100f2) (w 0x6c02580130066 0xe009805d048a 0x9c0d381b30069 0x4c00d80210046))))))) (q (q (q (q (q (w 0xc00886510caa 0xe00d83410baa 0x129c001400d801a 0x4e0f780028023) (w 0xa00dc0cf0005 0x31c00140218172 0x9611f80028047 0xa013c2430005)) (q (w 0x8f400140338482 0xde2548002806b 0xa01dc1ad0005 0x5e4001404b83d2) (w 0x15e3a28002809f 0xa02cc7e50005 0x239c001405d8bda 0x1860fd800280bf))) (q (q (w 0xa032c9030005 0x24ac00140678716 0x1ae490800280d3 0xa036c9cb0005) (w 0xa64001407193da 0x126024800280e7 0xa03cc3770005 0x29c001407f944e)) (q (w 0x24e1e780028113 0xa04ac44b0005 0x13740014097896e 0x2862808002813f) (w 0xa053c6d50005 0x7ac00140b18b76 0x2de1528002816b 0xa05cc1690005)))) (q (q (q (w 0x4ec00140bb9446 0x2fe4d382788007 0x191c16e841303a9 0x174a061c6410c92) (w 0xc8426440c5811a 0xe62055c27d0156 0x2ac0d2838304fe 0x31e45084c88157)) (q (w 0x14e2064c16d004d 0x183a066c77501c6 0xae438d836d02ae 0x33e23981290ad6) (w 0x6bc0678a530a19 0x1aaa069c2b90e36 0x3561d083a303e2 0x9a06bc20b0069))) (q (q (w 0x26401940d9822e 0x36c02d80d881b7 0x217c2d940db8162 0x8c065805f0112) (w 0x37e03a80ea81bb 0x17406c40e18006 0x99c4bd8a0481c7 0x3ac02685d90bc6)) (q (w 0xdc4bb8569013a 0xae438d851301c6 0x27240e9808a81c7 0xc1415a833507c2) (w 0x1722045c34906d2 0x132c2ec821905ae 0x51c2a680e7817e 0x13c01c808b12ee))))) (q (w 0x13fc013816d008a 0x39c30b40398562 0x153410a849d078a 0x202c01c803712ee) (w 0x13fc2a880e300aa 0x6cc00182b10252 0x1cc07100b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312474501607624384657589761490976),(1,46),(2,616566683599811958333391380594),(3,247613398103517339262421909510),(6,16107061360),(8,2056427),(9,98415552807026),(10,657604719695413264),(13,1794203),(15,282280554168840128482416803872),(16,1286299),(17,1269907),(18,16778674346),(19,16778608794),(20,121510666289266),(21,74962256289203565623631904),(22,16846266539),(24,9187564043220945027206),(25,16778674330),(26,11946770586),(27,2056411),(28,41377089719106388541655146501357068320),(29,2056306),(31,1121528812057813107),(32,911224825362320089969479507985),(33,74957570239688160798171168),(35,130875075234677994501300256),(36,136349844815992),(37,12282388627),(40,131955288055920),(41,132506251952285),(43,1310867),(44,15100747923),(45,10335953031),(46,2048147),(47,100065961099318),(48,16175128690),(50,1925327),(51,136904365744242),(52,1204366),(53,819754099637698706),(54,1974507),(55,13892796551),(56,1925351),(57,10268860561),(58,7600707155339020124207),(59,15100739608),(60,1269894),(63,1843357),(66,106393737249296278226206736),(67,166042362306595),(68,131951798304880),(70,123707273224246),(71,8264961050187745640480),(73,1286297),(74,84671657459826),(75,15772041355),(77,15101190301),(78,16107331696),(79,1949915),(80,12349530267),(83,1794195),(84,132506251886616),(85,75264487744117670694994035),(87,7822140148965404983432),(88,15771844747),(90,1499250),(91,1794187),(92,824237906243698735),(93,13892821137),(94,420),(95,72543592885135473153327136),(96,80273610948662),(97,4237468297676673070213432591312851402897293366),(98,15100985398),(99,1121530463741853905),(100,16778477611),(101,1269899),(102,58490900162361300769442754117562064928),(103,2454456322104574280654095697330208),(104,25841274978329),(105,2454456322104574294174792197357600),(106,202326246465583),(107,833266547787358362),(108,1125984579036987526),(109,137454725316753),(110,792354167407133238030317772832),(111,7600752191885049643055),(112,927826195298467974),(119,1441182120482643985),(120,1085491219885834354),(131,1013431426220671090),(139,94018043199622),(140,98416089710726),(143,247723820176318481),(145,8892384585907574980655),(147,579425458335458254081504469039),(148,413),(149,1080987616164053008),(150,69520835506133846121111594),(154,74962256181103973447884832),(166,70730646769464017850589200),(172,824246702538104970),(173,436899746691678225),(174,72543851193608898044100723),(175,1053962166686457949),(176,85772108693537),(185,34156102444244244965482528),(186,33),(189,1121525512046796914),(196,1053936882281431087),(197,13893206163),(203,1794162),(206,166029410197518),(208,136905372565688),(210,1035951623313670344),(211,16175161458),(212,8892366595152189915296),(217,1286289),(222,747788327763976664990756560943),(229,9187564043223227007144),(236,75264524655623515695136815),(237,1837523630058872904),(239,1585320401323032608),(240,14698537099),(241,136901480063123),(248,1657386792527921199),(252,124523824041332732282142752),(256,4868332964278993633521064904949792),(262,12415533088),(280,85772107980855),(290,1204338),(293,10335953035),(295,202317723639856),(297,126457663258778),(298,16712007737),(313,196819494412326),(314,15772475506),(317,279801350429790208583092281358),(320,126457662742662),(321,12987016787981636993041),(324,8855513644349823500335),(328,113809990828177),(330,53332488683552),(334,11476877451),(344,432),(348,428),(351,424),(355,69520835506133846053937167),(373,6174760986),(377,126456119320623),(379,1053939631060500527),(380,1085495067303846033),(381,15705333875),(385,58830382391375),(387,1745010),(391,16443531378),(399,1080943079164600352),(402,995412626375909512),(405,11142482000992471924750),(410,136904768651379),(411,126454374121488),(415,26391433527334),(427,26391433527310),(428,29319845682389375690997777),(430,15772278898),(432,544997681010171936),(439,75566719235055617733378182),(441,9187559539075991535731),(444,871584749101432061770966245408),(446,30789479956497),(451,132506252443793),(459,15705358563),(460,136904768725107),(488,136905372786803),(507,8486484171884657164403),(512,15101296793),(513,8486322008206566809616),(523,15200626076826045120544),(551,8486484175187219120243),(556,1103481976277581939),(561,1121516166331908211),(566,1121528813870252208),(580,12349530259),(585,15975704552955713945614),(609,4206308036808745959442),(610,224856839094306),(613,53332488618016),(614,3547439),(617,3514641),(625,3383599),(632,136901480038569),(633,3547447),(639,3547457),(646,3758489632),(647,3383631),(651,15100756121),(658,129206576603275),(659,1116971880478548015),(666,3449191),(668,8486511180284925698087),(671,30789479899153),(678,11806997156850347401248),(690,12987016787981905428497),(703,10537353369),(729,684627416971264024),(742,136351656902713),(743,113810192154769),(760,819735405792378934),(763,34155991763780352531103776),(766,13892788369),(769,1008886590141939808),(774,1657386792460615727),(777,1121528813870399654),(785,1080987069696835665),(786,62126165450784),(794,128108541362310),(876,9150621011627119288416),(877,15101190289),(879,1117024661197946937),(897,1441214006924009504),(905,136905372541043),(909,3514721),(910,34155733486838174024327200),(916,3481903),(921,13892796555),(925,1117015865104793657),(935,100615112966278),(945,1080984870673580113),(950,3481969),(961,13892845703),(964,11806461172968749006865),(975,131951059410991),(976,1657386792460615728),(982,136351858401432),(1009,13892845707),(1035,50033081270286),(1040,16779141327),(1045,16779141351),(1062,16779190507),(1071,11806425144171730042905),(1087,16779190479),(1095,10738606215),(1097,15100747918),(1147,75264635363109004216041653),(1155,1360149213027319846),(1175,10268844167),(1177,119857237205085),(1181,1080977169931051089),(1185,1117015863360421977),(1198,100615113023631),(1201,1261703),(1206,1013429777154179228),(1211,123159933321309),(1212,1013429776415981724),(1213,12987016787981905813536),(1226,8855450586257318068368),(1236,927827294809759825),(1237,981899631557959818),(1280,1116992772810154000),(1282,8265123242997524987979),(1314,819738704729284624),(1329,1117005969499996217),(1348,100615716946054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9a022c0b101c1 0x854231404f853a 0x13c01b879f0a1a 0xe400180e1001e) (w 0x4406d403984de 0xc14484ba80ab 0x66a02ac03900aa 0x1764026897b0a72)) (q (w 0x1c6c04e81bb01d6 0x118c15884cd0572 0x6cc4bb854d042a 0x15401b82b109fe) (w 0x126202ac0030072 0x384007808b88b2 0xc7c0b68215006a 0x1543cf8039025a))) (q (q (w 0x22c01a40db8006 0x4b418f816d042a 0x1543cf80db0016 0x1772005c0030072) (w 0x179438d85d912f6 0xe601089770572 0x2e00580558036 0x124c02381bb0139)) (q (w 0x11e15880eb009a 0x2e02a80030016 0x8c42a6405584d2 0x36e066833e8117) (w 0x174a070c73301b1 0x2ee05d85fd0116 0x38e08b81190069 0xd4035845911ed)))) (q (q (q (w 0x1ac0b680da80d7 0x2ec3cf831f042a 0x13fc070803704c6 0xc15c82b10e36) (w 0x1a035c0550016 0x9ec18c8017005e 0x1594141807d00f6 0x14e4201841705ca)) (q (w 0x1544087832b049e 0xd5c269871b099a 0x1e7c15c82b10252 0x244075804d00c6) (w 0x1540058003013a 0x1e005806f00d6 0x1c03c826b0015 0x1d3c13482f2800f))) (q (q (w 0x9ac00bc0030e66 0x156003800b005f 0x9ac02a80cb1511 0x1e0ba800b000e) (w 0x4d431280430e75 0x1432005c02b075e 0x1a8436f86c7019e 0xac09a83af0016)) (q (w 0x1c15884cd010e 0x1d403440438006 0x36202ac00f00e6 0x1a601b81e10622) (w 0x18c0cd82690199 0x2740dd80eb009a 0x1c6c266873301c6 0xc03482b90562))))) (q (q (q (q (w 0x10e021806f0086 0x222005c00b0bc9 0x9ac024805f06c2 0xc02180210016) (w 0x11c0014007800e 0x834050400b800e 0x1c00181bb0087 0x2c01085e50016)) (q (w 0xa7406c400782ea 0xfda005c037004e 0x76400140278062 0x9c05882fb07ee) (w 0x132a013c00b000e 0x113a018c9771352 0x11b418883090e26 0x3ac03a80810106))) (q (q (w 0xc013800f00ae 0x2c406c4027800e 0x250c14a40378022 0x1c6c1bc81b312ee) (w 0x3f401840478572 0x2c023857f01ca 0x92c2cf400b804e 0x1a9431f86030f12)) (q (w 0xac427f80030016 0xc44023400b804e 0x3c03a81b30bba 0x9c00580eb00aa) (w 0x2134003400b8006 0x258c00540278022 0x80c05b80c08017 0x2e40754031814e)))) (q (q (q (w 0xc018800900b6 0x35c24e40098016 0x30430983d9007a 0xc6075820307ee) (w 0x13c41ec82f90395 0xbcc0f1803f00ea 0xc018800f0096 0x166a018c0eb000e)) (q (w 0x6e42d085ad01a6 0xac42668493033a 0x1a245028816807b 0xebc01e867b0d3e) (w 0xf602683f712ba 0x12243d681890069 0xf4007804b00aa 0x10ec00180eb0062))) (q (q (w 0x2c013800905f6 0x3aa003c963000e 0x26401a400980c6 0x532005c35702da) (w 0x9a4093800b0372 0x24075804d0e66 0x2601380070006 0x2e01682f708a9)) (q (w 0x5c003806f0011 0x1e003806f000e 0x844bb82eb0bb5 0x5d400380b30036) (w 0x1140808056800f 0x173a004c007006e 0x19400440178202 0x1c08080e48013)))))) (q (q (q (q (q (w 0xe644ca8334804f 0x31427f808a805b 0xc600380030562 0x85401bc37d0b19) (w 0x69417a81a1007b 0xc409186130e26 0xc00482fb000e 0x173401b4031804e)) (q (w 0xc0138031007f 0xdf4312812a804f 0x3ec04680530432 0xc0038077004e) (w 0xc604580c4804f 0x3c02b810101bd 0x18d41dd809e808b 0x94a016c02d02ba))) (q (q (w 0x257401683d10e26 0x88c293402d81d6 0xb415880370926 0x11403f804d12ba) (w 0x1c013807701d6 0x1ccc07140278006 0x2c01a402d804e 0x17417382c906e6)) (q (w 0x98c0c583090132 0x3ac03f803f001e 0x5c004800304d2 0xbc0168007004e) (w 0x1c28b8963004e 0x45c012400982ea 0x8c06581190017 0x404008888f0012)))) (q (q (q (w 0x1b4055400f800e 0x6c00380111056 0x58418f40178012 0x10a012c5cd0042) (w 0x213401240278f3e 0x58401340118022 0x5c008806d0042 0x3e0048003001e)) (q (w 0xac427f888f01b9 0xe1c0ec81a88023 0x25e417d81750022 0x564010801b0202) (w 0x32c00380030202 0x3e00780090046 0x291406280ef0151 0xac427f80370062))) (q (q (w 0x3c0b08003000e 0x282008c0090042 0x8400bc037042a 0x8400781610022) (w 0x1e2007c0030012 0x240038101111e 0x960b0803e8023 0x840128161002d)) (q (w 0x24001800f0022 0x224c00c8324801f 0x84200896d00f2 0x3c07f80090036) (w 0x47c00a400f800e 0x8c06585b30be2 0x1b6c0b0800304d6 0x3c00380090042))))) (q (q (q (q (w 0x44135874e8023 0x2400780230196 0x3fc3c180788023 0x2400780070022) (w 0x2613a802a800f 0xec019400f800e 0xe4003817b000e 0x46003819702ea)) (q (w 0x440018175001d 0x460038196801f 0x1c6c0d980410109 0x24cc271850f0eda) (w 0x13d427d84fd02be 0xb5c0ba87030e3a 0x5d410c80be802b 0x171c0b985be802f))) (q (q (w 0xc0088015002e 0x56003800d02ea 0x1042cf81b30bb9 0x13ec271850f0eda) (w 0x18fc34f885f09ea 0x5d400180150b82 0x560078007001a 0x1e8449d81b30bb1)) (q (w 0x1a0442f84fb0eda 0x5433d85bd0c76 0x340dd8175001e 0x1782007c003000e) (w 0x9cc2614015866e 0x82410380a50222 0x14fc06880150266 0x5d400380030432)))) (q (q (q (w 0x2f429a82b109e6 0x171c18185be802b 0x6cc2e94017802a 0xa3c1a883590b2a) (w 0xc00b86470c7a 0x69c030819702ea 0x86400f4017800e 0x1a642e0863f0a72)) (q (w 0x6600380030c02 0x5c2de80150c75 0x1c03081750032 0xb1c0cc400f801e) (w 0x26ac206816d120e 0xc3c22380970822 0x31c271876d02f6 0xe0c3b184f509f6))) (q (q (w 0x14014885f0376 0x1c401d8077001a 0x1c001800f034e 0x3c06281750022) (w 0x1c0048002800b 0x14003803b109a 0x1e842f1400582ea 0xb3407d84fb0eda)) (q (w 0xe0c1c281bb10be 0xc03b8029001a 0x44002800f000e 0x1600780c502ea) (w 0x3c002800701e1 0x1c05a40058022 0x1c1ae8005800a 0x3e13480048013))))))) (q (q (q (q (q (w 0x252008c03b10fd 0x1c00d81e100de 0x32419f4015800a 0xa4404d80cd0f3e) (w 0x21fc05a808b0042 0x148c27a80070076 0xc00280150252 0x76c0614017801e)) (q (w 0x131400c808f0792 0x104c30680c503e2 0x18f4323864901a2 0x21c00b85b70c8a) (w 0x15442bb84cd01aa 0x120c05a81290562 0x1c01d887f0006 0x24002800f002a))) (q (q (w 0xc7c31280508013 0x2d400485cd0022 0x5d40028003000e 0x914292836e800b) (w 0x13c04a4009859a 0x1c01d826f00f2 0x1cec36c8200801f 0x7e427181bc802b)) (q (w 0x3400a85e90ba6 0x1e7c00280070126 0x56001800f0c46 0x2ba00bc5fd0009) (w 0x1c04983070502 0x14039892f01fa 0x10bc3f1836e8033 0x3f449780730032)))) (q (q (q (w 0x6e00280070076 0xf1427f82550a99 0xc0ef85f70a5e 0x25dc2ee80050126) (w 0x1c0028093032e 0xc007801b0f3e 0x3c00d8623003f 0x2200dc007001a)) (q (w 0x1c01d801f04d6 0x1c006801b085e 0xc00b802a8013 0x20840048015001e) (w 0x62004c0070076 0x3600780050bfa 0x1c2f180010ba5 0xc15f876d01aa))) (q (q (w 0x5604980048003 0x542f280010bb9 0x2415f8729010e 0xda000c1750006) (w 0x1b400040099402 0x2b400e8634802b 0x914051803d093a 0x340028093060e)) (q (w 0xe5c00380670006 0x298a007c015001e 0x25dc004873b02b6 0x140498197006e) (w 0x1c006800f0006 0x5d400380010022 0x100408383888003 0x400280ff000e))))) (w 0x1f8c009800a8007 0x1c01d80030f06 0x1400080ff00b2 0x7016a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h108 h111 h123 h126 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u35 := (R u99 Z1746 99)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1334 82),Z2736,Z3999⟩,⟨Z387,(R u99 (R u98 Z1829 98) 99),(R Z3017 u126 126),Z4109⟩,⟨(R u79 Z812 79),Z2059,Z3620,(R u79 Z812 79)⟩,⟨Z1065,Z2476,Z3882,Z1065⟩⟩,⟨⟨(R u99 (R u65 Z127 65) 99),(R u32 Z1412 32),(R Z2804 u126 126),Z4020⟩,⟨(R Z509 u66 66),(R Z1903 u97 97),(R u127 Z3162 127),Z4137⟩,⟨(R u82 Z903 82),(R u105 (R u98 Z2151 98) 105),Z3756,(R u82 Z903 82)⟩,⟨Z1158,(R u34 (R u18 Z2557 18) 34),Z3910,Z1158⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u94 94) u95 95),Z2878,Z4042⟩,⟨Z652,(R Z1982 u55 55),Z3320,Z4159⟩,⟨Z961,(R u105 Z2308 105),Z3801,Z961⟩,⟨(R u32 Z1200 32),(R u99 Z2639 99),Z3931,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2935 u41 41) u59 59) u61 61),(R Z4062 u29 29)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z2028,Z3517,(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,⟨(R u82 Z1000 82),(R Z2376 u126 126),Z3837,(R u82 Z1000 82)⟩,⟨Z1262,Z2682,(R Z3955 u14 14),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u59 59),Z2749,Z4005⟩,⟨Z399,Z1852,Z3091,Z4124⟩,⟨Z821,(R u107 (R u105 Z2094 105) 107),Z3639,Z821⟩,⟨Z1072,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3886,Z1072⟩⟩,⟨⟨(R Z189 u66 66),Z1429,(R u127 Z2840 127),Z4026⟩,⟨Z585,(R u34 Z1917 34),(R u127 Z3166 127),Z4144⟩,⟨(R u82 Z910 82),Z2235,Z3761,(R u82 Z910 82)⟩,⟨Z1171,(R u98 (R u82 Z2583 82) 98),Z3914,Z1171⟩⟩,⟨⟨Z275,(R u32 (R u30 Z1620 30) 32),(R (R Z2884 u55 55) u64 64),Z4046⟩,⟨(R u79 Z657 79),(R u99 Z2003 99),Z3335,Z4165⟩,⟨Z966,(R Z2326 u111 111),Z3808,Z966⟩,⟨Z1214,Z2653,Z3936,Z1214⟩⟩,⟨⟨(R u79 Z341 79),(R u107 (R u99 Z1789 99) 107),(R u105 Z2948 105),Z4085⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),Z2040,Z3543,(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R Z2381 u126 126),Z3854,(R u82 Z1012 82)⟩,⟨Z1273,Z2696,(R Z3959 u14 14),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2753,Z4009⟩,⟨Z406,Z1877,(R (R Z3096 u59 59) u64 64),Z4128⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 (R u105 Z2103 105) 107),Z3684,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2511,Z3899,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1442 u96 96),(R u127 Z2847 127),Z4030⟩,⟨(R Z617 u108 108),(R u98 Z1936 98),(R u62 (R u30 Z3196 30) 62),Z4148⟩,⟨Z917,Z2241,Z3774,Z917⟩,⟨(R Z1180 u95 95),(R (R (R Z2615 u35 35) u55 55) u59 59),Z3920,(R Z1180 u95 95)⟩⟩,⟨⟨Z316,(R u34 (R u1 Z1669 1) 34),(R Z2906 u128 128),(R Z4053 u29 29)⟩,⟨Z664,Z2014,Z3357,Z664⟩,⟨(R u18 Z972 18),(R u62 Z2332 62),Z3826,(R u18 Z972 18)⟩,⟨(R Z1229 u96 96),Z2664,(R Z3943 u14 14),(R Z1229 u96 96)⟩⟩,⟨⟨Z345,(R u99 (R Z1795 u97 97) 99),Z2965,Z4093⟩,⟨Z795,Z2046,Z3575,Z795⟩,⟨(R (R Z1048 u22 22) u29 29),Z2435,Z3861,(R (R Z1048 u22 22) u29 29)⟩,⟨Z1282,Z2706,Z3984,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1400 32),Z2782,Z4013⟩,⟨(R u105 (R u65 Z452 65) 105),Z1893,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4133⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2128 34),Z3733,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2538 u97 97),Z3904,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1492,Z2855,Z4036⟩,⟨(R u79 Z647 79),(R u98 Z1948 98),(R u127 Z3254 127),Z4154⟩,⟨Z949,(R (R Z2297 u41 41) u61 61),Z3792,Z949⟩,⟨(R u32 Z1190 32),(R u99 Z2623 99),(R Z3924 u29 29),(R u32 Z1190 32)⟩⟩,⟨⟨Z330,(R u98 Z1737 98),(R Z2911 u128 128),(R Z4058 u29 29)⟩,⟨(R Z720 u94 94),Z2020,Z3493,(R Z720 u94 94)⟩,⟨(R u18 Z985 18),Z2357,Z3831,(R u18 Z985 18)⟩,⟨(R Z1234 u96 96),Z2678,(R Z3949 u14 14),(R Z1234 u96 96)⟩⟩,⟨⟨Z362,(R u34 Z1813 34),(R Z2989 u26 26),Z4104⟩,⟨(R u79 Z805 79),Z2053,Z3616,(R u79 Z805 79)⟩,⟨Z1057,(R Z2456 u64 64),Z3874,Z1057⟩,⟨(R u82 Z1322 82),(R (R Z2724 u55 55) u61 61),Z3993,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1341,Z2746,Z4000⟩,⟨Z388,(R u98 Z1837 98),Z3071,Z4110⟩,⟨Z814,Z2060,Z3632,Z814⟩,⟨Z1069,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3883,Z1069⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R u32 Z1413 32),(R Z2805 u126 126),Z4022⟩,⟨(R Z510 u66 66),Z1905,(R u127 Z3163 127),Z4138⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3758,(R u82 Z906 82)⟩,⟨Z1159,(R u34 (R u18 Z2560 18) 34),Z3911,Z1159⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u94 94) u95 95),(R (R Z2880 u55 55) u64 64),Z4043⟩,⟨Z653,(R (R Z1983 u35 35) u55 55),Z3324,Z4160⟩,⟨Z962,(R u105 Z2309 105),Z3803,Z962⟩,⟨(R u32 Z1202 32),(R Z2642 u123 123),Z3933,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u107 (R u99 Z1777 99) 107),(R (R (R Z2938 u41 41) u59 59) u61 61),(R Z4063 u29 29)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),Z2029,Z3536,(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨(R u82 Z1007 82),(R Z2378 u126 126),Z3847,(R u82 Z1007 82)⟩,⟨Z1264,Z2690,(R Z3956 u14 14),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1369,Z2750,Z4006⟩,⟨Z402,Z1854,(R (R Z3092 u59 59) u64 64),Z4125⟩,⟨(R Z829 u96 96),(R u105 Z2097 105),Z3641,(R Z829 u96 96)⟩,⟨Z1074,(R (R Z2487 u108 108) u128 128),Z3895,Z1074⟩⟩,⟨⟨(R Z190 u66 66),Z1430,(R u127 Z2841 127),Z4027⟩,⟨(R (R Z613 u75 75) u108 108),(R u34 Z1922 34),(R Z3175 u126 126),Z4145⟩,⟨(R u82 Z912 82),Z2236,Z3762,(R u82 Z912 82)⟩,⟨(R Z1176 u95 95),(R u98 (R u82 Z2586 82) 98),Z3915,(R Z1176 u95 95)⟩⟩,⟨⟨Z287,(R u32 Z1623 32),Z2891,Z4047⟩,⟨(R u79 Z658 79),(R Z2008 u111 111),Z3337,(R u79 Z658 79)⟩,⟨Z967,Z2329,Z3813,Z967⟩,⟨Z1215,Z2654,Z3937,Z1215⟩⟩,⟨⟨Z342,(R u107 (R u99 Z1790 99) 107),(R u105 Z2957 105),Z4087⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z2042,Z3553,(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨Z1021,(R u63 Z2385 63),Z3858,Z1021⟩,⟨Z1274,Z2697,Z3981,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1393 u75 75) u95 95) u123 123),(R u62 Z2755 62),Z4010⟩,⟨(R u1 Z420 1),Z1881,Z3112,Z4129⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 (R u105 Z2106 105) 107),Z3686,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,Z2512,Z3900,Z1129⟩⟩,⟨⟨(R u1 Z207 1),(R Z1446 u96 96),(R u127 Z2849 127),Z4031⟩,⟨Z618,(R u98 Z1937 98),(R u62 (R u30 Z3197 30) 62),Z4149⟩,⟨Z935,Z2242,Z3784,Z935⟩,⟨(R Z1181 u95 95),(R (R Z2616 u55 55) u59 59),Z3921,(R Z1181 u95 95)⟩⟩,⟨⟨Z319,(R u34 (R Z1729 u2 2) 34),(R Z2907 u128 128),(R Z4055 u29 29)⟩,⟨Z669,Z2016,Z3397,Z669⟩,⟨(R u18 Z974 18),(R u62 Z2341 62),Z3827,(R u18 Z974 18)⟩,⟨(R Z1230 u96 96),Z2665,(R Z3944 u14 14),(R Z1230 u96 96)⟩⟩,⟨⟨(R u79 Z346 79),Z1799,(R u62 Z2966 62),Z4095⟩,⟨(R u32 Z796 32),Z2047,Z3579,(R u32 Z796 32)⟩,⟨Z1051,Z2446,Z3866,Z1051⟩,⟨Z1285,Z2710,(R Z3985 u29 29),Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1401 32),Z2783,Z4014⟩,⟨Z486,Z1894,(R (R Z3121 u108 108) u123 123),Z4134⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2131 34),Z3735,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2539 u97 97),Z3906,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1493,Z2859,Z4038⟩,⟨(R u79 Z648 79),(R u98 Z1950 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4155⟩,⟨Z950,(R (R Z2299 u41 41) u61 61),Z3794,Z950⟩,⟨(R u32 Z1191 32),(R u99 Z2626 99),Z3926,(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1739 98),Z2912,(R Z4059 u29 29)⟩,⟨(R Z721 u94 94),Z2021,Z3495,(R Z721 u94 94)⟩,⟨(R u82 Z997 82),Z2359,Z3832,(R u82 Z997 82)⟩,⟨Z1235,Z2679,(R Z3951 u14 14),Z1235⟩⟩,⟨⟨Z377,(R u34 Z1814 34),Z2994,Z4105⟩,⟨(R u79 Z807 79),Z2054,Z3617,(R u79 Z807 79)⟩,⟨Z1058,(R Z2458 u64 64),Z3875,Z1058⟩,⟨(R u82 Z1323 82),(R (R Z2726 u55 55) u61 61),Z3994,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1343,Z2747,Z4002⟩,⟨Z389,(R u98 Z1838 98),Z3085,Z4111⟩,⟨Z816,(R u107 (R u105 Z2091 105) 107),Z3633,Z816⟩,⟨Z1070,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3884,Z1070⟩⟩,⟨⟨(R Z165 u2 2),Z1423,(R u127 Z2834 127),Z4024⟩,⟨Z515,(R u34 Z1906 34),(R u127 Z3164 127),Z4139⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z3759,(R u82 Z907 82)⟩,⟨Z1167,(R u34 (R u18 Z2561 18) 34),Z3912,Z1167⟩⟩,⟨⟨(R u65 Z239 65),(R Z1499 u95 95),(R (R Z2881 u55 55) u64 64),Z4044⟩,⟨Z654,(R (R Z1984 u35 35) u55 55),Z3328,Z4162⟩,⟨Z963,(R u105 Z2320 105),Z3805,Z963⟩,⟨Z1211,Z2647,Z3934,Z1211⟩⟩,⟨⟨Z336,(R u107 (R u99 Z1780 99) 107),Z2943,Z4079⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z2031,Z3540,(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R Z2379 u126 126),Z3848,(R u82 Z1009 82)⟩,⟨Z1265,Z2691,(R Z3957 u14 14),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1389 u95 95) u123 123),Z2751,Z4007⟩,⟨Z403,Z1860,(R (R Z3093 u59 59) u64 64),Z4126⟩,⟨(R u18 (R u1 Z833 1) 18),(R u105 Z2100 105),Z3665,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),Z2488,(R Z3896 u14 14),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1436,(R u127 Z2843 127),Z4028⟩,⟨(R (R Z615 u75 75) u108 108),(R u34 Z1923 34),(R u62 Z3194 62),Z4146⟩,⟨(R u82 Z914 82),Z2239,Z3763,(R u82 Z914 82)⟩,⟨(R Z1177 u95 95),(R u98 (R u82 Z2587 82) 98),Z3916,(R Z1177 u95 95)⟩⟩,⟨⟨Z300,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2898,Z4048⟩,⟨(R u79 Z659 79),Z2011,Z3339,(R u79 Z659 79)⟩,⟨Z969,Z2330,Z3816,Z969⟩,⟨Z1218,Z2655,Z3938,Z1218⟩⟩,⟨⟨(R u79 Z343 79),(R u99 Z1791 99),(R u105 Z2958 105),Z4088⟩,⟨Z777,Z2043,Z3559,Z777⟩,⟨Z1023,(R u63 Z2390 63),Z3859,Z1023⟩,⟨Z1277,Z2699,Z3982,Z1277⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1394,(R u62 Z2767 62),Z4011⟩,⟨(R u65 Z449 65),Z1886,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4130⟩,⟨(R u82 (R u65 Z859 65) 82),(R u105 (R Z2115 u97 97) 105),Z3688,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1132,Z2525,Z3901,Z1132⟩⟩,⟨⟨(R u1 Z213 1),Z1490,(R u127 Z2850 127),Z4032⟩,⟨(R u79 Z645 79),(R u98 Z1942 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4150⟩,⟨Z938,(R Z2247 u43 43),Z3787,Z938⟩,⟨Z1182,(R (R (R Z2619 u35 35) u55 55) u59 59),Z3922,Z1182⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1735 98),(R Z2909 u128 128),(R Z4056 u29 29)⟩,⟨Z701,Z2017,Z3488,Z701⟩,⟨(R u18 Z981 18),(R u62 Z2343 62),Z3829,(R u18 Z981 18)⟩,⟨(R Z1232 u96 96),Z2670,(R (R Z3945 u14 14) u29 29),(R Z1232 u96 96)⟩⟩,⟨⟨Z349,(R u34 Z1810 34),(R u62 Z2971 62),Z4097⟩,⟨(R u32 Z797 32),Z2051,Z3614,(R u32 Z797 32)⟩,⟨Z1052,Z2448,Z3868,Z1052⟩,⟨Z1286,(R (R Z2721 u55 55) u61 61),(R Z3986 u29 29),Z1286⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z1404,Z2795,Z4017⟩,⟨Z491,Z1898,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4135⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R u34 Z2134 34),Z3738,(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2541,Z3908,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1494 u94 94) u95 95),Z2871,Z4040⟩,⟨Z650,Z1958,Z3317,Z4156⟩,⟨Z952,(R Z2300 u61 61),Z3799,Z952⟩,⟨Z1192,(R u99 Z2630 99),Z3928,Z1192⟩⟩,⟨⟨Z332,(R u98 Z1740 98),(R (R (R Z2933 u41 41) u59 59) u61 61),(R Z4060 u29 29)⟩,⟨(R Z722 u94 94),Z2025,Z3496,(R Z722 u94 94)⟩,⟨(R u82 Z998 82),Z2368,Z3833,(R u82 Z998 82)⟩,⟨(R (R Z1256 u26 26) u29 29),Z2680,(R Z3952 u14 14),(R (R Z1256 u26 26) u29 29)⟩⟩,⟨⟨Z378,(R u99 (R u98 Z1826 98) 99),Z2995,Z4107⟩,⟨(R u79 Z808 79),Z2055,Z3618,(R u79 Z808 79)⟩,⟨Z1063,(R Z2459 u64 64),Z3880,Z1063⟩,⟨(R u82 Z1328 82),Z2727,Z3997,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1363 u31 31) u59 59),Z2748,Z4004⟩,⟨Z394,(R u98 Z1841 98),Z3087,Z4112⟩,⟨Z818,(R u107 (R u105 Z2093 105) 107),Z3635,Z818⟩,⟨Z1071,(R (R Z2485 u111 111) u128 128),Z3885,Z1071⟩⟩,⟨⟨Z172,Z1424,(R u127 Z2837 127),Z4025⟩,⟨Z565,(R u34 Z1916 34),(R u127 Z3165 127),Z4142⟩,⟨(R u82 Z909 82),(R u98 Z2163 98),Z3760,(R u82 Z909 82)⟩,⟨Z1168,(R u98 (R u82 Z2577 82) 98),Z3913,Z1168⟩⟩,⟨⟨Z244,(R u32 (R u30 Z1617 30) 32),(R (R Z2883 u55 55) u64 64),Z4045⟩,⟨(R u79 Z656 79),(R u99 Z1991 99),Z3333,Z4163⟩,⟨Z964,(R u105 Z2321 105),Z3806,Z964⟩,⟨Z1212,Z2652,Z3935,Z1212⟩⟩,⟨⟨(R u79 Z340 79),(R u107 (R u99 Z1781 99) 107),(R u105 Z2946 105),Z4083⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2039,Z3542,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1011 82),(R Z2380 u126 126),Z3849,(R u82 Z1011 82)⟩,⟨Z1268,Z2693,(R Z3958 u14 14),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2752,Z4008⟩,⟨Z404,Z1866,(R (R Z3094 u59 59) u64 64),Z4127⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 (R u105 Z2102 105) 107),Z3680,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1109 82),Z2499,Z3898,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1441 u96 96),(R u127 Z2846 127),Z4029⟩,⟨(R (R Z616 u75 75) u108 108),(R u98 Z1932 98),(R u62 (R u30 Z3195 30) 62),Z4147⟩,⟨(R u82 (R Z916 u66 66) 82),Z2240,Z3764,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1179 u95 95),Z2594,(R Z3918 u14 14),(R Z1179 u95 95)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1666 1) 34),Z2901,(R Z4051 u29 29)⟩,⟨(R u79 Z660 79),Z2013,Z3341,(R u79 Z660 79)⟩,⟨(R u18 Z971 18),Z2331,Z3823,(R u18 Z971 18)⟩,⟨Z1224,Z2656,(R Z3942 u14 14),Z1224⟩⟩,⟨⟨(R u79 Z344 79),(R u107 (R u99 Z1792 99) 107),(R Z2960 u123 123),Z4091⟩,⟨(R u32 Z794 32),Z2045,Z3572,(R u32 Z794 32)⟩,⟨(R (R Z1044 u22 22) u29 29),(R u63 Z2396 63),Z3860,(R (R Z1044 u22 22) u29 29)⟩,⟨Z1280,Z2700,Z3983,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 Z1399 32),(R Z2776 u22 22),Z4012⟩,⟨(R u105 (R u65 Z450 65) 105),Z1892,(R (R Z3119 u123 123) u128 128),Z4131⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3726,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2537 u97 97),(R Z3902 u29 29),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z1491,(R u127 Z2852 127),(R Z4034 u29 29)⟩,⟨(R u79 Z646 79),(R u98 Z1943 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4153⟩,⟨Z948,Z2278,Z3789,Z948⟩,⟨(R u32 Z1187 32),(R (R (R Z2620 u35 35) u55 55) u59 59),Z3923,(R u32 Z1187 32)⟩⟩,⟨⟨Z329,(R u98 Z1736 98),(R Z2910 u128 128),(R Z4057 u29 29)⟩,⟨Z704,Z2019,Z3489,Z704⟩,⟨(R u18 Z983 18),Z2356,Z3830,(R u18 Z983 18)⟩,⟨(R Z1233 u96 96),Z2671,(R Z3947 u14 14),(R Z1233 u96 96)⟩⟩,⟨⟨Z353,(R u34 Z1811 34),(R u62 Z2977 62),Z4099⟩,⟨(R u79 Z804 79),Z2052,Z3615,(R u79 Z804 79)⟩,⟨Z1053,Z2453,Z3873,Z1053⟩,⟨(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),Z3991,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1411 32),(R Z2801 u126 126),(R Z4018 u29 29)⟩,⟨Z497,(R Z1900 u97 97),(R u127 Z3161 127),Z4136⟩,⟨(R u82 Z902 82),(R u105 (R u98 Z2148 98) 105),Z3739,(R u82 Z902 82)⟩,⟨Z1156,(R u34 (R u18 Z2551 18) 34),Z3909,Z1156⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1495 u94 94) u95 95),Z2875,Z4041⟩,⟨Z651,(R (R Z1979 u35 35) u55 55),Z3318,Z4158⟩,⟨Z960,(R (R Z2302 u41 41) u61 61),Z3800,Z960⟩,⟨(R u32 Z1199 32),(R u99 Z2636 99),Z3930,(R u32 Z1199 32)⟩⟩,⟨⟨Z333,(R u98 Z1742 98),(R (R Z2934 u59 59) u61 61),(R Z4061 u29 29)⟩,⟨(R u79 Z752 79),Z2026,Z3503,(R u79 Z752 79)⟩,⟨(R u82 Z999 82),Z2370,Z3835,(R u82 Z999 82)⟩,⟨(R (R Z1260 u26 26) u29 29),Z2681,(R Z3954 u14 14),(R (R Z1260 u26 26) u29 29)⟩⟩,⟨⟨Z379,(R u99 (R u98 Z1828 98) 99),(R Z3016 u126 126),Z4108⟩,⟨(R u79 Z810 79),Z2057,Z3619,(R u79 Z810 79)⟩,⟨Z1064,(R Z2460 u64 64),Z3881,Z1064⟩,⟨(R u82 Z1329 82),Z2735,Z3998,(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
