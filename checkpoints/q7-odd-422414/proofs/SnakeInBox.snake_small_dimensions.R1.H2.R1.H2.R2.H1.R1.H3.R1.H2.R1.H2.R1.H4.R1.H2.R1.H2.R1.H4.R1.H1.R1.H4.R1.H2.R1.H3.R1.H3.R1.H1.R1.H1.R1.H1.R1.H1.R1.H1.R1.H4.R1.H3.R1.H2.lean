import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2563482 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3288719401) (lf 66526963769431) (lf 3162439)) (node (lf 114910844559501) (lf 66524279136297) (lf 8265136760400524181660) (lf 3506559)) (node (lf 50029859676187) (lf 12027736542807803314182) (lf 13577380161132188991536) (lf 16241279006)) (node (lf 1417385) (lf 14027399313) (lf 139104597278908) (lf 119861129461846))) (node (node (lf 10134610055) (lf 63225878470707) (lf 136904298930389) (lf 3514795)) (node (lf 12013756563) (lf 1414163272303001626) (lf 123709823844560) (lf 136349106503696)) (node (lf 981870491076804746) (lf 14564335817) (lf 133605831098546) (lf 868387)) (node (lf 3825606697) (lf 120410819158163) (lf 3187075) (lf 138553095848026))) (node (node (lf 5033287691) (lf 3825639475) (lf 121510733439131) (lf 3441009)) (node (lf 47832447000599) (lf 68723570860085) (lf 57731273252903) (lf 136349643374616)) (node (lf 2080612377) (lf 119860459298954) (lf 139104933028053) (lf 868398)) (node (lf 58827026571307) (lf 14564368595) (lf 3277083) (lf 917610))) (node (node (lf 112710479093899) (lf 1396146674501828646) (lf 123709890978005) (lf 3424633)) (node (lf 963870386017198214) (lf 4094107697) (lf 59930564976683) (lf 133051376877596)) (node (lf 6509764625) (lf 8707854109071898132620) (lf 136905574121656) (lf 117660227125306)) (node (lf 11611234445) (lf 52232641470535) (lf 3424567) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 62125695688721) (lf 66526426865689) (lf 3162451)) (node (lf 7674638247921714299016) (lf 8120639513) (lf 6510338079) (lf 9663922192)) (node (lf 32437673615371) (lf 14430036103) (lf 64329148555315) (lf 12215148598)) (node (lf 1368103) (lf 1008921229187940496) (lf 25636634718) (lf 14362165334))) (node (node (lf 13355901063) (lf 102816619602099) (lf 123709622395033) (lf 3408231)) (node (lf 46731190542357) (lf 103916399648923) (lf 123709823844560) (lf 10939990040)) (node (lf 1286173) (lf 14564270217) (lf 66528306159669) (lf 16241680498)) (node (lf 12416524455) (lf 133605361344659) (lf 3293443) (lf 15033303136))) (node (node (lf 10403029131) (lf 7852204085) (lf 990912328639266970) (lf 3359091)) (node (lf 47832447049751) (lf 8389107757) (lf 1612345848116068390) (lf 10940022812)) (node (lf 2080579601) (lf 7315497035) (lf 1135043461982617780) (lf 16912449582)) (node (lf 58827026554891) (lf 14832836821) (lf 3227941) (lf 16643981424))) (node (node (lf 918828892453707914) (lf 101717107957911) (lf 139103053766869) (lf 3187075)) (node (lf 119307280507029) (lf 581699) (lf 1941613) (lf 1335326)) (node (lf 319523) (lf 1663175) (lf 2072701) (lf 12483084346)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 3473723) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 11879678120) (lf 136903762043093) (lf 3391835)) (node (lf 3422740499) (lf 136901614297257) (lf 1843297) (lf 102264245534736)) (node (lf 102814874558611) (lf 5973286983) (lf 1666395641519685682) (lf 14362632278)) (node (lf 30239724199943) (lf 63227623530515) (lf 1056893) (lf 138552827412566))) (node (node (lf 110510650499207) (lf 102816619585683) (lf 1794139) (lf 3391851)) (node (lf 117108525703317) (lf 103366643761306) (lf 106994141370980030466244642) (lf 10201096216)) (node (lf 990878240020267148) (lf 58829979623499) (lf 112434528969722038816768052) (lf 12214255662)) (node (lf 11879653513) (lf 1089990970819895442) (lf 3449251) (lf 835685))) (node (node (lf 11476787339) (lf 16443154611) (lf 1810525) (lf 3506547)) (node (lf 100615582834823) (lf 139100906021045) (lf 62129454243913) (lf 10469531676)) (node (lf 6509813777) (lf 14027432139) (lf 66528305946681) (lf 119858981978166)) (node (lf 1417261) (lf 14832803989) (lf 3309867) (lf 1417261))) (node (node (lf 9961376916589078724614) (lf 101167352037526) (lf 139103053766813) (lf 3416479)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 68727060930637) (lf 548894)) (node (lf 1368227) (lf 1712209) (lf 14020102025498824900700) (lf 138550948364346)) (node (lf 25841409253391) (lf 119311441649815) (lf 3375425) (lf 25841409253391)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 123709622509721) (lf 3244381)) (node (lf 14161191059) (lf 1116994424494424216) (lf 6510288977) (lf 9664512016)) (node (lf 120409073885339) (lf 14027399367) (lf 134156727894226) (lf 15033720928)) (node (lf 100616656707719) (lf 120410953392339) (lf 8657969249) (lf 14630600794))) (node (node (lf 110511187435657) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3244397)) (node (lf 17044108140563) (lf 4094124085) (lf 860261) (lf 10201382936)) (node (lf 990895282651824268) (lf 14698520779) (lf 136905641320661) (lf 14630469678)) (node (lf 15637749897) (lf 7852433491) (lf 3383707) (lf 917606))) (node (node (lf 13624500363) (lf 12685058197) (lf 68725718605901) (lf 3342709)) (node (lf 118209782145159) (lf 139100905971869) (lf 66528037642281) (lf 10469810204)) (node (lf 6509797401) (lf 15906513101) (lf 13872528070710125068344) (lf 12214730806)) (node (lf 7315267629) (lf 52232775721043) (lf 3522863) (lf 7315267629))) (node (node (lf 79174434898054) (lf 31339772813337) (lf 123709890863261) (lf 3383707)) (node (lf 972878684850667656) (lf 14228750536) (lf 15906472108) (lf 827422)) (node (lf 10773348927599370633250) (lf 12396644407632368042000) (lf 139104664527069) (lf 835651)) (node (lf 1360112928808026126) (lf 118761685827734) (lf 3227973) (lf 1360112928808026126))))) (node (node (node (node (lf 1138823) (lf 62125695688745) (lf 66526426882121) (lf 3162443)) (node (lf 114910844559497) (lf 66524279136281) (lf 9298167940976408625308) (lf 3539327)) (node (lf 50031738724379) (lf 14430052551) (lf 13577380161132188794928) (lf 16643981342)) (node (lf 1482921) (lf 15101206673) (lf 139104060407996) (lf 123159664394326))) (node (node (lf 11208351879) (lf 63225610002451) (lf 123709622493337) (lf 3162467)) (node (lf 14161240211) (lf 1414163272302936090) (lf 15101296856) (lf 138548129792016)) (node (lf 981886983818403986) (lf 15638077641) (lf 2007157) (lf 1335402)) (node (lf 7046832169) (lf 133605361377491) (lf 3195139) (lf 15033213024))) (node (node (lf 2885902347) (lf 4094074931) (lf 121510733373595) (lf 3457393)) (node (lf 30238650327059) (lf 68723570860077) (lf 56631493189671) (lf 138548666662936)) (node (lf 2080612369) (lf 1679437) (lf 139104933028021) (lf 917550)) (node (lf 58827831877675) (lf 14832804051) (lf 3490079) (lf 16643981418))) (node (node (lf 95118293082253) (lf 1396146674501828630) (lf 123709890977997) (lf 3449251)) (node (lf 963870385950048390) (lf 499769) (lf 1630362445917470794) (lf 136349911810076)) (node (lf 794649) (lf 14027415751) (lf 136905573990584) (lf 119859250413626)) (node (lf 15906218155) (lf 47834326425623) (lf 3522871) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 7583703085) (lf 66526963769417) (lf 3424599)) (node (lf 936845489248256140) (lf 101717107974297) (lf 6376087639) (lf 10939924496)) (node (lf 50029859659787) (lf 117661167575174) (lf 64329148424243) (lf 12482723875)) (node (lf 30239724216359) (lf 1728595) (lf 8658067577) (lf 14362214486))) (node (node (lf 13356032135) (lf 100617462112403) (lf 136904298930329) (lf 3424615)) (node (lf 86321931657363) (lf 102816351084699) (lf 1859683) (lf 10200924184)) (node (lf 121506572181645) (lf 15638012041) (lf 68727329415253) (lf 16644333688)) (node (lf 11342766217) (lf 1089990970954121427) (lf 3326211) (lf 133055940280416))) (node (node (lf 11476770955) (lf 7852236853) (lf 120960977617050) (lf 3391859)) (node (lf 47832446984199) (lf 8389107741) (lf 1612345298024710182) (lf 10469359644)) (node (lf 253977) (lf 6241787981) (lf 2039929) (lf 102266795671606)) (node (lf 90068884532266470469812234) (lf 16443449557) (lf 3260709) (lf 16912449648))) (node (node (lf 1171471) (lf 100617327796375) (lf 121510733455517) (lf 3219847)) (node (lf 101715094462601) (lf 614467) (lf 68727060930667) (lf 376862)) (node (lf 352291) (lf 1663119) (lf 68727329366109) (lf 12483117114)) (node (lf 12684992653) (lf 12617996332616565440534) (lf 3522875) (lf 12684992653)))) (node (node (node (lf 1543626759) (lf 11879678096) (lf 119311441764505) (lf 3440987)) (node (lf 5570453523) (lf 136901614297241) (lf 53332690018385) (lf 117657408552976)) (node (lf 120407060603027) (lf 7047028807) (lf 1666395090623021106) (lf 14630469667)) (node (lf 56628540203047) (lf 63228026216531) (lf 8658034801) (lf 123159932829786))) (node (node (lf 92919001325703) (lf 133603213631667) (lf 52233044189259) (lf 3441003)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 1859746) (lf 117657945423896)) (node (lf 990895282651873428) (lf 58829979607051) (lf 112434676543674628493180980) (lf 12482723886)) (node (lf 15637815465) (lf 1089990970954113170) (lf 3482023) (lf 917605))) (node (node (lf 13624270987) (lf 12685090997) (lf 68725987057755) (lf 3539315)) (node (lf 118207768879239) (lf 103916399599773) (lf 62129454243881) (lf 117658213859356)) (node (lf 794655) (lf 14832738507) (lf 66527500640313) (lf 123157516910646)) (node (lf 4094009387) (lf 16443416725) (lf 3359023) (lf 4094009387))) (node (node (lf 9961448974183116652550) (lf 100617260679318) (lf 139103322218709) (lf 3441021)) (node (lf 972861642219094152) (lf 1679561) (lf 68727060930605) (lf 14362001438)) (node (lf 1400995) (lf 62128917192781) (lf 14020102025498824900668) (lf 14362001475)) (node (lf 1360113478899417126) (lf 118211661586583) (lf 3522881) (lf 1360113478899417126)))) (node (node (node (lf 10134560903) (lf 63225610018867) (lf 136903762043081) (lf 3277149)) (node (lf 10403111059) (lf 1531963) (lf 106390194929471084095537232) (lf 9664544784)) (node (lf 120409073868947) (lf 14564270279) (lf 134156727894194) (lf 1335397)) (node (lf 92370185240710) (lf 133605092925651) (lf 1056881) (lf 14630649946))) (node (node (lf 900803498022609030) (lf 8929043885775664726162) (lf 12765570287955624935450) (lf 3342701)) (node (lf 47830433718291) (lf 4094124077) (lf 893029) (lf 10201415704)) (node (lf 2080595991) (lf 13758980235) (lf 136905641320629) (lf 15033172014)) (node (lf 8560118009301034123400) (lf 6241853525) (lf 3211535) (lf 16241279078))) (node (node (lf 7453250302387237781643) (lf 16443220149) (lf 68725987057749) (lf 3252619)) (node (lf 819738705199775878) (lf 139100905906333) (lf 136904835670185) (lf 10469818396)) (node (lf 237585) (lf 15906611405) (lf 13872528070709319761976) (lf 136351656640566)) (node (lf 7315365933) (lf 48934106587207) (lf 3162419) (lf 7315365933))) (node (node (lf 1187857) (lf 3825655849) (lf 139103322218653) (lf 3408255)) (node (lf 972878684850651272) (lf 1630279) (lf 62129722695761) (lf 835614)) (node (lf 1384611) (lf 15101206733) (lf 139104664395965) (lf 868419)) (node (lf 1450033) (lf 118211594469526) (lf 3260741) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 3288719377) (lf 66526426882073) (lf 3244363)) (node (lf 792713258540826760) (lf 8120639541) (lf 6510338139) (lf 83572547584016)) (node (lf 32437673615379) (lf 13490512007) (lf 13577380161131920359472) (lf 16912449566)) (node (lf 1482925) (lf 123709085556881) (lf 1139544861982818492) (lf 14362124374))) (node (node (lf 13355835527) (lf 63225878437907) (lf 136903762026649) (lf 3309923)) (node (lf 14161436819) (lf 1414162721943142426) (lf 15101296848) (lf 85772107743256)) (node (lf 981886983818403978) (lf 14027399305) (lf 68727597867123) (lf 917539)) (node (lf 7046897705) (lf 120410953375891) (lf 3227907) (lf 15033221216))) (node (node (lf 5033517067) (lf 7852171315) (lf 120410684874907) (lf 3482023)) (node (lf 47832446984211) (lf 68723570860061) (lf 1612345848116297798) (lf 10469228572)) (node (lf 253981) (lf 5436448843) (lf 1117027414004367540) (lf 16241279022)) (node (lf 32438747488267) (lf 16443416787) (lf 3522847) (lf 16912449642))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 139103322218715) (lf 3473785)) (node (lf 1253401) (lf 466993) (lf 1630362445917470762) (lf 138548935098396)) (node (lf 794641) (lf 1712331) (lf 1121530463204868280) (lf 123157785346106)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3359035) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 7583703081) (lf 66526963769369) (lf 3490135)) (node (lf 936845489248256136) (lf 136901614297269) (lf 6376087583) (lf 9664053264)) (node (lf 50031738740763) (lf 1646665) (lf 1666395641519816786) (lf 12483584058)) (node (lf 56628003282983) (lf 50033618231379) (lf 8658067569) (lf 133055269191766))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 136903761928345) (lf 3457383)) (node (lf 117108257235091) (lf 103366643826858) (lf 63229100089443) (lf 100065759117336)) (node (lf 121508719730837) (lf 8560262142083443769480) (lf 68727597867093) (lf 16912449571)) (node (lf 15637749927) (lf 981902380739747986) (lf 3350935) (lf 136354475212896))) (node (node (lf 13624254603) (lf 12416622771) (lf 120960977551514) (lf 3424627)) (node (lf 100615582834835) (lf 95509714816837451367415836) (lf 1908841) (lf 100066027552796)) (node (lf 6509813785) (lf 7315529805) (lf 66528306077785) (lf 12214362166)) (node (lf 102815948431499) (lf 14564368533) (lf 3309861) (lf 136355683172466))) (node (node (lf 25840603766799) (lf 101167352135846) (lf 139103053766861) (lf 3375485)) (node (lf 119307280490633) (lf 680003) (lf 62129722712141) (lf 12214255646)) (node (lf 417827) (lf 1630351) (lf 68727329366077) (lf 12483166266)) (node (lf 15906349229) (lf 119311441748167) (lf 3277117) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 11879645328) (lf 123709622509769) (lf 3490139)) (node (lf 82814444134824463330082835) (lf 136901614280857) (lf 6510321753) (lf 119856431841296)) (node (lf 102814874558603) (lf 5973352521) (lf 134706483716275) (lf 14631067738)) (node (lf 56628003266567) (lf 50033618214931) (lf 8658034785) (lf 14630559834))) (node (node (lf 110511187370119) (lf 133602945163411) (lf 51133398278219) (lf 3457387)) (node (lf 954862087519248530) (lf 102816283967642) (lf 16242204834) (lf 119856968712216)) (node (lf 990895282651873420) (lf 12175256454401242972170) (lf 112434676557187076642734132) (lf 548910)) (node (lf 12416524425) (lf 1744981) (lf 3514795) (lf 16241279077))) (node (node (lf 11476885643) (lf 12416622741) (lf 53332555816989) (lf 3228021)) (node (lf 118209782161559) (lf 139100906021037) (lf 66527500754985) (lf 119857237147676)) (node (lf 1946361873) (lf 13758980237) (lf 13872528070710125199448) (lf 12214648886)) (node (lf 7315234859) (lf 9003002018649834406036) (lf 3408175) (lf 7315234859))) (node (node (lf 9731956875) (lf 1515577) (lf 123709890928797) (lf 3473789)) (node (lf 972878684850667668) (lf 1745097) (lf 110016824881924623227781164) (lf 14630469662)) (node (lf 1466531) (lf 62128917192777) (lf 14020102025498824769596) (lf 14630469699)) (node (lf 1360113478899417102) (lf 118761685926086) (lf 3547567) (lf 1360113478899417102)))) (node (node (node (lf 11208302727) (lf 63225475784723) (lf 119311441666201) (lf 3318163)) (node (lf 12013723795) (lf 32439015923739) (lf 123709890961617) (lf 9664593936)) (node (lf 120409073868939) (lf 15638012103) (lf 134156727763122) (lf 835619)) (node (lf 3288670247) (lf 118211795902611) (lf 1056865) (lf 133055537627226))) (node (node (lf 900812294652502150) (lf 8929061900174174208146) (lf 12765570287405265141786) (lf 3285391)) (node (lf 30238650343447) (lf 4094124061) (lf 958565) (lf 10201464856)) (node (lf 2080595983) (lf 120410282221707) (lf 139104664576213) (lf 827438)) (node (lf 1400875) (lf 7852466261) (lf 3244303) (lf 16643981414))) (node (node (lf 86321394720907) (lf 1499191) (lf 68725987057741) (lf 3375481)) (node (lf 963853893275631750) (lf 1135011022429913260) (lf 16644907208) (lf 10469851164)) (node (lf 794653) (lf 14832738445) (lf 136905641107641) (lf 138550679928886)) (node (lf 11879686315) (lf 48934106587159) (lf 3359031) (lf 11879686315))) (node (node (lf 97316510998665) (lf 3825655833) (lf 139103053717661) (lf 3441023)) (node (lf 1269787) (lf 56630687899719) (lf 62129722695729) (lf 868382)) (node (lf 1417379) (lf 14027432081) (lf 139104597410012) (lf 917571)) (node (lf 3288719405) (lf 1777753) (lf 3293509) (lf 3288719405))))) (node (node (node (node (lf 1335431) (lf 7583703087) (lf 66526963769429) (lf 3244369)) (node (lf 936828446616682632) (lf 8120639529) (lf 6510338135) (lf 85771570872336)) (node (lf 50029859659795) (lf 118210990497927) (lf 1990771) (lf 376867)) (node (lf 98967590600866) (lf 123709085524113) (lf 1056863) (lf 14362132566))) (node (node (lf 11208417415) (lf 92487031301390908245950482) (lf 136904298930377) (lf 3359079)) (node (lf 7748434236364146507923) (lf 103916399648939) (lf 15101264080) (lf 10200793112)) (node (lf 981886983751221386) (lf 15638143177) (lf 66528306159701) (lf 1335408)) (node (lf 11879653543) (lf 133605092909203) (lf 3260675) (lf 15033253984))) (node (node (lf 9597722763) (lf 4094107701) (lf 120960977617098) (lf 3539313)) (node (lf 47830836371463) (lf 8389107765) (lf 1612345848116297766) (lf 10469269532)) (node (lf 6509813789) (lf 6241755211) (lf 1135041812513849524) (lf 16643981358)) (node (lf 58827831894059) (lf 14295916693) (lf 3178789) (lf 16241279088))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 123709890977949) (lf 3539321)) (node (lf 84122774184073) (lf 1441222253529727024) (lf 1630361895557480490) (lf 286750)) (node (lf 1335331) (lf 1712327) (lf 136904768684216) (lf 12483076154)) (node (lf 11879686285) (lf 12617996333166656897046) (lf 3391803) (lf 11879686285)))) (node (node (node (lf 89070240874630) (lf 7583703057) (lf 123709622509781) (lf 3359067)) (node (lf 936845489248239752) (lf 101717107875993) (lf 6376054815) (lf 100065222246416)) (node (lf 85232590831888008332066826) (lf 5436416071) (lf 1666395641519816754) (lf 1335363)) (node (lf 56628540153895) (lf 63227757764691) (lf 8658067553) (lf 136353804124246))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 9150593986187843240136) (lf 3359083)) (node (lf 99516339658901) (lf 103366643826842) (lf 106993846205060452603936802) (lf 102264782405656)) (node (lf 846763051944411276) (lf 1663051) (lf 68727597867061) (lf 16912769148)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3416479) (lf 138553498501216))) (node (node (lf 10403045515) (lf 12685058227) (lf 120410617757850) (lf 3473779)) (node (lf 118207768879251) (lf 103916399665309) (lf 66528037642343) (lf 102265050841116)) (node (lf 253969) (lf 7315628109) (lf 66528306077753) (lf 117659958689846)) (node (lf 94569476931722) (lf 16443482325) (lf 3326245) (lf 138555109113976))) (node (node (lf 25840603750407) (lf 101167352135830) (lf 121510733389981) (lf 3391869)) (node (lf 119309428007049) (lf 811075) (lf 68726792478765) (lf 12482723870)) (node (lf 811043) (lf 114362766901390) (lf 68726792364093) (lf 136351925076026)) (node (lf 26941189349415) (lf 119311441748119) (lf 3350935) (lf 26941189349415)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 136904298930391) (lf 3178845)) (node (lf 10134659219) (lf 1116994424628740264) (lf 6510321745) (lf 123154966773776)) (node (lf 120407060603019) (lf 7047094345) (lf 134706483585203) (lf 15033172003)) (node (lf 56628540137479) (lf 102157552558725185994768402) (lf 1056889) (lf 14630568026))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 12765570287955625001034) (lf 3178861)) (node (lf 1237015) (lf 1548349) (lf 827491) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 12175328511995280900106) (lf 139104933028083) (lf 14362001454)) (node (lf 15637881001) (lf 6241820755) (lf 3547567) (lf 868454))) (node (node (lf 13624369291) (lf 16443187381) (lf 68725718605909) (lf 3309941)) (node (lf 118209782145171) (lf 139100906021021) (lf 66528037642313) (lf 123155772080156)) (node (lf 237593) (lf 14832771277) (lf 13872528070710125199416) (lf 12214681654)) (node (lf 4094042157) (lf 1761367) (lf 3457327) (lf 4094042157))) (node (node (lf 9731956871) (lf 3825655861) (lf 139103322218701) (lf 3359103)) (node (lf 7969822186296669536392) (lf 1745101) (lf 139104127393965) (lf 15033171998)) (node (lf 1859747) (lf 62128917192721) (lf 14020102025498287898684) (lf 15033172035)) (node (lf 1360113478899384334) (lf 118761685926038) (lf 3178821) (lf 1360113478899384334)))) (node (node (node (lf 13355786375) (lf 32439284424723) (lf 136903762043033) (lf 3375457)) (node (lf 14161207443) (lf 1414163272303001642) (lf 123709823844560) (lf 133050571571216)) (node (lf 837755303000948874) (lf 13490512009) (lf 1099011914909499570) (lf 1335398)) (node (lf 3825541159) (lf 133605361361107) (lf 3162371) (lf 136354072559706))) (node (node (lf 2885804043) (lf 1482805) (lf 121510733439179) (lf 3375473)) (node (lf 47830836387863) (lf 8389107771) (lf 57731273482279) (lf 133051108442136)) (node (lf 10551960965571011592206) (lf 14698504331) (lf 139104664576181) (lf 835630)) (node (lf 32438747504683) (lf 7852499029) (lf 3490067) (lf 16912449638))) (node (node (lf 112709673787531) (lf 31339772796967) (lf 105181121531399715324264476) (lf 3408249)) (node (lf 963870386017198226) (lf 1135011022027194524) (lf 15638003880) (lf 10469900316)) (node (lf 204817) (lf 15906480269) (lf 136905574121688) (lf 12482797626)) (node (lf 12684992683) (lf 52232775721031) (lf 3408183) (lf 12684992683))) (node (node (lf 114908697043081) (lf 8120639543) (lf 139103053652125) (lf 3473791)) (node (lf 32437673631771) (lf 56630687883271) (lf 13577380161132188991568) (lf 917534)) (node (lf 1482915) (lf 15101206729) (lf 139104597409980) (lf 16643981379)) (node (lf 62125695688749) (lf 66526426882133) (lf 3342661) (lf 62125695688749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea3e8c3a307e9 0x1a323e9c6970412 0x1312346c20f040e 0x131a3eac2e905de) (w 0xbe23ebc16902de 0x1a3428247d98642 0x1f6e33c86268d1b 0x1f763d284cf0f59)) (q (w 0x17ca3efc09b055d 0x3f415745f38b6e 0x1f8e33186608fc3 0x198633086630c81) (w 0xbe23f2c10d0ec9 0x19e42e947e7883a 0x1fa626785548ba7 0x1fae3cb810d0ed1))) (q (q (w 0x16223f6c6810b11 0x19743f7c5b90cee 0x1fce33c865c8fe3 0x1fa426287db0cb9) (w 0x19e42f247f5899e 0x1bfc1bb86888fef 0x17f430e85cc8ff3 0x15623fdc2f102f2)) (q (w 0x16cc31647fd8fe2 0x9ba3ffc4cb0c5b 0x1fc43f448018352 0x1fce3f985dc9007) (w 0x18fa402c27504dd 0x141433b88078cf2 0xbe2404c4cf0b12 0x9ba405c37d0702)))) (q (q (q (w 0x1712406c0cd046a 0x64c0f945c58b6e 0x20462e9863e901f 0x1a0a409c2330559) (w 0x162240ac5890b6e 0x34c1fc467d8cfa 0x1a36267868c902f 0x206624284890de9)) (q (w 0x20643c9848d0ded 0x206e0e381f49033 0x1a5a40ec6eb0dde 0x3a40fc153029e) (w 0x176a11bc175046e 0x5e411385c70cd2 0x176e15f82e6844f 0x1402410c2570a91))) (q (q (w 0xfe2101c20309b2 0x189a411c3190642 0x209627f8627900e 0x209e2ad86610a01) (w 0x1f82414c4eb099e 0x196c2fc47e1856e 0x20b629b851c9057 0x3a417c2d7055d)) (q (w 0xa3c07847118e22 0x16c62d885e09063 0x183a2f0c48b0de9 0x19c42f3460f8cf2) (w 0x1c5638a800e9067 0x3a397c72f001d 0x1c3400748358e32 0x20de1bf82f88e1b))))) (q (q (q (q (w 0x20e6253847708e6 0x118c41b483b8946 0x20f61bd84a4906f 0x108c41fc2f908ee) (w 0x178a420c83b0852 0x11cc17c4815902a 0xce4226484388ee 0x104c3f3484588da)) (q (w 0x211e2d985d68fcf 0x48a424c27504c9 0xbe2091c1250012 0x123c3c8412586f6) (w 0x1fcc132484b8e0a 0x182e331860a8fe7 0xbe42a283590af9 0x1c26384800e909b))) (q (q (w 0x16242eb86450cfd 0x16dc2ec45d783ee 0x213e23682f88bb3 0x1d4c3a784010eb5) (w 0x214e338866e90a3 0x158a2dac5b50b85 0x9fc3d645c3883e 0x17dc17848558ea6)) (q (w 0x5e42d685ce90af 0x173e29b85628b5b 0x121e24784870ded 0x9ca42cc3a507ed) (w 0x177a42dc17102ea 0x14dc28d485d9066 0x1846338861090bf 0x2d2430c3530949)))) (q (q (q (w 0x4b612c83d1025a 0x218e375848f0e6d 0x1e022f0c5e10de5 0x17862f0848f091a) (w 0x1d22432c33f088d 0x1e7a433c6cb0596 0x1322434c703091a 0x123c3c7486b899e)) (q (w 0x189c282478f8e06 0x216e42d800e8c4f 0x121c3c184890de5 0x1e9424486fa890f) (w 0x21be25686fc90db 0x12b43d348718e02 0x21c424487ab10e7 0x1c6424486e890eb))) (q (q (w 0x104c1ce83f68e33 0x66e0b8819a90ef 0x9ba340c6210d01 0x190a43cc0cd0462) (w 0xbdc1c4487b8b66 0x19e4317438985ea 0xa8a43fc65d10fb 0x220e1628881838e)) (q (w 0x1932408c8110a01 0x144042464d8cc6 0x201c31748858096 0x1922403c5010c5f) (w 0xc2401648878cf2 0x1d440c987969113 0x138c43e866c9117 0x223e443863e911b)))))) (q (q (q (q (q (w 0x177e32586710bbd 0x156a448c1b70659 0x94c15748938cba 0x19a42cf4895849a) (w 0x5e400085c7112f 0x226e0e081c91133 0x1c0a44ec40d0ab1 0x19c4325489f8a4a)) (q (w 0x228e443865c9143 0x192e32586710c51 0x1c12452c27f0f85 0x167c000489f913e) (w 0x1774131459f8b42 0x168632e82170b72 0x17522eec5250a21 0x22a62f388a78ce2))) (q (q (w 0x1b02241c3c30905 0x1bfa455c27d04fe 0xa92456c4e309d6 0x16dc2f548af8442) (w 0x17ae29285748b6f 0x132a44ec2831139 0x5dc25a48b18326 0x1fde3fb866c896b)) (q (w 0x224a459c2b50ec9 0x8242824893899e 0x133c2ad437786ee 0x22de291857c916b) (w 0x22e635384890d6d 0x22ee3a984890dd9 0x111c234c469109d 0x204640881f4909f)))) (q (q (q (w 0x22f62c3873b0fa6 0x151238cc719001d 0x13a445b48bf8796 0x122437548b78a1a) (w 0x122437e48c18e76 0x191431a48c38f4e 0x18c2463c5e9118b 0x231c27248c98ce2)) (q (w 0xf141d748c78546 0xadc2f382a29197 0x16dc14f48cd8b5e 0x18c64538630919f) (w 0x1312304c6690c11 0x19a430148a7899a 0xbc419a85f70c07 0x20de230883691a3))) (q (q (w 0x1a72469c4a3094e 0x23561038743040a 0x15da45ac5871169 0x103c17c48d789d6) (w 0x23661fd83f70606 0x236e20a830307f1 0x140a46ec3a3089d 0x198c31548df89d6)) (q (w 0x198e400819a8c57 0xbe2400c30305f1 0xf2417c48e188c6 0xd5c41183f711c7) (w 0x8c015836e9047 0x239e18d83f691cb 0xfe2474c3530895 0x105417c48eb881e))))) (q (q (q (q (w 0xc241fd48ed881e 0x23c621382f891df 0x1432479c21704e5 0x192625685b90c92) (w 0x157c2b382570a8d 0x7cc25f84e491eb 0x18fc2ea86350a02 0x17a42dc85af0b66)) (q (w 0x13ac15185e50bce 0x12fe0e38587058a 0x84a2d7c46111c1 0xad2109c2150302) (w 0x21741314215842e 0x16e61b183f48b67 0x137a2f2c8b709c5 0x17a62af8563036e))) (q (q (w 0x18d62c3888d0aed 0x66a42ec37f0249 0x198c139488d8352 0x1aa6354800e916f) (w 0x16ce45782210b65 0xbc400088970bed 0x64c31384c68bef 0x96c2a44627899e)) (q (w 0x161c31348978af6 0x22be1e184a28c4f 0x5ec00748f787ee 0x23e60e388c682f7) (w 0x128a47dc23304e5 0x15f247ec4a706ae 0x23fe17c83cb09f2 0x21861a0836510c1)))) (q (q (q (w 0x128a480c2330569 0x15f2481c4a50642 0x122c39c49058796 0x96c16f49078e6e) (w 0x1f9c40b42df8af6 0x205e1e785188af7 0x158a484c39f0896 0xfea485c55f036e)) (q (w 0x23a422748e791ce 0x2436119852091d3 0x19ea487c5250ff9 0x162421b89118c22) (w 0x244e242858f08a6 0xa76273829d0a25 0xf248ac4eb09c5 0x181a01ec01f063e))) (q (q (w 0xde61bc82f11056 0x181e1ca838d0bed 0x191433fc67f0b11 0x10a421182f88c8b) (w 0x23c621088f09057 0x162248bc4530875 0x1fc42ad49198cf6 0x246e119851a8fe3)) (q (w 0x2476268837509fd 0x66a40ac81504c5 0x19c448c491f834e 0x1832491c66f1243) (w 0xfa4340c5890d02 0x249e4918570924b 0x24a60cc828f04e1 0x19ea495c1530dd5))))))) (q (q (q (q (q (q (w 0xbc2337c66f0ce2 0x209426245ff8bfe 0x190e32286428ce3 0x1884306464589fe) (w 0x19ee06489248c1b 0x19be2c4866f0aed 0x162415285b70d05 0x24964018742904b)) (q (w 0x1b2a2f1c5f50bc5 0xa41fb45f5858a 0xb14150492d87ea 0x24c62f18266925f) (w 0x17a2499c3fd07e9 0x12343754935882e 0x24e620b849e926f 0x66a49dc0bf0dd5))) (q (q (w 0x24f6136826f004e 0x17a249fc62b0989 0xd6424f4941878a 0x23c44a0494386b6) (w 0xa242ad494185f2 0x162433b86790cba 0x19e626784c48cef 0x179a2fcc5f905e1)) (q (w 0x248615185e79242 0x15f24a2c25b055d 0x43415249478a6e 0x25260178086854b) (w 0x137a4a5c0150995 0x17f417841ad835a 0x148412885488bfb 0x190c346494d8a32)))) (q (q (q (w 0x185631086148d1b 0x98a4a7c11d089d 0x249439f49518192 0x1d0c346873e924b) (w 0xf5605883d48d1b 0x1ce22f3c5e70541 0x11cc2be4953926e 0x1624488843892ab)) (q (w 0x12941e484a69223 0x2566421857c92af 0x9b24adc9250e8d 0x12ca4aec26f004e) (w 0x5d411e44b382ee 0x8ee0ba823a847b 0x8e20e7c173039d 0xf3c44b423982ea))) (q (q (w 0x1fa62c987e8912f 0xcda299c4bd0a65 0xbac19a433785d6 0x72e0b581ca866b) (w 0x14c229ac4bd0a69 0x12ec27a4531897a 0xe5e176839689eb 0x12ba180c2e90601)) (q (w 0x5bc25844af82de 0x21de06788768963 0x24a244ec5951139 0x121448b492981a2) (w 0x80e2c98202922f 0x89a3fac5930fe9 0x5ac44d416d82da 0x181e1768606844f))))) (q (q (q (q (w 0x22d4c5a90001 0x168c00045ab8b56 0x16962d280008b47 0x252000c5a70001) (w 0x171c0bc40958b7e 0x16fe2e481788b4f 0x5e22e3c5cb02f1 0x17ec17841798b9a)) (q (w 0x1626341858885e3 0x188a04ac6210129 0x19a430045c98cd2 0x168e33585a28b97) (w 0x16922e6c65b0ca9 0x196c2df45a58cb6 0x17e632d85f88b7f 0x171a000c63d0001))) (q (q (w 0x18f417845c78c7a 0x16a630e85a885e3 0x16aa2fdc61d0bf9 0x5c400745ab8bde) (w 0x5fe0bf800e82e3 0x3a0bbc177001d 0x5cc007416782ce 0x5d60ba800e82e7)) (q (w 0x3a0bec17d001d 0x1c6c00745ef8e1e 0x1806374800e8bfb 0x3a30ec71f001d) (w 0x1c9c00746218e52 0x18f6364800e8c47 0x3a32ac72b001d 0x1a2c007465b8e46)))) (q (q (q (w 0x1e0038186801f 0x61a005c00b030d 0xbbc257400d801a 0x12be17784b0830f) (w 0x12ba0c3c4b7030d 0x16442ed44af896e 0x176e247867a8963 0x19a620183ff0bf5)) (q (w 0x1d1a335c5910e91 0xe0c346467b8b2e 0x1a0e483858b06e2 0x1a0c345c36707e9) (w 0xf3c24f87490e8e 0x14641e5853d0a72 0x25643a446838966 0x133c27f84e909d6))) (q (q (w 0x25043a3868d8e82 0xf1433f887b0e86 0x1d0a364c73f05f2 0x25043a346e98b26) (w 0x127c1b886c90dd2 0xf0c1cd83c1120e 0x24ba341c2f90d06 0x12cc28c46c98206)) (q (w 0x1c6e17085568e1f 0x214c32e85010ae6 0x19fc48c87ef10f6 0x162c49684cf10c6) (w 0x1d1c0ba874309d6 0x14f429c833f0e92 0x28422385230796 0x242423085210a32)))))) (q (q (q (q (q (w 0x12cc17c8683073e 0x66a341c7410e7e 0x1c0ba471f803a 0x1a343a147238016) (w 0x1b2c23c84a506e2 0x246443d88330d92 0x2f4375468d8cfe 0x8cc3988283102a)) (q (w 0xd642524727842e 0x1a343a4847712b2 0x1aac4a987270e66 0x85c39c88fd0832) (w 0x146c17b80a5075a 0x1c3c39f86830966 0x10e408186ca8d1b 0x1d1a393c45108f2))) (q (q (w 0x11e441e468d8d1a 0x246441986c90d96 0x30445b87308d93 0x2943f6860d07ce) (w 0xeb43558005013e 0x105c2158737120e 0x1c3c1c585e907fa 0x1a3634182f70d1a)) (q (w 0x1a3437485e90e8d 0xeb4052851a8e1f 0x1d1c38784170e53 0x12cc34685190dd2) (w 0x127a346c68305ee 0x253423b86e986f6 0xc543fd470f85ee 0x1a0c259870e8e57)))) (q (q (q (w 0x1ce449b89248e1f 0x1d1c291889b87fa 0x1fba387c68d0e1e 0x1ce4497c66d126e) (w 0x250416585749283 0x148c22884790d96 0x1a3438785370e92 0x250634186e90d06)) (q (w 0x5e419984ef09c5 0x130c17e85fb0c0e 0xe340cf8279032e 0xf9c40a826707d2) (w 0x178c11987310182 0x162439988c90c1a 0x1aac36489190fda 0x105c2158737120e))) (q (q (w 0x148410b894107fa 0x12cc38387350e7a 0x1ce434183430e7e 0x1c3c29b87490e82) (w 0x17d42ba419f8d1a 0x73a13cc45108f2 0xabc156818500aa 0xe3642188970a92)) (q (w 0xfa6002809f116d 0x13be15781df039d 0x24bc13c45f5856a 0x210c3a4838d0e66) (w 0x145c291873905ee 0x1a0c346819f0dd2 0x15d43f08438871b 0x1fbc48c866d0c22))))) (q (q (q (q (w 0x11443a4838b0e72 0x1c9a364c739126e 0x9e4336860f126e 0xe2c39c86c90e66) (w 0x190c28142798e92 0x14dc13c86e88c1f 0x145c2918683071a 0x1d1a13cc68d033e)) (q (w 0x1a3429182791136 0x3041f48730871b 0x1aac3f6860d07ce 0x10ac39b8907075a) (w 0x9e41fe838d082e 0xbdc0cf838b0a2e 0x19aa0cfc68d0d06 0x1a340cf867b0a6e))) (q (q (w 0x1a0c231883c833f 0x24ec1f3419f833e 0x178c13142798d02 0x190e1e18816871b) (w 0x19ae28d83c50a41 0x1d0c48a88c50cfd 0x7b427c467b8e82 0x1a0e4aa86818b02)) (q (w 0xeb2346c2c90b59 0xe1425246c9813e 0xe2c28e46e988f2 0x70e0e187fa8e1f) (w 0x1d043a184eb0cdd 0x183e275860e8cdf 0x1baa03cc04f00f1 0x13bc48047278296)))) (q (q (q (w 0x248c2ba44ef8466 0x11d422888670e67 0x1d240cf87450a4a 0x1ce449b82f908e6) (w 0x1f863a382f908c2 0x1bac1c981011221 0xf242f448178e6e 0x128c3f082f9079e)) (q (w 0x226e291850c8fc3 0x12b43f4887f1229 0x1c9c355487f8a4a 0x1c9e17c87e10846) (w 0x1f8627984f10ff5 0x111a340c6810af9 0xfa2483c38b065e 0x96c2a243e9814a))) (q (q (w 0x184e3268612925f 0x24be2be892f0b05 0xbe221ac4350a19 0x18ea49bc47d08fe) (w 0xf24482463b8b5a 0x214c2b84905925e 0x250627585709277 0xfe41fa809f0761)) (q (w 0x156c124853292ab 0x14f41cd85188493 0x926124855492b3 0xe5a29fc53f0a35) (w 0x24e287850d0126 0xfe21cbc355010d 0xd1c271495f85f6 0x14944a0434f869e)))))))) (q (q (q (q (q (q (q (w 0xac4127823a92c3 0xc1c17c4963856a 0x259e10b826292cb 0xeba4b4c0ab014d) (w 0x12c24b5c44d0146 0xb9a4b6c20d050e 0x14b43f08287041a 0x25be2bb85750a5e)) (q (w 0x25c610b838b0a21 0x2d24b9c23304d9 0x25e07c80fb012e 0xbe24bac5ad0cb1) (w 0x17924bbc46f08d6 0x112c226838b065e 0x9c4126823c8bcb 0x104417c424d84e6))) (q (q (w 0x109417c49798836 0xf3c47a4425885a 0xf241ab87d8885b 0x25ae4b584468fb3) (w 0x15824bdc1130895 0x1d0a4bec543051a 0x14324bfc4cd09fe 0x9ca4c0c67d0c9a)) (q (w 0xdc07c49838462 0xbd417b8726930b 0xd441a98938930f 0x137c0c185469313) (w 0x1aac1c982789317 0x9e620b842b0e6e 0x16024c6c3a90a41 0xd5c17c498f83da)))) (q (q (q (w 0x264e11982ae9323 0x2124cac21704c1 0x1ca428c499780c6 0x14ac02288d08e53) (w 0x25aa468c57109ca 0x6743fd49998672 0xbd42a085e8833b 0x215c30183369337)) (q (w 0x180e10685ac866f 0x23424cec2f71331 0x1cd439e867b09d6 0x246446487ef0cda) (w 0x25fa468c7430e82 0x25dc2264345868a 0xbd4181895492ff 0x2b605680a6933f))) (q (q (w 0x180a4d0c363088d 0x63c263420b8416 0x195c29844d589aa 0xd4c47146038bf6) (w 0x268e29187288caf 0x26961d380d707ed 0x1ca24d3c5390a31 0xbdc21749a98966)) (q (w 0xea44bd49ab85e6 0x26be1e083b0935b 0x256a4d8c65d0aa9 0x13e24adc5230a6e) (w 0xe4c1f349b385ee 0x26de1c983e4936b 0x249239dc92b0e75 0x1fbc449492b8a4a))))) (q (q (q (q (w 0x14ac05d85f69127 0x14341f3801905fa 0x1cdc3558393136e 0x1cf41fe84170856) (w 0x67200cc7070e6a 0x92c0e9852b061e 0x13fc26284c70a02 0x1144266866f0ae2)) (q (w 0x139400c849f11ea 0x214c43d83330662 0x1834315864d1192 0x19f448c867f0cf6) (w 0x1cf43a284ad0fda 0x261c42e87070e6a 0x1d04275873f0e76 0x129a00cc7490e86))) (q (q (w 0x217400c819f084e 0x6639c873b130e 0x14944b084350cf5 0x193439c8743095a) (w 0x1d1c48c88530cfa 0x1d243a0873f0032 0x10544d189248177 0x1d1c259898707fa)) (q (w 0x2ec3a2819f0032 0x261c42e84a70e76 0x118c4b540198e76 0x1d1a05dc8f1082e) (w 0x261c1fe80bb1256 0x19ec19780190e76 0x1d0439f8745095a 0xd1446840bb8e92)))) (q (q (q (w 0x1c9c3a3830d11ea 0x127c228846312c2 0x19ec429887b0176 0x1d1425689190cfe) (w 0x1cfc39d898710ba 0x1d243a1874109d6 0x19da05dc0190862 0x10a43a386ab099e)) (q (w 0x1d0c39f83fd084e 0x2ee39d80bb033e 0x114423388670cdd 0x1d2400c80bb093e) (w 0x6639d898710ba 0x2ee1fe82790e75 0x20fa0cec8430949 0x9e639d8019130e))) (q (q (w 0x144c398821704d9 0x1cdc35583930506 0x9d413c84150852 0x133c263855b0312) (w 0x18ac32687e3095a 0x1d1c33e87410e7e 0x1d1439d87430176 0x67205dc3fd0e72)) (q (w 0x267c40b4279884e 0x1d1442184510e72 0x2ec24f847b0d96 0x6439d898710ba) (w 0x12cc4ad87288177 0x644c383fd082a 0x129c39d80bb033e 0x2ee39d898710ba)))))) (q (q (q (q (q (w 0x6405d84650949 0x6639d898710ba 0x1d0a05dc279094d 0x178c132419f8b36) (w 0x660cf801884f3 0x151a0cfc37b11e1 0x1f82187c5610796 0xfe21a2c52f0a5a)) (q (w 0x54c37644358612 0x19be20c83f88bef 0x15da33bc2890eb5 0x13643f0467b858a) (w 0x4242d546ab89ae 0x8042d345ab820a 0x11d417c420183fa 0x93c15a46cb88f2))) (q (q (w 0x46415847078562 0xf2c1e085188e4f 0x1cde1e083ac8e63 0x111a39cc3c911c1) (w 0x1b2239dc44d0146 0x1ba441546c98782 0x22c0d8803c8e7b 0x284156403d810e)) (q (w 0x7ac033473f8562 0x220a3a0c1310266 0x13c38c41038206 0x16cc0e388c08e87) (w 0x44c38c88ef016e 0xcfc07e81590d8a 0x25e43818283088a 0x206419c87e71172)))) (q (q (q (w 0x16ce4618489090e 0x4640acc1590d89 0x1f9c45c85b30dde 0x122424388190672) (w 0x199c05b838c8b67 0x148c38c889d11de 0x148428c82170142 0xcfc25985b30e02)) (q (w 0x25e43818283088a 0x206419c87e71172 0x22ea2d9c489090e 0x9cc45d466791e6) (w 0x144c0c986668e8b 0x18fc2ec888703ee 0x208c4d046678c8e 0xf24345474787f6))) (q (q (w 0x206417c8399088e 0x36445d4749890e 0x112c04d85b30e32 0xcfc1b183f50fb2) (w 0xe6437b87470e92 0xe0440c848705f2 0x26c38c436386fa 0x1d261e785e88e8f)) (q (w 0x227c3fa84930ce1 0x1c0c2678587095a 0x19c622388188927 0xdba40bc2c511f1) (w 0x208e18488ef0042 0x1bbc2908875102d 0x3f440c811b0142 0x220c3fb88d6907f))))) (q (q (q (q (w 0x4743778867858a 0x13ac259883f0e32 0x3f443688190b0e 0x25dc362844f1186) (w 0x1c14460867108a2 0x208c37f8819109e 0x113a338c48706c6 0xfec1b780750e8e)) (q (w 0x121c41186710606 0x226a338c3631032 0xadc31985810c9a 0x231c27287050e8f) (w 0x1b1427481c7102e 0x47408b83610dde 0x20fe1c580fd0882 0x23d431984cd127d))) (q (q (w 0x1c14275849309ca 0x20fc02d8845037a 0x2304461887500be 0xbec18183ed05f2) (w 0x21b437b807506de 0x1c041cc86ff06c6 0x121c40c86710746 0xc2403b836e907f)) (q (w 0x20641d28670908b 0x20fc38c4671890e 0xd8c24388450ce2 0x64c3f988b48ce3) (w 0x5623f9c86d1182 0x1bdc2d9844b08e2 0x2064338848707ea 0x35c06c871882b3)))) (q (q (q (w 0x56445d483f890e 0xfec20e88b9107e 0x2064338833f07ea 0x17920acc4870606) (w 0x1c0a2f2c8c91142 0x1334267832d12f2 0x227641f88ba9137 0x131c0c481931112)) (q (w 0x21d42f286291136 0x1dc018886d1182 0xe8c21f87190e02 0xc0c0ac83a5088a) (w 0xcfc19c8363090e 0x1bfc33888c31032 0xfec2d9889c82b3 0x206419f848707ea))) (q (q (w 0x197440288b4913b 0x21d426784c50fb6 0xfdc1fe84b312b2 0x1bec40c84870732) (w 0x10442d987031176 0x1c6404d80a107ee 0x112c44e82fb0612 0x56417c84690732)) (q (w 0xcfc19c86f7090e 0x56637f88190ce2 0x14844bc84930e01 0x13ac04d80a107ee) (w 0x1b12208c3a50e0a 0x11444bb86350596 0x104448488750896 0x12cc38c82f9074a))))))) (q (q (q (q (q (q (w 0xbec184830310da 0xce419786f7090e 0x1c142758819067e 0x19c446186ff02b2) (w 0x21fc29087008823 0xff44bc809d0e06 0x124e1d283f507f6 0x1c041d189091299)) (q (w 0x1c14381840d10fe 0x18cc31584c6881b 0x226c48a81930b67 0x6c43a82f91176) (w 0xfe43e88399107e 0x2304206897907ea 0x124c38c857b1172 0xd8c37b84870966))) (q (q (w 0x206419f8339065e 0x1c1437f86711186 0x22720acc41102b2 0x10444368159088a) (w 0x56637b88190ce2 0x1f641b7882300f1 0x1e61fa8447089e 0x17a21b1c42d0abd)) (q (w 0x13fa206c8f51316 0x192c2864411911e 0x124e2918564885b 0x18d634481650ded) (w 0x854289415982b2 0x14342ef8264842b 0x157c2b3852304ea 0x47408d87188bbf)))) (q (q (q (w 0x25dc36b88670eca 0x111c3d780fd08a2 0xc0c1b4884f089e 0x121c2c383fb11de) (w 0x56424487a91032 0x24b208dc8c31182 0x47438c88230fb2 0x206424384430136)) (q (w 0xa0c3f9464b8236 0x1f9c338c7ad1172 0xfd445d83fd12f2 0x113c19f8369107e) (w 0x1ea440c848711d2 0x46c05b81590912 0x1f4603a871886d3 0x1f6403c836f1046))) (q (q (w 0x46c04d848707e2 0x1e61b488190886 0x11a436b88670f5d 0x1e41fa830312ee) (w 0x161c228864b0eca 0x12243d48819090e 0x3f446188c102b2 0x25e4338407986d2)) (q (w 0x22ec49680d307fa 0x111c41f87190672 0xda404d807910ca 0x121c3d4811b016e) (w 0x1e60ac84891032 0x13a427589050f5d 0x1fa4451850c8237 0x1f4c333850086d3))))) (q (q (q (q (w 0xdbc472884500d6 0x16040f684f906b2 0x148c29287af125e 0x1eb43ee811b06d2) (w 0x1eac1cc838b0b0e 0xfb41fe81590912 0x230c460844507de 0x206403c83a310ea)) (q (w 0x1a5a1b4c86d090e 0x15f41ac88450292 0x25e440c8079088a 0x107c45c81590912) (w 0x252325c48706d2 0x169405480b9043a 0x181436b85f90b7e 0x7043b283350232))) (q (q (w 0x138c27281c70392 0x1c5c3d187770862 0x56424487ab0716 0x21d446188c101fa) (w 0x121c40c80790746 0x193c462865110da 0x4640a086d6812b 0x2a60ac84891032)) (q (w 0xadc05488810ec9 0x134404a84e90b06 0x3f40ac848909a6 0x16dc46188c110da) (w 0x9c445d40a98ca6 0x2a426381890326 0x1574286864f0c5a 0x1eac1c5864b0a46)))) (q (q (q (w 0xe8c43a88c107de 0x44436881900f2 0x56424489790686 0x121c1b4841f1172) (w 0x131c0f784e48153 0x21ec31688c50a02 0x64c3a240b98b0e 0xcd6460886d0312)) (q (w 0x13fc3e983711089 0x131c3ed863f0a02 0x193c2898217066a 0x1eac1c585870172) (w 0x230c46081590912 0x206403c83a310ea 0x7ca218c86d090e 0x7fc0e084e50c62))) (q (q (w 0x14ac19a85ff0b5a 0x144c2868217048a 0x10c426984d1012a 0x22e405487af09d6) (w 0xda44bc841f0686 0x1c5c3d187770022 0x56424487ab0716 0x230c460844507de)) (q (w 0x206403c83a310ea 0x160a04ac86d090e 0x7d43d785d5119a 0x1a5c3e9806d097e) (w 0x71c17c835906fa 0xdbc3b286d70642 0x1c64027811d022e 0x21b446088c3012a)))))) (q (q (q (q (q (w 0xe641d281590912 0x111407e848707da 0x22e204ac81900f2 0xdac22640a98292) (w 0x16ca0ffc0951032 0x46c01684e30312 0x25e438c83290fba 0xcbc19c833f05f2)) (q (w 0x21b443a81ff089a 0x56424480951186 0x20641cc83a3074a 0x1e424383ef07da) (w 0x2560ac84890f52 0x13a4291857f0f5d 0x139428688df056e 0x2324450863f0546))) (q (q (w 0x7d42ea85d31066 0x1eac1c58587038e 0x121c40c80790746 0x1eb208dc1590912) (w 0x22ec0c986270bbe 0x46c3b2811d107e 0xe0434b87d300da 0x1eac1c583710646)) (q (w 0x122440c80790746 0x2dc07e88c102b2 0x7fe243830307f2 0xc8e1b780210e85) (w 0xe9418183f903fe 0x7fe243881900f2 0x1e41d283f30645 0x1eba191c4871032)))) (q (q (q (w 0x205c27288c70e8e 0x1d9436b84e9038e 0x12408e811706c2 0xc8c1fc83090e32) (w 0x23043d583a50716 0x21d40ff82f901fa 0x1ea443688c30746 0x1e41cc8095089a)) (q (w 0x5642448819090e 0xca60a186d68647 0x1b408d87650232 0xdc41be86970fa6) (w 0x21d40ff82f90646 0x21b446088c301fa 0x564244844d0f52 0x121c03c83990746))) (q (q (w 0xd9408dc0951032 0xc8e48a87ae83ff 0x131c31488c90bca 0x21b446088750326) (w 0x7fc19684cd0f52 0xfe441f801b1176 0x230c17c87190606 0xcbc19c833f088a)) (q (w 0xe641d280950236 0x206403c83a30f56 0x2560ac8489090e 0x6f40e382171165) (w 0x1dc3e8411b8a26 0x121c40c8079074a 0x7fc0a1869683ff 0x11c418186d706de))))) (q (q (q (q (w 0x10fc0ac848908d2 0x121c40c8079012a 0x193c10a87648287 0x22f405c81bd038e) (w 0x25422087ab0716 0x56424488751186 0x121c40c80790746 0x7fc03588c110da)) (q (w 0xd8c20f80a8842b 0xe8c10a84cd0fba 0x1ebc27581ff0d2e 0x206404a88c30286) (w 0x5642448079090e 0x2a60ac84890f52 0x13ac4b080b90ce9 0x10343d487ad0fba))) (q (q (w 0x2a41b7830307da 0x1eac1cc85871182 0xe8c43a88c308a2 0x1e404a843f10da) (w 0x50c3d784871032 0xca2054c1590912 0x161c46f87af08e2 0x1a5c3d487d306e2)) (q (w 0xd5c17c88c30702 0x1e41cc80950152 0x121c0ac84891032 0x221c08d81f48287) (w 0x50c323863f0bb2 0x1b443688c310ea 0x1eac1c588c10fa6 0x1a5c3d484410746)))) (q (q (q (w 0x2541ab82f90702 0x206424380790732 0x1e60ac84890152 0x113c22683c31321) (w 0x23bc1e083f8812b 0x81c3d440a98612 0x7d4454829e8237 0x6a411e826e8287)) (q (w 0x566126819b0306 0x6560ca818d1131 0x7ca0ffc4ad0a19 0x88413042158bb2) (w 0x7be0f7829e8653 0xcd60ac80230499 0x140a1b1c3fd12bd 0xf0c226436986e2))) (q (q (w 0xeba1b5c94f075e 0x64c3d244318786 0x864160829e890f 0x129c23a885c8583) (w 0x12fe27b85828913 0x1e4251819f0949 0x14ae453855e89a3 0x20422d9c31b0615)) (q (w 0x1d4a2dfc59b040e 0x3241f34487890e 0x17562cd87ca8ba7 0xafc2f2c8cf0b11) (w 0x15fc1e785448c0b 0x19ac41046278b06 0xf0c1d646298a36 0x192e01a80f28c63))))))))) (q (q (q (q (q (q (q (q (w 0x1b922bec98f0af9 0x1b3a327c45308aa 0xbe222ac76508aa 0xd6c27c4651873a) (w 0x194e291870e86b7 0x1602333c4eb0df9 0xbe21adc57f06b6 0x1202338c385070e)) (q (w 0x24dc1ab884308d2 0xc9c0d64481879e 0x159a33ac5610ac6 0x151c1e582f5035a) (w 0xd2c39541ad8cea 0x13fc0eb81a1048e 0x163428085730ae2 0xf2e08b844c8343))) (q (q (w 0x81c387c4cf0a01 0x12d628a84b48e33 0x1c9a28ac03901e5 0x12042c1472785ae) (w 0x56c34444818afe 0x1934289457f8d8a 0x1d0e0b186a68e57 0x1bea3a2c1570d89)) (q (w 0x464225474790e2 0x10b621684c48fa3 0x19162c684eb0c89 0x1bd23e9c1c709c9) (w 0x15c09347f388a6 0x12b43ff867e900b 0x145c052823c8fff 0x27411e451784a2)))) (q (q (q (w 0x19a408c27104da 0x4e42c1804906be 0xc742b340678266 0x8bc157431d87ea) (w 0x18d640f863486bf 0x1ce240bc8ed094d 0xfbc3644819882a 0x207e2c688de8d93)) (q (w 0x17aa391c00d0e45 0x163446b45eb8b16 0x174e24785d29047 0x1c6241fc48b1369) (w 0x106c18e47198b26 0x180e25e8602863b 0x219a19bc2eb066d 0x164c401484f8b1a))) (q (q (w 0x219e2c5890e9007 0x1aaa3f0c4bb0fc1 0x12ec1a246ab8972 0x6560b48194868b) (w 0x37e06f800501c1 0x26da070c5991239 0x106c4cf45998916 0x21b62c989608837)) (q (w 0x13e2302c5910c09 0x16f4039487583c6 0x110c1a040738b4a 0x51c372444380ae) (w 0x152428d45a58f5e 0x1408f45bd8cd6 0x12b4263411f8006 0x8f4002819a898f))))) (q (q (q (q (w 0x1efc26787ce9103 0x1eec26787cc911f 0x1edc26787c28f77 0x1e3429287908f9b) (w 0x226e291851e9133 0x1432314c2330c51 0x10fc1fa450d8726 0x2c0068176913b)) (q (w 0x8a439148a3800e 0x1f2c29287c6914f 0x171e2e385ec9153 0x17b619c88f1093d) (w 0x155a459c3cf0819 0xe8c49648b9899e 0x22f616588229177 0xad445382d30561))) (q (q (w 0x25cc013826e9183 0xc6c47140278466 0x151218dc3f707f6 0x15161ad86271366) (w 0x230e20b842b01b9 0x151e11982290a8d 0x1a22463c09b0569 0x248c2f548cd8412)) (q (w 0x194c2ba45eb8b16 0x1fbc30a866d0872 0x88413145758fda 0x233e16882ae8ca7) (w 0x1a9a468c9451235 0x205a46bc6b3091e 0x235e46b807908c6 0x237e35a848d0d4d)))) (q (q (q (w 0x56c35248d791ae 0xe0c23a88e18d0a 0x235e03c88d710ba 0x238e006800702e5) (w 0x1582474c0ff0da9 0x43447445618a6e 0x32405e86b291d3 0x340038834817b)) (q (w 0x2fc3a748f38016 0x1a5a05ec0bd0d5a 0x162205fc149029a 0x64c3de4215842a) (w 0x163433f46978eb6 0x23d606482648eb7 0x99a47cc14b0ded 0x23e435b490f843e))) (q (q (w 0x246e25887c491f3 0x1f2248ec1af0421 0x1f4a491c59b0b2e 0x6c4108492589d6) (w 0x1bea0d8c08b010e 0x17ea495c6b90296 0xb1c346492f88b6 0x117422d85fe8d1b)) (q (w 0x24be22e892e927f 0x20424a2c0d104e1 0x4441af494f8a0e 0x14042a7857286bf) (w 0x155c2b685008a9f 0x256e46284e48adb 0x1b4a4afc42b0ac5 0x256c3ad496181fe)))))) (q (q (q (q (q (w 0xe0c253496b89d6 0x261a4c5c42b130f 0x11d4338473d8e7a 0x1b4a4c7c4a70946) (w 0x5143c186930e7a 0x52c3598153029e 0x148433583ac8d27 0xbdc23189988f07)) (q (w 0x26661bd882a9323 0x119c4d0c4a3094a 0xd661ac882a9347 0x14d24d9c85d093d) (w 0x11942f045358772 0x1a4c37949b580f2 0x129421186708d27 0x14dc2c049b78946))) (q (q (w 0x26ee11085e69373 0x17924dec5931171 0x23c425345e5838e 0x11d423c885d137f) (w 0x129c23c88f09383 0x14d428949c3894a 0x172432c81870a1e 0x143a29ac5a70b5a)) (q (w 0x18940bc81870a52 0x17260df81f28a53 0x160211cc0a50471 0x2f437949c58a7a) (w 0x128c1ac8904938f 0x6b21acc465094a 0x144a4e4c67504a2 0xc9c2b149cb895a)))) (q (q (q (w 0x25f64be854309be 0x6142a1824f06b5 0x14fe116853e939b 0x155c2ad83bd0a65) (w 0x14ce31d84f4877b 0xd6a31dc32f06dd 0x232427345438a86 0x9b24e7c4ad1232)) (q (w 0x12924e8c24f04a6 0x20ac24f49d388ce 0x133c38d870e93ab 0x9fc36645978b2e) (w 0x1f3c229879e8e37 0xba417683ea93af 0xb362e382cc93b3 0x159a26dc4db0acd))) (q (q (w 0xf3c2a3430f861e 0x1cce22987328b8f 0x19de45586770d59 0xf5c05e80c10d4d) (w 0x22ae00588e2817b 0x175a394c5370e51 0x9fc34745d78326 0x5c413648e38d42)) (q (w 0x1fce3f9870482e3 0x15524edc04f0241 0x1d424eec4bd0972 0xac23c0c7810192) (w 0x18c04349df839a 0x278e031813493c3 0x279600180050241 0x229e00588a7119d))))) (q (q (q (q (w 0x233e0018005024d 0x278a4f3c0650261 0x2c409849e385b6 0x3c2235c46b13d3) (w 0xb6409949eb815e 0x5d40b849ed815e 0x2616147898482e3 0x20d2301c3170c05)) (q (w 0x21a4f7c1150222 0x166c3d449f180ba 0x344066860093e7 0xa5429d856293eb) (w 0x14ee38d86e2852b 0x1fea38dc4710b05 0x1c4e3ca87130eea 0x1c943d9877d0ff5))) (q (q (w 0x6ae0d5871e8eeb 0x7ae16e81eb0261 0x1c7e042805d0c01 0x7be11081ef0651) (w 0xa923d9c06b06dd 0x4ec21c42a5838e 0x10f23fdc393107e 0x131a4fbc10b0666)) (q (w 0x233437f49f98326 0x1c0c07f8882919b 0x3fe3b787cf0dc6 0x1f6041807d06c1) (w 0x1f02041c5a50e09 0x1d822d2c76d038e 0x3244b3488392c2 0x1d0e0a9874292c3)))) (q (q (q (w 0x259e3cf810d0edd 0x5860a881610d4d 0x584344814d0d09 0x4d41e880b2829b) (w 0x1c8c42f4161825e 0xc9e19384de87a3 0x1e824fdc35300b5 0x1f0a4fec771021a)) (q (w 0x1b2428c40ff81fe 0x8f24ffc5370b9e 0x11543b1423d84a2 0x1b3c080876288ab) (w 0xdde26783768203 0x204649e88811021 0x5c2440c4eb124d 0x14944014a01867e))) (q (q (w 0xd4e1a984429407 0x2f21afc2cf06bd 0x12344fb40bd84ba 0x1f7e04e87de8887) (w 0x1c3a468c22911a1 0x164c1bb470f8b26 0x1a0e239868286ef 0x1cca299c4bb0a65)) (q (w 0x122c3fd458f8b1e 0x1cce2cd896e8917 0x183a29ec53d0d05 0x12142c7460f8b1a) (w 0x163e387879a890b 0x1132341c1e31155 0x7740e747fb9402 0x25be27587a683bb))))))) (q (q (q (q (q (q (w 0x1bd434a81490d69 0x5040a4868693ef 0x2134252414191c2 0x241425141499086) (w 0x27643b9484d88ca 0x1c3c33087e88ee7 0x276611881748cc3 0x1e42502c1a10aad)) (q (w 0x6823c8c7af0802 0x23b447b41a18fc2 0x1e7a1c2c3850ce2 0x1bea2c7c7970b1e) (w 0x23de37f87031006 0x127a503c81d0df9 0x85c152436786ce 0x1b140aa8688854b))) (q (q (w 0x1ea20a0c14111c2 0x5563e4878b0802 0x2162470c4e90cc1 0x23442de485981ae) (w 0x23ea468c2330966 0x260a504c2330cc6 0x22360668879111a 0x1bec3808a030e09)) (q (w 0x54c37f4a0382a6 0x22da501ca031417 0x25c606a83f712e2 0x1c743bc868d0bfd) (w 0x223c26c84f10bd6 0x140c25c87bb099e 0x125424c82070a0a 0x18fc00c840b080e)))) (q (q (q (w 0x25c40aa4a0d8fde 0x228450688a90f8e 0xff43a184911232 0x18a40b841559406) (w 0x12cc3c148a982ee 0x22a44688971823a 0x8cc504888d01aa 0xd12446c74302aa)) (q (w 0x200c387850506ea 0x18fc26787d50fae 0x1c1433e862b0fde 0x54c37d8893050e) (w 0x25fa454c019040e 0x22a450548d1822e 0x54c40486fa9153 0x25fe00c82070932))) (q (q (w 0x6343ba4a039152 0x132425881d90692 0x15342a8852f0aee 0x12142f8866d0c56) (w 0x6448987ef0cfa 0xafc3dc840b080e 0x1f2c3cd84530eda 0xe2c1d182fb1406)) (q (w 0x1a4c06a83f707f2 0x55445483fd0802 0x260a0aac743111a 0x229a0c6c2310cc6) (w 0x229a264c2b105aa 0x1512264c4c9039a 0x8a41198175039a 0xb5c15882af0462))))) (q (q (q (q (w 0xabc11881728a9b 0x153436245518562 0x15360a9815d02aa 0x1802331c1150d89) (w 0x153433186c50222 0x278a2a6c15d02a6 0x21c0d88039126e 0x24dc4f482f88cc7)) (q (w 0x1d4331838106fa 0x1d0c31a86c500ba 0x554248815d02a6 0x1dd605580f08cc7) (w 0x278c09982d90019 0x2ac01b8039126e 0x1b140668775111b 0x9d430087430c6a))) (q (q (w 0x126426784910fe2 0x5740a986fb1012 0x640aa8663040e 0xe449b85848933) (w 0x22c04381b103ca 0x2024387837109d2 0x23dc29187ef0c7e 0x1d0c31a81230df6)) (q (w 0x54c00c82070922 0x13c02481550a9a 0x45c36241558932 0x25fc0a9815d02aa) (w 0xee419b41558932 0x1bd21dcc43b0872 0xee430086c50226 0x185449081c5038e)))) (q (q (q (w 0xb8c24b837306ea 0x23dc44988090fda 0x55437d86ef0df2 0x6410380fd12fe) (w 0x153424c815302ba 0x54c36241559416 0x54c30041c582ba 0xee6238844a86eb)) (q (w 0x154224cc1530df5 0x4441ba454d85ae 0xe40434551838a 0x229e11a898c8cc7) (w 0x554454c1530e05 0x4de1e9813682ab 0x148247bc3931395 0x1542489c23507d2))) (q (q (w 0x13422a8c1c5022a 0x134608f807908ce 0x19ac222885d11c9 0x1e4259852104e6) (w 0xa442e836e92ff 0x25fc33584450042 0x1e42598233121a 0x234c03c44d189a2)) (q (w 0x26444bfc8f111a7 0x134603c84d11307 0xbe420689430901 0x14126448180f2) (w 0x9341548272849b 0xac18389390902 0x22ec1fc84410732 0x134406c841707ee)))))) (q (q (q (q (q (w 0x12062f0824d80f2 0x23ec1d883c51269 0xfe40158307119e 0x120406c841707ee) (w 0x93603c8005049a 0x120637e848f0f11 0x134603c85ed0899 0x1d843c5884f0da5)) (q (w 0x25fa2f6c48f1106 0x242442e84d108c6 0x934259898300f2 0x13ac40344d180f2) (w 0x1e2369c587124a 0x118c226476192fe 0xe6418382f91312 0x36420b83f707f2))) (q (q (w 0x1784126807909a2 0x36420b8434849b 0x93603c824d09a3 0x234c252873110b9) (w 0x1e4233878980f2 0x21c0f38210900f 0x1a9c0178929011a 0x21740ad81570d12)) (q (w 0x47c36284b31212 0x47e349848f00f2 0x47e08f84b3100d 0xff42748289104d) (w 0xd6441d884d0d4e 0x81c26786d30e0a 0x161c37d84ad0dfe 0x1c04126878f00f2)))) (q (q (q (w 0x1bbc08f8481091e 0x47e4318693091e 0x16042c1852311c1 0xd661e083ae82b7) (w 0x1b1438284670b05 0xadc15e82bf09d2 0x50e03c81430b7e 0x71c0a184cf0df5)) (q (w 0x123c37786ff0902 0x9cc10b869311aa 0x1ac01180770042 0x9343c78863023e) (w 0xf641ef842c823f 0x13bc22087888287 0xaf608f8003121a 0xff447f82d502b5))) (q (q (w 0x1e3c4da88d31206 0x1bec03c8991049a 0x47c24786ff040e 0x50c330411f90c6) (w 0x47c425889f09d6 0x81c267870110e2 0x1e3c24786ff0df6 0x1a4c4318481049a)) (q (w 0x9a08fc4b3057a 0x227c0a1415b8c52 0x3641d188ee857b 0xcd41b743d9823e) (w 0x23b403c43358672 0xf7c1bd833487bf 0xfe403c83d9000a 0xcd608f80d90612))))) (q (q (q (q (w 0x1bac38288cd1051 0xf662c386ff0dfa 0x113442281190281 0xf7c231837b0672) (w 0xfe403c866f066a 0x47e08f80d90612 0xe6c4b243358bc2 0x1e4476892d07f2)) (q (w 0x1e5c24686fa885b 0x1e8424687048b7f 0x1bae0ce80788da7 0x1bac1ec848d13ed) (w 0xa640da888900ee 0x9cc138822d04ea 0xdec126811f10d2 0xc241fc83fd0cde))) (q (q (w 0x36421682f300f2 0x218447241b5866a 0x47c2df8003036a 0x36403c842d06f6) (w 0x1447783b1066a 0xcd406c811f0152 0x10a439c8788823f 0x47c06e88d300f2)) (q (w 0x196a0dac4b31226 0x161c311872f1282 0xdbc2d9849e849b 0x11341cf804f10ba) (w 0x13e19f807910ca 0xb1433d87f7053d 0x1bbc36284eb038e 0x119c42585ed0dfe)))) (q (q (q (w 0x5d4027845108ca 0x282448988b7042e 0x47c03c858710c6 0x13e0da84b30902) (w 0x11844a6831d05f1 0x2804223846508c6 0x229c08f807904d2 0x21920dac3a30a42)) (q (w 0x6d446c817508c6 0x1484453811f00f2 0x13e02784b30746 0x6d6300848d0e29) (w 0x1b24162c85d094d 0x13c03c85210cd6 0x123437f431d8966 0x7ec0dd43358f36))) (q (q (w 0x13a427b86610016 0x11c03a83610076 0xcec28c836f0a46 0xfc447686c909ba) (w 0x217424f83fd082a 0xee4ff895900f2 0x11dc0ddc8ed1075 0x27fc434803b06c3)) (q (w 0xc7429f826b04d2 0x6d42df80d50966 0x178419a811f01ae 0x253201dc079009e) (w 0x9ae20b840f0d92 0xc7603c839b1365 0xc741fa836700f1 0x13c2f0807904d6)))))))) (q (q (q (q (q (q (q (w 0x129a18ec4b30076 0x190c42e803b04d6 0x13c2f08079063a 0x14e449a403b8966) (w 0xbec3fa886884d7 0xff420b85230956 0x269428e852107f6 0xc7603c8235074e)) (q (w 0x1bac144814b07b1 0x21a446f836f00ea 0xff420b841907da 0x236c1cd82f90676) (w 0xcd418e81b500f2 0x13c2f0803b0b7e 0x210c24f431d823e 0x23f417c436780f2))) (q (q (w 0x1e446d831d0736 0xc7602785e10076 0x105c207819d0a91 0x148428c83f7045a) (w 0xec03c88db063a 0x23620cec04f0bc2 0x8b61bd885d0736 0xec11684b30339)) (q (w 0xee03c804f0bc2 0x1bec380887f0dfd 0x1e2c43f878c809f 0x212c027848f0f0e) (w 0x113c225832f08ca 0x3743c7809b013e 0x26441fe882b11e2 0x180204dc5e100f2)))) (q (q (q (w 0x1bea0cec711091e 0x1bfa18ec787091e 0x234a1ecc78b091e 0x47c01d84810136) (w 0x133c15e409b8bc2 0x1bcc3808871009e 0x212c3b085ed0f1e 0x11442328467065e)) (q (w 0x634050844b089e 0x47c43188b707d2 0x178403c803b1322 0x13e24083d9063a) (w 0x1fd432e83e10c91 0x21c444f81430fd2 0x1e3c24784cf0e02 0x18fc3368a048287))) (q (q (w 0x1024319887d0fc6 0x133c2c3887f122a 0x13a0c6c4ad09d6 0x13e08f819d0136) (w 0x26d443288cb0d01 0x242f080791322 0x2408e836a8137 0x50e0a18480833b)) (q (w 0x264404d86930ec2 0x17841ec831d00f2 0x5c2027c04f0076 0x5ec0bf80d50532) (w 0x47c027885b023e 0x266c42e89388137 0x1194027809b082e 0xce446c409b80f2))))) (q (q (q (q (w 0x26c06b83a50e76 0x26e03c804f08ca 0x8ac1fb840f0291 0x236c08f88b707d2) (w 0x23620a4c07901ae 0x5220bfc8db0ca2 0xdec49c804f0076 0x35c46d884302fe)) (q (w 0x47c03c809b036a 0xfbc4d9409b809e 0x52603c84470732 0x155417d838b1265) (w 0x221c3f1867903fe 0x161c33686730fb6 0x632115c4cf095a 0x3540a486a9065e))) (q (q (w 0x47c2f785fd02ce 0x934228885b0a4a 0x188c39785250456 0x111a0b3c11f0cb6) (w 0x105c469418d8b72 0x188430e81670caa 0x13c01d811f00f2 0xce40bf409b8136)) (q (w 0x1cec23183de82cf 0x26c06b885902ce 0x22da04dc04f00f2 0x5fa0b3c0d7014a) (w 0x13c03c80d7107a 0x1e6424686fc849b 0xdb401e8140857b 0xfec20c835d08f2)))) (q (q (q (w 0x5fc1bd824d02ce 0x13c06b811f00f2 0xf41f483f6807b 0x26c08f81b501ae) (w 0x4740ac403d809e 0xec08f8149089a 0xf419f8009009e 0x1e442e8816807b)) (q (w 0x8ac436409b809e 0x1184231809a81af 0x35a01ec079007a 0x2174252409b8a4a) (w 0x35e03c804f081e 0x267a08fc0791076 0x210c08f4141882a 0xec027803d0282))) (q (q (w 0x128c03c411f80f2 0x5661e380f28293 0x1c0206bc0d70291 0x26a0a4c79d091a) (w 0x47c06b86d308a2 0xcd42df804f10d2 0xf415e803b0292 0x266c42e836681af)) (q (w 0x1a2c49c411f80f2 0x47c20683cf078a 0x50406b8417126a 0xec01e8079009e) (w 0x138c31784fe8077 0x10440ff403d8b0e 0x1e2027c58709d6 0x123c3a740d7894a)))))) (q (q (q (q (q (w 0x1c0208fc03b0dda 0x12b401e4167891e 0xf7c0c6403d89d6 0x5fe03c80d706f6) (w 0x35c0bf839910b9 0x14940b3417f80f2 0x6720b3c84b1132 0x241c027418d867e)) (q (w 0x50c267878d007a 0x212c06b83d906e2 0x5fc240878f02ce 0x111a01ec17f063a) (w 0x50e06b804f86ca 0x50c1d088cb0bd1 0x35c0cf885d06fe 0xf603c803d02fe))) (q (q (w 0xdec34083c5009d 0x1e401e80d710ba 0x1bb42468750807b 0x2e44a941438076) (w 0x13ac29287e90cca 0x16fc2568335099e 0x10cc38940b98292 0x135448a834f0622)) (q (w 0x19743ed887d098a 0x9fc16382c90aae 0x26c11583bb0ae6 0x16fc26784ad0172) (w 0x17842c3833509d6 0x52443485250286 0x50a05cc03d057a 0x2e4369417f84fe)))) (q (q (q (w 0x105c25140b9807a 0xf42f080790172 0x35c1bd81ba8173 0xf403c80b90bc2) (w 0x2e613f811e807b 0x35c42e839f009d 0x271a027c03d00f2 0x85c44d40bd817a)) (q (w 0x9fc2c382630aae 0x191c32085e30fc6 0x13ac43484cf09fe 0x1b4c2df84b304d6) (w 0xcd41cd853d016e 0xdfc1bd885d045a 0x161c15e80d706e2 0x13c2f0814300f2))) (q (q (w 0x1e440c803d807a 0x1e2027c079094e 0x13e027803d106e 0x214c2b884eb07b1) (w 0xa0c24085590cbe 0x161c1fe882b11ae 0x1194425811f08a2 0x13c03c803d08c6)) (q (w 0x2e602780b881af 0x120432f84eb1275 0x161c18e84cf0aae 0x11940b3884b08a2) (w 0x13c1ec803d00f2 0x26fc3c741678172 0xf4231883702ce 0x146a0b3c04f00f2))))) (q (q (q (q (w 0xc7425988b50b42 0x35c05e852307b2 0x47c01d83fd1056 0x59c03c803d08c6) (w 0x234c027878f0172 0x1e42318837137e 0x26c2df403b807a 0x21a422882bd066a)) (q (w 0x50442186d30292 0xec03c803d0bc2 0x26e01d817e809f 0x209a05cc3031085) (w 0x106446b8283040e 0x161c27584a707fa 0x50c2f0803d00f2 0xec4348335099e))) (q (q (w 0x2f41b086d2817b 0xf403c85bf12a6 0x2f601d82bd0bc2 0x85c323809b0719) (w 0x12cc267851f09fe 0x2dc36984eb0b7e 0x20ec19a839b079e 0xdc424e885d045a)) (q (w 0x1e42c382bd017a 0x13c4348143007a 0x17a2027c03b0bc2 0x105c253409b9166) (w 0x178403c804f017b 0x1d2442e40d78076 0x13c20b80d706fe 0x1e401e803b0bc2)))) (q (q (q (w 0xf60f380688077 0x2d2027c087011a 0x1a607980f904aa 0xfe203cc03b0fdd) (w 0x1a1a012c0250042 0x10e205ac14f028a 0x1bda06bc03b021a 0x2fe0a686b7017e)) (q (w 0x1bd208fc1530f4d 0x47c37e414182a6 0x1bd40a286d4823f 0x5260a586a48287) (w 0x9920a0c1410f25 0x1bfa0a6c281031e 0x944a441678cce 0x5260a2814882ff))) (q (q (w 0x129a0c7c96f0f51 0xc1c2bd419d870e 0x1b5c0a286f6836b 0x33c07941bb838a) (w 0x81c17341ff8156 0x5243a286a68457 0x9360a286ee845b 0x1a3a135c1450dc9)) (q (w 0x1bba140c6990326 0x18c0e742bd82a6 0xaf43b242c780ba 0xb2620c84a6857b) (w 0x175218ec18f0f5d 0x64c3ac43358b22 0xec33e434f8f72 0x2d605a857e86c3))))))) (q (q (q (q (q (q (w 0x1d4a1b3c8a90f59 0xec488436b8bee 0xdee45183d086db 0x1564c980551025) (w 0x4fa1bfc03b07c9 0xec21d413f8076 0xe3601d8438870f 0x126a1d0c03b086d)) (q (w 0xec1f543cf8076 0xf6601d83e687a3 0x219a1efc03b0879 0xec40a43e18076) (w 0xf9e01d87fc87cb 0x24621f4c03b0b11 0xec3f643eb8076 0x102601d867e87f7))) (q (q (w 0x62206c03b1049 0xec30240198076 0x104601d8644881f 0x260220ac03b0ffd) (w 0xec401442d8076 0x10de01d89268867 0x179a21cc03b0bd5 0xec2ba443b8076)) (q (w 0x111e01d875a887b 0x1792230c03b12d5 0xec30744638076 0x123601d89ce8903) (w 0x175a10ac03b0429 0xec490448f8076 0x127601d89ba8937 0x2202255c03b1125)))) (q (q (q (w 0xec3f844c58076 0x137601d877289ab 0x20220aac03b02a9 0x174098403b8076) (w 0x10d606c843489c7 0x13de001800901b9 0x3ea28fc1530e01 0x23a290c1310fb2)) (q (w 0x4e229ec0f30fb2 0x19b439940818102 0xafc1f480790be6 0x53c380453f8b22) (w 0x1d44f845498d3e 0x51439e86e08aeb 0x152428f87ab0e02 0xb9c03c85f08a3f))) (q (q (w 0x15fe42983ea8a93 0x1c022c3c0790c7d 0x162628f86bf0296 0x16b22d0c1c70819) (w 0x8c446341d783ae 0xd4e1a9836e8b5b 0xf7a2dcc39306d9 0x16744f945bf8726)) (q (w 0x1756035863a8b3b 0x175e2ce883b0669 0x175c49184270b39 0x2ec092859c884f) (w 0xcd4491859d0842 0xa8a092c4270bae 0x128a0eac1db03aa 0x184c1c641db88f6))))) (q (q (q (q (w 0xcd61c9838c8547 0x1412210c12500f1 0x18341fd44278b0e 0x175e09283ea8b3b) (w 0xfea2f0c5131142 0x4941f245e5824a 0x179e064822107cb 0x15ca2f5c60d07a1)) (q (w 0xb5425f45ed8afe 0x17be092842c897f 0x279a2fbc60d0bc9 0x247407d45fd88f2) (w 0xcc06888308c0b 0x183e46284088067 0x17b6275858d0bd9 0x8ea247c125091d))) (q (q (w 0x10a40ce4613814a 0x18864db8843033b 0x127c2c0854110b9 0x150e0c285428b03) (w 0xf0c22080a30759 0x18be09283e88883 0x18ce37a8781027d 0xd822bfc57f0aed)) (q (w 0xafc2bf463b824a 0x10de29284368aff 0x1bfa320c1530f51 0x1bfa321c6df028a) (w 0x1bfa322c69d029e 0x192635e86478296 0x1946068814b0d79 0x1b72273c60f09cd)))) (q (q (q (w 0xe0c252460f828a 0x5f40bd82108cab 0x10a432b865482f7 0x67439c417d930e) (w 0x1bf232bc987136e 0x138421b465f8c1e 0x122c1d087030e0a 0x50c28f86930726)) (q (w 0x1764308860d03ea 0x197c1f483eb07f6 0x1bb2270c451024a 0x207413f818912e6) (w 0x17cc2ec82e703ee 0x1b1437e82cb07d2 0xb2e00c81250e06 0x174c0c883130c0d))) (q (q (w 0x14ec36684d50bb6 0x18340a286cf12e6 0x27740b4818907f6 0x51437183610fc6) (w 0x7dc0fa881b0392 0x64609283e90bb2 0x183a1fdc1450dc5 0xb2c38241918322)) (q (w 0x50c0c886928597 0x10641fe82cb0323 0x210427080190856 0xff439e865703f6) (w 0x20ac1a1842b0832 0x6403589b7130e 0xff44d484e08597 0x208400c842b0832)))))) (q (q (q (q (q (w 0x7ec420806b0596 0xe0c4ab873d0cae 0xb2e4db89870856 0x21c1b7802f0b65) (w 0x1064415835d0596 0x5f41c18987136e 0xb2e49883e882fb 0x13860e3812509cd)) (q (w 0x103228fc12508c5 0x81c0f9440d8442 0x14ee092821483e7 0x15fc2b983bf0a61) (w 0x14c603c866d057e 0xda21a8c351072d 0xb5c38d420f841e 0x28605089da86d3))) (q (q (w 0x113a1cbc111025d 0x372241c44d0906 0x23e2308c41712be 0x21cc3d2465f8e86) (w 0x2764068865e8cc3 0x199e103881e8ccb 0x1bfc38281670a01 0x13ac0a586ba8cdf)) (q (w 0x161e09285868ce7 0x19ce09286730a01 0x19cc33ec2070031 0x19444ec45878b0e) (w 0x2240f081ce8ca3 0x161c0a586c28113 0x13344ec80d10ca2 0x8a41348233061e)))) (q (q (q (w 0x21ec33e850083c3 0x1bfc382840902ce 0xc3c266812503c2 0x78611482690466) (w 0x2ee41d819f0175 0x78223bc477097d 0x1bfa0f0c6650176 0x109406e44bf840e)) (q (w 0x4dc2a3458792f2 0xf141d841378b8e 0x159c0dc80968a8f 0x8b44af842b0a82) (w 0x3a426d8936812f 0x586097813502c2 0x136e4d785470ac5 0x1bda308c6110ac5))) (q (q (w 0x45427146518fe6 0x212332c1bb0c6a 0x230402e81b90366 0x19ce0dd8635022a) (w 0x128a33ec0850c69 0x171e30888c30b8e 0xc3c0dc81b30cfa 0x14400182310466)) (q (w 0x7840e687230096 0x6ea0dcc22904d2 0x6e40b08097812e 0xaac0e6804b0e46) (w 0x9a40f082290462 0x45405d81ba8097 0x8c42e341618562 0x6e60f0800304d2))))) (q (q (q (q (w 0x4dc09780e90ac5 0x6ec31a811500ba 0x12c0b081b90cbe 0x19ca025c26903c2) (w 0xc3c0dc863500ea 0x78413482290466 0x132209bc04b054e 0x8a409b82d7012e)) (q (w 0x12c154826903c2 0xc08e87fa8097 0x4761e383ae812f 0x4de0d488951155) (w 0x9c20b0c3831385 0xc9c2e741b991ca 0x4820f0c8110ac2 0x12c138426988ca))) (q (q (w 0xac01488fa8097 0xaa609285488057 0xaae2d681df0fbd 0x4de48081df026d) (w 0x77e40987df02e5 0x242d682ab039d 0x9cc09b89928557 0x282209bc23304de)) (q (w 0x8b2155c0050556 0x56e0ad830f8526 0x95c00382d505a6 0x9cc13781a90a36) (w 0x160c0ad43278466 0x24343c184410232 0x11fc4f2415b8466 0xa642de857b0b06)))) (q (w 0x56c21a83a30aba 0xac19388130d06 0x9cc0d481370556 0x9bc28d8257121a) (w 0xae2598a090466 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,46),(18,118761685377159),(19,1094477526137757831),(21,133603213631638),(25,824251650810216583),(29,4722911480553876881456),(30,918831641232777354),(37,9187320823005027131558),(39,62871669594184056575180936),(42,1094478076094898315),(51,76472675504789025985822864),(52,65289816381322892860866696),(57,163421989087055435124835434502),(60,3383424),(62,71334740848004539675189385),(64,66498631664601462463430801),(65,138553498763388),(68,62870636644069923250847880),(73,916177787583101432530488442964),(74,986403230916870298),(75,66499000594983187062603915),(77,9298280542512569057480),(80,981883135527706767),(84,118211795402887),(86,64383048328715367900954771),(90,1278096),(92,1139534415615680711),(93,16980582625),(94,136904298914000),(95,15033630864),(107,12765561280206010277919),(111,117659959230615),(112,13577312604388663763017),(127,94909975115756512467681327),(128,8043618171433854951451),(129,94905289007702009469853725),(141,123151745163311),(142,1089988771729023122),(143,1835114),(145,119859250954395),(146,129),(150,121508719665298),(159,1288046537603203086),(160,15034171482),(161,14631010394),(164,10470227999),(166,11437526317883373985814),(170,1116993321895460961),(172,7969952822571901829256),(176,136904298438801),(179,8389500958),(182,282280554095039643588122443794),(184,828762946549137542),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,97316578082950),(190,123706937647249),(191,65289927295974515405848711),(195,194620672491619),(198,1089991520709730443),(199,123153691811936),(200,2765623195304248198140140270980456246543638542),(202,2089335797133173826439968242941962),(205,11275657350),(206,123708548259985),(207,136904298930385),(208,2329668603827925542803029412029136331589442111276283396130),(213,1368201),(214,9298280542510085734567),(216,936843290225000588),(218,968386083560824967),(220,7674755362955254218887),(221,1835164),(225,145657470096019569166547312004427082432546),(226,1278049),(229,10994736881380184383498),(231,11544125578),(234,1414190210337841178),(235,123616354679158742884614178),(237,139103322177693),(238,11879669898),(239,73449180359634182921601158),(240,76473745406944700699934888),(245,623988277693617491513252724884),(247,6369444173129812637842476311650351),(249,1360149213027319846),(255,7969961800084342595720),(256,14315123789751940145186),(257,13577348635934796931113),(261,15089945614031377539106),(263,13577744960948678787089),(265,1450128),(266,576487143736950822),(275,2170465435547780508135207559380998),(277,11806492730052850417711),(278,1278104),(283,1094477525801844870),(284,950361788171845811),(285,1089971177462849682),(286,1103514962096447634),(292,7627107077052457967525339046019156),(294,12482723869),(308,76472860120839754557309066),(309,138548935098399),(316,1950089428668301334),(320,819734300173066256),(330,1121529912375025817),(334,7505387856700126030729720984199195),(337,1670886045396910106),(338,94907281256061970101428255),(340,4026990640),(341,133603213631635),(350,15033909306),(352,11585118260682304167978),(354,15101264084),(355,94018781454477),(356,123709488234649),(357,576490992228941846),(358,2515266397298923014271456770277404),(367,1103503417425625244),(376,14794739153262386675778),(384,1468229558448218118),(391,136901614297244),(397,995413729243398294),(398,138553498378336),(401,896344759033901351275193958474),(404,11437499272096421175334),(410,12765664863547799822362),(411,32040223946946570214768650),(418,2535600817311215543840439949131810),(423,100063074705447),(424,923349533773119624),(425,995409880146993294),(428,1089990421198299282),(429,139104597016748),(431,102816485187731),(432,3440768),(433,118207567044679),(435,16644833400),(436,1139540462795186333),(437,15033876534),(438,576511335945879578),(442,80273610948705),(443,111225640025575111036100625),(444,247617025176164643819313709072),(445,9335174031206992150696),(447,1540279456911474758),(450,1013428127685329041),(451,1558296054712582170),(452,123159598211216),(454,1558296054712647706),(459,6936818031166705787020),(464,1558296054712647754),(476,1139531116342124698),(478,7627107077052457967525339045756980),(485,990912328102027403),(487,12987084341976316444752),(488,1540278906820018198),(490,73752592536779443454320793),(492,1540279456911474710),(495,1558295504352788506),(496,563016481593032760),(498,30790016974870),(499,576527280542253112),(500,3539072),(501,3408000),(509,136349911810079),(516,3473536),(518,4722884429266077171738),(519,68723436568618),(520,563012083009781840),(522,4722884455657577693222),(525,1121529362753708233),(528,413),(530,136903761952921),(531,576522881690370096),(534,576524531696156754),(536,1089992620221554834),(537,544999334170386520),(538,118761685704839),(539,4722929499351238410332),(540,563016481593065532),(541,576493741612089370),(542,601692661014597148005957599258),(545,12765628834200420605963),(547,28455182449),(554,8265123232005697019962),(560,563012083009732650),(561,4722848401019082522671),(564,139103053766856),(565,8080633257327412322444),(571,1139534414541709485),(576,563012083009585200),(577,76170591763467142023053466),(578,563013731606028348),(579,1008906378531954727),(580,123709890953373),(581,856757874586225719177231654943),(582,4722884455657577725994),(583,463901001410535438),(585,1121523865061097589),(588,835681),(589,576493741612023834),(590,4722884429816101527578),(597,4722911480553876947000),(599,194621209395299),(600,1441220604195176496),(601,227),(602,16443531443),(607,3288719390),(610,4722929496602325114972),(611,13208386729564038815782),(612,9334894775043940892811),(616,1121520016703283335),(618,576527279736946744),(621,9187568539678109270162),(622,188030850195478),(624,481939041164943407),(625,8117274542246028517515),(627,576519582752784426),(631,1094477526070411402),(634,13429788193594314162220),(635,117657945956491),(646,13651113095330339184727),(650,7969898747490334834833),(651,134704335896755),(655,481918149437308975),(656,517514552801962505459857457288),(660,549957784193497929607120731413282958934050),(661,108208048433055081740124230),(664,921066079466777105720622407732),(665,307042983687456028022492430370),(666,4125806661722910743014263376384913609589063714),(669,26391433527334),(670,547222695745580433061920735368),(671,2535600816101810032318700660940834),(673,139104932561077),(674,9335169527058145902764),(675,1103514964244193426),(678,76471457997153916479946886),(679,63145794043468081231188187460934246448),(680,102814740168801),(694,62481180045575623294736281731837919280),(698,936835043887767688),(701,968386083359498375),(702,139104597278893),(703,576529479028670523),(704,9335174021314072215740),(707,9187455941986816770182),(708,1982578),(711,13577920650811833794608),(715,931042135182645058132356423741),(716,12618090910408166268998),(718,2809984),(719,14351864145614343323654),(720,4722848400468722704410),(721,14499438098204019736582),(722,102262097961003),(723,14315123789751604543522),(724,14942159955973048975366),(725,123615100291544634567647238),(727,123709890977992),(728,3449143),(729,119311374540934),(730,3514655),(731,3547451),(732,4722884447410435317786),(735,12765664862997775466522),(737,1121530462063755417),(738,3547423),(740,11142099159290017587238),(741,3187015),(742,3252597),(743,1139547611231617208),(745,12617969311018801094687),(746,114362497458191),(747,416),(748,3547439),(749,4722762847470307696671),(750,13651153631026661179442),(751,5050894460773731803735194545209366),(752,63228495937586),(753,3547447),(754,428),(755,4243142982560129671199),(756,136905573990600),(757,1932092074401251350),(758,563013732679901244),(759,63779392733266),(761,3547457),(762,102816283836554),(763,343),(764,14647165200672710262850),(765,14942313105852063088706),(766,8301958157414907936913),(767,15052993570294320398402),(768,80273610948638),(769,2434178864865653283477311055216692),(770,7969790671544839733384),(771,2028466291749516060052333485178886),(772,3187027),(773,3449175),(774,3514711),(775,10469851167),(777,1089987120515678387),(778,3514715),(782,80273610948710),(784,139103321661585),(785,80273610948720),(787,9335169527061367193780),(788,76171477315281164759933111),(789,3449191),(790,3481959),(791,432),(792,995415378779332754),(793,86446239846732505211420686),(794,1835152),(797,420),(798,702641815480746012),(800,15033303071),(801,1278064),(802,1179760),(803,917529),(804,1245296),(805,7969898747490334834823),(806,3449203),(807,1134992874514653275),(808,1135030266030170142),(809,11437499272096421175318),(810,15101296785),(811,123709756219537),(813,80273610948714),(815,1835160),(816,123153020641376),(817,7674750842310646415500),(818,1008927275360616587),(819,13577366650333239574575),(820,122408203798455938494070850),(821,133605831123122),(823,13577938615732051247134),(824,123709286916241),(826,136905573728423),(827,136351656902713),(828,13208413754460270772294),(829,114852675792881974466011165),(830,1008903083084841096),(832,139104597278924),(838,15089999657227509891106),(841,1753174),(843,1116992771199459367),(852,684627416971264024),(853,2535600816102142132265419658395682),(869,123709890822301),(884,123708816728209),(899,102816485294234),(900,819735405792378934),(902,837749804301860922),(903,13577348635934797389872),(908,13577348635934797389871),(911,435802349553976100503210213406),(915,1139531114798727325),(916,76473745663672971553325268),(917,1896078671618916402),(920,133605831155925),(923,981904030141407378),(926,123705595469969),(927,103366643761299),(928,66498447057536491931697290),(931,16241156126),(954,6789108968389319221384),(961,8966135553199758000274),(968,9298167937122211668057),(985,114362766901263),(989,1117025756146180201),(998,136347026014313),(1000,990912328639144093),(1001,13355929156955920621615),(1002,196819561537603),(1003,196819561537571),(1004,14832836817),(1006,1117015860474355808),(1008,2535581007851665260734022372622370),(1009,3449209),(1010,8264979067335235330075),(1011,119311441690777),(1012,13872496542763753201752),(1013,981886980193509403),(1017,1135026959375114270),(1020,79171347423262),(1024,118211728736455),(1026,981896331680506002),(1029,14228791441),(1030,1094475876802961555),(1031,11142297321521979711530),(1033,1094478076094898346),(1035,123709488234700),(1037,11142315338119512449038),(1041,14020088508102268911676),(1045,123709622419609),(1046,1139547611231568050),(1047,1139513522008596634),(1049,3416379),(1050,1008886590141939808),(1051,123709890978001),(1052,139103322218712),(1053,16980386008),(1055,12618090910408166268950),(1056,16980385945),(1057,139103322218696),(1058,968388282651123847),(1059,3481903),(1060,1396217593001721878),(1064,9150593984536427307062),(1065,3416445),(1066,1117015865104793657),(1067,14315123807345938333762),(1070,15101231313),(1071,1139547611231699122),(1074,120960977617035),(1077,13208413754460270542886),(1078,114852565094406983399596124),(1079,63228831621150),(1080,133047819984926),(1082,15906472107),(1083,118211795427475),(1084,842274297670213779),(1085,3481969),(1090,792727552393306248),(1093,981884780365078567),(1094,76470351061902905220145289),(1095,1135043453861634153),(1096,65289669010057027776749704),(1099,136355885326525),(1102,8154447287659701821638),(1103,1135043453391888414),(1104,3416435),(1106,136346555850807),(1107,1094498968963309715),(1109,98967590625448),(1110,13356005718149586042910),(1111,123709555384531),(1112,13208332681418425950255),(1115,100617260548230),(1116,113643749955257346237980728),(1118,14020088508102268911645),(1119,1117027414004408500),(1122,3481963),(1124,3416427),(1126,79168125919262),(1128,986399382491603083),(1130,9664077871),(1133,123709488177302),(1134,1094495120404332698),(1137,1116992772810154000),(1139,118211594494102),(1140,981870484633411611),(1141,1013428127954157718),(1142,123709622509772),(1144,136904298930380),(1145,1008905284121591904),(1146,11437373169657520111647),(1147,111829881547431942942285874),(1150,15101264077),(1152,1094477526070542490),(1154,9335169527061367455961),(1157,136905573990569),(1158,1094498968359362743),(1159,11437247068317056942099),(1162,13356005721448725102666),(1163,12765709902292852490266),(1165,11807051172558286553136),(1167,11879637126),(1173,1245286),(1175,122408351372412926619615298),(1179,139103053611165),(1182,101167352135848),(1183,123315045737123898500644930),(1186,828762947891437703),(1187,1139547611231781084),(1189,13208332681418425622535),(1190,9298276039463033012434),(1191,6863017558368784269427),(1192,11437373169657520209951),(1194,8929206035155875692742),(1197,1914089222441812010),(1198,101167352135815),(1199,1121530462734844057),(1200,11437787517865735675935),(1201,8929066404872709161106),(1203,9150566947541339070491),(1204,63475173277808086433841299),(1206,11806479223655571611689),(1208,73450139590323267307716747),(1209,1094477526137757862),(1210,13761721467540317995042),(1211,121510733349021),(1213,990912328638898323),(1214,9335173998771600531624),(1218,7969817691493336531089),(1219,15101264017),(1221,136904298406033),(1223,123709554925713),(1224,1089994819580379341),(1225,1094478076094898330),(1226,1396214294534086694),(1227,6494033123002691993736),(1228,123709622460569),(1229,139104932790485),(1230,1089992070801309901),(1231,1089990971088363721),(1232,15101296793),(1233,123709756252313),(1235,1121529913046376658),(1237,1117015867454570701),(1238,1094495670428213395),(1240,15200693644017212915800),(1243,123709823328401),(1244,1139547611231649980),(1246,13872496542763753201720),(1248,136904298963101),(1249,136904298856605),(1250,1139544311153205436),(1252,9298280542510085726375),(1254,139104932503731),(1256,103916131229862),(1257,123709756670109),(1258,1013430876397731993),(1259,9298276025712023183453),(1260,842273747645841542),(1263,846779545893945483),(1264,7674624743720103297160),(1265,9335043388333347782801),(1266,119857237680263),(1267,8117490716677812420753),(1269,6789217056979600720008),(1270,9335043392731394293913),(1271,8264983604474263158880),(1274,824242854582894622),(1276,108203104088588605979025455),(1277,66800715464475091397607563),(1278,9298140900131283918875),(1279,76473745663672971553079447),(1283,1360189345268744206),(1285,917601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563482,get4 s2563482 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563482 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc49e830f0c51 0xb5411982d30302 0x60c0cd89d0826f 0x66e0a2863c82b7) (w 0x18040bb87830232 0xaac4b882ab0466 0x45411641a98466 0x95e01581a901aa)) (q (w 0x180414cc14b0d51 0xaac0d480d504ae 0x217405f41a98056 0x3741f9836f1016) (w 0x11bc2c380fa81bb 0x6ac44b82df025a 0xa3c3c18973012e 0x19ac45580dd01aa))) (q (q (w 0x164259890d0a36 0x6a4480817300a2 0x56c01581370556 0x46411640598466) (w 0x8cc25984ef0f06 0x34406c80030556 0x1e0a02cc02b00b2 0x8cc11684b30232)) (q (w 0x77c06c80d10556 0xac02c899300aa 0x166236899c8057 0xa44025c04b04d9) (w 0x81c2d240978332 0x3761dc81ba81b3 0x1462096c1530f5d 0x16540aa41378a6e)))) (q (q (q (w 0x5ce17981b482b7 0x1312052c0a507ed 0x164c01d41a98b1a 0x6d62c9856c8077) (w 0x12aa0adc54b02b5 0x27405241df8b26 0x2962c58436813b 0x25f2119c5910afd)) (q (w 0xc1417c4257851a 0xa3613f86ec84db 0x4e2148c4990f49 0x12609381230092) (w 0x1bfa093c1eb0265 0x4d40dd41eb8c82 0xc3e146870285bf 0xc9e3ac827f0f91))) (q (q (w 0xebe37d88b90e05 0x7b64dc81ed128d 0x7fa1dcc0cf0ee9 0x33c05341ff8fce) (w 0x1260248132886f 0xfd2220c0a106a5 0x10c422740b98172 0xcfc4684431889a)) (q (w 0x1d5406486fa88db 0x6742d784a488ff 0xe5e05583968957 0x205a262c5230351) (w 0x20fa277c6e90706 0x214c2eb45498bee 0x2d44c5822c8abb 0x19b445e86fc8ac3))))) (q (q (q (q (w 0x114437f858d00f2 0x1b2c36288430e0a 0x15fe23d80b48adb 0x10222c3c1250b71) (w 0x954079458b824a 0x23a4080425581f2 0x163629b890a8203 0x1a3a2c8c1c70935)) (q (w 0x53c34a4595829e 0x1b8c21986da8b4b 0x23c42c045ad8dbe 0x128a2c0c2d508ee) (w 0x6142be8581117e 0x1f0447b87b88afb 0x16063c587c70f36 0x1eec34985b90b1d))) (q (q (w 0x2841a985b30abe 0x81c28084cd13ca 0x1024326887b0b02 0x15e4228812506c2) (w 0xab410b801901fa 0x13a40f182d50562 0x2862be847b08ca 0xc6c05c83f10881)) (q (w 0x11cc1d884770142 0xb5439f82b1055a 0x15f423d846503c6 0x2862be847310ba) (w 0x189c47888390af9 0x11dc16a81850142 0x160c23d82688143 0x1544c982ab03c6)))) (q (q (q (w 0x15616a80a11026 0x2860f380870425 0x2e638184050d4d 0x169a109c2890d49) (w 0x9dc13d82010b92 0x9a6062890e8403 0xdea155c4a50c69 0x26e42e7858d04a6)) (q (w 0xc6e23e89c4855b 0x8542f8825f0961 0xafc0e3807908c6 0x1a940ae86b684bf) (w 0x58c0ab86d686a7 0x12b43b4416386a6 0x71c40743538ed6 0x7b60f682ac86f7))) (q (q (w 0x2512156c4cf13f1 0x165437643b18526 0x2cc12c813487e3 0x2d2059c00900ba) (w 0x4743a042598232 0x18d405a84670896 0xac12c84310672 0x3dc1e98564823b)) (q (w 0x3de068802f0526 0x2c412cc3c101e5 0x6ec068802f0fa2 0xf4e1c1880b0cbe) (w 0xe0c1e989770375 0x231445643d38702 0x1c142188409065e 0x126408c86fd10e2)))))) (q (q (q (q (q (w 0x71609281c502a6 0x1ea43d386610645 0x12841ac844a8647 0x2314191435988ce) (w 0x10c419783590812 0xac2c481250232 0x2644017804e8647 0x71419181bb045a)) (q (w 0x4741e9802b00ee 0x2260ee8088809f 0x7161b780290371 0x13e0028003009d) (w 0x6ec393887506d1 0x776015804f00b2 0x127c47884f91209 0xf4c0ee846500aa))) (q (q (w 0x474015804f00b2 0x1e12027c0050006 0x12dc3ca87b50a1a 0x169437a4059897a) (w 0x77644f83ae823b 0x1a6435184cf0369 0xc8e0ee814f0d42 0x270c4e0819f0945)) (q (w 0x19c1e6885c833f 0x15fc02a82ab0946 0x191405a819f0646 0x162431a82e7056e) (w 0x1e42f9863f0cba 0xac09288d507d2 0x6e202ac01904ea 0x1a6a033c1c50042)))) (q (q (q (w 0x1d1a0dcc69911ee 0xe4c28981b9029e 0xfac4508693023a 0x1624015804f024a) (w 0x85c4ae41b98056 0x1bfa02ac0550372 0xde20dcc69d00da 0x1fa417e834d0a4e)) (q (w 0x1664103803b0e32 0x1c641a68378838b 0x100c1ff82070076 0xaae35986b10d7a) (w 0xc8e360814b0e05 0x101414481df0dfd 0xaac0e242898296 0xa2435a86b10d7a))) (q (q (w 0x1a4c2c4892b0646 0x228402c865f0922 0xfac306863f0cba 0x1ec09285e500f2) (w 0x13c015801900aa 0x7160be808c80f7 0xf3413642898706 0xcc4c2802d1356)) (q (w 0x2340508211034e 0x1dc017828901a2 0x1f72050c07b00aa 0x81c213803b0932) (w 0xee0f58367024a 0xa2405081a786e2 0x15403b807b005e 0x109407b407b8032))))) (q (q (q (q (w 0xe041be880b09be 0xbc04b80770112 0x278409040898006 0xb542a082b11016) (w 0x22400389c90cea 0x9c025826f0452 0x14068802f0526 0x15403b804f0006)) (q (w 0x8b2013c07b012e 0x1ec02a865f02c2 0xcac07c4027804e 0x109414980d105f2) (w 0x1564058634809f 0x8c1aa80870c69 0x14e402a8067003a 0x19d412881e1035a))) (q (q (w 0xec40cc80d104de 0x159a00ec293004e 0x14e400e8425009e 0x19d412881e1035a) (w 0xa4c1d8819904de 0x9ba00ec02701a2 0xb12011c29301a2 0x12d428b823d134e)) (q (w 0xa4c4af842b0046 0x67c1164023800a 0x13440138023009f 0x15623380b48047) (w 0x197c00e841f0869 0xd44422401d8046 0x1dc184857b1016 0x8e06880a9005e)))) (q (q (q (w 0x202033c28b13d5 0x202c05880f30792 0x265c03181e5010e 0x2c4182842e80f7) (w 0x6640198985005a 0x6ec033807b000e 0x18d403b802f0046 0x962011c0d1003a)) (q (w 0xd4196402d878e 0x8c32f4033860a 0x2d41c284a68047 0xd60dd822d0832) (w 0x6ea033c22d01aa 0x1ee05a822d033a 0x8c42ee81010545 0x129c0dd4081842e))) (q (q (w 0x23c077826e8113 0x8d4044882b06ba 0x2d40be80cd0706 0x48a04bc22d0376) (w 0x3bc04080a710f2 0x50c047839301da 0x16bc1ae83ab07f6 0x1ec41584230856)) (q (w 0xe0c03386930112 0x1884135817d019a 0x114405a822d0376 0x8b44db80970b12) (w 0x712033c0b50376 0x1ee1c18077005e 0x22c02f882b094d 0x1ec0cd807502fa))))))) (q (q (q (q (q (q (w 0x8b40dd838300ce 0xd74415405f816a 0x20fa033c4a7136e 0x12ac1fe86d50b3a) (w 0x2062c48383130e 0x81c077806b0321 0x64047808b0686 0x19c1fe842b1056)) (q (w 0xe0c1eb89870956 0x6ec0a480b502fa 0x1b3406480810d8a 0x5242cd81bb00be) (w 0x1182033c6c5016a 0x10040ef4081895a 0xf9c1dd85708113 0xb9c34685ff0a5a))) (q (q (w 0x135c03c866d0be2 0x23e03c863f0a02 0x25e17384fd0ae5 0xa1414385530341) (w 0xf3c27d80a48143 0x15ca053c0790c3e 0x1b1c36c84fb0d1a 0x91c0eb40a9834a)) (q (w 0x14a2076c5730a06 0x13ac27986ab0482 0x24fc49780a901da 0x10cc2aa81a509ae) (w 0x149436886c70db2 0x19b432e863f08b6 0x164c1b0864d00f2 0x2a420580a08153)))) (q (q (q (w 0x1b6403c863f0cda 0x14942c986d10d8e 0xf8437140a988b6 0x61c34685ec81db) (w 0x13641b0864d0126 0x1e432e85571172 0x24bc42b86250c12 0x3b4200840b127e)) (q (w 0x193c22d845d0152 0x164c36886c70db2 0x1b5c37185250ad2 0x1aac12185288127) (w 0x164c2ab88b909b2 0x17ec05084f30a4a 0x18fc336864d09e2 0x1e41b08439014a))) (q (q (w 0x164c36886c70db2 0x1974052c5250352 0x164c203840b00f2 0x2a604986d70dc6) (w 0x2a403c80a71361 0x14942c986d70126 0x14942d640938dc6 0xb8428240a78dc6)) (q (w 0x164c26b83150aae 0x2941da82c48153 0x10e431f865d0152 0x164c05383fd00f2) (w 0x29604986e30a4a 0x26dc252820f0d0d 0x1e431f84510ade 0x17b436e40798b26))))) (q (q (q (q (w 0x149404980a500f2 0x114425140798dc6 0x84c1f083fd014a 0x1e604986e300f2) (w 0x24e38284110dfd 0x1424052c6590a61 0xb04272840f0416 0x16dc22388c509d6)) (q (w 0x29e15f85ed07d2 0x1402052c20b0149 0x103c05385090c06 0x231443d82c109ca) (w 0xefc1f485b7088e 0x8cc1a582bf0bda 0xc5c0e140a789d6 0x140413d834b014e))) (q (q (w 0x111c43d84b10902 0x17b41df83e90be6 0x29e2758233057e 0x126a054c28304c9) (w 0x35413840ed824a 0x3de23384a281df 0x144a090c12509a9 0x167c2fc821d0722)) (q (w 0x13d429986370c72 0x5c0ec81a309fa 0x7e410a83130082 0x18b41f485d9098e) (w 0xd241f588a10812 0x17b2020c4ad09ce 0x13bc11641238a4a 0x1a9c0a786850287)))) (q (q (q (w 0x155c1728504830f 0x666232844a8323 0x18ba0cec82d0b11 0x68e13381a18bc6) (w 0x6960dd89870169 0x10a405a856d136d 0x6b611681bb034a 0xa1414387e10a9d)) (q (w 0x190a0e1c12505ce 0x1a4c0d6814500ce 0x6ec11681a50832 0x17fc10581c280cf) (w 0x6b60a78698834b 0x109a0e1c1250455 0x52c34241c5824a 0x53c35341d78d12))) (q (q (w 0x1b7a0afc1d702be 0x1f343e041d780f2 0xe4c292842c83b3 0xafc15041e1824a) (w 0x7c4165420b821a 0x7c6092840d0442 0x1622107c3a30b11 0x14642c442118a36)) (q (w 0x85628e85888427 0x8ea10ec2370b11 0x14dc2c442298a0e 0x8c609285588457) (w 0x1552119c1250ab5 0x4942ab4237824a 0x8f61cd85888477 0xeca120c39f0b11)))))) (q (q (q (q (q (w 0xea42c442438a0e 0x9461d38588848f 0x13fa12cc1250a05 0x4942bb426d824a) (w 0x9c6092850084df 0x1622143c1250ae5 0x8d42c442898a72 0xa2e0928504846b)) (q (w 0x1622151c8dd0b11 0x4942ed42ab929a 0xb2e28389548583 0x92216ac12507cd) (w 0x19ac2c44249824a 0xc16283899e85cf 0x106a184c7310b11 0x26b42c443138a0e))) (q (q (w 0xc5e0928414862b 0x189a195c85f0b11 0x141c2a243438a0e 0xd36092843a8693) (w 0xd66092843d0b11 0xef21aec9b90b11 0x20342c44361824a 0xe16092848c86d3)) (q (w 0x16221c8c1250939 0x49433d439b93fe 0x5560928154873f 0x6321d1c8a70b11) (w 0x4941b6418d8a0e 0x26e283809a86db 0x16221d3c7290b11 0xac2c44137826e)))) (q (q (q (w 0xea628384da8057 0x258a1d5c1250cdd 0x141c2a343b18a0e 0xed628384308767) (w 0xeba1dec1250b41 0xc6c2c443af824a 0xf2609285908637 0x162053c125014d)) (q (w 0x4940ee40598a0e 0x25e092809683bb 0x23a0f6c1ed0b11 0x141c309408f824a) (w 0x97e092825e879b 0x102052c1250149 0x4940c84041824a 0x64614a8588824b))) (q (q (w 0x256a14ac5250475 0x1da21e7c58b095a 0x9621e9c76b062e 0x96637f86f70ff2) (w 0x95a1ebc4cf098d 0x27e43a541838306 0x1bf212bc76b0ed2 0xef21f0c6dd028e)) (q (w 0x52c37643bd8442 0x51437643e78d5a 0x1cf41b543e98d9a 0x79416e436b87d2) (w 0x94e129829683cb 0x1b2c032807f13a9 0xdac1f8407f8072 0x128a16ec3e7052f))))) (q (q (q (q (w 0x1b4247436b8912 0x20d40a8800e80db 0x1b540a3879287cf 0x3760cc80dc828f) (w 0x6661c783bf0bdd 0x208a1c7c5eb0bc9 0x82403643e98aba 0x8261ba883480db)) (q (w 0x2e21bac63500ea 0x2e630089f5003a 0x20ec0f984c10755 0x1bf450381c70372) (w 0x18fc305884707a2 0x814210863b0b16 0x1bec1c580b70032 0x6e634486ef0de6))) (q (q (w 0x816015818d0485 0x182c1ec83fd0371 0x2dc1c586f30c76 0xff44c3809f040a) (w 0x27d431d860b07b2 0x6e605b838b0de6 0x158c1d482890759 0x81603a836f067e)) (q (w 0x266c2b284cd0125 0x8141b8880b078a 0xf641e883fd05f6 0xe2c37e863b0c16) (w 0x1c0c14986350de6 0x34405b86f702b6 0x24e0dc809f13ea 0x2e40dcc5f707b1)))) (q (q (q (w 0xe2c05b809309ee 0xb12049c6f3013e 0x57a05cc09307de 0x2e41e1849f0706) (w 0x2e604983ef01aa 0x24c05c80d50cbd 0x1d4405836e8127 0x1ea408d84808173)) (q (w 0x1a040aa87af0f4e 0x641e283c30bd2 0xe0c405837d0702 0x46e21a836f06e2) (w 0x27c08d80750531 0x46e06a83ef086a 0x24c08d80d502bd 0x816253865e8237))) (q (q (w 0x46c06a83ef06ca 0xe0c4e987368237 0x197c116815f131e 0x1cf40074299813e) (w 0xa64068819b106a 0x24c04f8153029e 0xe0404a40d18236 0x268c1ba863506de)) (q (w 0xc19f805f022e 0xdbc2f481a6812b 0x17409880570032 0x19c00183750c6a) (w 0x13402b81308337 0xf14251819a80af 0x18c41d682f5078e 0x34427b80950e6e)))))))) (q (q (q (q (q (q (q (w 0x24e04f80930236 0x1a4c17d838b071d 0x24e04983f3016e 0x128a04ac3830951) (w 0x2752068c8371332 0x3441b7843f0672 0x38c010802901be 0x1a6a068c093013e)) (q (w 0x46e347869913f2 0x17d40e781850451 0x1e443e741858762 0x69e06886348337) (w 0x73e34b8401090d 0x18342f183d904ca 0x17a413a85e50c5e 0xf041e383c501f6))) (q (q (w 0x3ee1c5880b0702 0x8a61e083c70c09 0x2dc30283fd0371 0x37c00d86930716) (w 0xca0dcc09f01c6 0x2bc07480070366 0x79c11482f90372 0x21c0468339007a)) (q (w 0xa5c0d380fb06de 0xc06f8693016e 0x38c01080290036 0x24c00c80d1013e) (w 0xdbc2518388807b 0x8400182f70682 0x18c41d680e30052 0x24c01e809f0e6e)))) (q (q (q (w 0x21440e782668053 0x85c30685e307b2 0x12cc17385e50c5e 0xbd434985e90032) (w 0x90c1e28029012a 0xf439b8631075a 0x24c04f838b016e 0x197c06982088053)) (q (w 0x3464668258807b 0x37e04f80210411 0x188c30e806d001d 0x177a007c6010e12) (w 0x34c05f40e3899a 0x3e00c800f017f 0x27c06f836f1016 0xa41f983990126))) (q (q (w 0x64c071870281bf 0x1bec1bb81c5095a 0x1bdc37f87f9119a 0x38e37686fd0d12) (w 0x13342f784930d41 0x1a6c08d84ad07ae 0x64c31d862b00da 0x1a740a887a881d3)) (q (w 0x64c42480e881f7 0x1e92074c62f0bc6 0xb7208dc69902a2 0x38c07d811b01d2) (w 0x2e400c84210c7e 0x24c1c580b701be 0x83c1cc83f307de 0x27c00740df8052))))) (q (q (q (q (w 0xa404980df067e 0x12b414e83bc801f 0x38e32d861d0e1a 0x1ae42b182830d2d) (w 0x144413a81930a46 0x95c110865304ce 0x6c069832d099a 0x23240c2801901c6)) (q (w 0xb742f1862b0c9a 0x202c317863b0bae 0x27c1c580b7001e 0x111419783f307de) (w 0xcfc1cc833905f2 0xa4107809301be 0x1fcc0d48704801f 0x64c13e826481bf))) (q (q (w 0x180406986a70032 0x18bc2f1809f016e 0xa404986ed0df6 0x1c0c14683ae81c7) (w 0x108432e84b30656 0x3a637e86ff01be 0x98c13a839b061d 0x37c07480fb842e)) (q (w 0x12cc37b86fd016e 0x3c376862f0bc6 0x84206fc0930dfe 0x3a637680b701f6) (w 0xcbc05c80d10031 0x1fcc38283a109d6 0xe2c06f852301d2 0x1bd437b86fd07e6)))) (q (q (q (w 0x1854210863f0966 0x24c31785e30bca 0x8f437f80e3001e 0x159438140d18052) (w 0x9941eb84cd04ea 0xecc00c819313f2 0x27c05b86ff01a2 0x18bc2f186fd07de)) (q (w 0x1bb437d863b0c56 0x346014800f0126 0x15c023838906dd 0x1152023c13109c6) (w 0x51c09f838d03e2 0x11e16e80470202 0x17a41b684cf13ad 0x1d9412b876d0d02))) (q (q (w 0xb740f887630ed2 0x18ac02380fd027e 0x179431d85b50c2a 0x3441c580b70032) (w 0xbdc04f83b3060a 0xfcc16583c3078e 0x24c014800f07de 0x18ec110872a808f)) (q (w 0x196c30e870d095a 0x15c069865e80af 0xa4049838b05ba 0xf2023c09f008e) (w 0x11c3328029013e 0xfbc16583c70786 0xf6014800f07e6 0xcec026866305f1)))))) (q (q (q (q (q (w 0x11e40580750172 0x27c00180db0c6a 0xf411e83f30126 0x2fc1f3404d8052) (w 0xa402680d1013e 0x22c00d817a80af 0xdbc1a0835506a2 0x13400783f3013e)) (q (w 0xf411e80571016 0x841ba400f8052 0x2172007c09f001e 0xfbc00784a7115e) (w 0x27ec09a400f8052 0x14940cd402180c2 0x2a2014c23b0466 0x148c109403d8182))) (q (q (w 0xb8c4b082ae809b 0xfb42d94057856e 0xbac270801880c3 0x22c2049c75f05de) (w 0x18ac3bc82ef05d2 0x1dea04fc7350c76 0xac3a640938126 0x1bc2049c093013e)) (q (w 0x1782054c77702a6 0x2fe04982ed05de 0x18ec31586790ef9 0x1dfc3bc82ef05d2) (w 0x2dc20b84dc8183 0x62426682730abe 0x148c31584cb0faa 0x17bc31d860d042e)))) (q (q (q (w 0xba43bc85e5017e 0x2a404982ed05de 0x24e04f874d0182 0x239a04fc6710951) (w 0xe7405640a984a2 0x2fe0a58704815b 0x190a060c2890429 0x119c32040d18226)) (q (w 0x34422586ff0c86 0x17f4415809481b7 0x190c32487a908ce 0x191404c80d11416) (w 0x64c01e409581b6 0x20ac23c89a0807b 0x191c35e809986d6 0x23403f808a81a3))) (q (q (w 0x153203fc38302fa 0x23600480050222 0x3460f580d10c85 0x10da06dc0cf07ed) (w 0x24c11340df84a2 0x3a6049866881c7 0x16a2000c0930001 0x24c2fc40fb8126)) (q (w 0x46e04982f08203 0x17fa0a3c09310ad 0x24c2cf41518126 0x5f604985a282f7) (w 0x16aa0c2c0930689 0x24c0ca419b8126 0x69e049853e832b 0x1ca0d4c09306f1))))) (q (q (q (q (w 0x24c05340738126 0x28604980a0814f 0x102047c093011d 0x24c0d240418126) (w 0xd3c13c862e8127 0x19a0d2c7590032 0x15422641b3822e 0xdba02ac635067e)) (q (w 0x1d920dcc5b30fb2 0xc743d786d7073e 0x73e19f844e838b 0x18404d886d01fd) (w 0x2e4041864307c2 0xf0c4bb8469038a 0x6419f800308a2 0x19b431785b7039e))) (q (q (w 0xcfc22680550842 0xcfc2d7844c8107 0x634236803481ff 0x73c00780ff0106) (w 0x2e418183b4806b 0xcfc004803505ea 0x15d4241403580aa 0x202c22681b9130e)) (q (w 0xc185831f05e6 0x113c12080b90546 0x20e19f8055006a 0x1194238806902c5) (w 0x2e4185831f0106 0x113400782410372 0x15401a82a3089e 0xe19f80090006)))) (q (q (q (w 0x6cc001807500a9 0xd611182668007 0x1563d781530e09 0x53c365809f0d45) (w 0x2fc361841904d6 0x4b417b82f30e0a 0x263c3d740838e0a 0x1f9c382826b02a6)) (q (w 0x20e04180bf0d86 0x1c14041814f0d45 0x77c1b1886a8107 0x8c42858262813f) (w 0x6d43b740b984fe 0xaa431f865d057e 0x10c15040bf8842 0x7541374043853e))) (q (q (w 0xb6c09c40ff8586 0xa4c07a412d80c6 0x194c171829e82c7 0x18ec31785b10b6e) (w 0x11442c3418d8442 0x10602083ce8367 0x6d6069802f04a9 0x1b920d1c4870345)) (q (w 0x4b400641b983ae 0x5641fb412d8156 0x2dc132406980d2 0x192a04fc193013e) (w 0x57a0acc41d01a6 0xc1c44841c589de 0x19403182f9000e 0x960128086800f))))))) (q (q (q (q (q (q (w 0x18d425481730d95 0xc4012417382fe 0x197c0af84a90d96 0x4ac0ac402582e6) (w 0x1a018c4a90d96 0x6d407c80f30162 0x34c0188635005e 0x1a2003c025040a)) (q (w 0x8b405a80d3005e 0x21a003c005000e 0x1f9c032802f00ee 0x1c20c86350376) (w 0x960e2822c800f 0x128a003c0070cbe 0x18d405a84190d96 0xc6003832502be))) (q (q (w 0xbc32f88eb0ce1 0x1c00f801b0062 0x7e0ee86fe8037 0x3cc00380b110b9) (w 0x6c012841901a6 0x94069841900d2 0x202a002c01b000a 0x34c079802f8162)) (q (w 0x18d40dd865f0036 0x202a00dc007000a 0x197c31a801b0826 0x1122002c007000a) (w 0x822003c3a50226 0x6ec00280070796 0x6e0018208800f 0x1f9c28a4031800a)))) (q (q (q (w 0x1a606780ab12ee 0x197c003846f0062 0x20a003c6350376 0x6ec1d2811301ba) (w 0x79200dc0050036 0x1742718135015e 0x21418c889d0063 0x1f9c17c8039010e)) (q (w 0x174029833d08d6 0x15a431a81bb0cbe 0x1a6237806880ef 0x1a4099824f024d) (w 0x82405583a5086e 0x6ec32f800500ee 0x822034c5690c6a 0x6c03481170226))) (q (q (w 0x1e00281bb000e 0x61c00dc41901ed 0x1a600286010296 0x219200dc01b000d) (w 0x17409880b3078e 0x1a408b801b02be 0x2d200dc00708ce 0x6c034c22d0cae)) (q (w 0x106406d401b800e 0x25ea03bc3a5045a 0x6c1d2807708ce 0x23b41b54007800e) (w 0x3cc01b82528037 0x9ac382407781ea 0x2ce12686ce8107 0x34e16d82d90015))))) (q (q (q (q (w 0x16141ea800f00ed 0x13a42918055126e 0x102c13689bd034e 0x48431f865d092a) (w 0x55418784cf0842 0x197c058863506ce 0x54c37386f90376 0x17a203bc2911416)) (q (w 0x15415f84850a46 0x50400280771336 0x30611e80c080ef 0xe4414b80d502c5) (w 0xafc10582170182 0x6ec058899b00aa 0x197c2eb8833021a 0x30401d80188183))) (q (q (w 0x202c3f380770dee 0xaf40a0837d0702 0xdc4003865f0c6a 0x57c04c80b480ef) (w 0xfd203bc0770706 0x1b2c46d8303001e 0x18d405a84190952 0x5140dc40c182be)) (q (w 0x3de03b84a681b7 0xb7204ec09d116d 0x9d4068809d013e 0xdd406780ab01ea) (w 0x18bc2f181bb000a 0xa441b3863b0c56 0x9441fb409f8032 0x9d40c98329022f)))) (q (q (q (w 0x2ac04e80f505ba 0x27600c8005019e 0x56c45b82a50ded 0x7ec1bd829701aa) (w 0x82402e808b023e 0x178c00c809f013a 0x175c31788330bb2 0x6ec03b80c1000a)) (q (w 0xd9c0038141057a 0x3ba04ec0f70522 0x27e41eb82970312 0x1fa413a85230426) (w 0x197431584cf03be 0x47c259801901a2 0xff414884210c76 0x27e04e841906ce))) (q (q (w 0x24dc30a80d7113d 0x4c42f285ef08a2 0x2ac12880a3095a 0x1840238209023e) (w 0xbe4032809f0716 0x6ec15e81410522 0x27420c8413083a 0x1dc0608007000a)) (q (w 0x1840a1865e80c3 0x342030c0770182 0x24dc02a85e9098a 0x197c2ba811f0072) (w 0x27622886350376 0x27410480cf022d 0x2f432f841f000a 0xc4c49b809a813b)))))) (q (q (q (q (q (w 0x2f432f841f0376 0x28c4f3409b813a 0x2ac43b83f705f2 0xbec295409d819e) (w 0x27e1fb83f90766 0x12412d80d303c9 0x27c07580e70b86 0xdc256863b0c56)) (q (w 0x1742ba808b023e 0xc4c04e820906ea 0xa4431a81bb000a 0x2f404d865f083e) (w 0x126003807700c2 0x7a4058807d05f1 0xc40058139100a 0x22c01b803903ca))) (q (q (w 0x8241ba805d0aea 0xc631a81bb0cbe 0xc406780a90139 0x26c02481ed0322) (w 0x18d40dd8007000a 0x1dc05e865f083e 0x2ac06f400780c2 0x14104821d0222)) (q (w 0xc60dd865f000e 0x24002837500b5 0xc402e8007022a 0x4ba01cc6350376) (w 0x1482024c0af059e 0x21c017c1af005e 0x1440058037110a 0x18d402e8049039a)))) (q (q (q (w 0x197c0dd8031022a 0xbc042405b800e 0x11a017c037010e 0x4bc01080b11002) (w 0x14c017800b05a6 0x174024805b0072 0x197c0038031022a 0x277a010c6350376)) (q (w 0xb4c1cb8209022a 0x197c003800500c6 0x1a017c6350376 0x48c08f40318562) (w 0x107c1b381eb0073 0x15415b865f0042 0x11e0dd800705ae 0x45400483b10041))) (q (q (w 0x2612004c0070376 0x2c004802181aa 0x11c32f8635005e 0x6ec08a80490062) (w 0xa42004c0070cbe 0x8416e853b0326 0x8631a865f0642 0xb7c16b848100a9)) (q (w 0x2c401082f906ae 0x6bc1b8852103d6 0x6408f808703f6 0x240de8051110a) (w 0x454024800b006e 0x18d40dd865f000e 0x6bc29e4009805e 0x4c400680370772))))) (q (q (q (q (w 0x44406780ab0092 0x1c00280090412 0xbc31a81bb0cbe 0x3411780ac8013) (w 0x2ac28a803705f2 0x1f9c0ff8111019e 0x2402e80650412 0x197c0dd8635005e)) (q (w 0x8ea002c007000a 0x3940124007812e 0xb240c34009800a 0x141c180050012) (w 0x106447e801a8017 0x240c3800b016a 0x53c1874005800a 0x172c180400991c6))) (q (q (w 0x5c18b400b828e 0x20fc3cf400d802a 0x8623886d68037 0x16c430580b907b1) (w 0xc7414340258fc6 0xc63f28792805f 0x6e30580250035 0xff409d81b30951)) (q (w 0x17943068599071e 0xafc1f440258726 0x29a023c0550ca2 0x44c4b44051814a) (w 0x14e1238235019a 0x16e0fc80d903ed 0x47c030c2bf0791 0x1952031c01900aa)))) (q (q (q (w 0xffc005406588f6 0x152409f8311002e 0xd1c31785c5071e 0xe4c2f2861507be) (w 0x12ec138400b8b0e 0xffc0d440178972 0xda432d40778806 0x246c03f827500ea)) (q (w 0x1742032c0650d76 0x69c02a407581f6 0x11444bb8471061a 0x21542f3407d8376) (w 0x1415e869305ba 0x5a40f98724810b 0x14e0298208810f 0x22e04c865502bd))) (q (q (w 0x1a62010c4650041 0x25e3d286b90c42 0x26e25e84bb050d 0x5ec00680c7027d) (w 0x664112845f0c2e 0x198447b844303c2 0x19342df83470f4e 0x18ec2c385b50c2a)) (q (w 0x1d9414881450bca 0xe4c0a9871706ce 0x50401880050d26 0x1cf4495400d82a6) (w 0x5140d686db013b 0x100c1ff80a0813f 0x7dc26181e08143 0xe0c10389fd004a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c3b680190c42 0x1434986910d5e 0x9609e814b029e 0x10cc09284f100ed) (w 0x1de15f8525050e 0x1e6c31084cf13fa 0x94086811d0d6a 0x53c34987eb12ce)) (q (w 0x18fc00681530296 0x1764210866d0cba 0x18ec32680590c5e 0x2641914025800a) (w 0x268435740a387f6 0x26840458148814f 0x14349858708a2 0x133c03b87a08153))) (q (q (w 0x47435a879b0c42 0x28c04f80a90ec6 0x19b43268059004a 0x108431d863f0cba) (w 0x52c0a780050d26 0x252a006c00d02a6 0x189401f817b095e 0x3a41ed813f028e)) (q (w 0x922012c3dd0806 0x18642e681010806 0x46c30d407788be 0xd2c136409f88be) (w 0x1dc056c4ed0153 0x18fc1ef8387076e 0x179430a84210cba 0x181c00a886a80ef)))) (q (q (q (w 0xf7420183db027e 0x5402687e8802b 0x563d187170716 0x13620183ff013d) (w 0xdfc1df82fd013d 0x541b6804d0fd2 0x1e9c03b83310666 0x1e8c0a286930966)) (q (w 0x16d4210865d02a6 0x18ec31585e50c1a 0xa441b384cf000a 0x15ac172870e802b) (w 0x1042026c7e903be 0x13420180250352 0xe1c1db839508b2 0x53c002869307be))) (q (q (w 0x108432e863f02a6 0x18ac2f286150b6a 0x47a012c4cf0c76 0x104419b407787d2) (w 0x115c02684030352 0x94022807708b2 0x133c00a82bf01da 0x108431f865d0f52)) (q (w 0x340a780050d26 0xd9c3b282910282 0x54c01887a30e2e 0xa142978006802b) (w 0xb942b58270800f 0x100c26b8121046e 0x116422b80070126 0xafc105821706b2))))) (q (q (q (q (w 0x18fc32e866d0b6e 0x18bc3df87b90be2 0x1e5c04b87eb0842 0x1da43de87b10e3a) (w 0x52c0a780050d26 0x52012c00d02a6 0xa140ca40318146 0x1c640fb80bf09e6)) (q (w 0x133c4fe8019040e 0x1a44357876d0c42 0x43408581070ece 0x540a5814f027a) (w 0x1764210863f004a 0x1dc2022c0310c5e 0x1de34886af0c42 0xdc40ef82e50515))) (q (q (w 0x11ec0ed84a507fa 0x165c04d40a3899e 0xb72057c4bd0976 0x324103881b00ca) (w 0x1fc035813f0032 0x28c35186c300f6 0x53c34980d100ee 0x18fc2f880670296)) (q (w 0x17642f285b50842 0xc402280050c5e 0x1960068015004a 0x29c23a84b30555) (w 0x100c160816c80ef 0x69c07f800705fa 0x1dc15f896d0416 0x17c41b6838b072a)))) (q (q (q (w 0x16dc210866d0cba 0x133c3eb85690c5e 0x49203bc63b0c56 0x100c0d4826d0ad6) (w 0x1dc22c8457009a 0x54c0a5814f0d26 0x14210865d0c7e 0x19406880af099e)) (q (w 0x340338031008a 0x197431f8025002a 0x652006c4210cda 0x81c38c81f709e6) (w 0x4f408481050032 0x1e5431785d90c7e 0x19b43b182bf000e 0x1e8421085f10cba))) (q (q (w 0xc60a586b50c42 0x4fc31980b7116d 0x85c03d807f00d6 0x1e8415f8031069a) (w 0x47435a879b0c42 0x16d400687630f3e 0x19c0a580050bca 0x822006c025002a)) (q (w 0x6dc40582f90066 0x3cc07c802d0156 0xdc001800f07fa 0xe2c479833907b2) (w 0x3744f689e3089a 0x183400286930042 0x18d40dd865f0bca 0x152007c13b01fa)))))) (q (q (q (q (q (w 0x2b40a840158072 0x66c20183ff1046 0xe2c00883d90f4e 0x5418a844b0412) (w 0xc3d4807d099e 0x4ec0078055057e 0x18fc0a2869301fa 0x179430684210cda)) (q (w 0x6ec1b38291000a 0x3e0a987a30e2e 0x27b4078828f0259 0x44c055888d019a) (w 0x6ec32f80230412 0x25d200ac0030c6a 0x133c07683610576 0x87c03987a9007e))) (q (q (w 0x4fc24381970432 0x3240a688f504c6 0x54042875310aa 0x53c34980550042) (w 0x16d4210865d028a 0x1431d85b10bca 0x1e8c38b83670522 0x340a98765001e)) (q (w 0x542b48062802b 0x340a98765001e 0x1a404e81ac801f 0x1a4233808a802b) (w 0x1efa006c00d001e 0x1184396400f881e 0x860b5816f0e42 0x1d943d7818f0fa5)))) (q (q (q (w 0xb61978384804b 0xdb2018c0810081 0x114c07083310c0e 0x108431f84eb122e) (w 0x38a019c5e50c2a 0x88c10d803105fe 0x95c13383d309a6 0x1da438587670326)) (q (w 0x18ac2d8876b0e96 0x5f42dd40318c76 0x8e409b403780e2 0x1434940398656) (w 0x61405480928083 0x8340d383af000e 0x21ec42985f10cba 0x108415483ff0806))) (q (q (w 0x133c0ef84470bae 0xafc37d86f90dce 0x12f425b850e800f 0x72c0488074808b) (w 0xfc009816b03a6 0x203c194826104ca 0x14d2026c193091e 0xaec19482b90316)) (q (w 0x1343b4871d0442 0x70a031c2070386 0x5ea026c207009a 0x123c13482670026) (w 0x6fc29a85a70326 0x9dc021829f02d6 0x81c03182e304f6 0x4e11080450082))))) (q (q (q (q (w 0x1a42031c09902bd 0x1bbc059814f02c2 0x32c021817a80cb 0x1c6100826704d2) (w 0x32c08780010b81 0xf941a68043018a 0x12c2000c62f0b6e 0x17cc2f185b703de)) (q (w 0x81c1384043857e 0x53c0b0869a80e7 0xca203ac6fd0c1e 0x147c0c9837b05c2) (w 0x9142f740778442 0x7cc1f180e30a26 0x22c426980cb018a 0x1dac3b680310326))) (q (q (w 0x1d9c3b4835304ae 0x18ac31785d904ba 0xc600c863b0c9a 0x1edc009827f0099) (w 0x176421085f10f82 0x193431785b70bc6 0xc42b480190c76 0x11fc0c640138082)) (q (w 0xc400981c700ee 0x178c2ec825d0082 0x1eca009c0190c5e 0x16c17d832f06e2) (w 0x64c45889150cce 0xd4c3b5876d0ee2 0x1764210863f0ed2 0x232431d862b0c5e)))) (q (q (q (w 0xc600980190bae 0x8840e38077001d 0x64c0388040801f 0x1f143db8043057e) (w 0x884022800f0e42 0x193400c80130062 0x18ec2ec85e30b6e 0x194006400f8c5e)) (q (w 0x1a8a009c2bd0dde 0x1c14041814f02c2 0x10e0b580868063 0x97419589cd0071) (w 0x7441ad4039801e 0x11615b8569059a 0x22202dc373011d 0x1bdc37d8367061e))) (q (q (w 0x1bfc006825d0082 0x12cc01c4065801a 0x864000403980ca 0x114c24082e5014a) (w 0x8427583e9092e 0xafc04d815d02a6 0x282c02084210cda 0x1bda000c11f00aa)) (q (w 0x14413b821912a2 0x1e8c3d4831d0f5e 0x18bc2f180010e2e 0x1942a58041023e) (w 0x600780130072 0x3e033847b0115 0x1c38240218002 0x3418787030dfe))))))) (q (q (q (q (q (q (w 0x84020801304ba 0xc412f8074800f 0x840008013040e 0x1e6a018c0070032) (w 0x55c08186bd0cae 0x97c46a81610dbe 0x1c01887cb0f82 0x64010862f0b6e)) (q (w 0x203a000c0130002 0x1bda003c1c103fa 0xb72009c02302b6 0x437640218002) (w 0x21041164001801a 0x133c1d580a30063 0x1c0c37d82070026 0x4210863f0dfe))) (q (q (w 0x1582000c00d0032 0xc244cd400d833e 0x8d4123819c8027 0x5dc0ba82108073) (w 0x8ac00e80030072 0x7cc0c4894e8073 0x8432f82930306 0x176415e811f038e)) (q (w 0x406880190c5e 0x204505802480a3 0xaf408f81c7095a 0x15400c85d71192) (w 0x5040868060804b 0x144012829080c3 0xe400983a6804b 0xc1d182088027)))) (q (q (q (w 0x12cc009805500c2 0xe608f8005003a 0x14632f800300a5 0x6415e80250071) (w 0x17c0cf80210002 0x11a01cc0010042 0x1bfc00284b30026 0x740dd80510dfa)) (q (w 0x1bbc0008021004a 0x6000800d0072 0x2043e740138536 0x229414a401d8f7a) (w 0x1d5c3e187c503b2 0xed2010c4210cba 0x9604a87b9005a 0x2016c0810e09))) (q (q (w 0x464000403985a2 0x1461588000808f 0x2029c2b30001 0xad4000405f85ae) (w 0x196153800080c3 0x2038c8790001 0x27bc000407786be 0x1f6264800080f7)) (q (w 0x2041c5510001 0xac00040858bea 0x12e02580008057 0x2043c3b10001) (w 0x1c1c0004027804e 0x15e02b80008113 0x2045c9d90001 0x20bc000408d811a))))) (q (q (q (q (w 0x602480008123 0x1d72009c0130089 0x1bf2022c7550102 0x1d62016c6fb005a) (w 0x1bfa022c757008a 0x15c091402d805a 0x14012802d003a 0x6f4028401d8082)) (q (w 0xc604880308093 0x1c0c3de806d0d41 0x1f1444789f880a3 0x6ea02bc75d0f7e) (w 0xc6032805f0062 0x1bfc1a7832711e9 0xd0c0f1834880cb 0x4f400540318062))) (q (q (w 0x1a5c44586fb08fe 0x81c0f981f5101e 0xb74020858b108e 0x175c450800500b2) (w 0x7402b400b8032 0x18b40108045004a 0x1431d85b10b16 0xc9c0d2401d8032)) (q (w 0x104064801d0016 0xc40de8045005a 0x2431088548017 0x52c04b804d0cee) (w 0xb7400c814f02a6 0x1c0c146804c8013 0x211c2d880090df6 0x10842c5863b0be2)))) (q (q (q (w 0x182004c2dd0032 0x1f7200ec0dd079a 0x25c1fe89f91076 0x53c0a9814b0036) (w 0x6e02080190192 0x6c37d82ad0e05 0x18b42d880650012 0xb7400e858b0c76)) (q (w 0x2e00580190082 0x14200dc30f03b9 0x1c3c035832300fe 0x23a00ec019091e) (w 0x21b4101879708b2 0x743de801504fe 0x81c00b85d710a6 0x6427580730fba))) (q (q (w 0x15c0a984210c7e 0x6c0a281b90042 0x10416e80650086 0x1974423862d0b62) (w 0x2c210858b0c76 0x17540fb400b8032 0x81c48a82fb06e2 0x64c43783170cce)) (q (w 0x98200ac6fd0e0a 0x7ca00dc21b04ee 0x162c42380d10092 0xa440c981bb00be) (w 0x1b6a00ec2dd0176 0x64c140848702c2 0x1d408f40218032 0x9ec111806f01c6)))))) (q (q (q (q (q (w 0x6c0f9826703ee 0x53c00b802111ea 0x3241038153028a 0x18fc16e80410032) (w 0x16c42c588470842 0x5437d40178c76 0x18fc423801d002e 0x175c210858b1192)) (q (w 0x2c06882dd0032 0x560de80888017 0xd200dc1930a75 0x5400d401d8186) (w 0x8617288f4802b 0xa440d686211255 0xb1c04340258df6 0x5c03c80770002))) (q (q (w 0x6b43dc81451256 0x600586fb0f7e 0x64005801505b9 0x8402040158002) (w 0x12fc31d85b105ba 0xb740008193002a 0x7407d40018032 0x134c0bc82ff0e06)) (q (w 0x7241eb80430972 0x7cc4fc8007062e 0x150c0c980650012 0x16c40008039004a) (w 0x162c31d88470c5a 0x2c11f804105ba 0x22c04240018032 0xa4c02540038006)))) (q (q (q (w 0x40118002800f 0x2603481bb008e 0x11c00080270005 0x23a001c0050012) (w 0x3c06d400985c6 0x80c004400b801a 0x13ac43681230696 0x1e7c3cc82070cce)) (q (w 0x19b431f879b0f42 0x18bc2ec80430842 0x1431d864d00b2 0xeec1a3809e8013) (w 0xcd42df8311092a 0x3242e980fd071e 0x185430682dd0002 0x18ec32680590bca))) (q (q (w 0x1041c980050006 0xdd402e867c802b 0x7aa00ec1ab123e 0x740b84017802e) (w 0x8c149800700e2 0x197c0dd8635002e 0x1f40c081b0802f 0xdd403d837100ba)) (q (w 0x2340ad803b0412 0x642b480150046 0x4a400181410c6a 0x5600b83670376) (w 0x149400ec0a10865 0x133c00a80550052 0xa440f5801706ce 0x1084336865d0c7e))))) (q (q (q (q (w 0x1431d864d00b2 0x10431785d90086 0x6200ac0190006 0x114432a40098012) (w 0x18341b583fd0916 0x18c02085e50c2a 0x3c006800b0012 0x20fa001c003002a)) (q (w 0xcd401b8495018a 0x20c01f86f50022 0x123c00d80fd008e 0x6ec37382dd0002) (w 0x183410386f702ca 0x6437f85e50c2a 0x600186fb0082 0x6ac48f83750e3d))) (q (q (w 0x18d4149800700e2 0x554011865f0376 0xc37b80010046 0x7c00e87028003) (w 0x3c0068705113e 0x18fc32e866d0df6 0x1b9c02086ff0842 0x600080030df2)) (q (w 0x24ac0c981a111e9 0x19dc16e80410032 0x4015865f009e 0x24ac0d0803c8007) (w 0x13c19180030d4e 0x64020865f05ba 0xd72001c0010056 0xe9a003c05f08e2)))) (q (q (q (w 0x1c02f831b0966 0x260028001000f 0xb8c1088523005d 0x121c0d188f5042e) (w 0x108433680c90966 0x2431d85b100aa 0x64000806702a6 0x1a004c04105ba)) (q (w 0x160008067000a 0xadc171899500a5 0x7cc24b81bd07d2 0x64210863f0cce) (w 0xa440c986ff000f 0x1bdc08f8067008e 0x211c31d85b100aa 0xb7400480050b16))) (q (q (w 0x44019400b8032 0x7cc07e80830392 0x18ec2d8811f000e 0x64c020858b108e) (w 0x50414886ff0032 0x1bdc00280550016 0xb7400486e70df2 0x9fc24388f4800b)) (q (w 0x16c4002836702a6 0x10416e80190c76 0x13641258012800f 0x19c09481eb0386) (w 0x10842f886f90dce 0xc3c09082d50a46 0x1c37b84010032 0x26020800506ce)))))))) (q (q (w 0x81c33384d900b5 0x1be437381eb02ce 0x10437b84010242 0x15408f84210c7e) (w 0xd9c003830f0012 0x40158019000a 0xc04c80668003 0x2)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h32 h55 h59 h61 h79 h95 h96 h97 h103 h114 h119 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2563482 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1187 32),Z2229,Z3642⟩,⟨Z395,Z1403,Z2377,Z3885⟩,⟨Z622,(R Z1769 u39 39),(R Z2881 u55 55),(R Z3978 u79 79)⟩,⟨(R u82 Z906 82),(R u103 Z2044 103),(R (R Z3226 u125 125) u128 128),Z4114⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2261,Z3763⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),(R (R Z2483 u80 80) u111 111),Z3916⟩,⟨(R Z666 u79 79),(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),(R Z4007 u117 117)⟩,⟨(R u18 Z981 18),Z2097,Z3318,Z4132⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),Z2309,Z3828⟩,⟨Z522,Z1507,Z2604,Z3938⟩,⟨(R u16 Z778 16),(R (R Z1903 u97 97) u117 117),Z3003,(R (R Z4029 u87 87) u117 117)⟩,⟨Z1027,(R u98 Z2145 98),Z3446,(R (R Z4158 u117 117) u120 120)⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u59 59),Z2356,Z3860⟩,⟨(R Z563 u79 79),(R u32 Z1617 32),Z2710,Z3958⟩,⟨(R u16 Z795 16),Z1955,(R (R Z3119 u123 123) u128 128),Z4054⟩,⟨(R u82 Z1108 82),Z2181,Z3575,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1192,Z2239,Z3697⟩,⟨Z402,(R u32 Z1413 32),(R u63 Z2392 63),(R Z3897 u79 79)⟩,⟨Z632,(R u103 Z1790 103),Z2921,Z3984⟩,⟨Z917,(R Z2063 u120 120),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1262,Z2267,Z3786⟩,⟨Z472,Z1479,(R (R Z2487 u80 80) u128 128),Z3921⟩,⟨Z671,(R u98 Z1840 98),Z2969,Z4012⟩,⟨(R u82 Z998 82),Z2109,Z3325,(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),(R Z2324 u111 111),Z3833⟩,⟨Z531,(R u32 Z1515 32),(R (R Z2619 u55 55) u59 59),Z3942⟩,⟨(R u16 Z782 16),(R u34 Z1911 34),(R Z3017 u114 114),(R Z4033 u87 87)⟩,⟨Z1039,(R u98 Z2154 98),Z3491,(R Z4163 u120 120)⟩⟩,⟨⟨(R Z298 u66 66),Z1370,Z2361,Z3866⟩,⟨Z595,(R u34 (R u1 Z1663 1) 34),Z2753,(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u119 (R u103 Z1996 103) 119),Z3177,(R Z4059 u115 115)⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),Z3594,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1230 u87 87) u96 96) u120 120),Z2252,Z3735⟩,⟨(R u1 Z420 1),Z1429,Z2435,Z3902⟩,⟨Z650,(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨Z934,Z2074,(R u63 (R u32 Z3268 32) 63),Z4123⟩⟩,⟨⟨Z174,Z1273,Z2276,Z3803⟩,⟨Z498,(R (R Z1497 u95 95) u125 125),Z2513,Z3926⟩,⟨(R Z719 u80 80),Z1860,Z2989,(R Z4017 u87 87)⟩,⟨(R u82 Z1008 82),(R Z2115 u97 97),Z3333,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),Z2329,Z3840⟩,⟨Z546,Z1533,Z2653,Z3947⟩,⟨(R u16 Z786 16),(R u98 Z1932 98),Z3087,Z4040⟩,⟨Z1076,(R u98 Z2161 98),Z3524,Z1076⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z1392 u95 95) u123 123),Z2365,Z3875⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),Z2767,(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R Z3198 u61 61),Z4064⟩,⟨Z1141,Z2205,Z3614,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,Z2256,Z3745⟩,⟨(R u65 Z441 65),(R Z1446 u96 96),(R u16 Z2453 16),(R Z3912 u115 115)⟩,⟨Z654,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4000⟩,⟨Z951,Z2091,(R u63 Z3272 63),(R Z4128 u117 117)⟩⟩,⟨⟨Z185,Z1282,(R Z2299 u61 61),Z3813⟩,⟨Z513,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),(R Z3934 u115 115)⟩,⟨(R Z723 u80 80),(R u103 Z1880 103),Z2994,(R Z4024 u87 87)⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),Z3341,(R (R Z4154 u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1331 82),Z2337,Z3849⟩,⟨Z558,Z1545,Z2665,Z3953⟩,⟨(R u16 Z790 16),(R u98 Z1943 98),(R Z3094 u59 59),(R Z4046 u120 120)⟩,⟨(R u18 Z1089 18),Z2171,Z3543,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1397,Z2370,Z3881⟩,⟨(R Z616 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2802 u114 114) u117 117) u120 120),(R Z3973 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2033 u39 39),Z3220,(R Z4091 u115 115)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3635,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1189,Z2231,Z3661⟩,⟨Z398,Z1404,Z2381,Z3886⟩,⟨Z628,(R u103 Z1777 103),(R Z2883 u55 55),(R Z3979 u79 79)⟩,⟨(R u82 Z907 82),(R u103 Z2046 103),(R (R Z3227 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R u65 Z126 65),Z1251,Z2262,Z3765⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3917⟩,⟨(R Z667 u79 79),(R u98 Z1837 98),Z2965,(R Z4008 u117 117)⟩,⟨(R u18 Z983 18),Z2102,Z3319,Z4133⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1293 18),Z2311,Z3829⟩,⟨Z524,Z1509,Z2610,Z3939⟩,⟨(R u16 Z779 16),Z1905,Z3004,(R (R Z4030 u87 87) u120 120)⟩,⟨Z1032,(R u98 Z2148 98),Z3465,(R Z4160 u117 117)⟩⟩,⟨⟨Z287,(R (R Z1364 u31 31) u59 59),Z2357,Z3861⟩,⟨(R Z564 u79 79),(R u32 (R u16 Z1618 16) 32),(R (R Z2721 u55 55) u61 61),Z3959⟩,⟨(R u32 (R u16 Z796 16) 32),(R u103 Z1985 103),(R (R Z3120 u123 123) u128 128),Z4055⟩,⟨(R u82 Z1109 82),Z2185,Z3579,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1197 32),Z2240,Z3719⟩,⟨(R Z403 u80 80),Z1423,(R u63 Z2394 63),Z3899⟩,⟨Z633,(R (R Z1796 u97 97) u115 115),Z2922,Z3985⟩,⟨Z922,Z2064,(R u63 Z3265 63),(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,Z2268,Z3787⟩,⟨Z486,Z1490,Z2488,(R Z3922 u87 87)⟩,⟨Z715,(R u98 Z1841 98),Z2971,Z4014⟩,⟨(R u82 Z999 82),(R Z2111 u97 97),Z3327,Z4138⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3835⟩,⟨Z532,(R u32 Z1516 32),(R (R Z2620 u55 55) u59 59),(R Z3943 u87 87)⟩,⟨(R u32 (R u16 Z783 16) 32),(R u34 Z1916 34),Z3071,Z4034⟩,⟨Z1048,(R u98 Z2157 98),Z3493,(R Z4164 u120 120)⟩⟩,⟨⟨Z300,Z1381,Z2362,Z3868⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),Z2755,(R (R Z3963 u79 79) u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u119 (R u103 Z2000 103) 119),Z3194,(R Z4060 u117 117)⟩,⟨(R u82 Z1119 82),(R Z2196 u59 59),Z3596,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1232 u87 87) u96 96) u120 120),Z2253,Z3737⟩,⟨(R u1 Z426 1),Z1430,Z2440,Z3907⟩,⟨Z651,(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨Z935,Z2076,(R u63 Z3269 63),Z4124⟩⟩,⟨⟨Z175,Z1274,Z2278,Z3805⟩,⟨(R Z509 u66 66),(R Z1498 u125 125),(R (R (R (R Z2537 u97 97) u114 114) u115 115) u117 117),Z3929⟩,⟨(R Z720 u80 80),Z1872,Z2990,(R Z4018 u87 87)⟩,⟨(R u82 Z1009 82),(R Z2116 u97 97),Z3335,(R Z4145 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),Z2332,Z3841⟩,⟨Z547,Z1534,Z2654,Z3950⟩,⟨(R u32 (R u16 Z787 16) 32),(R u98 Z1936 98),Z3091,Z4041⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3536,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z1393 u95 95) u123 123),Z2367,Z3876⟩,⟨(R Z613 u80 80),(R u98 Z1735 98),Z2768,(R Z3970 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2025,(R Z3199 u61 61),Z4081⟩,⟨(R (R Z1151 u31 31) u55 55),Z2211,Z3619,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1239,Z2257,Z3746⟩,⟨(R u65 Z443 65),Z1447,Z2456,(R Z3913 u117 117)⟩,⟨Z663,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z4003⟩,⟨(R (R Z966 u87 87) u115 115),Z2093,(R u63 (R u32 Z3273 32) 63),(R Z4129 u120 120)⟩⟩,⟨⟨(R Z189 u66 66),Z1285,(R Z2300 u61 61),Z3817⟩,⟨Z516,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),(R Z3935 u117 117)⟩,⟨(R u16 Z725 16),(R u103 Z1882 103),Z2995,(R Z4025 u87 87)⟩,⟨Z1021,(R u34 Z2128 34),Z3384,(R Z4155 u115 115)⟩⟩,⟨⟨Z244,(R u82 Z1332 82),Z2341,Z3854⟩,⟨(R Z559 u79 79),Z1546,Z2693,(R Z3955 u115 115)⟩,⟨(R u32 (R u16 Z791 16) 32),(R u98 Z1948 98),(R Z3096 u59 59),Z4048⟩,⟨(R u18 Z1094 18),Z2172,Z3553,(R u18 Z1094 18)⟩⟩,⟨⟨Z353,(R u32 Z1399 32),Z2371,Z3882⟩,⟨(R Z617 u80 80),Z1746,Z2871,(R (R Z3975 u79 79) u115 115)⟩,⟨(R u82 Z901 82),(R u103 Z2039 103),Z3222,(R Z4093 u117 117)⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3637,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1190 32),Z2233,Z3665⟩,⟨(R Z400 u80 80),(R u32 Z1407 32),(R u63 Z2385 63),Z3895⟩,⟨Z630,(R u103 Z1779 103),(R Z2884 u55 55),(R Z3980 u79 79)⟩,⟨(R u82 Z910 82),Z2052,(R Z3228 u125 125),Z4116⟩⟩,⟨⟨(R u65 Z127 65),Z1254,Z2265,Z3773⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3918⟩,⟨(R Z668 u79 79),(R u98 Z1838 98),Z2966,(R Z4009 u120 120)⟩,⟨(R u18 Z985 18),Z2103,Z3321,(R Z4135 u115 115)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1297 18),Z2320,Z3830⟩,⟨Z528,Z1510,(R (R Z2615 u55 55) u59 59),(R Z3940 u79 79)⟩,⟨(R u32 (R u16 Z780 16) 32),(R u34 Z1906 34),(R Z3015 u114 114),(R Z4031 u87 87)⟩,⟨Z1037,(R u98 Z2151 98),Z3467,(R Z4161 u117 117)⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),Z2358,Z3862⟩,⟨Z565,(R u32 (R u16 Z1623 16) 32),(R (R Z2722 u55 55) u61 61),Z3960⟩,⟨(R u32 (R u16 Z797 16) 32),(R u119 (R u103 Z1987 103) 119),(R Z3121 u123 123),Z4056⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3589,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1200 32),Z2242,Z3722⟩,⟨(R Z404 u80 80),Z1424,(R u63 Z2398 63),(R Z3900 u87 87)⟩,⟨Z634,Z1799,(R (R Z2933 u59 59) u61 61),Z3986⟩,⟨Z924,Z2065,(R u63 Z3266 63),Z4121⟩⟩,⟨⟨Z139,Z1265,Z2269,Z3789⟩,⟨Z489,(R (R Z1495 u95 95) u125 125),Z2499,Z3923⟩,⟨Z716,Z1850,Z2977,Z4015⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3328,Z4139⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3837⟩,⟨Z541,Z1525,Z2647,Z3944⟩,⟨(R u16 Z784 16),(R u34 Z1917 34),Z3085,Z4036⟩,⟨Z1057,(R u98 Z2158 98),Z3495,Z4165⟩⟩,⟨⟨Z308,(R (R Z1389 u95 95) u123 123),Z2363,Z3873⟩,⟨Z606,(R u34 (R u1 Z1668 1) 34),Z2756,(R Z3964 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u119 (R u103 Z2003 103) 119),Z3195,(R Z4061 u120 120)⟩,⟨(R u82 Z1120 82),Z2198,Z3602,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1233 u87 87) u96 96) u120 120),Z2254,Z3739⟩,⟨Z429,Z1436,(R u16 Z2448 16),Z3908⟩,⟨Z652,(R u34 Z1810 34),Z2947,Z3998⟩,⟨Z936,Z2077,(R u63 Z3270 63),Z4125⟩⟩,⟨⟨Z176,Z1277,Z2281,Z3806⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R (R (R Z2538 u97 97) u114 114) u115 115),Z3930⟩,⟨(R Z721 u80 80),(R Z1874 u39 39),Z2991,(R Z4020 u87 87)⟩,⟨(R u82 Z1010 82),Z2117,Z3337,Z4147⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1328 82),Z2333,Z3845⟩,⟨Z548,Z1535,Z2656,Z3951⟩,⟨(R u16 Z788 16),(R u98 Z1938 98),(R Z3092 u59 59),(R Z4044 u115 115)⟩,⟨(R u18 Z1083 18),Z2166,Z3538,(R u18 Z1083 18)⟩⟩,⟨⟨(R u103 Z330 103),Z1394,Z2368,Z3877⟩,⟨(R Z614 u80 80),(R u98 Z1736 98),Z2779,(R Z3971 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,(R Z3200 u61 61),Z4083⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3620,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1245,Z2258,Z3756⟩,⟨(R u65 Z446 65),Z1464,Z2472,(R Z3914 u120 120)⟩,⟨Z664,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),(R Z4005 u115 115)⟩,⟨(R u18 Z971 18),Z2094,(R u63 (R u32 Z3274 32) 63),Z4130⟩⟩,⟨⟨(R Z191 u66 66),Z1286,(R Z2302 u61 61),Z3823⟩,⟨Z518,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),(R Z3936 u120 120)⟩,⟨(R u16 Z726 16),Z1887,Z2997,(R Z4026 u87 87)⟩,⟨Z1023,(R u34 Z2131 34),Z3385,(R Z4156 u115 115)⟩⟩,⟨⟨Z275,Z1341,Z2343,Z3858⟩,⟨(R Z560 u79 79),(R Z1548 u96 96),(R (R (R Z2694 u114 114) u115 115) u120 120),(R Z3956 u117 117)⟩,⟨(R u32 (R u16 Z793 16) 32),(R u98 Z1949 98),Z3113,Z4049⟩,⟨(R u82 Z1103 82),Z2174,Z3572,(R u82 Z1103 82)⟩⟩,⟨⟨Z391,(R u32 Z1400 32),Z2374,Z3883⟩,⟨Z618,Z1754,Z2872,(R (R Z3976 u79 79) u117 117)⟩,⟨(R u82 Z902 82),(R u103 Z2041 103),(R (R Z3224 u125 125) u128 128),(R Z4095 u120 120)⟩,⟨(R u32 Z1184 32),Z2223,Z3639,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1191 32),Z2235,Z3691⟩,⟨(R Z401 u80 80),(R u32 Z1412 32),(R u63 Z2388 63),Z3896⟩,⟨Z631,Z1781,Z2912,(R Z3981 u87 87)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2055,(R u63 Z3235 63),(R Z4118 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1259,Z2266,Z3784⟩,⟨Z455,Z1478,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3919 u79 79)⟩,⟨(R Z670 u79 79),(R u98 Z1839 98),Z2968,(R Z4010 u120 120)⟩,⟨(R u82 Z997 82),Z2106,Z3323,(R Z4136 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3832⟩,⟨Z530,(R u32 Z1513 32),(R (R Z2616 u55 55) u59 59),Z3941⟩,⟨(R u16 Z781 16),(R u34 Z1910 34),(R Z3016 u114 114),(R Z4032 u87 87)⟩,⟨Z1038,(R u98 Z2152 98),Z3488,(R Z4162 u120 120)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),Z2359,Z3864⟩,⟨Z593,(R u32 (R Z1628 u31 31) 32),(R (R Z2726 u55 55) u61 61),(R Z3961 u79 79)⟩,⟨Z830,(R u119 (R u103 Z1990 103) 119),(R (R Z3122 u123 123) u128 128),Z4057⟩,⟨(R u82 Z1114 82),(R Z2193 u59 59),Z3591,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1202 32),Z2250,Z3733⟩,⟨(R Z405 u80 80),Z1428,(R u63 Z2401 63),Z3901⟩,⟨Z640,(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z3991⟩,⟨Z926,Z2067,(R u63 Z3267 63),Z4122⟩⟩,⟨⟨Z172,Z1267,Z2270,Z3801⟩,⟨Z497,(R (R Z1496 u95 95) u125 125),Z2511,Z3924⟩,⟨(R Z718 u80 80),Z1852,Z2978,Z4016⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3331,Z4140⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3839⟩,⟨Z542,Z1532,Z2652,Z3945⟩,⟨(R u32 (R u16 Z785 16) 32),(R u34 Z1922 34),Z3086,Z4039⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 Z2160 98),Z3496,Z4167⟩⟩,⟨⟨Z317,(R (R Z1390 u95 95) u123 123),Z2364,Z3874⟩,⟨Z611,(R u34 (R u1 Z1669 1) 34),Z2762,(R Z3965 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u103 Z2006 103) u111 111),Z3197,Z4063⟩,⟨Z1130,Z2200,Z3613,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2255,Z3742⟩,⟨(R u65 Z434 65),(R Z1442 u96 96),(R u16 Z2450 16),Z3909⟩,⟨Z653,(R u34 Z1811 34),Z2948,Z3999⟩,⟨Z937,Z2086,(R u63 (R u32 Z3271 32) 63),(R Z4127 u115 115)⟩⟩,⟨⟨Z184,Z1280,(R Z2297 u61 61),Z3810⟩,⟨Z512,Z1500,(R u34 (R u18 Z2551 18) 34),Z3931⟩,⟨Z722,(R Z1875 u39 39),Z2992,(R Z4023 u87 87)⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3339,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),Z2335,Z3848⟩,⟨Z554,Z1536,Z2664,Z3952⟩,⟨(R u32 (R u16 Z789 16) 32),(R u98 Z1942 98),(R Z3093 u59 59),(R Z4045 u117 117)⟩,⟨(R u18 Z1087 18),Z2170,Z3540,(R u18 Z1087 18)⟩⟩,⟨⟨(R u103 Z333 103),(R u32 Z1395 32),Z2369,Z3880⟩,⟨Z615,(R u98 Z1739 98),Z2799,(R Z3972 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,(R Z3201 u61 61),Z4085⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3632,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1247,Z2259,Z3758⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3915⟩,⟨(R Z665 u79 79),(R u98 Z1829 98),(R Z2962 u123 123),(R Z4006 u115 115)⟩,⟨(R u18 Z972 18),Z2096,Z3317,Z4131⟩⟩,⟨⟨(R u1 Z206 1),Z1288,Z2307,Z3826⟩,⟨Z519,(R u32 Z1504 32),Z2598,Z3937⟩,⟨(R Z750 u31 31),(R u103 Z1893 103),Z2998,(R (R Z4028 u87 87) u115 115)⟩,⟨Z1025,(R u34 Z2134 34),Z3408,(R Z4157 u115 115)⟩⟩,⟨⟨Z277,Z1343,Z2355,Z3859⟩,⟨(R Z561 u79 79),(R Z1552 u96 96),(R (R (R Z2696 u114 114) u115 115) u120 120),(R Z3957 u120 120)⟩,⟨(R u32 (R u16 Z794 16) 32),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),Z4051⟩,⟨(R u82 Z1107 82),Z2175,Z3574,(R u82 Z1107 82)⟩⟩,⟨⟨Z392,(R u32 Z1401 32),Z2375,Z3884⟩,⟨Z621,Z1766,(R Z2880 u55 55),(R (R Z3977 u79 79) u120 120)⟩,⟨(R u82 Z903 82),(R u103 Z2042 103),(R (R Z3225 u125 125) u128 128),Z4099⟩,⟨Z1186,Z2226,Z3641,Z1186⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
