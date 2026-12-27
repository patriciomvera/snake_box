import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1414163272302936090) (lf 3408159) (lf 16108003440)) (node (lf 3422773267) (lf 12322848423038629232654) (lf 3539313) (lf 3422773267)) (node (lf 120956816408724) (lf 860261) (lf 100066027552796) (lf 120956816408724)) (node (lf 4094009387) (lf 1657395039200673872) (lf 11677925422) (lf 4094009387))) (node (node (lf 10134610055) (lf 614467) (lf 3506479) (lf 138554572243056)) (node (lf 30238650343447) (lf 1080978823360118928) (lf 3416479) (lf 30238650343447)) (node (lf 18144022470681) (lf 15503777959) (lf 100066161770526) (lf 18144022470681)) (node (lf 1433743) (lf 133605831098546) (lf 113262180548666) (lf 1433743))) (node (node (lf 13624369291) (lf 15503777927) (lf 3293509) (lf 13624369291)) (node (lf 50029859676187) (lf 12765570287405265141786) (lf 100065222246416) (lf 50029859676187)) (node (lf 1482915) (lf 15772442795) (lf 12215148598) (lf 1482915)) (node (lf 133602945179827) (lf 14020102025498824769596) (lf 15704342595) (lf 133602945179827))) (node (node (lf 113809185431687) (lf 5436448843) (lf 3514795) (lf 113809185431687)) (node (lf 120407194820755) (lf 16980353181) (lf 12214255640) (lf 120407194820755)) (node (lf 32438747504683) (lf 1974507) (lf 16241680498) (lf 32438747504683)) (node (lf 2007221) (lf 3293443) (lf 133054732320846) (lf 2007221)))) (node (node (node (lf 1597575) (lf 12550815914) (lf 3522847) (lf 16913309820)) (node (lf 14161207443) (lf 13893165199) (lf 3473779) (lf 14161207443)) (node (lf 17044242358287) (lf 1908965) (lf 113260167282716) (lf 17044242358287)) (node (lf 1417387) (lf 64329148424243) (lf 13087719478) (lf 1417387))) (node (node (lf 13745036271623) (lf 1663171) (lf 3408183) (lf 13745036271623)) (node (lf 100615985488019) (lf 16309182611) (lf 3383707) (lf 100615985488019)) (node (lf 1297054836638056464) (lf 66527500755017) (lf 113260301500446) (lf 1297054836638056464)) (node (lf 1974447) (lf 68727597867093) (lf 128655343566906) (lf 1974447))) (node (node (lf 25839664226315) (lf 50033081294923) (lf 3342667) (lf 25839664226315)) (node (lf 32437673615371) (lf 120960977617050) (lf 119856431841296) (lf 32437673615371)) (node (lf 125356406571170) (lf 68726792478765) (lf 13825064995) (lf 125356406571170)) (node (lf 133603213631667) (lf 16980541676) (lf 16241279043) (lf 133603213631667))) (node (node (lf 113810124955787) (lf 14832771277) (lf 3457383) (lf 113810124955787)) (node (lf 120409073868947) (lf 6375989279) (lf 14630469656) (lf 120409073868947)) (node (lf 58827026554891) (lf 1925351) (lf 100067235512366) (lf 58827026554891)) (node (lf 170427993604118) (lf 3449251) (lf 15369715802) (lf 170427993604118)))) (node (node (node (lf 1335443) (lf 33539064504349) (lf 3326245) (lf 15436021862)) (node (lf 15944596496403) (lf 62127843434569) (lf 3449251) (lf 15944596496403)) (node (lf 10551960966121102950414) (lf 57731273482279) (lf 126454307012636) (lf 10551960966121102950414)) (node (lf 1433647) (lf 1666395090623021106) (lf 126456051843126) (lf 1433647))) (node (node (lf 2885804043) (lf 1679555) (lf 3359035) (lf 2885804043)) (node (lf 10671546503) (lf 1728711) (lf 3506559) (lf 10671546503)) (node (lf 417827) (lf 16108036324) (lf 128653464518686) (lf 417827)) (node (lf 131953073684624) (lf 138554908639412) (lf 138550948364346) (lf 131953073684624))) (node (node (lf 25840603750411) (lf 129207314784459) (lf 3457359) (lf 25840603750411)) (node (lf 102815008792731) (lf 68725718605853) (lf 131951059927056) (lf 102815008792731)) (node (lf 30239724199943) (lf 139104127639757) (lf 1876131) (lf 30239724199943)) (node (lf 8929043885775664726162) (lf 1056863) (lf 16912449603) (lf 8929043885775664726162))) (node (node (lf 7600842263877932630150) (lf 14832738445) (lf 3441003) (lf 7600842263877932630150)) (node (lf 8043618171440365453450) (lf 63229100089443) (lf 16107044888) (lf 8043618171440365453450)) (node (lf 129205167038635) (lf 1892527) (lf 113261375242286) (lf 129205167038635)) (node (lf 100617260679318) (lf 3383707) (lf 133055537627226) (lf 100617260679318)))) (node (node (node (lf 1543626759) (lf 68723570860061) (lf 3359023) (lf 15704457322)) (node (lf 1237015) (lf 14027448465) (lf 3187075) (lf 1237015)) (node (lf 10671571094) (lf 1612345298024710182) (lf 10469965852) (lf 10671571094)) (node (lf 166029410222094) (lf 134156727894194) (lf 12214796342) (lf 166029410222094))) (node (node (lf 10403045515) (lf 12027628456416746422278) (lf 3522875) (lf 10403045515)) (node (lf 1261025489527685140) (lf 1794139) (lf 86871082516496) (lf 1261025489527685140)) (node (lf 1466531) (lf 1630362445917470762) (lf 138549069316126) (lf 1466531)) (node (lf 63225878470707) (lf 206716776947816) (lf 14631329882) (lf 63225878470707))) (node (node (lf 43432789794823) (lf 129207314768011) (lf 3473755) (lf 43432789794823)) (node (lf 102814874558603) (lf 14832853149) (lf 10469212184) (lf 102814874558603)) (node (lf 127005875364007) (lf 139104396091565) (lf 15704809578) (lf 127005875364007)) (node (lf 7852171315) (lf 8658034801) (lf 15369617486) (lf 7852171315))) (node (node (lf 936828446616682632) (lf 43435743043599) (lf 3375473) (lf 936828446616682632)) (node (lf 85835946946058649289785356) (lf 8634112179769926238370) (lf 86871887822876) (lf 85835946946058649289785356)) (node (lf 6862972516324592599178) (lf 62129722695761) (lf 126455514972206) (lf 6862972516324592599178)) (node (lf 33539064422427) (lf 3490073) (lf 15436914790) (lf 33539064422427))))) (node (node (node (node (lf 1138823) (lf 1414162721943142426) (lf 3440927) (lf 16241279077)) (node (lf 10403094675) (lf 14027448523) (lf 3359091) (lf 10403094675)) (node (lf 120956816408716) (lf 893029) (lf 102265050841116) (lf 120956816408716)) (node (lf 3020251149) (lf 1974509) (lf 138550143057966) (lf 3020251149))) (node (node (lf 11208351879) (lf 680003) (lf 3522863) (lf 16241328242)) (node (lf 30238247673863) (lf 1728595) (lf 3441021) (lf 30238247673863)) (node (lf 18144022470673) (lf 1044962122311188646) (lf 102265185058846) (lf 18144022470673)) (node (lf 11745419407) (lf 2007157) (lf 119859250413626) (lf 11745419407))) (node (node (lf 112711552835723) (lf 1035941177349128326) (lf 3342661) (lf 112711552835723)) (node (lf 50029725442059) (lf 121510733439131) (lf 102264245534736) (lf 50029725442059)) (node (lf 1482925) (lf 1062978719843958954) (lf 12483584058) (lf 1482925)) (node (lf 102816485367955) (lf 14020102025498287898684) (lf 15705071722) (lf 102816485367955))) (node (node (lf 96217938927759) (lf 14027432139) (lf 3309923) (lf 96217938927759)) (node (lf 102815008776331) (lf 1135028616763637916) (lf 12482723864) (lf 102815008776331)) (node (lf 58827026571307) (lf 1974503) (lf 983075) (lf 58827026571307)) (node (lf 1499191) (lf 3326211) (lf 13825409102) (lf 1499191)))) (node (node (node (lf 1204363) (lf 12550815898) (lf 3178785) (lf 128658296356966)) (node (lf 12013756563) (lf 936862535504150670) (lf 3539315) (lf 12013756563)) (node (lf 10551681742394114621454) (lf 1941733) (lf 119857237147676) (lf 10551681742394114621454)) (node (lf 15906218155) (lf 1666395641519816786) (lf 113261912113206) (lf 15906218155))) (node (node (lf 40133852274697) (lf 1728707) (lf 3424567) (lf 40133852274697)) (node (lf 10671546515) (lf 133605361344659) (lf 3408255) (lf 10671546515)) (node (lf 1335331) (lf 66527500754985) (lf 119857371365406) (lf 1335331)) (node (lf 1417361) (lf 68727597867061) (lf 131953878499386) (lf 1417361))) (node (node (lf 25840603766799) (lf 58829979639883) (lf 3359055) (lf 25840603766799)) (node (lf 50031738740763) (lf 120960977551514) (lf 15369109520) (lf 50031738740763)) (node (lf 1368103) (lf 68727060930637) (lf 13825761358) (lf 1368103)) (node (lf 133602945163411) (lf 16980541660) (lf 16241942642) (lf 133602945163411))) (node (node (lf 96217938911367) (lf 15906513101) (lf 3506535) (lf 96217938911367)) (node (lf 120409073868939) (lf 1810641) (lf 1875992) (lf 120409073868939)) (node (lf 90067113590792198824411146) (lf 1925327) (lf 102266258800686) (lf 90067113590792198824411146)) (node (lf 1396146124410372118) (lf 3482023) (lf 126458467762266) (lf 1396146124410372118)))) (node (node (node (lf 1597587) (lf 68723570860085) (lf 3162407) (lf 138553901154406)) (node (lf 46731190542357) (lf 62127843434513) (lf 3473785) (lf 46731190542357)) (node (lf 10551960965571011592206) (lf 1612345848116297798) (lf 128653330300956) (lf 10551960965571011592206)) (node (lf 25841409253391) (lf 134706483585203) (lf 128655075131446) (lf 25841409253391))) (node (node (lf 5033385995) (lf 1876173) (lf 3391803) (lf 5033385995)) (node (lf 12282224791) (lf 1728663) (lf 3539327) (lf 12282224791)) (node (lf 811043) (lf 59930565173291) (lf 131951999451166) (lf 811043)) (node (lf 1466419) (lf 1693423836756607080) (lf 13825065027) (lf 1466419))) (node (node (lf 43432789794827) (lf 120410282221707) (lf 3490127) (lf 43432789794827)) (node (lf 120407194837147) (lf 68725718491165) (lf 133050571571216) (lf 120407194837147)) (node (lf 56628540203047) (lf 139104127639725) (lf 15435874339) (lf 56628540203047)) (node (lf 8929061900174174208146) (lf 25636634718) (lf 16913031292) (lf 8929061900174174208146))) (node (node (lf 1187857) (lf 8707854109071898132620) (lf 3457387) (lf 1187857)) (node (lf 1286173) (lf 106993846205060452603936802) (lf 16241279000) (lf 1286173)) (node (lf 102816082649227) (lf 1695919) (lf 119858445107246) (lf 102816082649227)) (node (lf 1499317) (lf 3375377) (lf 14630715482) (lf 1499317)))) (node (node (node (lf 2617368583) (lf 68723570745373) (lf 3408175) (lf 138554169589866)) (node (lf 17044108140563) (lf 16174948557) (lf 3219847) (lf 17044108140563)) (node (lf 10671571086) (lf 15504007367) (lf 138548935098396) (lf 10671571086)) (node (lf 1360112928808026126) (lf 134156727763122) (lf 138550679928886) (lf 1360112928808026126))) (node (node (lf 11476787339) (lf 12027736542807803314182) (lf 3350935) (lf 11476787339)) (node (lf 1261025489527685128) (lf 12765570287955625001034) (lf 9663963152) (lf 1261025489527685128)) (node (lf 1859747) (lf 1630362445917274154) (lf 11677319203) (lf 1859747)) (node (lf 92487031301390908245950482) (lf 2072701) (lf 1876163) (lf 92487031301390908245950482))) (node (node (lf 43433863667727) (lf 8634004080183119200394) (lf 3490139) (lf 43433863667727)) (node (lf 120407060603019) (lf 139103053766861) (lf 10603446296) (lf 120407060603019)) (node (lf 127005875298439) (lf 139104127393965) (lf 16107044899) (lf 127005875298439)) (node (lf 1482931) (lf 3162371) (lf 126457662455886) (lf 1482931))) (node (node (lf 1204243) (lf 12322848423588720623686) (lf 3441009) (lf 1204243)) (node (lf 85837127663781805736280076) (lf 8929260084949279064226) (lf 10469269532) (lf 85837127663781805736280076)) (node (lf 8633859947400709554314) (lf 13577380161132188991568) (lf 128654538260526) (lf 8633859947400709554314)) (node (lf 32439015923739) (lf 3522841) (lf 15704342629) (lf 32439015923739))))) (node (node (node (node (lf 1204359) (lf 102816351084699) (lf 3473695) (lf 16242221170)) (node (lf 10403111059) (lf 14027448463) (lf 3391859) (lf 10403111059)) (node (lf 120956816359564) (lf 958565) (lf 10469531676) (lf 120956816359564)) (node (lf 7315234859) (lf 16175177937) (lf 102266795671606) (lf 7315234859))) (node (node (lf 13355835527) (lf 811075) (lf 3309875) (lf 138554706460786)) (node (lf 30238650327059) (lf 16309248211) (lf 3539325) (lf 30238650327059)) (node (lf 18144022437905) (lf 1908841) (lf 10603749406) (lf 18144022437905)) (node (lf 1433773) (lf 68727597867123) (lf 15369453626) (lf 1433773))) (node (node (lf 918828891648401546) (lf 7047028807) (lf 3211591) (lf 918828891648401546)) (node (lf 50031738724379) (lf 120960977617098) (lf 13087408144) (lf 50031738724379)) (node (lf 1876141) (lf 1941613) (lf 1597475) (lf 1876141)) (node (lf 133603213615283) (lf 139104664527069) (lf 16107044931) (lf 133603213615283))) (node (node (lf 113810124972175) (lf 14832738507) (lf 3342691) (lf 113810124972175)) (node (lf 120407194820747) (lf 6376087631) (lf 1597464) (lf 120407194820747)) (node (lf 32438747488267) (lf 1974479) (lf 1335416) (lf 32438747488267)) (node (lf 170427993702438) (lf 3350935) (lf 138552290541646) (lf 170427993702438)))) (node (node (node (lf 1335435) (lf 12550750362) (lf 3178789) (lf 131956831289446)) (node (lf 14161240211) (lf 1712209) (lf 3375481) (lf 14161240211)) (node (lf 10551960966121102983190) (lf 2007269) (lf 10469810204) (lf 10551960966121102983190)) (node (lf 1417357) (lf 1666395641519816754) (lf 119858981978166) (lf 1417357))) (node (node (lf 1122438) (lf 1859779) (lf 3473719) (lf 1122438)) (node (lf 12282159251) (lf 1089990970752647314) (lf 3441023) (lf 12282159251)) (node (lf 319523) (lf 66528037642313) (lf 15369224222) (lf 319523)) (node (lf 1974445) (lf 139104664576181) (lf 133053390143546) (lf 1974445))) (node (node (lf 43432789811215) (lf 99739700883462732043010058) (lf 3408207) (lf 43432789811215)) (node (lf 87421711769747) (lf 120410617757850) (lf 126453501706256) (lf 87421711769747)) (node (lf 30239724216359) (lf 68727060930605) (lf 14630469667) (lf 30239724216359)) (node (lf 133603213598867) (lf 16980476124) (lf 983107) (lf 133603213598867))) (node (node (lf 113810124955783) (lf 14027432077) (lf 3359083) (lf 113810124955783)) (node (lf 6862900449933387776138) (lf 1802448) (lf 15435874328) (lf 6862900449933387776138)) (node (lf 102816082665643) (lf 1925295) (lf 11677491246) (lf 102816082665643)) (node (lf 12282388647) (lf 3514795) (lf 128657491050586) (lf 12282388647)))) (node (node (node (lf 873787397950750854) (lf 33539064438813) (lf 3326247) (lf 131957099724906)) (node (lf 10182981059645284720658) (lf 14027448525) (lf 3506553) (lf 10182981059645284720658)) (node (lf 87421577519247) (lf 1612345848116297766) (lf 131951865233436) (lf 87421577519247)) (node (lf 166029410254886) (lf 133605898215603) (lf 131953610063926) (lf 166029410254886))) (node (node (lf 9597722763) (lf 15302492354) (lf 3473723) (lf 9597722763)) (node (lf 12282159239) (lf 1630359) (lf 9663873040) (lf 12282159239)) (node (lf 1368227) (lf 59930564976683) (lf 133051511095326) (lf 1368227)) (node (lf 32439284441139) (lf 1693423836756607080) (lf 13826023502) (lf 32439284441139))) (node (node (lf 43433863536651) (lf 129207314800843) (lf 3359067) (lf 43433863536651)) (node (lf 102814874558611) (lf 14832853197) (lf 9664659472) (lf 102814874558611)) (node (lf 88859811120682653817520134) (lf 130307900154029) (lf 15436374118) (lf 88859811120682653817520134)) (node (lf 1482805) (lf 8658067577) (lf 119860592590926) (lf 1482805))) (node (node (lf 10035389081661512728588) (lf 1695823) (lf 3539307) (lf 10035389081661512728588)) (node (lf 15944730714125) (lf 106994141352965631956762658) (lf 983064) (lf 15944730714125)) (node (lf 129205167055019) (lf 1080992568866095278) (lf 11677769774) (lf 129205167055019)) (node (lf 1491124) (lf 3178773) (lf 138553095848026) (lf 1491124)))) (node (node (node (lf 4764852231) (lf 1597507) (lf 3440943) (lf 133057014022256)) (node (lf 30238247673875) (lf 14027432081) (lf 3375485) (lf 30238247673875)) (node (lf 10671538318) (lf 15504007335) (lf 10940039198) (lf 10671538318)) (node (lf 1433771) (lf 1099011914909499570) (lf 12482797626) (lf 1433771))) (node (node (lf 13624270987) (lf 15503843527) (lf 3547567) (lf 13624270987)) (node (lf 1269787) (lf 12765570287955625000986) (lf 10939924496) (lf 1269787)) (node (lf 10773348927599370633250) (lf 1630361895557480490) (lf 11678277678) (lf 10773348927599370633250)) (node (lf 92487031319405306755432466) (lf 14020102025498824900700) (lf 15435874371) (lf 92487031319405306755432466))) (node (node (lf 87420906365067) (lf 8634058123378647646346) (lf 3539291) (lf 87420906365067)) (node (lf 120409073885339) (lf 16980353229) (lf 1335320) (lf 120409073885339)) (node (lf 1035923583015338118) (lf 8855504637150434525356) (lf 16107462768) (lf 1035923583015338118)) (node (lf 16443154611) (lf 3187075) (lf 128656685744206) (lf 16443154611))) (node (node (lf 3422740499) (lf 12322848423588720623630) (lf 3457393) (lf 3422740499)) (node (lf 86321998758028) (lf 8929278099347788546210) (lf 10940022812) (lf 86321998758028)) (node (lf 8633913990596238000266) (lf 1657395039200706664) (lf 131953073193006) (lf 8633913990596238000266)) (node (lf 1414163272303001642) (lf 3375389) (lf 15705350250) (lf 1414163272303001642))))) (node (node (node (node (lf 1335431) (lf 102816283967642) (lf 3490079) (lf 1876088)) (node (lf 12013723795) (lf 13893198023) (lf 3424627) (lf 12013723795)) (node (lf 1302559) (lf 1876195) (lf 13087506460) (lf 1302559)) (node (lf 7315365933) (lf 1990771) (lf 12214362166) (lf 7315365933))) (node (node (lf 13356032135) (lf 1630403) (lf 3359031) (lf 16912449656)) (node (lf 30238650327047) (lf 14698569875) (lf 3359103) (lf 30238650327047)) (node (lf 18143888220177) (lf 66528037642343) (lf 13087522846) (lf 18143888220177)) (node (lf 1433745) (lf 66528306159669) (lf 126456320278586) (lf 1433745))) (node (node (lf 1171471) (lf 1663051) (lf 3293511) (lf 1171471)) (node (lf 32437673615379) (lf 990912328639266970) (lf 113259361976336) (lf 32437673615379)) (node (lf 1876149) (lf 68727060930667) (lf 1597603) (lf 1876149)) (node (lf 102816619585683) (lf 139104597410012) (lf 16107724912) (lf 102816619585683))) (node (node (lf 96217938911371) (lf 15906480331) (lf 3424615) (lf 96217938911371)) (node (lf 120409073901723) (lf 6376087583) (lf 13825064984) (lf 120409073901723)) (node (lf 58827831894059) (lf 1974447) (lf 16912769148) (lf 58827831894059)) (node (lf 170427993702422) (lf 3416479) (lf 14630559834) (lf 170427993702422)))) (node (node (node (lf 1597579) (lf 102816283967642) (lf 3309861) (lf 133056342933606)) (node (lf 14161436819) (lf 62127843434573) (lf 3424633) (lf 14161436819)) (node (lf 10551960966121102983182) (lf 1892455) (lf 15369207836) (lf 10551960966121102983182)) (node (lf 1941677) (lf 1666395641519685682) (lf 15369420854) (lf 1941677))) (node (node (lf 1138699) (lf 11953940565911115726914) (lf 3522871) (lf 1138699)) (node (lf 100615985488007) (lf 6241820693) (lf 3473791) (lf 100615985488007)) (node (lf 352291) (lf 66528037642281) (lf 126454441230366) (lf 352291)) (node (lf 1974417) (lf 134706416615604) (lf 12483231802) (lf 1974417))) (node (node (lf 43433863553039) (lf 120410416455883) (lf 3440975) (lf 43433863553039)) (node (lf 87421711769739) (lf 1810525) (lf 128652524994576) (lf 87421711769739)) (node (lf 56628540153895) (lf 110016824868412175078228012) (lf 14631067738) (lf 56628540153895)) (node (lf 6863008549520194945170) (lf 139104597410012) (lf 1597560) (lf 6863008549520194945170))) (node (node (lf 113811198828687) (lf 15906611405) (lf 3391851) (lf 113811198828687)) (node (lf 8043492070650799079562) (lf 1859683) (lf 15704342552) (lf 8043492070650799079562)) (node (lf 102815948431499) (lf 1892559) (lf 13087653934) (lf 102815948431499)) (node (lf 12282388631) (lf 3547567) (lf 131956025983066) (lf 12282388631)))) (node (node (node (lf 1105927) (lf 68723570860077) (lf 3309867) (lf 133056611369066)) (node (lf 12080816274) (lf 16174948559) (lf 3539321) (lf 12080816274)) (node (lf 87421510402190) (lf 1612345848116068390) (lf 133051376877596) (lf 87421510402190)) (node (lf 166029410254862) (lf 134156727894226) (lf 133053121708086) (lf 166029410254862))) (node (node (lf 10403029131) (lf 1630279) (lf 3506491) (lf 10403029131)) (node (lf 819742003734659206) (lf 14094483606) (lf 85771570872336) (lf 819742003734659206)) (node (lf 1400995) (lf 1630362445917470794) (lf 10604183582) (lf 1400995)) (node (lf 32439284424723) (lf 206716776947828) (lf 14630469699) (lf 32439284424723))) (node (node (lf 25840603750407) (lf 120410416439435) (lf 3391835) (lf 25840603750407)) (node (lf 120407060603027) (lf 16980353243) (lf 138548129792016) (lf 120407060603027)) (node (lf 100617059360903) (lf 139104396091597) (lf 15704342563) (lf 100617059360903)) (node (lf 4094074931) (lf 8658067569) (lf 13825253454) (lf 4094074931))) (node (node (lf 14026940559) (lf 44535523106831) (lf 3178861) (lf 14026940559)) (node (lf 33537050976269) (lf 133606435250403) (lf 16912449560) (lf 33537050976269)) (node (lf 129205167022219) (lf 1974385) (lf 15369355310) (lf 129205167022219)) (node (lf 1531963) (lf 3375385) (lf 15435874405) (lf 1531963)))) (node (node (node (lf 4765048839) (lf 581699) (lf 3457327) (lf 16107110512)) (node (lf 17044108140551) (lf 16174948497) (lf 3391869) (lf 17044108140551)) (node (lf 87421510402190) (lf 127008828350631) (lf 95668115193886) (lf 87421510402190)) (node (lf 1433767) (lf 1099011914909499570) (lf 13087752250) (lf 1433767))) (node (node (lf 11476885643) (lf 13893165191) (lf 3178821) (lf 11476885643)) (node (lf 32437673631771) (lf 12765570287955624935450) (lf 95667175669776) (lf 32437673631771)) (node (lf 1417379) (lf 15772442827) (lf 12214255651) (lf 1417379)) (node (lf 102816619602099) (lf 14020102025498824900668) (lf 15436636262) (lf 102816619602099))) (node (node (lf 87420906365063) (lf 1679437) (lf 3318163) (lf 87420906365063)) (node (lf 102815008776339) (lf 14832738461) (lf 11677319192) (lf 102815008776339)) (node (lf 1400875) (lf 9298240007367613317292) (lf 16241279011) (lf 1400875)) (node (lf 1482901) (lf 3195139) (lf 131955220676686) (lf 1482901))) (node (node (lf 5570224147) (lf 12322848423588720590862) (lf 3482023) (lf 5570224147)) (node (lf 990878240020267148) (lf 827491) (lf 95667980976156) (lf 990878240020267148)) (node (lf 1417261) (lf 1657395039200706640) (lf 133052584837166) (lf 1417261)) (node (lf 1414163272303001626) (lf 3359007) (lf 16107044965) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65a1a7c303069d 0x12a41ff46298096 0x18ae248841c87ff 0x11ea316c491091d) (w 0x1062247c48f0922 0xffc246462f8952 0xc9c1d943ff8222 0xfc425383d28c63)) (q (w 0x18d625484a68c67 0x103a31bc4a90861 0x8bc09e844108be 0x18ee1f584688c73) (w 0x18d4246463d8632 0xb1231fc3d30c6b 0x98c11a4641854a 0x191625484788c87))) (q (q (w 0x22c1d044a7894e 0x10261f784088c8f 0x832324c1530329 0x65c05e864b82be) (w 0x193e31784788c9b 0xfb4328c4b107a5 0x11fc2024653880e 0x32c0874655883e)) (q (w 0x19660b381968caf 0xec232dc0b3023d 0xcbc1be465d83c2 0xee4247837c8cbf) (w 0x198e1a383270cc3 0x1954087466587aa 0x19a60ed81ce8ccf 0xbb2335c18b0791)))) (q (q (q (w 0xb5c336c2cb0c86 0x19c603380148cdf 0x12bc228c47f08a1 0x114e23084528ce7) (w 0xfa421544218842 0x115625484548ceb 0x10ca21bc3ed086d 0x10dc22d46778942)) (q (w 0x16e42a78014886f 0x115622a849c8a9f 0x19e62b385d30029 0x150e2cf85430029) (w 0x110a33dc0cd019e 0x12b41e9444387ca 0x8d233ec3e9095b 0x63c1e6467f85ba))) (q (q (w 0x1a0e1f5841e8d03 0x8d2317c62f0939 0x4c0764685852a 0x154400a4687801e) (w 0x52345c2350d13 0xb12346c0e101ca 0x109a347c2290456 0x6cc0ff46918952)) (q (w 0xc2c18683c68d27 0xbb416286430d2b 0x19d4201469785ae 0xebc13583c68807) (w 0xfbc2404699846a 0x150400a469b8702 0x11fc257469d8b12 0x107e0cc83d3083e))))) (q (q (q (q (w 0x66434fc3ef0845 0xb6e16d82348d43 0x101a351c4a1093d 0x1a408d46a587da) (w 0x6940a446a781c6 0x1aa630485670b06 0x15042c586a70029 0xc341e445418b12)) (q (w 0x159c0a446ab8616 0xf9420845678c12 0x19c08d43e5827a 0x1a403385708823) (w 0x4d409c81f08d5b 0x38c06f854e8d5f 0x19c08f46b181ce 0x8ac15b46b381c6))) (q (q (w 0x37c00a46b5844e 0x1bc08f46b781c6 0x10a633b84288d73 0x46408d80ab0ce1) (w 0x1aee07081188ce3 0x14e235ec4a108ad 0x114420246bf87aa 0x10aa361c27f0d83)) (q (w 0x994176462b8c56 0x15c4174851e8d8b 0x1b2612b82c48d8f 0x1b2e29b82e70be5) (w 0x178a18bc327062d 0x52366c53705d2 0x5229ec53d0ade 0x52357c6b50d5e)))) (q (q (q (w 0x14c22a5c5b50a96 0xc341cb46cf85e2 0x195408846d1860e 0x4d40ae46d38332) (w 0x14bc05f8510826b 0x1184258415d8b4e 0x194c0884407880e 0x1b560df82088963)) (q (w 0xd7a23ec3eb08f9 0x11b21afc30b04d6 0xee2236c48d0952 0x80236bc37b091e) (w 0x7d236cc21902ce 0x124424346db8286 0x120e2548482890f 0x52254c6370919))) (q (q (w 0x1b5a36ec0b10156 0x1b5e1e88347064e 0x127236fc1db0415 0x18ac0f246918d22) (w 0x1b8e24c83da8dc3 0x1b9609e8001081a 0x1212373c3a50a6d 0x120c24644858942)) (q (w 0x1b9e37385388dd3 0xf6e1ee83db0001 0x106a1eec3a5071d 0x1bb621986eb8942) (w 0x1bbe2d781670b01 0x66a378c1b90405 0xfbc21c46f382a6 0x10e625286f107df)))))) (q (q (q (q (q (w 0xbea252c1530631 0x127217dc13b060e 0x1b408e46378c6e 0x1bde19383b88deb) (w 0xf2a225c6450895 0x6e41c846458746 0xfc01d811a8df3 0xb6e16d82c48df7)) (q (w 0xb2237ec1dd0795 0x11fc23946ff81d2 0x1c060b3833a88ff 0xf22381c4a108dd) (w 0xd72382c3450746 0x193c0cb4385870a 0x11be375846e8c9f 0xb32375c15303c9))) (q (q (w 0x1b82383c2290456 0xe942f246e182a6 0x1b4037853c8e13 0x1c361e886f68e17) (w 0xb32387c3470785 0xd1c1bf4711854a 0x119e24884668e27 0x8d2248c2d50469)) (q (w 0x9c145471584d2 0x38408f40278046 0xc54199837c8e2f 0x8fc15b4719832a) (w 0x1c7637483b68e37 0xe3a38fc1b303e1 0xe3e1d283b70dd2 0xce2390c6850515)))) (q (q (q (w 0x11cc1be81950622 0xf9c1f584790836 0x10c4219843507e2 0xf4410c83470402) (w 0x1a8424b443182ce 0x11ce0468118886b 0x79a350c1b3041d 0x11a438c44298852)) (q (w 0xfa41f58479083a 0x109c215842d07e2 0x54c1e8832703d2 0xfae23f833a87d3) (w 0xd1c0cb862f0785 0xd7a20ec3d102ce 0x54c2df435f831e 0x16241f485ce885b))) (q (q (w 0x16fc2e180990166 0x11a61b7836b0d6a 0x10d60a984350e19 0x171a211c69b0845) (w 0xdcc29e836508d2 0x11a6004800f0026 0x52317c13503e1 0x7d226ec4e509ba)) (q (w 0x11a434dc0150282 0x2cc2a782e50a96 0xfa430344698156 0x15dc2c785f90c02) (w 0xad414586850bfa 0xdac034811b0082 0x2641b7837306ca 0x17a21f4c00f0166))))) (q (q (q (q (w 0x80238cc5d905ca 0x10cc03a80b901ee 0xfc41f383f307ee 0x59c0cb84190836) (w 0x10d42f583690bda 0x3de09382e5009e 0x17b436b83cd0be9 0x15cc1b8836d0bd6)) (q (w 0x142c26485f301ee 0x17bc2c684e90b46 0x8d4135828d05ca 0x1b5c1e685e481ef) (w 0xdc41b685db0bba 0x178c11a826b051a 0x1bc40dc842887cf 0xe6c1e683b08853))) (q (q (w 0x50c0d84433839e 0xe9434883c08de3 0x17940f382d10432 0x10cc2f086990372) (w 0x14242ef83e70de2 0x17542d0858b0bc6 0x2f435b80cf01ee 0x8d4135800d07a2)) (q (w 0x17821f3c00f0e32 0x3140b384330852 0x1774106858b0b42 0x177c21a85db06d2) (w 0x1ab42c585e30a12 0x11c38c800d0baa 0x3d405c44298076 0xfc41f983f700ea)))) (q (q (q (w 0x168c0b381970832 0xda42f6820d01ee 0x15cc09384350bd6 0x13a428584c90be6) (w 0x10a417285ef0b1a 0xec378809701fe 0x9b408d8671008e 0x9ac14e829b07ce)) (q (w 0x2cc04c828d05d6 0x1c6411a800d0156 0x1d6234800f07d2 0x10742f583690bd9) (w 0x3d6172804f086a 0xdb42f586d70bd9 0xa4c07a857306e2 0xb403c40f585ca))) (q (q (w 0x7a203cc05d005b 0x59c0a986f30c56 0x15cc2f685eb009e 0x17bc1b3836106c6) (w 0x3d6172821901ea 0x8bc00086e3087d 0x24c048802b0052 0xfdc014c0b90176)) (q (w 0x6cc0f3842707e2 0x1ac408d803b041e 0x132409380f50b46 0x13a428585f30bea) (w 0x16dc2f3854d0b1a 0xa2015c02f05ca 0xe6c2f04029824e 0xedc0d983a3074a))))))) (q (q (q (q (q (q (w 0xfb4213849503ce 0xa41fb83f907e2 0x131c2f185090bca 0x16cc2eb858b09ce) (w 0x9c403c802b0a92 0xbb4167867f05be 0xf4411a825f00ea 0xbc00780b30132)) (q (w 0xae23483e90e32 0xbe1b8836d05f1 0x1d60da81b70dc9 0x24636d81e10291) (w 0x24e2f182e50be5 0x6c40ed802f0731 0xaa017c6db03ea 0x1ad411a402b8566))) (q (q (w 0x2ee0d080708173 0xa1438c80b9053a 0xb942a540f58072 0x18dc0fe40f78a9e) (w 0x6e40b382190782 0x17b42fa850b074a 0x16342f885730b46 0x10e41e040ff87a2)) (q (w 0x16841d281670432 0x15c42ee85e50a12 0x3fc172858b0bc2 0xadc1cd824306d2) (w 0x23406f808b0122 0xb7c0d080f70022 0x1c6404980b90cfe 0xe405e86b507a2)))) (q (q (q (w 0x46407a82ed059e 0x1572049c02b023a 0x14f42b28555086a 0xadc04680150d3a) (w 0xdbc1b983650512 0xe402386b50126 0x24e015811d0232 0x7c419081a30269)) (q (w 0x1abc046808b056e 0x24c08e81190072 0x2ec08e402b8056 0x8d434282b3053a) (w 0x1a34161855105da 0x8d2049c22b01ca 0xacc08c40bb828e 0x46a049c02b0126))) (q (q (w 0xf436e40f580ba 0x1a3416681190236 0x3fe16a82350aa2 0x6e41db84a903fd) (w 0xe6c10c85cb074a 0x1624048859f0cd2 0xb3405980bd01ce 0x1ad42e785070ba6)) (q (w 0x4c2a382290b76 0xf4416c82d701fe 0x1a2a07fc02b0126 0xbb4131804101c2) (w 0x3fc34782c50592 0x7c2015c02b0126 0x2ec049c1f503a6 0xa6c37880928177))))) (q (q (q (q (w 0xa9416182ed0176 0x3c2049c11901ce 0x2ee0f881c9020a 0x3fe2c682e50b15) (w 0x1bc404b80bb03e9 0xc176826d0536 0x1c6411a82ad0232 0x8c02f82b70126)) (q (w 0x14003800900d6 0x2c408e806d004a 0x1c6401740bb8056 0x7140fa402f83c6) (w 0xd841b182f90732 0x1c640f18091005e 0x2460e481f0805f 0xb7c078802f01fe))) (q (q (w 0x1c6415682350176 0x17c01282b70126 0x464036806b0046 0x1c00480b1023a) (w 0xae0158003000a 0xdac12e82830d89 0x46c042811c805f 0x2ee18382f88127)) (q (w 0x130207fc0690239 0xb220d1c5690096 0xe8212ec2cd04ca 0x128420042838392) (w 0xa2614e82ec850b 0xbe61e98635076d 0x1af425543e7874a 0xfb61e982bb07d3)))) (q (q (q (w 0xb24162804104b5 0x79c201811087e3 0x7741c983ae87e7 0xfe61a3833687ef) (w 0x115a201c0cb0219 0xa6c11a4285850a 0x92c06082be8833 0x109e0ee8208883b)) (q (w 0x10a625a812309b1 0x43a11ec23d056d 0xe62203c3d3080e 0x19f421544338392) (w 0x194c086442b83ce 0x10e625583d2886b 0x10fe24f84a10955 0x11a61de845787a6))) (q (q (w 0xf0a24ac49d077d 0x12ca24fc3d3087e 0xf4c10184a187de 0x18c4247837a8953) (w 0x10be21e842e8957 0xefa24fc219093d 0x7fa1dfc3d3087e 0x10bc0f5443f8432)) (q (w 0x175e31f86308aa3 0x18ae135826f05d9 0x8d2253c4a707a5 0x18ae2b785770c56) (w 0x80a014c029097d 0xb5416246358196 0x19f62b9867184a2 0x8ba345c28d05d9)))))) (q (q (q (q (q (w 0xbbc1cb44418882 0xe840ee83b08d1b 0x110c20a4691872e 0x5dc106422f845e) (w 0x105631f83b882ef 0x160419383d905ca 0x15c433e85790afa 0x15dc2b7823506d6)) (q (w 0x18ac33f83cc8887 0x110a315c5770ade 0x118422d444386c2 0x118607582cc88b7) (w 0x12860ff84a107a5 0xfa61e983e90579 0x110a1e3c67f078d 0xe408e444386d2))) (q (q (w 0xc9c20a463f8232 0x1a6602684b08cfb 0x43a339c67307a5 0x9b408246ad809a) (w 0x15e433e85808d6f 0xd842b982e50afa 0x43a362c36b0ae2 0x1b12361c04d0d86)) (q (w 0x1602221c443054a 0xd842be844307b2 0xbee11682fa8887 0x74a05dc13b0175) (w 0xc341d741d38272 0xbf609d82fc875f 0xab20e8c13903a1 0x4dc0bc42ad8456)))) (q (q (q (w 0x5f609b817c82f3 0x90a0bdc13702f5 0x4e40e74243844e 0x1976186865c839f) (w 0xd721d8c30d0761 0x8a412d435d8616 0x190e114864284b7 0x19a2184c3090661)) (q (w 0x1a438543318272 0xfde18683f68cd3 0x8ea362c3d90c61 0x884126423b843e) (w 0x6f609881bc849b 0x5aa0ddc1310375 0x4b40aa416b825e 0x55610f8238825b))) (q (q (w 0xbca11cc13305e9 0xc2c1c242f38266 0xe16173840285eb 0x1b0a201c3d90cbd) (w 0xf84000465f85d2 0xf8e1f1800087c3 0x4f2000c3df0001 0x103c09e43df881a)) (q (w 0x103625983d2827b 0xfea1e9c4af07a5 0x126420943fb887a 0x624d8000881f) (w 0xf82209c45f088d 0x117c22043e188be 0xf8e21d83e2887b 0x520a0c1410029))))) (q (q (q (q (w 0x4ac00a413b8276 0x4de09b80148257 0x5209cc1390029 0x147400a413f827e) (w 0x11062aa80148877 0x52223c5610029 0x13f400a445f8aba 0x126e2b280148933)) (q (w 0x52257c5590029 0x1c0a44015897a 0x360068148800f 0x522008c0110291) (w 0x89411c41498a8e 0xbce11282f28473 0xbca11cc2ff0471 0x16ec34442f385fe))) (q (q (w 0x12f611680ba8967 0x4ea17ec30705f9 0x1514095413b845a 0x5262dd81488257) (w 0x10ea17ac26b05e9 0x16fc220443b8a4e 0x111e2e584468883 0x126222fc5c708bd)) (q (w 0x173c24d44998a0e 0x12be2e184ae8937 0xba00ac4c50029 0xda4221402f8452) (w 0xd1c1e385828887 0x15bc193837b068a 0x13f6221857b0aee 0x10fa28ec6bd0899)))) (q (q (q (w 0x2ec1cb443f818a 0x8d22a2c4430ade 0x4e22a3c56f0aee 0x15f22aac00d000e) (w 0xbb4146829b09fa 0x19dc21f84ff05be 0x13f61e9843908fa 0xa6c15e82cf05d9)) (q (w 0xc9c08c857d017a 0x123405083b90a3e 0x1944319842b08b6 0x19a401787208ab3) (w 0xb9c2b8851f01fe 0x15cc2bb856f05ca 0x7242ac85688abb 0x9ac17645598366))) (q (q (w 0x13f42c182dd078e 0x137c2ae85590ad6 0x15dc2b782b10566 0x23c0d982a30ae6) (w 0x110c2b780bb0732 0x16042a285790a8e 0xac635e84388177 0xf1a1f6c24b07d9)) (q (w 0xf642c1857d06ae 0x16042bb856f07aa 0xdd205dc5470176 0x18e21e3c29b052a) (w 0x5ea27ec3290656 0x2243174545807e 0xfc0774089800a 0x19fc32e45598416)))))))) (q (q (q (q (q (q (q (w 0xf1c17685770ade 0x2ee05d85470886 0xbb21e3c4a706fd 0x10922aec2dd0536) (w 0x98c176456187c2 0x2ec15282d5058a 0x1b0408740bb8a8e 0x11c05e811a8acb)) (q (w 0xf0c22a82be8ad3 0x115610c82d1018a 0x1a322b5c2d10839 0xd8c2be45bb8546) (w 0x3d41fd80288cd3 0x2ac1fc853d08ea 0x46417780210132 0x2f406186910236))) (q (q (w 0x15dc15d82bf0546 0x97c29d856d0aea 0xf8c23240298776 0x164029809b0472) (w 0x11fc087810d07f2 0x48422e84590812 0x92c16880c1083a 0x166339827c80a7)) (q (w 0xb7c14440c3809a 0xaec06184be8577 0x14c27f82df0d16 0xe1c29d856d09be) (w 0x14e2bd824b0afa 0xa2061c03b02f5 0x15f416884df0562 0x14c28f857b0496)))) (q (q (q (w 0x110c05d830f0a8e 0x9f428e82c08053 0x47415b80470546 0x33429e82410162) (w 0x9b408180bd019e 0x13fc16f868b05da 0xc3c029851f0052 0x15ec12585470176)) (q (w 0xdbc2b840298886 0xa605d802900a7 0xa601483630175 0x3400880070a79) (w 0xfee151839a8563 0x110e16e826b0799 0x159413e44bf85da 0x1c400280f089ff))) (q (q (w 0x147608e81190c7e 0x151c01484430b05 0x13414984fe8887 0x110c16e82ec89ff) (w 0xa62a380290b06 0x1902221c12509fd 0xf1a29dc26305aa 0x14ec2b943c7868e)) (q (w 0xbb229dc5470052 0x151c014857305aa 0x98c16240298a76 0x15cc172805284c7) (w 0x14ee12082b680a7 0x1b1c070853d0162 0x9741628253049e 0xa402982d5054a))))) (q (q (q (q (w 0x19a2014c0bb0a8e 0xa405d858107b2 0x14e1ea85808053 0xf0421f83890579) (w 0xe2604c84348177 0xfe229ec05f0239 0xe9417886c508da 0xd341a5863888db)) (q (w 0xd36253837a8697 0x2ee16880c50175 0xdee06082d10579 0x832044c08f0111) (w 0x11f41c045658076 0x40c04180968ae3 0x15d601282b68107 0x19a62bf83e70b01))) (q (q (w 0xac2339c3570799 0x7411d42b18aee 0x1a261938380803b 0xaf21dec3470779) (w 0x1b0605e868d8546 0x7613e801d04f5 0x14ea361c3ad0731 0xd641e446d7816a)) (q (w 0x1b761d283bc8db7 0x1b8e07582590595 0xbb2379c099056d 0x2f4349470b8832) (w 0x832349c2c90736 0x19a42c1472182e2 0xc9c2b883d28cd3 0x18ac01486688ae3)))) (q (q (q (w 0x7c40ed81d28c57 0x2be057815b03a7 0xd461e683510469 0x742334c3530799) (w 0x1c8e104820d0116 0x1122392c36905f5 0x71c0f843e387c6 0x1c9e05e81188893)) (q (w 0x432394c2ab0741 0x99c162472b8142 0x86405d472d84de 0x2ac06681188177) (w 0x1cc61a983c88e5f 0xf02399c0ad0479 0x99411a4735874a 0x1cde09a809084cb))) (q (q (w 0x8f239cc0410235 0x46239dc08d010a 0x10dc100473d8152 0xd4633f8350886f) (w 0xa2a39fc67f05d9 0xb5c1764741808e 0x14e029862a8e87 0x8d21f9c0a107e5)) (q (w 0x15f42bb856f0ce6 0x19fc315858107b2 0x14c2c185770ade 0x15be1f7820080a7) (w 0xf22315c18f0791 0xea41a5474583c2 0x33434e47478756 0x1d2e10c83c28e93)))))) (q (q (q (q (q (w 0x1d36196832f0695 0x1d223a7c0b10239 0xb7c11a4749819e 0x1d4e07382cc8ea3) (w 0x163c008800d0d39 0x2341624755800e 0x37c34e47578596 0x163c3aa475981c6)) (q (w 0x1d6e14c82ec8eab 0x8222ddc5bb07f1 0x43a3aec20d0116 0x1c3a3afc0c105ce) (w 0x18de10c86d90c6e 0x18611f80610515 0x7423b0c1b90719 0x8409c476383ba))) (q (q (w 0x11f41be4765810e 0x1a7c0cb476787a2 0x108e21181988ed3 0x193e38981670c9d) (w 0x1c5a35dc0ab0d75 0x21c09c47178156 0xe5c0ee81ce8ed7 0xaa4323476d8742)) (q (w 0x1dbe067811a8c8f 0xa9c3b8c243056d 0x1dd615283a08ee7 0xa941cb81dd0741) (w 0x1ddc0e783a08eef 0x1bb41004779854a 0x1dee0a981988ddb 0x462237c46f0675)))) (q (q (q (w 0x4d40e9477d8156 0x1e06178838a8eff 0x7923c1c69f0329 0xdbc2fc47858372) (w 0x89417f86e48f0f 0x9361f1824c85ff 0x9615b80250485 0xf8e3bf802303a5)) (q (w 0x6d60da821303f9 0xe32109c35b0799 0x16c25c478985e2 0x12c263478b809e) (w 0xe023c6c78b0a52 0x16c258478f8526 0x107e0a9841e8f23 0x1e4e12882d50595))) (q (q (w 0xe5a375c6eb00a5 0x2fc2844795854a 0x14523cbc5a10a52 0x1e662d58533017e) (w 0x5ae0b583e1082d 0x18140068007088d 0x1e6e0d28006882f 0x169400680070a85)) (q (w 0x1e7e073820e8f3b 0x1e723d0c06b0239 0x4e4104479d8022 0xb0e16182ac8f47) (w 0x14b4003800d0875 0xf223d2c52d0022 0x19741cc47a7875e 0x7c4045873c8f53))))) (q (q (q (q (w 0x1eb61a987a68f57 0xb3412e806f04b5 0x1ec60ed82088f5f 0x423d9c6d70049) (w 0x3c23dac0df0b4a 0x2cc08e47b7854a 0xdc41b987708f73 0xf9423282388f77)) (q (w 0x1196125827c87cb 0x1ade16f86b705d9 0x1df23dec2a90ee1 0x97412d477d81be) (w 0x1ac08f425b859a 0x1ebc38b411f8162 0x1c1c08f8137054e 0x47e0ba817301ce))) (q (q (w 0x7c2166c0b30d5d 0x17c357471782ae 0x17823d7c0b300ba 0x159408d47098e12) (w 0xd8c25e47bf81c6 0x1d9410547c186c2 0xbc42c847658236 0x1d963df87648f87)) (q (w 0x1ec23a7c06b0e9d 0x9bc1ae47c5833a 0xf2c1e4817504df 0xfea3e3c1e10f62) (w 0x9bc1e543fb8746 0xda4298426f8792 0x1f2e14e82348f93 0x1623e6c32706f9)))) (q (q (q (w 0x3b202cc2e50496 0x92c29547cf8082 0x1f4e12582be8fa3 0xd361eb83470699) (w 0xf4a3eac1670671 0x1e9231ec2f10c7a 0x2a43d547d783e6 0x1eae25e83a08153)) (q (w 0x1d52395c1210e55 0x2fc2804755835a 0x1f6e16c866c8fb3 0x162a3eec68505d9) (w 0x8b417e47df80b6 0xbd60c782f485fb 0x992161c08d0585 0xf5c38942658452))) (q (q (w 0x155600885548e27 0x1c3a39ac3d50e69 0x2d438b470f87ae 0x1076172841c8e2f) (w 0x1ab21bdc2e706f5 0xb942b546ad85d2 0x195e17386568ad7 0x1eb217fc13305fd)) (q (w 0x1a3c1f847ad8286 0x1a4636886908fc3 0x18da057c005015d 0x4bc0b5463787ae) (w 0x1f1e0a187c682d7 0x175a3d9c0210f65 0xc03c45d787b2 0xf9e1ea83e680f3))))))) (q (q (q (q (q (q (w 0xd2a27fc2e909fd 0xc043a6434b8606 0xc0e18187468e9b 0x155227ec30109f9) (w 0xf6436e45558292 0xfb617283ec8dbb 0x193a221c2e90885 0xf64344464f87ae)) (q (w 0x1d1e0c5835c8d13 0xe623cec5a50f39 0x842ba47e38762 0x1f960ab81d28aeb) (w 0x3b6001800501d9 0xc523a4c0b10e91 0x7cc15847e785e2 0x1cf6066873c8563))) (q (q (w 0xbb23f4c2cf0d15 0xc9c313426584ca 0x19c3b747eb8c26 0x183c19386228fdb) (w 0x3400884408fdf 0x7cc3cdc1a50f36 0x4424d47f18bf2 0x1fce3038007001a)) (q (w 0x1fde0d287f583e6 0xcf23fcc0b30d69 0x151410547fb8496 0x1ea23fec1430daa) (w 0xebc36d47ff8392 0x200610d813c8db7 0x181c30283a50c11 0x4409b82089007)))) (q (q (q (w 0x5240038555001a 0x34008813a900b 0x1552403c307000e 0xa4c2f04809837e) (w 0xe9430e480b89a6 0xb442f9480d8c42 0xe942cc480f8a32 0x204e12782349023)) (q (w 0xd0a230c25908c1 0x72410447258e4a 0x81e06a8206902b 0xf2a40bc18902f5) (w 0x1e9a40cc3f70586 0xebc137481b831e 0x1cd240dc81b103b 0xf0222bc3d508ae))) (q (q (w 0x12741fdc2bd07f6 0x1cd6328863308b6 0x79a40fc36b0a61 0x1bb40cb48218372) (w 0x3400884dc8ddb 0x1376275800709d6 0x440068007095d 0x194c32b48238bfa)) (q (w 0x1c09b4825809a 0x201c3f148278022 0x34003854a9053 0x162a415c5d90022) (w 0x142a416c5db02a6 0x43c32b882f817e 0x59c23786589063 0x20ce34f865888df))))) (q (q (q (q (w 0x7fc0b380bf0a25 0x20c4200867703fa 0x20be065882e83ff 0x164a41ac04f0bc1) (w 0x11241bc58502ce 0x1160828101006e 0x40606280cb09f1 0x41617282e70a51)) (q (w 0x54c41cc0a109d9 0x164c232858a9077 0x65c32a865688cb 0x20f600680148cab) (w 0x3400880070881 0x4420b483f8bf2 0x65c210827c882f 0x195602586548843))) (q (q (w 0x1842420c7830819 0x1032421c59902a6 0x97405c48339066 0xf5c1e94845854a) (w 0x21260e286c2908f 0x462425c1711029 0x182a426c11b0042 0x19642c9884f82a6)) (q (w 0xd1c3ea48518332 0x8b4115869090a7 0x215e0b7881490ab 0x21661eb8293078d) (w 0x43a21bc437057d 0x46242dc0cb0096 0x118c11c47658eca 0xe941d583e490bb)))) (q (q (q (w 0x65c00d812c87cb 0x18c08d401b832a 0xce623f833880c7 0xf6a42fc0cf01e9) (w 0x15bc20640c98192 0xf0c19a82be8adf 0x1a8c35e83fa90c3 0x218e23e884687f7)) (q (w 0xdf2142c2850839 0x1a32382c3b50e0a 0xabc04a468d8d7a 0xabe32986ac812b) (w 0x7aa3eac2390fa9 0x3220cdc19b0212 0x5440a683df018e 0x7f40da819b042e))) (q (q (w 0xfbc217869f0952 0x53403a40c7881a 0x3260b0816502a2 0x66e08e80470331) (w 0x4f417983a70719 0x1441f041b588c6 0xa7c17641fd80ae 0xa7e0e086c2842f)) (q (w 0x45c05e871f0405 0x19640ca80470296 0x45e34f83ef02ce 0x1c020cac05b0cad) (w 0x59c37642f38496 0x2042b081bc874f 0x10940de45618262 0x12c25b41bd887a)))))) (q (q (q (q (q (w 0x1c063ef85208ddb 0x209a38fc05b0221 0x105a3efc149001a 0x3042f744178c0a) (w 0x10243af48278a2a 0x219e065843490cb 0x1422434c1b30941 0xeca435c5d5018a)) (q (w 0x133a180c3050602 0x1a943af43b38496 0xc00280ee90db 0x1c008883c90df) (w 0x21c60658584907b 0x36e06d80d70a95 0xe02377c6ef0c31 0x71410548738e9a))) (q (q (w 0x17741a385de90eb 0x1c008849890ef 0x4422f4879801a 0x18e243dc00d000e) (w 0x15362f3854d0b6e 0x18d22f3c28d0e81 0x6243ef463582ce 0x1d060a987e68c73)) (q (w 0x13fa432c86508b9 0x133a27fc24b0182 0x216e2d4853110b6 0x15aa43ec14304dd) (w 0x16c291486590ca 0x193c299487f8b42 0x20c2440c5230a72 0x1f642c246538ca6)))) (q (q (q (w 0x130c05f84b68fb3 0x216e42d85ec9107 0x153a3fac1ab0fe9 0x36008800d000e) (w 0x17ba43dc60110f5 0x32442c5ab032a 0x1f7c104400d8bd2 0x20f2443c6ab1012)) (q (w 0x12c261483d8996 0x222e06085089113 0x146c2f2805b0ebd 0x175402784c8911b) (w 0x1792448c199111f 0xf9c20b487790ee 0x3f604b80fc9127 0x22563c887970869))) (q (q (w 0xada36dc1430db5 0xcfc16248978642 0xa9432e839a867f 0x7cc2aa88289133) (w 0x212c0f988289137 0x227605a813a9053 0x201c42b820b010a 0xc7425e48578fc6)) (q (w 0x2272048c0910ffe 0x224c3f9489d815a 0x227e0d588938ace 0x22860f981ad1125) (w 0x1872451c36b0ee1 0x227a452c62107ce 0x59c30d48a783e6 0x56c35748a98b62))))) (q (q (q (q (w 0x6fc3fe48ab83a6 0x9041848322837f 0x71c0f6816f0d5e 0x7b605e820b041a) (w 0x178a3fec8a50c3d 0x1c31748a586de 0x32c2ea48ad8aaa 0x444086805b10fe)) (q (w 0x22be15983a090ff 0xf2a315c62b04dd 0xa7c3ef48b1875e 0x1aac1ba884b0682) (w 0x7cc456429f902a 0x22ce25e87fe9097 0xe9a45ac1891029 0x145426882190096))) (q (q (w 0x18842d586150f32 0x22de0c781b08f33 0x1e3a439c87306fd 0xd8427844a7894e) (w 0x185440687889173 0x2fc20348bb8c3a 0x22f61a38468880f 0x139a45fc36309e1)) (q (w 0x199c0cb48c186ca 0x21e628788788ccf 0x5e2461c70f0bdd 0x11f438946fb8df6) (w 0x1ce602e8738918b 0x1422463c7af0f71 0x2326285851305e6 0xc760f8831d0f51)))) (q (q (q (w 0x1aba465c3950645 0x233601c80710e76 0x14467c1350151 0x22ac067811891a3) (w 0x472455c73d0166 0x234e0598119119a 0xf8c08e48d5815e 0x236605988d111af)) (q (w 0x1e6a41ac83509a5 0xf643e6479b8bf2 0x4ce09983e48f9b 0x13fa064c1310191) (w 0x4c403a41238246 0x4c6174879080eb 0x21ca157c2e9055d 0xb943e943e587aa))) (q (q (w 0x4ce182813289ff 0x20921e3c3d7078d 0x22ec30642e585ca 0xab42ba47918c3e) (w 0x62e0c587de8fa7 0x7c41c988b70791 0x1ebc35785750046 0x2cc08c811d0072)) (q (w 0xb140e587ce8047 0x207a3d7c3a10592 0x1e3c1be8529068e 0xe9a3e7c5390972) (w 0x1a0c32c47df8432 0x187430b8847103f 0x146a412c5ad0c4a 0xe40384873818a))))))))) (q (q (q (q (q (q (q (q (w 0x71e0e382069177 0x81e20a83e70fd5 0x236e2778125099d 0x136a46ec125096d) (w 0x48428d44298852 0x48428a44db8a72 0x48446e48df8a66 0x22ec08c48dd8852)) (q (w 0x202410448bb823a 0x1e9c40d83530316 0x894117418b8d56 0x214c19d801b04c2) (w 0xea41a381670e26 0x1fac1978327065a 0x11e420a82f90602 0x10e43818633091a))) (q (q (w 0x1f3200dc3d30d06 0xa4c327422f868e 0xd4e062863684c3 0x1d2c09e82d30879) (w 0x20540c4888685a7 0x123c362463783e6 0x81c3f7448f8f9a 0xac2103c7fd082a)) (q (w 0xd8445942b186ce 0x1f3646f84f08c9f 0x38c2f1806d027d 0x2cc08e811910b2) (w 0x17ca036c5cf11a2 0xa343af82ed0922 0x19441e3804b0d4a 0x1354093806d0a6e)))) (q (q (q (w 0x186428c87f30fea 0x173c313861f09ea 0x1b60f982070c0e 0x11ec09fc62d0769) (w 0xd1c1d2837d08f7 0x15e42bf857b064e 0x15e62be85810b06 0x71c2bdc0970d6d)) (q (w 0x181c2e78189046a 0x1b40f982071126 0x39c156406d8af2 0x1df43b2811d004a) (w 0x1f3a012c0b30ff2 0x14cc29b852f064e 0x160e09284d48afb 0x15f4087820709ea))) (q (q (w 0x1e340d88721017a 0x1944352863308f2 0x1c8410387f48e43 0x96036836b004a) (w 0x14a036c47b0f1d 0x6fc3f14025804a 0x20a423dc1c9097a 0x1b2012c0250392)) (q (w 0x199443d406d864e 0x1fc43fb86a91046 0x940f98191034a 0x208c117887a8e43) (w 0x1c82117c1a50f36 0x8ba012c02506da 0x644354887b10c6 0x6c305422f834a))))) (q (q (q (q (w 0x8bc029867d0b4e 0x6e0f9802503c6 0x11c02587b90a65 0x13440d280530cb2) (w 0x21ec206869f0356 0x7cc00d86150b56 0xc44420401b804a 0xdf402986ef10a6)) (q (w 0x11fc0f987f3034a 0xd1c2d7884708fa 0x8be313861f0c32 0x11c02587b90a6d) (w 0x6c11786108623 0x19f42d3401b804a 0xeac18182d2845f 0xbe4197832d0752))) (q (q (w 0x5fc319849d082a 0x16f42fb8511107e 0x8d20bfc67d0aa6 0xdf615282d38ce2) (w 0x940f9817f045d 0x8be0d9843e82ff 0x17bc16880c50e6a 0x86420683ef06fa)) (q (w 0x5fc30085ab0a2a 0x9400d820710aa 0x188433e861282ff 0x1e720bfc17f087f) (w 0x1adc11a45f78356 0x1cf404bc0970d53 0xb7c04186b68e43 0x17e441f818d046a)))) (q (q (q (w 0x20e0f988550cfa 0x1ab404c80bd1089 0x15f40928131110a 0x134420484790e42) (w 0x13c40d5840d0c66 0x20c30085df10f6 0x21541b5817f03e6 0x6c103836d00a6)) (q (w 0x4840874083804a 0x236429b80bf00b6 0x178c1b6805309ea 0x102400d851906d6) (w 0x20c01285af081a 0x17cc05e87da82ff 0x12c0928657021e 0x135402988d90a6e))) (q (q (w 0x1fcc27a81ab034a 0x1034204817f03e6 0x942d785cf0c0e 0x18fc078417f8106) (w 0x15f605988d10232 0x100433b822f07f5 0x15f429b8121032a 0x13d440785f3018a)) (q (w 0x181c28c821906fa 0x178c31385af0b9e 0x5fc1b6805306d6 0x8be04180250036) (w 0x494172837d0be5 0x6ac26a87210a6e 0x8bc0f9889b09ea 0x16bc0bf836b0bc6)))))) (q (q (q (q (q (w 0x6c04186070b9e 0x2164294401b804a 0x43a012c5310972 0x1a7c20480250c9a) (w 0x2092041c78d081a 0xaba0bfc78d07ce 0x14e426b822f817e 0x5fc2d8851b0bca)) (q (w 0x6fc42b417f86de 0xda40e483710122 0x14a414988808123 0xb963c685310972) (w 0x6cc2f682d107f5 0x86405f81ff0db2 0x7fe41884010cee 0x7fc28983471191))) (q (q (w 0x7fe41884010e06 0x13e429582d106a5 0xada1a9c5230a62 0x19740f783970636) (w 0xab43d943fb9132 0x47446380e7119a 0x1006059877d0232 0x9629980250a71)) (q (w 0x20e01288dd0105 0x1a64157809903d9 0x20c2b385e509ae 0x7cc01288dd0ffa) (w 0xbf41b7840100a6 0x7cc44f801b06d2 0x2a404688968107 0x2cc08c88d3118e)))) (q (q (q (w 0x23740bf40af815e 0xefa0bfc36f004a 0x13e41a386e70432 0x14e429185310a6a) (w 0x16c1d341ed8a66 0x20ac3ce8219017e 0xe9e0d588791046 0xe9a1dfc29d0171)) (q (w 0x15f61b7805303e6 0x15f431fc1ab0acd 0x6c057817f03da 0xda4041805303e6) (w 0xd4c29940838036 0x143db857482ff 0x19741ce41ed8072 0x2a40e582b7063e))) (q (q (w 0xe40f686af0552 0x7b60598119023a 0x16a42d088590985 0x1e343cc81ff063f) (w 0x7fe0bf88dd02fe 0x179426b81230be9 0x188430d851b0a72 0xa941fd41ff83fe)) (q (w 0x7cc1d3817e86a7 0xd4c0ff863f00a6 0x14c0f981ed06de 0x6c04183690122) (w 0x117a041c01b06e2 0x542a584af10b2 0xaba0bfc2ad0dae 0x179427b84d7024a))))) (q (q (q (q (w 0x2f406e80d902fe 0x6340c481c701fa 0x10040f981b1004a 0xdbc0f9889f06d2) (w 0x5fe041801b0122 0x7ec19783e10369 0x43c1da816502c2 0x27c04d8659032e)) (q (w 0x1a7c204848d090a 0x103431984390962 0x17ec30b84ef074a 0x27e41985570b82) (w 0xc7c04f883311b5 0x16c204fc0530f1a 0x1ff404f861b1066 0xc3c1b7878d004a))) (q (q (w 0x5fc02980831156 0x229c00d83690036 0xc2446581f0804b 0x15d40ad8241013f) (w 0x464067811d0d5e 0x14ca0c6c0b30e7a 0xaa404b41b585ca 0x25e32e8855072e)) (q (w 0x71e0f782b30735 0x71c15b83950639 0x51432e80970636 0x25e00d81f30362) (w 0xd1c02d824b08dd 0x159c411882b001a 0x7cc1a9879d10f6 0x25c0d587d706de)))) (q (q (q (w 0x14c0128369031a 0xdc4041801b02fe 0x2f410640258036 0x49420481890d5a) (w 0x1c4c27a87f30902 0x186426a829303e6 0x1fd42f1861f06d2 0x20e1b784010a6e)) (q (w 0x98404bc7f509a9 0xdbc29b85e300b6 0x160430f80af0c32 0xda431380830b5e) (w 0x2292041c0250036 0x7b2057c31104c2 0x2bc04b417f831a 0xda404886190b5e))) (q (q (w 0x189c00d85810106 0x6c1b880250c3e 0x45a012c8a10037 0x1f8a041c40d0166) (w 0x10341f786350366 0x1dd436885548123 0x1f5c048800d054a 0x7cc3ce88230106)) (q (w 0x193c25e8053035a 0x9600d802506c2 0x92048c81f0809 0x1cca012c01b06c6) (w 0xd9c01240978552 0x6fc40d401b8036 0x6c0f9818a804b 0x45e45a817a815f))))))) (q (q (q (q (q (q (w 0xa7c105803f06d6 0x6c05781c9102a 0x1b6c0f98886815f 0x82c01f81168313) (w 0x6241b081c9102a 0x1b5201fc01b015e 0x22c2057c81b033a 0xdb4057411785ae)) (q (w 0x221a057c01b007e 0x205425e86c302da 0xd9c057836d0392 0x206a01fc01b007e) (w 0x1c12057c01b03e6 0x18cc1938479091a 0x7cc43d883f0fe6 0x2be00d80af0f5a))) (q (q (w 0x21e402d8121080d 0x62626e882b0f4a 0x19fa0c5c2d70f5d 0x9bc1e5822b028a) (w 0xa940c5418d872e 0xd6c02182728317 0x1a1433f86af050e 0x1ad438d82b70172)) (q (w 0x7bc0e583930aaa 0x1b42944043861a 0x14cc29b852f0972 0x16ac03685a08363) (w 0x15541cc406d8b5e 0x1cc41e488070616 0x194c03684c2837f 0x57415784cc80db)))) (q (q (q (w 0x1e340d8806d0bb6 0xb5c19f818a80db 0x2344011415d854a 0x8ac342873e8363) (w 0x63418680430742 0x7cc05784bd06ea 0x49c25c41c78036 0x7b646e842909f2)) (q (w 0x1e9445680bf0711 0x1b40d5879d10f2 0x1f2a036c05302ba 0xbb433488b70292) (w 0x1e920aec2e1079a 0x6ac26e88790242 0xc340ae806d03da 0xdac0f981bf0746))) (q (q (w 0xfc05781b1038e 0x19f443d406d8036 0x7cc0d2883f0fe6 0x16c32c406d80da) (w 0x1a7c3d283651056 0x208c3ce840d0106 0x14c1b081f3035a 0x1b41b3806d007e)) (q (w 0x16c0488194807f 0x7cc31b881a80db 0x48c08b85a2815f 0x148c28184c30b42) (w 0x20ca08bc5ab0b52 0x133a0aec0530f1a 0x17742988513045e 0x2f412384428363))))) (q (q (q (q (w 0xa9416b82c9058a 0x130c2d081230b46 0x16a4291850309c6 0x227415b41bf8b56) (w 0xb24162831b0082 0x62e15282d70316 0xcbc096840f08ed 0xdfc0cc801f069e)) (q (w 0x197c0b082490f1e 0x7e221847d0d06 0x6ac3da80831045 0x2cc46a8119118e) (w 0xfc1b4805303e6 0x6ac17081168107 0x22c208bc79d1162 0x5740d8412d85c2))) (q (q (w 0x4b40c481ab03da 0x7cc1b78083022e 0xfc1b480af00a6 0x225c05440838036) (w 0x8e05980230552 0x45e1e6826b0469 0x6fa096c2e105da 0x16942cf812d0bee)) (q (w 0x5761b781f306d2 0x14ac149824b0841 0x1e3429985290972 0x62441786668313) (w 0x10120c4c78d02ce 0x20bc1498655003e 0x13bc26785ed10b6 0x185430c85dd0a62)))) (q (q (q (w 0x78c0c581ed0312 0x1e340ae830f0776 0xda405780530046 0x6c041803f06de) (w 0xbb417a83cc803f 0x244418418985c2 0x13743d2805b0242 0x6ac411882b10f2)) (q (w 0x5740c4818b003e 0x14c041836f0046 0xfc1b481f3015e 0x7e01f83710036) (w 0x7a011c67f0e15 0x74a00fc03f06c6 0x112201fc1f1011e 0x34424c4083826a))) (q (q (w 0x219c2ea409181be 0x38416640af8b42 0x5760e58728826b 0x62e06f80e30935) (w 0x6c6098888b0869 0x1dfa0dfc2ad0ee1 0x39409a40898112 0x71e17887fa826b)) (q (w 0x41429582e90ba9 0x7ee1a3848e820b 0x1ddc3ca86970761 0xa2a0ffc009054a) (w 0x8d2117c24f07c6 0x1a5425f82498012 0x1d9c249427385ae 0x200c19386c5068e)))))) (q (q (q (q (q (w 0x17e42fe86010c12 0x8ba143c2350c0e 0x240028287052a 0x2d411f84bd03fe) (w 0xba42ec422f86e6 0xba42ed429f8a5a 0x7ec2f242af8a5e 0xba42ee85df0e12)) (q (w 0xabc3668289036a 0x92416a87e50d8e 0x14139822f053e 0x7ee25e81ff016a) (w 0x1c5a012c3730049 0xb2c01283751032 0x9241e6872d04ce 0x12f40ff82d70d2a))) (q (q (w 0x198c29c402583f6 0x8be1e885330a62 0x65c31283330721 0xc9c1e886650cc2) (w 0x123424184970d3e 0xf7430d42738e1a 0x123424182730c2e 0x1c743c842738e1a)) (q (w 0x15e2186c3d1101a 0xe3c309431187a2 0xf4418682730c1e 0x5a404d824c84e7) (w 0x11fc0cb810b07f2 0x122c244869f0812 0x13d429b82f10722 0x189c30f86190c46)))) (q (q (q (w 0x9cc2b185cd0c22 0x7c40f681b30622 0x9c05e80dd008e 0x93c16580610516) (w 0xa1c12f82d5052a 0x7fc15c80170012 0x9d401281fb097a 0x2d411f871b0546)) (q (w 0x1b9c3c4401786e6 0x1e22030c5350a62 0xba42ee85e10e12 0x1c34246848300c2) (w 0xdd438b81b3061a 0x177a030c2af0d9a 0x18204dc53305d2 0x12f40ff8025002e))) (q (q (w 0x9605a86f4802f 0x1ac0e980e70cb5 0xdd405a800502ae 0x12f40ff8017004a) (w 0x2416a870a802f 0x5c1b2829f0492 0x2d400288d6804b 0xd9c01284bd03fe)) (q (w 0x39c08c4017802e 0x5e05a8025002e 0xbf419183630611 0x56c36b8241054a) (w 0x1b441244017802e 0xd0a012c2a50ce2 0xc2c14f817904aa 0x7cc2bd4061828a))))) (q (q (q (q (w 0x9243c980ed00d7 0xbec002800300c2 0xa7a030c017004a 0x1c92076c24906d6) (w 0x212a085c17106aa 0x94128810b0466 0x1840768017016a 0xac00b836d002e)) (q (w 0x10c200bc01706d2 0x168c28585f5105e 0x8bc17385ef0bda 0x17ac173852e804b) (w 0x1ac0c6802480c3 0x12f400281f107ee 0x1c6c00b80610d96 0x1ae05a82490052))) (q (q (w 0x3b62fa82e70a71 0xc035802f004d 0xdcc1248295002e 0x9c39f87fe804f) (w 0x1438d82ad097a 0x5c08280090d0a 0xb9c2f44027816a 0x5c013802f8a5a)) (q (w 0x143e940278056 0x42e015810480d7 0x9e013801706d6 0x9c00b83650215) (w 0x56c05a809e804f 0x1400b82ad0482 0x9c1b180270dae 0x19e41de84ae802f)))) (q (q (q (w 0xe82013c3d108be 0x1b2204fc2a503de 0x1ad405c813905aa 0x5743688017013e) (w 0x152a04fc2a50742 0x1dc205ac43b05d2 0x5c1d0809f03de 0xba42f2409f854a)) (q (w 0xb4c25e41578a72 0xa94368809f045a 0x10ec173854e82b7 0x5a625e88ae82bb) (w 0x5c62f782e70a65 0x5e62b982e70a3d 0x4141b581ef02d1 0x1a420b4c15b0166))) (q (q (w 0xdac082418d8566 0xf2a0f8c4bd03a7 0x7fe01781fb8cfe 0x5e417682df0049) (w 0x18bc1c981ff004b 0x8d436583730e6e 0x5a4030802f0d6a 0xec20bcc01702b6)) (q (w 0xe841cb81c10086 0x1a140f8836b02f2 0x56c0b486b5005e 0x10e0ad810b0056) (w 0xf441fc813f08e1 0x1dfa085c2f1064e 0x504458415b86e6 0x10c00b82d70d1e)))))))) (q (q (q (q (q (q (q (w 0x1dc412780b882d3 0x5a405682a70eae 0x5a600b82d70d2a 0x1d6c1b986f11161) (w 0x4c082867f0086 0x5c0b4815d005e 0x5e615982c482d3 0xc9c1e8813f0945)) (q (w 0x5e4123810a827f 0x9c16786af074a 0x117c33c83a5027e 0x110424d8017095e) (w 0x5a40218017088e 0x18242368606804f 0x17e430086050bfa 0x42e123824f0172))) (q (q (w 0x42c3ab82d5050d 0x4c05682a70ee2 0x5a40218017004e 0x17b41738530804f) (w 0xdcc04180248217 0xbc05c829500c2 0x5a40568017020a 0x1b2c013801702ba)) (q (w 0xdac05a4025804e 0x2b415388a2804f 0x74c0128017004e 0x3ac0ad4025804a) (w 0x95c013c1790596 0x20e16b800b002e 0x8d40adc72d0799 0x5a616b86950566)))) (q (q (q (w 0xf341ae81431161 0x3c0b4417985ae 0x67c01f4169804a 0xb2c07580170112) (w 0x1dc416b817904a6 0x94041801702d2 0x5c013403f8086 0x9412b800b0086)) (q (w 0x940078234804f 0x4fe09f86dc8107 0x17f430488030c0e 0x5a62fc86010c0a) (w 0xfc16780430106 0xb12013c02705aa 0x3c159823504a6 0x5e617485e08107))) (q (q (w 0x67e29882e90bb9 0x920bcc1790a69 0x706013829f0106 0xe943c086e90d89) (w 0x7043b882a30d9a 0xfc0ab809b002e 0xabc0cf804302f2 0xe9409f41c1804e)) (q (w 0x70416786cd027f 0x55c0cf804302f2 0x9c157809b007e 0xdb40418088804f) (w 0x96400b86e3058a 0x9c1b58043053e 0x3c248403f804a 0x9c1b5803f053e))))) (q (q (q (q (w 0x3c3ee4027804a 0x9c082802f004a 0x94007867f007f 0x14d2012c027005e) (w 0x4fa044c5f105ce 0x9401f80ed059e 0x2240b880610d96 0xdac013810b0086)) (q (w 0x12aa012c027020a 0x17f43048803068e 0x572013c32707a2 0x46201fc00f0026) (w 0x5c044c0b3026a 0x233a09fc025026b 0x1abc00b811d00de 0x3fc01280b3002e))) (q (q (w 0x6fa07fc0250166 0x3fc059877108e6 0x5c0218025027e 0x1dca021c365004b) (w 0x3ac16540ad815a 0x8d43bf80eb84a6 0x2d4007829f0106 0x27c1b38017015a)) (q (w 0x10c08280250f82 0x2d4007829f0922 0x5c0218105015a 0x10e1b780258056) (w 0x1e5c28487df0b41 0x67c04d82e505d2 0x1bfa041c1570f1a 0x3ac05a809f854e)))) (q (q (q (w 0x3c00980b4815b 0x1684174852281ff 0x5c07f8490827f 0x2241768043053e) (w 0xc840544089802e 0xb0c01c82b70d5e 0x2cc00b8119023a 0x940218089020a)) (q (w 0x1df40bf415d85da 0x47401c867f0d5e 0x1c6400b815d0232 0x22408287f90166) (w 0xd8c17680250086 0xa7c11a4089804a 0x5c07f829b02bb 0x36a0bfc089052e))) (q (q (w 0x4140da808305d2 0x1b1c11a87cb015a 0x941b8866d06d2 0x41414f817f0112) (w 0x22408b801701fe 0x124400b80ff053e 0x5c14f810501fe 0x20e09a80438086)) (q (w 0xe40ac80a901ed 0x1f2c08c811d11a6 0x1fe40598089002e 0x20c38c80250086) (w 0xa543c38234802f 0x9418787f9002e 0x162a00bc0430112 0x9600b852105d2)))))) (q (q (q (q (q (w 0x55a021c00901fd 0xb141e682a3071e 0x8d4366864304d6 0x10c0bc829f07a2) (w 0x22613183f08107 0x124a054c0991041 0x1b341d283b7118a 0xa340bc809b07a2)) (q (w 0xbb414f8419033e 0x45c0ab40ad8086 0x10c176829f015a 0x1a7c3c68196815b) (w 0x57c0ba84970d8e 0xe94392813f076e 0x1b343e5826b0372 0xf4411a80830c86))) (q (q (w 0x10c0128179053e 0x45a041c0ad05da 0x20c0ab8043053e 0x8a4409408385da) (w 0x17e40138600815b 0x8d4303836b06de 0xbb41468297052a 0x45a013c0830d1e)) (q (w 0xbb434780270d2a 0x20e1b28104804f 0x41201fc009007d 0x36e01f802f0fba) (w 0x26429d4027804e 0x6cc04581e7016a 0x18b41db83a30736 0xf4423a8471085e)))) (q (q (q (w 0xd8c04d4025804a 0x104123802507f2 0x9c15282c9058a 0x55c34882ef097a) (w 0x9c152819f0d9a 0xa9416286d1015a 0x2241764025804e 0x2b401382a50d1e)) (q (w 0x9c34a82a5058a 0x1b441694025804a 0x94013868f054a 0x10c0ae402581b6) (w 0x1ad2013c02505aa 0x10e0048013016e 0x173c11a4089846a 0x5a4044409b8c0e))) (q (q (w 0xb5416b82cf002e 0xd941b7836b004a 0x1b4411a4017804e 0xb5c00b8855054a) (w 0x20c00bc02505aa 0x1b2c3328170804f 0x19fc0764083802e 0x9c1b780610106)) (q (w 0xfc0178105004a 0x4141b580170216 0x13c1304017802e 0x9e058853c804b) (w 0x5a017c69506a1 0x47c10740178056 0x37c071845e8057 0x8ac009876c807f))))) (q (q (q (q (w 0x2c437a4061845a 0x59c1ea856e8107 0x5c31940898432 0xf641ea8620816b) (w 0x179427f85f481b7 0x21cc2fa40ed8c36 0x3fe46185ec81ef 0x4161ea83d70c3d)) (q (w 0x219c258804d0991 0xfb4298410b802e 0x2ba08fc52b0a52 0xfb2057c0170216) (w 0x16c20f410b8546 0x14244358088826b 0x5c2ee85e50bc6 0x31410c84368113))) (q (q (w 0x105428c413f802e 0x92c09f4157802e 0x142c1a3849e827f 0x56600b81050bde) (w 0xcec27f81f90e1d 0x18cc23f845b093a 0xd1c1eb88470ca2 0x1daa0aec24b002e)) (q (w 0x5c00f41698162 0x5c434873482e3 0x14540ae851282f3 0x864062817882bb) (w 0x51c18387e282f3 0x67e06d862682ff 0xd8c082817902b9 0x17b41b1815882bb)))) (q (q (q (w 0xb3c1b4808902ba 0x22600b837100a6 0xaa41ea801f039d 0x51c368860702fe) (w 0xf540bc401f802e 0x5662ea85e30a12 0x14c28983491191 0xea41b3836109fa)) (q (w 0xc9c1db85150756 0x14140ab8703091a 0x18cc28c851109f6 0x55e00b81790872) (w 0x1bbc28c813f0c31 0x4141ea836706c2 0x4fe0ac81f702ae 0x15341b083490bd9))) (q (q (w 0xea419583290bde 0xf041dc867d0756 0x18cc351848d0e96 0x17ac1ea82190872) (w 0x97c09f85f30a16 0x7c3a882350112 0x7e00b81f7059e 0x152c21c868d0ae9)) (q (w 0xa8c2ba4089802e 0x5c27f82bd095e 0x55e0278014827f 0x4620acc34705e5) (w 0x92c1fc415d8d82 0xbbc0d987a8836b 0x14c454833d0406 0x186c07b81f706ce))))))) (q (q (q (q (q (q (w 0x36c21c41bf802e 0x1af41f7847f037e 0x3b4125845d08b2 0x189c2fa85e50c36) (w 0x1882076c01701ee 0xd8430980db0cfa 0x1d4431380ed06d2 0x5c00f8609059e)) (q (w 0x12f40858690803f 0x185207bc61b01db 0x17ba0dfc61907b2 0x13520e0c5f307b2) (w 0x17f20e7c3d90526 0x42e2ec86d10216 0x7c0e9c6ab0cfd 0x7c61d6862a803f))) (q (q (w 0x1841d081ef0d69 0x7dc00f822d0456 0x7be17781b4803f 0x186c29c82851119) (w 0x144a0fcc5e50a36 0x2220ffc50907da 0x47435e80bd027e 0x63421c86b30232)) (q (w 0x22600b86910552 0xfb438183a30b75 0x4fe1258439117a 0x4641b184bd0319) (w 0x13fc20e80bd0a46 0x168c16784390d7a 0x7c28185a90b42 0x7bc1cb4203802e)))) (q (q (q (w 0x5c09f41ef8546 0xf5410185ab027f 0x16842d485b10b5e 0x80e00f82cf0b46) (w 0x10e435e837b03fd 0x7e40ffc017023e 0x1af415e80bd0232 0x1a107c0170872)) (q (w 0x47445d80c30f62 0x210c05086d2800f 0xf5427a85370b32 0x7b400b820f03f2) (w 0xacc0d780070f1a 0x1a4411982a3035a 0x1f04014847b05c6 0x80c167836706c6))) (q (q (w 0x2c43df813a800f 0x1df4348831b056e 0xacc39382bc8187 0x10e435e80c30546) (w 0x67a061c017059e 0x4fc2944105820a 0x139a09fc5310a66 0x144a0cfc5090242)) (q (w 0x67c0da84ef0242 0x1c0c09f81b10f9a 0x14e209fc0170872 0x179428d861b083a) (w 0xc6c379813e833f 0x7fc151869105de 0x41421c86bd033e 0xdc401480c3002e))))) (q (q (q (q (w 0x1792061c105059e 0xa8c04481ff01ee 0x30c25e83750d22 0x80c1678007020a) (w 0xcb4148834c800f 0x100c07f821b0a9a 0x11e424e83ab0752 0xd1c31988bd04be)) (q (w 0xb3c1b185ef05c6 0x17cc1ea85ed0a16 0x66a044c0170bea 0xa40a984bd031a) (w 0x16342ea80890bd6 0x6c1b3840d0d3e 0x1c2fa85f307aa 0x4d429540c3802e))) (q (q (w 0x16341b380290186 0x17d42f983d50036 0x1c2ea80890bd6 0x19942f740c3802e) (w 0x17b404485eb0186 0x1c2ea85f50be6 0x22600b867c800f 0x4142d785a70b56)) (q (w 0x1f41d481bc8187 0xbe40f4832903b2 0x16540a984150dd6 0x187c2ff85c50c1a) (w 0x3de00b840d085e 0xc0c21e88010785 0xcb419783ab0752 0xbe42de85530a22)))) (q (q (q (w 0xc0424e867d082a 0xb3c00b8633091a 0x7ac0c586a081ff 0xada09ac0990162) (w 0xc6411b813502ba 0x4d600b82ef0682 0x5c348818d02b9 0x210c09a8610827f)) (q (w 0x3fc07b41358b32 0x10fc07bc36d070e 0x10bc233813f026a 0x10e420684ad0d7a) (w 0xa412f801f059e 0x41400d82e306da 0x7c1b080c3002e 0x1caa061c00706d2))) (q (q (w 0x14dc2cc80ff8182 0x4d600b84f50a32 0x13dc29c80ff0b35 0x102409a80f70a36) (w 0xa412f801f081a 0x41400d82e306da 0xda41b080c3002e 0x14f42a740c3800e)) (q (w 0x22440f480790132 0xee424b869f085e 0x54c2f783270efa 0xffc1dc40f78bd6) (w 0x16c27481210142 0xc9c01480f70a56 0x17ac2f7858d06da 0x17542d185f30a16)))))) (q (q (q (q (q (w 0x6c13482710186 0xda41b0810505c6 0x1e00b801f000e 0x30e26681530981) (w 0x16bc1ea836301d9 0xb3c2d085a90b62 0x76c0fa40ed803e 0xd8c25e847b0f52)) (q (w 0x107a076c36701da 0x11ec2c681af111e 0xd8c2f583670ae6 0x168c2fa85f307aa) (w 0x3b600b801f01da 0x414167810b0ea1 0x1d42076c0ed000e 0x3b600380ed0bd2))) (q (q (w 0x3b207bc173026d 0x1d4400340ff86da 0x4d600f85a50217 0x79209fc36101d9) (w 0x54c0d984ad0cea 0x17e42c7857702fe 0x3fc07683690216 0x3b600b813f020a)) (q (w 0x3b40e4817f0ea1 0x14ba003c135000e 0x1652076c1531076 0x12b207fc60d02a6) (w 0x13c211410b802e 0x74c00341358526 0x4fe37881f4800f 0xfa20aec5590411)))) (q (q (q (w 0x1f442984173802e 0x212414181f482ff 0x8b4115859f10aa 0x432003c01f000e) (w 0x5c088401f802e 0x43e00b810e821b 0xafa088c0170225 0x5c1604113802e)) (q (w 0x63600b827c8317 0x9ea0cdc01704fd 0x5c140419f802e 0x6f600b84b08363) (w 0x10aa0e4c01707cd 0x5c17c41d9802e 0x7fe00b840c83f3 0x1942101c0170871))) (q (q (w 0x5c1e9420f802e 0x7600b801c845f 0x10d211fc0170951 0x5c05d4249802e) (w 0x93600b84548177 0x1baa029c01700a5 0x5c1a64251802e 0x95600b863c84a7)) (q (w 0x1caa12bc0170bad 0x5c2324259802e 0x98600b842084bf 0x115a131c01708d1) (w 0x5c2504269802e 0x9c600b885884d7 0x2182139c017108d 0x5c1e3427b802e))))) (q (q (q (w 0x31e00b80c684fb 0x107a13fc0171081 0x5c2b74281802e 0xa1e00b8698850b) (w 0x81a148c01707e5 0x5c3fe4207802e 0xa6e00b88bc852f 0x105214fc017094d)) (q (w 0x5c44a42a7802e 0xabe00b887e855b 0x15c200dc0170035 0x5c43342bd802e) (w 0x5e00b871e857f 0x169a160c86d041d 0x432161c5110432 0x2ac22342c5809a))) (q (q (w 0xb2e3b7811d0162 0xb4e125816704c1 0x43a16fc37100a5 0x17422342e5817e) (w 0x464066811d00be 0xba620481fe85cf 0xaec11a41118222 0xbe62e5860505df)) (q (w 0x172c302875105d9 0xc1e03584468603 0x40c06680cf01a6 0x14d4165823504da) (w 0xc0438a84f3024a 0xbe426986050b96 0x5f3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,133605495619790),(6,119858848432218),(8,125356406571155),(10,657604719695413264),(11,10551893420373096783894),(13,16912932992),(14,100957333674368742474727496),(15,1288047087694594070),(17,139104396017858),(18,37783101309046414865981457),(19,10671497351),(20,16308879406),(21,8080516175283382116506),(22,936828446616682630),(23,139103993299138),(31,8855279415932480438384),(33,13087719582),(34,8117486221324723585168),(41,1425454),(44,4722848418062922276878),(48,133603750527158),(49,96217939001489),(53,133055537864839),(54,32342123337929554871451679),(58,2028404386284037923462673126735878),(60,936836143399403659),(65,13892837511),(68,70376865276007),(72,6899798441129537486876),(73,10671513742),(74,10183021592041931055122),(75,1094501716937072787),(77,1671288),(79,120960977428627),(84,1396198905330753591),(86,125359024103627),(87,4422075381112613579960434238414870),(90,3383424),(92,15302492310),(93,7708172398800220013494626989596701),(97,8486322008206566809616),(99,174245343079359018887799839951105105870879),(100,247607957310063223079140941863),(109,138554572284025),(117,990912328303599755),(118,8486213872887242481687),(122,87421510361227),(123,7158178969948368552070),(126,810734254925430924),(127,8855473083357954695207),(128,711654509138894875),(130,16913399937),(133,3440768),(134,1288047087694561294),(135,1288047087694594062),(136,576477796478664718),(137,1558296054712582170),(139,1139536064815964354),(143,579421832443497163427190292510),(145,34156102417216046910119953),(149,80273610948643),(150,139103523324061),(152,4722722293080878473238),(153,37783396502000237560561704),(154,38689795660246587059519505),(155,873792345753075846),(156,873796743799586950),(157,124804368777350),(158,14905419600110310195234),(159,131953610571920),(160,873797843311214726),(164,13087703212),(170,1468216364308684806),(171,44131105699797614385815567),(172,896306371543924372040243961903),(173,1139531666702352589),(174,8043622687134822138002),(180,873796744672108682),(181,163425616307353245215308726278),(184,1499264),(185,576511335945879578),(187,129205166882955),(188,73446966471072129072193565),(189,1053937981860438154),(190,1053944578930204810),(191,8634058098081557733406),(196,16980459677),(197,1558295504352788506),(198,1504246261309063182),(202,86441553765684210439553055),(205,1504246261309030414),(207,1504246261309063238),(209,6715398548333900587023),(216,1504245711217672206),(218,109412398870107956041179215),(221,11289920813158069854226),(222,576478346570022926),(223,131957099864170),(224,131956026122330),(227,109412029908202684592807978),(228,8389599347),(231,648589272425308239),(232,1089971177462849682),(233,16980353218),(236,70372435574806),(246,86871888756769),(247,7342836464707931695615793362001999),(248,1139544312495554741),(252,8590925940),(253,139104597344450),(254,122406174417886809864421391),(255,3539072),(257,3408000),(259,9298249016216269095033),(263,3506304),(265,139102986543277),(267,16175038609),(279,3473536),(284,194621209362531),(285,1468229558448218118),(286,127007687565462),(287,576493191252230170),(289,126457663250566),(292,576478346570055702),(294,38690238400125353480118301),(296,1396211548909133874),(297,563012083009781840),(298,4722884455657577693222),(299,66528239034471),(300,10551785325185745502233),(301,8634062630277010899082),(302,120410617782426),(303,827014676003959742973000204302),(304,2951834876849175216142),(305,576529479565672540),(306,15302525131),(308,563016481593065532),(309,576493741612089370),(311,1139544862251368620),(312,563012083009576977),(313,28455182449),(317,63145347830456800377835441619514777626),(318,68727060914256),(319,70371898638374),(320,576517380843626510),(321,1094498968359362743),(322,576493741612023834),(323,4722722284834474082321),(324,14765629585),(328,2029367045683685826574),(331,138554707411056),(333,4722929496602325114972),(335,576522881690361873),(339,8590925928),(342,4178636939805184104210838994542614),(343,5801308950768048777592174132060182),(344,132503433478190),(349,13758603409),(350,576527280341049424),(351,4722776342873476685846),(352,4722776328030002585614),(353,8486340029207381065789),(354,10551893412126692392977),(357,1089958531535323250),(358,824246152782233734),(361,32342123342444150420529166),(365,9335079442422691348674),(367,1892398),(370,10551803340134145040398),(371,8928940290337905188978),(372,2351232),(375,125357345972369),(377,109411771653779054783848495),(378,15906717905),(380,133051443986465),(381,16242229475),(382,16242262243),(383,29922832695026112912244742),(385,2535600817311215543840439949131810),(387,8929205996668136276082),(395,13208413754460270542886),(408,102266796662930),(412,1914089222441812010),(421,2535581007851665260734022372622370),(424,139103993364674),(430,1080994218401956012),(431,138554573168849),(445,12765709898993713274909),(446,1094503917369909442),(450,10551947470165694996502),(471,16443654324),(473,8633724794875492786192),(479,125358352547985),(493,14351864145614343323654),(494,13651153631026661179442),(495,14315123789751604543522),(496,14942159955973048975366),(498,7464236255727811446930857741680674),(501,1914089222441615402),(503,3547451),(507,16443400371),(508,13356005721448725102666),(513,1657391190910009385),(516,3547423),(520,96217939001483),(521,3318087),(523,133052987965554),(531,134702725243050),(534,1035935120370294823),(535,3547447),(537,1099011914909311159),(542,14942313105852063088706),(544,1035908187906162790),(547,1089951383434608754),(549,3023183),(552,3481935),(553,3514703),(557,3514715),(559,1080944184179867760),(560,1058466323049701515),(563,3449191),(574,3481969),(575,3481963),(579,3449203),(584,125359158419650),(586,15200693646216236204092),(589,80273610948728),(594,13208332681418425950255),(599,1053922586415644778),(601,125903880405126),(606,15705358563),(621,9297870667660967288857),(639,12765628834750780792858),(654,539804123671108462435275817104),(672,56523997397979358288265270),(673,837749804301860922),(674,1053937981860438171),(675,13691633710),(677,927821796849270862),(679,981864992377716826),(680,1950088878576943126),(682,125356406628524),(686,16980517069),(688,282270278373146871828672757766),(690,102814673133707),(691,138550546104444),(692,10670530575),(693,104576695564619044209549341),(705,648584319253864473),(755,932356186828316687),(788,1360112928807968785),(789,139104597442794),(790,3449209),(792,13872528070710125273191),(796,15302295723),(797,3481959),(800,133605428519114),(802,16980344949),(803,133605830647955),(804,1360143716006092842),(805,12550619179),(811,10551947470165694996494),(812,1360145915297783822),(821,139104596893867),(822,1026941676017959066),(823,1139536064748732570),(824,129207314825421),(825,139104395952333),(826,3449143),(827,3416379),(828,1134987379708313724),(829,6862904954082770862138),(831,139103523545282),(832,16980345005),(833,3481903),(834,125358353014978),(835,878304192523108507),(836,1657391190909968464),(837,1802321),(839,14765744323),(840,138554774405330),(841,777500098112323837167787278395),(842,16980418780),(845,873798393067028614),(846,819735405792378934),(847,3547439),(848,102815746965555),(849,3416445),(850,3514655),(851,113812004135051),(852,125357345972372),(853,2072805),(856,842260551895662682),(858,1597590),(859,13758603412),(860,932341340804694166),(861,14698143891),(862,3416411),(863,1134993976173994014),(866,1693419988130340967),(871,8633787858466026315806),(877,139104463233197),(879,12550840474),(880,1364647315633487919),(882,2028404384168011861222355525255174),(883,1134993975368638494),(886,5756032695184325312527),(888,131953543463056),(889,14094483479),(891,1693423836756582503),(892,13651108582383788974135),(893,837765199746654367),(894,139102986346675),(896,7600878300365559554063),(897,3416427),(899,14698438810),(901,132506453770434),(903,14020088508102268911676),(904,133605361270938),(905,1657393389933256784),(913,1089973926376145066),(918,130306826453197),(919,10671595667),(924,111611101716619),(925,127007485812883),(926,100615985537171),(927,139103523438786),(928,108203104088588605979025455),(929,16980336848),(930,16980476085),(931,1080994218401956011),(932,6715331001493094588470),(933,114852675792881974466011165),(934,2535600816102142132265419658395682),(935,11745353863),(936,125359158214813),(937,986403780672577695),(938,132503366434870),(940,6899902026121131114550),(941,14765645969),(942,12550750355),(944,13651113095330338922551),(945,1103514961828012178),(946,106665178554522),(948,238047421874190),(950,8966135548799832473746),(952,1035943376841785478),(954,133605831172274),(956,8966135553747634798738),(957,1360143716006092814),(958,12550660243),(961,238047421874214),(962,1396179110363324454),(965,711647911263723535),(966,927828394320977935),(967,13577380161131920351249),(968,916151800327122249307646722098),(970,134156727894235),(971,7600896314770914394139),(974,102266662387770),(975,986391134678106271),(976,96217938968711),(977,7158178967197911695494),(978,98967590518814),(979,139104463192244),(981,1094503367748239538),(982,139104463184045),(984,12550840490),(989,115460466196614),(990,8966153560996902494342),(993,8486321992267675230262),(994,12550840495),(995,1139542659670909103),(996,127004197077022),(997,125358352908433),(998,1080950782457413665),(1002,896375582583995310105178890287),(1004,6863008536317665730587),(1005,1026941124584120474),(1006,125359091212482),(1008,8634067138824709456076),(1009,1135040711928217778),(1011,13208386729564038815782),(1012,761937),(1014,96217939026059),(1017,12081004664),(1021,13355924648408021327914),(1026,125356876398764),(1029,8929151952371149840465),(1032,819723859510845494),(1034,133603213631658),(1035,128654538793098),(1038,9335142504363957059756),(1040,1396179110363324438),(1041,128654941454442),(1043,8855419025868774957083),(1045,113261778665550),(1046,8486430115490425069607),(1047,981870484633411611),(1050,8929151952371149299727),(1051,8633913996085943459883),(1052,1035883993079472151),(1054,98967590404112),(1055,126455918198886),(1057,1035927977906790439),(1058,1094500068474699926),(1062,10671571079),(1063,8634112112688173015079),(1064,91282533493058972573622286),(1065,109412398870107956040917039),(1066,16913424579),(1070,222109000056931),(1071,87421711687819),(1074,309517351944682983435171766286),(1079,981871590655615111),(1080,6863008500583537827867),(1082,133603213615258),(1083,9298240005716868702286),(1084,98967590502428),(1085,131953476337776),(1086,1139544862251368629),(1089,6862891436128740794384),(1092,6862837345655286128655),(1115,131957301559440),(1116,15771500568),(1117,7600842272124739649670),(1119,15503065112),(1120,16173875224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c2e586050f95 0x13cc17c8517024e 0x10f4147837e8603 0xd2c1e1821b027a) (w 0xcbc19683ab0752 0xa9c0fc8479093a 0x17243018623016a 0xc0417682cf0abe)) (q (w 0x4f62f082f90a2e 0x1f2c2e586050e7d 0x49c26985cb0c0a 0x189427982f90a2e) (w 0xf64311413d827a 0x2241b7860e8437 0x4f610d813d0c46 0x134c09e81af0c39))) (q (q (w 0x13cc17c8517024e 0xa3e1b585e0827b 0x63217cc167047d 0xbc430c43018896) (w 0xc363d887228613 0x13fa188c36b0979 0x614100431d88b6 0xb3c27f4185830e)) (q (w 0xc7e16b8006830f 0xc8600780130029 0x21442d382810b09 0xcae23e822e8653) (w 0x8ba0bcc2d102f1 0x11fc117433387d6 0xf5c05a84948677 0xa2411a433f868e)))) (q (q (q (w 0xd2605e81128683 0x822199c24b0665 0xd841a5c20b0a8a 0xd3e0e28143069b) (w 0x16421a9c6bf0a6d 0xd562cc83d90dee 0x98a089c0c50225 0x19fc0824263874a)) (q (w 0xa3417686010b8e 0x35406c845e86b7 0x6e082801a81ab 0x36630d82d10a25) (w 0x7fa19dc33b0679 0x6e411f433d8aa2 0x89419b85c08713 0xf5431143378442))) (q (q (w 0xc06180837e871f 0x105a15fc0a1057d 0xb84176439583c2 0xe9e0ed8638873b) (w 0x84a1d6c05b0361 0x18b4085421385ba 0xed617486568763 0x1fca1dbc2930335)) (q (w 0x6ac1dcc87b07b2 0x19fc34043bb83e6 0x18042e3887b077b 0x1fca1e1c10503e6) (w 0xf6430385cf077a 0x5c408281f30786 0x1fcc1ea8566877b 0xe3e1c786248787))))) (q (q (q (q (w 0xf321e3c3650779 0x7cc41543d1800e 0xef61e383bd035a 0xf0a1e3c3d50bc5) (w 0x8ac14143d383e6 0xaa141c1370276 0x50c391402b81ce 0xd763a3835d07c7)) (q (w 0x2421f3c1170e85 0xd9c1a7409181c6 0xabe08382ae869f 0xaf214dc3d70535) (w 0x36c10342bd87b2 0xa2c15a811c81b7 0x222103c29900ca 0xf54131408987b2))) (q (q (w 0x45e175811684c7 0x4140f981ad0785 0x1c2a15ac17105ae 0x41415a86070b9e) (w 0xad438542eb82e2 0xbac1ea85d30c12 0x19b2175c171020a 0x73c1ad43e981ce)) (q (w 0x13541ec84d0839f 0x1a3c34a870a86b7 0x5c434081f30772 0x17d215ac2b505d6) (w 0xeea175c5f307aa 0x7cc41e43eb835e 0xfac1de82b1009e 0xfc61b3805287db)))) (q (q (q (w 0xee21f6c1ad07d9 0x13c0f98053034a 0xef41f583ed06b6 0xf542d8435b82e2) (w 0xf4c0b843eb8b5e 0x1aac40243d3835a 0xbb435e818687db 0xb4c32c828d0836)) (q (w 0xd840628823030f 0x3443c83ed0f3a 0xd6c15a83d303e6 0xf4e1de81ad0562) (w 0xac41ad81870779 0x6b415a81f3001a 0xfee1e1817087e7 0x84038803501f9))) (q (q (w 0x1e9439e811b0232 0x208c1f980bd0196 0xef413a879d06c2 0x341588191035e) (w 0x6b415a83d303e6 0x341f683fa801b 0x5c2006c1ad03e6 0x6a07ec00d0772)) (q (w 0x18e440a818f0f4e 0x3f40f9800d028a 0xf642d7401b83e6 0xf443d640fd8b56) (w 0x14c45b82d3037e 0x7cc07e83b9034a 0xeec0e08105039e 0xd6c006801b02e2)))))) (q (q (q (q (q (w 0x361de8275056a 0x168200dc1a50291 0x51629485d50196 0x52615481cd0741) (w 0x43a0b8c2bf09cd 0x18c429b418f85d2 0x7361d881c18a5e 0x17542c581710b41)) (q (w 0x16c2ef41718a52 0x99410341cf8a66 0x25c3d541f38532 0x47a04bc1cb0552) (w 0x1c0c1b7852903de 0xf5c14d82030746 0x1f241b483630a66 0x14e4248852b059e))) (q (q (w 0x47e29685270cfe 0xb3c29886e70535 0x14e4299811f0a6a 0xda429685270cfe) (w 0xd943c6411f86c6 0x6bc0d480530502 0x19fc1a9811f0a5e 0x72e29685270a42)) (q (w 0x47c0e581cd0a65 0x149c33f86e706a6 0x72e00685350a5a 0x14b42938491000d) (w 0x1a0e6c3650396 0xa6c29881ef86d6 0x14cc24882cf0746 0x14b4293867f0a72)))) (q (q (q (w 0x1922103c1cb039a 0x14c05e820d02be 0x1484003837302e6 0x12f41cb84330546) (w 0x1a7c08f852f059e 0x5e4291820703fe 0x1d4427c84910a56 0x19fc29c853307ae)) (q (w 0x72c0e6852d0a4e 0x14b4293849103de 0x141c11a411f8396 0x130409185928397) (w 0x632091c5950a02 0x40428141cd8496 0x141c33f41018182 0x19fa0f7c2e10a1e))) (q (q (w 0x168a103c5a50b3e 0xa12080c82f0202 0x340fa426582ce 0xad6438858c8563) (w 0x1ef215fc711000d 0x71431c42e9800a 0x164a1a9c20b041a 0x59c324435b8f86)) (q (w 0x9ac06482848763 0xe0619583808777 0x14621dec6e70381 0x7f442e43d18392) (w 0x214c0b386590c92 0x14e4129853287a7 0x2c4055849a87af 0xa4c02781cc87e7))))) (q (q (q (q (w 0x177402784ce87f7 0x1006046877087ff 0x46c05880e3088d 0x38c1834405823a) (w 0x1df4202811901ce 0x842b28446880f 0x1df42028407022a 0x45619583e48043)) (q (w 0x9c42f872f088d 0x343be81d08657 0x76c0e843e583b6 0x341488596880b) (w 0x134c025813d09e6 0xf9429a81b30afe 0xa440d584168523 0x70e00684050386))) (q (q (w 0x82a148c6db0699 0x2840e18249017a 0x14d409e800d0b2e 0x86c010c4f30042) (w 0xa441c7434d8c3a 0x860e1834d0042 0x6b417083950795 0x6bc41a81868387)) (q (w 0x145c06283650bc2 0x17c42d6838f0386 0x61c1b08616830f 0x18720c3c0210afe) (w 0x1f520c3c1870436 0x1d41f0818508c6 0x46c05e823f036e 0x11c02580490a6a)))) (q (q (q (w 0xec40cb8151029a 0x180c2e4855f04fe 0x1a7c0b3800d0b2e 0x8bc23f81ff07de) (w 0x32c08d85348093 0x61417f4075817a 0x178419987fb00aa 0x1d411f81b706de)) (q (w 0x534307804703aa 0xec40cb841702a2 0x12426981ab04fe 0x59c2f8800d0b2e) (w 0x7fc1f7869f0b5a 0xed2024c22f08fe 0x17c429a804b027a 0x3240ec405589a6))) (q (q (w 0x7fc34f81970332 0x334067830680eb 0x1d404c8119023a 0x342cb86030b92) (w 0x11c16540c980aa 0x61c2d680550192 0x185a064c57f0042 0x840c3804906d6)) (q (w 0x26428e40cd8afe 0x324066883500ea 0x165c30185c900aa 0x840c385ad001a) (w 0x75437240558afe 0x5940b08151029a 0x6ac0cb8199082e 0x165c30185c90abe))))))) (q (q (q (q (q (q (w 0x3c4023807b001a 0x26408c811d0072 0x3262d681ff0d3e 0x7fc21783bb03d1) (w 0x1724301800d0b2e 0xe540fd8624819b 0x3240d580cd0432 0x145c06285cb0c0a)) (q (w 0x652064c5f10b5a 0x32429a80cd827a 0x83c35285f10b5a 0x33417385348193) (w 0xcac29a40cd8132 0x180c2e4807500b6 0x1a94066800d0b2e 0x17c42d680c9041e))) (q (q (w 0x12430b8055051e 0x1260c380210afe 0x172c30282d707cd 0xeac1d4811480ab) (w 0x157c176828d03f2 0x1541c786250b92 0x32630e80490c46 0xeac1d4874d054d)) (q (w 0x145c10c874b0782 0x187406482cf05b2 0x1a8c31285c90abe 0x16b402a838f0406) (w 0x8601080490c46 0x1c2c30285cb0921 0x18142e580490042 0x12616b875a8043)))) (q (q (q (w 0x8200bc0a1002d 0x5d4213405586da 0x3361b380208193 0x4560b6800d07c5) (w 0x189433f8395079d 0x6a40d2861d04fa 0x842e5860505ea 0x202a09ec28d0c2e)) (q (w 0x11e40d3871306e6 0x19fc312838f016a 0x185c01085cb0c0a 0x4f417680cd0c3a) (w 0x191412b402180aa 0x230404484f080ab 0x139c1b784f509da 0x12d40a98134819b))) (q (q (w 0xdb414484e10052 0x8d41be8007001a 0x33413a84eb09ca 0x13b427a832707b2) (w 0x13dc1d282568053 0x1394275802106a2 0x22e4276802909ea 0x4cc0fc402986d2)) (q (w 0x100c0da833302c6 0x11fc05a8479068e 0x12d209ac3d9045e 0x13a4248828904e2) (w 0x4d627284eb026a 0xb6c180824b09d1 0x12d41fb8293009e 0xa241a282670696))))) (q (q (q (q (w 0x19fc31583cd0426 0x1394275813509ee 0x13c41ec84df09de 0x8d41b8836309ea) (w 0xa406684eb09ca 0xa943494135861e 0x61619f88be827b 0xe8c1d2813d0041)) (q (w 0x124427184f5030a 0x7fc1f784eb09ca 0x4f601484ef026a 0x12d4385827109e1) (w 0x4f410c84d905de 0x138c01484ef019a 0x13ac2728491026a 0xf341338640827b))) (q (q (w 0x137c0b383890042 0x2f4006837109c2 0x8d409e84f70cde 0xa409a84e309de) (w 0x4f627584e50922 0x13d409e83d9117d 0x13c414982d2827b 0xdc426f804f06c6)) (q (w 0x138c01484ef019a 0x12d409e84e9026a 0x139433f82350512 0x864134418589d6) (w 0x9601282de830f 0x93426c82ef096a 0xf541b184f1068e 0x13a4125818509ee)))) (q (q (q (w 0x13ac09a84e3027a 0xa427784f509ca 0xe9419f4135819a 0x1e540038288827b) (w 0x95c14983a3096a 0x13ac272823504a6 0x12f406684ef04ea 0x13b427a83270052)) (q (w 0x15427a4185826a 0x139433f813509da 0x13c40c284f709d6 0xe940fd84f680ab) (w 0x13ac27282570746 0x15401084f509e2 0x19ca02ac13509da 0x72427b41858cfe))) (q (q (w 0x13942758021030a 0xf540fc418589ea 0x1c385419589ea 0x6541d187950387) (w 0x61425e827509ee 0xa4066813500aa 0x8c27584e5046a 0xa627584e500aa)) (q (w 0x11fc1e4834505e5 0x31a02ac4ff08b2 0x6dc1e940c782ce 0x31c34f847f0372) (w 0x82063c1ff045e 0x1342c540cd8eea 0x50c15841858982 0x4fe006813e832b)))))) (q (q (q (q (q (w 0xd2c40e81dd04dd 0x6f405f8888836f 0x7ee0de86ed0492 0x18542fe85c30045) (w 0x186c1ea86188437 0x6fa10dc21b047f 0x3f20dfc21b06ee 0x59c2d2859f0046)) (q (w 0x6541f640fd837e 0x3f4104830d038a 0x173a07ec15f001a 0xf0a0cac5d307aa) (w 0x1ec41e141c5828e 0x3f40af8105035a 0x9361e385e48437 0x59c07e821b07d5))) (q (q (w 0x1b8432440fd837e 0x76c3aa8363107e 0x6b40d980fd001a 0x166c1ea8598837f) (w 0x9a605080288437 0xac2147c1bf0209 0xa3c0df862b03ba 0x86e006821a837f)) (q (w 0xa3e30983d50c21 0x1fec17881c30041 0xe8401041c38572 0xbac248870a8523) (w 0x1c0c1b2824d0386 0x3f414786490836 0x6b40e2821b032a 0x16d207ec363047e)))) (q (q (q (w 0x3f433f819586ca 0x6b41b285d8835b 0x1a540ca8022835b 0xd2a0d6c0fd035a) (w 0xc7c1e641c38db6 0x3f40d682750706 0x167c0628054838b 0x16e4283817b0412)) (q (w 0x6fc0c8800f0b86 0xf1401181ad01fa 0xbd41ce82ed059e 0x15607e830b06b2) (w 0x15416b868f0469 0x15607e830b06ae 0x3f41e48745075d 0x1a3a02ac055038a))) (q (q (w 0x78415840fd85ae 0x1540d6c62b02f7 0x6fc02a8104837f 0x24c078811a80ab) (w 0x1541b081048127 0x1561b08054837f 0xd040df81470cfd 0x64402a86f1028e)) (q (w 0x173c1ec85c6837f 0x340fa8055037e 0xdb40f0862a80ab 0x14c0d481a50772) (w 0xdcc02941bf80aa 0x15602a83f0838b 0x820f0c7e30041 0x6fc082421b8732))))) (q (q (q (q (w 0x394208405580aa 0x1d6c11982e2820b 0xba401041bf83e6 0x15402d818e83e7) (w 0x8ce02a8380831f 0xcf20abc1570a95 0x1541c481b90326 0x30c027882c847f)) (q (w 0x2f404c823e8187 0x8fe023811b023a 0x82126c2a50041 0xe6c010428f872e) (w 0xae61cf8020854b 0xbf2165c2f70041 0xe1c0e842d3870e 0xaae155802083a3))) (q (q (w 0x82154c2a90041 0x1541bf42db8726 0x6f602a81bc85cf 0xbea174c7110041) (w 0xe1c1d742eb870e 0xbd6348802085e7 0x2d20ecc05503b1 0x1540fc40b580aa)) (q (w 0x7fe02a81fe83f3 0x80a085c0550215 0x154107420380aa 0x8be02a822e841f) (w 0x2ea124c0550491 0x1de401040bb80aa 0x16602a805885ef 0x1e3a12ac05504a9)))) (q (q (q (w 0x215401042fb80aa 0xc063b6802085fb 0x82135c05504d5 0x15413d4307908a) (w 0x9fe02a827e84f7 0x4c2140c0550501 0x154142413180aa 0xa1e02a8286850b)) (q (w 0xa5a06dc38701b5 0x15414f4297870e 0xc2e1be8020853f 0xa9a186c3870f21) (w 0x1543a542a780aa 0xab602a82ac863f 0x82035c38700d5 0x1c010432b8c8e))) (q (q (w 0xcf63208020800f 0x820b9c05502e5 0x1540bc406180c2 0x15405741798042) (w 0xd361c38722815f 0x1d8a194c0550651 0x1541c44357870e 0xb0602a82c086b3)) (q (w 0xcca19dc0550675 0xd3c010433380aa 0xd761c3835c869f 0x82088c0550221) (w 0xafc01042838506 0xd4e1a98020857f 0x70217cc05505f1 0x1541da41c180aa)))))))) (q (q (q (q (q (q (q (w 0x5c602a817086fb 0x8204bc0970041 0x21d401041498292 0x99602a826486ff) (w 0x1d21c0c0550779 0xe1c08a407580aa 0x31e02a80c6822b 0x7ea0dbc387036d)) (q (w 0xe1c0e1405580aa 0x860f880208387 0x6cc0e6802b0a9d 0x83c0ec829308a6) (w 0x54257854b08be 0x1bc3be80990d3a 0x18c08c804700ce 0xdb4006874f0236))) (q (q (w 0x2d424e402b86ce 0xb4418e820e80c7 0x3431c834c80cf 0x6a43e3406f8966) (w 0x2f4033867900de 0xdb425786b10122 0x1d3c07183730a96 0x502037c02b01be)) (q (w 0xd9c00d802105fa 0xac06f80e300de 0x1e8a00dc74f06da 0x37c071801b01ee) (w 0x96a00dc74f0056 0xb3434e402b849a 0x86413d820080df 0x762062c0c505a2)))) (q (q (q (w 0xbc419c40f78372 0xccc2d141f1845e 0x11fc11741fb8b42 0x96e19387e68403) (w 0x166a13dc1b905f1 0x162433f42cd8392 0x61c2cd831d8b1e 0xb3c2cc85010b0a)) (q (w 0x166418e82cc830f 0x7c41b885908673 0x109c064815f0b26 0xf2c1e682f3068a) (w 0x3262cc8339059a 0xb3609382890981 0x15040bb80590b25 0x11c2c6828d0d3a))) (q (q (w 0x46c1f482ed0efa 0x1662c4858f0eb2 0x163404f80eb0d39 0x16429081a30582) (w 0x192c31440598512 0x7fc0c7869f017a 0x1304029836f0b16 0x2c4035811c813f)) (q (w 0x27c29083e901d7 0x16242c7828900b2 0x163c11a8029059a 0x32419c85010b12) (w 0x84c2ae81b680b3 0x1c2c2ca409f86a2 0x27c2cd881104ae 0xce42c4858f046a))))) (q (q (q (q (w 0x1642c885990192 0x7242cc4059830e 0x27c08b859a813f 0x16242c7805905da) (w 0x163c2c4812c80b3 0x16602c809f0b36 0x27e11a826d0205 0xf2a064c0d30fb5)) (q (w 0x5de18e812d82f6 0xd020bdc12709c1 0x13020c3c5890b1e 0x14040c3817b82f6) (w 0x6fc02c8006830f 0x68e0c3817705aa 0x68c0c3817705c5 0x61c2c4858f0922))) (q (q (w 0x13820bdc50102f6 0x5ec29085010242 0x61e0d982a482f7 0x68e2c4858f05dd) (w 0x6de2c4858f0ea1 0x1aa2109c2a3051d 0x5ec2c4858f03be 0x56416f417b83ea)) (q (w 0x95e3a887dc82b3 0x1652136c5890b1e 0xbb4385828d057a 0x16442cc85890b1e) (w 0x7fa0dbc369036e 0x2f4160c10f0812 0x163c11a824d04ba 0x148402c817b0b12)))) (q (q (q (w 0x97c3a8868a859b 0x163c0db820f08a6 0x6de2c6826d0b12 0x163c0db80c90599) (w 0x1d2408d41b78b12 0x11c0268521023a 0x162c0d184c1036e 0x54c3c241a384da)) (q (w 0x97e0ff842f036f 0x9b627581210a1d 0x9b401481210395 0x7620e5c2e105ba) (w 0x1102136c6b50132 0xda40af869f0c92 0xd2c10481ff0a8e 0x6cc0dc82070036))) (q (q (w 0x240d582dd04da 0x1aac33f8013001e 0x8d20bbc00d02ee 0xb7409384cb098a) (w 0x5de014817703de 0x5dc293852d0469 0xc8a0bbc1cb05ba 0x114411741cb85a6)) (q (w 0xcac0438306840f 0x56a136c2f7019a 0x93411a82f505aa 0xb362c4858f02b7) (w 0xadc120830b0979 0xb34126858f0b12 0x2c4124852085a7 0x2f4169809902f6)))))) (q (q (q (q (q (w 0x90a169c24d0592 0xadc11a824f0636 0x104169869d010a 0x163c2c4833d0592) (w 0x61a020c2cd049a 0x162424841878746 0x42a020c58f0082 0x3942a14243890e)) (q (w 0x18c38740e581c2 0x7c61a381f080c7 0x51e006814703e9 0x93e34382d90d1d) (w 0xbba166c14706a5 0x30c3b442d3828e 0x8d2061c27f03fe 0x51c3424235828e))) (q (q (w 0x460a3801085ab 0xd42170c1470e15 0x51c2aa42e3828e 0x2e60a380b885df) (w 0xefa179c147060d 0x51c18542f7828e 0x45e0a38116860f 0x1242056c1470159)) (q (w 0x51c3a8430b828e 0xc760a383408637 0x1f6a191c1470c71 0x51c1f3432b828e) (w 0xd060a383a68673 0x27a011c1470045 0x51c064409f828e 0x95e0a382568193)))) (q (q (q (w 0x56a136c14704d9 0xc6c1704147828e 0x8041fc415b8462 0x14c0b3833a8403) (w 0xd162ce82250442 0xd4611182250df1 0x88410f82070759 0x90e1218350840f)) (q (w 0x54c18c863b045d 0x16f4112821f0633 0xd9c18c856c86a3 0x89410f83630b7a) (w 0x89410f84a48633 0xe0e146874286a7 0x17041b483530b79 0x113c381846707f2))) (q (q (w 0x17141128221089a 0x8042e043878632 0x1714112822106d6 0x5cc2db42018632) (w 0xbb405e80e7059e 0x1494023828d0236 0x16cc1d681b1033e 0x88410f83870402)) (q (w 0x74c17641738446 0x11440cf828d0403 0x874110821f045e 0x16cc1b78350843b) (w 0x15b40b985d1043a 0x6c42b4818a82e7 0x81c228845b0a4a 0x87c2db822f041e))))) (q (q (q (q (w 0x1742103c2230442 0x114c139819f0706 0x16f41a9846b0c76 0x87c103826d0596) (w 0x17142b681e30442 0x5cc1a285c10632 0x81e0b9859d0486 0x1704103836b0b65)) (q (w 0xdcc0b9c173068a 0xde41b68336840f 0x114423f8313033e 0x87c085822f08ce) (w 0x16cc0b982250442 0xc642e285bd040e 0x67c1b88172833f 0x5cc006858682e7))) (q (q (w 0x67e050824882e7 0x2e2103c6fd03a1 0xb4c26b4087810e 0x174c29c84db024a) (w 0x87633882348173 0x86a10fc0410b19 0x165210dc1b30746 0x53c3c24221801a)) (q (w 0x29c01883db07be 0x8443e6824905ca 0xd643528675042a 0x6e4107810b04d6) (w 0x2f42ff855b00f6 0x3a42d580e10a66 0x165430680d70a2a 0x7ca0a7c173001a)))) (q (q (q (w 0x22c04280cd0622 0x73c16f4085829e 0x83c35282e50e76 0x145407485ab0a66) (w 0x21407080d70f9a 0x9740098234810b 0x21a066c2ab010a 0x82c042808f04ba)) (q (w 0xbc430a4085810a 0x13c405081d8810f 0x23e2ca81b90a66 0x23a06bc1a700a5) (w 0x33404285ab001a 0x1c408d40858d76 0xdbc07f8784811f 0x16540ff842f00a6))) (q (q (w 0x25a066c00d06e6 0x1ae4128409786d6 0x165430681b30116 0x8f404b81ff085e) (w 0x187a04bc0cd0552 0x25c15283a303f2 0x25e05580cd0552 0xbb400382dd052d)) (q (w 0x8d411b819b051a 0x23402385df056e 0x83c22981190126 0x7dc00580130156) (w 0x2e042872f012e 0x2e005877d0b55 0xbb414a82870bbd 0x4c09282350636))))))) (q (q (q (q (q (q (w 0x1344006859504d2 0xb4c005853309e2 0x209c124408d8026 0x2140058533011a) (w 0x14cc0e78110810b 0x2343e68084812f 0x2c29982690016 0x5cc1ed40858442)) (q (w 0x60b98000811b 0x5aa066c1730605 0x5cc0fe40e182e6 0x53e0b9856081ff) (w 0x31a03ac17300e9 0xf408d40c782e6 0x216042845e82d7 0xdfc106816f10f5))) (q (q (w 0x1f340cf4085810a 0x14cc006859509e2 0x21405e80d5007e 0xc1c25e8146807f) (w 0x9342e382b70482 0x2641244085807e 0xc07787cd010a 0x41c05e803f000a)) (q (w 0x14c3e281f4800b 0x171c12b8269012e 0x1400681070b2a 0x17c09f4005817a) (w 0x14cc00d80b1023a 0x16166803f000a 0x76201fc0bd0491 0xacc02fc1f9030e)))) (q (q (q (w 0x41c08040858132 0x3560068330812f 0x2ba077c1070559 0xa3413e40af83ee) (w 0x51e38986268203 0x16142cd82190509 0x5be02988370a02 0x14a0b9c24d0591)) (q (w 0xe8c109418786da 0x7ac04c86b4833f 0x7ae0068588839f 0x205a0cac1950b8d) (w 0x73a0f9c36906e2 0x73e085867502a6 0x152c22f83470665 0xdb41b98367095e))) (q (q (w 0x1c1c2a781cf00a6 0x1d1c00383cc83eb 0x8c41b6836706e6 0x8140fa85d30e0e) (w 0xa0c34e82910366 0x8ac0af81f30882 0x14a0fac1370276 0x1a740d981f5039e)) (q (w 0x8ac09d82830522 0x7d60f98441026e 0x11040af815304fd 0x4dc0f5805303e6) (w 0x92c07e85b883fb 0xbc40f8833b0ba6 0xd9c257854b08be 0x7d40fe836d06e6))))) (q (q (q (q (w 0x7cc220813702be 0xe340dc81ea83eb 0x174c243866b0746 0x57c17881f10216) (w 0x12bc2a181f30882 0x5f409b836708be 0x1820bec1f506da 0x4dc0be81fd801a)) (q (w 0x6e40e7417d83ea 0x14c0fe800d0d3a 0x4dc0fa854302fa 0x1c1a09bc1f30882) (w 0x5dc096417d849e 0x10bc0a981e8825b 0xacc07b805e82ef 0x74c18e41cf8132))) (q (q (w 0x23418283de83e7 0x6e40b08165071a 0x7242d841f5825e 0xbfc0fa41fd8b5e) (w 0x5340fe816102ca 0x121c0cb819902a2 0x42c0ea80070d3e 0x1dc00882ed03fe)) (q (w 0x4c03d81f30356 0x24c078804700ca 0xda412f84408023 0x4ec136827b095e) (w 0x2f40bd86bb01ca 0x28c04e808c80cb 0x1de1ac80f702ca 0xae41d181f90135)))) (q (q (q (w 0x354115840b00ee 0x19ec094812b0276 0x3cc39782d30576 0x5ec05e80650022) (w 0x1cc0838029001a 0xacc1484011804e 0x150c09d809901ee 0x46405580d5004e)) (q (w 0x46006817b0022 0x464032c70702d1 0x74203bc0e70f3e 0x4dc104407b83b6) (w 0xbba013c0270efa 0x440d5802703b6 0x1e414e82348023 0x4400780f5006e))) (q (q (w 0x130c09385028023 0x54c0b38782804f 0x144428981ff00f3 0x1d204ec36f06d6) (w 0x12dc04e8509009e 0x1d608e80990a1a 0x3dc159805f09a9 0x1d4093809d8132)) (q (w 0x33c01c811d004e 0x44014800d02f6 0x3404e817a8073 0x9c09380390232) (w 0x1d6014801101e6 0xbb404f80850a31 0x1d408c800f057e 0xe408d8069007a)))))) (q (q (q (q (q (w 0x9a01ec00d02f6 0x1a6006817b01ee 0xf4034831b0205 0x26400780110052) (w 0xe408d80350232 0x13440938514806b 0x135404484cc8073 0x224288403d86de)) (q (w 0xf4093836f0a32 0x4401483650072 0x6441bb813e807b 0x1ac03840698022) (w 0xc2c049800700d7 0xf4034803905c2 0xd400881910052 0x13140938506806b))) (q (q (w 0x4401480350073 0x4b40e485d2806b 0x8ac118809b0602 0xf6397800d045a) (w 0x64411a815b027d 0xd60088035007a 0x44034c191027d 0x213409b807680e3)) (q (w 0x39c08d856501ce 0x1a840ec40758efa 0x22ec08d80990076 0x64400186a701c6) (w 0x23a01dc00d02f6 0x6440354077909a 0x54093809080d7 0x1dc035811d0162)))) (q (q (q (w 0x1c03a877d0322 0x1dc068803905c2 0xa4038803b06ca 0xd403a80110322) (w 0x146409384d48023 0xee118809a806b 0xa40d3803d0071 0xe600880530036)) (q (w 0x1cbc006874f0d35 0x73c08e403d8fda 0xf401a801b004e 0x14c006817b0052) (w 0x14c0d080390022 0x4402981a70022 0x149c09284c48023 0xd618d8044804f))) (q (q (w 0x20f40ef86b70469 0xa401381a5024a 0xe600881a703da 0x1e940ef86b70069) (w 0x7b40138039034a 0xd60088029034e 0x44006804305a5 0x54c1b485108073)) (q (w 0x2840ff842f03d2 0xa4006817b0242 0x10e01a80530072 0x11611a811f0511) (w 0x44021806b8a4e 0x6cc0d5834a8087 0x2e406381d90a06 0x13ec0bd80a103a6))))) (q (q (q (q (w 0xd402985070a1a 0x1ac0908513001a 0xe402180290022 0x1ac0908507063a) (w 0x10e00880290072 0xe402181af0f99 0x9c18d40398022 0x4401c81ed0052)) (q (w 0x1c62c185368087 0xcc000c0010889 0x22419681510476 0x7a4040819b031a) (w 0x12ec26384d103ce 0xa9c09280a10222 0x7fc217820f08a6 0x14bc19a87c88067))) (q (q (w 0x2240cb82e7031a 0x1a7c01985330a52 0x83c0ff847908a6 0xa34038878d016a) (w 0x95c02182ed05c2 0x14c01c81ed004e 0x5ec0148011006a 0xf4428d4011801a)) (q (w 0xce04c81e8804f 0xd609d813903c1 0x32201cc3810a65 0x10e16c82c70452) (w 0x1c61db83b30361 0xbdc11a80b300c1 0x1e7a030c2ed053a 0x50401a406580ca)))) (q (q (q (w 0x182c3448618806b 0x5b402940758c2a 0x20613c83f880ef 0x1092042c2c50985) (w 0x1e32047c1bb01fe 0x41c08680ef05a6 0xce2048c20f0d4a 0xcf2049c2d701fa)) (q (w 0x208204dc30b015a 0x63c0c3409d84d2 0x42c33a809c813f 0x5c400b82de813b) (w 0x3410786a5026a 0x1b416f4017820e 0x16342c585850b26 0x5e0068369002e))) (q (q (w 0x9a42cf809105bd 0x1b60068059013a 0xc7405e878d0581 0x5f4126830b0592) (w 0x1b41b88053020e 0x2f41954017802e 0x41c0be824901de 0x1774062850880db)) (q (w 0xe140d384c88123 0x2bc157807300a6 0x162039c20f0d4a 0xdbc00b409d801a) (w 0x1af433b8090802f 0xa8417640918d46 0x5e00880168147 0x9fa056c00d04d9))))))))) (q (q (q (q (q (q (q (q (w 0x42414040b382ce 0x63c1b5858a8173 0x3260068040818f 0x1f40eb808f021d) (w 0xbe413282490d4a 0x1e4029408f841e 0x40aa407983fe 0x63a000c0a7014a)) (q (w 0x1612053c0530172 0x29a05cc00d04d2 0x161400b85a706da 0x4c40c340a7801a) (w 0x29e1b585a1014e 0x33e006826900b1 0x346083817d060d 0x9a415a809f0b15))) (q (q (w 0xdac00680cf01a2 0x1cc0368186813f 0x44053836b013e 0x154185875a80db) (w 0x1240b7405584ae 0x140431480bf0982 0x15405c8269106e 0x1b40ff869f04ae)) (q (w 0x441b98053001a 0xcac134803e8093 0x220a01fc00d0346 0x6f43cb804d034e) (w 0x1241ba81070492 0xfe01f801700da 0xfc13483550b29 0x5c00680b5091a)))) (q (q (q (w 0xb6417040178022 0x1f64087403f802e 0x14c077878d04d2 0x5c08381af0352) (w 0x34024820f0d4a 0x6bc0f64049807e 0x41c00b803f0092 0x16ac04485ae802f)) (q (w 0x274047403f8b4e 0x14c134853f0b26 0x1b412480b906e6 0x922024c097001a) (w 0x5c024404d84d2 0x68a024c01104ae 0x51202ac00d04d2 0x15400f80af010a))) (q (q (w 0x12400b810705a6 0x7e008820f0d4a 0x5c00f80970099 0x1ce167831c80ab) (w 0x162c107845b09fe 0x3402a85930b1a 0x7c04b804900da 0x48c2c54085802e)) (q (w 0x3404280550b1a 0x7c024801700da 0x175404885e4803f 0x7e008801e8093) (w 0x16142c6818506f9 0xd94006808500aa 0x5e0088017003e 0x16e428382d9058d))))) (q (q (q (q (w 0x8ac05e80cb017e 0x442cf804d0452 0x5e00680170b12 0x9ec05e80a90231) (w 0xfcc3d0849a803f 0x11040db854280ab 0x2ac200811880db 0x7fc21780eb00da)) (q (w 0xc8c0a186fa810b 0x2160428052811f 0x2ca024c0490b41 0xdcc029836f085a) (w 0x12dc06284c88123 0x224297409789ae 0x27e00b85370a66 0x171c053c1170401))) (q (q (w 0xec05340a98112 0x2a42df82e28157 0x213c3c240a98156 0xfc0ff842f003e) (w 0x2be1b980530157 0x2462cf80910b85 0x24405cc2d50401 0xb3c08981ee8123)) (q (w 0x170c0d380a30496 0x8c42cf85b90b6a 0x24c0558053014e 0x244107845b013e) (w 0x8601082b08123 0xffc0cc40918122 0x28e0ff869f0166 0xa02048c0a90121)))) (q (q (q (w 0x123401c40a78f1a 0xc1c01cc017016a 0x13e2054c0170a4e 0x14e4293825702f2) (w 0xb4c05340b38a56 0xdb40bc805309f2 0x14ac01c80b30a4e 0x148c29785390152)) (q (w 0xe943624039802e 0x16ac2d885a70b5e 0xf74151821c8153 0x14c0a988430c26) (w 0x2a40dc878506da 0x12340ff842f001a 0x2ce0858487016a 0x3c009806d030d))) (q (q (w 0x7fc21780b30012 0xbf4048830700db 0x17ca036c09100da 0x2ce2d786270176) (w 0xdc016835f0685 0xc07a805d0e72 0xdb4042808f027e 0x4fa001c2eb0072)) (q (w 0xe4003836d00c2 0x244036836b0006 0x1b3c37387608007 0x2bc016c5230a5e) (w 0x9b40858487002e 0x4fa01bc00d097a 0x27c1b98257037e 0x1ac25c4037806e)))))) (q (q (q (q (q (w 0xc9c1eb82930073 0x14bc29b85310a52 0xa4c129405d8a66 0x1b60a980a280c3) (w 0x19e42a58061095d 0x1543a78327002a 0x14c1868105034e 0x1aec05480ab0372)) (q (w 0x2d424684bd04da 0xdc02e810b090e 0x10a00ac017001a 0xf7416182a301a6) (w 0x9b42d381b9027a 0x1834308860b0c26 0x42c24384bd002a 0x5c006803700ba))) (q (q (w 0x168403084c2802b 0x1fb428a40438b62 0x17bc310845f018a 0x2ca005c00b0b56) (w 0x116c01e802701b6 0x12740ff83ef041e 0x1740558053016a 0xf600a8017006e)) (q (w 0x1d40058089028d 0xfbc107845b0e9e 0x2d424e847903fe 0xf400382ed051a) (w 0x5c01b805d002a 0x2c03680528017 0xf4003803f063a 0x184a005c037002a)))) (q (q (q (w 0x2c306860b04fa 0xdc00382ed051a 0x16fa005c03d002a 0x2c2e385cf0112) (w 0x8c001c0910006 0xd9c03c85c28017 0x562cf85bf06c2 0xa005c0030016)) (q (w 0x1c170403786c2 0xb41b280ad007b 0x12f400b810b090e 0x64c019811c805b) (w 0x6bc0618329008e 0x10bc34f836700a6 0x34016836503fe 0x540058003006e))) (q (q (w 0x72404d40038006 0x2e00b80930a72 0x24c29c80250071 0x14cc291800b0a52) (w 0x2e00b85310a6e 0x14e4062825709f1 0x1e2c16f40158172 0x804035828d039a)) (q (w 0x14ac10784530a62 0x2c29580150a52 0x7fc1f780b5093a 0x148c298820f08b6) (w 0x56429c402d802e 0x14ac00a8529005a 0x14c429985230016 0x7fc1f7820f08b6))))) (q (q (q (q (w 0x80c38180b5093a 0x5d4029400b802e 0xb60c88374802b 0x1bc2019c19d00a5) (w 0x1eec02940378322 0xfe0c8834a8073 0x70a02ac11500a5 0x6c02940618322)) (q (w 0x14e1b780028037 0xa035c3690005 0x7cc261406d85be 0x24c2d182df07f6) (w 0x14c2d485ab0b42 0x1ac001820f08a6 0x8dc19281ca80eb 0x7cc267807105f6))) (q (q (w 0x7c2ee86150bda 0x1e140a5806d047e 0x114c05a847900a6 0x2c0ff842f041e) (w 0x24c03a806b0006 0x1c6011806b0042 0x170c180801f00d9 0x8ac009859f0a4e)) (q (w 0x7fc2178071045a 0x5e006806b002e 0x1c62d582710985 0x1c403ac30b0639) (w 0x16c42d480530b42 0x72038c06b002e 0x130c0218293065a 0xc3c107845301ae)))) (q (q (q (w 0x1ac2d480530b42 0x7600180170b5e 0x100c0b1813303f1 0x8e42318413003a) (w 0x168c0fd824b036a 0x16841a381c900e2 0x16c42d485af0b56 0x1c0c05a847900a6)) (q (w 0xc00b830f0406 0x72430d401d80d6 0x10bc16f801f0c32 0xc005801703fe) (w 0xda005c01d00d6 0xc16f82b100ea 0xde1698068803f 0x33418f404380da))) (q (q (w 0xcb4197851301b2 0x186c15381f90086 0x155c30c86150bda 0x1ac00b80b5093a) (w 0xc72021c01f003a 0x19640278097000e 0x1b402180370092 0x14c00e800b003e)) (q (w 0x116c05a849d0406 0x7fc1f7869f041e 0xc1b1801700d6 0x8b40e482f48007) (w 0x2e2e985cf0456 0x1302001c0170006 0xdac2c5829f03e6 0x16542c883270b12))))))) (q (q (q (q (q (q (w 0x5e001800d0b32 0xc04e8589060d 0x5e42c6401d801a 0x27400b859b003a) (w 0xc0d185010b0a 0x8200bc361001a 0x760018017013a 0x86412987e90e1d)) (q (w 0x1654193801d0b36 0x16440d185010b0a 0x2d424e85930b32 0x76001800d002e) (w 0xc00685890045 0x166c062821e803f 0xfbc04e801d003e 0x83c0ff849d08b6))) (q (q (w 0x161400b8593016a 0x3400181a30a02 0x98200ec369002f 0x804260828d009e) (w 0x3242c6824b03e6 0xb7c1b788370b16 0x2742c980170b12 0x7e001800d003a)) (q (w 0x1302010c36f002d 0x1624012806300e6 0x68c28082190b26 0x166c010858b001a) (w 0x5c2c28595003e 0xd8c0068003003a 0x86c0f24003802e 0x5e0ff81f9085e)))) (q (q (q (w 0xa00ec0870c19 0x14001401f83ee 0x861ab826e800b 0x14e2011c20d0005) (w 0x54001402583e2 0xde0748002802b 0xa021c0dd0005 0x38c001404981ce)) (q (w 0x14e06f8002809f 0xa031c2090005 0x1dc001406b8416 0x1c63ae800280db) (w 0xa039c01f01c1 0x1df400140758eca 0x1e636f800280ef 0x53a042c4610005))) (q (q (w 0x574001401f803e 0x23e1a68002810f 0xa01fc03f0005 0xd740014091869e) (w 0x25e3a980028127 0xa04dc1490005 0x154001409d86fe 0x186030800280ab)) (q (w 0xa00dc01b0005 0x194001409f8d4e 0x1fc1ad83908007 0xbd2032c0a500fa) (w 0xc24308407d849a 0x16440f8859a80ff 0x16340e3858a8147 0x8403140a58b22))))) (q (q (q (q (w 0xcc011402180e2 0x14bc01285308067 0x14a40e3852a804b 0x162a038c52f0a62) (w 0x164c280859b0ad6 0x1652054c58d0346 0x14ca051c5930146 0x7e403f4025804a)) (q (w 0x24c39682a30716 0xb5c13783cd0746 0x9203fc10b090e 0x9603f80a3009a) (w 0x1b40af80bd07e2 0x164a036c0150066 0x2f41248269014a 0x1b4117847f00e2))) (q (q (w 0xcc0af8015038a 0xb5c1038062802b 0xde0198015006e 0x164c2cd813d0b29) (w 0x96404a40638b32 0x60c03180fb01f2 0x23403983f50302 0x754012812f0062)) (q (w 0x19400c808f0286 0xff405e810f0492 0x121c10786a5016a 0x9c00a81870216) (w 0x1740198043006e 0xfc40c381c5006e 0x5402a80208033 0x1340544015830e)))) (q (q (q (w 0x83c22d8033017a 0x5400c81c5030e 0x7140c3801500ba 0x99c3f0401587e2) (w 0x1f416b83cd067a 0x7140c384bd049a 0xb6c01c4019802a 0x62404383cb10de)) (q (w 0x92404c809b000e 0x9a40544021817a 0x83c22d82490042 0x71400c8033017a) (w 0x8600a8187097a 0xa8c14783a30381 0x14a4295817f0316 0x541f880050042))) (q (q (w 0x1234107845b097a 0xcc05e8019016a 0x6c00881c5030e 0x19a00ac2df001a) (w 0x162c2c685010182 0x6629085930b36 0x86047834100d5 0x19d40f280ed03b1)) (q (w 0x1e401040258216 0xfc0ee887c8043 0x96c27a40278286 0x612280008063) (w 0xce1178683032d 0x924050836b09cd 0x8405e8015031e 0xdac022878c806f)))))) (q (q (q (q (q (w 0x14bc11786830ef6 0x31a01bc015006e 0x8400a8521017a 0x20e41244037806e) (w 0x418a4039817a 0x18ec2ad801d094a 0x13ba00ec153045e 0x18ec1b2801d0062)) (q (w 0x924050818f045e 0x83c352810f00a2 0xdc01c8153017a 0x95200ec0150042) (w 0x17742a487410002 0x18ec01c8153003a 0x144124818f045e 0xdc10786a5021e))) (q (q (w 0x600a8021017a 0x5400082810a5d 0x11c080828a803b 0x14cc1fc8247003a) (w 0x1b3c117847f06ca 0x14c412a82370a72 0x42978153006e 0x6bc3c54031802a)) (q (w 0x7201fc0150502 0x14a401f85330102 0x1b3c117847f0062 0xdc29882550a72) (w 0x54000852f02a6 0x184045807a8003 0x23c0af827e803b 0x760a9801d004e)))) (q (q (q (w 0x2f412480a109da 0x742974031802a 0x5401080010062 0x23a000c059006e) (w 0x7600a80270646 0xda400e83630001 0xda4000401d8002 0x8c0af80328043)) (q (w 0x83c352810f017a 0xc743c64023802a 0x178c43b8263059e 0x74011805b0bca) (w 0x41b180150042 0x14cc13884b88047 0x14c429c8529008a 0x8c010801d0063))) (q (q (w 0x41b7800106c6 0x1d4000c011001a 0x14c027869a803b 0x86000800d003a) (w 0x74010804901d5 0x4c400a40018002 0x860bb81fe803b 0x6200ec2690039)) (q (w 0x140200cc0410346 0x1040d1858d10ca 0x2c409b80028047 0x93403b82f3010a) (w 0x5ac01540038092 0x5ca015c04905d2 0xba019c0010616 0xbe0008307000e))))) (q (q (q (q (w 0x6b2013c0270561 0xac201bc02f06c6 0xdc01680010122 0x176a017c02f002a) (w 0x540ff813102ee 0xc1a01fc0a1006f 0x11405340438002 0xfe00a803f0a5e)) (q (w 0x163428080c1031d 0xfc290858b0346 0x3400a80290086 0x75c19f402986d2) (w 0x15c028801f0756 0x177c0ec81bd0492 0x742f185dd0bca 0x54014802f04d2))) (q (q (w 0x164a00ec00106c6 0x1c042c5859b0046 0xa4017800d003a 0xd8c0188001002a) (w 0xda00ec029005e 0xbc000801904d2 0x66006801d0052 0x14bc29b8153002d)) (q (w 0x7425e80190a42 0x3400080150052 0x9a00cc36f002f 0x5c1b5801506ca) (w 0x7e1b58016803b 0x782010c0210029 0xe4012809d0366 0x9a4010801f097a)))) (q (q (q (w 0x6400e8001002a 0xd940448004803f 0x400f852f0a6e 0xa6a00fc019002e) (w 0x14168837b033e 0x3402083650b1a 0x14041b584bd0b26 0x166c10186bd0346)) (q (w 0x6400e801f0a42 0x160068001002e 0xca006c0010055 0xc7403440178092) (w 0xdbc00b8007800e 0x5e000801506c6 0xdac1b08003000d 0xf2001c001002a))) (q (q (w 0x400a802d001a 0x2e40418034800f 0x5c0018007013e 0x44002800100ee) (w 0x2001c0090003 0x89c00040058456 0x260078000800f 0x2006c0130001)) (q (w 0x8c4000400f8452 0x3405b82b68027 0x78c00380050006 0xf2200bc00103d6) (w 0x17c1d1800b0126 0xec15b809903f2 0x400981e306d2 0x5c0378007000a)))))))) (q (q (q (q (w 0x2e004800d0006 0xc5c14082770579 0x119c22f85b50076 0x2c2df81530216) (w 0x3400480030002 0xc004801700de 0x2e00b801b001a 0x16d400886f30261)) (q (w 0x149c0008007000a 0x1bcc0de40138002 0x1c00280110a4e 0xfc400540118002) (w 0xa042df40138026 0x2c009806f06c6 0xc00680090002 0x46c1678348802f))) (q (q (w 0x5c0238157042e 0x16e4125820f08b6 0x170c2da8013012e 0xc004800b06c2) (w 0x3c0028001001a 0x9d4002c0130036 0xa2c14c83208017 0x149c00880470096)) (q (w 0x1c00180050002 0x179c1194011801e 0x65401d83270502 0x44037836f0b7e) (w 0x40078007000a 0x24006800b0006 0x2a 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h55 h59 h61 h80 h94 h95 h96 h107 h108 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1471 u31 31) u61 61),Z3462,Z4146⟩,⟨(R u1 Z423 1),(R Z1984 u55 55),Z3832,(R u1 Z423 1)⟩,⟨(R (R Z720 u80 80) u94 94),(R u34 (R u18 Z2557 18) 34),Z3944,(R (R Z720 u80 80) u94 94)⟩,⟨(R u18 Z1081 18),(R (R Z2884 u24 24) u55 55),(R Z4032 u124 124),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1666 1) 34),Z3542,Z4164⟩,⟨Z518,(R Z2060 u100 100),Z3875,Z518⟩,⟨Z778,(R u119 Z2639 119),Z3964,Z778⟩,⟨(R u119 (R u88 Z1165 88) 119),(R (R Z2964 u123 123) u125 125),Z4053,(R u119 (R u88 Z1165 88) 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u107 Z1792 107),Z3639,(R u65 Z238 65)⟩,⟨Z622,(R Z2302 u61 61),Z3901,Z622⟩,⟨(R u82 Z903 82),(R u119 Z2739 119),Z3984,(R u82 Z903 82)⟩,⟨Z1265,(R Z3200 u61 61),Z4093,Z1265⟩⟩,⟨⟨Z333,(R u34 Z1906 34),Z3763,Z333⟩,⟨Z657,(R u112 Z2371 112),(R Z3923 u76 76),Z657⟩,⟨Z1025,(R u127 (R u119 Z2834 119) 127),Z4012,Z1025⟩,⟨(R u92 (R u82 Z1329 82) 92),Z3325,Z4111,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3467,Z4152⟩,⟨(R u65 Z447 65),(R u119 Z2003 119),Z3839,(R u65 Z447 65)⟩,⟨Z735,(R u98 (R u82 Z2583 82) 98),Z3949,Z735⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2922,Z4037,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨Z146,(R u98 (R u65 Z1692 65) 98),Z3574,Z146⟩,⟨Z550,(R u107 Z2106 107),Z3881,Z550⟩,⟨(R (R Z801 u32 32) u48 48),Z2655,Z3969,(R (R Z801 u32 32) u48 48)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2977,Z4060,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨Z303,Z1854,Z3670,Z303⟩,⟨Z632,(R (R Z2325 u111 111) u125 125),Z3908,Z632⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2762,Z3993,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨Z1274,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4097,Z1274⟩⟩,⟨⟨Z341,(R u98 Z1942 98),Z3789,Z341⟩,⟨Z663,(R u63 Z2402 63),(R Z3930 u76 76),Z663⟩,⟨Z1039,(R u127 (R u119 Z2843 119) 127),Z4017,Z1039⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z3333,Z4126,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1506,Z3496,(R Z4156 u124 124)⟩,⟨Z460,Z2017,Z3861,Z460⟩,⟨(R Z749 u31 31),Z2598,Z3955,(R Z749 u31 31)⟩,⟨Z1129,(R (R Z2938 u59 59) u61 61),Z4044,Z1129⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1731 98),Z3589,(R u1 Z206 1)⟩,⟨(R u107 Z556 107),(R u108 (R u107 Z2198 107) 108),Z3885,(R u107 Z556 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2699 u84 84) u100 100) u124 124),Z3976,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z3017 u106 106) u124 124),Z4064,(R u88 (R Z1231 u84 84) 88)⟩⟩,⟨⟨Z314,Z1886,Z3684,Z314⟩,⟨Z647,Z2339,Z3914,Z647⟩,⟨Z934,Z2787,Z4004,Z934⟩,⟨Z1285,(R u63 Z3235 63),Z4101,Z1285⟩⟩,⟨⟨Z349,(R u98 Z1949 98),Z3805,Z349⟩,⟨Z669,Z2499,(R Z3936 u76 76),Z669⟩,⟨Z1058,(R u127 (R u119 Z2850 119) 127),Z4022,Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),Z3341,Z4130,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1510,Z3536,(R Z4160 u124 124)⟩,⟨Z512,(R u112 Z2046 112),Z3866,Z512⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2620 u55 55) u59 59),(R Z3959 u124 124),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R Z2960 u123 123) u125 125),(R Z4048 u124 124),(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1768 u43 43),Z3596,(R u65 Z231 65)⟩,⟨(R (R Z588 u28 28) u44 44),Z2276,Z3897,(R (R Z588 u28 28) u44 44)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2722 u55 55) u61 61),Z3980,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1248,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4084,Z1248⟩⟩,⟨⟨Z318,Z1898,Z3738,Z318⟩,⟨Z652,(R u112 Z2359 112),(R Z3918 u76 76),Z652⟩,⟨Z961,Z2794,Z4008,Z961⟩,⟨(R u18 Z1297 18),(R u63 Z3269 63),Z4107,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z401 u80 80),Z1971,Z3826,(R Z401 u80 80)⟩,⟨Z692,Z2537,Z3940,Z692⟩,⟨Z1070,Z2871,Z4028,Z1070⟩,⟨Z1455,Z3437,Z4142,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1473 u31 31) u61 61),Z3463,Z4147⟩,⟨(R u65 Z437 65),(R u119 Z1987 119),Z3833,(R u65 Z437 65)⟩,⟨(R (R Z721 u80 80) u94 94),(R u34 (R u18 Z2560 18) 34),Z3945,(R (R Z721 u80 80) u94 94)⟩,⟨(R u18 Z1082 18),(R u119 (R u88 Z2889 88) 119),Z4033,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1668 1) 34),Z3543,(R Z4165 u124 124)⟩,⟨Z520,Z2064,Z3876,Z520⟩,⟨Z779,(R Z2644 u123 123),Z3965,Z779⟩,⟨(R u119 Z1174 119),Z2965,Z4055,(R u119 Z1174 119)⟩⟩,⟨⟨Z283,(R Z1795 u100 100),Z3641,Z283⟩,⟨Z627,Z2309,Z3902,Z627⟩,⟨(R u82 Z910 82),(R Z2751 u125 125),Z3986,(R u82 Z910 82)⟩,⟨Z1267,(R Z3201 u61 61),Z4094,Z1267⟩⟩,⟨⟨Z334,(R u98 Z1932 98),Z3773,Z334⟩,⟨Z658,(R Z2380 u106 106),(R Z3924 u76 76),Z658⟩,⟨Z1027,(R u127 (R u119 Z2837 119) 127),(R Z4013 u124 124),Z1027⟩,⟨Z1341,Z3327,(R Z4112 u124 124),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3469,Z4153⟩,⟨(R u65 Z449 65),(R Z2006 u111 111),Z3841,(R u65 Z449 65)⟩,⟨(R Z745 u31 31),(R u98 (R u82 Z2586 82) 98),Z3951,(R Z745 u31 31)⟩,⟨(R u82 Z1109 82),(R (R Z2933 u59 59) u61 61),Z4038,(R u82 Z1109 82)⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1694 65) 98),Z3575,Z159⟩,⟨(R u107 Z551 107),Z2109,Z3882,(R u107 Z551 107)⟩,⟨Z830,Z2656,Z3971,Z830⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2978,Z4061,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨Z308,Z1866,Z3680,Z308⟩,⟨Z634,(R (R Z2326 u111 111) u125 125),Z3911,Z634⟩,⟨Z917,Z2767,Z3994,Z917⟩,⟨Z1277,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4098,Z1277⟩⟩,⟨⟨Z343,(R u98 Z1943 98),Z3791,Z343⟩,⟨Z664,(R u112 (R u108 Z2472 108) 112),(R Z3933 u76 76),Z664⟩,⟨Z1044,(R u127 (R u119 Z2846 119) 127),Z4018,Z1044⟩,⟨(R (R Z1367 u31 31) u59 59),Z3335,Z4127,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1507,Z3498,Z4157⟩,⟨Z472,Z2021,Z3862,Z472⟩,⟨(R Z750 u31 31),(R (R Z2615 u55 55) u59 59),Z3956,(R Z750 u31 31)⟩,⟨Z1141,Z2948,Z4045,Z1141⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1740 98),Z3591,(R u1 Z212 1)⟩,⟨(R u107 Z557 107),(R u108 (R u107 Z2200 107) 108),Z3886,(R u107 Z557 107)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2707,Z3977,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1235,(R (R Z3092 u44 44) u59 59),Z4079,Z1235⟩⟩,⟨⟨Z315,Z1887,Z3686,Z315⟩,⟨Z648,Z2349,Z3915,Z648⟩,⟨Z935,Z2788,Z4005,Z935⟩,⟨Z1286,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4102,Z1286⟩⟩,⟨⟨Z353,Z1955,Z3806,Z353⟩,⟨Z671,Z2511,(R Z3937 u76 76),Z671⟩,⟨Z1063,(R u127 (R u119 Z2852 119) 127),Z4024,Z1063⟩,⟨(R u96 (R u92 Z1421 92) 96),Z3392,(R Z4131 u124 124),(R u96 (R u92 Z1421 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1520,Z3538,Z4161⟩,⟨Z513,(R u112 Z2051 112),Z3868,Z513⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u119 Z2632 119),Z3960,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2961 u123 123) u125 125),Z4049,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1770 u43 43),Z3613,(R u65 Z232 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2297 u61 61),Z3898,(R (R Z590 u28 28) u44 44)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2724 u55 55) u61 61),Z3981,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1259,Z3177,Z4090,Z1259⟩⟩,⟨⟨Z320,Z1901,Z3739,Z320⟩,⟨Z653,Z2363,(R Z3919 u76 76),Z653⟩,⟨Z963,Z2799,Z4009,Z963⟩,⟨(R u92 (R u82 Z1316 82) 92),Z3317,Z4108,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨Z406,(R Z1979 u55 55),Z3828,Z406⟩,⟨Z695,Z2538,Z3941,Z695⟩,⟨Z1072,(R Z2880 u55 55),Z4029,Z1072⟩,⟨Z1464,Z3439,Z4143,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1490,Z3464,Z4148⟩,⟨(R u65 Z443 65),(R u119 Z1994 119),Z3835,(R u65 Z443 65)⟩,⟨(R (R Z723 u80 80) u94 94),(R u34 (R u18 Z2561 18) 34),Z3947,(R (R Z723 u80 80) u94 94)⟩,⟨(R u18 Z1083 18),(R u88 Z2901 88),Z4034,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1669 1) 34),Z3560,Z4166⟩,⟨Z524,(R u107 Z2102 107),Z3879,Z524⟩,⟨Z782,Z2647,Z3967,Z782⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2966,Z4058,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1802 34),Z3644,(R Z296 u66 66)⟩,⟨Z628,(R (R Z2323 u111 111) u125 125),Z3905,Z628⟩,⟨(R u82 Z912 82),Z2753,Z3990,(R u82 Z912 82)⟩,⟨Z1268,Z3220,Z4095,Z1268⟩⟩,⟨⟨Z335,(R u98 Z1936 98),Z3774,Z335⟩,⟨Z659,(R u63 Z2396 63),(R Z3927 u76 76),Z659⟩,⟨Z1037,(R u127 (R u119 Z2840 119) 127),(R Z4014 u124 124),Z1037⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3328,Z4113,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3488,Z4154⟩,⟨(R u65 Z450 65),Z2011,Z3858,(R u65 Z450 65)⟩,⟨(R Z747 u31 31),(R u98 (R u82 Z2587 82) 98),Z3953,(R Z747 u31 31)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z2934 u59 59) u61 61),Z4040,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R u98 (R u65 Z1695 65) 98),Z3577,(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R u107 Z554 107),(R Z2115 u106 106),Z3883,(R u107 Z554 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2664,Z3974,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2998,Z4062,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨Z309,Z1874,Z3682,Z309⟩,⟨Z645,(R (R Z2328 u111 111) u125 125),Z3912,Z645⟩,⟨Z922,Z2768,Z3997,Z922⟩,⟨Z1280,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4099 u124 124),Z1280⟩⟩,⟨⟨Z344,(R u98 Z1944 98),Z3801,Z344⟩,⟨Z665,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R Z3934 u76 76),Z665⟩,⟨Z1051,(R u127 (R u119 Z2847 119) 127),Z4020,Z1051⟩,⟨(R u92 Z1369 92),Z3337,Z4128,(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1508,Z3506,Z4158⟩,⟨(R Z483 u2 2),(R u112 Z2039 112),Z3863,(R Z483 u2 2)⟩,⟨Z761,(R (R Z2616 u55 55) u59 59),Z3957,Z761⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2958,Z4046,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106),Z3594,(R u65 Z221 65)⟩,⟨(R u107 Z558 107),(R u108 (R u107 Z2205 107) 108),(R Z3895 u76 76),(R u107 Z558 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2710,Z3978,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1236,(R (R Z3093 u28 28) u59 59),Z4080,Z1236⟩⟩,⟨⟨Z316,Z1892,Z3733,Z316⟩,⟨Z650,(R u112 Z2357 112),(R Z3916 u124 124),Z650⟩,⟨Z941,Z2789,Z4006,Z941⟩,⟨Z1288,(R u63 Z3265 63),Z4104,Z1288⟩⟩,⟨⟨(R Z377 u24 24),Z1958,Z3809,(R Z377 u24 24)⟩,⟨Z676,Z2512,(R (R Z3938 u76 76) u124 124),Z676⟩,⟨Z1064,(R u119 Z2855 119),Z4026,Z1064⟩,⟨(R (R u92 (R (R Z1444 u76 76) u84 84) 92) u124 124),Z3412,Z4132,(R (R u92 (R (R Z1444 u76 76) u84 84) 92) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1659,Z3539,Z4162⟩,⟨Z515,(R u112 Z2052 112),Z3873,Z515⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u119 Z2633 119),Z3962,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u119 (R u88 Z1159 88) 119),(R Z2962 u123 123),Z4051,(R u119 (R u88 Z1159 88) 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u107 Z1789 107),Z3620,(R u65 Z233 65)⟩,⟨Z618,(R Z2299 u61 61),Z3899,Z618⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2726 u55 55) u61 61),Z3982,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1260,(R Z3198 u61 61),Z4091,Z1260⟩⟩,⟨⟨Z328,Z1903,Z3741,Z328⟩,⟨Z654,(R u112 Z2369 112),(R Z3921 u76 76),Z654⟩,⟨(R Z966 u84 84),Z2802,Z4010,(R Z966 u84 84)⟩,⟨(R u82 Z1323 82),Z3318,Z4109,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1982 u55 55),Z3829,(R u1 Z420 1)⟩,⟨(R (R Z718 u80 80) u94 94),Z2539,Z3942,(R (R Z718 u80 80) u94 94)⟩,⟨Z1074,(R (R Z2881 u24 24) u55 55),Z4030,Z1074⟩,⟨(R (R Z1469 u31 31) u61 61),Z3451,Z4144,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1494 u94 94) u95 95),Z3465,(R Z4150 u124 124)⟩,⟨(R u65 Z446 65),(R u119 Z1996 119),Z3837,(R u65 Z446 65)⟩,⟨Z724,(R u98 (R u82 Z2577 82) 98),Z3948,Z724⟩,⟨(R u18 Z1094 18),Z2912,Z4036,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1689 65) 98),Z3572,(R Z4167 u124 124)⟩,⟨Z529,(R u107 Z2103 107),Z3880,Z529⟩,⟨Z788,Z2652,Z3968,Z788⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2969,Z4059,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨Z300,Z1852,Z3649,Z300⟩,⟨Z630,(R Z2324 u111 111),Z3906,Z630⟩,⟨(R u82 Z914 82),Z2755,Z3992,(R u82 Z914 82)⟩,⟨Z1273,(R (R Z3224 u125 125) u128 128),Z4096,Z1273⟩⟩,⟨⟨Z340,(R u98 Z1937 98),Z3787,Z340⟩,⟨Z660,(R u63 Z2398 63),(R Z3928 u76 76),Z660⟩,⟨Z1038,(R u127 (R u119 Z2841 119) 127),Z4016,Z1038⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z3331,Z4125,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1499 u95 95) u125 125),Z3495,Z4155⟩,⟨(R u65 Z452 65),Z2014,Z3860,(R u65 Z452 65)⟩,⟨(R Z748 u31 31),Z2594,Z3954,(R Z748 u31 31)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z2935 u59 59) u61 61),Z4043,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨Z194,(R u34 (R Z1729 u2 2) 34),Z3579,Z194⟩,⟨Z555,(R u34 Z2135 34),Z3884,Z555⟩,⟨(R u18 (R u1 Z836 1) 18),Z2665,Z3975,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z3015 u106 106) u124 124),(R Z4063 u124 124),(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨Z310,Z1880,Z3683,Z310⟩,⟨Z646,Z2329,Z3913,Z646⟩,⟨Z926,Z2778,Z3998,Z926⟩,⟨Z1282,(R (R Z3229 u94 94) u128 128),(R Z4100 u124 124),Z1282⟩⟩,⟨⟨Z346,(R u98 Z1948 98),Z3803,Z346⟩,⟨Z666,Z2488,(R Z3935 u76 76),Z666⟩,⟨Z1057,(R u127 (R u119 Z2849 119) 127),Z4021,Z1057⟩,⟨(R u92 Z1370 92),Z3339,Z4129,(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨Z88,Z1509,Z3524,Z4159⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u112 Z2045 112),Z3864,(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z2619 u55 55) u59 59),Z3958,(R (R Z771 u80 80) u95 95)⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R Z2959 u123 123) u125 125),Z4047,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1746,Z3595,(R u65 Z225 65)⟩,⟨(R Z559 u76 76),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3896,(R Z559 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2721 u55 55) u61 61),(R Z3979 u124 124),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1247,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4083,Z1247⟩⟩,⟨⟨Z317,Z1893,Z3735,Z317⟩,⟨Z651,(R u112 Z2358 112),Z3917,Z651⟩,⟨Z960,Z2793,Z4007,Z960⟩,⟨(R u18 Z1293 18),(R u63 Z3266 63),Z4106,(R u18 Z1293 18)⟩⟩,⟨⟨(R u88 Z389 88),Z1965,Z3810,(R u88 Z389 88)⟩,⟨Z688,Z2525,(R Z3939 u76 76),Z688⟩,⟨Z1069,Z2859,Z4027,Z1069⟩,⟨Z1447,Z3432,Z4141,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1663 1) 34),Z3540,(R Z4163 u124 124)⟩,⟨Z517,(R u112 Z2057 112),Z3874,Z517⟩,⟨(R (R Z776 u95 95) u111 111),Z2636,Z3963,(R (R Z776 u95 95) u111 111)⟩,⟨(R u119 (R u88 Z1162 88) 119),(R Z2963 u125 125),Z4052,(R u119 (R u88 Z1162 88) 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z1790 107),Z3632,(R u65 Z237 65)⟩,⟨Z621,(R Z2300 u61 61),Z3900,Z621⟩,⟨(R u82 Z902 82),(R u119 Z2738 119),Z3983,(R u82 Z902 82)⟩,⟨Z1262,(R Z3199 u61 61),Z4092,Z1262⟩⟩,⟨⟨Z331,Z1905,Z3756,Z331⟩,⟨Z656,(R u112 Z2370 112),(R Z3922 u76 76),Z656⟩,⟨Z1023,Z2805,Z4011,Z1023⟩,⟨(R u92 (R u82 Z1328 82) 92),Z3319,Z4110,(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1983 u55 55),Z3830,(R u1 Z421 1)⟩,⟨(R Z719 u80 80),(R u34 (R u18 Z2551 18) 34),Z3943,(R Z719 u80 80)⟩,⟨Z1076,(R (R Z2883 u24 24) u55 55),Z4031,Z1076⟩,⟨(R (R Z1470 u31 31) u61 61),Z3460,Z4145,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
