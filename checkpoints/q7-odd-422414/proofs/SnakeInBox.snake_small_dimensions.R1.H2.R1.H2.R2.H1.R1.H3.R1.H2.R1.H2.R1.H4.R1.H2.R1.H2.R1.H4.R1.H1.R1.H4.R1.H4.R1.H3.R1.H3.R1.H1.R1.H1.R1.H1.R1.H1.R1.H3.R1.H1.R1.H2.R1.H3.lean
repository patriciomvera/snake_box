import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2577754 : Store4 := (node (node (node (node (node (lf 155655) (lf 15637749927) (lf 14027432081) (lf 8255332411)) (node (lf 1140973575) (lf 864788446778294416) (lf 6241804363) (lf 3318163)) (node (lf 100065692762246) (lf 549472143847800858) (lf 128108608643271) (lf 10469998620)) (node (lf 6509830169) (lf 1026937276964864194) (lf 132506789224625) (lf 12885729344))) (node (node (lf 2617434119) (lf 129205167022219) (lf 942163) (lf 1007735)) (node (lf 114909770817673) (lf 133603213631667) (lf 8389369885) (lf 100065222246416)) (node (lf 972865490711117960) (lf 68723839311931) (lf 136905372803241) (lf 16107462768)) (node (lf 123705863905425) (lf 13490512009) (lf 138005018599603) (lf 16241942642))) (node (node (lf 110511187435657) (lf 12684992653) (lf 16443449557) (lf 3162371)) (node (lf 14161191059) (lf 16443154581) (lf 123710025212121) (lf 10939990040)) (node (lf 121506840682651) (lf 864795044384964764) (lf 130307900137643) (lf 16107044910)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 1103514964915290292) (lf 16107044965))) (node (node (lf 11476787339) (lf 35737416622125) (lf 6510288969) (lf 3350935)) (node (lf 1237015) (lf 35737953558581) (lf 106994141370980030466244642) (lf 10469269532)) (node (lf 2214813719) (lf 680003) (lf 1080994218402152620) (lf 12214829110)) (node (lf 88859811120682653817520134) (lf 13624729743) (lf 4722911483303528431672) (lf 15704490090)))) (node (node (node (lf 1335431) (lf 1044931881915957384) (lf 16175079633) (lf 16846315755)) (node (lf 9731956875) (lf 32439284441139) (lf 8255070235) (lf 3211625)) (node (lf 84122774184073) (lf 138001394393267) (lf 127558852821190) (lf 12215148598)) (node (lf 18143888220177) (lf 12027736542807803314182) (lf 132506722107568) (lf 131954281152576))) (node (node (lf 11208302727) (lf 1417261) (lf 133604958691475) (lf 2056415)) (node (lf 7674566190327676371080) (lf 8929043885775664726162) (lf 123709890863261) (lf 13087408144)) (node (lf 3959660571) (lf 68723839311901) (lf 9150666052578913616040) (lf 1015843)) (node (lf 1008894837687255184) (lf 15638143177) (lf 1126034063570387122) (lf 1597564))) (node (node (lf 900812294652559497) (lf 26941189349391) (lf 16443416725) (lf 3326211)) (node (lf 12013756563) (lf 31339772698647) (lf 123709890961617) (lf 105563317338136)) (node (lf 103914654638221) (lf 576496490458316832) (lf 1126029664987136170) (lf 102266795671606)) (node (lf 1417385) (lf 15906480331) (lf 991351) (lf 16643981413))) (node (node (lf 13624500363) (lf 62125695688721) (lf 8120901657) (lf 3293509)) (node (lf 3691192343) (lf 66524816023607) (lf 8929278099347788546210) (lf 102265050841116)) (node (lf 17593931055118) (lf 1728707) (lf 7584211047) (lf 123157785346106)) (node (lf 127005875298439) (lf 999913480043151502) (lf 16712106216) (lf 136355683172466)))) (node (node (node (lf 1597579) (lf 58827831877675) (lf 123709085556881) (lf 4722929499901061333084)) (node (lf 79724190736521) (lf 63225610002451) (lf 67075712827418) (lf 3252619)) (node (lf 119307817394325) (lf 846779546229620890) (lf 1908841) (lf 12886237248)) (node (lf 53330676293649) (lf 1035937878814244998) (lf 4501537042520553046066) (lf 15033172035))) (node (node (lf 13355835527) (lf 7315365933) (lf 1744981) (lf 8658067553)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 121510263619740) (lf 126453501706256)) (node (lf 102814874558611) (lf 103916399665309) (lf 59930564976683) (lf 12885426222)) (node (lf 319523) (lf 7181262859) (lf 68727597867123) (lf 128657893703776))) (node (node (lf 5033287691) (lf 61026049810447) (lf 7986683927) (lf 3227941)) (node (lf 86321931657363) (lf 531454995955236886) (lf 1013431976714764448) (lf 10201374744)) (node (lf 121508719730837) (lf 106115489988768) (lf 1941613) (lf 123157516910646)) (node (lf 1876141) (lf 14027432077) (lf 7986896951) (lf 128658296356966))) (node (node (lf 95118293049483) (lf 62126769446929) (lf 136903762026649) (lf 3342663)) (node (lf 3691175943) (lf 66524816023605) (lf 958565) (lf 123155772080156)) (node (lf 1745010702) (lf 1679555) (lf 7449927727) (lf 128655343566906)) (node (lf 1035927981061849222) (lf 122059348295822) (lf 136905574121688) (lf 1035927981061849222)))) (node (node (node (lf 1105927) (lf 90068884478223274941366282) (lf 132505178546321) (lf 4612235521360850026556)) (node (lf 114910844559503) (lf 133602945179827) (lf 8389402717) (lf 85771570872336)) (node (lf 7969714099905612644488) (lf 1126002723126591642) (lf 132506789404841) (lf 15033720928)) (node (lf 106113677893777) (lf 5973352521) (lf 138005152948403) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 15906218155) (lf 14832804051) (lf 8658034753)) (node (lf 3422773267) (lf 12148170901) (lf 576514084792107088) (lf 136349106503696)) (node (lf 102265051635850) (lf 864795044787683500) (lf 138004616012003) (lf 827438)) (node (lf 1368227) (lf 15772246155) (lf 136905641320629) (lf 15033401440))) (node (node (lf 10403029131) (lf 495422350444281870) (lf 64877092192278) (lf 3211559)) (node (lf 117108525703317) (lf 12282380438) (lf 1859683) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 12953452704) (lf 132507057873101) (lf 128655075131446)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 2039929) (lf 15436054630))) (node (node (lf 112711552966797) (lf 106114751733905) (lf 136903761928345) (lf 3293515)) (node (lf 100615582834823) (lf 1531963) (lf 2007269) (lf 128653330300956)) (node (lf 4362346525) (lf 1876169) (lf 62129722695761) (lf 12483264570)) (node (lf 3825606697) (lf 62128917192721) (lf 1024123) (lf 3825606697))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879653513) (lf 15101206729) (lf 1007723)) (node (lf 3154255887) (lf 1080969475564863656) (lf 6241804315) (lf 3228003)) (node (lf 48930482233367) (lf 549471593488007194) (lf 128108608643239) (lf 376867)) (node (lf 4362346513) (lf 1630279) (lf 132506990739664) (lf 15369502784))) (node (node (lf 4764917767) (lf 837764100167843978) (lf 679955) (lf 1007727)) (node (lf 114910844559497) (lf 133602945163411) (lf 68725987057749) (lf 102264245534736)) (node (lf 1269787) (lf 68723570860061) (lf 136904835670185) (lf 16241680498)) (node (lf 123708011454617) (lf 14564335817) (lf 133605898215603) (lf 16643981379))) (node (node (lf 110512261177481) (lf 15906349229) (lf 14564368533) (lf 3187075)) (node (lf 10403111059) (lf 1098981675319574676) (lf 123710025212113) (lf 10200924184)) (node (lf 86322065875085) (lf 1581121) (lf 138004481728715) (lf 16241279022)) (node (lf 1384611) (lf 7315529805) (lf 1117027413064843444) (lf 16108003440))) (node (node (lf 13624270987) (lf 35737416622121) (lf 8120967257) (lf 3178821)) (node (lf 1677910035) (lf 31339772813337) (lf 133606435250403) (lf 10940022812)) (node (lf 2214813711) (lf 811075) (lf 1067481769849749676) (lf 105565599039546)) (node (lf 100616656707719) (lf 14966939791) (lf 4722911483302723125304) (lf 133057014022256)))) (node (node (node (lf 1597575) (lf 1400875) (lf 15101206673) (lf 16846315707)) (node (lf 9731956871) (lf 63225610018867) (lf 67076383981642) (lf 3309933)) (node (lf 119307280507029) (lf 103916399583387) (lf 127558852821158) (lf 12482723875)) (node (lf 35736342732817) (lf 15503794375) (lf 1990771) (lf 133053792796736))) (node (node (lf 13355786375) (lf 3288703019) (lf 133055135768770) (lf 2048222)) (node (lf 7674638247921714299016) (lf 8929061900174174208146) (lf 123160135106764) (lf 123154966773776)) (node (lf 221203) (lf 106115557187765) (lf 1925227) (lf 1335420)) (node (lf 1008911880453062808) (lf 14564270217) (lf 1099011914909499570) (lf 15033213024))) (node (node (lf 1138699) (lf 26941189316623) (lf 5973368903) (lf 3350935)) (node (lf 14161240211) (lf 30239992635415) (lf 123709890961569) (lf 10201096216)) (node (lf 121508719763613) (lf 576496490458251296) (lf 1062978719843958954) (lf 105565330604086)) (node (lf 1482921) (lf 13758980237) (lf 8121147447) (lf 16644874360))) (node (node (lf 7453250302387237781643) (lf 35737416605713) (lf 66526963769369) (lf 3342661)) (node (lf 3691175955) (lf 31339772715033) (lf 827491) (lf 105563585773596)) (node (lf 2147696662) (lf 1859779) (lf 7584210991) (lf 12483076154)) (node (lf 819747502366670982) (lf 114362766901390) (lf 16712106200) (lf 16241361010)))) (node (node (node (lf 1335443) (lf 32438747488267) (lf 132505178579089) (lf 4722929499901061333052)) (node (lf 97316511015053) (lf 92487031301390908245950482) (lf 1810525) (lf 3187075)) (node (lf 119307280490633) (lf 1126003273486450858) (lf 108807751488355205353373736) (lf 1597475)) (node (lf 88521223381137) (lf 5436416071) (lf 4501537042520552914994) (lf 15033983072))) (node (node (lf 11208417415) (lf 11879686315) (lf 5973385299) (lf 8658067521)) (node (lf 1204243) (lf 4094107701) (lf 1843423) (lf 128652524994576)) (node (lf 102814874558603) (lf 103916399599773) (lf 4501501009324950700074) (lf 548910)) (node (lf 352291) (lf 12175328511995280900106) (lf 68727329415253) (lf 131956428636256))) (node (node (lf 2885902347) (lf 61026049777679) (lf 7986634775) (lf 3309861)) (node (lf 99516071190675) (lf 100617327796375) (lf 1013431976714698912) (lf 15369175064)) (node (lf 121508719730829) (lf 12953551024) (lf 68727060930667) (lf 12214640694)) (node (lf 1876149) (lf 15906611405) (lf 974951) (lf 131956831289446))) (node (node (lf 112711552835723) (lf 106114751766673) (lf 136904298930377) (lf 3162443)) (node (lf 188423) (lf 35737953443865) (lf 1876195) (lf 10469810204)) (node (lf 1318945) (lf 1745091) (lf 13503521126143666995246) (lf 131953878499386)) (node (lf 1384489) (lf 1712209) (lf 2056315) (lf 1384489)))) (node (node (node (lf 1543626759) (lf 102815948431499) (lf 132506252353681) (lf 1056891)) (node (lf 97316510998665) (lf 133603213615283) (lf 6510321693) (lf 9663963152)) (node (lf 972865490711134356) (lf 1548349) (lf 136904835915977) (lf 15436374118)) (node (lf 123705863938193) (lf 14027399367) (lf 134706483716307) (lf 15705071722))) (node (node (lf 84122371432583) (lf 12685025453) (lf 16443416787) (lf 8657969249)) (node (lf 10134659219) (lf 16443154611) (lf 576514084792107040) (lf 9664692240)) (node (lf 102264984453258) (lf 864795044787683484) (lf 130307900334283) (lf 1876014)) (node (lf 1400995) (lf 1053954476615417994) (lf 134706483601589) (lf 15435874405))) (node (node (lf 11476770955) (lf 495422350444249102) (lf 64876689539094) (lf 3244331)) (node (lf 117110136316053) (lf 100617260679318) (lf 63229100089443) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 1597507) (lf 132507057873069) (lf 131953610063926)) (node (lf 30239724199943) (lf 14966989003) (lf 66528305946681) (lf 131957099724906))) (node (node (lf 918828891648401546) (lf 132504104607913) (lf 1117015867454554312) (lf 3342667)) (node (lf 83573018345606) (lf 32439015923739) (lf 1892455) (lf 131951865233436)) (node (lf 6509830173) (lf 1745101) (lf 132507057856721) (lf 12885450816)) (node (lf 7046897705) (lf 12396716465226405969936) (lf 8389615675) (lf 7046897705))))) (node (node (node (node (lf 1138823) (lf 15637815465) (lf 16174948553) (lf 8255266875)) (node (lf 3154239499) (lf 1080961228892078224) (lf 8255152155) (lf 3309923)) (node (lf 48932092846103) (lf 103916399648939) (lf 128108608413863) (lf 1335342)) (node (lf 6509830161) (lf 6912811079) (lf 132506990739632) (lf 126456722931776))) (node (node (lf 9597689991) (lf 1053936882281627786) (lf 7718199315) (lf 974959)) (node (lf 114910844690577) (lf 133603213598867) (lf 68725987057693) (lf 105562780467216)) (node (lf 3959660571) (lf 68723839311925) (lf 8855486620552901755048) (lf 16643981347)) (node (lf 123708011454609) (lf 15638077641) (lf 1126034063570518226) (lf 16644595832))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 16443482325) (lf 3195139)) (node (lf 12013723795) (lf 1499191) (lf 123710025212065) (lf 100065759117336)) (node (lf 103914386186389) (lf 70922862567457) (lf 129207851638955) (lf 16643981358)) (node (lf 1417379) (lf 14027432139) (lf 8121147507) (lf 16241279077))) (node (node (lf 11476885643) (lf 35737416622097) (lf 6510288921) (lf 3195205)) (node (lf 3691192343) (lf 35737953558569) (lf 8634112179769926238370) (lf 10469359644)) (node (lf 2214780943) (lf 1630403) (lf 1080994217999302828) (lf 12482797626)) (node (lf 127005875314855) (lf 14966907023) (lf 136905641238745) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 32438747504683) (lf 16174948497) (lf 16846250171)) (node (lf 79174434898054) (lf 32439284424723) (lf 67076383981594) (lf 3211631)) (node (lf 119307817394327) (lf 102816351084699) (lf 127558852591782) (lf 12483584058)) (node (lf 53328528744465) (lf 13490512007) (lf 64329148424243) (lf 136352327729216))) (node (node (lf 10134610055) (lf 4094009387) (lf 116562394103954) (lf 8658067577)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 123160135106716) (lf 9664503824)) (node (lf 221195) (lf 106115557187757) (lf 61030211084363) (lf 12214255662)) (node (lf 1008911880453062800) (lf 15638012041) (lf 1126033512673722546) (lf 15369764960))) (node (node (lf 1812062219) (lf 61026184060943) (lf 7986683987) (lf 3178789)) (node (lf 14161436819) (lf 531455546046693398) (lf 123709622460577) (lf 13087473688)) (node (lf 103914386137229) (lf 576496490189815840) (lf 1126029664986939562) (lf 12214362166)) (node (lf 1876137) (lf 14832771277) (lf 7986896999) (lf 1015909))) (node (node (lf 86321394720907) (lf 35737416572945) (lf 136904298930389) (lf 3162439)) (node (lf 188435) (lf 66524279136281) (lf 860261) (lf 10469531676)) (node (lf 2147696654) (lf 11953940565911115726914) (lf 7449960551) (lf 15369453626)) (node (lf 1035927981128999074) (lf 122059750981774) (lf 136905574121688) (lf 16644014200)))) (node (node (node (lf 1597587) (lf 58827831894059) (lf 132506252353737) (lf 4722929499901061201980)) (node (lf 97316511015049) (lf 102816619602099) (lf 6510321749) (lf 3219847)) (node (lf 119307817394313) (lf 1126003273486450842) (lf 136905372803303) (lf 1597603)) (node (lf 106113677893785) (lf 5973286983) (lf 4501537041969656250418) (lf 1597541))) (node (node (lf 13355901063) (lf 12684992683) (lf 7852466261) (lf 8658034801)) (node (lf 1812127763) (lf 7852236853) (lf 1843297) (lf 131951059927056)) (node (lf 85772310036618) (lf 106115557138589) (lf 4501501009324950503466) (lf 1597486)) (node (lf 417827) (lf 15772262603) (lf 112434528969722038816768052) (lf 133055940280416))) (node (node (lf 5033385995) (lf 216198623455920142) (lf 64877092290630) (lf 3326245)) (node (lf 99516339626131) (lf 100617260679318) (lf 1013431976446263456) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 12953551008) (lf 68727060930637) (lf 15369420854)) (node (lf 1026919682631073954) (lf 14832738445) (lf 7986798647) (lf 133056342933606))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 123709622395033) (lf 3195211)) (node (lf 450583) (lf 66524816023593) (lf 1908965) (lf 15369207836)) (node (lf 2214830105) (lf 1679561) (lf 1974385) (lf 133053390143546)) (node (lf 3288670247) (lf 62128917192781) (lf 8389615731) (lf 3288670247)))) (node (node (node (lf 2617368583) (lf 129205167038635) (lf 8855446076609772716176) (lf 1056887)) (node (lf 114908697043081) (lf 133602810945683) (lf 8389369941) (lf 10939924496)) (node (lf 972861642219094152) (lf 35738222026797) (lf 136904835915945) (lf 15704809578)) (node (lf 123708011454621) (lf 14564270279) (lf 134706483716275) (lf 16107044931))) (node (node (lf 92919001325703) (lf 11879686285) (lf 14295916693) (lf 8657969217)) (node (lf 10403094675) (lf 12685058197) (lf 576514084792041504) (lf 85772107743256)) (node (lf 1286173) (lf 864795044787617948) (lf 130307900334251) (lf 15435874350)) (node (lf 1466531) (lf 5436448843) (lf 136905641074869) (lf 15436914790))) (node (node (lf 13624254603) (lf 495421800352890894) (lf 1777753) (lf 3162419)) (node (lf 954862087250813074) (lf 12282282134) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 8117414155484147122316) (lf 581699) (lf 130307900154029) (lf 133053121708086)) (node (lf 56628540203047) (lf 14966988999) (lf 4722911483303528562776) (lf 133056611369066))) (node (node (lf 918828892453707914) (lf 132503030800529) (lf 1008925627771322520) (lf 3211601)) (node (lf 100065759912082) (lf 549472143847866410) (lf 4353927054535982596134) (lf 133051376877596)) (node (lf 2214797329) (lf 1876173) (lf 132507057856689) (lf 13087801408)) (node (lf 11879653543) (lf 15101206733) (lf 8255332459) (lf 11879653543))))) (node (node (node (node (lf 1204359) (lf 15637749897) (lf 14027399313) (lf 1007675)) (node (lf 3154239495) (lf 1466419) (lf 5570650139) (lf 3342691)) (node (lf 88520954929301) (lf 103916399648923) (lf 127008828350631) (lf 12214255651)) (node (lf 6510092321) (lf 6912794631) (lf 132506990543024) (lf 128655746220096))) (node (node (lf 10134560903) (lf 1053944578863022218) (lf 7718199315) (lf 70376932425838)) (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 123709890928797) (lf 9664225296)) (node (lf 237595) (lf 68723839311917) (lf 9150634525732254580904) (lf 16644333688)) (node (lf 864779649611399312) (lf 14027399305) (lf 1126034063570518194) (lf 1015875))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 14832803989) (lf 3293443)) (node (lf 14161207443) (lf 31339772796951) (lf 123710025179297) (lf 102264782405656)) (node (lf 121506572230805) (lf 576496490458316848) (lf 1126029664987136202) (lf 1015854)) (node (lf 1482915) (lf 14832738507) (lf 8121147495) (lf 16242221170))) (node (node (lf 13624369291) (lf 62126769446959) (lf 8120901705) (lf 3227973)) (node (lf 204823) (lf 35737953558553) (lf 8929260084949279064226) (lf 100066027552796)) (node (lf 1812127759) (lf 1663171) (lf 7584211051) (lf 13087752250)) (node (lf 127004935774343) (lf 122059750981830) (lf 136905574121688) (lf 16107143280)))) (node (node (node (lf 1335435) (lf 58827026571307) (lf 132506252353741) (lf 138004951548090)) (node (lf 1187857) (lf 63225878470707) (lf 67076383916058) (lf 3309941)) (node (lf 119307280507017) (lf 138001260109979) (lf 127008761233574) (lf 12885426211)) (node (lf 53330676293657) (lf 15503777927) (lf 4501537042520553046098) (lf 12885917760))) (node (node (lf 11208351879) (lf 4094042157) (lf 133055068520594) (lf 8658067569)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 123160135041180) (lf 15369109520)) (node (lf 483355) (lf 106115557187741) (lf 59930565173323) (lf 12482723886)) (node (lf 1008911880453030032) (lf 1663051) (lf 2007157) (lf 126458870415456))) (node (node (lf 2885804043) (lf 61026049810471) (lf 5973368855) (lf 3195173)) (node (lf 7748434236364146507923) (lf 531455546046595094) (lf 1013431976714764496) (lf 123155503644696)) (node (lf 121506572181645) (lf 106115557105825) (lf 1126029114627145898) (lf 13087719478)) (node (lf 1482925) (lf 15906513101) (lf 974963) (lf 1876092))) (node (node (lf 112709673787531) (lf 62126769446953) (lf 123709622493337) (lf 3211591)) (node (lf 3691175955) (lf 35737953542169) (lf 893029) (lf 13087506460)) (node (lf 2147663886) (lf 1646787) (lf 7449960495) (lf 126456320278586)) (node (lf 1035920284480454790) (lf 122059750949006) (lf 16712007896) (lf 1035920284480454790)))) (node (node (node (lf 873787397950750854) (lf 58827026554891) (lf 123709085524113) (lf 4722929499900524331068)) (node (lf 97317584773263) (lf 100617462112403) (lf 6510321741) (lf 83572547584016)) (node (lf 720660063086346376) (lf 1126003273486385306) (lf 132506789404873) (lf 15033172003)) (node (lf 123705863938201) (lf 7047028807) (lf 138005152948451) (lf 1876163))) (node (node (lf 13356032135) (lf 11611234445) (lf 14564368595) (lf 8658034785)) (node (lf 3422740499) (lf 12685058227) (lf 53332555800609) (lf 133050571571216)) (node (lf 102265051635858) (lf 106115557073053) (lf 4501501008774590709802) (lf 15033172014)) (node (lf 811043) (lf 13758980235) (lf 136905641320661) (lf 136354475212896))) (node (node (lf 5033517067) (lf 495422350444281894) (lf 64877092290582) (lf 3162407)) (node (lf 99516339658901) (lf 12282380454) (lf 1013430876934635680) (lf 128653061865496)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 110016382146554406048989228) (lf 126456051843126)) (node (lf 1368103) (lf 15906480269) (lf 974903) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 136904298930329) (lf 3244363)) (node (lf 100615582834835) (lf 66524816023577) (lf 1941733) (lf 126454307012636)) (node (lf 2214830097) (lf 1745097) (lf 62129856716849) (lf 136351925076026)) (node (lf 3825541159) (lf 62128917192777) (lf 8389615723) (lf 3825541159)))) (node (node (node (lf 4764852231) (lf 129204227498123) (lf 1728595) (lf 1056879)) (node (lf 114910844559501) (lf 102816619585683) (lf 8389369933) (lf 9664053264)) (node (lf 972865490711134344) (lf 35738222026781) (lf 136905372803273) (lf 16107044899)) (node (lf 106113677861009) (lf 15638012103) (lf 134706483585203) (lf 16107724912))) (node (node (lf 92919001391241) (lf 15906250925) (lf 14832836821) (lf 8657838145)) (node (lf 12013707411) (lf 16443220149) (lf 576514084523606048) (lf 10200834072)) (node (lf 88521223397525) (lf 851282596235411612) (lf 138004616011979) (lf 15704342574)) (node (lf 1859747) (lf 7315497035) (lf 1117027414004498644) (lf 15705350250))) (node (node (lf 10403045515) (lf 1450033) (lf 6510288981) (lf 3309875)) (node (lf 954862087519248530) (lf 100617260679318) (lf 106994141352965631956762658) (lf 10201563160)) (node (lf 8117414157133615890572) (lf 614467) (lf 132507057627309) (lf 136351656640566)) (node (lf 56628540137479) (lf 14966939847) (lf 4722911483303528562744) (lf 136355146301546))) (node (node (lf 1171471) (lf 132504104607889) (lf 1117012018828214424) (lf 3244369)) (node (lf 100065759912070) (lf 549472143847866394) (lf 4353927053985891008550) (lf 136349911810076)) (node (lf 4362346521) (lf 1876181) (lf 132507057660081) (lf 123158187999296)) (node (lf 11342766217) (lf 16174948557) (lf 1007731) (lf 11342766217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbe35582690e6d 0x1fc613482710e61 0x1fc434f82670d49 0x1fce2b5873c8fe3) (w 0xfb23fac3a30701 0x1f4a3fbc3f10736 0x15c43a047f38fe6 0x9623fcc7f30ad2)) (q (w 0x9941a647fb8106 0x1ffe097816a8ffb 0x200e3bb8801830e 0xfb2402c0610119) (w 0x48c18a48078802 0x202e09787689013 0x1dba406c4e30a11 0x181c313480f825e))) (q (q (w 0x204e15180169023 0x151a40ac5690c4d 0x14a240bc36706d6 0xf143fa48198402) (w 0x101c1c0481b87de 0x77412b481d8802 0x20861f984be903f 0xfba411c2670699)) (q (w 0x3dc16c48258706 0x20a607082d8904f 0x1772415c1d705bd 0x15b43e9482d8a22) (w 0x174c3eb482f8ace 0x4bc0b648318b92 0x1d1241ac1871067 0x175c3af48378b92)))) (q (q (q (w 0x206c1f848398b92 0x20ee10a82589037 0x20f60c381830d55 0x20fe0de82a5002d) (w 0x1972420c40b07dd 0x704149864d0d26 0xe7c28285268cbb 0xd1e19083469087)) (q (w 0x21162c483cf0b09 0x5ba404c31b1011 0x65c3bf484781ca 0x10242c14849832a) (w 0x213620484d49097 0x13e43e584770be1 0x9ec1ac45f189ea 0x214620a84d4909f))) (q (q (w 0x1ee2429c5f90ef1 0x1ea400b48558c66 0x1c4400b48578e56 0x1e4c00b47118efa) (w 0x1c3400b47198e32 0x8ec19f470d8ece 0x4da42cc35506b2 0xe0209bc139001a)) (q (w 0xa1c17f413987fa 0x21762e487ec90b7 0x1d2a42fc0c30201 0x1c2400b48618bae) (w 0x175c3b047098e9e 0x1d44231875e90c7 0x219e2b5825a90cb 0x1eda434c20103a9))))) (q (q (q (q (w 0x21ae3a8877f05d2 0x1852436c5c90f6d 0x198c1b6486f8bea 0x1f3c39581d490e3) (w 0x21ce2e487768e57 0x195243ac4771071 0xc4a325c1c10c96 0x195619683530466)) (q (w 0x17bc27c85b910d1 0x169a434c1b90bd6 0xc4a43bc4f309f2 0x1e2a43cc31500ca) (w 0x1e2a43dc78d0b8a 0x138c2a4487d8b9e 0x2206259862a90ff 0x220e319862d0f19))) (q (q (w 0x22163ec85150fcd 0x1f9a443c4210919 0x18b43db48898812 0x18ec3db488b8c62) (w 0x18dc3c6488d8c6a 0x18e43db488f8efe 0x752447c88f0c7e 0x17ac2f782bf040a)) (q (w 0x9d41ab48918476 0x6e40de82d69127 0x176423b85f11122 0x17c60d1835506b2) (w 0xaf4223815101bd 0xf9c031808c9123 0xd941c8489587de 0xd9c1e38380912f)))) (q (q (q (w 0xb5a44cc4d307ce 0x181c3b8489b856e 0xff444c489d8c06 0x2ee05d8890913f) (w 0x22861e3813700d5 0x1c02451c5c90f95 0x189a452c321063e 0x1cd400b48a78bea)) (q (w 0x51c06f48a98e0a 0x1ec20a3c0bd088e 0xae406f48ab89b6 0xae609386f081bf) (w 0x22b627984f90b49 0x7ba457c55f0b05 0x8042c441ef8372 0x15b42b487da9163))) (q (q (w 0xaec2cc82aa9167 0x1ecc31b87e4916b 0xa54189488d911a 0x13e42f448b78656) (w 0xa7c16c48b989ea 0x162245ec0f71177 0x107245fc3a30752 0xfbc1f883a3078a)) (q (w 0x1f6c2b787409183 0x15ac2b3873e9187 0x118c3a248c39186 0x231e2b787b0918b) (w 0x12843dc48c98e6e 0x90c2a648cb8de2 0xdec20e48cd846a 0xe3c1f748cf86ee)))))) (q (q (q (q (q (w 0x234e194834891a3 0xc8c46ac2150601 0x236618a876891af 0x29a46dc28f05fd) (w 0x14ca46ec05b00c2 0xfcc1f748df8aa6 0x238e27b856291c3 0x972472c3230601)) (q (w 0x1a4c32048e7842a 0x704001864d11d3 0x85e107821711d7 0x112476c25f04b5) (w 0xc8c43748ef8756 0x190c320800291e3 0xe6e1cd88968c87 0x185a479c28705a1))) (q (q (w 0xd41f748f58aa6 0x23e62d8859291ef 0xe6e1f8839b07d9 0xb3247dc25f0695) (w 0xc6c1a448fd850e 0x24060eb82ce91ff 0x1b72481c25f0699 0x7b2482c2e705d2)) (q (w 0xcfc1a941ed8372 0x7240e5827b120f 0x1ddc10a87449213 0x1cb417487309217) (w 0x243e17685e0921b 0x972488c4050701 0x13cc273491383ba 0x19c2a744e7837e)))) (q (q (q (w 0x18c2a7491580ca 0x77412d491780c2 0x246e174834c9233 0xb3248ec31f0691) (w 0x2486176891f81ca 0x160a491c40507dd 0xc6c1a549258a2e 0x24a63498672924f)) (q (w 0xc52495c409099d 0x99435a48ff91fe 0x23d2496c7f10e82 0xc8c375492f8646) (w 0x24ce21f83809263 0xfa6017803707d1 0x160c2c382050a4d 0x24de2398380926b))) (q (q (w 0x163a49cc39d0701 0x1544308493b8b62 0x24fe10a8762927b 0x13f24a0c4390701) (w 0xa3c2c9494383ba 0x251e10285ee928b 0x4e24a4c1eb0a15 0x10241f341398806)) (q (w 0x252e30685468807 0x1b0636686c1002d 0xdb400188e90cc5 0x253615b835491d3) (w 0x253e144828d11d5 0xe020e1c1c3002d 0xa8416f4415882a 0x13541e684d092a3))))) (q (q (q (q (w 0x254e1ba837b08fe 0xc5a4aac2a10631 0x8ec1aa4957865a 0x16bc30a495986b2) (w 0x134c1d184d092b7 0x257e0ee82d092bb 0x13924b0c4a10c2d 0x10c1c044e589e6)) (q (w 0x18fc3c74043839a 0xdec25749638c62 0xfe425f44ad895a 0x259603383f0895f) (w 0x16924b3c2a105b1 0xc7c1a54969888a 0x1cb404186a092d7 0x25be091816a92db))) (q (q (w 0x16b24b8c0e702d5 0xb624b9c60b0542 0x10442694975852e 0x17143134977834a) (w 0x25ee318862692f3 0x16924bec607110d 0x4944b8497f89c6 0x234e31988d29303)) (q (w 0x158a4c1c6390691 0x18f4313456387a6 0x14442d785dc930b 0x16124c3c5090b4a) (w 0x12cc201498984f6 0xac1d080468807 0x263628a85889317 0x18744c7c4510975)))) (q (q (q (w 0x264e0ca83549323 0xfea4cac12f091d 0xc1d980810ace 0x1a5432086730cfa) (w 0xdb433186650d26 0xe02040c3bd00a2 0x24da320c47508de 0x103c20a466388da)) (q (w 0x160c11f8562882b 0x157c1c045638b12 0xc4a332c8bf0b0a 0x5aa339c2bb057e) (w 0x182c315467d824a 0x17e424c848e926f 0xfbc0178894932f 0x19c02f83ec9333))) (q (q (w 0x1924330867a9337 0x178a33dc0030766 0x171c31345e385ee 0x267e15085a6933b) (w 0x16942d682bb0b85 0x12642fc86109343 0x233413f85649347 0x11624d2c35506b2)) (q (w 0x49c0b549a781d2 0x26ae31687469353 0x1d1a4d6c0f508b1 0x26c625d89af8932) (w 0x1d1a4d9c6c30302 0x269439849b58c62 0x5cc0c281870d3e 0x26de07a816a934b))))))) (q (q (q (q (q (q (w 0x26e6304822112a9 0x26ee0f285190a15 0x12ea4dec46b0975 0x9e41ac49bf8932) (w 0x270e24984ba9383 0x1cda4e2c1fd03dd 0x17ac33189c7936a 0x27264d587450b6e)) (q (w 0x189a4e5c1810d85 0x126430849cd8bf2 0x12cc4d18736939f 0x274625284ba9347) (w 0xdec39a873b1391 0x274e06182d89393 0x1d1a4eac4b30e6d 0x1cda4d1c5af1346))) (q (q (w 0x117433184711366 0x1cd439d85b70bd6 0x78c16e49b386f6 0x1cec4d289b093af) (w 0x264a4d2c37b0c12 0x23144d249b1865e 0xdb24d2c4b30e6e 0x17ec313466b8cd6)) (q (w 0x26964d989a493b3 0x269429d89a30b49 0x268e4e485510c12 0x268c4d2c6090c55) (w 0x16bc2a889ce9347 0x12f24d9c7470bf2 0x61425f49c987e6 0x20fa4eec69f13b7)))) (q (q (q (w 0x128437249df8442 0xa9c006822293c3 0x27962e9862693c7 0x279e191812905fd) (w 0xc41f349e98dca 0xfcc25c49eb87da 0x243e234890e93db 0xd524f7c40913d5)) (q (w 0x27844ca49f18346 0x27ce2d7861093c3 0x27d61f389eb0721 0xfaa4fbc7f90c4d) (w 0x231425c43918722 0x1844ef822293f3 0xb6401981ee93f7 0x39c22c49fd85ae))) (q (q (w 0x27fe22e84770d86 0x1d0431785d31399 0x28063fc873d0e8e 0x1cd44d183810ab2) (w 0x277c4f14a038e76 0x1424285803703ca 0xaec0ea85c30a3a 0x138c2d285ad0a9e)) (q (w 0xe041e4855d1406 0x1cd439d87051346 0x4bc24649a38c12 0x126431889ec93c7) (w 0xf4c1e784ce9407 0x178e2f18730940b 0x1d1a503c3af0915 0x18bc3a34a09939a))))) (q (q (q (q (w 0x10ec21b85ea9417 0x1cd450085590702 0xd62506c9a30e76 0x1cc434f8a0f84fe) (w 0x28460b98187030a 0x2834509c8c50976 0x15fc1ac4a0d8932 0x285646284ba8aff)) (q (w 0x26942598a0d0e6d 0x1d12506ca010e8e 0x10ec50689ab0bd6 0x28042ac8381086e) (w 0x28364d187350e76 0x153a50bc0c705b1 0x15942458239075e 0x17ba50cc42d06f6))) (q (q (w 0x7942854a1b8a3a 0xa642d34a1d8a3a 0x199c1b64a1f8b72 0x169c0668a188ccf) (w 0x138c20f86091366 0x1d1c24c85f9141a 0x275439d87351346 0xe3c28749b3934a)) (q (w 0x143a510c1e71433 0xc0240cc5091032 0x12cc4d24a23825e 0x289e28a85e6944b) (w 0xee42a789fb07d9 0x27ee2718609002e 0x143c514c02f07dd 0x27ee27189fb071e)))) (q (q (q (w 0x27ec39b88c51405 0x156c39a87051256 0x126450949fb8e8e 0x289c4fd84b30e6e) (w 0x10dc21d84390b4e 0x15643a383810852 0x182439a873b1366 0x26ce50684e31346)) (q (w 0x198c1c0843b0bcd 0x1d0439b85590a2a 0x1d143a3862f0c62 0x1cec50689b31356) (w 0x122a4d1c9a30e6a 0x4bc18149b38932 0x280e072816a93f7 0x4e4506c3b513e9))) (q (q (w 0x8042924a2b8702 0xb62517c5ef145b 0xa642d44a3181f2 0x19a41b64a338b72) (w 0x19a60c084ba86db 0x12ec51ac45d0bd5 0x284451cc5b9146f 0x161c290823303aa)) (q (w 0xed41ff854d0b06 0x1d1c24c86310c12 0x268c39a83811402 0x273251dc7050e76) (w 0x28ec39b4a3d8c62 0x12f251dc9a50966 0x1d1431b8a3f8932 0x1cdc34f81850e8e)))))) (q (q (q (q (q (w 0x24d41f984150826 0x1cd41c089a31476 0x12ea500ca010e76 0x9fc34f4a3b88ba) (w 0x29060c381850e62 0x2652521c4710bd5 0x19a436149958c0e 0x12642f5845d08e2)) (q (w 0x26944ea8a010b6e 0x2756094848e8cd3 0x17aa334c6690e8d 0x18c439b8a458cc6) (w 0x16dc1bd87350e76 0x19a650086690e8e 0x2822500c181137d 0x26ac39e87f90b8e))) (q (q (w 0xfcc20689dc9413 0x1cdc4628a09126a 0x26ac4d2873b0966 0x19a64d186690e8a) (w 0x12f24eec27503a9 0x10fc26a4a098926 0x14a44a44a4789a6 0x5c11182a30392)) (q (w 0x206640c838f107e 0x1a42d685a50b6e 0x24ae259892a9293 0x1c1422084451292) (w 0x25262d287350e76 0x2524524c3b50701 0x138c2a387350e76 0x268c304866910fe)))) (q (q (q (w 0x1cec38288189497 0x243240cc0690e6a 0x261c2f0838f1026 0x1cd43828837118a) (w 0x1d142d285af0b5a 0x178428c89dc8bc3 0xf7c1ed85090b0e 0x1c142db88190c56)) (q (w 0xaec43f80690e76 0x138c2a385a50b5a 0x1cdc33486091346 0x1cec39a8a491496) (w 0x18244d184e30a8e 0x14542c145e18cd2 0x268431787410e0b 0x25241c083c50e8e))) (q (q (w 0x17844e387350e76 0x19a4271887f0a8e 0x189a2f0c9a30c12 0xbdc4c146698c5e) (w 0x2066093848c9027 0xb5a486c2e70699 0x139a4a4c2d90066 0x2fc06f44e786d6)) (q (w 0x13960df84e481bf 0x7aa155c1bd0555 0x6e40f841eb8372 0x16fe27c85be83e3) (w 0x1702216c3690859 0x6fc27445c189f2 0xaa60de82a889d3 0x892111c1bb0445))))) (q (q (q (q (w 0xda421542258376 0x10be1b4842e8857 0xa9a421c4f51085 0x13e42e142a7837a) (w 0x89e0dd82268b87 0x14921ddc3670775 0x13d4294452589ea 0x159627b85648a53)) (q (w 0x149a2b0c4f70ac1 0x6f445a452789ea 0x24b61a1892c916b 0x86243fc60910fd) (w 0xd7c1d942198366 0x144e27685128767 0xa4a2dac4f10b69 0x13bc2ab4293836a))) (q (q (w 0x7860d881e08aaf 0x137a1c4c35d0711 0x6dc26e44df836e 0x13860db84e089bb) (w 0x275a4c3c4b313dd 0x18ec25749d781f2 0x19760da865c895f 0x19ea46bc5fb11ad)) (q (w 0x12a4450467b86be 0x85e0d982169143 0x12ea4eec5f90915 0x175c4d649ef8c7e) (w 0x226625988989497 0x229a44fc375113d 0x175c3134a4d8c66 0x191e3238002949f)))) (q (q (q (w 0xa324c6490005 0x19340e040038c8a 0x193632781c08c8b 0x702327c6510381) (w 0x1a342b941c18ca6 0x1946349866c8ae7 0x19d2329c6930cad 0x1a5400146578d2a)) (q (w 0x193634a864c8007 0x193a336c6910d05 0x1a44333464f8d22 0x19d634086788ccf) (w 0xdb2323c6810c8d 0x1984324436d8d02 0x6e60dc80168c93 0x5a0e3c1c7002d))) (q (q (w 0x6ec00b41bf837e 0x6f60de80168377 0x5a0e2c1c5002d 0x1c8c00b46618e36) (w 0x1a0639080168cf3 0x5a341c6e3002d 0x1c7400b468d8e4e 0x5e34e80168d23)) (q (w 0x752004c00903a9 0x4c0ea400f801e 0x75638a81d48027 0x137226fc36309bd) (w 0xd8c27044dd86c6 0x137e27584de89c3 0x138226ec4eb09b9 0xdac27244e189d6)))))))) (q (q (q (q (q (q (q (w 0x13a627984e88d27 0x6fa34ac2011085 0x1e5c0ea41bf86d6 0x19863cc866083ab) (w 0x1a0233cc7a10cf1 0x1bbc34146818f3e 0x1a363d2868c8d07 0x5a348c79b0d21)) (q (w 0x18cc1a340178d52 0x1a761ea88a0868f 0x26fa371c1751301 0xdf444f47158c62) (w 0x1c761c183e68e37 0x10b2390c0f508b5 0x15b43134723819a 0x289439f86030e4f))) (q (q (w 0x17aa3cbc73d0ba6 0x18b43a2884388da 0x1cec1c087470f2e 0x18b4313489f8e6a) (w 0x16dc3a387450b8e 0xe0439e856d113e 0x1cfc30187350e76 0x240de489f944a)) (q (w 0x4bc4b848a1801e 0x65c529c6c314a3 0x180c3134a5582e6 0x123409486e494af) (w 0x161a52cc4930952 0xadc19f4a5b87a6 0x12a42c3827506aa 0x297620784cb07a6)))) (q (q (q (w 0x2974269819d13d1 0x1d14398840f0bd6 0x18bc31686330e82 0x182c14387470e5e) (w 0x1cfc30185a50b56 0x29644bb889493d3 0x18cc3a08731081e 0x182c3a3872f0c5e)) (q (w 0x1c06688970b4e 0x1e5c4f4841f085a 0x227c1bd873509ca 0x1396512873f0c06) (w 0xd2a4bbc0650449 0x1cc43f889e98642 0x297609782fe8fe3 0x18624d5c9ab0e89))) (q (q (w 0x180c180848f0a62 0x186619f83548a63 0x1b9409483230a61 0x16bc39f84930952) (w 0x294a52fc72f0e8e 0x134c529c1730346 0x103c49b872f14be 0x18bc31987410e62)) (q (w 0x1e5c44f8a250e8e 0x282c3a044e589ca 0x49c4db4797881e 0x297e2fb8626913f) (w 0x16b24b4c43912d1 0x1392530c5a70876 0x230c31344e58966 0xf9c03183ba94c7))))) (q (q (q (q (w 0x20dc3134a6587de 0x29a62e4862694cf 0x160c2c4823f11c5 0x3cc076864894d7) (w 0xc8c4b04a6d82de 0x1b94250899492c3 0x16dc5134a6f833a 0xc8c47a874094e3)) (q (w 0x216c2d54a738e7e 0x10242018a6b0a02 0x111424983af14e6 0x4a43a383230872) (w 0x4a424784a70dca 0x29ce24984a70dca 0x1d04529840b0fe1 0x133c268892b02e6))) (q (q (w 0x298a539c74714e6 0x189a53ac5f3144a 0x294c2f14a778be6 0x10242698a6b0a22) (w 0x1b0c3a2883714ea 0x117421f846f0cc6 0xe042728a2514e6 0x1cbc2f987350e76)) (q (w 0x178e259862b0c16 0xb72529c0c70859 0x66c2694a7383d2 0x29e6254841114eb) (w 0xa4a53dc0610449 0xbfc32f85310562 0x120439786470642 0x24dc07680f3090e)))) (q (q (q (w 0x1ccc525845908aa 0xec4301858b0e06 0xa4e1d783e70706 0x22a2158c9030b0d) (w 0x120600780130012 0x178a243c41f0b51 0x1fc0b6453187fa 0x240e09389708cbf)) (q (w 0x68c0ce86c30dca 0x5fc4b84a7d82e6 0x2a060ff804494ff 0x180c533852d0c2d) (w 0x12a437283230926 0x4a42498603091e 0x1cfc2f184a90dca 0x182c3978747144a))) (q (q (w 0xa4c3984a679102 0x1cfc41b847f0346 0x1d1c2f1837b144a 0x14c426984cf08ba) (w 0xa4e53388810c52 0x180c23f819713c1 0x134c14987470e7e 0x28945338531099e)) (q (w 0x1cbc31485e306f6 0x158a149c8810c16 0x180c49749e18a2a 0x1d042a98960925f) (w 0x134c25486e513c2 0x1d1c39f86030e76 0x1fc0b9883292c3 0x145447d858894cf)))))) (q (q (q (q (q (w 0x23ec497874091f7 0xfb2497c3210942 0x299e4b083af14ce 0x1cc44978a550dc9) (w 0x25840b98a6714de 0x1d1c39782930a62 0x1cfc44086290c16 0xa4e2f184e5144a)) (q (w 0x260a298c0f502dd 0x7f416b45e38636 0x25862368a70925f 0x18bc31687410e8a) (w 0x1cd439d83810e8e 0x134a4c1c4e50526 0x27843a24a558812 0x282c3a387410c5a))) (q (q (w 0x1e5c2728a250e76 0x1cc2512c2931306 0x1d1c533c63314fa 0x2894440862909a6) (w 0xa4e14989830f2e 0x221a261c4c30c55 0x108440c47978bfe 0x1b944c1c4931033)) (q (w 0xe043a185ff094e 0x289614987350e76 0x116a537c4d90b1d 0x1232541c38301c2) (w 0x240c3614a858b1a 0x1842543c1730346 0x14be245858f0a5e 0x18c002889707dd)))) (q (q (q (w 0x185454289e680c7 0x2a262ff8626950b 0x164a545c3110c1d 0x39c22b4a8d850e) (w 0x65c3618469151f 0x2a4e19783549523 0x17fc25083290c29 0x1d1454bc5b1152b)) (q (w 0x16c454a87309533 0x2a6e2a88546952b 0x2a3a54ec0e102d5 0xa1c4144a8f8b8a) (w 0x2a862d7858e953f 0x8c42ab836d0d15 0x116403f88248463 0x1a2e2fe86268aaf))) (q (q (w 0x1d1a412c20506b1 0x2a443728a7d152a 0x18a426885c50842 0x1d0c51287451102) (w 0x12844784a918526 0x1d142108a8e91e3 0x2a4423786c308ba 0x1d0c39a873b0702)) (q (w 0x8ec1424a8f8526 0x17aa548c35906aa 0xcb41ab4aa38b5e 0x16041ac4aa584ea) (w 0x163a554c5ef154f 0x39c0b74aab8842 0x2abe2e78626955b 0x19c632486710711))))) (q (q (q (q (w 0x26da558c5cd0c4d 0x156c2c24ab38246 0x2ade28a85ee956b 0x6743728aa311e1) (w 0x4a45424ab988da 0x2ae43f84a858942 0x2aba3f8c74102e6 0x1fc4397860d1186)) (q (w 0x24ac3a3840b0be6 0x133c26882930e86 0x11b451288810c52 0x2a3c39a873b0702) (w 0x49c250848c8fe3 0x2a3e262862a944b 0x160a55cc5ff0915 0x1cec240482d905a))) (q (q (w 0x2aee20f848a8903 0xc5255ec1e505b9 0x9fc1ab4abf8576 0x2b0e13f85889583) (w 0x2b1630484e31341 0x1202563c4e30a8d 0xcd40074ac984f2 0x2b361e580a89597)) (q (w 0x1cec56283770bc1 0x2b462f9862a959f 0x1592569c03f0411 0x153c4d1823906ea) (w 0x142a4d1c4e3158e 0x2ba56ac50f073e 0x4cc18b4ad784be 0x32416c4ad98442)))) (q (q (q (w 0x2b7620a84d295b7 0x9be13782f5068d 0x268c56783af1575 0x18343154abb8c12) (w 0x252c10e8564959f 0x2ec0904adf8a9e 0x29aa05dc355023e 0x12c2570c3750a2e)) (q (w 0x3840b74ae3833a 0x2b9e15082d695cb 0x86247dc9c911f5 0x7aa10cc64f0cb6) (w 0x193e2858509006e 0x116a32dc5af146d 0x151a212c42501da 0x147c1c04ae98ab2))) (q (q (w 0x2bb628d850895d7 0x128e251845f0971 0x2bbe23c84710701 0x2b22578c2bb0b81) (w 0x264c1ac8337066a 0x10fc1e687f49593 0x2bce28f85ee8feb 0xc0257ac5590b05)) (q (w 0x17042f54af7824a 0xc5c06482a895f3 0x2a243a14afb8626 0x2bfe2de85ea95fb) (w 0x2c0619882950629 0x47a581c2bf0b81 0xdec3f84b05807e 0x11744f74b0786ee))))))) (q (q (q (q (q (q (w 0x2bd620a8af49613 0x193a585c5b90bd5 0x87c2a74b0d9436 0x2c4619088fa961f) (w 0x29ca589c3a315c1 0xa8418a4b1581f2 0x16e414d85a8962f 0x2c6e03a80a69633)) (q (w 0x1c8e2d287230b4d 0x27f258ec32d06a5 0x11cc5794b1f8542 0x1c761d7871c9643) (w 0x122a542c3231509 0x117438ec4550e3a 0x230c28a873c9647 0x1cda592c73f0ada))) (q (q (w 0x15641c049cb9396 0x2ca62108454964f 0x2cae1f3839d13e9 0x173c21089ed1645) (w 0x11743a187370bfe 0x2cb62e787429647 0x1202597c2390445 0xfc2598c27515fe)) (q (w 0x24a41d94b338112 0x58422d492990e2 0x184259ac3e70706 0x2ce63a38b379546) (w 0x2cee290851503dd 0x122c24683af1669 0x2cd621085ff097a 0xfdc33385b30b1d)))) (q (q (q (w 0x195c336857309ba 0xef402a83b30cee 0x1ccc39c848b091a 0x14ac2108b350bfe) (w 0x2ce22b9c74709f6 0x123402a8929077e 0x128c25c84610916 0x1cdc39987390e8e)) (q (w 0xfcc3a184210bfe 0x2cb457e87430ae6 0xefe29587371646 0x128e2ad82770b0d) (w 0x1cd45798a0713e9 0x1fe43a184210bfe 0x2aa4398457395fa 0x1a7c25e81730322))) (q (q (w 0x1fe42b983f3081a 0x2c8c5968afd077e 0x2c942f741918e6e 0x2c8c5968afd0322) (w 0xefe06283148323 0xe222b9c2bf0629 0x16ce22b84550046 0x5c232bc4210e39)) (q (w 0x231432b466d825e 0x6443a285c50e6e 0x27e233bc7430bfe 0x64439b867707e6) (w 0x19de03083ec8323 0x21ba4fcc3b515d1 0x1c9c39e486f8b62 0x281e156865c8e4f))))) (q (q (q (q (w 0xd52554c9a50321 0xc8c39886e50332 0xc6c305872f0642 0x1a3c2da4ae98c2e) (w 0x17dc574436d86da 0x18ac3a0873f0aa6 0x2aa425c83f90d3e 0x1d040c887370e8e)) (q (w 0x1a3e1e389328b6b 0x1cfc2a985f3166d 0x18ac22e87410c12 0xdb2554c7450e8e) (w 0x70215ac2b5086a 0xee41f6443585ca 0x2bf62db85a495d3 0xad630b82b50c21))) (q (q (w 0x2aa60c88aa90b69 0x16d455485d91189 0xed440345b58e6e 0x2aa61e48582900f) (w 0x1202591c4bb0e6d 0x165c2c18a1d047e 0x17a41ff88450b72 0x2c8c4e584710702)) (q (w 0x1cec39a86091626 0x1cb42e9873d0a2a 0x18ac2da81910bae 0x189c2b6873e9397) (w 0x29aa592c5f30c12 0x6341bd869f081a 0x63639b86c308fa 0x11c41c08a411089)))) (q (q (q (w 0x18245898b23031a 0x1cdc0c8873b0e6a 0x63631585b50a2a 0xf9a422cb250e79) (w 0x21143154a41876a 0x24461ff8910908b 0x6444e5818d1089 0x211655b873c831b)) (q (w 0xdd450649cb8ba6 0x107c2fc871c941b 0x27b42f7851f0bc2 0x17dc55b872693db) (w 0x272c4f687278e7e 0x64439b818d0e8e 0x2694393418d8b6a 0x1d1422e89cb0e8e))) (q (q (w 0x16d43a28191031a 0xdd41bd847a831b 0x1c9e07a87fe8323 0x284a4f6c2bf06a9) (w 0x2aa45354a138bb2 0x2c9628c89889553 0x29aa2abc55702dd 0xdd43048a65073e)) (q (w 0x284c39b4b2d880a 0x25020c6c18d0b6a 0xe0c22c45b5878e 0x284e02e83ba9283) (w 0xfd449480550919 0x11842fc8739097a 0x14ac25d89dd08be 0x1d1c39b84210e66)))))) (q (q (q (q (q (w 0x28f202ac7410e86 0x1d0c2e780551186 0x1b9202ac7370e8e 0x1b0c34f87311592) (w 0x6040c2818702f6 0x1cdc02a8ac982e6 0x4b41de867a80ab 0x5b424580f301da)) (q (w 0x4ac0404b3582de 0x20659a848b091a 0x27342fc8739097a 0x1c0c25d846108be) (w 0x173c210852b0e66 0x2cd639b87470e86 0x2adc39e856d1479 0x2cd439f84bb08ba))) (q (q (w 0x1d0c2e787470e6e 0x231438a4b3580aa 0x28443a38737166a 0x178202ac73700aa) (w 0xebc28d89dd083e 0x23163a389a30bde 0x1cf43fc85d31479 0x18a425d845d118a)) (q (w 0x17e459b473d8e8e 0x11743a387410aa6 0x285439e873f0976 0x107c04086268e7b) (w 0x12f42f7851f0bc2 0x1174230845f1396 0x1ccc39c852b0976 0x2063a385f90e06)))) (q (q (q (w 0x189c39f856d1089 0x204591845d1396 0x15439e87470bf2 0x1cdc50a8737031a) (w 0x189c55d87f880ab 0xd52040c7470bf2 0x2b2402a418d82e6 0xa1c2ca40558e6e)) (q (w 0x1c0e2fa8ab08bc3 0x286239cc0950089 0xe3c286473d83d2 0x26bc39b473f83d2) (w 0x16bc2c9405580aa 0x23161c58aec908b 0x17a24d1c1fd03d5 0xf241f349af8a3a))) (q (q (w 0x277621084569397 0x2c1c09c84b30cad 0x17e439a873b00aa 0x284404087429423) (w 0x2ab40bf87311586 0x20dc53283ef00fe 0x124c1d4839d0d86 0x11743f886630c82)) (q (w 0x12cc26a8a7909a6 0x1cd439d8b070272 0x20602a819b0e8e 0x12cc1f7839d08fd) (w 0x1cec02a8b070272 0x173c4ff48378e6a 0xe741498743106e 0x4e425983ef0706))))) (q (q (q (q (w 0x1cd439d8055160e 0x27fe07389dc906f 0x1fc5564a118b9e 0x65c3618837142b) (w 0x12cc26784d302e6 0x1cec02a8b070272 0xcd40aa48378e6a 0x190455686c29433)) (q (w 0x13541ce83ef00fe 0x12cc41b84a90fe2 0x1cec02a8b070272 0x1904361817d0e6a) (w 0x2c1c09c84b309aa 0x20434f87350e76 0x20602a88370952 0x122c21089370e85))) (q (q (w 0xfb41d789950e5e 0x1cec58381390966 0x1d1c2fc80550e6a 0x5cc0cb86c3142a) (w 0x15441b84930102 0x10842e7871c8103 0x12cc26a869f88ba 0x1cec02a8b070272)) (q (w 0x1d1c25085f50e6a 0x1a7a38ec0810dca 0x15458381390966 0x12842fa87350e76) (w 0x1a7e04086e50e8e 0x14044a58a590e5d 0x298c54a87450bde 0xdd44fa83e7140a)))) (q (q (q (w 0x1a7c26784b1078e 0x1cd439d8b070272 0x108454385cf0966 0x1b943a3871d0bea) (w 0x2a62397c08100aa 0x2a1c398872f156e 0x12c41ba83c713ea 0x12cc38e869f099e)) (q (w 0x1cec02a8b070272 0x1d1c04086e50e6a 0x1b0c50a83ee8d3f 0x134c23a839d02e6) (w 0x4e425984b1099e 0x20439a873b160e 0x1a7c3a1829306ea 0xe74532405580aa))) (q (q (w 0x1a7e14382d68103 0xe0238ec4410bd1 0x108455c472f888a 0xe041e985828fe3) (w 0x26564da8054906f 0x2caa4daca6700a9 0xf1c52cc3d30e0a 0x1cd433189b509a6)) (q (w 0x102431687450e76 0x1cdc02a862f0e82 0x266c5454735932a 0xfb4402808d0a96) (w 0x17ac1e382bb13d6 0x2cc413a84b10902 0x17aa240c587069e 0x28142588805888a))))))))) (q (q (q (q (q (q (q (q (w 0x148427284e70902 0x18b43a285150a3e 0x13540ce81a51256 0x18bc3a084090e6a) (w 0x1543a386330e62 0x1d142f789950e6e 0x1543a387350c5a 0xa3c16844818c56)) (q (w 0x1d1628a85088e6b 0x1d0a4cac3fd0cc5 0x11dc14986c313fe 0x271c22e861d08e6) (w 0x26d602a89ab00aa 0x135a4e3ca0b00a9 0x1d044da8a7d154e 0x1cdc3198731138e))) (q (q (w 0x2c0a4ffc0550c62 0x28162f58355088a 0x147c4ff84e5098a 0x1cdc39885ef0a2a) (w 0x1543a386310c66 0x271c3a089b50902 0x170202ac0551356 0x13162f484818882)) (q (w 0x169a272c2bf0bd1 0x136427e474189c6 0xea410285289357 0x271e1e5807a936b) (w 0x18524ffc3f90979 0x31c0dc4a0b9546 0x12643b04a638066 0x29f624c89ee94cf)))) (q (q (q (w 0x153a543c46b0e29 0x119425f4a8b89c6 0x23d62fb88f4952b 0x191a54cc2670695) (w 0xe02556c12b025a 0x133c558c4a9094e 0x4c00787089573 0x15ac3964abb8eaa)) (q (w 0x268e01789a29593 0x1cb2564cac90eb5 0x1cb2576c7590ade 0x28443ae472d8ae2) (w 0x2aee0048aba960f 0x61c3508a0f0e95 0x126425d8173030a 0x187c22e84b30ea2))) (q (q (w 0x126432b4b238ec2 0x188c30f89ce8caf 0x284436249cf8b62 0x1d844e787510c82) (w 0x1d543a785510ab2 0x273e3ae8aed08ba 0x20b64e785b11059 0x1d8431286230cad)) (q (w 0x2bd428a8a0c8caf 0x195c3a8846d0cc6 0x2bb422e87550e9e 0x1d7a32bcb230eba) (w 0x11743b08657105a 0x195e3ae86250c3e 0x20b622084370b49 0x2c8c57689a50cad))))) (q (q (q (q (w 0x273e1fc89da8caf 0x12e232bc6571591 0x2b2630f845d14ce 0x11bc36289a5160d) (w 0x195c22e84b30272 0x2b22576c74f0eaa 0x2bb43a8865707e6 0x2bb6271882c9593)) (q (w 0x276a583c7ff0e91 0x1d441f9861f08ba 0x1d6c20686a10812 0x2b243ac86570ace) (w 0x276e21b842c8caf 0x5b233dc0510cf5 0x2bd43314ac982ee 0x10dc5294b2388da))) (q (q (w 0x2cc61e283ba94a7 0x134a55dc7551575 0xcd41aa4b358816 0x2ce61528314966f) (w 0x56259eca790c81 0x80c4c54b3f8262 0x2aea4c5c0a9015a 0x2cfa5a0c337066a)) (q (w 0x2f40af40d581aa 0x16e42d340bd82b6 0x173c4ee4b3f8536 0x564120807a93bb) (w 0x26943ae424182ae 0x4a446b4b438eb2 0x2d16093816c91af 0x17d43b482a10f69)))) (q (q (q (w 0x8542994b478bf6 0x2d2e0eb825a9693 0x143a550caa10bcd 0x3140de49019202) (w 0x169415d82a6969b 0x2cc41f74b4f8b5a 0x8b611688ea9663 0x7aa5a8c27113d1)) (q (w 0x2d4e284850f0402 0x25aa5aac9a50f61 0x34408d418b8316 0x2d5e20686aa92d7) (w 0x2d6613382650f66 0x151a29bc3af0a6d 0x1432597c54f165e 0xaac16c4b5b8752))) (q (q (w 0x2d7616e81ef0396 0x1f2a5afc2690d45 0x9d458e4b619172 0x2d96206828096c7) (w 0x15925b3c21505f9 0xbc16e4b698486 0xc42874b6b96ba 0x75c12b4031805e)) (q (w 0xbf40eb869e96db 0x7743d7469f84ae 0x248e1c6892296df 0x2c325b8c5150a15) (w 0x129c09c471d8e3a 0xfb25bac4d516e7 0x1fc12d4b77878e 0x2d6e1c58b5a96f3)))))) (q (q (q (q (q (w 0xeea593c8bf164d 0xe7c44b4b7b878e 0x2dfe26d859096fb 0x153a5c0c51f0b05) (w 0x1a5a5c1c5490792 0x18bc4ec4b8592e2 0x20b6416872293b3 0x115a5b7cb6f0ea1)) (q (w 0x1bc25c3c0f50bae 0x6143524b898652 0x3a41684b8b8efe 0x1dcc09286fa971b) (w 0x2e462ad8548971f 0x17aa5c9c56b1479 0x20f45c5482d905a 0x2e5631e87e69717))) (q (q (w 0x2e0c2a48b69062d 0x3c004867896d3 0x243864b978f8e 0x2e66009876d001e) (w 0x164a5cdc1d50375 0x4c3884b9d8842 0x2e7e3c18009001e 0x16142c483cf11c5)) (q (w 0xc6411a83149743 0x2e961c780389747 0x142a5d3c4e30a1d 0x10e42164ba989c6) (w 0x126424d87009757 0x1bfc23586bc975b 0x2ebe20a858888d7 0x2ec63b4849b0dd1)))) (q (q (q (w 0x26f25d9c4990919 0x182c59c49bd894a 0x2ed65d684ba9673 0x17a25dbc60d0449) (w 0xcac1aa4bb99606 0x2ef61fc8a3e9777 0x5540ac83d500f5 0x121e2d78486977f)) (q (w 0x2f061ba83770961 0x2572465cbad1195 0x1364299495d9782 0x182c06585a88a67) (w 0x13a42854b399672 0xe025e0c60d0c16 0x139a208c411082e 0x2f0e2a6854b0c12))) (q (q (w 0x17a42f583a91459 0x11041bb8a2e978b 0xc52517cbc50b82 0xaec15f867300ca) (w 0x16742734bc78c52 0xdbc20a8ae09793 0x14542c24bcb86ee 0x2f3e31f8626979b)) (q (w 0x16525e8c2150a6d 0x10641c04bd38842 0x2f5e249861497ab 0x2f661d4839d1019) (w 0x17ba5edc31b02b9 0x145c1c04bdd8a36 0x4ea5f0c55917bf 0x73c19e4be380ce))))) (q (q (q (q (w 0xf1c532433b8676 0xcf631489f5112e 0x222c3dc86370fd9 0x258c42a877e9117) (w 0x1d7c23486c490ab 0x2f961d2852892c7 0x2f9e3d6846316c1 0x2fa623184690d9d)) (q (w 0x2fa436e84650f6d 0x167c06682aa97d7 0x119436b459f8576 0x11943da4bed8f62) (w 0x3141554bef8db6 0x1125f8c2dd05ae 0x19044284bf3874e 0x1104593485186ea))) (q (q (w 0x2c9e2f78ba10bd2 0xb5a5fac6091059 0x2e825fbcbf10612 0x5d45014bf98a42) (w 0x11742f78bea9407 0x29663478a5897f7 0x2ff613d82751575 0x5b25ffc96d02d9)) (q (w 0x16f41c04c01824a 0x9cc13c8aba9807 0x301e1e7854c980b 0x5c2604c0d70241) (w 0x2143244c0b81c2 0x15bc41d4c0d8cd6 0x303e5778c089077 0x30461ba837b08f9)))) (q (q (q (w 0x298a274c36b09d1 0x1744e34a6386d2 0x28b627a8a2c938f 0x2bb2563c609158d) (w 0x65459b4aed8c12 0x30560cf89c09827 0x16d2347c3670d1d 0x183456c45b586d2)) (q (w 0x305e31989e895b3 0x228206ac33101a9 0x182c59f48a18026 0x10162028b80967f) (w 0x23d2437c62d10dd 0x17e44f348f58c5e 0x2ca62e78b289833 0x2cb2481c1751205))) (q (q (w 0x13dc5f04b2d8c52 0x2d263028b4897c3 0x268238dc37b0e35 0x13c41b649a1915a) (w 0x24a61af892886db 0x2b7a5a8c63d16a1 0x22e45e24adf8c1a 0x243e2eb890e978b)) (q (w 0x303a60dc1c917f1 0x18b44bc4c0f83a6 0x28ae2598a2a983b 0x1842332c1d10cc9) (w 0x18b454b4c1f8c5e 0x30863198614952f 0x19a24f4c62f13d1 0x18dc25f4c238ace))))))) (q (q (q (q (q (q (w 0x2a162ff8a84984b 0x2402158c6390561 0x174455049018b96 0x3f400380fe9543) (w 0x3fe0ea88a081fb 0x1092450c5f91449 0xa9459c44258b9e 0x2ce62b78b48944b)) (q (w 0x307238dc4b30e35 0x17dc6114b498bea 0x308e31e8822983b 0x23ea588c63f1621) (w 0x173c34548fb8c7e 0x309e0cf80fc8d17 0x30a63dc817b0e01 0x169a5ccc76d1731))) (q (q (w 0xb622e1ca610b86 0x1c0f74c2b856e 0xadc5fb8c2d8556 0x13d427b8584985f) (w 0x30ce01682dc9863 0x6e261ac0cb0b59 0x124261bc00f03aa 0x134a61cc3ed075e)) (q (w 0x1a41114c3b8d1e 0x88a61ec5490a8e 0x21fc56380690466 0x31060fe8bf0987f) (w 0x1242621c5150bd1 0xaec16c4c458842 0x2e0c2b24c478bd2 0x4c3464c498a92)))) (q (q (q (w 0x312e3e58009001e 0xe6e00283b90735 0x6a2626c9dd0f69 0x1f2627c40d0812) (w 0x8045d04c5187ae 0x17a42208b0298a7 0x9ec29083530bde 0xc445db83149607)) (q (w 0xc52188c00d0186 0xcac0e788b712ee 0x315613d8352976f 0x21ba62bc9d30269) (w 0x182c1894c598942 0x170c0f2869298b7 0x317e1508ae718bb 0x318609384a10f2d))) (q (q (w 0x318e58f81fd15cd 0x1f2c3e385b10f9d 0x215c2d88b9698cb 0x2400780130d1a) (w 0x1c09a4c6598ca 0x3c00981be98cf 0x3fa634c4f30012 0x4c0dc4c6b852a)) (q (w 0x754637c00f18db 0x1f9c2d887e298e3 0x2dfe5bf86f898e7 0x31d621e843b0585) (w 0x2cae595836507cd 0xdac1b3837115bd 0x23d624c88f498ef 0x31aa63cc03707dd))))) (q (q (q (q (w 0x31ee18c83170666 0x31f6139827918d5 0xd5a62dc2a118b5 0xd416e4c7f8332) (w 0x2b9c01982d89903 0x31ac16c4c838542 0x12ea642c03303c6 0x11a44ee4c8797d6)) (q (w 0x322e07c811c9913 0x17ba619c02f1865 0x3ea646c3a50746 0xa542e04c8f88ee) (w 0x8fc2a44c918542 0x7946354c939892 0x185264ac2d905ba 0x17ba243c48d090e))) (q (q (w 0x118c25d4c97898a 0x326e28e8c969933 0xd6426882030175 0x68c1ac4c9d8346) (w 0x182c2b9899e993f 0x2c3438e89389943 0x4c360471d8a2a 0x1b4c00486d3001e)) (q (w 0x3c0048690961b 0x6ea651c7bf0026 0x250a652c0130012 0x250e2b784db0baa) (w 0x329e2b8856f0fa1 0x193a654c56f04b1 0x20c12d4cab8a2a 0x32be3028300995b)))) (q (q (q (w 0x1b5246dc60111b5 0x17441664cb192e2 0x8543ac4cb3851e 0x2438c4cb58e92) (w 0x1ea65bc00f0026 0x32e60af815900b2 0x1b1a65dc1270dd1 0x39c3624cbd81ce)) (q (w 0x6043554cbf81ea 0x3c00b4cc182fa 0x32de3d68cb69987 0x3c00980090cc1) (w 0x4c5cb4cc58f7a 0x33260418918998f 0x2d12665c6a30ede 0x1aca666c6e90106))) (q (q (w 0x334610a8ccf8106 0x20ca669c4691421 0x1fea66ac083030a 0x33662b78cd7842a) (w 0x4ea66dc40d0b11 0xb3a66ec011002a 0x13c1164cdf81ea 0x316a670c25b04ae)) (q (w 0x77466f4ce3843a 0x339e64282dc99cb 0x1592674c28d05a1 0xc440dc4ceb87ae) (w 0xcc15f81cf178e 0x33b615d82d705b2 0x12ac283840107d5 0x10b421087b50b5a)))))) (q (q (q (q (q (w 0x124c2228067091a 0x1c64036815f02aa 0x5e436786f101ee 0xd54355877f02fe) (w 0x5c40b9807f0106 0x18a4303812f0ffe 0xcc07082c1057e 0x1da415d82d705b2)) (q (w 0x72c3c989fd19da 0x1eda677c7370576 0x17442e587b50b72 0x33ce2fc87b899e3) (w 0x5cc67ac2b902d5 0x1bc267bc3551326 0x16fa67cc7b91142 0x9c60781210882))) (q (q (w 0x5640af885f00ee 0xb0415f81731716 0x1234249816b01fa 0x108467c80e10f26) (w 0x236267dccf30f6a 0x23663148123025e 0x5640aa80770955 0x33fe0bc86f099fb)) (q (w 0x26dc0b98b8b19fa 0x33943d74d018efe 0x4ec3398225158a 0x30c42f842d000a) (w 0x16e42dd886b1a02 0x73c31487ad19f6 0x1d4467887370582 0xaec15f88d919de)))) (q (q (q (w 0xafc07080fd19ee 0x27e45ef4ac599de 0x1ecc3d784e30c9e 0x1eb4464856b0ae2) (w 0x2f7e39b86290f26 0x1d4415d88d9136d 0xafc1aa817319de 0x33c4679862691b3)) (q (w 0x236442a8cef0ea2 0x1ee445387b499cb 0x10845378caa914f 0x20c0b74cfb8f6a) (w 0x64c681c6ab1a03 0x1104367811b02e6 0x33ec3db85bf121e 0x72c3da842119f2))) (q (q (w 0x1d4467882c10b5e 0x236442a8ac519de 0x1ebc2b587b30c46 0x236667287370ae2) (w 0x339446c85bb17bd 0x1d4407a8cef0396 0x10844a245bb99de 0x13e427a85e691b3)) (q (w 0x1d640ee87d0928b 0x2ce2562c25b1076 0x18a45a14bdf8aa6 0x2a410182829687) (w 0xdcc4d04ce5815a 0x16a24d0c36b06d2 0x9cc1ab4cef8542 0x91411f80ac99e3))))) (q (q (q (q (w 0x33ee041816c99f3 0x1fc4194d05825e 0x342607c82dc9a0f 0x782685c5670c4d) (w 0x7612b8259003a 0x72686c1310629 0xb5a00ec6450ca6 0x1fc1f7465398d6)) (q (w 0x344604588d09a1f 0x2762689c0f90235 0x7f432749d98ace 0xc842fd8a229a2b) (w 0x346612f8c169a2f 0xd2268dc4770bd5 0x161a68ec3210c66 0x189446f4d1f8836))) (q (q (w 0x15641da854c91bf 0x12cc20584d49a43 0x12cc59ecb3d1a47 0x134425384109a4b) (w 0x60c5a84d2789aa 0x16b4530842c96a3 0x34ae1748d1c9a53 0xd62696c9610829)) (q (w 0xafc19f4d2f832a 0x34ce0ce83549a63 0x190a5dec62f1779 0x29c41c040f181e2) (w 0x2634209841915de 0x34de1fe86409a6b 0x34e61d683a70b11 0x46c08b802911dd)))) (q (q (q (w 0x18e431348ef857a 0x34f606b82c29a77 0x134269fcaef0bdd 0x10426a0cadd08da) (w 0x350e26884d308de 0x189a6a2c1251405 0x35262ea8d478ae2 0x19926a5c267182d)) (q (w 0x27e438e46658882 0x144a38ec4e3101a 0xe5e27e84ff072e 0x161c45f83d30701) (w 0x2a2e3048a8a8a27 0x336a38ec6090e39 0x97c1a84d4d84fe 0x3ae07580f09a9f))) (q (q (w 0x3c66918a790cc5 0x84c0ed81d9129d 0x6941ac4d51841a 0x2136259884c9aa7) (w 0x4e46aac66309a9 0x198a6abc4a70952 0x356626984d50952 0x356e04380850c8d)) (q (w 0x2cd253ac41b14e9 0x10fc2894d5d834a 0x357e20485888a27 0x17ec24c812f090d) (w 0x35862fd812f10b6 0x358e31f83211531 0x161c2c4855f15d5 0x2bac2098bd495d7)))))))) (q (q (q (q (q (q (q (w 0xbf405c8a068827 0x1d40564a078602 0x2f1415d8a2e97ab 0x359e30286269acb) (w 0x1622492c4191249 0x11f220cc5170832 0x28ec2f74d6996b6 0x146c23c85ee9ad7)) (q (w 0x35be33184d09adb 0x35626a1c1a11a85 0x2a2253c4a7082a 0x35c19c410f821e) (w 0x8ec089815e9ae3 0x4826b9cce50152 0x23bc16a414f829e 0x161216ac2b70396))) (q (q (w 0x14544fe48ef964e 0x20bc45987d0964f 0x17242e787e8905f 0x35d62418b869167) (w 0x23fa6bbc4990fd9 0xa408e48ff8c52 0xcc41998aba9af3 0x35f6132891a9af7)) (q (w 0x1d846bfc0830a61 0x35fc4324d818e2a 0x36060b980551b02 0x360e3c7891b0ec1) (w 0xb7410581d704a9 0xc6c09180e1062e 0x18a41a5816d02de 0x361602a825584ca)))) (q (q (q (w 0x36146c3c08300a9 0x95604182549b0b 0x215438a8d850f1d 0x118c6c2878c9b13) (w 0x21540b98d811b12 0x363646584ba9b17 0x48c14385e30629 0xba407a89b7059a)) (q (w 0x1a9431481730d42 0x5cc38a45e38b92 0x1aec35c84631b1f 0x178c35c4d8b9b16) (w 0x31ec11b815c8bc7 0x1c526c8c3330c52 0x1aec35c8d9388c6 0x365e28c8cda9b2b))) (q (q (w 0xc5418c82350681 0xdb26cdc6291b33 0x227c3af436d87ea 0x118c4e84d9d8dfe) (w 0x27463c7878d0dd6 0x1d846cfc89f0e01 0x5cc6ce8d931b43 0xb626d1cd8b0326)) (q (w 0x21546c64da595ca 0x8e418b4da788c6 0x15bc3454da98486 0xd041dc88cc8d17) (w 0x36ae3148221062e 0x141c25e83f307d5 0x1a403089fd1b5b 0xc640dc81cb1942))))) (q (q (q (q (w 0xa845738c831b36 0x1bfc25287a50c52 0x15bc5264daf8fda 0x3e40dc82210fbe) (w 0x18a416b82d90632 0x29326d8c7a5117a 0xb740f487d70ae2 0x1a2c3ef4db381f2)) (q (w 0xa546d9868d1b56 0x21546d787e91b62 0x369c3f68055117a 0x1f926d7c1730326) (w 0x1f7c46f83eb081a 0x1a403084d90a0e 0x6e4650820b0442 0x2b9c6418d9b0632))) (q (q (w 0x188441888b30542 0x1e9445e86291b5e 0x5cc0c98da70fda 0x36be54e82d891bf) (w 0x36ce0918db18542 0x36cc6dacc610fd1 0x369c3f686ff11be 0x368c4e8819302e6)) (q (w 0x362c0c9885502e6 0x3d447e88fe91bf 0x1d444358ab310da 0x96a47fc77f10aa) (w 0x8841328083194e 0x1c6439b81d703ca 0x32dc4eb88bd05ae 0xc6418a83310666)))) (q (q (q (w 0x21b45ce49d18c52 0x1ed42d88b47050e 0x1dfc35589d10542 0x16c45ce49d18f6e) (w 0x320c1438ab38f6a 0x1c642fc80f905b2 0x23fc4e881330262 0x1ee43db886d02e6)) (q (w 0x21ac4694b9d91be 0x2e765ce81ac91a7 0x1ee43bf88d30de1 0xb640708cf491a7) (w 0xa845a38ab29b17 0x2ace3dc8d8b050e 0x234a243c4870f69 0x1edc5ce81931566))) (q (q (w 0x234e0b988df10da 0x12644ad8b090bd5 0x196e32d861491bf 0x256e1ae836108b5) (w 0x237a125c24b00a9 0xc5418d88df8bf2 0x9941a54b478c52 0x230c6558ca6973b)) (q (w 0x17042ce86271b17 0x57408880d90bd6 0x368e10e823700aa 0x2154469817311bd) (w 0x286c29087f891bf 0x28f451d8db38bde 0x21540b980ff0932 0xfaa6dbc8d31172)))))) (q (q (q (q (q (w 0xf44298807f1282 0x271c02d807b08ba 0x35c15d815d0bd6 0x64c46981731b6e) (w 0x3d4314831b062e 0x73c0e48da280f7 0x234c2fc8b4700f6 0xc6c18b817310aa)) (q (w 0x36ca03dc62911be 0x368e31389c78cae 0x32a26d9c45d0e29 0x1544b6875904ca) (w 0x17ac15d80ff043a 0x1ec3508da31b66 0x237c18d83170416 0x18a40b98b470bf2))) (q (q (w 0x234c45c819310aa 0x48c0b989b680f7 0x237c0918bfe91bf 0x1ee0c9817300f6) (w 0x5aa46fc56f00a9 0x12645a3c4bb08a2 0x2c2450d4bff8246 0x1d6a654c3331576)) (q (w 0x368e2f78515177a 0x14741c781e70a19 0x8dc02d8abb0e12 0xc5c6d1811102ba) (w 0x5cc14d82a51952 0x12640c986a10c52 0xc541988ca89b6f 0x18a40b984991b6e)))) (q (q (q (w 0x173c3ab875d17fe 0x5cc03d85d70ba6 0x1d1a03dc8d310aa 0x1aec0b985310106) (w 0x35fc02a47478326 0x2e1e22e8b8697ff 0x1d1c3b04db78842 0x361c0b6407b80f6)) (q (w 0x19e26dcc1230e8f 0x174c2e787d5162a 0x11746bc82dc9b77 0x36e400b8d8f01f2) (w 0x4cc09f88bd02e6 0x7a4653413f8326 0xb7463d8055043a 0x18a407c89d70012))) (q (q (w 0x8046c88c6a9af3 0x17a4086811105ba 0x22088c8b90bd6 0x5726dec9d71b22) (w 0x16e314831700b6 0x12646dfc5f90c29 0x1484496834a9b83 0x16c18d833318d6)) (q (w 0x17bc6de81bd00b7 0x3244240837301b2 0x5cc15082950222 0x370e45e88b90326) (w 0x17bc100800f1735 0xcc4199810d01f2 0xc6418a82d905ae 0x2154314813f1b86))))) (q (q (q (q (w 0x1ec46988bd1172 0x2e6e10085ee827f 0x17bc6de805b10ad 0x444648848101b2) (w 0x22e40b982a1052a 0x1caa02dc193117a 0xcc4199810d1736 0x16c18a82d905ae)) (q (w 0x1ec09f86bb1b72 0x215431481730326 0x16dc06f405b91a6 0x1b9a03dc5eb023a) (w 0x5ac252813f81ea 0x15742a64b9b8976 0x2e6e22e8b9a9b7b 0xec5cd8a9d00f5))) (q (q (w 0x370e06482a90246 0x48c6e189b70e11 0x173c3ae4dc38192 0x2e6c2f54dc58bae) (w 0x2e6e0918dc30576 0x2841c0893d07b1 0x1ec2d785b70082 0x28ec00888b90bd6)) (q (w 0x1ee15485f902e6 0x310c2808c930ac1 0xe441f583d90156 0x11e408a8aef0802) (w 0x73c15d85eb0bd2 0x16408088cb00f6 0x14008805f00ce 0x5cc18680c91736)))) (q (q (q (w 0x16c0d688550c52 0x36fa03dc8d31172 0x28631485a90b5e 0x26dc3738c610eb9) (w 0x276c2cd85ea822b 0x4543148d290142 0x32c050430d8246 0x48c4658115061a)) (q (w 0x215431483130636 0x5ac194813e8143 0x18a42d485af0c2a 0x4d406585f9022a) (w 0x45603281231196 0x23ba09fc3290cb5 0x454050430d8a42 0x234c0b9807b10aa))) (q (q (w 0xfc08e407b80b6 0x4564db87608143 0x1ee091817300f6 0x15bc37b887f0df1) (w 0x15431385618ae2 0x18a418b83410486 0x356c02a43418bae 0x1b8437986ed0382)) (q (w 0x87446f86f88dc3 0xc9c19286e08de7 0x3fc32d81f30a62 0x1bcc31346e19172) (w 0x175c14d83410dc2 0x4fc51c8d9b0256 0x26dc46588550bf2 0x1bdc47d86fa8683))))))) (q (q (q (q (q (q (w 0x164a370c5710ad6 0x15cc6cd45938bae 0x17ac2d78593050e 0x1bf421089dd08ba) (w 0x17e407a813f0c52 0x5cc42a88cb0682 0x1ee469805b00f6 0x1b9c19484a50cb5)) (q (w 0x5cc03d88550bf2 0x2f3203dc05b11a6 0x227a09fc2430476 0x1d84380834182e6) (w 0x17aa03dc05b00f6 0x221c37e4573908a 0x1bce18d832918b6 0x189a49ec24d0695))) (q (q (w 0x5b402a893d131e 0x4d403286f302d6 0x1bce45e81231196 0x15ca4c7c85502e6) (w 0x108438a857388ba 0xa1c15086fd0b9e 0x18a418d8329062a 0xb640868b0a9737)) (q (w 0x2aba649c2a11b36 0x2e6c02a86fd0dc2 0x6f401d8c8a9b7f 0x17ac64883730892) (w 0x322e0b98b09117a 0x36ac3ed88fb0fa1 0x15c42b7856b1916 0x232c0d6829500aa)))) (q (q (q (w 0x4342f54c8b82e6 0xc5416c82bf1b57 0x322c6e1c6291b36 0x2d1e0938b469917) (w 0x2e6c6df8c8b0c4e 0x324c42a81731196 0x221a4c7c5f9131e 0x232c15087eb0246)) (q (w 0x48c0b98dae910f 0x322e2ff87ea9737 0x263c5cd82a1110e 0x2e6e40c8700910f) (w 0x221c64987eb1196 0x234c02d807b131e 0x221c64987eb0bfe 0x234c02d807b131e))) (q (q (w 0x1a94680805480b7 0x5cc0c9874b01ea 0x1baa443c1ad00f7 0x16c3a5807b0682) (w 0x36e4422811080f7 0xa843c5887d0842 0x2e7a088c173050e 0x8040998bc71b22)) (q (w 0x3e42f785eb0e22 0xb6416b810d020e 0x444083c8bd0f06 0x41c150878b0bea) (w 0x1ec3c788d3035a 0x1e2a083c05b0d4a 0x1bac25282a11032 0x25ba088c78f0326))))) (q (q (q (q (w 0xb646e1834181c2 0x64c0b98111108b 0x1e3c03d81070bf2 0x1cda02dc8d300b6) (w 0x5cc5ff407b9afe 0x41e02d87510d56 0x5cc088c89f0de1 0x16c3a881070326)) (q (w 0x21540b98d84820f 0x1aac083805b0efe 0x31843da473780b6 0x21144c7c7b90542) (w 0x21160c986f102e6 0x41c469805b0e6e 0x41e093869880b7 0x1a6239bc89f0df5))) (q (q (w 0x234e44f85310106 0x15446988650975 0x1525ffc8cb1116 0x25b45a24c9391a6) (w 0x6540cf8c930dce 0x9ec1864c9382e6 0x1546bf86ba861b 0x14846354d918ec2)) (q (w 0x1f8a6dcc5ef16c6 0x1ada6dfc6fb1032 0x36fa6e1c6991032 0x12ec5de845d1b72) (w 0x36e615086311172 0x255e58e823312ad 0x5cc1508db91b85 0x3a6dcc19f032a)))) (q (q (q (w 0xcac0ea4bc7978e 0x2f1c09a81b9062a 0x3e42f785eb0402 0xb6416b8655021a) (w 0x22e445e81950c52 0x36e45cd87ea9b7f 0x6544658dbf0542 0x18a44ab4b9b9926)) (q (w 0x322e2fc8c8a92af 0x16c5cd8c930542 0x215c2fa86789b73 0x17ac4348201178e) (w 0x195408680f90bde 0x2e6c6dc82d905ae 0x324c45e86291172 0x36d437f4b9b80b6))) (q (q (w 0x222c46584bb08c6 0x322c40c4bc78542 0x2f1c3f587011196 0x26a437f48198542) (w 0x317c6344bc788c6 0x268469481b91372 0x12ea6dac2d70c52 0x2f1e16c80e1178e)) (q (w 0x2e6c40c888b1196 0x16c649819502e6 0x324e6c38b449737 0x1aaa43cc62910f1) (w 0x2e6c649c6f11926 0x5cc02d8195033e 0x329c2ce8c4280b7 0x362c2748d8b1186)))))) (q (q (q (q (q (w 0x20c13282591737 0x82c0e4821d00aa 0x96429889c69b0f 0x154105808304ca) (w 0x361c45c829b01fe 0x17ac2228af0938f 0x271e24989c71476 0x1543598b9b14bd)) (q (w 0x2ab251dc1c9043a 0x7044db8055010e 0x7cc2988327064a 0x22e414d80ff0cb6) (w 0x28ec356869b0d4e 0x164a32dc6a10bae 0x2774210845d1546 0x3d4143865b0d6e))) (q (q (w 0x271c2fc84930d42 0x21540b988871b22 0x6b40a58141062e 0x36040d6c62900b6) (w 0x12b20d6c1ad0bc6 0x6b602d81ad0326 0x18a40a581410629 0x16c0d6814b895a)) (q (w 0x164e2228c90835b 0x21542498173146d 0x178e02d81ad0b26 0x1ae232dc4631b11) (w 0x118c3c6846304aa 0x64c02a88551b1e 0x1fb234dc173035a 0x5cc34d86bb0cb6)))) (q (q (q (w 0x12b42f18193035a 0x52e02d814b00b6 0x52c0d6c1950959 0x1ec355414b80b6) (w 0x1ee0a581730326 0x1ee03d84ad00b5 0x1d444228d850d55 0x1dfc42a817300f6)) (q (w 0x5cc47f407b8296 0x1a2c3d845e38296 0x64c0a089d08cb7 0x1ee403d85e3095a) (w 0x1eca03dc05b0296 0x6b403d41418c5e 0x174c3ab405b80b6 0xea423e407b8bae))) (q (q (w 0x52e2f585e9087e 0x6b6290851d0ff1 0x1034290827d0b11 0x178e2b589cc8b13) (w 0x324234dc21d1721 0x145462185ef0882 0x1c7628a871c8d5b 0x21160ea800f1949)) (q (w 0x4d2443c44f0919 0x1f7209ac013001e 0x292247fc5ff0c06 0x21124a5c94b06ce) (w 0xc5c274821b143a 0x36ec3ea813315b2 0x22e431485d30b9e 0x271e14a82a1117a))))) (q (q (q (q (w 0x21c248cc5711231 0x10cc1de808501d6 0xe64246848f168a 0x126c0b584bd0976) (w 0x21c60640eb824e 0x2d142138433077a 0x12ec1cc848d091e 0x17fc093849b097a)) (q (w 0x10ce3378388884f 0x274613b827d01fd 0x1d6a51dc3b90a99 0x92c0b747378e6e) (w 0x88451d424b9236 0x221c0b5491b8c52 0x120c22b48878976 0x1ec251dc4bb02d6))) (q (q (w 0x99c3d94a498c06 0x2a8e1fa88e894bf 0x18a418988790449 0x148413e858495e3) (w 0x30363e38cc69737 0x1d6a125c24b059d 0x25243404ca5936e 0x6e416b4307860e)) (q (w 0x3606004800f198f 0x339e45c80f919cd 0x1aea6c2c4990fcd 0x112406f4d878932) (w 0x362e3148da89b13 0x363e37d83290fcd 0x2afa6c8c1270df5 0xc6255fc6290662)))) (q (q (q (w 0x1c026d4c0ff108a 0x17e40754db9968a 0x211409a83189b87 0x2d143734dc78c52) (w 0x2d2e5a582dc9b93 0x22c613e88b105b9 0x9443518d170d75 0x35fc35142518106)) (q (w 0x1de268bc8330e92 0x94468b4dcb9066 0x181c4434d1780aa 0x175c4e64dcd825e) (w 0x37463a487791b9f 0x20c07a87ff0d45 0x1ba26e9c05512da 0x1d943b587791b86))) (q (q (w 0x1da26e1c7490e16 0x1c9c3a54dd58e4e 0x1dbc28a8d6a9baf 0x5cc2b585710ee6) (w 0x29b6536866a9bb3 0x1de424c8dd91479 0x376e0708b4a9bb3 0x377624c89911a01)) (q (w 0x1a8c0b98dd90ef2 0x221a6ecc05b00aa 0x1ba409387790bf2 0x64c0b98bb11bbf) (w 0x37326ecc05b1bb2 0x20cc0418de19b0e 0x5cc6f2c0551bc7 0x20a433e4de79bb2)))))))))) (q (q (q (q (q (w 0x37326f4cc19050e 0x379c0c98deb9196 0x1bf26eccdd902e6 0x232c30b4de78b9e) (w 0x1aac2c381930aa2 0x2d6413382650f66 0x1ee4190834b04be 0x1da402a860702e6)) (q (w 0x26fa6ecc05b1bb2 0x5cc4df4ded88c6 0xf6c2c34def88c6 0x37be6f787789be3) (w 0x1dda6f9c2050501 0x37666ec805b1bde 0xd2a128c2511065 0x2eb46e64def914a))) (q (q (w 0x378e0b98de30326 0x189a6fac1e517e1 0x378c6ec4df7913a 0x93460b4dd980aa) (w 0x9244194de39066 0x4bc1908c170602 0x37e63dc82498c0e 0x1540b98dd90ed2)) (q (w 0x143a6ecc85500b6 0x34143524dfb87be 0x126c6e64dfd82e6 0x5cc6fe81930dd6) (w 0x37643b1877f00aa 0x26da6ecc85500b6 0x2c38e4dfd830e 0x35c06882a9002e)))) (q (q (q (w 0xc5418b821d177e 0xaa6357862915b2 0xaa418d8d8711f5 0x1ac43598dfd0246) (w 0x61c4b680830d6a 0x1542b785710ad6 0x23ee0c385308553 0x1d5c32b8ab70eb5)) (q (w 0x23ec02a85710ad6 0x36cc2f742a98552 0x1ad435885150d76 0x34a443c81be977f) (w 0x37fe31482a11906 0x230c56c8b150d01 0x1982700c8bd0ff2 0x1ab46bc87d115b2))) (q (q (w 0x18a47008315052a 0x1542b785710ad6 0x2efa701c8b9117a 0x15ac2b882a904aa) (w 0x61c31f80551bb2 0x2efe2fc87608553 0x3d42e98e058c4e 0x61c0b78e078c7e)) (q (w 0x82c12c4e098106 0x48c1328629062e 0x382e041818702da 0x382c1988a671951) (w 0x61c0b780f50eae 0x1aea654ce090106 0x175c5e74e098bf2 0x382402a8ca90d42))))) (q (q (q (w 0x1aea654c0551952 0x36ea705c63f139a 0x271e45e89c710f2 0x61c706c63f04a9) (w 0x23a609588e89c1f 0x37fc70489c70c4d 0x7945734e11917a 0x1ac435b800f1c27)) (q (w 0x339c2e985cf002e 0x384419883331c16 0x32a445e88b91c1e 0xaa631f80550552) (w 0x1d7a654cd830fd9 0x61c31f85311bda 0x61c31f8ca90106 0x361c25d4ca984ca))) (q (w 0x18fc65486b908c6 0x383402a4ca9830e 0x383c6544d83830e 0x61c6ca80550552) (w 0x2a98552 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,149741191130533855208480968389040770711586),(24,127008760782983),(33,7822338328240803946633),(42,46),(45,1008928924628164761),(49,8486502187386504020107),(61,15436529783),(64,8634076144924318335177),(80,7969754632302258978961),(93,8154433764212744593544),(94,8117414157133615882380),(106,8117409665079062012051),(111,116560246309013),(117,21270122634147626213672285816425283613),(120,616563056637872149712663191697),(126,12215058583),(127,1026919683100868776),(131,85771570864144),(135,537328847096122237376208683148),(136,1008892084880859168),(138,100063879888922),(154,8412526040113757782171),(155,12483526811),(156,1026944424327389378),(159,1121528813870096557),(160,1080987064529297504),(163,121508115734677),(165,1121530462668038296),(167,66801121247810366739685512),(197,4722659249284238778385),(198,12953550881),(200,136354476007629),(214,136904835407983),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(240,10847144912192706764806),(245,100066833784966),(246,126456052383911),(247,126455112851590),(248,126456052375686),(267,2170465435547780508135207559380998),(268,2150183021712667094620374800023562),(273,102266125508746),(274,128654404575370),(275,128655344099466),(278,16616688737389691836617105506075492358),(280,2271899778577775247328590166507581),(288,544755278406032920444406988938),(292,562985691509022752),(293,316949224416825059067960754198),(296,56220363774308781700538400),(298,552177781555431413986208514065),(311,4612231016109069262889),(329,133605763907630),(339,837769598330101906),(340,4543811930510834585501820856836161),(341,1089973376486105234),(344,72846488431799445993488416),(346,1427417854162581457445396562946634865632149570),(348,123155772080155),(362,57128497300361709953925264),(387,594268347501865850701215776880),(390,75264524628581574751125673),(392,6936818042713188524179),(413,105565801365660),(414,621516630368206037592755945606),(416,10403110944),(419,562985691509096496),(438,19940793260981850029514220887196844084),(452,1468229558448218118),(456,69520909383212929630978182),(459,7301964598591474088643648282755110),(461,1058472371168592011),(473,1486246156249423882),(477,128656552321162),(479,9224218816399394660499),(500,999913480042897543),(513,132506252296390),(514,136905372827849),(520,8412728724089973784721),(521,616566985757421325704538464401),(522,8892357587952331268290),(524,1085494517279621265),(530,7718092819),(531,2596433185703173907707920195518493),(533,16242082003),(534,14228807826),(535,16242073746),(537,1765467133854670854),(538,1000285777286411092848921640994),(565,9150287705671201398812),(576,134706416525492),(579,340319588915406300991303688816728058855450),(593,1085496716772614289),(595,5050916747325275241643025536123037),(598,15034196124),(599,508960090112655377),(609,137454054777041),(610,1121529363693248692),(622,194620672491619),(623,194621209362531),(624,194621209395299),(626,136904768463029),(627,16242229475),(628,16242262243),(649,72846193342493847952310448),(658,1080992019110232232),(659,1117020816129196200),(660,1117024664621220008),(663,2596457951153826611662344103362642),(664,3691249678),(665,8375371309099063795754),(667,7489927593560938135594),(683,8191291182326625861654),(688,73450951170489219281182748),(689,8892384613399460028624),(690,131957301805228),(697,75260133808052635177730098),(703,1085497816351514784),(708,136905372278929),(713,1103503417291497651),(719,134704335896755),(729,12027808616895656640584),(730,1026942225236975816),(733,1103505068974841952),(735,136355885498580),(736,134706416484532),(737,9224489063168194543794),(752,6604483882421463040082),(753,576529479699931183),(760,1121520015226888345),(780,7121280980950168371356),(800,8412728726838417309849),(801,14351864145614343323654),(802,14315123789751604543522),(803,14942159955973048975366),(804,15089733908562725388294),(805,15089887040847405711394),(806,14499591230488700059682),(807,1044962122311057576),(808,3187015),(809,8412557571358731862182),(810,1126006022265520301),(811,119309226336310),(813,8634085103189063630895),(814,282280554095039643588122443794),(815,9596829722),(816,1035908187906162790),(817,9187505493132019597506),(818,74055598826993988536762541),(819,14647165200672710262850),(820,563017031550378094),(821,15052993570294320398402),(822,3959603214),(824,252561531298705554139634548742),(825,1126034609567867050),(826,3318091),(827,999913480042930315),(828,1089951383434608754),(829,32039338462675541940101126),(830,32437740740630),(832,1080944184179867760),(833,702641815480746012),(837,70376462573615),(838,1116972981198831736),(839,1026942225639629000),(840,1053922586415644778),(841,15705358563),(842,136355079839911),(845,9224457533572756496557),(846,68010231737543660301041803),(847,453122930674501371435466219562),(854,9187564043223696859315),(864,684627416971264024),(880,41375385699555684771690882834358337564),(881,3959660569),(889,2497938023855141497108449618001342410852409376),(897,576529479498580071),(898,1121528814205984976),(900,819735405792378934),(902,837749804301860922),(904,864771402066083904),(906,68725987016736),(908,1008886590141939808),(909,123708817064096),(910,616567590700050082071458627766),(912,64876689539127),(913,1126034063570518228),(915,3959873568),(917,98967590600828),(918,100063008055350),(919,9039931538342447481026),(922,4353949547791886106646),(923,1080963976596946976),(924,7379494858986439647366),(926,127008761110663),(927,127558852468871),(928,9224471048770289459378),(930,1121528813870399686),(931,2147696657),(971,7718273050),(1015,1008885488952279089),(1016,7718273098),(1017,131956831281254),(1018,1026942225639678146),(1019,122059348320398),(1020,16108011631),(1021,495422350444281873),(1022,4722659247634904252433),(1023,3959685142),(1024,53330676506646),(1025,9150422796067836272662),(1026,136904030486741),(1027,1058467971981254798),(1028,1126002723125698587),(1029,123157785346075),(1030,1094503917638443206),(1031,126456320278555),(1032,70376663924795),(1033,544971293066526745),(1034,576527830432489575),(1035,137454793089219),(1036,614085966231353576299690729504),(1037,68916963049800270660255886),(1038,1026937277300359313),(1039,4058747597217511890986),(1040,941322697374892064),(1041,4722875425365424463904),(1042,128106058031264),(1043,100617260572819),(1044,12282380311),(1045,100617260548135),(1046,1126036812416835810),(1047,131957100691567),(1048,16644882551),(1049,3959685134),(1050,53330676506638),(1051,596757225045801650684908077250),(1052,16644489335),(1053,481917598943272974),(1054,123154966519841),(1055,8965991420966902775942),(1056,1013431975237787790),(1057,136905574064341),(1058,1026919682631098536),(1059,30238717452302),(1060,725165861937872960),(1061,132506990739681),(1062,132506252411040),(1063,132504104542368),(1064,596756016009306069164849627289),(1065,12483256378),(1066,15033958529),(1067,80273610948732),(1068,869296994744795292),(1069,806211407535628314),(1070,16644014199),(1071,100065961238662),(1072,105565331054656),(1073,12214829175),(1074,1117015865104736310),(1075,508933149326360590),(1076,1121529912374952103),(1077,9150593972441799458873),(1078,136354475204704),(1079,563016481593065532),(1080,14315123807345938333762),(1081,136351925067834),(1082,1013429225385042039),(1083,137455262802098),(1084,1004406083547447435),(1085,1117025761380720704),(1086,133053792837696),(1087,1094504467595583658),(1088,2048225),(1089,136352327803005),(1090,1121524408642306150),(1091,4722915975356672639002),(1092,123709084893296),(1093,16644833409),(1094,136355549806721),(1095,136354475802753),(1096,121508719665298),(1097,1085473625686253728),(1098,999913479774273670),(1099,126457260597382),(1100,68917073707744515891708064),(1101,103916131229862),(1102,15704998011),(1103,3691249693),(1104,8389279773),(1105,16644874359),(1106,85766269542459),(1107,8929233008368617898080),(1108,80273610948654),(1109,8634085096041432768608),(1110,137455262802130),(1111,1085495067505434797),(1112,8892267492867153510545),(1113,16644980855),(1114,1130538209128112274),(1115,9224241334399477915818),(1116,2040037),(1117,102816619348115),(1118,102816619372691),(1119,132505715417264),(1120,72543814318141199938093198),(1121,16108044399),(1122,136904701657289),(1123,1053965465556877359),(1124,128657893744736),(1125,15033663581),(1126,1126029113016426669),(1127,1080987070167130256),(1128,1040453573673074823),(1129,702640710398369824),(1130,4501487472134567878682),(1131,563008781253206045),(1132,4501537042520552726583),(1133,517946946456313882),(1134,6494024117452704669832),(1135,909419),(1136,122059079401553),(1137,130307833036972),(1138,4612235490020338933786),(1139,4058765613814977445902),(1140,2028448957264014187361745592467462),(1141,2028404384168011861222355525255174),(1142,797197610338533390),(1143,75264524646614665025421484),(1144,4722929496602458939421),(1145,806209208176656406),(1146,563012083009724476),(1147,999913476620140679),(1148,37783433413511580656222258),(1149,53330676473870),(1150,806209208243904534),(1151,16242262139),(1152,69823804902845401987997718),(1153,237593),(1154,1116976274834137143),(1155,7121280980950436905116),(1156,1085473625552003228),(1157,1116994970223206443),(1158,4722659247085215547417),(1159,576527280541982745),(1160,1085492868750647490),(1161,4058747597217444741134),(1162,1126029114626760843),(1163,1126029114626662539),(1164,463901001410535438),(1165,1062978719642509451),(1166,4722659249284775673885),(1167,531455546046693401),(1168,545000429789265945),(1169,1085489569477017735),(1170,1085497268072161425),(1171,851250702679670816),(1172,32040223946946570214768650),(1173,132506252443864),(1174,131951059542065),(1175,100617260769449),(1176,7084252354570109820987),(1177,8412710712439907877058),(1178,74962293209726508034818248),(1179,16309272763),(1180,8412692695292619317442),(1181,37783433413511580656353362),(1182,38689721697619461393350671),(1183,7084387452663326171179),(1184,109409326530582),(1185,4243233079294842822703),(1186,16711983320),(1187,136903694622889),(1188,12282380423),(1189,71335294353922738880053435),(1190,106115020251296),(1191,16616688732438838669006218255830958086),(1192,1094477526070509718),(1193,9150598492535645274264),(1194,9224466514380846350490),(1195,1004408832326475930),(1196,12953428128),(1197,7919394838),(1198,1013431975439237276),(1199,4353895502396998934550),(1200,9187573055923462873301),(1201,1116992773347287094),(1202,999907979330437259),(1203,133603213631638),(1204,1126033512673812693),(1205,7969714102104837243027),(1206,100065222246415),(1207,10402136086),(1208,2147696665),(1209,1094498968359362743),(1210,100617461874835),(1211,128654404575387),(1212,576527830633832558),(1213,563017031550353505),(1214,63228093095962),(1215,9224471048770289459410),(1216,32437740740633),(1217,121504223092765),(1218,549504033309442113),(1219,132506252296327),(1220,1085497268139204777),(1221,62871485144761566481203340),(1222,1121528813870252208),(1223,8264983618769524621341),(1224,535981688145313815),(1225,106115489833113),(1226,9187505493132019638466),(1227,68725986902042),(1228,999913479774462096),(1229,122059750596747),(1230,576527830633791591),(1231,9224471048769685119159),(1232,137455598461123),(1233,100067437764751),(1234,16309379294),(1235,531473139239411737),(1236,2147721238),(1237,8375353294700285845542),(1238,64877092192311),(1239,136905574113449),(1240,106115422724249),(1241,563017030140837962),(1242,1117024664621359281),(1243,3691249690),(1244,8966176068551893532811),(1245,1085494518957400233),(1246,38690238458675444352000025),(1247,576529478290440224),(1248,106114214789265),(1249,995365892903338016),(1250,126455716831366),(1251,5050919221692831321176954197188727),(1252,941322697374924832),(1253,1067475171437813958),(1254,70377133752430),(1255,576522881220673553),(1256,8892357563211104788625),(1257,100617260589203),(1258,549489737040617501),(1259,100616656593031),(1260,563014832191529019),(1261,14564352146),(1262,7718240278),(1263,73450914385104509913620614),(1264,75264524655623515829674192),(1265,67076383981627),(1266,70376932360295),(1267,563017027590438941),(1268,4612194960923368488992),(1269,122059750981767),(1270,134703127896224),(1271,436899747295928352),(1272,123708011675801),(1273,9039481125597648617564),(1274,8486502187386436911298),(1275,1080990362997047414),(1276,1126032413766205645),(1277,67074169126954),(1278,126456119574696),(1279,4722875442960026304529),(1280,576529478290440217),(1281,30238516133913),(1282,9187568541327712329888),(1283,20273039378020927273554197639621591080),(1284,995365892903272480),(1285,75263601840979988619952188),(1286,8671005664617535480002),(1287,132504104468625),(1288,7718240281),(1289,128656552321165),(1290,9596829721),(1291,116010759110803),(1292,58337349238422802915295372),(1293,136904701575337),(1294,1121523315976364201),(1295,9224493566767821938869),(1296,127008760995975),(1297,67074236309546),(1298,1099011912359174291),(1299,1121530463808970968),(1300,999913479774462087),(1301,71032878431577794735046850),(1302,1080992019110232231),(1303,75264561576132711256850599),(1304,100617260572807),(1305,9224493566766748197045),(1306,16712106073),(1307,9187577497391689596960),(1308,75264598203852396776095776),(1309,4722897960957894721558),(1310,68727396483169),(1311,576529478290374688),(1312,1058467972183072966),(1313,136905573965977),(1314,9187577552375861838018),(1315,1013431976244936864),(1316,128657893843040),(1317,5906153527),(1318,563014832325771329),(1319,70376932360247),(1320,3959685145),(1321,14564352151),(1322,1085491220154384544),(1323,70376663924843),(1324,41377109994087748048263459373711950018),(1325,1085489020191482032),(1326,67074236309554),(1327,8855446014478036377647),(1328,1126033512673747122),(1329,116009685147786),(1330,1053964372555694278),(1331,100062068449334),(1332,70376932450414),(1333,1085496168627699916),(1334,2028448957264014187361745928044554),(1335,8375371313497647243346),(1336,9187573055923462799573),(1337,127005875159175),(1338,8892344075504718160017),(1339,137997300187246),(1340,1013431975707648145),(1341,128654404575375),(1342,563003285641371680),(1343,4362289177),(1344,900811744359817350),(1345,109411541368914),(1346,576529479498162205),(1347,563016480384614425),(1348,70376663965806),(1349,1094503917571096746),(1350,6604483882421530288210),(1351,137454054776993),(1352,1080970024716599440),(1353,106115422748829),(1354,576514083986341913),(1355,563016481592844317),(1356,4722875425365692899360),(1357,1126029114627145837),(1358,10133700634),(1359,12281339927),(1360,616564265231199967617458257975),(1361,153824247165813226898073070755602438897670),(1362,1085473625619144864),(1363,1085495617328259232),(1364,1085496168627699915),(1365,549504033510809698),(1366,1823994135250690054),(1367,70376932401262),(1368,8412728729037172129949),(1369,554653661634128306116663967776),(1370,1085496718383251629),(1371,136905372786904),(1372,564568668182813988854263464093),(1373,819754099772031030),(1374,127005875314838),(1375,9039909001651069100186),(1376,1085473625686147217),(1377,1085495067505336465),(1378,579425458335296081058437914638),(1379,1094504467595583690),(1380,15944663572494),(1381,68915893012521213693763723),(1382,62871706699349633019265160),(1383,15772401851),(1384,1818747),(1385,8560081976655523029137),(1386,127008761258150),(1387,7674566190327676338225),(1388,1058449279075721355),(1389,100615717044371),(1390,596756016009306079611418329248),(1391,8855495625551522644155),(1392,1085496168560591049),(1393,8302030245248871440545),(1394,10133700622),(1395,133603213631654),(1396,1058467972182556811),(1397,616566985757421333402327842989),(1398,1094503917571219669),(1399,9187505488733100589209),(1400,8634080632579617603756),(1401,136905372664009),(1402,596758131887771846590951170242),(1403,549472143847800861),(1404,1121529362619465908),(1405,75566792796825545340256426),(1406,9224493566767822184658),(1407,136903694917813),(1408,9224214310602556022938),(1409,1121529364297031849),(1410,7969754636150751019153),(1411,837769589873180694),(1412,977334451627892768),(1413,136905506881717),(1414,810742502202212376),(1415,9224430507025579221131),(1416,5050916748228279694518374927654944),(1417,1085496168560664777),(1418,127005875183751),(1419,9224466514930870706330),(1420,9224493566766748229813),(1421,53199119357155448965939336),(1422,106115422879917),(1423,1094501165839081640),(1424,136905372737737),(1425,616566986015765833424005963970),(1426,1085497268072095913),(1427,9187564044322940010664),(1428,7718240326),(1429,1035949974650224842),(1430,138005018714313),(1431,9224430507025579327626),(1432,8634076137227065344138),(1433,999910181239398539),(1434,1013431976714305681),(1435,106115020095645),(1436,486447590205251631),(1437,1121528814004134022),(1438,564568668182714883271296229521),(1439,1121529913046163637),(1440,7121294492848293650486),(1441,1130503569679401014),(1442,2147721230),(1443,4722902464557790527517),(1444,68727597850734),(1445,6752183931398162604046),(1446,873796744135131270),(1447,75566829861463123251609746),(1448,563012080190840849),(1449,1040455772025569414),(1450,1094497869652377696),(1451,1085490669525139472),(1452,8265082650124920168495),(1453,127008157278374),(1454,73148498426729117535846534),(1455,6862837375892594237487),(1456,1876088),(1457,132504104689837),(1458,8892272001415120257192),(1459,4501487472134567903279),(1460,75566719221539873800667290),(1461,73148498426729117535846543),(1462,752161614132011050),(1463,8486511180284925698087),(1464,1121528813870399654),(1465,8412728729037776109725),(1466,564568668182836511250043895965),(1467,999920627271442574),(1468,644075223075119142),(1469,128657693171850),(1470,128108541304966),(1471,4746470121423339370177796216602652),(1472,1121528814205796553),(1473,1126029114627170474),(1474,684626310345211920),(1475,14563295287),(1476,8264843975289668640829),(1477,123158188392481),(1478,531454995955236889),(1479,1080966175620202523),(1480,9224457533572756381866),(1481,563014832191447087),(1482,131950053392449),(1483,8929034874177625145458),(1484,837768498281513018),(1485,1121528814205477009),(1486,4722659249833927507985),(1487,864790096045736000),(1488,1085496168627437740),(1489,1126002723126616218),(1490,8523143442064859005063),(1491,1094503917571063974),(1492,1094503917638443174),(1493,14832787602),(1494,10469777501),(1495,72846340947976033335263408),(1496,1008908581582118970),(1497,563017030140837914),(1498,702631917124255776),(1499,75566497671438364191400114),(1500,1121529363693207741),(1501,106115422920864),(1502,563012082338103313),(1503,12214820918),(1504,9261310487122358526118),(1505,1062978720112394410),(1506,1121530463741853863),(1507,614073574409539507792433086496),(1508,134705611301043),(1509,8892384612849704247497),(1510,1121528814205984944),(1511,549504033108009025),(1512,61357486846451205206925359),(1513,549504033443561522),(1514,62870636653085369849487502),(1515,8154037410059590205500),(1516,1094503917571219657),(1517,8117274542246028476477),(1518,136904701575369),(1519,4612194984015730008111),(1520,72846525446946367144100034),(1521,111612913737874),(1522,1117024664621293736),(1523,15369764953),(1524,123155503849561),(1525,136354475475033),(1526,1053965468308422745),(1527,1089994265327452249),(1528,1089973376687440038),(1529,941344690761965702),(1530,1121530463943221474),(1531,9261355500028149792934),(1532,9187564044872226013353),(1533,127558382452825),(1534,8892199938323725557814),(1535,74961665777192934463774752),(1536,32437740740622),(1537,75264672202539662455619765),(1538,7121262966551994310710),(1539,9224430497679931949226),(1540,7969808679346547925128),(1541,10133651470),(1542,1089970077414260850),(1543,616555801939071663091001532552),(1544,123159866613912),(1545,106115020071065),(1546,106114214731921),(1547,562985691509030944),(1548,68723436568605),(1549,1121528814071316649),(1550,68727396507755),(1551,4612235521361185701980),(1552,4612235521359776063548),(1553,508942495779250208),(1554,544988887132012576),(1555,869294794446397585),(1556,123155772309537),(1557,103916131229846),(1558,73148498426727470214742183),(1559,621519048219701139567260623016),(1560,16175112368),(1561,12282093703),(1562,9224466535820987424915),(1563,68915413320611904489668742),(1564,8191291195523047505946),(1565,564568668182818492454092210336),(1566,9224435015574619635884),(1567,8966180598543021457585),(1568,8929061901823508881577),(1569,136905574195431),(1570,67077927419930),(1571,1121523862846480534),(1572,9224453029973129003178),(1573,1116991675178483832),(1574,1089994261569142806),(1575,1085482419967197336),(1576,1067447680156934282),(1577,8892384582609375928487),(1578,132504104698025),(1579,824256598813925514),(1580,563016481592803357),(1581,1094478076094898346),(1582,5071216492623280596676081022738599),(1583,619044982009677809410660270249),(1584,8389550109),(1585,1094501165839081649),(1586,9150675030637351862389),(1587,85772309971079),(1588,124806650757288),(1589,8412557571359201657000),(1590,564559297457987292910505246854),(1591,68915929865476964466614406),(1592,8412526040113757872262),(1593,1090003059340124272),(1594,959382731724595378),(1595,131957167513787),(1596,999913477693882503),(1597,619038935314314707081465405594),(1598,68915893003520062491336849),(1599,869298093987963025),(1600,109413689245831),(1601,133603213631623),(1602,8412557571358731853959),(1603,74961665642069549325713440),(1604,66528171204630),(1605,1982587),(1606,16711819465),(1607,9187491977930661314694),(1608,1103498469489172659),(1609,1008892088102420512),(1610,8523422685585472848022),(1611,136905439903924),(1612,576527279267217440),(1613,1121529363625836713),(1614,8302034751046783672473),(1615,123708011577497),(1616,73450582312183786861117594),(1617,1053941280395296874),(1618,1080963973643501594),(1619,128658296397871),(1621,9187564043226314096808),(1622,495422350444249105),(1623,481918149437243418),(1624,1035911484024291354),(1625,517946396499173398),(1626,8633913996085943459883),(1627,1008905284121591904),(1628,544755279439118145865691332752),(1629,102265050841115),(1630,102264782405655),(1631,12215058455),(1632,123154966257689),(1633,564555065922452710034360025104),(1634,1035926881885814886),(1635,7158160957197448724614),(1636,4058747597217511890961),(1637,569508638435044727787111186479),(1638,6862891388850814582801),(1639,1053921484755820559),(1640,8633724777281158995983),(1641,8121114649),(1642,53330273755153),(1643,4058765613815044628497),(1644,481917598943272977),(1645,132506721845393),(1646,13087752347),(1647,64874944585766),(1648,1226677109833320969141501487879933566155636742),(1649,8966176069101918019757),(1650,594274090083926924079702065292),(1651,9187320822454532907143),(1652,4353697344012589121555),(1653,131957301543053),(1654,9039909005499762663605),(1655,9224471048768611377335),(1656,869298093786661009),(1657,15033393248),(1658,1008892084880670742),(1659,8265010643114323083286),(1660,8744693534779314937998),(1661,25840670949393),(1662,554661217604986372478236524689),(1663,1008892084880941089),(1664,25840670916625),(1665,8264789916147932987414),(1666,32438747398161),(1667,9597050912),(1668,100616455266439),(1669,576527830432489579),(1670,9224218816401005322387),(1671,122059750948879),(1672,1040453573673099399),(1673,7969817686545534189703),(1674,8560329705972183736487),(1675,6863008529724421447712),(1676,797205857883873312),(1677,136905574064281),(1678,562985691509096480),(1679,1085497267669303441),(1680,1126032413766033578),(1681,123709554950289),(1682,68917073626653331433922705),(1683,564568668182813981154997411985),(1684,1126033512673460370),(1685,4612230989720387510304),(1686,616567590700032066023480500418),(1687,106114684526745),(1688,1103485825038254236),(1689,123708011675805),(1690,5050921703014662684847307614265489),(1691,8412728726838752854169),(1692,132504641470601),(1693,549505682912428097),(1694,9002857884217955819673),(1695,9187523509178924023961),(1696,616566985757479887895810031776),(1697,68917073752787108832157841),(1698,32439284244505),(1699,576527830432407599),(1700,576527829425381423),(1701,4612194960923368480800),(1702,132506721984657),(1703,106115489857585),(1704,2028404386284037923464322595741730),(1705,123708011577489),(1706,616563056637872157412197679264),(1707,616563056637872164558351892637),(1708,616563056637872157411526312093),(1709,14942159963120948363279),(1710,1013431976714576017),(1711,132506722246832),(1712,75566829420063624551432251),(1713,37783101264002722010882080),(1714,75264561576132711256842407),(1715,576525630872313915),(1716,8523404687681583890584),(1717,9187523454196161151008),(1718,136904701452441),(1719,616563056637872164009267445920),(1720,58035413048526161824653461),(1721,2676388908366093805118012519105516628285177996),(1722,51133196722203),(1723,136347495702621),(1724,37887521320256606390777649901641719919),(1725,6973711533059362496566),(1726,38690090632498186805313553),(1727,30239724142609),(1728,564559297568703791647675449490),(1729,8228090130616602337297),(1730,131948912320605),(1731,79171347521552),(1732,134702188167317),(1733,1067475719784079514),(1734,8264843976939003379744),(1735,1080949679992610877),(1736,131951865233435),(1737,68727597703200),(1739,1085494515601842321),(1740,75564948117910726198395034),(1741,67404698835511979269128346),(1742,1116992773615976480),(1743,85770228916256),(1744,100066028126240),(1745,5050891984896125218285958035931153),(1746,100617259581454),(1747,8265006121920362192928),(1748,75566276283484032883556506),(1749,1121530458439622807),(1750,4685798704278287173217533903470624),(1751,100617259581466),(1752,1094477526069411866),(1753,119305401016352),(1754,337600487809383309079320177445941579759750),(1755,14563565623),(1756,85770228727822),(1757,8929048374529670332535),(1758,9224430495480707129514),(1759,616561544299848378675719577753),(1760,576529479565582396),(1761,460568706494914592969813516320),(1762,16241836151),(1763,564568062428469950298868482204),(1764,819740897712537614),(1765,102262903144462),(1766,576514084791869472),(1767,70377133686839),(1768,837769594839875642),(1769,837769595912978447),(1770,1008908577555275808),(1771,864791188308713504),(1772,1008928924963709081),(1773,6752003753328140017678),(1774,4612222000112513318929),(1775,56220806572745338795802656),(1776,5313238807310927921168),(1777,4612185953724113739808),(1778,648588721595572256),(1779,133051376918556),(1780,824227455245221917),(1781,8264843976939003142176),(1782,576529479901126688),(1783,5755960647487771246624),(1784,1085497267535306928),(1785,1049444278173270160),(1786,8929264565456209346729),(1787,1053944575976980590),(1788,8264573726324194402336),(1789,1040455773703463078),(1790,53330676473882),(1791,8966122025906389573778),(1792,594268045270410948143903277167),(1793,5050872169393200643581662970716271),(1794,819725508845355062),(1795,6715110295420646465559),(1796,9664684048),(1801,1094501715594895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577754,get4 s2577754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x372247dc08311f5 0x15404188fb030e 0x234c35048fb8552 0x61c02a88fb1953) (w 0x227c34c48fb8552 0x49c70488869b2b 0x18fc6c186990936 0xaa615488fb030e)) (q (w 0x184430a83c30461 0xd7c1b0848a8463 0x1f02118c2310787 0x16bc11887bb0a2a) (w 0x12f42f785eb110a 0x12ec22f846108ba 0x15ac31181870c7e 0x1eee02a856f0ae2))) (q (q (w 0x160c2ac836b1a7d 0x1f8420685891956 0x1f3c3f388850fb2 0x14261b2850891f7) (w 0x126447d4d8386d6 0x15ac2b8856f0f76 0xfd425e4dc980aa 0x61c31f88229c17)) (q (w 0x1dc2ae8ce49047 0x16dc1c0894b0802 0x31dc2718bf5118a 0xb4405c8ce08abb) (w 0x61c31f834b136e 0x208c17282e104ce 0x17e43e687a70e52 0x2a8a05cc1dd179e)))) (q (q (q (w 0x118444384bd0256 0x1c1c3a98bbf08be 0x18fc05c84bb0e9a 0x2e60428087030e) (w 0x61c5e7848502d5 0x381c0c3816f0172 0xb8613b8bd48173 0x16241708a390e55)) (q (w 0x17e43f38c8b081a 0xb960c3863f179e 0xb945e78485136d 0x17aa172c07f030e) (w 0x221c22e8123157e 0x28e43ae85ff13ba 0x16241708abb14ce 0x1fc172875b081a))) (q (q (w 0x5bc05c81870c7e 0x1c543b040b9830e 0x2e670380b885cb 0x1f64645855d0fc1) (w 0x2f3c2fc86030f9e 0x15d403f80550172 0x15766e48bce890b 0x15742fc860311f5)) (q (w 0x121402a8dc90172 0x61c0b740b99b92 0x61c05c816e890b 0x2e407a8e048173) (w 0x21c205ccdc90c7e 0x26fc230845f1c16 0x1264443812b0c86 0x21c3a687070ea6))))) (q (q (q (q (w 0x18fc3b08055010a 0x2e42eb8621030e 0xcc414d8af08abb 0x32ac1708c6909c6) (w 0x1d6a411c40d0b12 0x1ec03f88230aba 0x157605c85d71b8a 0x299c2ae89910909)) (q (w 0x2e60c380b90bae 0x5542f583d515dd 0x35c1988abf02b2 0x157603b80a8890b) (w 0xfc50d8aef0802 0x1eee5d687ba9047 0x61c5e785f91b3d 0x2efc44347bb8f76))) (q (q (w 0x1eec37381270936 0x2d1a3ddc1870c7e 0x1eec2eb86e714ce 0x376405c863f030e) (w 0x1fc5a240b98552 0x107c4bf87e88f77 0x21c41de848b0fe2 0x4ac11886430b5e)) (q (w 0x1f5c3ef84bd136e 0x118422f87c90e4a 0x61c31f862908c6 0x126425d84990786) (w 0x21404381870c7e 0x61c31f834c8463 0xf0c17487ec8787 0x15c42b7824d0462)))) (q (q (q (w 0x8c602a86230ad6 0x1fb21e1c205015d 0x23ee2318bcf0bf2 0x3d40b58d750975) (w 0x61c31f823111f6 0x29f2118c1870a62 0x8c44328761030e 0x123a05cc0b91072)) (q (w 0x8c624b84bd077a 0x38021dec0d90235 0xc1e09988bd060e 0x6fc0dc8b3b0a11) (w 0x31ac67382d713fa 0xc1c206858905c2 0xc1e45c88bd0266 0x1b411083b900d5))) (q (q (w 0x31ea284c8c30d02 0x35e42848589108a 0xc1c70183310666 0x15ac45c88bd0c52) (w 0x6fc3a2430780aa 0x30cc1f286610d02 0x15ac2b883070112 0x34a2183c8bd00aa)) (q (w 0x18a41508c83037e 0x25fe24c888691f7 0x28e601f81fd014d 0xcc41998c6900da) (w 0x2b9c6ff8d2911f6 0x2a8e45e86290542 0x2e5a578cc8b179d 0x4419883331046)))))) (q (q (q (q (q (w 0x173c6dd89c70faa 0x208e45c88bd0ba6 0x271e03f8aa315e2 0x1d457784010151) (w 0xec07c8ce7023e 0xc1c4e34b479172 0x36941508af0938f 0x2244114af1830e)) (q (w 0xa8445e8af11b76 0xc1c4e381871b4a 0x22c0058b46860f 0x1bcc4428d6a938f) (w 0x24f2379c1870c7e 0x15ac0c3863f1b1e 0x3fc10e87d0910b 0xc5418b82950d5a))) (q (q (w 0x249c356c8b90c52 0x18fc12688850b12 0x22162b78571030e 0x24f60c38b450df5) (w 0xc6c0c38b450dc1 0x221449e85890d5a 0x15ac3118bad0de6 0xc1c02a856f0ae2)) (q (w 0x1ab66ec82a90172 0x221a370c1871b61 0x48c5d681870c7e 0x1bcc3708c8a8de7) (w 0x140c2f446e18246 0x366c1b5869319da 0x2b9c69488fb1372 0x221a379c6290542)))) (q (q (q (w 0x2abc442c6fd024e 0x18fc37086f31916 0x2eb435688bd030e 0x376415480b9060e) (w 0x1ab654e811a860f 0x23ea379c21b062d 0x36d249ec1330262 0x2abe63489d7117a)) (q (w 0x1a32578cc990fad 0x2bc65788b151932 0x12643ec8b1510ad 0x7a45d24af195e2) (w 0x2d1e01d80f90116 0x15c4099813115e1 0x2e9663589fc972f 0x246a580c6291601))) (q (q (w 0xfc0078ca309ee 0x142420680a905c2 0x2bc4002806d0112 0x15ac5cb8b01117a) (w 0x2a2284c56f0ae2 0x11740a184bf07e6 0x215a5cbc11f022e 0x2e5a5dfc12312fe)) (q (w 0x5b403f8bbf0076 0x61c31f816b01c2 0x4c40998c8b0246 0xccc557493d927a) (w 0x18a415085c3062a 0x322c3134aaf9602 0x2abc5dfc8b3172f 0x154284893d0c7e))))) (q (q (q (q (w 0x319a284c1870c7e 0xfc053493d800a 0x18fc6458886955f 0x1b825eacbad030e) (w 0xaa405c83070a12 0x8742a446e19bb2 0x1a32633c6291b16 0x37a673c8bd1b4e)) (q (w 0x37e08f81170886 0x35d601d80f91292 0xc6434980691b59 0xa845738d291372) (w 0x22f45d6863f0c52 0x61c6ba8ce70112 0x49c6d386fe99cf 0x14240c38ce717aa))) (q (q (w 0x376415480b9060e 0x3fc6e340b98dc2 0x21140308a388553 0x2b9c18a83190666) (w 0x1b458086290542 0x18a419986f280c3 0xc5456c883e860f 0x4c66145098c52)) (q (w 0xa406f46e18012 0x37e07c894905ba 0x2374379c205192d 0x22e410d800f007e) (w 0x28e60c38d1691bb 0x2f5600280070275 0x4ea170c40d05c1 0x378c3f34cc3801e)))) (q (q (q (w 0x4c6614ce78ee6 0x15ac0c38ce69987 0x61c6e9816c99cf 0x2b44e18d729a2f) (w 0x18fc22e8aef0802 0xf624e1c075030e 0xe045f1840119f2 0x10406c80d1028e)) (q (w 0x1d44e1811f0236 0x22e45ea885f19ba 0x48c0c3865f05c2 0x10040448ce4828f) (w 0x3440a18aef0276 0x162401f8117023e 0x217c66e81471986 0xb920a1c8b917aa))) (q (q (w 0x48c0a3c16b01ea 0x50c06b811b08ba 0x345c5ea885f030e 0x25fc3b041438246) (w 0x1f3a170c6210bae 0x197e0c3876d0492 0x50e05c8dd90285 0x161c4c6855b194d)) (q (w 0x32ac330485f84ee 0x240098c69001e 0xec2ae8c0e92ff 0x153c3cd455d838e) (w 0x88c2ae836b06ce 0x124c584455d8c52 0x1b408081570236 0x35c0c3855d000a))))))) (q (q (q (q (q (q (w 0x10460185ea8abb 0x143a4e1cc0f15de 0xf940f58661037e 0xf962ae80890116) (w 0x34840ab89e1194d 0x3411189c300ee 0x15bc31483e5002a 0x103442f897f01ae)) (q (w 0x1542b88ce70b12 0x2ad21f2c0550cbe 0xf9451c455d84ee 0xf960a180b91bb2) (w 0x18fc68b812f1ba1 0xf1c03581c490bf 0x56c06c84ab06e2 0xec119823b02aa))) (q (q (w 0x25fe03a80a9015a 0x28e6386824910ad 0x61c4bf80890116 0xf8c4668df69613) (w 0x3440aa823b015a 0x1d431f86291612 0x282650481569613 0x344601ca3d10ad)) (q (w 0x3641c0800b0022 0xfcc20384011412 0x7440c3863f1612 0x4bc3a44a0980ea) (w 0xb862eb82e11613 0x33f40ac84711009 0x1cac1248b98981f 0x37343864d17830e)))) (q (q (q (w 0x56c044808b0926 0xdac6944d7399ca 0x17bc2f48aef0902 0x61c51c4d758c52) (w 0x22c1e18d749473 0x35cc03b806d1472 0x217c1538d17007e 0x15431f81870cbe)) (q (w 0x34460743c38672 0x2c0088c029aeb 0x300e20384010702 0x36460185890785) (w 0xce46ba8d17181e 0x197c6ec885f1412 0x2e431f818705c2 0xdcc4e143c380aa))) (q (q (w 0x35c0aa8cfd00ee 0x303e09787789807 0x11740c381470e2a 0xf0c60182bf0bd6) (w 0x1546ec885f0cbe 0x50e0a183e50172 0x55a0a3c02d0201 0xafc0af43c380ee)) (q (w 0x197e579838087cb 0x14842f7485f95de 0x56c6b881569a2f 0x1a8c6ee8a3c9ae3) (w 0x1546738de50ef2 0x4826bac1870c7e 0x217c1bb80d9008a 0x2f8a6bcc8b915de))))) (q (q (q (q (w 0xe426cdc3d9017a 0x366c5a683c700be 0x2cec11d89fd05ba 0x157c2c18aeb0e0a) (w 0xdd41bd83ff00f2 0x337445c81c91af2 0x345c6bc407997aa 0x2fc25a6c8b915de)) (q (w 0x72c50e82d70b3a 0x310c4c6828103fa 0x209e06488269b37 0xdd41ff8d9b0721) (w 0x33746ba8079169a 0x4ec02f8be317aa 0x3641c04079904e 0xfac11d839f02be))) (q (q (w 0x3643564d9b815a 0x1ab657784070702 0x366c6cfc4450955 0x2bbc2f785eb0d5a) (w 0x124c4434d9b9172 0x36f467c889d07b2 0x18fc3148d9b0802 0x10043564cf9830e)) (q (w 0x1ab645c818719ca 0x34844f083e51885 0x10406b89c30722 0x10342c480a91986) (w 0x17c03c8cf90d5a 0x4ec5f1806500b2 0x48c66e8bd5104e 0x22e405c8dd90c52)))) (q (q (q (w 0x36468940798286 0x22e4577885f1af2 0x1a8c6ee86268723 0x22746538de50ef2) (w 0x2bac38282331a42 0xe441bd83ff0abe 0x61c31f80550c52 0xf960e48d751172)) (q (w 0x2c00880151471 0x2d344eb83908d5b 0x161c6f985828723 0xf4c1eb8d70904f) (w 0xf941c883ff104e 0xe4602a86ad1aea 0xe0420380410161 0x55c0ad80d90476))) (q (q (w 0x2bbc2f58d9f00ea 0x30cc0e243d79172 0x1f8a1f2c97f0112 0x173c3ba87eb1ac6) (w 0x61c02a8ce71412 0xb6411d82a30826 0xf9406880f719fa 0x22e41eb837b0802)) (q (w 0x27f21ebc0550d5a 0x22e46b6852301fe 0x364222815887cb 0x17bc2f583e50702) (w 0x22e44e18aef0672 0x35cc0e3833887cb 0xce2203cce50112 0x3dc67e82d9056e)))))) (q (q (q (q (q (w 0x30cc203433981a2 0x1ab40c3863f19ca 0xadc601440780aa 0x162438289fd01fe) (w 0x35c41e98339080e 0xf941bd840100ee 0x1e4356839107ae 0x22e405c80551bb2)) (q (w 0x35c08b40798286 0xce61328cd88287 0x377a1c8c0ff1b01 0x37ac5d681870c7e) (w 0x1a8a1ebc1870c7e 0x1e41eb43e5999a 0x37b43bb40798172 0xf5e0c3863f0ef2))) (q (q (w 0x101e0c382490ec1 0xf5c20380f51001 0x1b40af440780aa 0x10423d8af1087e) (w 0x45c08d831b052e 0x18fc06b834b05b2 0x128c3954523830e 0x22c412487e10a46)) (q (w 0x18fc6f7880101c2 0x10342b78571030e 0x148c12688348a47 0x15467383d704a2) (w 0x19fc1fd424d830e 0x376412642518cce 0x93605c8079080e 0xf5e3bc8d930eed)))) (q (q (q (w 0x1fb41fdc4991b99 0x101c2e48810880f 0x101e0c3863f07ae 0x101a291c90b0fbd) (w 0x1e605c8079049a 0x1c6205cc60710a5 0x1ed458a82a110f2 0x22f42e985cf0f5e)) (q (w 0x32dc2ac89c2849b 0x10342c4855d0e0a 0x101e28a87930f5a 0x310c2f785bb0901) (w 0x1bc42038d028ccf 0x1ebc02a87b90652 0x15ac2b888c90f66 0x21543db862700aa))) (q (q (w 0x37643a885d701ea 0x1454333467f80f2 0x15ac2b887b30f5e 0xa5446e83168ccf) (w 0x271c38c88790266 0x1ee45c488bd0c52 0x1b467246ad8636 0x271c38c8133060e)) (q (w 0x199c3134801917a 0x37fc42a805500f2 0xc6c33f88bd049a 0x1eba126c0790f6e) (w 0x15c446487b3080e 0x37fc35644078ad6 0x101c5278751117a 0x5e441e83450de2))))) (q (q (q (q (w 0x1546ec831b049a 0x442126c0790f6e 0x2e743558627080e 0x376442a85d700aa) (w 0x1e43a8824d0f6e 0x199e5ce86aa868b 0x22455188230c4d 0x15420389c70e32)) (q (w 0x263c6d7467f917a 0x199c33f82b90de2 0x1edc12680551bb2 0x93642a834500f2) (w 0x293a1a2c45d13b9 0x20f402a87b7080e 0x1d4442a81790de2 0x199e03c824d1bb2))) (q (q (w 0x20041ed88dd00d5 0x1842428cb70b12 0x224099830700da 0x1e4c3d689c70e32) (w 0x20f43788667117a 0x37643db824d02f2 0x18e4125406180f2 0x93613e8d968497)) (q (w 0x199e1998331196d 0x1d4443580f50495 0x92e2e485d900f2 0x1aac02a863904a9) (w 0x95603c80610496 0x2b6438c829f1a19 0x2d1c12686670c52 0x15c446487b30f5e)))) (q (q (q (w 0x172469d46678ad6 0x21e44a481ba8cff 0x19fa356c6290626 0x189a33fc0550cce) (w 0x172455946678cce 0x18412582550cfe 0x23f4161424b80f2 0x1d4406b85bb0b92)) (q (w 0x232420684a3196e 0x128c65b8331049a 0x1ecc3d7840d049a 0x189c2b585711192) (w 0x20f42e4863900aa 0x1d4407a81790de2 0x92c03085d910d6 0x4c438c425580f2))) (q (q (w 0x199c41e467f8266 0x95412581790de2 0x1842e4863900aa 0x16ec65b406180f2) (w 0x18403c8cf28497 0x356c21a82ce80c3 0xa341448d5102e2 0xc8418082ff041a)) (q (w 0x1e4438b87ab00aa 0x1ee403c8751025e 0x1da43a885d701ea 0x15212ac07900c2) (w 0x1e403087691bf2 0x10d610a869e851b 0x34a2333c2670642 0x1a7e31482d901ee)))))))) (q (q (q (q (q (q (q (w 0xa8c38c83b9161d 0x287450f8cb70d3e 0x92a400c62909c6 0x162469a8c4304ee) (w 0x20043d886670f66 0x173c3d787b5168e 0x15420386270ba6 0x92e31987930f5a)) (q (w 0x16ec06b885b0585 0x103412684a3196e 0x15c446487b30f5e 0x127c1d944078ad6) (w 0x356c2118491091a 0x7040eb867504b6 0x9bc1a382f105ae 0x83410a821304ce))) (q (q (w 0xc8417f82870602 0x141c44b426f825e 0x2a42a783eb0082 0x1c6403f806d0772) (w 0xb6407080f702e2 0xd1e314894905ae 0x1ec413787b3081a 0xbfc1058215050e)) (q (w 0x92c3db84070602 0x1c5c3d580550642 0x20f43dc812f0f22 0x1da46ec8255051a) (w 0x37e2125c07900c2 0x15412586f102f2 0x92e03c80610ed2 0x1532137ca9f05fd)))) (q (q (q (w 0x103420088cd0aca 0xa1c3d8834707b6 0xc0417f820b042a 0x376418d812f0c52) (w 0xa3441e876900aa 0x1e4030824b04aa 0x181c030824b0676 0x18603c80610ed2)) (q (w 0x1d410e855b048d 0x92e64885ea80f3 0x6fa12ac62915f5 0x307a146c69303d2) (w 0x180c3f0433b8aa6 0x17e43f343478bf2 0x2aec1748c4a8767 0x108e06c8120880f))) (q (q (w 0x3c00480130d05 0x174c2e787d48ccf 0xef623883bc8ceb 0x1a02400c5590e09) (w 0x204600780090026 0x1f82411c28f17a5 0x8d461e48278932 0x310a41ac6290a92)) (q (w 0x140c391483d8b72 0x18a42f585e908e2 0x138c411878a90a7 0x1e3a411c60709b2) (w 0x17e43c7485b947a 0x1d2c6a4878490bf 0x23760bd889e9163 0x184398885f1161))))) (q (q (q (q (w 0x23b405748b190aa 0x143c018802903ae 0x162465548ed96a6 0x242e2dc85e891fb) (w 0x34d42c48277173e 0x25fe3be87830a2a 0x1e1c2b7886114ad 0x10624c7c0610e62)) (q (w 0x106628b8ad51a2a 0x270e530829b173d 0x13642ac8aef1541 0x145447e840d0b06) (w 0x1084527856b0f12 0x1d2c3be87310f06 0x18441da8a9a91fb 0x16bc2db84990702))) (q (q (w 0x138c416878f118a 0x1e0c31488fd0f16 0xec08048fd8efa 0xa744e3c1210236) (w 0x2e7c5768a6101b6 0x27e420c84a30702 0x15ac3c4824d081a 0x27743c584e30c4e)) (q (w 0x18a447e878d08c6 0x3d4430877d0f06 0x1cc404186a50e96 0x2adc4fc8aee81b7) (w 0x18a4527856b0f12 0x23f63be87310f06 0x16242ae8485173d 0x5ec5c581230dd6)))) (q (q (q (w 0x1dfc3c1853102e2 0x208c3b180f50efa 0x293c2b587890a2a 0x1d2c430873111fa) (w 0x22c44c7885f01b6 0x15766ec80610efe 0x1d2c411c0f513b9 0x157447ec78d08c6)) (q (w 0x2f92504c0610efe 0x2d4c4768a21081a 0x292c5c58383101a 0x23b627180f502de) (w 0xe02510c0f50cd9 0x10641268c671386 0x14c40b88b8b0246 0x1d2c07a877d0f06))) (q (q (w 0x1d8c31484e313f2 0x23b42b587891442 0x1e342318a090f16 0x263c42f80db0aba) (w 0x1d2c398877f1bb2 0x36e42a88b100c2 0x1cc220cc5711339 0x16742f4455d9a8e)) (q (w 0x1e142e9855c9163 0x5ec375455d80c2 0x18442f855c91db 0x187430d85948abb) (w 0x263e10a89fa90bf 0xb722aec8550ab9 0x2e7a4e1c50f1506 0x121463d87110436)))))) (q (q (q (q (q (w 0x48c0978763117a 0x2874450848d0dd6 0x18a43c584e90842 0x180c58a877d0f06) (w 0x263c3b144858f0e 0x180c34f82870542 0x16740418da493f7 0x25fc6218b8b0d4a)) (q (w 0x1d8c143898e92ff 0x28263018ae705ae 0x154c50489f310a5 0x12144fd897f0f12) (w 0x15743bf878f0932 0x180c3988dd901b6 0x2002242c0610f0e 0x17bc2388aef1222))) (q (q (w 0x21f45c948018a2a 0xee410f8a8a92ff 0x1a7c5cf82a30e22 0x25fc2718a1d143e) (w 0x12143c788010f12 0x1e0c3148b1510aa 0x1843be87310efe 0x29a2242c55d01b6)) (q (w 0x15bc242878d111e 0x1e1c3c785f70e62 0x90c2c2497f80c2 0x4b41d8849093e7) (w 0x18043b143b18c06 0x28261d7899693f7 0x356c248805704b9 0x13743428aad0c8e)))) (q (q (q (w 0x3b416c82870b2a 0x27740eb802301c2 0x108427d89c31652 0x37c446640238bfe) (w 0x1084537802289bb 0x4cc38840238bfe 0x1d8a323c8bd1602 0x128c5cf864713c6)) (q (w 0x15ac3c4840d049a 0x1cc43bd870f0046 0x2d1c2ff84210a56 0x12ec0bd8b8b0dd6) (w 0x1e2c3c785b10932 0x25fc23185c9111e 0x12143c680db0aba 0x1e22011c0610efe))) (q (q (w 0x189c5cf856b1376 0x1c441dc8a8b043e 0x2c5434f82a30532 0x8c3c785f909c6) (w 0x223c3c6897f0b92 0x1cc406d855d090a 0x17343ab402380c2 0x5ec37440618ba2)) (q (w 0x17d42fe87e081b7 0x3fc0098d28843f 0x3ae0bd80ea890b 0x2bda2aec27518d1) (w 0x61434c45fd842a 0x3fc694464782f6 0xadc15f85a68d3f 0x235c37f488f8c52))))) (q (q (q (q (w 0x25fe3bb87df0fda 0x2e8444785150d25 0x1f9a1a7c34f067e 0x1f6a4e1c63b0c62) (w 0x189a510c773042a 0x10d45cc4a399386 0xe4252bcca3086b 0xa121c8c1d50026)) (q (w 0x283a534c1cb039e 0x7f416e4a6f833e 0x2a6e5af87729507 0x9cc54fcbbb196d) (w 0x324a550c19f1382 0x1bc455086ab02ee 0x223a550c0231362 0x2a8e6e2807b09c6))) (q (q (w 0x20d462484f71089 0x19f2559c62918d2 0x18a46b04af182f6 0x2e642fd872a95f7) (w 0x18042fd87ea961f 0x1de42fa8774969b 0xcbc1544b4d969a 0x2eec55283571862)) (q (w 0x2d7e0cf827f1382 0x1bc25c4c62f1b9d 0x49434c4b9382ee 0x2f4e5c782690d46) (w 0xa3c21084db10bd 0x1d843f087d90fd6 0x117425d86310ef2 0x5cc1a78c430bd6)))) (q (q (q (w 0x5cc5ff833f057e 0xd3e01181951196 0x1de43f085fd0e01 0x17f431884bc8bfb) (w 0xd3c121858707e6 0xd640b981951196 0xc6c44e802300aa 0x288a1a7c02314de)) (q (w 0x1ec43b4885f842a 0xc6c44e834f1447 0x217c651434f80aa 0xc6c44e8c131732) (w 0xafc51b8bfe90bf 0x191c2fe833f0c62 0xc6c44e885f1196 0xd3c13f823b00aa))) (q (q (w 0x227402a8a230046 0x3ac37d434f8636 0x1d6c38f87c10f3a 0xfe46f086a281d7) (w 0x17f60b9819f097a 0x34bc46580eb06b2 0x1b9a3cec89d1386 0x300e44e817b149e)) (q (w 0x217c60182e10c4d 0x22744e1879d0476 0xc6c1a788c31446 0xb8644e802300aa) (w 0x370a1a7c89f0df1 0x1aea3cec6471b9a 0x18c43f0877919b2 0xd4c12f827f0f3a))))))) (q (q (q (q (q (q (w 0x2bc242fc9931196 0x224c65b4a2381ea 0x1bc2578cc13032a 0x8540978af111ca) (w 0x217c3d887690f72 0xb8444e802300aa 0x239641c8a3890bf 0x28e607585fd06a9)) (q (w 0x22744e189931196 0x1ee42eb89d895e3 0x1ec43a887690f66 0x154170885f15e2) (w 0x25ec39542e18046 0x304c5a083370bae 0x234c3b0485f8172 0x234e323879d0c62))) (q (q (w 0x29bc02a885f1196 0x37ec330485f8046 0x24009854f03d6 0x20d427b8845001e) (w 0x18a4609833718d2 0x1bdc44f875692f7 0x156c26e49d99886 0x2bc6314827509bb)) (q (w 0xcfc15f89d917fd 0x217c2b8897b0c8e 0xb845788a6f00aa 0x5dc088485f8046) (w 0x32dc3a88c130de2 0x29bc578885f0d56 0x8a088c02305c2 0x234a42fc1111326)))) (q (q (q (w 0x217c465835304fe 0x217e01180550222 0x217c3a880f519ed 0x1cda088c0230222) (w 0xcdc559473782f6 0x1a8c0c283d690bf 0x304c42f899287af 0x217e08882e10046)) (q (w 0x8ec5598aa30c4d 0x15407585fd06b2 0xb8401189c30172 0xb8642f88cb0222) (w 0x1d443d98b890f71 0xb8608882e10bfb 0x1dcc3ad8a230df5 0xb84469c56b0f66))) (q (q (w 0xb8642f811100aa 0x232c05c89c31471 0x217c17088d30bfa 0x44601180550222) (w 0xb8608889b10045 0x17f65dd8aa50551 0x8c08888b900b6 0x234e3238bfe90bf)) (q (w 0x25ee32385f91b41 0x2d7c4d8885f11a5 0x35fa42fc0230222 0x17e439548d3830a) (w 0xd5411d82a893b3 0xaa645c8bbb06b2 0xb8442f805b11ca 0x33c2472c0230222))))) (q (q (q (q (w 0x23944bd89d9065a 0x444170805b1776 0x1cdc37d42e18046 0x217c170856b1362) (w 0xb86088802300aa 0x2a943d9856b0cd1 0x16c2fc8bbb196e 0xb843a887b90bae)) (q (w 0x44601180550222 0x191c25f83f91951 0xb842318d9c85c3 0xcfa075c64701d6) (w 0xd4c0ca82e180b6 0x72c13d873786b2 0x373c3ad485f8392 0x1a82472c9c30fce))) (q (q (w 0x273c4ecc6bb1b9e 0x8142f7845d11ca 0x270c60a819506b2 0xd641028d6a91cb) (w 0x191c4e1879d00b6 0x305442f88e51196 0xf5c66a89d88f3b 0x3aa1ebc9c31362)) (q (w 0x1e741eb89c312f6 0x44460a805510be 0x234c35a40eb8046 0x3ac2b5885f0eb6) (w 0x8c0888c1500aa 0x5c4197880a81d7 0x5cc0bb83550de2 0x1aac07a808302de)))) (q (q (q (w 0x44460a80eb0ea2 0x221a075c02300aa 0x1a62088cdcd1976 0x4445d8849b1a0a) (w 0x20c0bb8b4487af 0x217e2b789cc8f3b 0x1c8c41a88b31946 0x13e41bf84f71172)) (q (w 0xcdc395839118d2 0x18a460989b11326 0x29bc323811086ff 0x31ac6df48878172) (w 0x22e444385fd16c6 0x2e408845fd86fe 0x2f1a469c647110f 0x29bc32388cb1032))) (q (q (w 0x232c53785fd11a6 0x17f601180eb06fe 0x7bc4298de71479 0x15ac1c8889b057e) (w 0xd5406f86fb04e6 0x30a40bd864706b2 0x22e42fe837f02e6 0x2e4088802301d6)) (q (w 0x8c075837f1196 0x37c02d82a881bf 0x37e01180eb06fe 0x1bfc37d85c90bc5) (w 0x442154cc2902f6 0x232c15480b906fe 0x17f401180eb06fe 0x5ec38a40df81be)))))) (q (q (q (q (q (w 0x1cac1c886f517ce 0xd645dd8a9104e6 0xdfc2fe80df00b6 0x1a8a06fc02301d6) (w 0x3402154c6bb15f6 0x384154837f830a 0xc6c0fe82dd17e2 0x6544d8899306b2)) (q (w 0x1862154cc150396 0xb74240810d15ce 0x8140fe85ef0bd2 0xd622f1c1c90396) (w 0x72c2f1835305c2 0x206446942e18392 0x72c39b81fd05ae 0x305432388cb0392))) (q (q (w 0x3ac06f82a905c2 0x9ec1c840df8046 0x6544c98359066e 0x6140418db91826) (w 0x270c5b08a6f0d76 0x3ac06f86370c62 0x20c60540df8046 0x30540fe86ab05ba)) (q (w 0x1da419b812f196e 0x6544d8899306b2 0xa1c24342a99826 0x17e43148c19150a) (w 0x2a841ac42e18646 0x232c170876900b6 0x1ee415486f10572 0x8c02a80df01d6)))) (q (q (q (w 0x20c15c8ac880b7 0xaa43788a6f0d56 0x1ee402d862f0f66 0x8c075805501be) (w 0x61c0c086c88047 0x37e303874880b7 0x3ae23280e71475 0xaa60098c690d3d)) (q (w 0x315a170ca8d05b1 0x6a463e831510f2 0x121e314835306aa 0x178e0c0817b0d79) (w 0xd541a9827f0351 0x18663e188108bfb 0x1a7e5458239158d 0x1cde0b780830d45))) (q (q (w 0x1bfa408c0e71a01 0x34145c244a5894a 0x32f439b4819825e 0x12d4011881910a7) (w 0x2c9c15d83909033 0x17ac2f788b904ea 0xa6427189fc91a7 0x66440c48e5943e)) (q (w 0x4424bdc35502e6 0x25ec05c8111975a 0x36124bdc35502e6 0x273e25d8d87095e) (w 0x31ac58081310d59 0x1ab63e787a90e56 0x12ec22e88d317d5 0x12d413a86ad0932))))) (q (q (q (q (w 0x119436f46ad86a6 0xfac1d7899711a7 0x14940de8c33071e 0x17041bb8373119e) (w 0xa8409181330bd6 0x11745fd8beb053e 0xa144e7865512ae 0x18a40d486ad14d2)) (q (w 0x8c4bd835306aa 0x2f9c25d46ad896a 0x1ab40cc8bad090e 0x25ec25a802306aa) (w 0x9cc13f8618890f 0x129625287ec8d5b 0x5b44b880830d2d 0x325c5f589ce92af))) (q (q (w 0x9ec0fe820515ce 0x121c0e5835304f2 0x6344bd84b50046 0x12d44658a36890f) (w 0xcd415f88cb190e 0x25ee24384b50046 0x12ec22e8a0b11a5 0x121c18d84b50046)) (q (w 0x282e627858693b3 0xe4419b88cb13b1 0x2e424384b51172 0x29445cc49d992f6) (w 0x2fac5da8337161a 0x12d4011897b13b2 0x26f45b0497b890e 0xe443958b0d0dea)))) (q (q (q (w 0x25ec195832f065a 0x25ee24384b50046 0x2c324dec8cb10dd 0x178c19a83370302) (w 0x121c25a802312f6 0x27660cc835892f7 0xcbc40c8a2384f2 0x325a40cc97b090e)) (q (w 0x72c0fe820515ce 0x28ee6b282dc9473 0x6b457386751399 0x2fec4698a1b0402) (w 0x232c25d84b508ba 0x72c40c833f0046 0x121c25a897b0392 0x121c4658c86890f))) (q (q (w 0x121e25a80231032 0x20660c281810d2d 0x25ec24385e31446 0x1b52243c4b50046) (w 0x172437f497b88ca 0x2a2e2e4897e950b 0x2fc2546c5c90fc9 0x26fc3c74aa19136)) (q (w 0x119425a802300b6 0x121c25a80230d92 0xb640f480fa890f 0x2d9a551c9fd05ae) (w 0x2d8407f4ab38c06 0x2bc60cc8cf09593 0x1aca57dc3351819 0x6645074b019022))))))))) (q (q (q (q (q (q (q (q (w 0x18442bc85dc968b 0x12fc1f985568af3 0x17763ff87788aaf 0x280607381811402) (w 0x244423e838b1331 0x17bc15d85bd05ae 0x310c28a8b45192e 0x9e4511890696bf)) (q (w 0x28062328a00920f 0x177607381810bb9 0x121c49b89bf0fd5 0x173c23281810686) (w 0x545af4a019402 0xafc15d85fd1546 0x22e46218515192e 0x2d7e3ff87708bfb))) (q (q (w 0x155a48bc9170735 0x11940c08343090e 0x1f622abca0101ce 0x9a441d4a01937e) (w 0x9e40d44b858106 0x72c19f835506a6 0x8f40ae4b898392 0x2bc25d8c33706a6)) (q (w 0x140c2d54af1866e 0x27cc1a94bc78bd2 0x27645c44be784ea 0x90c50549d984f2) (w 0x30da5c4c3371417 0x2bc40cc8355066a 0x300e2cc862a97ff 0x5ac041812f0d45)))) (q (q (q (w 0x317416b4c0b82de 0xcd41a94c378396 0x73c54882850352 0x17142e387d498bb) (w 0x2b2e19b8aca98cf 0x325a643c5cd0fd1 0xadc6178c938a2a 0x52c22285c0985f)) (q (w 0xaac06480bf1762 0x2a4462e81a91592 0x325a0a5c2d90bb2 0x16044cc4bb1988e) (w 0xaac15b835304fe 0x121c59d8007006e 0x20cc3b94c5d8686 0x361c1fc8ca98106))) (q (q (w 0x1f92661c4bb097e 0x1ddc35c87df170a 0x1de410a87e0999b 0x33962fa8d4699bb) (w 0xb745b58c7916b9 0x2dae0e58df496bb 0x2e9645c8b631749 0x319e6338c870fad)) (q (w 0x27f25dbc295176d 0x2be251dc8b91476 0x325c29283770752 0x189a292c9fd052a) (w 0xcbc63f4af998ce 0x31fe110854e98f3 0x3c0ea800918d9 0x27f40fe835298db))))) (q (q (q (q (w 0xd9c40d4c8785ae 0x33c615d82aa99cf 0x17f267bc19902b1 0x110423e827b165a) (w 0x310c2f78be711de 0x2e822fec62b0a2a 0x2cb60e4827b0a32 0x2e922bcc5790971)) (q (w 0xcdc30c4cf99606 0xcdc6514d0d9826 0x4c6634d139826 0x304c19b8390998f) (w 0x2f1c07b89da9a43 0xa642dc889b05b2 0x300c2f44bc79616 0x79428e82d71807))) (q (q (w 0x191c69086969a5f 0x34d60b98355030a 0x34ee58683350bc5 0x34ec6908bc7067d) (w 0x5cc1aa83590476 0x1b7a5e3cd2f1172 0x2ed26a4c557137e 0x26fc3954bb59326)) (q (w 0x36346098d51866e 0x35246b1cbb5096a 0x35ae5b38b989a93 0x12d44ec8d010d2d) (w 0x35c60f282dd01c2 0xd6413d8279139d 0x35c45da833f032a 0x155c6a481cb0392)))) (q (q (q (w 0x1a5c4ec8d3a939f 0xd541ac823b096a 0x304c3704bb582e6 0x1b860c286470d5e) (w 0x304c6898b0f0869 0xd6411d825f0636 0x2db221ac17306aa 0x1be4374889b042a)) (q (w 0xa1c5594b0f867e 0x9e416b86b30d46 0x2ed4587843503ca 0xd6418d825f0476) (w 0x5cc0bd818506aa 0x121c4d28557139e 0x29bc35944358686 0x230c36b877119aa))) (q (q (w 0x121c4d284350ade 0xd4221ac5570686 0xd42565c1951596 0x33543634b0f867e) (w 0x9fc0868b6d8d2e 0x2ec415f835306aa 0x145462185ef192e 0x33545da84ba9a77)) (q (w 0x352636386df0932 0x173c4424d718aae 0x2a440ca8d8c910b 0x339c1f84d73896a) (w 0xd546908d8c99cf 0x22e425a8d73033e 0x2dac2ab8d3b1ae2 0x3844ee4d3b886a)))))) (q (q (q (q (q (w 0x1bf433382b705b2 0xd541ac8d210476 0x35c469d817302f6 0x34ee21a8b6b1172) (w 0x35466098d511325 0x191c370833706a9 0x352453789cf02e6 0x273e21a8b6b0aae)) (q (w 0x17142d884990af1 0x1b7c36e86d90db6 0x155c5a68d631a93 0x12642e285789ac7) (w 0x3194625872b181a 0x1bf22bccc131a1a 0x30a446586ff10de 0xd6418d823b0af2))) (q (q (w 0x358c0b9817b06aa 0x12d469d89cf1a92 0x10d45b58b4d0aae 0x15e64bc86dc886b) (w 0x2ec415f810d06a9 0x145462185ef192e 0x25e659b8b0c90df 0x273e35e8af10332)) (q (w 0x1b5c5c288d70d2e 0x30a636386df0db2 0x343645c8d211325 0x2faa4bac0f712e9) (w 0xfec3954d3b896a 0x264c19b86e11732 0x12d41eb4d499826 0x29bc6a4864707af)))) (q (q (q (w 0x17cc4d28b2d1a76 0x2adc1a184870c56 0x11aa69dc43508ba 0x2ed434b8b45084e) (w 0x1b2c36386db19aa 0x312a213c6d10d7e 0x304c4c9833708c6 0x18ac2f983d688d7)) (q (w 0x2adc5b5846b0c8e 0x29bc1a1848708ba 0x1ae43ce86fe87af 0x155c1eb84268d7f) (w 0x34ec21a845d156e 0xd0c24389a487af 0x3840418168884f 0x12d40a586971a6a))) (q (q (w 0x27b4586414b8da6 0x4bc0a58af10332 0x15e45b586c70bd6 0x10d422e84270db6) (w 0x15ac36386df0bf6 0x52e2ab83d70db2 0x52c2f18de90d79 0x52e2ab86c70dbe)) (q (w 0x26945b58d0d08d5 0xd4a0b4c343090e 0x26622bcca69057e 0x2fc42e08505119e) (w 0x17bc21388cf8af2 0xd0c243845d0bd6 0x27b621a83d7096a 0xd641aa823b1a61))))) (q (q (q (q (w 0x17ac4f68bb5833e 0x10d40a5816908ba 0x5a423186be93db 0x12944ff86b89a63) (w 0x34c40a544a58fca 0x1a324ffc9ed086a 0x28c04a846315d2 0x226c15e81e90242)) (q (w 0xd6411d833f12ea 0x11741a1848706aa 0x27b44ff819f02d2 0x4420a5c4350296) (w 0x286c6148d0d113a 0x52c1eb843508ba 0xd0c2438557178e 0x121c25a88ce8223))) (q (q (w 0x11742f785eb0686 0x2ed408883d7086a 0x286c2f58c291a1a 0xf5c21a845d0aae) (w 0x118c66641118296 0x12d44ec8c2882d3 0xf5c0a5811102d2 0x295a467c557086a)) (q (w 0xd6418d825f04f2 0x230c44e8c131326 0x25fa4f6caf1033e 0x5a446789ed08c6) (w 0x4440a583d7086a 0x52e2ab8b6c8223 0x9d456482bb146d 0x34d44658c2f06a6)))) (q (q (q (w 0x26945818d0d13fa 0x22e42ec84b50c56 0x6544128d0c82d3 0x2fc21ebcc13192e) (w 0x2a4221ac8b9145e 0x72c2bc8a3b1b56 0x52c0b48427086a 0x4442ab8343090e)) (q (w 0xa1c60c89ce82d3 0x1b1c36f89d913fa 0xadc4fe4435896a 0x9e41398d21067e) (w 0x10d40cf835906aa 0x4442ab88b902d2 0x1b542fd841882d3 0x155c36386df0dba))) (q (q (w 0x1b842358d508833 0x264c1ac833704f6 0x232c443446b832a 0x106425a846b0c8e) (w 0x7ba235c11102d2 0x31041ac4825806e 0x221e0ca8c131522 0x106444386471985)) (q (w 0x109c088846b02d2 0x191c23184a4919f 0x11ac21388cf110e 0x11ae08881690832) (w 0x5a60b481110831 0x106607f899d0f79 0x72c0e48279161d 0x27f46168bf0894b))))))) (q (q (q (q (q (q (w 0x67c60989c1110f 0x27f44a68886919f 0x109c467894d894a 0x11ac0888169033e) (w 0x155c21a814a82d3 0xcdc6b5414b8222 0xa1c4c9831b1a26 0x1f445c286b0884f)) (q (w 0x109a21ac7d30ede 0x11ae44e89fd0532 0xdfc3518b670d65 0xb7416b80e1050e) (w 0x264c1ac831b03fa 0x11ae2358195113a 0xd6413c842713f9 0x2b22213c1951826))) (q (q (w 0x22744fe82990832 0x109c2354419994e 0x52c0b4889d0222 0x1f6460c86f6884f) (w 0x22744f2446b8ede 0xa1c2358169194e 0x11ae088842713fa 0xd4c13d89e50869)) (q (w 0x72419f8ca7113a 0x5a423584358396 0x1062235c4270222 0x67c1aa83590476) (w 0x52c235819f094a 0x10660888169084e 0x329c44e83d715f1 0x10640a5811102d2)))) (q (q (q (w 0xa1462e82dc87af 0x17a41a98355021a 0xaec0e782b70bd6 0x44421a89fd110e) (w 0xf5c20c814b02d2 0x5a4653889d15f2 0x25320b4c4190222 0x10641eb8169033e)) (q (w 0x199a088c1110296 0x126c442414b84f2 0x2edc32a8b0c82d3 0x2b3c30582a11a5e) (w 0x17dc2e78d0a850b 0x1b4c2fe86d90db6 0x1b5c25a82850d9a 0xd0c2438111159e))) (q (q (w 0x1b6a142c5570dbe 0x1b542b889370e06 0x121c36f86dd050a 0xa1608885570686) (w 0x1ae41ebc0e11a01 0x2d8c4378a6f192a 0x379a20cc93716c2 0x26c456788ff02d2)) (q (w 0x189c1a184870222 0x44456788ff1186 0x24dc20c8343090e 0xd0c2438111050a) (w 0x17bc5678c3682d3 0xb641008359021a 0xa845738b1f18c6 0x5a41a184870c16))))) (q (q (q (q (w 0x2e5a142c111050a 0x44467c87f90cea 0x1fa467287d68833 0xa1420c87ed18ce) (w 0x2a4c2f1416982d2 0x28e4333428582e6 0xd541ac832b065a 0x1bfa20cc9b11172)) (q (w 0x5ec14284191362 0x5a6088816902e6 0x1b6a142c1310d81 0x15bc0b489371692) (w 0x121c0888acf0dae 0x10662ab86df0686 0x12d44658c9902d1 0x5a608884191362))) (q (q (w 0x109e0f282050a15 0xd4a21ac6f50ccd 0x26c4323446b8656 0x126e088841902d2) (w 0xd64195832d0295 0x52e4d886f506aa 0x5a40b9849b02f6 0x11f2088c1110832)) (q (w 0x168421341698882 0x126e23286d88833 0x1b1a252c5d30ded 0x119435e455788ca) (w 0x9d44f983568bef 0x1c0e19b88928ccf 0x33aa437c24518a1 0x182c6774885848a)))) (q (q (q (w 0xc1e09983069127 0x2f2a356c2790d59 0x182c4cf48cf86f2 0x25fe3058b18929b) (w 0x2bd24cfc4b31ab9 0xdc4506437d86fa 0xc460628310939f 0x337a428c36f10a1)) (q (w 0x72c64d49d98bae 0x27b614a8ca093cb 0x1e24f9c521164d 0x17fc46c407984ee) (w 0x23660c98d248bff 0x2e724ffc1931679 0x60c6804a0d8306 0x263e301898e946f))) (q (q (w 0x2da20a5c19f0295 0x12cc6ab4a3b8c1a 0x253e0da894e94af 0x104a575c1d115d5) (w 0x15bc473441383a2 0x28be45c8a2e91cf 0x359257ac1cb18bd 0x30c44774b0f9172)) (q (w 0x19a62fa866891df 0x2c6627186090b49 0x21421bec37106f9 0x18c46e0485186f2) (w 0x1e61998078964f 0x35f22ffc5d70bfd 0x329c5624b3d8c72 0x144e6188512958b)))))) (q (q (q (q (q (w 0x26a2209c2770825 0x182c57a49a982f6 0xc360e6830c95eb 0x21125b3c6311ac1) (w 0x172435c42398472 0x2db62e48c4a96d3 0x1ec25c2c2330449 0x17d42974b9d8aa6)) (q (w 0x44432d87b48a5f 0x65450886ce8cb7 0x2b3c3b488f10de2 0x1ee43da85b10cb6) (w 0x113c17041958222 0x1aac041816f01c2 0x5cc0ca8beb033e 0x1ed43db85b10bea))) (q (q (w 0x65608888b30f72 0x49436788490de1 0x204435e42e181ce 0x204436e465b8d32) (w 0x204436d4bb58d72 0x284436f4bc78d6e 0x2c0436b4bcb8b62 0x23c436f4b018ade)) (q (w 0x302c0738cbd0d7a 0x2f2e5e58b01159e 0x17d435d88110dbd 0x20464598bcb0c4e) (w 0x2f1a2a1c5430a1d 0x113c45048119022 0x11a434b808302de 0x204423486bd0dbe)))) (q (q (q (w 0x6740d281a3176a 0x23220cac173032a 0x664355444f934a 0x39c0b78cf50106) (w 0x204608881730d9e 0x5b415081250ed1 0x20c0b780e105b2 0x67c42486ab0de2)) (q (w 0x5cc08883431022 0x49c4ab4195832a 0x6740d281a30cb6 0x31320cac173032a) (w 0x20465f586cf01ce 0x255c32d812510a5 0x5bc170816c8cb7 0x44445342e182e6))) (q (q (w 0x17d446486269093 0x229e08887b50f72 0x1ebc3d988010bf9 0x22e442485710ad6) (w 0x1da22fec1110f26 0x17f445348498ffe 0x20c17045fd832a 0x24dc3b483430d56)) (q (w 0x229e08885fd05c3 0x66436789810de1 0x24dc3b488a7033e 0x17f608885fd02e6) (w 0x1b3c453c6e30de1 0x1da4170819f0332 0x17f42e787b5126e 0x1e7437b42e18222))))) (q (q (q (q (w 0x2c022fec5710d62 0x1e7437d4b018be2 0x545514bb58d6a 0x2adc64b8b230576) (w 0x2c045da8c430a2a 0x2e5c2b585fd13ca 0x6940ce88b902e6 0x17f617081950be2)) (q (w 0x6940ce81730cb5 0xb842f885fd126e 0xda42d245fd832a 0x173c3ce86b68cb7) (w 0x17f40ce8de7034a 0x24dc42945fd85c2 0x1a6437186969603 0x1be2371c83b0106))) (q (q (w 0x2c0437186d71302 0x288413486b28dc7 0x2f4c4ab4981842a 0xd4a371c9370dc6) (w 0xa6456482751416 0x2a8a4abc5d913fa 0x16e42cc8be70026 0x255c3158c430a2a)) (q (w 0x22e40b986e31212 0x6940ce89a5126e 0x65417085f10bfa 0x213c5528a9e832b) (w 0x166647886f085c3 0x13542feca4708fd 0x255e64486de8dc7 0x1fb2191c32318b1)))) (q (q (q (w 0x4a4380495792ae 0x257420486e29417 0x17f645f85fc92bb 0x2efc54fcacf1185) (w 0x1ed44de87b89603 0x1e7438049bd8f6e 0x1e7437e4bb58d76 0xcd4356479d8d6e)) (q (w 0x2a441aa83590df6 0x31cc3b98b6b11e2 0x1fe43f287e70fc6 0x6545808bbf0ad6) (w 0xcb41958c4a8d5b 0xcb41958c0c9603 0x2f1e0ba867c96d7 0xd425e5c64109a9))) (q (q (w 0x11bc56e4bd3866a 0x6541aa4c2989a2 0x9fc2fe84d4985b 0x2444a45fd8836) (w 0x10243718379073a 0x17f43818335109a 0x444616881112ba 0xde63568195109e)) (q (w 0x16c43b483350b31 0x1ed43dc82e1196e 0x328a170c84f0f6e 0x8ec427832b159e) (w 0x134a2ccc35506b2 0x16c42fec40917ae 0xb8418d8623176a 0xd5408883590476)))))))) (q (q (q (q (q (q (q (w 0x2efc1bc8a6f032a 0x1a5444d495d8d5a 0x1f741c0871b06fa 0x484237895d0f42) (w 0xaf416a80f9008a 0x29bc427833f03a6 0x8ec170859910a2 0xde4088835506b2)) (q (w 0x6543568bbf0ade 0x1cac63285fc85ab 0x1afa2ccc31b1826 0x8ec170859905aa) (w 0xde4537835506b2 0x1ab44278bbf0c46 0x189a16ac1950222 0x173c2fa82e18ad6))) (q (q (w 0x4443da87b90f66 0x240078cc686f3 0xcac51c81d51592 0x166611d88b90bb2) (w 0x2ffa2fec1cb0de5 0xcfc5f880090026 0x5438d8a448d5b 0x14142f888b91546)) (q (w 0xafc44d89fd0bd2 0xde454886ad056e 0xd542cc823b1172 0xb540ca83590bfa) (w 0xafc4f985e886f3 0x145444346ad856e 0x17f41bc86ad192e 0xb541aa83590b32)))) (q (q (q (w 0x20437142d5832a 0x230a040c95309aa 0x2acc3b44379934a 0x24dc6fb46bf8f62) (w 0x106431546f385aa 0x106641881fd05ae 0x10645b683351515 0x30b449b823b0de6)) (q (w 0x269416a441985aa 0x10660ca83590832 0x1b5a1bcc2d506f2 0x226c65146f388d2) (w 0x158c44c823b0d2a 0x10242698a470a26 0x1e6c3df88cf109a 0x10642b7844f194e))) (q (q (w 0x30b41bc89a5109e 0x65616a81950222 0x1da216ac29f0379 0x15b43ec437988c6) (w 0x34e402244198fc2 0x191c5c986aa889f 0x13545f98120919f 0x6560ca805492a7)) (q (w 0x21ca4aec4630f71 0x26743ec4a398ffe 0x1dc42b6876e933b 0x29be0ba86f0948b) (w 0x32da545c3351a65 0x9a43fd4aa3866e 0x1b6c0ba86fc84d3 0x2e4e66c87b096db))))) (q (q (q (q (w 0x1f725dfcd050d55 0x2f5e37e877511ae 0x197432c800103c1 0x2ce2000c1b50c9a) (w 0x7d400084eb09de 0x32bc12e822f055e 0x610a883b131e 0x441b3808d07e1)) (q (w 0x27f20f0c00b06ca 0x1cc1ec41f5925e 0x1ecc2b487ae855f 0x1f9423187b287b3) (w 0xde61bc877689df 0x19663b486050f61 0xd4232ec0e10ffd 0xbdc611492f84f2))) (q (q (w 0x2bc0a480aa931f 0x1a4c4f685c28293 0x27b6150860b1372 0x5ec4f681330dd5) (w 0xe6a4f6c1870e22 0x180c3c3439b8112 0xc5414f81ba8c07 0xa846944b39862e)) (q (w 0x2ba60448ae897e7 0x2ffe0688193022d 0x552616c2870605 0x15dc1a64c2f8326) (w 0x181c3b14577897e 0x15de2bb8626986f 0x1e12476c18711d9 0x61c3884c41830e)))) (q (q (q (w 0x31660c38c3698a3 0x192a4aac60b12a9 0x11240ae431d863a 0x6d40db85948c97) (w 0x1e142b687868b2b 0x1a6034867698bb 0x2be42b884631401 0x1f6233bc93700aa)) (q (w 0x1dbc02a8a018492 0x15457c85710f0a 0x267233bc677032a 0x269423187150832) (w 0x6f42e144198cee 0x19de30481bf038e 0x1faa4cec7150ef1 0x2b4420c4a7d94fa))) (q (q (w 0x3360668a168833 0xe861ce83a10239 0x32e250bc4211765 0xe8444b41af835e) (w 0x2be60648c348743 0x31042b8818710b5 0x319c20c819500aa 0x16c45e89ec9767)) (q (w 0x171c62c862693db 0x30d60ca8c410ae2 0x106262fc40d15d1 0x65402a89ed186a) (w 0xb6220ccbb30832 0x61c3c149ed8546 0xd941b383e69767 0x13d427b8582986b)))))) (q (q (q (q (q (w 0x31ce0728cb298cb 0x1f264cc07f1075 0x8f605480af047a 0x145428581fd1835) (w 0xeec1f84c9b9956 0x1f0c3cf83809943 0xda400a8b4e9957 0x18b43f34b4f86d6)) (q (w 0x24643b74cb38c6a 0x18bc3f24cb98e92 0x5e434c4cc38c5a 0x33043674cc78306) (w 0x61c3c348199032 0x1b3a666c7b11983 0x16e02d877f02fe 0x1b2266cc2671075))) (q (q (w 0x1af266fc6eb02ea 0x5fc3be4ce582fe 0x33be20f88a099d7 0x12aa682c0e50ffd) (w 0x289a685c37506ee 0x34642c34d0d8b72 0x3466011862a9a27 0x32da52dc3cd14b5)) (q (w 0x105c26a4d21966e 0x18bc3198788882f 0x34be0ce8d589a4b 0x1fb24a3c94706b1) (w 0x5e46724cb39966 0x2e765ce87b299cb 0x13cc0e684f50c9d 0x23b467f877e9a63)))) (q (q (q (w 0x278e30389e291db 0x105a67fc5d50ea1 0x18e43c74417834a 0x337a31cc8830fda) (w 0x5e43c7488399ca 0x330c6594cdf8e02 0x280e0938a029967 0x330e35881dd0d41)) (q (w 0x2e62672cc6513c1 0x6ea699c27704fa 0x316c58b80650262 0x1d8c0c387689a6b) (w 0x33fe67f87ae9a73 0xc4a69dc131037d 0x352641f81310376 0x1ee269dc1331a75))) (q (q (w 0x4cc6a44b9d973a 0xc1e183800e9a93 0x2e566928b950f1d 0x1f4e3e981dd0eb5) (w 0x5064e181410f71 0x1bd24e1c0e51351 0x61c3db46f582f2 0x35460c387509a4b)) (q (w 0x355e58b806518b5 0x331a6aeca5305b1 0x35860b984d50836 0x358e2e585d10fd1) (w 0x358c3ae85c50ebd 0x359631887ea9ac7 0x35ae30d83af091d 0x49c6b587bb07d9))))) (q (q (q (q (w 0x1024259884d02e6 0x1e8455886fd0926 0x296433147bb8f8e 0x1e843e387bb14b3) (w 0xfb23ddc4090966 0x240c37e4a15942a 0x134c23b86db033a 0x10243dd892b0966)) (q (w 0x1e2c31987ea8f77 0x30323ddcb210f76 0x5dc6004b21966e 0x14842628d169ad7) (w 0x196a6b8c1cb098b 0x310c349465b86d6 0x28ac3494d738ab2 0x10543318d730e0a))) (q (q (w 0x196c23988ad0b4a 0x22b630e84568b4b 0x11744f98d73997e 0x13cc3498b2308ee) (w 0x107c32d85a31886 0x18cc3a545a38b4a 0x18cc36f45a58ec2 0xcb4153465b8d92)) (q (w 0xa9e1a982b71592 0x35d63ec86330f09 0x161a2d1c5a30e45 0xd641a984cd0486) (w 0xa645644d7984ea 0x35766ae85aa9afb 0x17a42908d791afa 0x11746b94d798bb2)))) (q (q (q (w 0x18243498d7908ee 0x2a9c2694d7f8b46 0x90c19f4aa78c52 0xa9c1a98587053a) (w 0x332c3a442a78c16 0xa9c12f87ff1997 0x6940ce8cbf0526 0x14845538173099a)) (q (w 0x35fc20f85ab0bd2 0x176430f86931af2 0x182c304847308ee 0x1e0a153cc430b46) (w 0x1df2553c7cf0c66 0x32026bfc7a90c66 0x36061f78c81806e 0x357415181bd1866))) (q (q (w 0x250630e89409b0b 0x1874143895f0525 0x107c22b495f8e96 0x3a44af85ab1b1b) (w 0x2cac0318d850e96 0x117430e86931aea 0x2a9c6bf841508e6 0x257e31984770d92)) (q (w 0x145455481731429 0x11dc31986c912be 0x35fc20a86090c52 0x2aa450a495f954e) (w 0x2a9c6bf84150a2a 0x1fc6e54a1582e6 0x1694074894107de 0x1a4c59580631b0a))))))) (q (w 0x5cc4af86df142a 0x2a9c6bf841515ba 0x18a4304860b054e 0x11cc23b845d0b46) (w 0xc7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312467073967462288214899608993806),(1,14499438098204019736582),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,149741191130533855208480968389040770711586),(17,15034212505),(24,127008760782983),(33,7822338328240803946633),(42,46),(45,123158188458017),(48,126456051982451),(49,5050924179499573086800143711895681),(52,122059750727819),(60,8892389092256384262289),(61,15436529783),(64,74962034905765480810938520),(80,7969754632302258978961),(92,1523835),(93,8154433764212744593544),(94,8117414157133615882380),(102,14161469587),(106,8117409665079062012051),(109,837755299107913761),(111,102266796204086),(117,576525629999284249),(120,616563056637872149712663191697),(126,12215058583),(127,1026919683100868776),(131,85771570864144),(135,537328847096122237376208683148),(136,869295341987176495),(138,100063879888922),(154,8412526040113757782171),(155,12483526811),(156,1026944424327389378),(159,1121528813870096557),(160,16107962497),(161,6678442016945168629896),(163,100065692762255),(164,62871116281940435107168392),(165,869297542688546844),(167,66801121247810366739685512),(180,1103505068572344472),(197,4722659249284238778385),(198,12953550881),(200,136354476007629),(202,1117014766332076160),(214,136904835407983),(215,37222846517228019213326997614924824720),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(240,14899765392),(245,100066833784966),(246,126456052383911),(247,126455112851590),(248,126456052375686),(250,126456119574705),(267,2170465435547780508135207559380998),(268,2150183021712667094620374800023562),(271,15704481907),(273,102266125508746),(274,128654404575370),(275,128655344099466),(278,16616688737389691836617105506075492358),(280,4722915975355666006042),(284,1067478468093370536),(286,515044717463179285298995609736),(288,544755278406032920444406988938),(292,562985691509022752),(293,9187451442787652133043),(294,132506654679185),(296,277328795044833385046067396624),(298,73148240181321486027882666),(308,508967234186854417),(311,6752057803121543561239),(322,56523075042764573104979992),(326,8634098644228005576842),(329,133605763907630),(340,9224466536920633409704),(341,1089973376486105234),(343,71334740861516989502693515),(344,72846488431799445993488416),(346,1427417854162581457445396562946634865632149570),(348,123155772080155),(362,7158178974346951868550),(368,576527830432489519),(370,819708464401399840),(387,68916999808162835058630795),(390,9187564022883134308521),(392,846779545826812051),(398,1012665177679282912195445588002),(401,563016481592795165),(412,481920898216353809),(413,4612235521361185693788),(414,621516630368206037592755945606),(416,10403110944),(418,14563565590),(419,1917051),(423,1053928081825652768),(438,19940793260981850029514220887196844084),(444,1117015865373171770),(446,8892389116998885998797),(447,53329468243985),(452,1468229558448218118),(456,1026921332435419304),(459,7301964598591474088643648282755110),(461,1058472371168616587),(464,8486398574354947539078),(472,7181320203),(473,16107135088),(477,128656552321162),(478,9187437903399454187670),(479,9224218816399394660499),(481,66498483964537087903039633),(491,83016282275857),(492,1080990369439408224),(498,6862891436130552897568),(500,999913480042897543),(509,576529478290202656),(513,132506252296390),(514,136905372827849),(515,74960116241692341310070841),(520,8412728724089973784721),(521,9187564032778806075537),(522,8892357587952331268290),(523,8302034751047320739985),(524,614087780911355058662230925409),(529,7969952794534623781000),(530,7718092819),(531,1040455771018895529),(533,16242082003),(534,14228807826),(535,16242073746),(537,1765467133854670854),(538,810742502202245148),(551,8892123369431062618246),(565,106115422920880),(576,134706416525492),(578,75566829870479118196637864),(579,8228072085981523083311),(589,1080947480969617497),(593,1085496716772614289),(594,126454307151900),(595,5050916747325275241643025536123037),(598,15034196124),(599,508960090112655377),(609,137454054777041),(610,1121529364296925353),(622,75566756115026372086595757),(623,194621209362531),(624,194621209395299),(626,136904768463029),(627,16242229475),(628,16242262243),(631,1117024664016519257),(644,4929207432910592668744105266987142),(649,8892326058356624605360),(657,1117021362931564587),(658,75264561576132708505411752),(659,1117020816129196200),(660,1117024664621220008),(663,316950433342874389717214527570),(664,3691249678),(665,8375371309099063795754),(667,7489927593560938135594),(673,9261323997921844707494),(683,837753100084912186),(686,8892353066758370107560),(688,73450951170489219281182748),(689,8892384613399460028624),(690,131957301805228),(697,75260133808052635177730098),(699,2596450522304480526742089292513312),(700,1103513863054598288),(703,1085497816351514784),(708,136905372278929),(713,1103503417291497651),(714,549504033443430435),(716,9187347847351838892209),(719,134704335896755),(729,12027808616895656640584),(730,1026942225236975816),(733,1103505068974841952),(735,136355885498580),(736,134706416484532),(737,9224489063168194543794),(750,102262903676953),(752,6604483882421463040082),(753,85772108308513),(760,1121520015226888345),(763,702645111263797276),(766,136905439453353),(767,63779392413751),(769,128655746359360),(780,1080962878159519856),(796,16644571265),(800,8412728726838417309849),(801,14351864145614343323654),(802,14315123789751604543522),(803,85771571437601),(804,15089733908562725388294),(805,74054823978158554413744268),(806,14499591230488700059682),(807,1044962122311057576),(808,3187015),(809,8412557571358731862182),(810,1126006022265520301),(811,119309226336310),(812,1053965470590263392),(813,105563317870616),(814,10133921824),(815,75264524628593670654361794),(816,1035908187906162790),(817,9187505493132019597506),(818,74055598826993988536762541),(819,1085495066498539680),(820,563014832325795950),(821,15052993570294320398402),(822,3959603214),(824,252561531298705554139634548742),(825,1126034609567867050),(826,16242229367),(827,74962366992179406532853894),(828,1089951383434608754),(829,32039338462675541940101126),(830,32437740740630),(831,8264983604474263158880),(832,1080944184179867760),(833,702641815480746012),(837,70376462573615),(838,1116972981198831736),(839,1026942225639629000),(840,1053922586415644778),(841,15705358563),(842,136355079839911),(845,9224457533572756496557),(846,68010231737543660301041803),(847,1094503917571096749),(854,1121528811051475125),(863,70730425426523139875422255),(864,684627416971264024),(880,58337017233056073467568161),(881,74961702850853658038632600),(889,1053925883809448025),(890,125904550895649),(897,1085473624679514269),(898,1121528814205984976),(900,819735405792378934),(902,837749804301860922),(904,864771402066083904),(906,68725987016736),(908,1008886590141939808),(909,123708817064096),(910,616567590700050082071458627766),(912,64876689539127),(913,1126034063570518228),(915,3959873568),(917,98967590600828),(918,100063008055350),(919,9039931538342447481026),(922,4353949547791886106646),(923,6862837345655286136854),(924,7379494858986439647366),(926,127008761110663),(927,127558852468871),(928,9224471048770289459378),(930,1121528813870399686),(931,2147696657),(971,7718273050),(974,1089956881395236911),(989,9187568552323432063090),(1001,8855473083357954695207),(1015,1008885488952279089),(1016,7718273098),(1017,131956831281254),(1018,1026942225639678146),(1019,122059348320398),(1020,16108011631),(1021,495422350444281873),(1022,4722659247634904252433),(1023,3959685142),(1024,75264524660127115456823449),(1025,9150422796067836272662),(1026,136904030486741),(1027,1058467971981254798),(1028,1126002723125698587),(1029,123157785346075),(1030,1094503917638443206),(1031,126456320278555),(1032,1117025763528474720),(1033,544971293066526745),(1034,576527830432489575),(1035,137454793089219),(1036,123155504037921),(1037,68916963049800270660255886),(1038,1026937277300359313),(1039,4058747597217511890986),(1040,941322697374892064),(1041,7718240311),(1042,126457193234599),(1043,128649974784093),(1044,12282380311),(1045,100617260548135),(1046,1126036812416835810),(1047,131957100691567),(1048,16644882551),(1049,3959685134),(1050,8707921672963121193146),(1051,596757225045801650684908077250),(1052,16644489335),(1053,481917598943272974),(1054,1121529914053157045),(1055,8965991420966902775942),(1056,1013431975237787790),(1057,136905574064341),(1058,1026919682631098536),(1059,30238717452302),(1060,1008908577555087382),(1061,132506990739681),(1062,132506252411040),(1063,132504104542368),(1064,8892344075503443116185),(1065,6862873421732043415584),(1066,15033958529),(1067,80273610948732),(1068,869296994744795292),(1069,864756007023943744),(1070,16644014199),(1071,576529479699882031),(1072,105565331054656),(1073,12214829175),(1074,1117015865104736310),(1075,508933149326360590),(1076,1121529912374952103),(1077,9150593972441799458873),(1078,136354475204704),(1079,130302598029450),(1080,14315123807345938333762),(1081,136351925067834),(1082,1013429225385042039),(1083,137455262802098),(1084,1004406083547447435),(1085,1117025761380720704),(1086,133053792837696),(1087,1094504467595583658),(1088,2048225),(1089,105563586494497),(1090,16108069005),(1091,8929260061856581976232),(1092,123709084893296),(1093,16644833409),(1094,136355549806721),(1095,1094498969231794357),(1096,121508719665298),(1097,1099011913835569335),(1098,999913479774273670),(1099,126457260597382),(1100,68917073707744515891708064),(1101,103916131229862),(1102,15704998011),(1103,3691249693),(1104,8389279773),(1105,16644874359),(1106,85766269542459),(1107,1008892084880891929),(1108,80273610948654),(1109,8634085096041432768608),(1110,70924406243350),(1111,1085495067505434797),(1112,1121529913449144499),(1113,16644980855),(1114,1130538209128112274),(1115,9224241334399477915818),(1116,2040037),(1117,102816619348115),(1118,102816619372691),(1119,132505715417264),(1120,72543814318141199938093198),(1121,16108044399),(1122,136904701657289),(1123,1053965465556877359),(1124,128657893744736),(1125,15033663581),(1126,1126029113016426669),(1127,123155772473377),(1128,1040453573673074823),(1129,83571206004825),(1130,4501487472134567878682),(1131,563008781253206045),(1132,8412728714190879137937),(1133,517946946456313882),(1134,6510010397),(1135,909419),(1136,122059079401553),(1137,130307833036972),(1138,75567051298966945125540008),(1139,481917598876090382),(1140,2028448957264014187361745592467462),(1141,2028404384168011861222355525255174),(1142,123158188490785),(1143,9187564043773922377900),(1144,4722929496602458939421),(1145,806209208176656406),(1146,563012083009724476),(1147,999913476620140679),(1148,37783433413511580656222258),(1149,8966122025356365021322),(1150,9150449851751669178432),(1151,16242262139),(1152,69823804902845401987997718),(1153,237593),(1154,1116976274834137143),(1155,7121280980950168445073),(1156,1085473625552003228),(1157,136905507012789),(1158,4722659247085215547417),(1159,576527280541982745),(1160,1085492868750647490),(1161,4058747597217444741134),(1162,1126029114626760843),(1163,9224430509226213490827),(1164,463901001410535438),(1165,1062978719642509451),(1166,4722659249284775673885),(1167,531455546046693401),(1168,545000429789265945),(1169,1085489569477017735),(1170,1085497268072161425),(1171,851250702679670816),(1172,32040223946946570214768650),(1173,132506252443864),(1174,131951059542065),(1175,869298093518225553),(1176,7084252354570109820987),(1177,8412710712439907877058),(1178,74962293209726508034818248),(1179,16309272763),(1180,8412692695292619317442),(1181,37783433413511580656353362),(1182,10470252679),(1183,7084387452663326171179),(1185,4243233079294842822703),(1186,16711983320),(1187,1121515067424448672),(1188,12282380423),(1189,71335294353922738880053435),(1190,1099011914909311159),(1191,2028404386284037923462673126735878),(1192,1094477526070509718),(1193,4564091871487261640088991546081414),(1194,1094477526070542490),(1195,1116976278794035222),(1196,12953428128),(1197,7919394838),(1198,123153624801369),(1200,9187573055923462873301),(1201,1116992773347287094),(1202,999907979330437259),(1203,133603213631638),(1204,1126033512673812693),(1205,7969714102104837243027),(1206,100065222246415),(1207,10402136086),(1208,2147696665),(1209,1094498968359362743),(1210,100617461899411),(1211,128654404575387),(1212,58337017233059922631131160),(1213,1035911484024823897),(1214,63228093095962),(1215,1121529911972421813),(1216,594281947880267333963476230187),(1217,121504223092765),(1218,549504033309442113),(1219,132506252296327),(1220,1085497268139204777),(1221,62871485144761566481203340),(1222,1121528813870252208),(1223,4464621008332886638617),(1224,535981688145313815),(1225,106115489833113),(1226,9187505493132019638466),(1227,68725986902042),(1228,999913479774462096),(1229,122059750596747),(1230,837722862910914592),(1231,123709823656081),(1232,137455598461123),(1233,100067437764751),(1234,16309379294),(1235,531473139239411737),(1236,6509797398),(1237,8375353294700285845542),(1238,64877092192311),(1239,136905574113449),(1240,106115422724249),(1241,563017030140837962),(1242,1117024664621359281),(1243,3691249690),(1244,8966176068551893532811),(1245,1085494518957400233),(1246,9150675054825533341756),(1247,576529478290440224),(1248,106114214789265),(1249,53330005172249),(1250,126455716831366),(1251,65288709594692868663034001),(1252,941322697374924832),(1253,1067475171437813958),(1254,70377133752430),(1255,1058472371169132749),(1256,8892357563211104788625),(1257,100617260589203),(1258,549489737040617501),(1259,100616656593031),(1260,3758546982),(1261,14564352146),(1262,7718240278),(1263,73450914385104509913620614),(1264,75264524655623515829674192),(1265,6174687291),(1266,136905439895721),(1267,563017027590438941),(1268,4612194960923368488992),(1269,122059750981767),(1270,133602944925843),(1271,436899747295928352),(1272,123708011675801),(1273,1121528814004265138),(1274,8486502187386436911298),(1275,1080990362997047414),(1276,1126032413766205645),(1277,864793391291850816),(1278,126456119574696),(1279,68917073752772812697968785),(1280,8485961676806473244704),(1281,3691225113),(1282,9187568541327712329888),(1283,20273039378020927273554197639621591080),(1284,111608819621914),(1285,85770228949019),(1286,576496490458243089),(1287,132504104468625),(1288,7718240281),(1289,128656552321165),(1291,563017031348920346),(1292,58337349238422802915295372),(1293,136904701575337),(1294,1121523315976364201),(1295,9224493566767821938869),(1296,8855491099955487432747),(1297,106114214764689),(1298,1099011912359174291),(1299,1121530463808970968),(1300,999913479774462087),(1301,71032878431577794735046850),(1302,1080992019110232231),(1303,9187568551774012211367),(1304,100617260572807),(1305,9224493566766748197045),(1306,16712106073),(1307,35737282199569),(1308,1116994970155483158),(1309,8855495625550381531290),(1310,68727396483169),(1311,576529478290374688),(1312,1058467972183072966),(1313,136905573965977),(1314,1053968769125048378),(1315,1013431976244936864),(1316,128657893843040),(1317,5906153527),(1318,563014832325771329),(1319,70376932360247),(1320,3959685145),(1321,14564352151),(1322,1085491220154384544),(1323,75264044999739702894657693),(1324,41377109994088654779539677839525216450),(1325,132505983885488),(1326,67074236309554),(1327,8855446014478036377647),(1328,1126033512673747122),(1329,116009685147786),(1330,1053964372555694278),(1331,100062068449334),(1332,131953543487632),(1333,1085496168627699916),(1334,2028448957264014187361745928044554),(1335,1008892084880678937),(1336,9187573055923462799573),(1337,127005875159175),(1338,8892344075504718160017),(1339,137997300187246),(1340,1013431975707648145),(1341,128654404575375),(1342,8928737595365163278368),(1343,4362289177),(1344,900811744359817350),(1345,100617193595030),(1346,136349911801884),(1347,563016480384614425),(1348,70376663965806),(1349,123708011618461),(1350,136355548946544),(1351,137454054776993),(1352,1080970024716599440),(1353,106115422748829),(1354,576514083986341913),(1355,563016481592844317),(1356,4722875425365692899360),(1357,8855274904080005603375),(1358,10133700634),(1359,131956295032943),(1360,1089975026156232870),(1361,67706967192910982565568608),(1362,1085473625619144864),(1363,15369502849),(1364,1085496168627699915),(1365,549504033510809698),(1366,1823994135250690054),(1367,53198971783200660266270860),(1368,8412728729037172129949),(1369,481918149437308975),(1370,1085496718383251629),(1371,136905372786904),(1372,564568668182813988854263464093),(1373,819754099772031030),(1374,127005875314838),(1375,9039909001651069100186),(1376,1085473625686147217),(1377,1085495067505336465),(1378,70730646769417284110114830),(1379,1094504467595583690),(1380,810746350761476216),(1381,68915892953972218776461451),(1382,62871706699349633019265160),(1383,15772401851),(1384,1818747),(1385,8560081976655523029137),(1386,127008761258150),(1387,7674566190327676338225),(1388,1058449279075721355),(1389,100615717044371),(1391,8855495625551522644155),(1392,1085496168560591049),(1393,8302030245248871440545),(1394,10133700622),(1395,133603213631654),(1396,1058467972182581387),(1397,75264524556531677361733805),(1398,1094503917571219669),(1399,9187505488733100589209),(1400,106114483200145),(1401,136905372664009),(1402,9150679563924799938729),(1403,549472143847800861),(1404,1126033512673271955),(1405,73147133381172415805235314),(1406,9224493566767822184658),(1407,136903694917813),(1408,9150454359204419666040),(1409,1121529364297031849),(1410,7969754636150751019153),(1411,837769589873180694),(1412,102266795638811),(1413,136905506881717),(1414,810742502202212376),(1415,9187568551774012203175),(1416,5050916748228279694518374927654944),(1417,1085496168560664777),(1418,127005875183751),(1419,9224466514930870706330),(1420,1099011915513651410),(1421,53199119357155448965939336),(1422,106115422879917),(1423,1094501165839081640),(1424,73147133304609022579810418),(1425,616566986015765833424005963970),(1426,1085497268072095913),(1427,68727262158908),(1428,7718240326),(1429,1035949974650224842),(1430,1085496168560468137),(1431,9224430507025579327626),(1432,8634076137227065344138),(1433,999910181239398539),(1434,1013431976714305681),(1435,106115020095645),(1436,619028659481759492425294889094),(1437,1121528814004134022),(1438,4464404830053214715921),(1439,1121529913046163637),(1440,7121294492848293650486),(1441,1130503569679401014),(1442,132504104444049),(1443,1040432129505370247),(1444,68727597850734),(1445,6752183931398162604046),(1446,16241868923),(1447,1126033510593151158),(1448,563012080190840849),(1449,1040455772025569414),(1450,1094497869652377696),(1451,1085490669525139472),(1452,8265082650124920168495),(1453,127008157278374),(1454,599232500440043113945119244434),(1455,1053944574499880982),(1456,1876088),(1457,132504104689837),(1458,8892272001415120257192),(1459,9224466480290213625915),(1460,136349106495504),(1461,8929093430319905046642),(1462,1089956881932107809),(1463,8486511180284925698087),(1464,1121528813870399654),(1465,8412728729037776109725),(1466,564568668182836511250043895965),(1467,999920627271442574),(1468,644075223075119142),(1469,128657693171850),(1470,128108541304966),(1471,4746470121423339370177796216602652),(1472,1121528814205796553),(1473,1126029114627170474),(1474,128654740119690),(1475,14563295287),(1476,72844901926270957870391448),(1477,123158188392481),(1478,531454995955236889),(1479,1080966175620202523),(1480,9224457533572756381866),(1481,70730425021178831641632785),(1482,16107700353),(1483,133049497862254),(1484,837768498281513018),(1485,1121528814205477009),(1486,1080992568462647392),(1487,864790096045736000),(1488,1085496168627437740),(1489,1126002723126616218),(1490,75264524637588223847489704),(1491,1094503917571063974),(1492,1094503917638443174),(1493,14832787602),(1494,10469777501),(1495,72846340947976033335263408),(1496,1121529363692970134),(1497,125906967076897),(1498,85771571658799),(1499,9224425985283003441333),(1500,1121529363693207741),(1501,106115422920864),(1502,563012082338103313),(1503,8264789916148738416672),(1504,9261310487122358526118),(1505,1062978720112394410),(1506,1121530463741853863),(1507,32437539381270),(1508,134705611301043),(1509,564568668182777957857818312857),(1510,1121528814205984944),(1511,549504033108009025),(1512,61357486846451205206925359),(1513,869294245697290397),(1514,12483518599),(1515,73148646000666862127300655),(1516,1094503917571219657),(1517,8117274542246028476477),(1518,136904701575369),(1519,4612194984015730008111),(1520,72846525446946367144100034),(1521,111612913737874),(1522,1117024664621293736),(1523,132506721984685),(1524,123155503849561),(1525,136354475475033),(1526,1053965468308422745),(1527,1089994265327452249),(1528,1089973376687440038),(1529,9224466535821591634066),(1530,1121530463943221474),(1531,9261355500028149792934),(1532,9187564044872226013353),(1533,127558382452825),(1534,8892199938323725557814),(1535,5792966772361025167496),(1536,32437740740622),(1537,1121529913449103539),(1538,7121262966551994310710),(1539,9224430497679931949226),(1540,7969808679346547925128),(1541,837748698682490902),(1542,1089970077414260850),(1543,12483264539),(1544,123159866613912),(1545,106115020071065),(1546,106114214731921),(1547,562985691509030944),(1548,68723436568605),(1549,1121528814071316649),(1550,68727396507755),(1551,4612235521361185701980),(1552,4612235521359776063548),(1553,508942495779250208),(1554,544988887132012576),(1555,869294794446397585),(1556,596756016009306079610210091161),(1557,103916131229846),(1558,806211407468380186),(1559,56825306493165181198278796),(1560,16175112368),(1561,12282093703),(1562,14899871939),(1563,105565599522880),(1564,8191291195523047505946),(1565,564568668182818492454092210336),(1566,9224435015574619635884),(1567,8966180598543021457585),(1568,1035933474257379361),(1569,136905574195431),(1570,67077927419930),(1571,1121523862846480534),(1572,9224453029973129003178),(1573,1116991675178483832),(1574,1089994261569142806),(1575,1085482419967197336),(1576,7084207325725359611937),(1577,8892384582609375928487),(1578,132504104698025),(1579,824256598813925514),(1580,864793391291703329),(1581,1094478076094898346),(1582,1053968769527701568),(1583,1085496717711909003),(1584,8389550109),(1585,1094501165839081649),(1586,16175112400),(1587,136355684073591),(1588,124806650757288),(1589,8412557571359201657000),(1590,1026919682631073959),(1591,68915929865476964466614406),(1592,8412526040113757872262),(1593,517946396499173401),(1594,959382731724595378),(1595,131957167513787),(1596,869297544232149137),(1597,619038935314314707081465405594),(1598,68915893003520062491336849),(1599,9224430507025579335819),(1600,13356163207),(1601,133603213631623),(1602,8412557571358731853959),(1603,1035934029785260210),(1604,66528171204630),(1605,1982587),(1606,16711819465),(1607,9187491977930661314694),(1608,1103498469489172659),(1609,1121529364297343156),(1610,8523422685585472848022),(1611,136905439903924),(1612,644073574545883183),(1613,9187564044875917443254),(1614,8302034751046783672473),(1615,123708011577497),(1616,8634076137776821158026),(1617,1053941280395296874),(1618,1080963973643501594),(1619,128658296397871),(1620,8855274886487081222161),(1621,1080980472493310064),(1622,495422350444249105),(1623,481918149437243418),(1624,1035911484024291354),(1625,16644964481),(1626,8633913996085943459883),(1627,1008905284121591904),(1628,69520097636323618739052558),(1629,102265050841115),(1630,102264782405655),(1631,12215058455),(1632,1053947873035296801),(1633,8486322008206566809616),(1634,1035926881885814886),(1635,85771571175457),(1636,4058747597217511890961),(1637,569508639837150428363871354927),(1638,1053965470992777249),(1639,1053921484755820559),(1640,8633724777281158995983),(1641,8121114649),(1642,53330273755153),(1643,4058765613815044628497),(1644,4169446081556575019022),(1645,132506721845393),(1646,1053944575707963435),(1647,105563586265121),(1648,1226677109833320969141501487879933566155636742),(1649,8966176069101918019757),(1650,9187564044875917402320),(1651,8412715216040072102030),(1652,4353697344012589121555),(1653,107215268880409),(1654,9039909005499762663605),(1655,14160994333),(1656,1103514962096447634),(1657,15033393248),(1658,1008892084880670742),(1659,66498041368780108440174737),(1660,75264561580636308535468215),(1661,25840670949393),(1662,554661217604986372478236524689),(1663,1035951071812313184),(1664,25840670916625),(1665,8264789916147932987414),(1666,32439284269081),(1667,9597050912),(1668,100616455266439),(1669,15034196169),(1670,9187573055923462799541),(1671,122059750948879),(1672,1040453573673099399),(1673,72846488431801645016768544),(1674,8560329705972183736487),(1675,136905372663977),(1676,16779051161),(1677,136905574064281),(1678,562985691509096480),(1679,1085497267669303441),(1680,67706967116343191293632608),(1681,123709554950289),(1682,1117015860943790113),(1683,564568668182813981154997411985),(1684,1126033512673460370),(1685,4612230989720387510304),(1686,616567590700032066023480500418),(1687,616563056637872157411526582429),(1688,15504023734),(1689,8892168412026620747834),(1690,619043469044415206317796597894),(1691,8412728726838752854169),(1692,1008911882129981473),(1693,1022419930287661190),(1694,9002857884217955819673),(1695,9187523509178924023961),(1696,616566985757479887895810031776),(1697,68917073752787108832157841),(1698,32439284244505),(1699,576527830432407599),(1700,619043469044415206316051751046),(1701,4612194960923368480800),(1702,132506721984657),(1703,106115489857585),(1704,1008906376451637281),(1705,123708011577489),(1706,616563056637872157412197679264),(1707,9224466514930870706315),(1708,616563056637872157411526312093),(1709,14942159963120948363279),(1710,9003105606939090280626),(1711,132506722246832),(1712,72846082666532452075839521),(1713,136355683680375),(1714,133049564938337),(1715,576525630872313915),(1716,8523404687681583890584),(1717,32437539315726),(1718,136904701452441),(1719,616563056637872164009267445920),(1720,136905439977641),(1721,819738703722905682),(1723,136347495702621),(1724,5050924179499573091306492118180023),(1725,6973711533059362496566),(1726,8965941876972485673080),(1727,13087801473),(1728,999913478767624327),(1729,15571148995),(1730,4949509650462600418247487069282442),(1731,79171347521552),(1732,134702188167317),(1733,1067475719784079514),(1734,116006396297238),(1735,1080949679992610877),(1736,131951865233435),(1737,68727597703200),(1738,702640710398246928),(1740,75564948117910726198395034),(1745,5050891984896125218285958035931153),(1746,100617259581454),(1748,75566276283484032883556506),(1751,100617259581466),(1753,119305401016352),(1755,14563565623),(1766,576514084791869472),(1770,1008908577555275808),(1771,864791188308713504),(1773,6752003753328140017678),(1780,824227455245221917),(1790,53330676473882),(1796,9664684048),(1801,1094501715594895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577754 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35fc20a8aa91655 0xa4c66b8016854f 0x328c5cc8013001e 0xa9c13f827b0012) (w 0x3e30f8ba104be 0x35fc20a88af0cc5 0x7f4637429397ce 0x142c2048c35071e)) (q (w 0xa4c5d0800f0e8a 0x18a4304860b0b2e 0x17942dc84f908e6 0x2baa007c88100c6) (w 0x90c1a9406384ea 0x24aa149c2750b0e 0x16dc421400f801e 0x2dea007c7bb001e))) (q (q (w 0xa9e19e89f5000a 0x1eec440860913c2 0x12cc5538d7f001e 0x11cc52c45a395e6) (w 0x2a9c6bf800f0b46 0x2e622d1c4090966 0x1cac21a8ca311ae 0xa4c2f580550b72)) (q (w 0x168c68b84d5033a 0x1eec30586090c52 0x345c4a281d5082a 0x1eec2f585b71616) (w 0x296c57183588527 0x17ac2db829304ea 0xa4e3dd800f0b46 0x1a4c2ad84c30b0d)))) (q (q (q (w 0xaa413a896112d2 0xa4c4a28d171616 0x105600787bb0b46 0x2a3c20a87030961) (w 0xa4c154827514b6 0x168c5858d17128a 0x18aa149c7bb001e 0x105600782930982)) (q (w 0xadc2d5841f1ae5 0x10d61aa845d10b2 0x10d4558833503a9 0x35e41ac835504ea) (w 0x27842b186930bca 0x18243058c65109e 0x11cc3dd85a3082a 0xa4c26484770996))) (q (q (w 0xadc443400f801e 0x32ea149cba513fa 0x67420ac16b0ffe 0x228436f443582e6) (w 0x108421a80e70d7a 0x10d600781a3033a 0x3ec009832b0621 0x31ac16c82d7190a)) (q (w 0x130e5b18b031172 0x5bc041810702d5 0x32fc0d2819d02e6 0x10d402a81a30986) (w 0x36a2083c00f0b16 0x18bc3954135826a 0x18bc3f544cb8c32 0x1d164ff86fc8b4b))))) (q (q (q (q (w 0x12cc1f681d716f1 0x2aa4285825f0e86 0x11b420784e9175e 0x1f1c55b86631646) (w 0x19d428a86250f42 0x4e440284d0881f 0x12cc3d087c7132a 0x1bf448186da8f77)) (q (w 0x1eec26a8d5908ee 0x1eee25987a10f8e 0x1d0a402c07f02dd 0x1adc36d80e71a02) (w 0x175c3ae85f1034a 0x1faa457c7bb02e6 0x15246bc6fd0652 0x1e2c46b89419532))) (q (q (w 0x103c3f1861d115e 0x1d0a207c7bb02e6 0x1b6c35b80e7146e 0x6740cb819b0f16) (w 0x143a207c7bb081e 0x7a41c78acf09d2 0x103e20788b28f77 0x6ae05580750355)) (q (w 0x1ed4457c4990fd5 0x187425e88d7881e 0x2adc3f183f9030a 0x19d435b840f0f6a) (w 0x1554494848a87f3 0x16bc3f58c1f0aa6 0x1f8c31087c50bd6 0x19e446b804b156e)))) (q (q (q (w 0x11342eb875d168e 0x2fbc22f83f90cea 0x103c3da84611166 0x64c4b5404b88ba) (w 0x22f43ba867d0dfa 0x1d0c088878b030e 0x175c3ae861d01ee 0x1ada1fcc40f0f6a)) (q (w 0x12c3a183f906fe 0x103c3da8bef08a2 0x157c157404b88ba 0x1e2c0888054855f) (w 0x1ed42eb875d0c3a 0x12c53e437f881e 0x103c3da837f030e 0x1400680fa8097))) (q (q (w 0x840fb822c86ff 0x96c12c80b500a6 0xd2c159816f02da 0x6ac0574021869a) (w 0x79428c8ad2816b 0x1c1411f898c8357 0x8fe0258626845b 0xfe631b84630971)) (q (w 0x103e025863b05c1 0x29c57882791819 0x1f8a226c10901ae 0x103e3c5827f081e) (w 0x103c053803f1595 0x17c0998b4d0e86 0x1b6c3c587c700da 0x52c09d405f8d6e)))))) (q (q (q (q (q (w 0x1b6c3c580c300be 0x33f202fc6fd0d6e 0x33dc21f86fd096a 0x303406b83351812) (w 0x1d41ac82790136 0x9e4557440f8dfa 0x55419b8335181a 0x103e37e840f089a)) (q (w 0x9e460680d71431 0x103c57883590126 0x1b6c35b86fd00be 0x5cc0c0818502f6) (w 0xe0202fc1870f16 0x47c05883a30802 0x35c6068279007e 0x2bc43d087c701b2))) (q (q (w 0x55401f8afa881f 0x103e578840f022e 0x534226c92f1819 0x2f4c606445181ae) (w 0x114408b803f0136 0x1adc37e8af1081e 0x1e2c0b9818502f6 0x303204dc05f030e)) (q (w 0x103e08b803f1826 0x103c0a280d70899 0x5ec35b86fd15e2 0x61c3c58173030a) (w 0x1b6a02fc09b00be 0x2ac202fc05f0302 0x57a04dc4d1082e 0x144c2694145813e)))) (q (q (q (w 0x2c40a98356881f 0x17c20587b482a7 0x54c13c8b20889b 0x113437184d30756) (w 0x29e404d866315e2 0x1ed40b987a10f8e 0x17bc0ca409b80be 0x26c0be86b682a7)) (q (w 0x1ce204dcb6d0db6 0x303415e8117004a 0x11361fe84d2804b 0x45c0bb86fd02a2) (w 0x327410186b70c82 0x26c3d087c704f2 0x17c3da835506b2 0x1a7433c415182e6))) (q (q (w 0x4dc18080cf0416 0x946a1803b0856 0x190423a846f0d6e 0x46c08b812502ee) (w 0xaf43ba86fd169a 0x30345b58335056e 0xd5418d823b02a2 0x5cc3d087c706b2)) (q (w 0x9604d805f0f6a 0x19020a8c56b172d 0x2f5c03f8d23100e 0x1dd43f5812502e2) (w 0x1adc13c874316d6 0x1e843e386fd02ee 0xd5401280e10136 0x5cc02f87b506b2))))) (q (q (q (q (w 0x1904254844c804b 0x946098c0d193a 0x1f1c1ac83550476 0x17c3da81730f42) (w 0x11d420b40258136 0x940c1878a8137 0x5e43a242bd8d6e 0xaf43d080250f16)) (q (w 0x17e02f87b50f8e 0x1e2c02f817f0db5 0x8c36d405f804a 0x190426b42bd831e) (w 0x11361338020882f 0x3aa228c56b1309 0x15ac13444b98c76 0x8c07586da84d3))) (q (q (w 0x1ed22aac7b50096 0x5f436442bd857a 0xfc239cc6a50d3b 0x108424547459662) (w 0xc66635831891af 0x1dfa494c4090459 0x3524284495f890e 0x12cc42a45098c52)) (q (w 0x240e48186d892d7 0x261628a8b23144d 0x196c22e8a110b45 0x21545ca863908ee) (w 0x196c2f786388cb7 0x1fc61d787f093c3 0x27d446bc3af11ad 0x124c55b89e10a3e)))) (q (q (q (w 0x25ac30d84091256 0x18e45ca85a31afe 0x31fa2d1c65b10aa 0x16f444346398c1a) (w 0x174437465b8bd6 0x1aaa42ac3ed0156 0xedc035486f9726 0xe0438289ce910f)) (q (w 0x1dca4b5c4051222 0xebc62249e1851e 0x286628a8d82942b 0x289e210845d1159) (w 0x29660088015002d 0x189a52dcac51971 0x302c02a4a7d8b46 0xdc0028ca0951f))) (q (q (w 0x18043134aa79676 0x24360bf890c955f 0x34a2562c5cf1555 0x5dc44f4acb8262) (w 0xd244048a7e95a7 0x168a404c17f0c52 0x18a45d14add86b2 0xa844e988fa95c7)) (q (w 0x114e229816a91f7 0x16a24e9caf91a51 0x2bae31482bf056e 0x161a57cc6750c4d) (w 0x182c58b4afb881a 0x2cc641c86269643 0x30a21e1c4a90785 0x45a5b6c8511562))))))) (q (q (q (q (q (q (w 0x12ea01ec03d01f2 0x175c3ac4b798b46 0x2e4e011847c96f7 0xc525cac1a30045) (w 0x182c14d888f13a6 0x274e01781f0911f 0x189a5b6c19716d9 0x25dc1894b978ade)) (q (w 0x14b42474977862a 0x26ac5fa448f8c2e 0x207e2b8881e9357 0x2a6a5d1c3c707cd) (w 0x2e9612d825d1302 0x13c00d821111d5 0x6e0b5816d195e 0x13e22f84610cd5))) (q (q (w 0x1a3a108c5a3097d 0xfb41f788eb873a 0x134c47584d4975f 0x32ca475c3ed07de) (w 0x2f4e3e1879f1ab2 0x168a481c9030df5 0xc6c180495992b2 0x29a6534835297af)) (q (w 0x24725eec47317b9 0x32cc0ca4c0982f2 0x31be5d78d22983f 0x31fe3bb82e90ec5) (w 0x134a650c6570c4d 0x168c6504caf975e 0x328622e8a4b10ea 0xa0e0e281c30505)))) (q (q (q (w 0x102c25984751875 0x2a5c3f14c3b9a46 0x1f9c3c486fb0fca 0x88c280854a9973) (w 0xb6a65dc27706fa 0x96c08b81d7017e 0x32e42b58ca101ee 0x15412f8cbb0506)) (q (w 0xe0c23b8ac71916 0x30ec4e78a41159e 0xf4c2058a4711b2 0x12cc6a18d230c82) (w 0x254044808b00fe 0x1be454b87dc817f 0xa0e3c387e10fbe 0xa0c650c56f14f9))) (q (q (w 0x1bfa141c3471166 0x96265cc78d02f2 0x12cc2e489370a46 0xd1c02a8a7d08ee) (w 0x1dc430585ac9977 0x5e4124829d19de 0x1f8434880130a02 0x93413b85630f0e)) (q (w 0x230c2b78ca707ce 0x2e141418cbb0ac2 0x30ec12f840b017e 0x19041e9847711b2) (w 0x1fc2598d431a46 0xfb402a80890116 0x2fe61d840b0966 0x296c09a832b13e1))))) (q (q (q (q (w 0x15432089cf067a 0x11dc2598cb3032a 0x168406980ce826b 0x4dc30781bf18d2) (w 0x9e44408bc10c9e 0x292c5a140d384e6 0x384069852b0a9a 0x115422c820b083e)) (q (w 0x15412f82591652 0x12cc20583e70706 0x2ca401289b681a7 0x230c32b8d91158e) (w 0xf9c1c180d30ad6 0x22c04489a3026a 0x21d402a83ed00fe 0x32cc4da83d3032a))) (q (q (w 0x348c22e84770c82 0x267c13c827304fe 0x30ec46c80bf0136 0x9620584b304be) (w 0x189a04dc12f0ee5 0x16641ac40bf8ba2 0x11a44d340d386aa 0xa0e2ac896a826b)) (q (w 0xe0402183a30155 0x1f8c00787e88087 0x2b32055c62f0c5a 0x30c1df429d878a) (w 0x9d413d8c0c867b 0x46c1d58932877f 0x4c40aa4561822e 0x29605281448b33)))) (q (q (q (w 0x12fa0a2c4b30045 0x1fd4289493388c6 0x26d668d80fa934f 0x277252dc10d01f5) (w 0x15ce2e784210ae6 0x3ea566cc8f1725 0x3842b94b438046 0xa7c1508679050e)) (q (w 0x19e631887a88ae7 0x15ce1508c8b0ae5 0xa5415083a9192d 0x1b525c2c3770496) (w 0xd6261dc7af0302 0x5cc40c805b18fa 0xdec23e824a9977 0x12fc1f983eb0776))) (q (q (w 0xd461980e1189a 0x3e445c8cbb170a 0x2e1615085730966 0x234c455c8ab0f5d) (w 0x11742f585af0b22 0x3e42598287170a 0xa8464585730cea 0x168c261814099af)) (q (w 0xa84259857301f2 0x130c66b85548987 0x22e42598cbb0542 0x1c522aac57301f2) (w 0x28fa66bc7b517de 0x22ac1dd83eb07e6 0x16bc648859106f6 0x130c5c2845d0bd6)))))) (q (q (q (q (q (w 0x322c01a8c33050e 0x32ec33a855519ae 0x15cc07c84b31172 0x1a6c00444c38542) (w 0x16463fc81ad0aab 0x2be22aac5210aa9 0x325c2c885550282 0x18a414a84c31916)) (q (w 0x15cc27388b90966 0x2eb44f744c38542 0x121c0b5812318f6 0xa840a08629189a) (w 0x31ec09385f6890f 0x1ed22aac16b0246 0x17ac2d78555158a 0xa84645848708ba))) (q (q (w 0x22e465d862901c2 0x145410e80f900aa 0x147426c84e918d2 0x12cc261850f0a1a) (w 0xd416982950542 0x173c02544878ae6 0x1d122aac6270987 0x121c01a8c33159e)) (q (w 0x66c6b744878ae6 0x301a2b9cab114f2 0x18345c84591878a 0x1a6e57780fa8bef) (w 0x1a6c1bd8acd0c55 0x147c0088005053e 0xa5445c82a1192e 0x106c22749ef890e)))) (q (q (q (w 0x220c47684d70242 0x346407d444f82e6 0x27bc2f585931256 0x27be2438005053e) (w 0x1bdc35883291419 0x28fe2d187850fb2 0x1e745da8a4d0d49 0x28fc2e9816f0106)) (q (w 0x9dc2c084cf11da 0x49c5bf86fc84ef 0x1e7409386f68f3b 0x9dc227867502d6) (w 0x17ac2d785931b12 0x23fc00280e1050e 0x3fc10d85f7194e 0x1542738c970a42))) (q (q (w 0xa8414a8c9319f2 0x27bc31484871172 0x16041db82ae84ef 0x1cc2af84ad048e) (w 0x9dc240869b136a 0x86c0088005053e 0x22e464b852101fe 0xa844f78bf7090e)) (q (w 0x221a039c29505a6 0x104c5c5816f00fe 0x17ac4da869b06f6 0x22e4008800501c2) (w 0x164c3258c90848f 0x2fdc0398071048e 0x3fc10d89ef061e 0x325c649852119f2))))) (q (q (q (q (w 0x22e414a829f0542 0x2302038c2d3090e 0x1eca039c3ef099a 0x168c2aa421b8936) (w 0x364085824a848f 0x2e2c099806d02aa 0xc5a125ccbb11da 0x99c3c7427792de)) (q (w 0x2ecc3d642af8fce 0x81c10280a6861f 0x2e2c0998c7b00da 0x4ce27a817311da) (w 0x26d4647859309a1 0x121c002829f0966 0x121c1aa824b089f 0x4ca125c1731172))) (q (q (w 0x325c2278b8b0112 0x5cc24382950542 0x34c1258309060a 0x44467a413382e6) (w 0xcbc440814100aa 0x4cc03880e10612 0x232c30887b88267 0x322c08885af173a)) (q (w 0x50402a85eb159e 0x264c2f8810d172a 0xa84069813301f6 0xa7c2438071000a) (w 0x230c15088ff048e 0x2d0a038c071159e 0x1403881338966 0x28ea038c29f090e)))) (q (q (q (w 0x91e3148221122a 0x140c12388c30aa9 0x50464582dd145e 0x1c414a82a10966) (w 0x91e14a82a1192e 0xa8416e8c9303dd 0x13140028071052a 0x91e14a82a1048e)) (q (w 0x2c3a125c07105b9 0x3fc26282dd192a 0x3fe03882950542 0x5040f481110e31) (w 0x149412382dd00aa 0xa7c150807116c6 0x44440840718392 0x1c402a888b0046))) (q (q (w 0xf5c16e40718542 0x32dc63e81fd0d56 0x1c414a81110f5a 0xd540b983531116) (w 0x4444de429f80aa 0xcbc18d888b0542 0x3fa14fc29f00aa 0x1c414f85d916c2)) (q (w 0x71c50c8c7680e3 0xcac5db82210622 0x18a41c881ef116e 0x10a14fc5d916c2) (w 0xdbc1ba807d100a 0xcbc23e837f0352 0x17bc2f48c870b6e 0x8040f281fd192e)))))))) (q (q (q (q (q (q (q (w 0x34c0b9829f0396 0x8c16c80e11292 0x17645b086290caa 0x442184c07105ae) (w 0x1c64454868d0c6e 0x195418488790622 0x1c44a482d90c52 0x171c2b889cc86df)) (q (w 0x4443db87b90f5e 0x222c1c881e500aa 0x1954184836f0656 0x1c603882d70c52) (w 0x1eb431b81110e75 0x1c618480710f96 0x442184ca9d12a1 0x3004380436f9116))) (q (q (w 0x171c40a43d78ef2 0x12060b9865c889f 0x17ba243c67d0de1 0x8041ba837b1726) (w 0x31418682d70aca 0x126e01180fb002a 0x11f41ba88bf0ac9 0x17bc2f48c970b6e)) (q (w 0x8c24d82dd0402 0x126e2ec8b610722 0x1da4355808311cd 0x50441a81110f62) (w 0x17a44c48c970b3a 0xb6416e81d70402 0x1da2262c07100aa 0x12060a081110902)))) (q (q (q (w 0x131407d8015061a 0x288c01180550936 0xcfc2ec8b610722 0xb7224dc35300e2) (w 0x78c18684818902 0x1c402a849b0016 0x126e2ec8b610722 0x126c0fe827b0901)) (q (w 0x2d841c8807100aa 0x2acc3d844818bb2 0x1da41ba8565106a 0x444143859d08fa) (w 0x50416b85e90b6e 0x7f410285fd0636 0x251c1ac8355109e 0x8c03880550902))) (q (q (w 0xdd62ec8b610722 0x1ee21c8caf10de1 0x181c52e44819832 0x1b3a24dc0710ed2) (w 0xd540b9802314a2 0xc6c262c0710ed2 0x1aac3f78cac8a4b 0x19f22e3c56b0b27)) (q (w 0x2bc41ac86f102e6 0x1da402a85c704e6 0xb5c0eb87b300e2 0x126c14382d901c2) (w 0x279a24dc3750a4a 0x17ec37889fd050e 0xd4c3dc8337027e 0x1c43b4849b04ea))))) (q (q (q (q (w 0xd4a24dc3750392 0x256401182751712 0xdd402a849b0222 0x15424d81110282) (w 0x126e08886be86eb 0x1ffc40c81750721 0x8c367876901ce 0x5cc4e088188723)) (q (w 0xe4465b8a510a4b 0x223408887690d9e 0x1c402a83750046 0x2b0455186f08723) (w 0x5cc40c81750a4a 0xe4601186cf0722 0x1c4292ca510ed1 0xdbc1c880230d9e))) (q (q (w 0x6321b7c05506ea 0x4bc1808a510636 0x1da436787b1042a 0x1c444e802300aa) (w 0x18c42ee86de831b 0x1540c683758222 0x23920c6c0710046 0x1521c8c1cb0c52)) (q (w 0xdd6038802306ea 0xa4c61e857d06a5 0xe4462185e909ce 0xe460e781cb0c52) (w 0x131418d83351379 0xdbc1ba85bb0722 0x27f21c8c18d00e2 0x16ec1c882990e82)))) (q (q (q (w 0xdbc0e5862906ea 0xdd60a0818d831a 0xe4609384531141 0x316c150806518ad) (w 0xc6c032c6e91642 0x1bec1338a99182e 0xc6c190806488a7 0x2adc33288ee80cb)) (q (w 0x1941a5825f1886 0x19622985151432 0x114e3be87831221 0x12644498dcd0ec5) (w 0x16dc538877f086e 0x1e24382845312c2 0x114e2a885a30aa6 0x10a421c8be302b9))) (q (q (w 0x182458c8723087a 0x23142da443989c6 0x10b406580c102ba 0x30b42d640cb8f06) (w 0x4bc21c85b70196 0x87411b82350ec6 0x287450f84850197 0x21fc56384e30416)) (q (w 0x154422987870c12 0x17243c684c30c42 0x175c3a583910dd6 0x114e2e987850f06) (w 0x1a7c310820b0195 0x287c50e8783090a 0x1d2c2e4878d09c6 0x174c3c286090bae)))))) (q (q (q (q (q (w 0x23141c040cb8986 0x90c67184390b6e 0x32c2a48b83048a 0x287450f84850d3e) (w 0x1e34261860909c6 0x1e0c2eb874b0b92 0x32e2e987850efa 0x121631086250a69)) (q (w 0x20c3fb85730d49 0x12cc1d7883300fe 0x17243c68215090a 0x1dfc398877d0f06) (w 0x12163c385a307f6 0x4c410585331a51 0x18843128b1718b6 0x131626182a10c16))) (q (q (w 0x14d64bb8331173d 0x384c29a83330989 0x12143b1860b0542 0x1e1422980cb0f0e) (w 0x130c2eb86eb0e96 0xc22065c3910ba6 0x4c469481bf03d2 0xccc58b8d570246)) (q (w 0xc2626182a10c16 0x168c184806500a9 0x19626180cb0722 0x338c58b86931595) (w 0xa8430584a50666 0x320c69a43098986 0x19437f87a50666 0x182c1c885c90612)))) (q (q (q (w 0x1d44b640658986 0x5ac0b7812302aa 0xd040aa43098666 0x2a20aac0fd0326) (w 0x424080802d103a 0x64c0aa80d901a2 0x3f43a781d100ea 0x55625984d08213)) (q (w 0x1d442f7851b1562 0x42c55b875b177a 0x384184874f03a2 0xccc08486a101fa) (w 0x175c2e4875f00f6 0x4346d187508217 0x424350810b032e 0x17242eb875f01fa))) (q (q (w 0x8b2084c33300f6 0x12645de875b1392 0x104c2db8c428217 0x20745bb84aa8613) (w 0x64c01183bd02b6 0xacc0e082f30d8a 0x1546118a991ab6 0x5bc091812b00fe)) (q (w 0x1d4184875b02d6 0x744261810b0d42 0x1d342e4875f0452 0x1d3c3a9807b0e0e) (w 0xe4437381090666 0x1943a885a30196 0x1d4424c89910bae 0x8b2032c5d700ca))))) (q (q (q (q (w 0x192084c1d11a5a 0x196261860b1102 0x14545d0825f0041 0x1d342e4875f0c4a) (w 0x130c27187530e0e 0x1d6a085c5d700f6 0x1d34312810b089a 0x42e2eb87530e0e)) (q (w 0x1c1c3a686250899 0x326a114c5d70ea6 0x42c114875b0e3a 0x17243af84c300aa) (w 0x175c3a7875500f6 0x8a62c4896c8217 0x85c55680ed02d5 0xc94193801d0382))) (q (q (w 0x2ea43ac801d8696 0x1d342e984c30c4a 0x1d6c13387530e0e 0x72159c07b0bae) (w 0x1c1c3a685d30c4a 0x7613385d70ea6 0xe0444283d317b5 0x252c1a581310182)) (q (w 0x8840dd85ad14c2 0x138c62489df118a 0xacc0f3801d16f6 0x1d6c02a808704ce) (w 0x182c0f9851d0452 0x1ec2e4875f0986 0x762eb874f0eaa 0x25fc5128c750859)))) (q (q (q (w 0x2aec6bd85b90536 0x1d7c373810b003a 0x7626185c90bae 0x3064b980cd1a51) (w 0x224a085c2a10c16 0x26e440e8a630b6e 0x7fc69a8d3b0292 0x2c7c16c8c630d62)) (q (w 0x12940418ae71906 0x182c2e984e31062 0x13cc1b584c30542 0x310c37f414980fe) (w 0x99c19882bf0df6 0xc6c0f2834b108a 0x1542e4895515ce 0x130c30582a112ee))) (q (q (w 0x28cc52985ec83cf 0xaa437f86731856 0x7a40f285031a76 0x1a4c0f3830b15ce) (w 0x172402a814912ee 0x13cc26182a10c16 0x130c1508da48293 0x19400e810b0292)) (q (w 0x32c1c884c30b46 0x175c16b8748803b 0x42e2ce85ea80cb 0x5262e487770986) (w 0x117444089bf0ed1 0x130c03285a10292 0x12642ab84ba80cb 0x742d180648293))))))) (q (q (q (q (q (q (w 0x79e25980f080cb 0x27241f741f38336 0x1da424c81490046 0x1fc04186a303e6) (w 0x17243bb876702de 0xb620a4c0550eda 0x1d240a480e11162 0x130c2e487770bae)) (q (w 0x168c03285030a0e 0xe4437485d30ede 0x155c4104065803a 0xffc3b48a7115de) (w 0x2e6411681091222 0x1db43b389bb107a 0x11dc0f988528293 0x1d9c22e89bf0ed2))) (q (q (w 0x1542e487770eda 0x7fe2e487770bde 0xa642dc8d5d1615 0xa6e23b85ee8453) (w 0x184422f846106d9 0x1da424c89bf097a 0x20c19286a303e6 0x188431280211282)) (q (w 0x1ddc38587670b9e 0x1db43b587650b92 0x10e2159c77304ce 0x8dc11a83810b6e) (w 0x182434f8549076a 0x1d9c2a885530ee2 0xacc02a43098eda 0x146c0a487730612)))) (q (q (q (w 0x1dbc0ff851d1732 0x17243bb82290ba6 0x19426185d70e92 0xe442d1801d0dd2) (w 0x17c4658401d8196 0xfec3d7812f00f6 0x19641885d30c3a 0xa1c03d88290ffd)) (q (w 0xc84097862105fe 0x1962e980650f0a 0x1f62065ca190f3d 0xfc2032c5d300ca) (w 0xfba0a4c36506ce 0x302a0ffc3f1078a 0xace02a817301c2 0x17ac2f4850500e5))) (q (q (w 0xacc1aa4073832a 0x7f4638823b04e6 0xc2601981951172 0x1f8c3b988f10fcd) (w 0x29da185c56b0df6 0xe042db830b0986 0x146c28285af03fe 0x15445c81530bd6)) (q (w 0xd4c19b81490c56 0x6941594153832a 0x1bc2159c30906b2 0xacc3b486cf178e) (w 0x4341a983370222 0x38445c8c7102a6 0x7940ca830906b2 0x21ba0a9c0550066))))) (q (q (q (q (w 0xace3b487b30fde 0x325c0cc819d0c12 0x27f40e48201067e 0xc241ac835302a6) (w 0xb4c02a8111032a 0x1cc54841538c56 0x130a039c1cb0af2 0x17ac2f485031aba)) (q (w 0xc9624387688613 0xc9e0b981a50332 0xd5415f83090c4d 0x15ac31585f3032a) (w 0x267a184c111064e 0x1ecc0d2840b18de 0x72c0f780730612 0x4440ca88b902a6))) (q (q (w 0xb4c01980e100aa 0x54e0d2832480e7 0xc263d987ef10cd 0x23418485f106fd) (w 0x44403f803303ae 0x25c1aa430980aa 0x5cc0a9432586a6 0x5ba0a9c0e10222)) (q (w 0x134c36786f102ea 0xf9c0e3868f01ee 0x54c1ac8099186a 0xcd42f583a90a0a) (w 0x72c0f782bf09ca 0x38402a81111172 0xc94044807f0066 0xd060ca80730612)))) (q (q (q (w 0x27041ac823b18e1 0xdb40cc815286db 0x1cc18483250682 0x1540ca88b90066) (w 0x2a8411d8d7c80e7 0x17644e0835506b2 0x2acc5aa415385ae 0xc263b4831b1542)) (q (w 0x384088832702a5 0x4446814153832a 0x340434c432582e6 0x5cc39b81730cfa) (w 0xd0668086ba864f 0xc9e0ce80e1064d 0x2c61980351035 0x22d42f589b508da))) (q (q (w 0x38419383248873 0xc9602a807302a6 0x3140ca88b90871 0xa1c0888308864f) (w 0x154c3cd430985ae 0x124c26989950f3e 0x1f8221cc6150c26 0xc2421c87791566)) (q (w 0x26942f485af113a 0x251c18d8aa1040a 0xc941aa83591522 0x1cc16b828702a6) (w 0x1ce02a81951172 0x54e54d898105f9 0xc2612b8cd11749 0xc261848cad0d45)))))) (q (q (q (q (q (w 0x2b220a9c1a502a6 0xd640fe83258476 0x75c2ec831b02a6 0xc220a9c89d050e) (w 0xd4c1aa825f034a 0xc2415b81528613 0xb6416e81d700aa 0x54e4618073032a)) (q (w 0xc261ac81fd1521 0x17ac2d7830b0aa9 0xc2444a819d099a 0x14140f48c8b00aa) (w 0xb644d28b0f1762 0x65403982dd02a6 0x102c52388988617 0x14141858439834a))) (q (q (w 0x26945878bb10a36 0xb6416e88b902a6 0xc920a9c19500e6 0xd541ac89c1056e) (w 0xa1c240430b8bb2 0x6643b486f105b2 0x65403982d90616 0x164c02a811102a6)) (q (w 0x75c0a987b30ad6 0x154088807305ba 0x1394282843880e7 0x348c1b681f508e6) (w 0x22e40d2835506b2 0x50416b82d90066 0x6940a0415380e6 0x1cc65981530616)))) (q (q (q (w 0xd4c0ce833e82a7 0x7240e581fd0612 0xd4c1028c028617 0x2fc40e4819d067e) (w 0x50418582d70396 0x2f4a185c15300e6 0x34ba192c79f0272 0xc9431787a90272)) (q (w 0xc2c4a3885908da 0x7340e580730282 0x1ca185c0731966 0x1d1c35a43259966) (w 0x25640b9819d171e 0x38433e436d8282 0x14144cc443985ba 0x17ac2f48bc5132a))) (q (q (w 0x1e7c45c84390af2 0x1ad454586fb0312 0xdb430c85f10db2 0x54c03987730282) (w 0xf5a192c3250616 0x5cc0ce836d8106 0x50435d80551522 0x54c18583250c5e)) (q (w 0x18c4681407380e6 0x9fc0b984350682 0x38444d835306aa 0x2e220a9c07305ba) (w 0x9d44ac8353021a 0x22d42f581531592 0x176416b82dd018a 0x30020a9c0730c56))))) (q (q (q (q (w 0x1ddc35c86ff0106 0x6740d281730c5a 0xdb435d430b9116 0x5cc0d2819d0616) (w 0x226c1aa430b9116 0xd06316872a864b 0x9d4192836d9896 0xc2c42684d30a26)) (q (w 0x54c4458409186a 0x9d4564415380e6 0x126a185c32506b2 0x16841a98d790636) (w 0x2b241558275134a 0x22d42f582870bb2 0xaae0ca862b018a 0xd4c13f83271a05))) (q (q (w 0xc2c0b982ab1136 0x176416b82dd01c2 0x18ac0a981950222 0x16045ae415380e6) (w 0xa6415d8c471886 0x2aa214bc2d3052e 0x234155c3ed0a7e 0x24443828a5b001a)) (q (w 0x32c55b8c430b7a 0xb640fa89f30066 0x18ac2ba827f052e 0x310c4fe42979172) (w 0xa5c1a982b7057e 0xcc09f8c70852f 0x2a9a15bc2d913fa 0x161c61989a507fe)))) (q (q (q (w 0x4fc1218b3b0526 0xd4c15b8ac917ce 0x31b2149c8b90bb2 0xa4e45c829304ea) (w 0xa4c14b86ad06a9 0x96c03f82aa8527 0x9fc4cc86950b06 0x75c315805504be)) (q (w 0x65444584090c3e 0x14fc53242978526 0x161c34a83e70792 0x222c20482971abe) (w 0x18ac0a98293032a 0x28a20a9c07300aa 0x1faa149c1ef104a 0x222c0ca40ab8156))) (q (q (w 0x35c44d28c1a852f 0x9ec427819d052e 0x1ce03981531212 0x5aa018c0310119) (w 0x12cc0c6408d84de 0x664534415380e6 0x1b3c4538335166e 0x15401181110ed2)) (q (w 0x54c259837506de 0x1c4315407380e6 0x182c34587b482a7 0x44456787b102a6) (w 0x1cc038814100aa 0x4442598c1e8223 0x1acc2618c1c82a7 0x96c04186b50d76))))))))) (q (q (q (q (q (q (q (q (w 0x7a46388b1d04be 0x15e464b8a2f0402 0x34c0d288b900aa 0x26620c6c1d71186) (w 0x17ac2f48505099a 0x34c0d2818d178a 0x4442598153159e 0x92c16b418d80e6)) (q (w 0x1cc0a9818d0333 0x1cc08884b3126e 0x24dc26380708223 0x2d8c0cc80d310d2) (w 0x5a20a9c0730222 0x310c5898c8f021a 0x2b3c0fa8311156e 0x31c414f832b06a6))) (q (q (w 0x321416c81531606 0x34c0cc8b6301fe 0x34e08880731172 0xd0458040ff852e) (w 0xc4407d410d8656 0xa5416b82d9190a 0x2d8c086836d03a6 0x314c5fb4153832a)) (q (w 0x54c0e58c5504f6 0x68c069862b0c1a 0x4440398b6301fe 0x2a94086835481ff) (w 0x1cc0ca80ff109e 0x1c2069c0d30222 0x3fe03980718966 0x1c6039807101a5)))) (q (q (q (w 0x1cc03880ff126d 0x1ce20586a480e3 0x6ec0df836912e5 0x182c62d833d01a7) (w 0x4460f1819881ff 0x1e1a0a9c4f70471 0x1a920b4c7630c0a 0x63666386eb02ee)) (q (w 0xdf20cac3750b45 0x182c6ab41f586f6 0x41e08385a28473 0x24ba125c21d0bed) (w 0xaf402f426f833e 0x6ae13e81aa852f 0x257a14fc19b0785 0x28640844195832a))) (q (q (w 0x3fe11c80fe8213 0x23e211cc6370831 0x182c69a42ab8b8a 0xaee50c8984856f) (w 0x269a012c1a10049 0x31942b142bd9862 0xc2e632893485a7 0x2002188cc3513e9)) (q (w 0x18ec25f43259432 0xcf63188614864f 0x2a221a0c5711225 0x6cc10c436f8b9e) (w 0xdd650c871c8433 0x2502075c18101d5 0x734021437d8c7a 0xf0e31f85768087))))) (q (q (q (q (w 0xd2a1ebcc351b09 0x8e21a1c3430b46 0x17d415542398bb2 0x43608685a28557) (w 0x113a186c1c90619 0x60425c434b8c6a 0x6097800087cf 0x106635d862d0d71)) (q (w 0x10d63bb862d0ef1 0x4a4505862d0dfd 0x10e630f825a8253 0x1136380862f0df5) (w 0x113e3dc85fb0ed1 0x114e2e980650edd 0x3132108c0710421 0x119438a4481897e))) (q (q (w 0x178c53786ce890b 0x4dc02c815e890f 0xbdc3bb40598276 0x8c40c449b8d8e) (w 0x12ae3ff8762894b 0x1d2225ccd250f19 0x17543b744c598fe 0x2bc425244c78e92)) (q (w 0x133660b87b8894b 0x229437483290ef1 0x16602c81588a0b 0x56640c8c13119d) (w 0x153a289c07f0681 0x1a20a9c54702a6 0x1cbc26745358812 0x7d415d8b2317ba)))) (q (q (q (w 0x145415dc4b30812 0x151e6328b6c8a7f 0x15263c485690f09 0x155621f87f5106d) (w 0x20b22b1c6070ed9 0x8ac10c45778b72 0x14e17f82fd00a6 0x348a115c0d10b31)) (q (w 0x331c44182fd88ee 0x159c3b8457982e6 0x4bc37445938ee6 0x3d40b84599824e) (w 0x1bbc0bc877c8b6b 0x16f60388a7c8b77 0x171e3a581830d41 0x13fa2eec1790df5))) (q (q (w 0x187c30e838703be 0x3be0778ce883bf 0x7de0fd81f709f9 0xe1e5e683cf1319) (w 0x1572141c37b0505 0x136c3b743cf965a 0x85440f44ff8ee2 0x17b623184568abb)) (q (w 0x1e142f8c57100a9 0x1e240c186b48bef 0x1a945b6869c8bfb 0x2db2308c7830efa) (w 0x60c34b86a90d5e 0x278a308c61102fe 0x2f641c046158842 0x3174313461995da)))))) (q (q (q (q (q (w 0xfe624c83f88c6b 0x18de2d189330f19 0x220431dc19500a9 0x1c416f85a10c56) (w 0x16861c781e90a1e 0x12cc3bf8465095d 0x1b2439f85150f12 0x1e142e4878d162a)) (q (w 0xb43a280710ba6 0x2c54364817d0b42 0x1e141c781e9174e 0x168603886a50ba6) (w 0xfc43b18bd100a9 0x22c28784d9126e 0xe3c0f48ba70f0e 0x12cc31d463d80e2))) (q (q (w 0x1e142d0863d0c7f 0x1894310887d0ba6 0x18fa2d0c0710e22 0x16c54a463d80e2) (w 0x1dfc2d180f90d92 0x216c3bf463f80e2 0x29cc2a4464b80e2 0x1034205863f0c96)) (q (w 0x18f404583ef07e6 0x29b231ec0710e22 0x1184096849702ce 0x1244245845b096e) (w 0x18f231fc4211652 0x1c438885a11902 0x192e038805a8c7b 0x309232ac12f0921)))) (q (q (q (w 0x12cc0ca465d88c6 0x275c32d466580e2 0x119423186c90f1a 0x1dfc5c584bf08ba) (w 0x1e0c2d184091222 0x196e1f980710efa 0x5a60b48ca10f0d 0x1e22339c05500e2)) (q (w 0x1c461b85a305c2 0xebc32d89ea8d1b 0x4bc02a86650922 0x1c43c584210ec6) (w 0x18ac2a183f08cb7 0x196a2a1c1e9071e 0x19943468543134a 0x30cc0388c3700aa))) (q (q (w 0x196e03887110ce6 0x1c42d185f70c4d 0xb7c26c85e08bef 0xb401785f70062) (w 0x24dc3c584210e22 0x1c432d80550cca 0xb7e33285428063 0xc416f8d470f09)) (q (w 0x15433289371916 0x18f432d87110b46 0x18d2018c0710b42 0x180c2d184e90e7a) (w 0x196c0188c8300e2 0x1c438885a10c7a 0x99404180208063 0x1ecc2778c2485bf))))) (q (q (q (q (w 0xfa416e44ef8fca 0x24dc3dd867487d3 0x168649b87ba8a87 0x27ac2c3855f0775) (w 0x2aac3e2455f800a 0x178664584f109d6 0x17de03885a313ed 0x1342301c0711715)) (q (w 0x356431aca57132a 0x19ce04186b48cb7 0x16f2346cacf194d 0x15449b868d1916) (w 0x1aaa2a1c5a10a86 0x2d2a2d0c69701d6 0x1541328ca70106 0x8c03885a30b42))) (q (q (w 0x1a545f986748d2b 0xc416e81e9051a 0x12cc3148005000e 0xcc0cc428d8a86) (w 0x7a40cc428d851a 0x1cf464184e88d2b 0x20c6ed8a368d3b 0x20c465385a104ca)) (q (w 0x168c02a80230d3a 0x14003803100e2 0xa3614685430966 0xfcc16e80e10901) (w 0x1c42d1854507d6 0x8c5f5873d0c06 0xe3c5d385430966 0x10722a2c28d03d2)))) (q (q (q (w 0xe942c8854d0af6 0xe96259862907b6 0x161c140823b04ed 0x9de31480710a32) (w 0x15ac36c8a110fc5 0x1c42d182770c4e 0x8c5f58c8b00aa 0xe941f5853b1166)) (q (w 0xb74070802d0a8a 0x150c39f84b30c06 0xa340f4838f174e 0x9de0f481990e7a) (w 0x321414a824b145d 0x66464184e71292 0x284436a43a59172 0x168c6458d470faa))) (q (q (w 0x320c4188beb00e2 0x1540118277074a 0x9de2a184b3051a 0x13bc3db898f0d9d) (w 0x102c3258beb097e 0x1c42d183f3081a 0x9dc00280070062 0x284436e428d80aa)) (q (w 0xf6e0bf86dc874b 0x320c64588310bed 0x21342598cae89df 0x1af228cc1730c96) (w 0x1b8c622819b024e 0x12cc4c38923075e 0x9422a1c2770116 0x12ec1c283c1092a))))))) (q (q (q (q (q (q (w 0x2fac3678b29097e 0x1b4c36d85190a86 0x168c36886d50d96 0x9dc045808f00e2) (w 0x1f52128c5751916 0x1c42d18cd31a8e 0xe161288c8b1062 0x92c2a0827d0631)) (q (w 0xeec49e88550c1a 0x1b8c01583c90336 0x248c1f78c650616 0x22c00284b3130e) (w 0x3ac3db402b84ee 0x13bc128802b070a 0x15403885a3051a 0xae64184e71062))) (q (q (w 0x1edc594845f0c7d 0x1f243d187e90e4a 0x2b5a128cc8b1062 0xae40b080210326) (w 0x1084622845b02ce 0x322c3c887170f6a 0x17c38a87ea82c3 0x17840b084631652)) (q (w 0xebc12888310b46 0x1a3420683ef0706 0x10344f5803b00e2 0x1c01882770116) (w 0x320c02a8023000a 0xa7411e41618056 0x12cc0d089870a8e 0x2c002840d02c2)))) (q (q (q (w 0x9dc015803b0116 0x20c46418c8b13ee 0x1202015c0710b46 0x2f943258beb1c26) (w 0x168c1f9840d0816 0x3845a3873f00e2 0x9dc01581e905ba 0x8f64ee87e282c3)) (q (w 0x8f412684a30ca5 0x2e9c64588b308a2 0x2344259869d17d6 0xb7427a80e102c2) (w 0x7a41c7873f168e 0x1c01880550056 0xae13b808b000a 0x4740c98d890bd5))) (q (q (w 0x2e4c673411f823e 0x47c23b847908e2 0xb6413b803b0116 0x22e40158c8101f2) (w 0x12cc05a411f8056 0x103412589d10abe 0xa4273808b161e 0x6644fe8c85052a)) (q (w 0x44413b80711906 0xac34a811f0056 0x58622e8a10816b 0x1b4c4a68c0d128a) (w 0x74c27984f903a2 0x47c0158111016a 0x2d61e389ea8057 0x2d2088c3b5165d))))) (q (q (q (q (w 0x11241c040b5879a 0x2bbc08e8c8d0bd6 0x2c14981ff1172 0x7a4017802301f2) (w 0x3424014803703c6 0x1ecc6a587b88053 0x2e42de40378ed2 0x145439f411d8056)) (q (w 0x15c43b9876f023f 0x25c436c423d8ad6 0x107404583f08497 0x11f41bd83bb14ca) (w 0x146c1c780050052 0x572126c11f0e7e 0xa6406e892d124e 0x2f5401885a305b6))) (q (q (w 0x5cc05a846d0056 0x47c038871b034e 0x179468d8007000a 0x26544f583cb1a22) (w 0x7a45d3824d0cc6 0x2c39f84f5071e 0x9344ca88d1005a 0x2e9c39f84f50016)) (q (w 0x84205ac38f03d2 0xfac1f9864b08ba 0x2c5423e837b0776 0x7a45d384b30a36) (w 0x2d4619838f000a 0x27a43dc40dd8e7e 0x3743b487b316b2 0x1541bd83bb07d6)))) (q (q (q (w 0x2c54619864b08fa 0x1cfc28d80b50966 0x1c08f80310056 0xe3c0f48ba7000a) (w 0x37604d824a816b 0x1cf40f4810b05ad 0x32a435a40b5816a 0x42e05c805505c2)) (q (w 0x15408582e10bf9 0x2e403885a30816 0x47c01580b50986 0x15417080dc8217) (w 0x42c0f4c02900b6 0x130c05c80710b46 0x42e08f802b016a 0x2e405a84c303d1))) (q (q (w 0x1c42d1811f0056 0x111468d81a6823f 0x198c52384cf1572 0x12cc5208d110702) (w 0x2d4274810b023e 0x1cfc39e851b09ea 0x2d6038800b071e 0x133c0cb83c70961)) (q (w 0x2bf409c83e909aa 0x2f242cf88b519e2 0x346c23b88b91462 0x2d4005800701f2) (w 0x22d4440410b8966 0x12cc6c0411f800e 0xb6a0f4c00b0272 0x47c0f4802d005e)))))) (q (q (q (q (q (w 0x17da017c5b709f2 0x1a4c1eb411f88a6 0x12cc05a84731456 0x2c09c802f000a) (w 0x2ac428f811e8423 0x13542678173034e 0x7a404582110bce 0x2d4038800b0272)) (q (w 0xbc08580b90966 0xbe45c802f1086 0x1b4c4a281610f8d 0x15412486de823f) (w 0x1c018812f12e2 0x66c0784161800a 0x69e0b585991816 0x7a636f8c0f12e1))) (q (q (w 0x69a0b0c10b02c1 0x12cc0058161197a 0xbc02a810b023e 0x5cc32d888282c3) (w 0x2c017811f02c2 0xac08584b300e2 0x42e01688f6805f 0x92408fca510dbd)) (q (w 0x2d4229811d047a 0xac00280070062 0xbc014864b00aa 0x46421f80a48053) (w 0x8ec054881d01b2 0x11ea017cb1b00ea 0x2c1401c80d9071a 0xbc00481e3007a)))) (q (q (q (w 0xec476830f0286 0x2c0b986030116 0x192c07c802900e2 0xbe01580b88013) (w 0x13e4645894d0ac5 0x31c4b3403d89e6 0x30615080c0816b 0x1b7208cc00d11f5)) (q (w 0x47631087b701d6 0xeca0a1c5f90dbd 0x204c08e8b9b1532 0x19946808e090286) (w 0x14f4422805500b6 0x38407b831b15d6 0x259c590895515c6 0x12cc03885a30232))) (q (q (w 0x304150834710ee 0x2d605a85f3126e 0x24dc05a813312cd 0xbe05c8c8b005e) (w 0x1e0a05ac6310fc1 0xa1c15541198dea 0x23b40b984d4823b 0x3dc4f6413380e2)) (q (w 0x4da0b0c0711106 0x44c08e80cf117a 0x10ac65c80b10842 0x1904237847707aa) (w 0x3dc20581730266 0x23b400a8cdf004a 0x1c40c688830232 0x546a1816100be))))) (q (q (q (q (w 0x63447681191106 0x5e4341411380e2 0x1aa099c63d023b 0x266c1db806f00d2) (w 0x9405740698112 0x102c005808b0076 0x2b40378bca80d7 0x4cc0088089004a)) (q (w 0x5cc205811300d6 0x4640c6888311da 0x474388406f80e2 0x4762e286688227) (w 0x4ce1d682070a51 0x1bfa09bc40d0215 0x15ac372411d823a 0x134208ec11d02c3))) (q (q (w 0x6a0d3c4d31a6e 0x2dc16387530e9a 0x5ac13682ad0366 0x305c1a4830105fe) (w 0x2de31983210c0a 0x78e6368c6916e1 0x1c42108cd150a15 0x8f642b86811a96)) (q (w 0x92e19a83370025 0x34a2126c97b0f5d 0x117425742518532 0x9de19087ec84db) (w 0x15542808be10a95 0x183c5ad88990d1e 0x102452384d3109a 0x1f544408bbb0966)))) (q (q (q (w 0x2ebc03f89a31232 0x12cc204884d09a6 0x1d7412f87a10f8e 0x394680427d877e) (w 0xd5460a8b6a851b 0x5dc67d419f833e 0xa540cf86b6852b 0x26c437e419f8e86)) (q (w 0x49c37e419f833e 0x5420cfc19f1362 0xa563a181518096 0x16943a181510fc5) (w 0x31e437e41518fc6 0x9fc038875d1406 0x5cc14642998db6 0x1adc36d80710eba))) (q (q (w 0x1d0c0cf81510532 0x1d7214eca930533 0x1ed436d80711386 0x67e0cf829d0dfa) (w 0x2ebc13e8acf14f5 0x102426984d5057a 0x1d0c3d087c70966 0x54414c8aa500e2)) (q (w 0x2ac3da4151833e 0x20c2da40ab9aca 0x1adc038875d025e 0x67e3a181510eea) (w 0x267c02f8d07175d 0x69420584b31a46 0x5443ba87c7033e 0x1d7402f89b6833f)))))))) (q (q (q (q (q (q (w 0x1b6a02fc12f00e2 0x12c02f802301d6 0x1dd40cf87b50156 0x168c11f404b82a2) (w 0x1e2c0c78b7880bf 0x12d45f788af0096 0x12c02f40ab8db6 0x67e207884c82a3)) (q (w 0x2b3c3f582490ee9 0x1ed40bf87430966 0x12c3c586db0156 0x15bc47f805e8157) (w 0x12c3a180ab0fba 0x161c1e984b080bf 0x2db40d08d43148e 0x9943f186b70836))) (q (q (w 0x1e843e3825f04ce 0x17c025878b0e86 0x348c01282bc8157 0x12cc0d0823f9a86) (w 0x62c567877484cb 0x2ac025878b0b46 0x2db437e856f0fba 0x1f8c13286b70966)) (q (w 0x1e8402f87430ad6 0x322c0a840ab8f8e 0xa52055c0ab02a3 0x1c5213ec04b0b46) (w 0x118c025878b052e 0x34fa025c0ab0f6a 0x15c43ea82830a2a 0x8c3a1856f0fba)))) (q (q (q (w 0x1f1c3d0805f0156 0x1fa402587ea80bf 0x54413e87e300be 0x12cc0d181a68097) (w 0x12cc5d784d480bf 0x54620488ea8157 0x1cc213ec1a31795 0x172422c429580e2)) (q (w 0x15ac14a429788d2 0x1b7431686de8533 0xaae19088d4853b 0x12a15cc4a113a9) (w 0x125c43842bd974e 0x61c36742c7892a 0x7fc03b898a8617 0x18c436f41ff8802))) (q (q (w 0x1b642b586c2861f 0x12a1c2cac10633 0x2694025438d91b6 0x288c5788978875b) (w 0xefe5b3804a876f 0x1d6a187c30f0d9d 0x28121e0c6d901d2 0x11dc42643c78b16)) (q (w 0x2d43d881070797 0x1f440ee8b8c87ab 0x13a41ea8c9b0dae 0x1874007858b051e) (w 0x1ec42d180710eb2 0x33721eac7db016a 0x1dc41ea85230c5a 0x2a945dd8ca287ab))))) (q (q (q (q (w 0x18b43ef8107109e 0x168c3ed83d50fc2 0x1f821eac0b50f62 0x33721eac3d50c5e) (w 0xf5410a87690c62 0x1ea431687a487af 0x74c0e6836c87d3 0x11fc1d482d28803)) (q (w 0x10fc2d1832b13e2 0x213c1b6440f8992 0x168c6598aa5081e 0x2c3407489dc881f) (w 0x1c4007884f17fa 0x162c5dc44598b46 0x107c47985ac88bf 0x1f4c22f804b115a))) (q (q (w 0x1c43ad861d0d26 0x220222fc62f0b46 0xa9c22f446f9782 0x18bc3cf83c108de) (w 0x10fc260807108ba 0x103c23984770992 0x10e2153c5a306aa 0x1aec3ec808303ba)) (q (w 0x11bc2d180710ec2 0x81413c82a70f52 0x97c22c84cb03fa 0x168c22e835912b2) (w 0x168c5dd840f08ee 0x103e5dd85a2854f 0x2654655862f0f51 0x11cc25984d307fa)))) (q (q (q (w 0xff626581cd08da 0x103c1fe84b314a9 0xdb2153c959054e 0x25641538cb304f6) (w 0xa9e2d1840f06b2 0xcb426543fd909a 0x13442078255128e 0x95665985a300e2)) (q (w 0x103e35d862f0d69 0x76c148828b042d 0x187416782cd03b2 0x1d84317875a83b3) (w 0x952145c5a300e2 0x32cc10585a3140a 0x251c4ac84ca84ab 0xff465982551616))) (q (q (w 0x85a12ac5a3054e 0xb8c175829103be 0x187407482cf05a2 0x77410a87650ed6) (w 0x77c1e586c683bf 0x8543b78435001e 0x162c2748c9b09fe 0x10d43178773001e)) (q (w 0x1c412a8cb519ba 0x77e1ea82150b46 0x85e65b86310e55 0x168c552884f1776) (w 0x77e0ef83d70282 0x9563d4862f0f3d 0x18bc36c8673108d 0xa9e305804a8523)))))) (q (q (q (q (w 0xa2c148828d0dbd 0x6940d18173081e 0x77c148c5a30282 0xf5c0d2873685c7) (w 0x5cc1ea82150b46 0x18c43ec42eb83be 0x18c43c843cb8f5e 0x1eaa1ebc1070f4e)) (q (w 0x12a1fec7cd0c62 0xab43264439926e 0xb440fd83970d12 0x1f640ee894309b6) (w 0x12c27481d91936 0x6cc038861f0c3a 0x17642ba83d5041e 0xb8c0ef810707fa))) (q (q (w 0x68c14e41d98b46 0x34020fdc5a31116 0x25fa107c1df02e6 0x326c10b84e90b36) (w 0x222c0388b2d1886 0x1aaa156c5a316c6 0x76413f83978c62 0x168c1958b3f06a6)) (q (w 0x7660ef82e307ae 0x76410b827b17f1 0x168c5b182ad0d26 0xb8c175820f1116) (w 0xab61cb86ba83b3 0x7640d281070831 0xb8c0ef85a3041e 0x1d7c316876083b3)))) (q (w 0x168c0388107041f 0x1d44318876085d7 0x168c03882eb072f 0xbac07a81d885d7) (w 0x1ec20ecc1df05c6 0x1c41cb40b5816a 0xb8e07a81df8b46 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282283578365168736354357862414),(1,14499438098204019736582),(4,123157584338977),(7,1121528813466951794),(9,1026919682631073939),(11,657604719695413264),(13,145657469730896578290034604044681839067154),(14,864759855918301216),(16,21269879245223013181600171728495181838),(17,15034212505),(18,8412728714192221315217),(20,16711606407),(21,12550856839),(23,1499259),(24,100615112966208),(27,72543814155945083973001248),(30,15369429115),(33,4401807832231444413006250855481484),(37,1982578),(39,15052993577442018426946),(41,20272877118744098060168285864786772008),(42,46),(44,66497856892333821558685842),(45,123158188458017),(47,8412728728487013654681),(48,126456051982451),(49,75264524556531677361873069),(50,126451823632416),(52,999913480244043915),(53,8412728695498912964743),(55,122058072883233),(56,1581239),(57,1013424828008890384),(60,8892389092256384262289),(61,15436529783),(64,74962034905765480810938520),(70,6752057803121543610394),(77,131953878499355),(80,7969754632302258978961),(82,66498631664601462463430801),(85,8412728729037708722318),(90,128657893892202),(91,450647957179637375412354629649),(92,1523835),(93,8154433764212744593544),(94,8117414157133615882380),(95,576527830231138359),(96,1126033512673534135),(101,136904701403248),(102,14161469587),(105,73449143448125039587704966),(106,8117409665079062012051),(109,837755299107913761),(110,1080966175351767072),(111,102266796204086),(117,70376663818265),(119,531457195314036755),(120,616563056637872149712663191697),(126,12215058583),(127,8965964399369407094918),(131,1121528813467213953),(132,9187573055923462873261),(133,122059750563975),(134,9150436343705391923329),(135,537328847096122237376208683148),(136,9224430507025780654218),(137,7084252366119948566561),(138,100063879888922),(140,125906967560225),(142,9150287690829002579996),(143,83571205693472),(148,1116978478152376347),(153,136355549880457),(154,545000430795939865),(155,1085489566121599111),(156,1026944424327389378),(159,1121528813870096557),(160,16107962497),(161,10201554968),(162,1826969),(163,100065692762255),(164,14899765390),(165,869297542688546844),(167,66801121247810366739685512),(168,8892357587953001955470),(169,9224430507025579278504),(170,123709823844512),(172,1008912431550955553),(176,85769491177500),(180,8633941019887026044975),(197,4722659249284238778385),(198,105563586428961),(200,136354476007629),(202,8265145753304180457519),(204,136901748514982),(207,72846082666528056580374688),(211,68917073752787108832215193),(213,8892371075658583056529),(214,136904835407983),(215,37222846517228019213326997614924824720),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(236,128651517878315),(239,15033442358),(240,14899765392),(241,75264524642111064458494120),(243,75264044999724857205956753),(244,102264782946336),(245,100066833784966),(246,126456052383911),(247,126455112851590),(248,126456052375686),(249,9187505493130475708561),(250,1085496718383653069),(251,4353927053985890902057),(253,136350247428120),(255,67102946874344402356150414),(263,136351656714294),(264,1044962122311057585),(267,1008905284121591937),(268,262473513392659557448776220682),(269,1080987066072694873),(271,15704481907),(273,102266125508746),(274,128654404575370),(275,128655344099466),(276,1121529913046130869),(277,56826413324833400894414988),(278,1121528813870252205),(280,4722915975355666006042),(284,8486502173637977514081),(286,594269252683394874094970593312),(287,596756016009306065314277171345),(288,544755278406032920444406988938),(291,9187482954240879911051),(292,562985691509022752),(293,8412584596254762442899),(294,1035951069798907993),(296,9224466535821323182226),(298,16107724929),(306,8892357587951122849937),(308,62125561430033),(310,977343248056188945),(311,869298093518168209),(315,1116958682648125499),(318,564568668182777957857818583193),(321,75264524660125465786818754),(322,56523075042764573104979992),(325,16107184182),(326,247723820176318481),(328,131952200917039),(329,1035949974045917351),(330,12281446446),(331,66525151305750),(332,100612898152512),(333,136904768757913),(334,136349643448344),(335,8301958157414907936913),(339,16845856882),(340,9224466536920633409704),(341,37783433350432045056516122),(342,123154967044112),(343,1080969472007086127),(344,72846488431799445993488416),(345,72544183262012827329364015),(346,1427417854162581457445396562946634865632149570),(347,73449401725068868234485894),(348,563017028597145629),(349,616566986015765835073474797762),(350,1058472919313989746),(355,14315123814493904764994),(361,1085496168627806416),(362,7158178974346951868550),(367,2596420806301637351269001584705553),(368,576527830432489519),(369,15033442327),(370,819708464401399840),(382,1121520013012050065),(387,68916999808162835058630795),(388,1080970024649490576),(389,1008889883777048600),(390,1121528811387101353),(391,123155503915032),(392,1035949974046195912),(396,131951596789784),(398,1012665177679282912195445588002),(401,563016481592795165),(402,9187564045425673273497),(403,508960090113048608),(412,481920898216353809),(413,4612235521361185693788),(414,4612235521360111829052),(416,463901001343385614),(417,35738154827808),(418,14563565590),(419,1917051),(421,67078330392679),(423,1053928081825652768),(438,1116991675178483841),(439,8590876782),(442,75264598474127207284113590),(444,1117015865373171770),(446,62126769537056),(447,10201784459),(450,58337607492837085465665560),(451,1121528813870227632),(452,1468229558448218118),(454,1089904099132366874),(456,68727462952989),(461,1058472371168616587),(464,8486398574354947539078),(466,1116976278525599832),(470,15772401778),(472,7181320203),(473,16107135088),(475,7121163874714130718744),(477,128656552321162),(478,9187437903399454187670),(479,9223935049486869954619),(480,1080963976328511511),(481,302093037066712476841127903264),(483,9187473962985214705779),(485,126458870636646),(487,72846414748464225292026033),(492,1080990369439408224),(493,1116976278525190177),(498,6862891436130552897568),(499,64878770135065),(500,16644595841),(508,68727597703248),(509,576529478290202656),(512,136354811183233),(513,132506252296390),(514,136905372827849),(515,74960116241692341310070841),(519,131951060066320),(520,8412728724089973784721),(521,9187564032778806075537),(522,102265050628118),(523,564568668108990981562980106393),(524,136349106577424),(529,7969952794534623781000),(530,7718092819),(531,1040455771018895529),(533,16242082003),(534,14228807826),(535,16242073746),(537,1765467133854670854),(538,136351925149754),(540,14899699826),(550,131951865372700),(551,123157785567328),(552,549504033309073455),(553,126456320417824),(565,106115422920880),(578,68725986557977),(579,123155772538913),(583,316950433490425819909700681754),(589,9150422813657874776121),(594,8265145753853265944609),(595,5050916747325275241643025536123037),(597,864793387331747862),(598,15034196124),(604,1117015865776078881),(610,9150449853955188408377),(611,1035930181091385402),(613,1080962878159519873),(614,8264573726324194410528),(622,75566756115026372086595757),(623,194621209362531),(624,194621209395299),(626,136904768463029),(627,16242229475),(628,16242262243),(642,102265050898493),(644,601709891712718831633801912454),(649,644071375254183978),(658,1008908577555087385),(659,1117020816129196200),(663,316950433342874389717214527570),(664,3691249678),(665,8375371309099063795754),(666,1085491220153983115),(667,7489927593560938135594),(671,75264524660127115457077442),(676,1080990367291924544),(682,72846340947973834647601346),(683,837753100084912186),(686,3948067134974747607087),(688,564567458592812481988309205140),(690,131957301805228),(697,616563056637872153013479776401),(699,1126036812349587637),(700,9187491964187100848161),(703,1085497816351514784),(708,136905372278929),(713,1080992565912526906),(714,549504033443430435),(716,12483526683),(721,1572993),(729,12027808616895656640584),(733,107215269888033),(735,136355885498580),(736,134706416484532),(737,9224489063168194543794),(739,864791193677381665),(750,1080949679992610849),(752,16241311845),(753,85772108308513),(758,545000432608100374),(760,909415),(766,1080969473349779489),(767,63779392413751),(776,72846082666519258004062241),(778,7718273083),(780,73450914551760238665105602),(794,616563056637872157961282125981),(795,9150449805020075917344),(796,1058470170803527819),(797,1008928924963889216),(800,8412728726838417309849),(801,14351864145614343323654),(802,14315123789751604543522),(803,85771571437601),(804,15089733908562725388294),(805,123157584478241),(807,1044962122311057576),(808,3187015),(810,67075712827451),(811,119309226336310),(812,1053965470590263392),(814,66526963695648),(815,75264524628593670654361794),(816,1035908187906162790),(817,9187505493132019597506),(819,1085495066498539680),(821,15052993570294320398402),(822,3959603214),(824,252561531298705554139634548742),(826,16242229367),(827,74962366992179406532853894),(828,13087285345),(829,32039338462675541940101126),(830,32437740740630),(831,8264983604474263158880),(832,1080944184179867760),(833,702641815480746012),(837,70376462573615),(839,1026942225639629000),(840,1053922586415644778),(841,15705358563),(845,616563056342643179739413627014),(847,1094503917571096749),(864,684627416971264024),(880,58337017233056073467568161),(881,74961702850853658038632600),(889,1053925883809448025),(897,1085473624679514269),(898,1121528814205984976),(900,819735405792378934),(902,837749804301860922),(904,864771402066083904),(906,68725987016736),(908,1008886590141939808),(912,64876689539127),(915,3959873568),(917,98967590600828),(918,100063008055350),(922,4353949547791886106646),(924,864774701003046945),(926,127008761110663),(971,7718273050),(1016,13624041564),(1017,131956831281254),(1018,1026942225639678146),(1020,16108011631),(1021,495422350444281873),(1022,4722659247634904252433),(1023,3959685142),(1025,9150422796067836272662),(1027,1058467971981254798),(1028,67404514327510250640834585),(1029,123157785346075),(1030,1094503917638443206),(1031,126456320278555),(1035,137454793089219),(1036,123155504037921),(1038,1026937277300359313),(1039,463901001410535466),(1041,7718240311),(1043,128649974784093),(1045,100617260548135),(1047,131957100691567),(1048,16644882551),(1049,3959685134),(1052,16644489335),(1053,481917598943272974),(1054,1121529914053157045),(1055,8965991420966902775942),(1056,1013431975237787790),(1059,30238717452302),(1060,1008908577555087382),(1061,132506990739681),(1062,132506252411040),(1063,132504104542368),(1064,8892344075503443116185),(1067,80273610948732),(1070,16644014199),(1071,576529479699882031),(1072,105565331054656),(1073,12214829175),(1074,1117015865104736310),(1076,1121529912374952103),(1077,9150593972441799458873),(1078,136354475204704),(1080,14315123807345938333762),(1081,136351925067834),(1082,1013429225385042039),(1085,1117025761380720704),(1086,133053792837696),(1088,2048225),(1089,105563586494497),(1092,123709084893296),(1093,16644833409),(1095,1094498969231777973),(1096,121508719665298),(1097,1099011913835569335),(1099,126457260597382),(1100,68917073707744515891708064),(1102,15704998011),(1103,3691249693),(1104,8389279773),(1105,16644874359),(1109,8634112177563386011744),(1116,2040037),(1117,102816619348115),(1118,102816619372691),(1119,132505715417264),(1121,16108044399),(1122,136904701657289),(1123,1053965465556877359),(1124,128657893744736),(1126,1126029113016426669),(1127,123155772473377),(1129,83571206004825),(1130,4501487472134567878682),(1131,111608618442844),(1132,8412728714190879137937),(1134,6510010397),(1135,909419),(1136,122059079401553),(1137,130307833036972),(1140,2028448957264014187361745592467462),(1142,123158188490785),(1143,9187564043773922377900),(1146,563012083009724476),(1150,9150449851751669178432),(1152,69823804902845401987997718),(1153,131951865561200),(1154,1116976274834137143),(1155,7121280980950168445073),(1157,136905507012789),(1158,576496490122706969),(1159,576527280541982745),(1160,1085492868750647490),(1163,9224430509226213490827),(1165,1062978719642509451),(1166,4722659249284775673885),(1167,531455546046693401),(1168,545000429789265945),(1170,1085497268072161425),(1172,1121528813870391469),(1173,132506252443864),(1176,7084252354570109820987),(1179,16309272763),(1180,8412692695292619317442),(1181,37783433413511580656353362),(1183,7084387452663326171179),(1187,1121515067424448672),(1190,1099011914909311159),(1191,2028404386284037923462673126735878),(1193,4564091871487261640088991546081414),(1194,1094477526070542490),(1195,1116976278794035222),(1197,7919394838),(1198,123153624801369),(1201,1116992773347287094),(1202,999907979330437259),(1203,133603213631638),(1204,1126033512673812693),(1205,616566986052672832370105811138),(1206,100065222246415),(1208,2147696665),(1209,1094498968359362743),(1210,100617461899411),(1211,9224425982534224330924),(1214,63228093095962),(1215,1121529911972421813),(1217,121504223092765),(1220,1085497268139204777),(1222,1121528813870252208),(1227,68725986902042),(1229,122059750596747),(1230,837722862910914592),(1231,123709823656081),(1232,137455598461123),(1236,6509797398),(1237,5050924179499351243925618344910886),(1238,64877092192311),(1239,136905574113449),(1240,106115422724249),(1241,563017030140837962),(1243,3691249690),(1245,1085494518957400233),(1248,106114214789265),(1250,126455716831366),(1251,65288709594692868663034001),(1253,1067475171437813958),(1254,70377133752430),(1255,1058472371169132749),(1257,126456052375695),(1260,3758546982),(1261,14564352146),(1262,7718240278),(1264,8855274888140710928435),(1265,6174687291),(1266,136905439895721),(1272,123708011675801),(1275,1080990362997047414),(1276,1126032413766205645),(1277,864793391291850816),(1279,68917073752772812697968785),(1280,8485961676806473244704),(1282,9187568541327712329888),(1283,20273039378020927273554197639621591080),(1284,111608819621914),(1286,576496490458243089),(1287,132504104468625),(1288,7718240281),(1289,128656552321165),(1290,111608618442778),(1291,563017031348920346),(1292,136905372786883),(1293,136904701575337),(1294,1121523315976364201),(1295,9224493566767821938869),(1296,8855491099955487432747),(1297,106114214764689),(1299,119305669599254),(1302,1080992019110232231),(1305,9224493566766748197045),(1306,16712106073),(1307,35737282199569),(1308,1116994970155483158),(1310,68727396483169),(1312,1058467972183072966),(1313,136905573965977),(1314,1053968769125048378),(1315,1013431976244936864),(1316,128657893843040),(1317,5906153527),(1319,70376932360247),(1323,75264044999739702894657693),(1324,107212048482320),(1327,8855446014478036377647),(1328,1126033512673747122),(1329,116009685147786),(1330,1053964372555694278),(1331,100062068449334),(1333,1085496168627699916),(1336,9187573055923462799573),(1338,8892344075504718160017),(1342,105561304514670),(1343,4362289177),(1344,900811744359817350),(1345,100617193595030),(1346,136349911801884),(1347,563016480384614425),(1350,136355548946544),(1351,102264245321750),(1352,1080970024716599440),(1355,563016481592844317),(1357,8855274904080005603375),(1359,131956295032943),(1362,1085473625619144864),(1364,1085496168627699915),(1367,576525631207882811),(1368,8412728729037172129949),(1370,1085496718383251629),(1371,136905372786904),(1372,564568668182813988854263464093),(1374,127005875314838),(1375,9039909001651069100186),(1377,1085495067505336465),(1383,15772401851),(1384,1818747),(1385,3691225105),(1386,127008761258150),(1388,1058449279075721355),(1389,100615717044371),(1390,11812470913),(1391,8855495625551522644155),(1392,1085496168560591049),(1393,1004405533187612826),(1394,10133700622),(1395,133603213631654),(1396,1058467972182581387),(1399,9187505488733100589209),(1400,106114483200145),(1401,136905372664009),(1402,9150679563924799938729),(1403,549472143847800861),(1405,132506990280849),(1406,9224493566767822184658),(1407,136903694917813),(1411,837769589873180694),(1412,102266795638811),(1413,136905506881717),(1414,810742502202212376),(1416,5050916748228279694518374927654944),(1426,1085497268072095913),(1427,68727262158908),(1428,7718240326),(1429,1035949974650224842),(1430,1085496168560468137),(1431,9224430507025579327626),(1432,1116992771736944750),(1433,999910181239398539),(1434,1013431976714305681),(1435,106115020095645),(1436,619028659481759492425294889094),(1438,4464404830053214715921),(1440,7121294492848293650486),(1442,132504104444049),(1443,1040432129505370247),(1444,68727597850734),(1446,16241868923),(1447,1126033510593151158),(1448,563012080190840849),(1449,1040455772025569414),(1451,1085490669525139472),(1455,1053944574499880982),(1456,1876088),(1457,132504104689837),(1458,8892272001415120257192),(1460,136349106495504),(1462,72846193360510994301034649),(1463,8486511180284925698087),(1465,8412728729037776109725),(1466,564568668182836511250043895965),(1469,128655075237994),(1470,128108541304966),(1472,1121528814205796553),(1475,14563295287),(1477,123158188392481),(1478,531454995955236889),(1481,1008928926641848520),(1483,576527830432440367),(1484,837768498281513018),(1487,864790096045736000),(1489,999920627271442630),(1492,1094503917638443174),(1493,14832787602),(1495,8412715218239430983822),(1501,106115422920864),(1503,8264789916148738416672),(1505,1062978720112394410),(1506,1121530463741853863),(1511,549504033108009025),(1514,12483518599),(1515,851247403742085146),(1518,136904701649097),(1519,4612194984015730008111),(1520,72846525446946367144100034),(1524,123155503849561),(1525,136354475475033),(1526,1053965468308422745),(1530,1121530463943221474),(1533,127558382452825),(1535,5792966772361025167496),(1538,7121262966551994310710),(1540,576496490391207965),(1541,837748698682490902),(1543,12483264539),(1544,123159866613912),(1545,106115020071065),(1546,106114214731921),(1547,562985691509030944),(1550,68727396507755),(1552,4612235521359776063548),(1555,869294794446397585),(1556,596756016009306079610210091161),(1558,806211407468380186),(1559,56825306493165181198278796),(1560,16175112368),(1562,14899871939),(1563,105565599522880),(1564,8191291195523047505946),(1565,1035951069798907937),(1566,9224435015574619635884),(1567,8966180598543021457585),(1568,1035933474257379361),(1569,136905574195431),(1570,67077927419930),(1571,1121523862846480534),(1575,1085482419967197336),(1576,7084207325725359611937),(1580,864793391291703329),(1583,1085496717711909003),(1584,8389550109),(1586,16175112400),(1587,136355684073591),(1588,124806650757288),(1589,8412557571359201657000),(1590,1026919682631073959),(1593,517946396499173401),(1595,131957167513787),(1601,133603213631623),(1602,8412557571358731853959),(1604,66528171204630),(1605,1982587),(1611,136905439903924),(1612,644073574545883183),(1613,9187564044875917443254),(1614,8302034751046783672473),(1615,123708011577497),(1617,1053941280395296874),(1618,1080963973643501594),(1619,128658296397871),(1622,495422350444249105),(1625,16644964481),(1627,1008905284121591904),(1628,1116998271174115361),(1630,102264782405655),(1631,12215058455),(1632,1053947873035296801),(1633,8486322008206566809616),(1634,1035926881885814886),(1636,4058747597217511890961),(1637,569508639837150428363871354927),(1638,1053965470992777249),(1639,1053921484755820559),(1642,53330273755153),(1644,4169446081556575019022),(1645,132506721845393),(1647,105563586265121),(1648,1226677109833320969141501487879933566155636742),(1649,8966176069101918019757),(1650,9187564044875917402320),(1653,107215268880409),(1654,9039909005499762663605),(1657,15033393248),(1661,25840670949393),(1663,1035951071812313184),(1664,25840670916625),(1666,32439284269081),(1667,9597050912),(1669,15034196169),(1670,9187573055923462799541),(1671,122059750948879),(1672,1040453573673099399),(1673,72846488431801645016768544),(1675,136905372663977),(1677,136905574064281),(1678,562985691509096480),(1679,1085497267669303441),(1680,67706967116343191293632608),(1681,123709554950289),(1683,564568668182813981154997411985),(1684,1126033512673460370),(1685,4612230989720387510304),(1687,616563056637872157411526582429),(1688,15504023734),(1689,8892168412026620747834),(1692,1008911882129981473),(1693,1022419930287661190),(1694,9002857884217955819673),(1695,9187523509178924023961),(1696,616566985757479887895810031776),(1697,68917073752787108832157841),(1698,32439284244505),(1701,4612194960923368480800),(1702,132506721984657),(1703,106115489857585),(1704,1008906376451637281),(1705,123708011577489),(1706,616563056637872157412197679264),(1709,14942159963120948363279),(1711,132506722246832),(1712,72846082666532452075839521),(1713,136355683680375),(1715,576525630872313915),(1716,8523404687681583890584),(1717,32437539315726),(1718,136904701452441),(1723,136347495702621),(1731,79171347521552),(1733,1067475719784079514),(1734,116006396297238),(1735,1080949679992610877),(1736,131951865233435),(1737,68727597703200),(1738,702640710398246928),(1740,75564948117910726198395034),(1751,100617259581466),(1753,119305401016352),(1755,14563565623),(1766,576514084791869472),(1770,1008908577555275808),(1771,864791188308713504),(1780,824227455245221917),(1790,53330676473882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577754 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106468080e5041d 0x1c40b9810703f6 0xbae1aa80e58b46 0x1fea1cbc62f0dbd) (w 0x154429943d58c3e 0x7ec48f820e87af 0x7ee2d180710c3a 0x83a1fec3530b45)) (q (w 0x85a107c5a300e2 0x9fc2c48afb0486 0x168c4458083055a 0x1da431887788487) (w 0x326c48584e888b3 0x1bc222fc0710a2a 0x207a236c7010c62 0x77c0ec83fd04be))) (q (q (w 0xf3c1eb858487fb 0x186c28a8c9b08be 0xf3e2d180710c3e 0xcd422c8af708d9) (w 0x168c18d861b0656 0x222c1e783cb07fa 0x9721ebc1d9016a 0x7741fe83d70486)) (q (w 0x222c0ef83cf0796 0x2d60ec861f016a 0x90e05a80e515b9 0x1f5a1e7ccbf1a01) (w 0x67a1ebc7d90c5a 0x35aa1fec4b30812 0x354c2d1445f8106 0x392121c0b50486)))) (q (q (q (w 0x10241f6446d834a 0x90c12f83d488df 0x13a464d8cc303b2 0x1c405a800f0b16) (w 0x95c2d1824304fe 0x764121825f0c3e 0x1f8431687de801f 0x2d413f82ea84af)) (q (w 0x90c13a827b021a 0x2eba175c00f0b46 0x102442684d31932 0x95c17584350966) (w 0x9d4072800f0802 0x2d4121825f04fe 0xd9c201400f8b46 0x117c37340b586ca))) (q (q (w 0x18bc3ed42438d42 0x270426542578fc2 0x168c0d2832d0656 0x3a41cb42eb8282) (w 0xa2c2d180710782 0xe5e041840e865b 0xf0620580ab133d 0x2b74148c00f0521)) (q (w 0x20ec03f83c087ab 0x168c30f87fb081e 0x3c12b814103b2 0x7661ea825f0522) (w 0x95e2d182eb06a9 0x103c1cb81770a61 0x7643bc825784ae 0xa44007828b0f9e))))) (q (q (q (q (w 0x76412b877285d7 0xa2c175862f0f86 0xa320ecc291001e 0x251c548425782fa) (w 0x95c36c82eb88ee 0xa2c65985a3011e 0x23e148800f0282 0x1f0c04781e7081d)) (q (w 0xa440a082551966 0x23e00781d9089a 0x288c1398b370995 0xbac36f41e78b46) (w 0x18bc0f3840f04ae 0xf540ec844d011e 0x5041458cb30b46 0x2e32007c291001e))) (q (q (w 0x2cbc007408f8c3a 0x7661b3801106d6 0x213c5528bbb03a9 0x7660ec82550b46) (w 0x1e6414781dd011d 0x18245a987670096 0x1d3c36681d90c1a 0x1c41b5800b06ca)) (q (w 0xaea047c00f0b46 0x168c03885151a62 0x319433141d9801e 0x3c204884d139e) (w 0x23e04781d90c52 0x289c2d18a0509a1 0x1824025808f065a 0x23e440800f0c52)))) (q (q (q (w 0x5cc03883cf0d2d 0x76604785a3034a 0x6940b98397108d 0x76404781070b46) (w 0x79e54d8cca83b3 0x23c08381d90515 0x9fc12b8418811f 0x41e1078cb30b46)) (q (w 0x97c12d807f02a1 0x12cc2d1861f06b2 0x5460478cb303a6 0x10620ecc46b0b45) (w 0x5440b981a5051a 0x23c2d1820f053a 0x15d4444858682a3 0x41c14e42558c5a))) (q (q (w 0x3942694107811e 0x41e083825481cb 0x3962ba888901c9 0x182449b84e31879) (w 0x168c13f8d1e84ab 0x15d444480aa84e7 0x11b42d1428b80fe 0x134c20d80e4851b)) (q (w 0x396259828d0516 0xa2e2d1857f09a5 0x5cc0fd82cb02dd 0xbb4259828b0523) (w 0x41c047829d041e 0xa2e0e9862d01ca 0x2f82148c291041d 0x18245d484e312d2)))))) (q (q (q (q (q (w 0x15ec2be819e8577 0x168c038864e8597 0x10d4195831285d7 0x83c2d18287051e) (w 0x83c30e80e9059a 0x12c047829d0627 0xb2c175853d0a72 0x39414582910576)) (q (w 0x12cc31682ed020e 0x3c0eb81d307d2 0x83c0ee83d7053a 0x1342072c08f02a2) (w 0x19f421a4107868a 0xd5437f832b0312 0x13245618419166e 0x626047829d0b46))) (q (q (w 0x41c0c4857f09a9 0x12cc2d183130592 0x3940a8820f053a 0x5cc4234107811e) (w 0x23c107829d020e 0xbac29d846e820f 0x3c259810700fe 0x54410781dd07ae)) (q (w 0x76421a4107811e 0xb2c0ce86ff1a8a 0x12cc2d181070afa 0x39414e820f07d2) (w 0xb2c1754107811e 0x12cc083853d051a 0x7741eb800f07d2 0x41e0478151041e)))) (q (q (q (w 0x10d416581731a09 0x41c30685390c9e 0xfa425985a300e2 0x7741eb829d001e) (w 0xeb40478151041e 0x19f2083c00f0966 0x6740fd86ff0592 0x62610785a302e6)) (q (w 0x2ac41a8858109a5 0x168c6a286ff066a 0x74c04783e90966 0x624047829d041e) (w 0x145c5678435051e 0x7741eb82550096 0x3c25981cf041e 0x41c0a8884b011e))) (q (q (w 0x3960478cb301ca 0x41e13a84090b0d 0x3941b6855b0b46 0x3960478cb3001e) (w 0x168c20d81a5033d 0xa7412b820e82a3 0x168c13d81510832 0x12cc1f48cb301ca)) (q (w 0x68c614408f811e 0x2a9408689f081cb 0xe32086c5a30346 0xd6418d8129187e) (w 0x10d410789f11826 0x32cc0d18b25021a 0xdb404785a3001e 0x41c65985a3164a))))) (q (q (q (q (w 0x1002083ccb30b46 0x15fc13e410d83a2 0x4a608685a30346 0x21320a8c27b193d) (w 0x43408385590c82 0x23c0d1800f07d2 0x254a083ccb30b46 0x68c08d8121004e)) (q (w 0xe0413984470b46 0x43409480e50c82 0x168c0d1885102a2 0x68c428852703ea) (w 0x544083800f07d2 0x12cc2d1808f1966 0x9c448811a81cb 0x28c1d38045000e))) (q (q (w 0x327426884d50176 0x68c4f883590966 0x168c04780e508ee 0x11657f865e804f) (w 0x286455b89390a19 0x77c0eb81dd0796 0x187c656408f804e 0x2ee33c87928147)) (q (w 0x2d8c02585ff08b1 0x1141c082170b6e 0x2ec0ef851f0a42 0x168c27c85af004e) (w 0x168c13a8ab4808b 0x11602285ee81cb 0x9fc156808f0145 0x179407288ef04be)))) (q (q (q (w 0x2ec00780450882 0x11627c80270b46 0x16e4047c3450095 0x2adc66483ca8147) (w 0x97c13f82ad03be 0x9c2d1861f06a6 0x9c15f82e30146 0xd4a051c027042e)) (q (w 0x17041e28609119a 0x168c0e7827500c6 0x14844c4406386f6 0x1142ac80630146) (w 0x9c2d180bb001e 0x26aa031c5e9008b 0x774007861f0c3a 0x77c0228c430796))) (q (q (w 0x23c0318511004e 0x2ec5c9896a811f 0x147c1bd855909ea 0x3e013800f00c6) (w 0x3c57780e9061d 0x9c05d81df011e 0x1142f5806309ea 0x3c0138140801f)) (q (w 0x2772007c0271116 0x3c02a4027997e 0x189a022cb31001f 0x162c43e4063801e) (w 0x172417e8cb8811f 0x23b4441818d02e6 0x2ee2b580548147 0x63408c877d04c9))))))) (q (q (q (q (q (q (w 0x189a072c8ed1106 0x3943c480bb0146 0x28e007878f0bf6 0x5cc4768d230319) (w 0x220c0bc8a8508ee 0x34340f140e591da 0x172465c4107845a 0x1e142818198821b)) (q (w 0x21842e9829b0182 0x28c3b1860b021a 0x396476888301ca 0x189a086c1330241) (w 0x189a094c7890176 0x17e40bc85dd02c2 0x337c2fc8129001e 0x2732072c00f01ca))) (q (q (w 0x12cc4764129801e 0xf4c01285868267 0x4cc6a18d610c82 0x106c44181190b76) (w 0x4ce0c688ed01ca 0x1df40728173047d 0x23b4441818d0232 0x39647684b30266)) (q (w 0x1b2208cc00f091d 0x6041db41338616 0x12d40b985e31032 0x28e05187628283) (w 0x5460c1817f0d2d 0x24ea0b0c24900a9 0x3c05f41898842 0x67e0078aae817f)))) (q (q (q (w 0x76630484e30aed 0x12a0efc5b90095 0x16a402541f58b4e 0x83e2d5804a83f7) (w 0x12a10bc6090095 0x162c2df423f89c6 0x95e2c585c084ab 0x13a2139c83f0095)) (q (w 0x1674025428b8b16 0xa462cb804a851b 0x12fa14dc00f0699 0x3c25d429d801e) (w 0xaee00785de855b 0x10aa164c4290095 0x162c21742cb8b16 0xbae007861685c7))) (q (q (w 0x12f2187c00f0c25 0xa840254313801e 0xcae2db804a8543 0x12a152c2a50095) (w 0x3c1a442a38546 0xd26434804a865b 0x139a1a6c58b10f5 0x25cc025436d8b16)) (q (w 0xe5e0078a4e871b 0x12a1d3ca330095 0x203402543b794e2 0xf16007890e8783) (w 0xad21e5ca610095 0x2c2c02542b5801e 0xf565fa804a879f 0x12a0c5c00f0315))))) (q (q (q (q (w 0x3c6b343d78b86 0x1006641804a87d3 0x12a207c94d0095 0x2bd4025441995ce) (w 0x10ae4d0804a8853 0x12a217c58b13c9 0x25fc02544359126 0x1136671804a888f)) (q (w 0x12a22cca1f0095 0xdd4025445f9a52 0x11ae007868a86eb 0x1ff2236c00f1b99) (w 0x3c1184471801e 0x11ce0078a0c8463 0x19d2075c00f01d5 0x1a7c02544798b16))) (q (q (w 0x11fe2c58c6688f7 0x14ba240c58b1699 0x19dc025448f801e 0x12be2c58d628947) (w 0x12a15bc2b70095 0x3c01044b1969e 0xdbe007836e8043 0x12a25dc9550095)) (q (w 0x142402542a98552 0x12fe007890c897b 0x12a260c00f1811 0x3c48e44c3911e) (w 0x132e5d4804a8993 0x12a26dc00f1011 0x3c42f44e39216 0xfee00783fa89cf)))) (q (q (q (w 0x322a274c83d0095 0x162c64b44ef8b16 0x426084804a89ff 0x12a069c0d30095) (w 0x3fc025450192ce 0x8a6114804a81ff 0x2e5a281cafd0095 0x3c16f4509801e)) (q (w 0x946128804a85bf 0xb8228cc6190095 0x3c4fb42e1801e 0x146e2c585e0801f) (w 0x12a060c0c10095 0x3940254107820e 0x12e0ec804a81cb 0x18a0ecc0370efd))) (q (q (w 0x1734031451f8ba6 0x148e38a86de8a43 0x8a2293c4af00c5 0x56a114c4e90d26) (w 0x1d6a0adc0bd0276 0x2382294c7590ace 0x63c185452f80fe 0x14ce0bd86f8831f)) (q (w 0xc3a29cc8c300c5 0x195c5a4453b8aa2 0x150603080628a7b 0xdba193c3f7064d) (w 0x11dc01345438cae 0x1d8422e853d0ebe 0x1460288c448a7b 0x1d421aac3550e95)))))) (q (q (q (q (q (w 0x4a43b04545830a 0x350a2a3c8390cae 0x1b143a886a10966 0x1d540ba817b02ee) (w 0x12b625686e70e9e 0x1a822a5c87500c5 0x5cc25681771a46 0x195c2a5455f8dce)) (q (w 0x5d436285f90abe 0x5d63b084ad0dce 0x53e320814f09ad 0x35443a58c131809) (w 0x35443a544ad82ea 0x157e06b8c050a97 0x2bc03b814f0959 0x5cc3a787550152))) (q (q (w 0xd442a544ad82ea 0x5360ba8173029a 0x5cc6a883590e95 0x108c208409f813e) (w 0x1d541e8809f0c82 0x27e0ba81730e9e 0x152c1e8c3351809 0x1d5409087f5014a)) (q (w 0x157c0ba81730e9e 0x12b404f80a713fe 0x5d40b9874f0eaa 0xd4460a8b40813f) (w 0x27c04c8d510e96 0x1d3c0b9817513fe 0xa7c32040998eaa 0x2c41e88c2e814b)))) (q (q (q (w 0x92a053c17502e6 0x29c0498351182a 0x30c0528d510e96 0x5d43a787550e12) (w 0x45c01681210132 0x402049c09f02e6 0x45c0168093001a 0x3542049c09f02e6)) (q (w 0x1d54602874b13fe 0x53204fc1750e9e 0x1d540588077029e 0x2640ba81730e9e) (w 0x35c04f40998126 0x24e049809902ea 0x27fa04ccb410a95 0x27e3aa81750e9e))) (q (q (w 0x2ac403b809d082d 0x2640ba409d8082 0xfe04f8093007e 0x5cc04f8d5106a9) (w 0x17c3a8403f807e 0x1a843a78755030a 0x24e01f85c7007e 0x151204cc03f0b8d)) (q (w 0x107204fc173109a 0x1fd404f83cd1a16 0x2dcc35087550e9e 0xfc0ba874f0eaa) (w 0x12a413e409f8126 0x24c04c809f0a8a 0x1a840ba874f0eaa 0x1d2a01fc145007e))))) (q (q (q (q (w 0xfc362817f1aa6 0x26607885468127 0x24c602817f0e95 0x1a82049c03f0d8a) (w 0xfc362809302fa 0x24c0c087508127 0x1b12049c03f0d8a 0x5d201fc03f02fe)) (q (w 0xfc3a58173166e 0x1ec031403f8126 0x27e0cd8d268127 0x12cc04f819b0131) (w 0x1ffa04cc7550e9e 0x10e2052c03f197e 0x32fc052874913ba 0x552052c4b312c6))) (q (q (w 0x1cb42a040a796ea 0x292058c4ef0eae 0x135455c819717ba 0x2c429e874f0eaa) (w 0x2c22058c4090966 0x65c65f816b159e 0xfc3a78755014e 0x2c429484b30a7a)) (q (w 0x2d4435040b186de 0x34ba090c75b0132 0x536259819d0c6a 0x5343a581210ec1) (w 0x4863a4874f0eaa 0x1d620a7caf31571 0x4bc3b080b70506 0x10243a5814f0cc6)))) (q (q (q (w 0x1a8409084b3029a 0xfc3a787550132 0x11d455840998e92 0x2940cb81a7014e) (w 0x264259874f0eaa 0x2c415388808133 0x2e403140998132 0x2c62d782ba814b)) (q (w 0x5405bcc510f25 0x2fa090c00b0022 0x31043d7414f89de 0x5660ac8b8a82eb) (w 0x2de0058011016d 0x5438c817b0d05 0xa720bec00b0022 0x10842d9424b87e6))) (q (q (w 0xb2e21b82ca853f 0x1d421aac5b10789 0x16c42ff42e585ca 0xf3638a87e6878b) (w 0xf4628289310f1d 0x228a208c46b00a9 0x212c3e144179172 0x108e27b84f50ad2)) (q (w 0x160c618841b0501 0x13dc27a81d1039a 0x15ac01e80628837 0x105c02a841b0f86) (w 0x74c45c8406807b 0x1f3a203c1d1039a 0x101c4ec441b8bf2 0x7440e981cd173e)))))))) (q (q (q (q (q (q (q (w 0x29f2203c03d0eaa 0x1d5445c87cb0b96 0x1ef201ec03d0836 0x13d427984230a16) (w 0xf620381d7007a 0x30c2203c5c516c1 0x7440e6858316ca 0x1f0a211c4f709ea)) (q (w 0x12a603184230176 0x85c61e44ad8836 0x101c0e884f709e6 0x23d43d644ad895a) (w 0xc8421187c3007a 0x74c0e68b9f0e56 0x12b43df876d03a2 0x13cc203840e807b))) (q (q (w 0x1d5201ec03d09f2 0x15201ec03d0bae 0xf4254440785c2 0x15c4662403d8836) (w 0x13cc0e980550c9e 0x1c427a81d1039a 0x106c031403d807a 0xd5a01ec417007a)) (q (w 0x5407d41cd865e 0x314438c41d18016 0xd5e5c5808903a7 0x133a20bc2e30871) (w 0x302c5f584b30816 0x20c420dc05508ae 0x38407d80290056 0x31c5d589db083e)))) (q (q (q (w 0x103c3ff8b988847 0x70c0df81c5038e 0xb8c21d842301f2 0x31c1b480e1085a) (w 0x276c5d5841a8387 0x6fc0158029083e 0xac07c8a390a1e 0x70c28781bf0052)) (q (w 0x70e53180c701c2 0x54425989db013d 0x31c1b4805b1106 0x236400b41c5807a) (w 0x71407c81130e32 0xc40e181870306 0xf403880c706d2 0x1b44b28156802f))) (q (q (w 0x5cc00283571716 0x55a07cc07101ca 0x3e202ec05d00ce 0x10f40a2817309a2) (w 0x276c5d5842d05c6 0x5c0a2837e80cf 0x1740c98c0a81f3 0x19c0708055082a)) (q (w 0x10b421e8bab06fe 0x31c00b80f9082e 0x1545998c0a80bb 0x38407c841700ba) (w 0x31c00b837f00ce 0x15446f8cce802f 0x19e2e7845a80bb 0x10e415388810045))))) (q (q (q (q (w 0x10ec2f58a3881f3 0x102c0d084d68387 0x17ac25c81c2838b 0x172407c843b00e2) (w 0xe0c4ed81c508b6 0x2eac171842d083e 0xdfe5b4845a8387 0xa543b180830cd9)) (q (w 0x1c420f837f0306 0x12cc68d8417151e 0x2a3a1bfc42d0876 0xdfc07c80711716) (w 0xe0c07082e30386 0x5c063803501f6 0x3e64ae87ec802f 0x1d8a0e1c6370efd))) (q (q (w 0x233a1bfc3d10a0a 0x2cf437542418482 0x25b402a86ff0d32 0x65c0b5816f024e) (w 0x3842f5815502e6 0x10ec1b4803d00be 0x31c4ed8bab085a 0x42a1e8c01701fa)) (q (w 0x3f41e8841d0046 0xdec1bb80170202 0x1e321e8c0c7085a 0x5cc120440f9006) (w 0x10f41bd813b1816 0x2eac4958055085a 0x24ac0118acf13b6 0x141e889db1756)))) (q (q (q (w 0x31c00b80fd0202 0x8c1f8413b81c2 0xb401a80050776 0x3f41e8892b0276) (w 0x2eac4ed80170202 0x4ee063842d06f6 0x1f5a09bc023026d 0x4b447442418bda)) (q (w 0x122c2488467093e 0x1eac3dc85f908ae 0xf463db87170f22 0x115a120c5690481) (w 0x3841208a3d01f2 0xfe43f3424180f6 0x3841e882410fca 0xeec15e85eb00f6))) (q (q (w 0x42c1f883f3075e 0xcc00c8005083e 0xdec171802d006a 0x4dc216843b0862) (w 0x4ec4ed8bab038a 0x5c063810101fa 0x2eac09d81c50046 0x5c06380fd13b6)) (q (w 0x660c086c6802f 0x1e32016c5090d65 0x83a019c6c9052e 0xab201ac2170d26) (w 0xf41c040c7904e 0x42e01e88988203 0x190209bc03d0271 0xf40094139807a)))))) (q (q (q (q (q (w 0x4ee01e87f48027 0x24420e2c03d15dd 0xf43474241807a 0xb8e01e8c6a852f) (w 0xdd21c0c03d1909 0xf452b4375807a 0xf4601e8d428777 0xc921fcc03d13fd)) (q (w 0xf41834325807a 0x105e01e8ab0860f 0x2db2154c03d0551 0xf4012441b807a) (w 0x107601e8560804b 0x7ca211c03d1039 0xf42b941f3807a 0x10ee01e8c6c8863))) (q (q (w 0x34fa245c03d0d35 0xf42aa44a9807a 0x134601e853e895b 0xa0a078c03d01e1) (w 0xf40554283807a 0x135e01e85188157 0x9920f1c03d03c5 0xf40d34265807a)) (q (w 0x1ae01e806a834f 0x350202fc03d00bd 0xf46aa44f3807a 0x41e01e810689eb) (w 0x9f2253c03d094d 0xf404e427d807a 0x27e01e809e813b 0x532053c03d014d)))) (q (q (q (w 0xe5c3a8403d807a 0xd601a81fa829b 0x24ea27bc0f512b5 0x13da27cc36106c6) (w 0x17d427c44f78bae 0xd841af865489f3 0x14142fd87a68a0b 0x13e627c87a68a0b)) (q (w 0x142e1b0835f1365 0x402058c5110161 0x40c36545198656 0x141628287648207) (w 0x142e3c8850b0f4d 0xbc3c889b30f4d 0xd841af84390966 0xd7e28284f70e9a))) (q (q (w 0x1dec19683290f4d 0xca627b874d00e2 0x19a282cad91671 0x19e1af836106ba) (w 0x142a27cc5c509f1 0x142e27b874d005e 0x11c4376809f0d4d 0x12cc3bd835b0652)) (q (w 0x1c422a845d0a16 0xd7c2e784f70e9a 0x1b2a04fc35d06c2 0x176c08287a31a36) (w 0x163c2d78455013e 0xd8c1ae85cf00ce 0xbc285835f06c2 0xd7a04fc4f70e9a))))) (q (q (q (q (w 0x346c081410589f2 0x163c03385af08aa 0x4143d187a70bea 0x142c1b0836306ba) (w 0xd7c39985cf013e 0x27e10b888080cf 0x6e2081c4b3099d 0x4161b983cb0546)) (q (w 0xa2a0dcc38b0201 0x13fa194c2a70c1a 0x34ec22f435b8a3a 0x100415082a70262) (w 0x8741c081ba8263 0xab442442218442 0x1f40e481ec86bb 0x18a411d84dc80fb))) (q (q (w 0xd8628e84ca86bf 0xd6413c84b31031 0x54439c427982e6 0xd8e259805a82a3) (w 0x33ac366427984f2 0x9e60a282788703 0x22fc186837308f9 0x79a238c27b1a2e)) (q (w 0x1c40d4832f0ffe 0xf7c01c41e78ff2 0xa940de854d0116 0x309c19f891b060a) (w 0x1c40e481cb1446 0x18a440b835306b2 0x22c65f81e68117 0x17a45e28035040e)))) (q (q (q (w 0xd6413c84370882 0x205c26b807106a6 0x304431481c90aca 0xd60a284b308e2) (w 0x79c511807d0085 0x7c44e98005197e 0x11f41d483ab0412 0x159440b84d7006a)) (q (w 0x9e40e486291822 0x514259847100e2 0x1ee2002c35306b2 0x17e40a1803581d6) (w 0x1ec03ec0630087 0x12cc23887f900e2 0x160028a1b028a 0xd8403d87f900f9))) (q (q (w 0x11c4038800503fa 0x1602a81450966 0x175c3a889a90dcd 0x288c65f88c300c6) (w 0x514259847100e2 0x1ea03ec005068e 0x17a4031832b1ad2 0xd644a38309040a)) (q (w 0x230c1a380710352 0x140a284b308e2 0x844049407d80fa 0x25dc10285e9051a) (w 0x230c03e832f06a6 0x11c403881c90c52 0x141a381450966 0x1a84136875a80fb))))))) (q (q (q (q (q (q (w 0x18c03d85d71436 0x1c402a88c30566 0x72c03e890708e2 0x12cc0a282790392) (w 0x1d42002c005068e 0x1f62eb88630e2a 0x36ca045c45d05c9 0x17c403141a984f2)) (q (w 0x1eca0e5c5d70f5e 0xe8c5c081e7880e 0x17a4471832b08fa 0x1e4c0e5851d09ae) (w 0x30440e485f90352 0x514259808b0bae 0x3ac36f41a984f2 0x22c2eb81a90f72))) (q (q (w 0x22e259814504f2 0x51436f84b30069 0x122a01ac7d90ba6 0x2af401482d7018a) (w 0x30443d4803503ca 0xd604581450966 0x22fc062c715006d 0x154195819508fa)) (q (w 0x2a0c16e82010bd2 0x9e415082a301f6 0x51401a845d000a 0x3ee04584b30052) (w 0xc6c5938a5f0685 0x16bc0ca80c5062a 0x17a402a88ef0186 0x8040fe81d10916)))) (q (q (q (w 0xa407d82d705b2 0x1413c81c90c52 0x3044045803508ba 0x65201ac1450966) (w 0x155a045c055018a 0x86c1338037182e 0xde02a81950116 0x1ee43ec85d3179d)) (q (w 0x1540d68195006e 0x17bc1a484190172 0x9e40e48a1b1a2e 0xd400284b3028a) (w 0x1b7c43180ea800b 0x51425980050f72 0x175c18c8a3c806f 0x1468b84850d8a))) (q (q (w 0xdc13c8145006a 0x175c68b81e68117 0xdc2fc808b0ea2 0xd62598035000a) (w 0xf5a01bc3831495 0xdd43ec408b847e 0x31646f85710fc2 0x7d207dc09f068d)) (q (w 0xd1c11f84cb0162 0xb34167828703ae 0x1412058c5f30b96 0x7c33841a98c1a) (w 0x116c230804d0256 0x173c4ee816f02d6 0xaa200fc0670842 0x18a415b83310666))))) (q (q (q (q (w 0xcec27882b4809b 0x41c10d855307ea 0x2fac1f98399006a 0xc4c22e8bed17d2) (w 0x17e431d818f055a 0x19c24c84b500e2 0x9342f88128820f 0x174c27e418f896a)) (q (w 0x72e0c286b4835b 0xd0c19681f9140d 0x79e1738c7283a3 0x105a0f8c09f1185) (w 0xecc03141f588ea 0x2b20fec5d703f3 0x102c01280af013a 0x2760fa81a6804b))) (q (q (w 0x1e220d3c1f103f9 0x10e404d807114fe 0x7d636c81a70eb6 0x2a0204ec09d014d) (w 0x45c16d83f908ea 0xa8c00a80070236 0x7d4003c0f701a2 0x3720d3c1a70eb6)) (q (w 0x10e40d3819702e6 0x13bc04640dd8966 0x2363b9809b01ba 0x23204ec1970139) (w 0x1c43c487730642 0x66c07887e4811b 0xb7c4ee86b508d2 0x2a7c03387c10e3e)))) (q (q (q (w 0x5407080f70db2 0x12cc02a80710f12 0x23445d80dd011a 0x541fc408d8fce) (w 0x2340bf86d90bfa 0x23625980710f12 0x10840468b870eb5 0x12cc05340dd81ba)) (q (w 0x37606e8015014f 0x152070c4b31669 0x1e240cd86b5146e 0x1d6c07a80dd033a) (w 0x36440b5408d811a 0xd1469140dd811a 0x3740b981770d6a 0x37607a808d0df6))) (q (q (w 0x23437d8c610fcd 0x69e0388ca4832f 0x1dcc0fac1610fcd 0x69c3c4843903fb) (w 0x12cc1e886b502ee 0x2346c886fb002a 0x4643ed4177832e 0x1e246c787e70c46)) (q (w 0x7e42498d91075a 0x466046819702ee 0x39408c83910fcd 0x4660cb808d0df6) (w 0x346c26a832b026d 0x1ad209bc1a308ee 0x1c43ad86fb15a6 0x1354205808d0232)))))) (q (q (q (q (q (w 0xfaa0d1c1190346 0x5c4525807f0706 0x117423a813b052e 0x1c43ad80f50346) (w 0x2346c880150232 0x240a08cc4b302ee 0xb62046c119011a 0xfea08cc0f70546)) (q (w 0x37f43c44177830e 0x19c32441a38eb6 0x7e60338870834f 0x190a102c0670cd5) (w 0x19c001420780ce 0x8260338ce08007 0x253a108c0671ab5 0x19c010426d80ce))) (q (q (w 0x6e033801a8043 0xb7a027c067009d 0x19c163427980ce 0x4c609884ba80cf) (w 0x1e2201cc1ed0071 0x6520f6c7b3030e 0x12cc29a419580e2 0xa5e038863a851b)) (q (w 0x302077c5d701dd 0x15b429040c1854e 0x4d62e48134854b 0x13ca159c5d705a1) (w 0x17240c442b5894e 0xb1e2e780628313 0xb6e5c586110319 0x1aea16ecca700c5)))) (q (q (q (w 0x11fc03142df99f6 0xc1607a873485cb 0x7e2184c89d00c5 0x13bc29041f9840e) (w 0xe9c06689da862b 0x51407840cd879e 0xccc198872b0852 0x100445e82b70442)) (q (w 0x1aec09887a90832 0x3940c186df0f72 0x1e3c0b9817f030e 0x48c6d740f180e2) (w 0xa9c0e783331b32 0x7ea098c0710542 0x79439582bf002e 0xa84153841905b2))) (q (q (w 0xd0c66d82ae839f 0x271410084730d76 0x106420081cf03de 0x1c43c7831b0262) (w 0x3fc16c413180aa 0x3c409882a10802 0x3fe032806281e3 0x292098c83100c5)) (q (w 0xfe436c41cf9062 0x17f40c3817f0f66 0x7be3c4879f0bba 0x8063ad809b136d) (w 0x1912110c93f0f0d 0x213c37042af840e 0x12d440c81730e06 0xafc05d81ca857f))))) (q (q (q (q (w 0xaee28882ba8397 0x12d45c581cb0c8d 0x33e16580ce8397 0x54a165c1870f1d) (w 0x6fc5a942d998d2 0xb1418cc1bb06ca 0x16ec249815a865b 0x108412489e302e6)) (q (w 0x88c11b823510ae 0x1d3c038871100aa 0x56e38681bb065a 0x56c113847b0445) (w 0x1a420adc1bb06ce 0x56c069821d0822 0x44c0938dae846b 0x7940ad82e300e2))) (q (q (w 0x6ec0df83650a1e 0x1e4a089c683046a 0xe043608a87016a 0x1e9412a88571a7a) (w 0x2b7c03883731432 0xb8c0ea81130662 0x8d4112850f03ca 0xd9c1b281bf01a6)) (q (w 0xc640ad81bb06e2 0x56e59782268227 0xc520eac02f00c5 0x198402a81e58ae2) (w 0xa9c11342258226 0x3ac3604227842e 0x144c0a44145828a 0x56c06987090416)))) (q (q (q (w 0x8940df8367044e 0x6ec02a81130cc2 0x12cc0a287188417 0x34c38485d50416) (w 0x6fc112822702b6 0x44c33081bb06ce 0x44e4f0875a81a7 0xc5a0a2c5c500c5)) (q (w 0x56e31482330476 0x19a0ddc28f1241 0x4ac0b541bf87ee 0x89613380208417) (w 0x402113c12f0ec5 0x84c13640d981b2 0x83617f8301041a 0x84e67f8b6f05a1))) (q (q (w 0x1bea119c0030cdd 0x1bea08ec701023a 0x32da0bdc7b302f6 0x9ec4678275057e) (w 0x22e10b808a846b 0x113a11bc2e10f65 0xb2c3dc423b98b2 0x2b4101804684ab)) (q (w 0x37434040478152 0x2b61ed878c8153 0x89206ec2e7059d 0x270465142038ad6) (w 0x33040b98335066e 0x1d46098ca2844b 0x1d6660822504de 0xfba087c147021d))))))))) (q (q (q (q (q (q (q (q (w 0x43c08b8095006e 0x271a04ac0710eb2 0x4ec04a410f80e2 0x8c0af810f08ba) (w 0x2bc41a88ca301ae 0x9bc0b984b50f36 0x25603a8cc1044a 0x64416189dd03bd)) (q (w 0x107408d8ca308ba 0x32406180f515e2 0x25406880bd185e 0x1e6c112826f00ea) (w 0x1c43ac8173096a 0x60436b40759982 0x72c031407580ea 0x1c45bd834700ea))) (q (q (w 0x31c03ac5331982 0x1d44d8834e812b 0x1d45af80710eb2 0x2f6038875901ea) (w 0x2f425a8bed0129 0x2f61c18134812b 0x1b3a061c0bb06dd 0x159c03140c78626)) (q (w 0x35e46986ce8193 0x173c06b8a3d0d9d 0x4ee12382d4821f 0x2c34183828515c5) (w 0x17bc5168198828f 0xddc0a3835b1a2e 0x228435e8ced04ae 0x278c2ab813b0bd6)))) (q (q (q (w 0x1b345f5845d0052 0x108406b86cf0932 0x51e51a8bea8277 0x56c6c585870435) (w 0x31c58683f30186 0x155c0918147157e 0x5ac09386bd0ffe 0x32fc06b86cf0932)) (q (w 0xc6c61040c78276 0x7245f58589035e 0x6be05d821a82b7 0xdec2d786c902b6) (w 0x2afc12b84450892 0x48c09386bd028e 0x1ffc2ab814302d6 0x1b3c06b8499197e))) (q (q (w 0x4ee063810f0276 0x4ec217830d0ff1 0x43c3668beb018e 0x43e0a08132818f) (w 0x4a2063c6cf018e 0x4a61fd8071003a 0x50c09483970d89 0x6ba094c0d70d9e)) (q (w 0x1c40c786c91622 0x2fac06b86cf0932 0x1b12099c1290c4a 0x41a099c1330e4e) (w 0x4ee060818f047e 0x2fac28a85f10499 0x86c1ba824c828f 0x237c2b5857117da))))) (q (q (q (q (w 0x155c09d8beb00aa 0x31c09486250266 0x1b3c08786cf01ae 0x35e08786ce818f) (w 0x31a087c465018d 0x29fa094c10f0a4a 0x1dfc65b8ae30246 0x117403883cf0542)) (q (w 0xdbc01a810f018e 0xe5a063c12917d6 0x31c3a887b90bf2 0xe5c01f40c7821e) (w 0x1ee42fc864b0253 0x25c2063c0c7021e 0x2ec063410f8246 0x31c0a38bfa8267))) (q (q (w 0x31e25981330436 0x18a099c4930c29 0x1c4022413b8b92 0x39c06389dc828f) (w 0x1c42e4840e82b7 0x63e017806301ce 0xbe4038801d01e1 0x56c017818f00c6)) (q (w 0x39c038840e81e3 0x5c2d78434831f 0x35dc280831b067a 0x63c01582b70fda) (w 0x1e9407389a90dfe 0x2a1c3bc40178c46 0x3c400b80e70ffe 0xa8426d418f82b6)))) (q (q (q (w 0x63c14b81af85ee 0x5e0ad80f1002e 0x1492078ca4900c5 0x1edc0ad81af002e) (w 0x16c03880170efe 0x8fc480401780e2 0x22c31c8272831f 0x63c261838f07be)) (q (w 0x20e4075408b847e 0x12244db41af802e 0x63a0e4c0e908ae 0x3a442440bd817a) (w 0x17c43d7418f8ea2 0x18c3c9808b0437 0x232441c87b70ea2 0x3a40e48063031e))) (q (q (w 0x6bc3db875105da 0x5c41c815b018e 0x17c405e87ae8117 0xbb40748cf300c6) (w 0x22c01f81af0f6e 0x22e0ad80171072 0x6bc04588c901e1 0x5e25980171072)) (q (w 0x5c045c0c70a45 0x5c36486cf0616 0x31c01340bd8966 0x1b1a013c0bd00e2) (w 0xe1418d832f077e 0x1c540b9881900c6 0x50c46e86bd004e 0x1b1436f84b30d9e)))))) (q (q (q (q (q (w 0x31c31480bd00e2 0x5e00b86dd0b92 0x5c013c6290199 0x40408282bc817b) (w 0xd9c1da83b907be 0x18a411f847b118a 0x41c0f440cd8052 0x310c195824081d3)) (q (w 0x33407440f1845a 0xaa42298849002e 0x140738629017a 0x3a6259801706de) (w 0x2f4154810f15c5 0xa8400b80050c52 0x72074c36f01d2 0x1d44431810587f6))) (q (q (w 0x3a607484b30bae 0x5ac22b848306b9 0x43c1508ae2821f 0x2f4154816b0246) (w 0x5c00280c70c52 0xdbc07380e90966 0x14075814c800b 0x12cc074804301d2)) (q (w 0x232408387e0800b 0x9c15480cd11be 0x9e00b80350c52 0x1ebc3b78177023d) (w 0x9c02a81950ae2 0x9e002815b0966 0xa1c32b82e70599 0x115c20f81fb0bd6)))) (q (q (q (w 0x77c31280c70c52 0x39c25580cd802e 0x31c00280271422 0x41e05d877281d3) (w 0x43e46283b50a31 0x3c4083c7ff020d 0xd431482a90962 0x26743b4411f802e)) (q (w 0x1fe412480c48247 0x47c255812300aa 0x9c50880e901ce 0x12cc00b80c7000a) (w 0x31c6c68446804f 0x26a2074ccbf002e 0x13446486f901ce 0xd40608029047e))) (q (q (w 0x1542b580cb11be 0xf343d9404d802e 0x13407482a901e2 0x18a402a856b0196) (w 0x9c0028625018e 0x13600b815b006a 0x2f607380bd0199 0xf8c1ef80fd0071)) (q (w 0x2f0c22684bd0092 0xd7c10e8079080a 0x1bdc05e82a90ab6 0x1ebc3c280e71352) (w 0x1fe465385710f32 0x14314804d00aa 0x5c0ad8035004e 0x194403340058966))))) (q (q (q (q (w 0xa745948393053e 0xd8c0024027855a 0x3ac038807c800b 0x11ec08783d48073) (w 0x31c01c80048093 0x175c021814c8073 0x1403880390ea2 0x145446140398966)) (q (w 0xe400b84e30096 0x2f540f5404382b6 0xedc21f844302ba 0x90462782450a1a) (w 0x9d4333858507ba 0xd428a822d027e 0x1c431484b1002e 0x12e0388cbf020e))) (q (q (w 0xdd4026c0950f61 0x122033c07111be 0x19c461823f18ee 0x10c154804b002e) (w 0xd401c80050c52 0x1eba01ac01702b6 0x1542b880c50e2a 0xe401a8071018e)) (q (w 0x1fe40ad8017000a 0x5e25980350072 0x20642528a231a41 0x5cc0028141090e) (w 0x1b3a002c4b3002e 0x1406b80050116 0x5b2002c0230966 0x5e1188c450cf6)))) (q (q (q (w 0x153a011ca670919 0xd600a836701a6 0x13c07680f3034d 0x9e013801f0462) (w 0x1f7a01cc82708d9 0x1de2021c7d70ada 0x10ca024c7610e4e 0x6c412e40038006)) (q (w 0x12cc002404b8366 0x9c0288832800b 0x1d443a48b0900a3 0x13bc2e784210b2a) (w 0x26dc00f880a80cf 0x146c2ca806701ea 0x19e21084ef0b9e 0x1f63ad85690ead))) (q (q (w 0x5d2045c3fb0ec1 0x9840e840bd8a3e 0x13840d386868183 0x175c07d8062818b) (w 0x32e00283ac818f 0x33611d813b0971 0x1baa069c1450eed 0x35e19186c90836)) (q (w 0xebc0138b5707d9 0x146c2108c450b2a 0x20cc03f80850106 0x1409784ef09f6) (w 0x3a61bc8714804f 0x1da2075c0051871 0x32f464440e981d2 0x1ba4074809d0d8e))))))) (q (q (q (q (q (q (w 0x1ddc3b384211142 0x1fb2078c779000a 0xb7a07dc78d02c2 0x1fc0758055081a) (w 0x108409788331b26 0x99416f805481fb 0x5843dc87a90dbe 0x35c3c74107825e)) (q (w 0x3f4083877d0efe 0x1409784ef12e2 0x1e1c0b087e081af 0x3c406b80fa81fb) (w 0x145d18a6481af 0x30d420681e081e3 0x11ec16c40fb800a 0x8fc00683b904a2))) (q (q (w 0x145c1e04107842e 0xa8c1e581010716 0x27e421581070946 0x8fc10b89bb0e7a) (w 0x21cc2738054821f 0x35c08787790ee2 0x58442e8508823f 0x99407386c88247)) (q (w 0x1a941fd877f0ffe 0x20cc09180830f1e 0x2e408f805501fa 0x39e07d80d7021e) (w 0x3a208fc3c90561 0x47c5324123813e 0x47e00284090806 0x105420d81350d8d)))) (q (q (q (w 0x48c074811f0706 0x1de43a484c501ea 0x39c06b87630eee 0x1c9c3af40e9800a) (w 0x34ac1fd8750823f 0x375c0978115023e 0x18c29682ea822b 0x26437384a10572)) (q (w 0x12439383210eb2 0x20e408a8dd70172 0x35c06580e901ce 0x1d9c68381488093) (w 0x14ea024c0050092 0x14ec68940d78b62 0x39e20485b10642 0x1469c841b0d8d))) (q (q (w 0x107456d815681d3 0x45c08d80910322 0x34407b840d186a 0x317c0e980eb000a) (w 0x10842068d1102e6 0x3332048c00500b6 0x954190809111aa 0x35c492409180aa)) (q (w 0x2b436f86e30642 0x3a409780910836 0x103461a817302fe 0x13bc024806f05b6) (w 0x285c3bf4091800a 0x3ae249879681af 0x89c3c780d709a6 0x10340b984ef0122))))) (q (q (q (q (w 0x246002804905b6 0x15412a82ab1999 0x35c20d808081af 0x5fc074812f021e) (w 0x1bc2068c3502e6 0x124017809105b6 0x106c3bf40e9800a 0xe0c1d78033132e)) (q (w 0x1fc0b283ef07da 0x1e3c3c3856f0002 0x3a41138763021e 0xb1403780550122) (w 0xb6c2068c3509f6 0x952000c0050092 0xce69c84b9078a 0x99426981330d8d))) (q (q (w 0x30d40b9817f0066 0x401f82db081a 0x5c2019c0050092 0xebc1f6809180fe) (w 0x13bc0198227188a 0xfc07a82db081a 0xce00280490002 0x35e05c80cb01ad)) (q (w 0x30d404f82650101 0x35a074c005081a 0xcc0748d39025e 0x14024817305b6) (w 0xdc687817081af 0x4bc06b877f08c6 0xcc0748d390972 0x1034000803f01ea)))) (q (q (q (w 0x14024817305b6 0x1dcc05d80d28003 0x142019c4ef0002 0x7d2024c12f09f6) (w 0xce00080330186 0xde426283c30ed1 0x34e210872080a3 0x20cc03f8a1507d9)) (q (w 0x7ba06bc005025e 0x30c00280330002 0x2d1c04486808067 0x17f404686d9004a) (w 0xdba046c1730f3e 0x22405440c38ad6 0x177436c802500d6 0x1ae0b9879f0bfa))) (q (q (w 0x13bc054c0490efd 0x3a63b187810e1e 0x20cc06b808300e5 0x375c039c763052a) (w 0x35e3b184ef01d2 0x3a63c4829906dd 0x1e3a087c0330002 0x35c087803f078a)) (q (w 0xcc3b1878d069a 0x2c607a80b08067 0xdf206bc0330195 0x2a3443985c904ee) (w 0x142402a410f8002 0x45e2c98062822b 0xbc000840703f9 0x2c4028411b821e)))))) (q (q (q (q (q (w 0x1ddc3a484c50ee6 0x27c087811b0002 0x1c9c3ad40518066 0x2c6028811b0002) (w 0x48e3a888650785 0x2c409ac45100a9 0x14608780510c0e 0x22740878001022d)) (q (w 0x68c3d940b180a2 0x2c4097811b0002 0x81418e801a822f 0x8c424a83f701da) (w 0x1d64236865d0ffe 0xbc417a87530e0e 0x4fe09782e910d6 0x47c09f87270245))) (q (q (w 0x2274087811b022e 0x6a087c0b100a2 0x1b9c3ff831f01da 0x1d4c38380990eb2) (w 0x4bc17482f105ea 0x26426486e68037 0x43c08f801b0e4e 0x6e08d80510162)) (q (w 0x1dfc0e181bf08d9 0x2f7c3c740518f02 0x137c028809f0f0e 0x3b410882070d0a) (w 0x20cc3ff8087010a 0x1c3c01984fb052a 0x400d87890ec6 0x6e00d87631bae)))) (q (q (q (w 0x432028c00503dd 0x8fc2658ad501b2 0x32466640b189ae 0x43d9886d0193) (w 0x35c017801b030e 0x1fc66c805481b3 0x1e9405687df004a 0x5cc2e48b6910e6)) (q (w 0x36404680d70306 0x6c0bf803301ca 0x20ac12d40ad8002 0x1c3413382a301ee) (w 0x2d1c03f808900aa 0x1a8c3638593004a 0x307435d410d8ece 0x1a42087c1830d66))) (q (q (w 0x1b5c0128089000e 0x284c0234007800a 0x940ff83ed0716 0x1c41d807f1082) (w 0x15461a8d1104ce 0x2b4086810f0816 0x406b80d9011a 0x60c01980e502e6)) (q (w 0x1e002801b02fe 0x201c4ec81d70161 0x1407a817100fe 0x4845c5880b10d6) (w 0x5cc000809f00b6 0xfc0c3803301ca 0x1eca012c01b000e 0x227441c81870192))))) (q (q (q (q (w 0x11c0f88044808f 0x40038025113a 0x4ea003c0330036 0x1e2406b87870ace) (w 0x40038c370f1a 0x1e002862a8003 0x30200dc2fb05a1 0x1f9c5108c170642)) (q (w 0x542012c7730f82 0x140b9809d01c2 0x11652280628067 0x11fc02183e90fbd) (w 0x11e00082e48087 0x11a00bc0ed002d 0x124c175404789de 0x42f887d6811b))) (q (q (w 0x42f887d8815b 0x2b46c980b1808e 0x410d40ad808e 0x112060c0ad008e) (w 0x10c240804588fe 0x32665380548087 0x1437b841b0da9 0x1453a40d78f32)) (q (w 0x3866f486fe81b3 0x8642c680570921 0x17d40298301061e 0x66c2a886b904d6) (w 0x305c12f83fd0b0e 0xbbc17980e1025e 0xc843d287c90a56 0x1b740f3875f0812)))) (q (q (q (w 0x3043bb80b11a3a 0x11c00087d70ae2 0x4e4046892a80a7 0x97c2c385510ab2) (w 0x99437f86b90316 0xc8420480530836 0x2c42fa87a50eee 0x357a029c0050182)) (q (w 0x126c14d825f0576 0x2a5c37440578b62 0x15c00287670836 0x14c060800108fe) (w 0x17d407340578162 0x3040588057011b 0x4021405380a6 0x17d4022404380a6))) (q (q (w 0x40298043011a 0x11a021c0b10182 0x10e00080430ff2 0x11fc02189fb00c5) (w 0x285423740458002 0x89c4fd816d00fe 0x42a480ad0efe 0x32c0028043008a)) (q (w 0x1160028ad08087 0x322023c001039d 0x10e02380010086 0x5fc0bc80d70fe5) (w 0x1413282da80a7 0x14e2f8805280af 0x5d42f880cd0085 0x4c2046c0430002)))))))) (q (q (q (q (q (q (q (w 0x23405c80530002 0x11a021c0430002 0x402187850be2 0x11e05c82c68087) (w 0x14e00282910c55 0x18a010c04b0041 0x2bcc080404b898e 0x2b605c8396811b)) (q (w 0xa72058c0950cb1 0xdc002816f0a5e 0x173c0cf87488183 0x37a066c14f00e2) (w 0x290a06bc14700e2 0x22c3a440df8656 0x1409b408b80e2 0x384045875081c3))) (q (q (w 0x1c43a780cd197e 0x1c4583408b81ae 0x118c060408b8116 0x22a06bc08b01ea) (w 0x35c3bb40e18e4e 0x31c3b440d781c2 0x22c06680e101ae 0x2e645788a8e818f)) (q (w 0x11741e78a1b025e 0x52401e880b0182 0x5bc0b5807f0b32 0x31c04580cd01ea) (w 0x94c168408b800a 0x108401140c78a62 0x31a011c0711612 0x15414780f50c4a)))) (q (q (q (w 0x31e04586230046 0x3d4063837913b9 0x12d404586230046 0x237c1d680948047) (w 0x8e00280230116 0x6ec36c813300bd 0x1d6c3b987e50f3e 0x8c31280710f66)) (q (w 0x17e04580550ad6 0x1d4458480eb1255 0x1c9c04ac0710cae 0x31e045802300be) (w 0x1b1c20d826507c9 0x1da4002877906aa 0x3ec04a80c70eee 0x154011808b00be))) (q (q (w 0x1d4404f875880bf 0x106c0ce8080812b 0x1dc2040c0050812 0x237c02f80950e4e) (w 0x31e03880230116 0x254063809f1ba9 0x22c03888df00be 0x15ac10040238046)) (q (w 0x17e045807100aa 0x256038828b1935 0xa0c2548cbf1815 0x1540028d4d00e2) (w 0x17c50c8515012a 0x42465140958046 0x237c1ba804d165a 0x22c28a84e300e2))))) (q (q (q (q (w 0x8e011805f012a 0x67a02fc0710252 0x2e402f408b8bae 0x5c412982b280bf) (w 0x44c04d809581ea 0x8c01f805f0ad6 0xfa02fc05500e2 0x2772045c0710116)) (q (w 0x232204dc97d096e 0xd42063c8df00ea 0x5cc182824f17ae 0x1c401f86010bae) (w 0x22c02a827f025e 0x252066c02300be 0xfc14781cb1016 0x154011808b00e2))) (q (q (w 0x2adc1bc4095819a 0x208c01f40cd88ba 0x17c04a80cd00e2 0xd1442640958046) (w 0x1c401f80f502e6 0xc141278302819b 0x35e14786010bae 0x25402f80cd0045)) (q (w 0x1d603a87b080bf 0xb204ac6050161 0x142403a402d8106 0xfc04a80550bae) (w 0xeb203ac0710046 0x1d6002807500be 0x2bc46098c151731 0x2bec4e58a648163)))) (q (q (q (w 0x36a070c005081a 0x61435180190162 0x6603a80230ed2 0x175c03ac89d0a71) (w 0x1c4011803f0163 0x36e00c805f013e 0x2b8422e80370215 0x5cc204884d148e)) (q (w 0x8c0028071007e 0x17c1d6801901b6 0x1840cf4019800a 0xde6a7855c8047) (w 0x20bc02fc0710125 0x8a049c0950032 0x24c1d6801900e2 0x26dc03e4095800a))) (q (q (w 0x6404a812f00e2 0x3160db80c4812b 0xd0206dc01900bd 0x3d40b181dd0036) (w 0x17e1ec805e8037 0xeb2072c22f0411 0x3d4049812f0136 0x140388095007e)) (q (w 0x17e303801900be 0x1422049c0711611 0x24c04ac0550bae 0x15466a86a08127) (w 0x103450483ec8137 0x26c419800500fe 0x13404a80930ec2 0x203a049c05f00e2)))))) (q (q (q (q (q (w 0x26e02a80958ae2 0x1543ab85710045 0x1c400c8727075a 0x202c011c0050126) (w 0x1c44db87508127 0x22a011c0930046 0x2fa045c0190136 0xfc045805501ae)) (q (w 0x132045c02300e2 0x1c400c807b022a 0x15404a80da8127 0xec44b40958032) (w 0x35341f780af073e 0x30ec358827f081a 0x83201dc00502e6 0x84427681c101ca))) (q (q (w 0x6d414481f7035a 0x3bc16882cf018a 0x21c042803b03ba 0x3d403d817100fe) (w 0xea04dc071007e 0x25404d85710122 0x22c049852b00aa 0x3d402f8019030a)) (q (w 0xee0388023007e 0x85400d8bd7006d 0x1ec0b9804d00aa 0x6e3d78071007e) (w 0x5c414780830135 0x25402a85710426 0xec3d7801b0a56 0x1c4011803f01ea)))) (q (q (q (w 0x14568805f0032 0x8e1a587768037 0x6c03880190095 0x6c00c876f0be2) (w 0x1d2200dc00515a2 0x8a01bc07101ea 0x6c01b8415007a 0x2b4400c876f0ece)) (q (w 0x18a011c0050ee6 0x1c403080f500fa 0x1c9c011403b8032 0xeb4038803b160e) (w 0x362011c0b9000a 0x1fc605819d0156 0x1540b5816f0b32 0x8c00d8409006e))) (q (q (w 0x9f40388cbe806f 0x6c01180b50812 0xdc097816b000a 0x9d41468222806f) (w 0x15641da85871786 0x6c2048019006e 0x4401a40238046 0x2fa01ac36b0016)) (q (w 0x8c01f80190ff2 0x33400d403780e2 0x141d680370046 0x1ec1848023808a) (w 0x8c00c882f00e2 0x67415a8080806f 0x6c011803b800a 0xf84595403d806e))))) (q (q (q (q (w 0x213426980f10156 0x8c00c80050812 0x1d2200cc0370036 0x1c402a89b70486) (w 0x6940b9803d0b32 0x52200cc01b0032 0x1d3c07a817100fe 0x643b3812f00e2)) (q (w 0x141f74019800a 0x8e00284d28037 0xfb201bc00507e1 0x1421c403d800a) (w 0x12e002899a808b 0x290202fc0050621 0x14532407b800a 0x2060028ace80fb))) (q (q (w 0x245a045c0051a21 0x143714091800a 0x25600282388127 0x317a04dc0050735) (w 0x1457440af800a 0x336002841a818b 0xa4a06bc0050861 0x1461a40d9800a)) (q (w 0x396002828281b7 0x1a2037c00500dd 0x142794069800a 0x3ae00284f481cf) (w 0x782076c00508dd 0x1404e40ef800a 0x1600282da813b 0x3ae20480e501d5)))) (q (q (q (w 0x7e2007c5d7001d 0x6402140f188ce 0x2ae05580228087 0xeec01941098816) (w 0x2e4007403382e6 0xfcc3f8805e801f 0x126422e8af30626 0x1da43bc80f513ba)) (q (w 0x1e1202fc043001e 0x17c02a85711402 0x23202fc0ad0032 0x32a046c1c501be) (w 0x7940ba405f80be 0x15c451e410b8032 0x4363b4876f0ef2 0x2fe3ec8571017d))) (q (q (w 0x32c02f810b00a9 0x3d406e86c680bf 0x77413c86a304ca 0x1dac3b787630ae2) (w 0x2d42eb80190e16 0x15c4124878481bb 0x37405f80630217 0x17c05c85d70032)) (q (w 0x3aa031c055001e 0x17c03180b502e6 0x3e0658043001e 0x19a000c0190002) (w 0x17e00784fb058a 0x641b7856b03d9 0x2ada031c05500be 0x12645884067838a))))))) (q (q (q (q (w 0x19e50c8066816b 0x17c50c80e500b6 0x4007801900c6 0x1b1c13884be80bf) (w 0x105406b809d0d46 0x1d8c3b38bdd01ea 0x3c000805f0032 0x28a031c7270ee6)) (q (w 0x28e00c877d0066 0x6402880bb029d 0x2864268405180c6 0x17c000800f00a2) (w 0x3e16485028003 0x402000c0010195 0x85c006800f0222 0x3e00080b0801b))) (q (q (w 0x14600080c90159 0x1e1c3b880b50fc1 0x1542b788c7018e 0x10c05680010032) (w 0x26b202fc051001e 0x40c22e80ad0c4a 0x2aa4201838319ca 0x3c02f84090a2a)) (q (w 0x6000804300a2 0x1dcc3bc801d1839 0x2aa007c0190ee2 0x64110401d8812) (w 0x1d2c6a5876080a3 0x6402a803f0e92 0x1d8202fc0010eb6 0x1d2400c874b02ee)))) (q (q (w 0xbbc15740638002 0x98c043808501c6 0x5b40b584c104c2 0x1a8413286c50686) (w 0x1b9c18f812519f6 0x17c03187510132 0x1c1c3a9874f007e 0x400c874b0e92)) (w 0x5f80aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,30830265051093924579459078),(2,132504037228577),(3,250),(4,123157584338977),(6,616565172294850884271080628338),(7,1080992565912092704),(9,98967590600851),(11,2474738729894652470462745499852806),(12,1581242),(13,13960265870),(14,132506251952270),(15,4243210557443784572950),(16,33249149680977411427270670),(17,123709823778976),(18,39881586417945301736015211619309445152),(19,596756922666308870340004405280),(20,16711606407),(21,12550856839),(22,8633724811920540033039),(23,1499259),(24,100615112966208),(25,9187491965289029148705),(26,16779141315),(27,13557612686),(28,1053900593431011360),(29,8892384609548887400605),(30,13960298638),(31,12214255649),(33,2031802),(34,1532018),(35,12483190894),(36,4685538711480676380900697294782496),(37,13959913611),(38,128657894416490),(39,1837523630058840140),(40,1053944571681431595),(41,16443531378),(42,46),(43,8892344060109676290081),(44,66497856892333821558685842),(45,123158188458017),(46,128652525035535),(47,1523894),(48,126456051982451),(50,126451823632416),(51,1121528813870219417),(52,114362967793803),(53,4868335435926761919949094581968920),(55,12282200097),(56,1581239),(57,557131052980775647134681137184),(58,131957100331126),(60,8892389092256384262289),(61,129206576586950),(62,128656820764870),(64,1925307),(69,127007552839815),(70,9187564028380759400562),(71,105561103163456),(72,1126029114895777931),(73,9150598484838728335512),(74,1035928528602734689),(76,123707273224246),(77,129208052490379),(78,123708078530713),(79,15772426354),(80,7969754632302258978961),(81,1121520014756151329),(82,12483215470),(83,1013428676434591901),(84,314458129313353854822860678213254229803040),(87,132506922918027),(90,616566985867709923645450575904),(91,1008913531800797217),(92,1523835),(94,8486511185784229183521),(96,436897546057809942),(97,7718445103),(98,129206576095371),(101,1925234),(102,1085491218274820249),(103,65590793448620689248641139),(105,64878904131639),(106,8117409665079062012051),(108,126457797214375),(109,1704131),(111,136903493099634),(112,1085496166345736337),(114,1121528814138663106),(115,9187564039927376658592),(116,1080969475967049792),(117,9187564045425270341792),(118,132506252296334),(119,1597584),(120,2454419176951408079074744158208006),(124,136354475245657),(125,1974467),(126,1053947873034985504),(127,1035894991886966816),(128,116561924391106),(130,864759855918620704),(131,8671010146774001213554),(132,123705796731022),(133,69520318740576462289887264),(134,8486511182485425438767),(140,100615582802034),(142,1117024659453141020),(144,123158390112289),(154,67078129066049),(165,869297542688546844),(169,9224430507025579278504),(170,123709823844512),(172,123157450194977),(176,68723839295520),(180,8633941019887026044975),(186,1035951072483262497),(187,68725986828347),(189,1080987066341130273),(190,123158389817377),(196,563017031751721058),(198,105563586428961),(203,1080987615492989040),(204,136901748514982),(211,1841990940500246534),(212,581890458303198084178522620038),(213,8892371075658583056529),(220,1040448075846967490),(222,873796743799586950),(227,873797843311214726),(229,79172287078433),(230,869297544232173725),(233,8265006116423945207841),(234,12281888878),(236,72543814183016161840848928),(241,9187564043223227007144),(242,7718363183),(246,1080987068757049377),(249,1121520015293784209),(257,34155844045687832680071182),(258,1837523629186318408),(261,2147663891),(263,1099002567986659442),(267,16846250098),(271,15704481907),(276,9187564044872695849074),(277,56826413324833400894414988),(278,1121528813870252205),(281,1472695771055865862),(282,72846045642420125663625249),(283,8855446028775244693551),(286,594269252683394874094970593312),(287,129208120270962),(292,562985691509022752),(293,114905475383328),(298,123158188228641),(306,1085491218274787473),(308,62125561430033),(316,33249149680976860799041553),(325,15705333875),(338,67077927690343),(342,53332488683552),(361,1085496168627806416),(362,7158178974346951868550),(366,1053968764830138415),(368,67078129066031),(382,1121520013012050065),(402,1121528814138876057),(403,508960090112991264),(404,16846184635),(405,136905641074802),(412,481920898216353809),(417,35738154827808),(418,14563565590),(427,8265006116424280752161),(438,15436898419),(439,942190),(447,105565599793213),(448,107215269855265),(451,1121528813870227632),(452,1468229558448218118),(454,1017928977057505394),(464,8486398574354947539078),(466,1116976278525599832),(472,7181320203),(478,9187437903399454187670),(483,9187473962985214705779),(499,64878770135065),(509,68725986779168),(513,132506252296390),(521,9187564032778806075537),(522,102265050628118),(529,116562259886225),(530,7718092819),(531,1040455771018895529),(534,14228807826),(541,98967590600871),(553,126456320417824),(556,9224493557419087405170),(559,1126024163603136626),(565,7718395951),(566,53332488445984),(572,15436013683),(583,37783285817039343038726226),(598,8892375600152152965314),(599,136351656632435),(604,1117015865776078881),(614,8264573726324194410528),(616,9187564045425673248962),(626,136904768463029),(627,68727396458543),(628,1121528813870030962),(631,1007731),(639,136904768389235),(656,67077927714919),(659,1116992771334234222),(664,3691249678),(667,7489927593560938135594),(668,131957099806838),(673,119309226369078),(683,837753100084912186),(700,9187491964187100848161),(708,136905372278929),(714,549504033443430435),(766,1080969473349779489),(831,8264983604474263158880),(832,1080944184179867760),(889,1053925883809448025),(898,1121528814205984976),(908,1008886590141939808),(1020,16108011631),(1049,3959685134),(1062,132506252411040),(1074,1117015865104736310),(1089,105563586494497),(1103,3691249693),(1104,8389279773),(1109,8634112177563386011744),(1121,16108044399),(1122,136904701657289),(1123,1053965465556877359),(1127,123155772473377),(1129,83571206004825),(1131,111608618442844),(1142,123158188490785),(1150,9150449851751669178432),(1154,1116976274834137143),(1172,1121528813870391469),(1173,132506252443864),(1195,1116976278794035222),(1210,100617461899411),(1217,121504223092765),(1222,1121528813870252208),(1239,136905574113449),(1240,106115422724249),(1245,1085494518957400233),(1260,3758546982),(1262,7718240278),(1287,132504104468625),(1288,7718240281),(1294,1121523315976364201),(1324,107212048482320),(1333,1085496168627699916),(1364,1085496168627699915),(1371,136905372786904),(1394,10133700622),(1403,549472143847800861),(1428,7718240326),(1442,132504104444049),(1444,68727597850734),(1470,128108541304966),(1477,123158188392481),(1503,8264789916148738416672),(1535,5792966772361025167496),(1543,12483264539),(1547,562985691509030944),(1558,806211407468380186),(1569,136905574195431),(1571,1121523862846480534),(1613,9187564044875917443254),(1619,128658296397871),(1627,1008905284121591904),(1630,102264782405655),(1638,1053965470992777249),(1645,132506721845393),(1689,8892168412026620747834),(1701,4612194960923368480800),(1718,136904701452441),(1731,79171347521552),(1737,68727597703200),(1738,702640710398246928),(1755,14563565623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577754 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x292031c0b90269 0x1fc01040ab8ff2 0x1dbc2e980aa8043 0x1fe405c80fe8157) (w 0x1e0405440ab8156 0x2e400c87630e1e 0x21c0b380168153 0x1dcc3b48203003e)) (q (w 0x2e402a870b0ed6 0x6404780a8802f 0x14ac00b401f8156 0x5e00f80ab09f6) (w 0x76439487cd0091 0x2e402a80190492 0x5c00f80ab0b9e 0xee40de845e802f))) (q (q (w 0x231422c800d02a6 0x85c11f8035143a 0x17c01480ab002e 0x18c3b940178086) (w 0x2e400c8072803f 0x7a01ac01700be 0x30c3f3401f8b9e 0x15401a801f0492)) (q (w 0x40200bc017013e 0x1041d0842300f6 0x3dc5ff80d1077a 0x5cc014809b03a6) (w 0x16c5c5812111da 0xd600c80e8803f 0x2e402a8187046d 0xd602f80350b9e)))) (q (q (q (w 0x41c0e94041802e 0x8fc50e88c5001a 0x64090801f0082 0x5c021805f0052) (w 0x3bc20580da801b 0x28c2bc80330083 0x10c00c8017001a 0x5e60b87e0801b)) (q (w 0x154006801902d1 0x124082878e8093 0x1d2024c0190efe 0x3a031c00d0b9e) (w 0x352c607400f801a 0x12c469824a80e7 0x10f402c815d0326 0x6e2025c06d085a))) (q (q (w 0x44211801b00d2 0x2e429b803680b3 0x1b428382d680db 0xcac02f820f09b2) (w 0x12c616804300b2 0xdfc23686bb0926 0xd0c03f80830636 0x13340398c1704b2)) (q (w 0x6400b823d042a 0x230c02180290172 0x18c007805504ce 0x17c00680ab0092) (w 0xe601c87b0802f 0x125402783270409 0x21423681a7092e 0x96439487cd010e))))) (q (q (q (q (w 0xe410a84cd182e 0x99c00780170166 0x12402a800d1186 0x1f9c0bb8772802f) (w 0x5e02480170f66 0x7cc1bf8af70dd5 0x1df402882690d4a 0x2e402a80190ec6)) (q (w 0x5c00c87890086 0x7cc35d4049801a 0x1f841a1833906fe 0x305c02180550032) (w 0x99c0078017001a 0x10401280550092 0x2e400080630092 0x600b8055001a))) (q (q (w 0x230c05e400f806a 0x16c08c81d2802f 0x17c02180290002 0x37c02c40258032) (w 0x16c5c580250112 0x5c00c80430002 0x3405c8019001e 0xbf452c400d8002)) (q (w 0x28c01981830702 0xa400c806f001a 0x40b9804300be 0x3601985788003) (w 0x1543b785cd0219 0x1540f287d8801f 0x642908784802f 0x3c00b810b02c2)))) (q (q (q (w 0x3e05c80550032 0xf2012cca70149 0x8401e403580fe 0x103466d8aa904be) (w 0x1d8c2b782790d46 0x64385876b0ee2 0x155c4ee402180aa 0x9a024c769197a)) (q (w 0x15419280490b9e 0x9e0218001001e 0x11c024c56f01f9 0x3c28a80270042) (w 0x402a80430032 0x382013c0cb001f 0x9e43518d3316fa 0x8a465380290042))) (q (q (w 0x643b1876b0e16 0x10c02f800100aa 0x92023c027001e 0x11c0328055004e) (w 0x8402480a4804f 0x15400780cb0032 0x402180270a2a 0x1034554803c808f)) (q (w 0xce403f8d87007b 0x1e3c3dc883308da 0x8401c80550032 0x12e1fd877e8093) (w 0x97c554803504b1 0xd628a838707fe 0x29ac20680b5177d 0x854024804b006a)))))) (q (q (q (q (q (w 0x8402386250072 0x3c01385150196 0x10c00080550032 0x8604b8280801f) (w 0x3ac65e819b0829 0x15c413c86a304ca 0x1c2c3b587630ede 0x10c000800f01f6)) (q (w 0x292013c01900aa 0x15401380170216 0x15401284790032 0x84073401788f2) (w 0xb4c145842701da 0x24a4268898d1552 0x17c00c80170a2a 0x3c204804301f6))) (q (q (w 0x32c01240178002 0x862298055002e 0x78c4dd8053135d 0x5c010892909d2) (w 0x4007804300be 0x104c00981d2801f 0x23406f822900d2 0x5d400f8ccd054a)) (q (w 0x103402d80fb0052 0x57a00bcb8b0b12 0x78c160807709ca 0x2adc62184ad00ce) (w 0x5c28a822d1ada 0x23b45c5840d0b12 0x17c05c801900b6 0x5cc021800101f6)))) (q (q (q (w 0x340514017801e 0x407d800f002e 0xb82000c0430032 0x25438c400d8b9e) (w 0x5e1988000801f 0x200cc60d0001 0xe34000401f8666 0x9602280008043)) (q (w 0x2013c0810001 0x26c4000402981aa 0xe603c8000806b 0x2021c67f0001) (w 0x66400040458296 0xae0158000808f 0x2024c1cd0001 0xca4000404b85aa))) (q (q (w 0x1460d48000809f 0x2192000c22b0001 0x14e2578b2901a6 0x7e00f80170875) (w 0x422003c04f000d 0x9c16e404f834a 0x166277806100aa 0x24142938253059d)) (q (w 0x343ad405f8ba2 0xe242ca8232801b 0x14c1ca844b0416 0x9c29c406193ba) (w 0x1baa031c5d109de 0x196352889f0336 0x3d407c80c10f71 0x3d42e8806080db))))) (q (q (q (q (w 0xb2030c087010a 0x74032805f0342 0x5bc03f808300c2 0x326c10f85d109f6) (w 0x9c14580f500c6 0x1b200ec05500b2 0x326c2e8804d09ce 0x13c6ca402d8516)) (q (w 0xec298807f0106 0x18c013801d005a 0x3200ec05900aa 0x7402a87610bea) (w 0x39403386c4801b 0x364c156875f08ca 0xb63b087510932 0x26449589830dcd))) (q (q (w 0x150c3b085f5005a 0xb42358758805b 0x15402c801d001a 0x762e781d5001b) (w 0x74016c0271185 0x13fc5728c468077 0xf402e404d8a2a 0x1454013804d00fe)) (q (w 0x36006801d0076 0x740068027194d 0x65c340400d80aa 0x1b5c3798a10807b) (w 0x228446386f9019a 0x1f7c3f084211b26 0x742b7803b004e 0x1dfa006c055001a)))) (q (q (q (w 0x283c467401d91fa 0x56411a402782e6 0x5cc0138b450092 0x1fc1d78036804f) (w 0x7b201dc1710922 0x342e7805505c2 0x30c0bd404989de 0x72c02286d8809b)) (q (w 0xdbc2b587b30302 0x154024804d027a 0xbf40c64045801a 0xce0b980331106) (w 0x15ac3c4817f00d5 0x3402a803f06de 0x102c0624049808a 0x15ac46185fd007a))) (q (q (w 0x154024802b06de 0x552015c045001a 0x3d40b98345078e 0xf60068071007e) (w 0x49c22d83830075 0x3d427785cf0842 0xe92024c071007e 0x27422e89571692)) (q (w 0xf4024811d014e 0xfc07a804502e6 0xb4006802b00e2 0xf4c01481c68057) (w 0x8b403381e300d2 0x103404585890e0a 0x4ac0ed80028053 0xba401d89d9025a))))))) (q (q (q (q (w 0x741c183950b2a 0x12e42e7805313ba 0xfc07a842109de 0x16c01484fb00aa) (w 0xac0b9800511da 0x25d40094003801a 0x23b401c80af03a6 0x3cc078401380b6)) (q (w 0x173c22d842508aa 0xd5c03b8000803b 0x143c00d807d003e 0x127424f801d0706) (w 0x6dc27583b1091e 0x173c0b9818909b2 0x13bc045805b11da 0x333412a85b10842))) (q (q (w 0x12e400181ab0026 0x10340b9808b0052 0x16c476802b000a 0xe02c8001801a) (w 0x10342c480d9008d 0x32dc06780a08027 0x12c00b80f701a2 0x24401c8051001e)) (q (w 0x254021836d0032 0x22ac0c48254801f 0x4c25c8095001e 0x40018009005e) (w 0xac00288ed00b6 0x235c2014001801a 0x24c2778493073a 0x15c42680330046)))) (q (q (q (w 0x5cc002840d0002 0x2132000c02b001a 0x1c4013803f1b6e 0x340b9802b0002) (w 0xe0058001804a 0x2002c3690001 0x44000400986ca 0x3600a80008017)) (q (w 0x2007c3670001 0x1e5400040118e26 0x173c010874e8027 0x1c00280010bae) (w 0x1e07d8000800b 0x14c410180310e9d 0x2c00680070d02 0xc00880130002))) (q (w 0x5f401a80b68023 0x1e4c1f386cd0022 0xc00280070d02 0x104005800d0002) (w 0x1fc01b40018002 0x15400780090002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h31 h43 h45 h79 h87 h92 h95 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577754 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1000 82),(R u103 Z2041 103),(R u63 Z3137 63)⟩,⟨(R u15 Z305 15),(R Z1229 u87 87),(R u45 Z2281 45),Z3756⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1471 u31 31) u157 157),Z2623,(R Z3960 u126 126)⟩,⟨(R u15 Z784 15),(R u98 (R Z1745 u66 66) 98),Z2904,Z4071⟩⟩,⟨⟨(R u1 Z102 1),Z1069,(R u45 (R u43 Z2076 43) 45),(R u63 Z3237 63)⟩,⟨Z397,Z1274,(R u45 Z2339 45),Z3901⟩,⟨(R Z617 u92 92),Z1504,Z2691,Z4010⟩,⟨Z821,(R u98 Z1829 98),Z2956,Z4098⟩⟩,⟨⟨Z185,(R u82 Z1119 82),(R u98 Z2157 98),Z3317⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),Z2462,Z3921⟩,⟨Z701,(R Z1552 u126 126),Z2736,(R Z4030 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R Z3016 u126 126),Z4145⟩⟩,⟨⟨(R u65 Z232 65),Z1184,(R u43 Z2228 43),Z3613⟩,⟨Z512,Z1395,Z2513,Z3941⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1668 1) 34),(R Z2801 u126 126),(R Z4049 u126 126)⟩,⟨Z941,(R u103 Z1997 103),(R Z3094 u188 188),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1021 u92 92),(R u103 Z2045 103),(R u127 Z3161 127)⟩,⟨(R u103 Z330 103),Z1236,(R u45 Z2295 45),Z3794⟩,⟨Z593,Z1480,(R (R Z2641 u119 119) u123 123),Z3984⟩,⟨Z788,(R Z1769 u39 39),(R (R Z2910 u119 119) u128 128),Z4075⟩⟩,⟨⟨(R u65 Z117 65),Z1076,Z2100,(R u127 Z3255 127)⟩,⟨Z401,Z1285,Z2370,Z3905⟩,⟨(R u45 Z628 45),Z1516,Z2699,(R Z4015 u126 126)⟩,⟨(R Z825 u79 79),(R u98 Z1839 98),(R Z2961 u123 123),(R Z4102 u126 126)⟩⟩,⟨⟨(R Z193 u66 66),Z1132,(R u98 Z2163 98),Z3327⟩,⟨(R u65 Z449 65),Z1349,Z2472,Z3925⟩,⟨Z711,(R (R Z1629 u31 31) u160 160),(R Z2748 u119 119),Z4034⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u63 (R u43 Z3024 43) 63),Z4149⟩⟩,⟨⟨(R u65 Z239 65),Z1192,(R u43 Z2233 43),Z3639⟩,⟨(R u43 Z522 43),Z1401,Z2539,Z3945⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u98 (R u65 Z1694 65) 98),(R u63 Z2811 63),Z4056⟩,⟨Z963,(R u103 Z2006 103),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1032,Z2052,(R Z3198 u190 190)⟩,⟨Z380,Z1251,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3854⟩,⟨Z604,(R Z1494 u95 95),Z2647,Z3988⟩,⟨Z797,(R Z1796 u107 107),(R Z2934 u185 185),Z4085⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1094 18),Z2117,(R u63 Z3267 63)⟩,⟨Z405,(R u18 Z1297 18),(R (R Z2380 u109 109) u126 126),Z3912⟩,⟨Z650,Z1532,Z2710,(R Z4019 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u45 Z1872 45),Z2966,Z4136⟩⟩,⟨⟨(R u1 Z207 1),Z1145,(R u43 Z2180 43),Z3491⟩,⟨Z486,(R (R Z1367 u31 31) u155 155),(R Z2484 u128 128),Z3932⟩,⟨Z716,(R (R Z1653 u92 92) u95 95),Z2753,Z4041⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),(R u63 Z3031 63),Z4153⟩⟩,⟨⟨Z281,Z1202,Z2265,Z3651⟩,⟨(R u15 Z529 15),Z1407,(R u34 (R u18 Z2561 18) 34),Z3952⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1731 98),(R u63 Z2824 63),Z4060⟩,⟨(R Z969 u87 87),(R (R u103 Z2010 103) u119 119),(R (R Z3123 u92 92) u128 128),(R Z969 u87 87)⟩⟩⟩,⟨⟨⟨Z88,Z1046,Z2056,(R Z3202 u190 190)⟩,⟨Z389,Z1265,(R u45 Z2332 45),Z3896⟩,⟨Z613,(R Z1499 u95 95),Z2680,Z4000⟩,⟨Z817,(R u34 Z1810 34),Z2945,Z4092⟩⟩,⟨⟨Z139,(R u82 Z1109 82),(R u98 Z2148 98),(R u63 Z3271 63)⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R (R Z2456 u47 47) u176 176),Z3916⟩,⟨(R (R Z668 u79 79) u109 109),(R Z1548 u126 126),Z2731,(R Z4026 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1894 103),Z2995,(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1153 u31 31) u151 151),(R (R (R u43 Z2195 43) u47 47) u171 171),Z3500⟩,⟨Z498,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2488,Z3936⟩,⟨Z720,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2782,Z4045⟩,⟨Z922,Z1955,Z3071,(R Z4157 u126 126)⟩⟩,⟨⟨Z293,Z1225,Z2269,Z3668⟩,⟨Z546,Z1447,(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨(R u15 Z780 15),(R u98 Z1737 98),Z2871,(R Z4064 u126 126)⟩,⟨(R u18 Z981 18),Z2031,(R u63 (R u45 Z3127 45) 63),(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1008 82),(R u103 Z2042 103),(R u63 (R u45 Z3138 45) 63)⟩,⟨(R u15 Z308 15),(R Z1230 u87 87),(R u45 Z2283 45),Z3769⟩,⟨Z572,(R (R Z1473 u31 31) u157 157),Z2624,(R Z3981 u87 87)⟩,⟨(R u15 Z785 15),Z1746,(R (R Z2906 u119 119) u128 128),Z4072⟩⟩,⟨⟨(R u1 Z103 1),(R Z1070 u87 87),(R u45 (R u43 Z2077 43) 45),(R u63 Z3238 63)⟩,⟨Z398,Z1277,Z2341,Z3902⟩,⟨Z618,Z1510,Z2693,Z4012⟩,⟨Z822,(R u98 Z1836 98),Z2958,Z4099⟩⟩,⟨⟨Z186,(R u82 Z1120 82),(R u98 Z2158 98),Z3318⟩,⟨(R u65 Z443 65),(R Z1337 u92 92),Z2463,(R Z3922 u87 87)⟩,⟨Z702,Z1606,Z2743,(R Z4031 u87 87)⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),(R Z3017 u126 126),Z4146⟩⟩,⟨⟨(R u65 Z233 65),Z1187,(R u43 Z2229 43),Z3632⟩,⟨(R u15 Z513 15),Z1397,Z2525,Z3942⟩,⟨(R u15 Z726 15),(R u34 (R u1 Z1669 1) 34),(R Z2804 u126 126),Z4050⟩,⟨Z951,(R u103 Z1999 103),(R Z3096 u188 188),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1023,(R u103 Z2046 103),(R u127 Z3163 127)⟩,⟨(R u103 Z333 103),Z1239,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3816⟩,⟨Z595,Z1481,(R (R Z2642 u119 119) u123 123),Z3985⟩,⟨Z791,(R u103 Z1778 103),Z2912,Z4076⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1077 18),(R (R Z2111 u107 107) u109 109),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z402,Z1286,(R (R Z2376 u109 109) u126 126),Z3909⟩,⟨(R u45 (R u15 Z631 15) 45),Z1527,Z2700,(R Z4016 u126 126)⟩,⟨(R Z826 u79 79),(R u98 Z1840 98),(R Z2962 u123 123),Z4133⟩⟩,⟨⟨Z194,Z1135,(R u43 Z2172 43),Z3328⟩,⟨(R u65 Z450 65),Z1355,Z2474,Z3926⟩,⟨Z713,(R (R Z1630 u31 31) u160 160),(R Z2749 u119 119),Z4035⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),(R u63 Z3025 63),Z4150⟩⟩,⟨⟨Z244,Z1196,Z2242,Z3641⟩,⟨(R u15 Z524 15),Z1402,(R u34 (R u18 Z2551 18) 34),Z3946⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 (R u65 Z1695 65) 98),(R u63 Z2815 63),Z4057⟩,⟨(R Z964 u87 87),(R (R u103 Z2007 103) u119 119),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1037,Z2053,(R Z3199 u190 190)⟩,⟨Z382,Z1259,Z2329,Z3866⟩,⟨Z606,(R Z1495 u95 95),Z2673,Z3990⟩,⟨Z814,(R u34 Z1800 34),(R Z2935 u185 185),Z4086⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1103 82),(R u34 Z2119 34),(R u63 Z3268 63)⟩,⟨Z406,(R u18 Z1299 18),(R u127 (R u103 Z2416 103) 127),Z3913⟩,⟨Z652,Z1534,(R Z2722 u181 181),(R Z4020 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1875 u39 39),Z2971,Z4137⟩⟩,⟨⟨(R u1 Z211 1),Z1148,(R u43 Z2186 43),Z3495⟩,⟨Z488,Z1381,(R Z2485 u128 128),Z3933⟩,⟨Z717,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2755,Z4042⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R u63 (R u43 Z3035 43) 63),Z4154⟩⟩,⟨⟨Z283,Z1222,Z2266,Z3661⟩,⟨(R u43 (R u15 Z530 15) 43),Z1411,(R u98 (R u82 Z2577 82) 98),Z3953⟩,⟨Z777,(R u98 Z1732 98),(R Z2829 u39 39),Z4061⟩,⟨Z970,Z2011,Z3124,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1057,Z2057,(R u63 Z3232 63)⟩,⟨Z391,Z1268,(R u45 Z2333 45),Z3898⟩,⟨(R Z614 u92 92),Z1500,Z2681,Z4006⟩,⟨Z818,(R u98 Z1826 98),Z2946,Z4094⟩⟩,⟨⟨Z172,(R u82 Z1113 82),(R u98 Z2151 98),(R u63 Z3272 63)⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R (R Z2458 u47 47) u176 176),(R Z3917 u126 126)⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1549 u126 126),Z2732,(R Z4027 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1903 u109 109),Z3001,Z4141⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1154 u31 31) u151 151),(R (R (R u43 Z2196 43) u47 47) u171 171),Z3521⟩,⟨Z501,(R (R Z1391 u92 92) u123 123),Z2499,Z3937⟩,⟨Z721,Z1659,Z2783,Z4046⟩,⟨Z934,(R u103 Z1986 103),Z3087,Z4158⟩⟩,⟨⟨(R Z296 u66 66),Z1226,(R Z2270 u107 107),Z3670⟩,⟨(R (R Z560 u79 79) u107 107),Z1464,Z2594,Z3957⟩,⟨(R u15 Z781 15),(R u98 Z1739 98),Z2897,Z4065⟩,⟨(R u18 Z985 18),(R Z2034 u39 39),(R u63 Z3128 63),(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1009 82),(R u103 Z2043 103),(R u63 Z3139 63)⟩,⟨(R u15 Z314 15),(R Z1231 u87 87),(R u45 Z2286 45),Z3773⟩,⟨Z575,Z1478,Z2630,(R Z3982 u87 87)⟩,⟨(R u15 Z786 15),(R u43 Z1754 43),(R (R Z2907 u119 119) u128 128),Z4073⟩⟩,⟨⟨(R u65 Z115 65),(R Z1072 u87 87),(R u43 Z2080 43),(R u63 Z3241 63)⟩,⟨Z399,Z1280,Z2345,Z3903⟩,⟨(R u15 Z621 15),Z1513,Z2696,Z4013⟩,⟨Z823,(R u98 Z1837 98),(R Z2959 u123 123),Z4100⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),(R u98 Z2160 98),Z3319⟩,⟨(R u65 Z446 65),Z1341,Z2465,Z3923⟩,⟨Z703,Z1622,Z2745,(R Z4032 u87 87)⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R u63 Z3019 63),Z4147⟩⟩,⟨⟨(R u65 Z237 65),Z1190,(R u43 Z2230 43),Z3633⟩,⟨(R u15 Z518 15),Z1399,Z2537,(R Z3943 u87 87)⟩,⟨(R u15 Z729 15),(R u98 (R u65 Z1689 65) 98),(R Z2805 u126 126),Z4051⟩,⟨Z952,(R u103 Z2002 103),Z3111,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1025,(R u103 Z2047 103),(R u127 Z3165 127)⟩,⟨(R (R Z347 u79 79) u87 87),Z1247,(R (R (R u45 Z2299 45) u47 47) u173 173),Z3820⟩,⟨Z598,Z1490,(R (R Z2645 u119 119) u123 123),Z3986⟩,⟨Z795,(R u103 Z1779 103),Z2922,Z4077⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1081 18),(R (R Z2112 u107 107) u109 109),(R u63 Z3265 63)⟩,⟨Z403,(R u18 Z1290 18),(R (R Z2378 u109 109) u126 126),Z3910⟩,⟨(R u45 (R u15 Z633 15) 45),Z1528,Z2703,(R Z4017 u87 87)⟩,⟨(R Z827 u79 79),(R u98 Z1841 98),(R Z2964 u123 123),Z4134⟩⟩,⟨⟨(R u1 Z205 1),Z1139,(R u43 Z2173 43),Z3488⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u155 155),Z2479,Z3927⟩,⟨Z714,(R (R Z1631 u31 31) u160 160),(R Z2750 u119 119),Z4036⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R u63 Z3029 63),(R Z4151 u126 126)⟩⟩,⟨⟨Z275,Z1199,Z2261,Z3642⟩,⟨(R u43 (R u15 Z525 15) 43),Z1404,(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),(R u63 Z2817 63),Z4058⟩,⟨(R Z965 u87 87),(R (R u103 Z2008 103) u119 119),(R (R Z3121 u92 92) u123 123),(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1038,Z2054,(R Z3200 u190 190)⟩,⟨Z385,Z1262,(R u45 Z2330 45),Z3868⟩,⟨Z609,(R Z1496 u95 95),Z2678,Z3992⟩,⟨Z815,(R u34 Z1801 34),(R Z2938 u185 185),Z4089⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1107 82),(R u34 Z2131 34),(R u63 Z3269 63)⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),Z2435,Z3914⟩,⟨(R (R Z666 u79 79) u109 109),Z1538,(R Z2724 u181 181),(R Z4021 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1881 103),Z2989,Z4138⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1150 u31 31) u151 151),(R (R (R u43 Z2191 43) u47 47) u171 171),Z3496⟩,⟨Z491,(R (R Z1388 u92 92) u95 95),(R Z2486 u128 128),Z3934⟩,⟨Z718,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2767,Z4043⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),(R u63 Z3036 63),Z4155⟩⟩,⟨⟨Z287,Z1223,Z2267,Z3663⟩,⟨(R u43 (R u15 Z531 15) 43),Z1412,(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨(R u15 Z778 15),(R u98 Z1735 98),Z2859,Z4062⟩,⟨(R u18 Z971 18),Z2025,(R u63 Z3125 63),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1058,Z2063,(R u63 Z3233 63)⟩,⟨Z392,Z1271,(R u45 Z2335 45),Z3899⟩,⟨(R Z615 u92 92),Z1502,Z2682,Z4008⟩,⟨Z819,(R u98 Z1827 98),Z2947,Z4095⟩⟩,⟨⟨Z175,(R u82 Z1114 82),(R u98 Z2152 98),(R u63 Z3273 63)⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),(R (R Z2459 u47 47) u176 176),Z3918⟩,⟨Z671,(R Z1550 u126 126),Z2733,(R Z4028 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),Z3007,Z4142⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1155 u31 31) u151 151),Z2223,Z3553⟩,⟨(R Z509 u66 66),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2511,Z3938⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2789,Z4047⟩,⟨Z935,(R u103 Z1989 103),(R Z3092 u188 188),Z4159⟩⟩,⟨⟨(R Z298 u66 66),Z1227,(R Z2271 u107 107),Z3690⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1469 u31 31) u157 157),(R Z2616 u179 179),Z3958⟩,⟨(R u15 Z782 15),(R u98 Z1740 98),Z2898,Z4066⟩,⟨(R u82 Z997 82),(R u103 Z2039 103),(R u63 Z3135 63),(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1012 82),(R u103 Z2044 103),(R u63 (R u45 Z3140 45) 63)⟩,⟨(R u15 Z317 15),Z1235,(R u45 Z2294 45),Z3774⟩,⟨Z592,Z1479,Z2636,Z3983⟩,⟨(R u15 Z787 15),(R u43 Z1766 43),(R (R Z2909 u119 119) u128 128),Z4074⟩⟩,⟨⟨(R u65 Z116 65),(R Z1075 u87 87),(R u45 Z2083 45),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191)⟩,⟨Z400,Z1282,Z2368,Z3904⟩,⟨(R u45 (R u15 Z622 15) 45),Z1515,Z2697,Z4014⟩,⟨(R Z824 u79 79),(R u98 Z1838 98),(R Z2960 u123 123),(R Z4101 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1126,(R u98 Z2161 98),Z3325⟩,⟨(R u65 Z447 65),Z1344,Z2468,Z3924⟩,⟨Z704,(R (R Z1628 u31 31) u160 160),(R Z2747 u119 119),(R (R Z4033 u87 87) u126 126)⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R u63 Z3023 63),Z4148⟩⟩,⟨⟨(R u65 Z238 65),Z1191,(R u43 Z2231 43),Z3635⟩,⟨(R u43 (R u15 Z519 15) 43),Z1400,Z2538,Z3944⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1692 65) 98),(R u63 Z2808 63),Z4052⟩,⟨Z953,(R (R u103 Z2005 103) u119 119),(R (R Z3118 u123 123) u128 128),(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1027,Z2051,(R (R Z3175 u109 109) u126 126)⟩,⟨Z353,Z1248,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3848⟩,⟨Z600,Z1492,(R (R Z2646 u119 119) u123 123),Z3987⟩,⟨Z796,(R u103 Z1791 103),(R Z2933 u185 185),(R Z4078 u126 126)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1087 18),(R (R Z2116 u107 107) u109 109),(R u63 Z3266 63)⟩,⟨Z404,(R u18 Z1293 18),(R (R Z2379 u109 109) u126 126),Z3911⟩,⟨(R u45 (R u15 Z634 15) 45),Z1529,Z2706,(R Z4018 u87 87)⟩,⟨(R Z828 u79 79),Z1852,Z2965,Z4135⟩⟩,⟨⟨(R u1 Z206 1),Z1142,(R u43 Z2174 43),Z3489⟩,⟨Z455,(R (R Z1366 u31 31) u155 155),(R Z2482 u128 128),Z3931⟩,⟨Z715,Z1646,(R Z2752 u119 119),Z4037⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R u63 (R u43 Z3030 43) 63),(R Z4152 u126 126)⟩⟩,⟨⟨Z277,Z1200,Z2262,Z3644⟩,⟨(R u43 Z528 43),Z1406,(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1730 98),(R u63 Z2821 63),Z4059⟩,⟨(R Z966 u87 87),(R (R u103 Z2009 103) u119 119),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z966 u87 87)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1039,Z2055,(R Z3201 u190 190)⟩,⟨Z387,Z1264,(R u45 Z2331 45),Z3895⟩,⟨(R Z612 u92 92),(R Z1497 u95 95),Z2679,Z3999⟩,⟨Z816,(R u34 Z1802 34),Z2943,Z4090⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1108 82),(R u98 Z2145 98),(R u63 Z3270 63)⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),Z2448,Z3915⟩,⟨(R (R Z667 u79 79) u109 109),Z1540,(R Z2726 u181 181),(R Z4025 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1882 103),Z2994,Z4139⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1151 u31 31) u151 151),(R (R (R u43 Z2193 43) u47 47) u171 171),Z3498⟩,⟨Z497,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2487 u128 128),Z3935⟩,⟨Z719,(R (R Z1656 u95 95) u128 128),Z2776,Z4044⟩,⟨Z917,(R u98 Z1950 98),(R u63 (R u43 Z3037 43) 63),Z4156⟩⟩,⟨⟨Z288,Z1224,Z2268,Z3665⟩,⟨Z541,Z1413,(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨(R u15 Z779 15),(R u98 Z1736 98),Z2869,Z4063⟩,⟨(R u18 Z972 18),Z2028,(R u63 Z3126 63),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1059,Z2064,(R u63 Z3234 63)⟩,⟨Z395,Z1273,(R u45 Z2337 45),(R Z3900 u87 87)⟩,⟨(R Z616 u92 92),Z1503,Z2690,Z4009⟩,⟨Z820,(R u98 Z1828 98),Z2948,Z4096⟩⟩,⟨⟨Z184,(R u82 Z1115 82),(R u98 Z2154 98),(R u63 Z3274 63)⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R (R Z2460 u47 47) u176 176),Z3920⟩,⟨Z698,(R Z1551 u126 126),Z2734,(R Z4029 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),(R Z3012 u126 126),Z4144⟩⟩,⟨⟨(R u65 Z231 65),Z1182,(R u43 Z2224 43),Z3560⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),Z2512,(R Z3939 u126 126)⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),Z2795,Z4048⟩,⟨Z937,(R u103 Z1995 103),(R Z3093 u188 188),Z4160⟩⟩,⟨⟨Z300,Z1228,(R Z2273 u107 107),Z3691⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1470 u31 31) u157 157),(R Z2620 u179 179),Z3959⟩,⟨(R u15 Z783 15),(R u98 Z1742 98),Z2901,Z4070⟩,⟨(R u82 Z999 82),(R u103 Z2040 103),(R u63 (R u45 Z3136 45) 63),(R u82 Z999 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
