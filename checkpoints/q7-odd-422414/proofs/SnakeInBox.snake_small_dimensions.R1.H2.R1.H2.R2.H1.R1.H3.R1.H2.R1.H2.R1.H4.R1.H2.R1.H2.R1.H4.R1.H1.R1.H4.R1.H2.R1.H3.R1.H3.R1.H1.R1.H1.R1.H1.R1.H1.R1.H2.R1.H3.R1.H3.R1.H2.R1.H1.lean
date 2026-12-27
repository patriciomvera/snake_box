import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030800529) (lf 1761367) (lf 3227973)) (node (lf 1237015) (lf 8120639541) (lf 6376087631) (lf 83572547584016)) (node (lf 18144022470673) (lf 56630687899719) (lf 129758144315562) (lf 100067235512366)) (node (lf 32438747504683) (lf 114912858300615) (lf 3227907) (lf 16108044394))) (node (node (lf 1400973) (lf 133603213631667) (lf 1777753) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 133606435250403) (lf 10200793112)) (node (lf 319523) (lf 7047028807) (lf 16175177905) (lf 15033909306)) (node (lf 15772115115) (lf 114912858284177) (lf 3375389) (lf 15772115115))) (node (node (lf 17043571204103) (lf 12685090997) (lf 1794139) (lf 3457383)) (node (lf 50029859659795) (lf 4094124061) (lf 1612345298024710182) (lf 113260167282716)) (node (lf 56628540203047) (lf 120410416455883) (lf 2007157) (lf 16107814990)) (node (lf 12684992653) (lf 63228026200147) (lf 3162411) (lf 12684992653))) (node (node (lf 7674566190327676371080) (lf 101717107957911) (lf 6241869901) (lf 3375481)) (node (lf 6936696433977169445004) (lf 3825606689) (lf 136904835915945) (lf 827422)) (node (lf 3825606697) (lf 7315496973) (lf 136904835801273) (lf 15436873830)) (node (lf 96768768688270) (lf 1744981) (lf 3506487) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 12617996333166656897046) (lf 3162439)) (node (lf 47832447000599) (lf 101717107974297) (lf 6375989279) (lf 100065222246416)) (node (lf 2214846481) (lf 98530627489893313900199942) (lf 7315742797) (lf 12214362166)) (node (lf 10994520702001000833058) (lf 114363102478534) (lf 3326211) (lf 10994520702001000833058))) (node (node (lf 1663119) (lf 1482805) (lf 123709622509781) (lf 3391835)) (node (lf 119307280507017) (lf 103916399648923) (lf 827491) (lf 117657945423896)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 1085497268139327664) (lf 16107651130)) (node (lf 4094009387) (lf 123709085556881) (lf 3473695) (lf 4094009387))) (node (node (lf 25840603750407) (lf 16443220149) (lf 12765570287955625000986) (lf 3342697)) (node (lf 14698127515) (lf 499765) (lf 127558852821190) (lf 15369207836)) (node (lf 88859811120682653817520134) (lf 14698520779) (lf 8121131061) (lf 15034138710)) (node (lf 1433647) (lf 63228026183699) (lf 3408175) (lf 1433647))) (node (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 123709890977997) (lf 3219847)) (node (lf 8117414155484147122316) (lf 175925618933792) (lf 1925227) (lf 1966110)) (node (lf 11879653543) (lf 14832771277) (lf 208914994790492) (lf 16644833400)) (node (lf 3288719405) (lf 6241853525) (lf 3473723) (lf 3288719405)))) (node (node (node (lf 4765048839) (lf 63225610002451) (lf 119311441748119) (lf 3408207)) (node (lf 47830836371463) (lf 136901614297241) (lf 15101304993) (lf 119856431841296)) (node (lf 2214797329) (lf 127008023060679) (lf 132507057873069) (lf 15033876534)) (node (lf 11745468587) (lf 113813011087502) (lf 3514795) (lf 11745468587))) (node (node (lf 909820593553129612) (lf 4094107701) (lf 136904298930391) (lf 3514795)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 1876195) (lf 126454038577176)) (node (lf 1482925) (lf 15638077641) (lf 1666395641519816754) (lf 1966147)) (node (lf 7315365933) (lf 132506252353681) (lf 3195173) (lf 7315365933))) (node (node (lf 9961593105863934074886) (lf 31339772796951) (lf 121510733439131) (lf 3309933)) (node (lf 1286173) (lf 103916399665309) (lf 1908841) (lf 286750)) (node (lf 127005875364007) (lf 15772278987) (lf 1117027413064843444) (lf 15034171482)) (node (lf 25841409253391) (lf 120410953392339) (lf 3522863) (lf 25841409253391))) (node (node (lf 5570224147) (lf 3825655861) (lf 123709890928797) (lf 3539325)) (node (lf 18144022421519) (lf 811075) (lf 1630362445917470794) (lf 12482723875)) (node (lf 12416589993) (lf 15906480269) (lf 3129438) (lf 1966181)) (node (lf 3288670225) (lf 16443416787) (lf 3408193) (lf 3288670225)))) (node (node (node (lf 109962438246537) (lf 92487031319405306755432466) (lf 118761685926038) (lf 3342673)) (node (lf 12215058583) (lf 1531963) (lf 63229100089443) (lf 128652524994576)) (node (lf 123705863905425) (lf 126458200129735) (lf 1080994218402152620) (lf 16107618358)) (node (lf 15772000427) (lf 132505178595533) (lf 3211543) (lf 15772000427))) (node (node (lf 13758603405) (lf 12416622771) (lf 136903762043033) (lf 3342691)) (node (lf 32437673631771) (lf 102816283967642) (lf 1892455) (lf 10469228572)) (node (lf 30239724216359) (lf 50033081294923) (lf 134156727894226) (lf 15034073166)) (node (lf 11611234445) (lf 8855446076609772716176) (lf 3326245) (lf 11611234445))) (node (node (lf 13892968591) (lf 1396146674501828630) (lf 120960977551514) (lf 3391859)) (node (lf 121508719730843) (lf 103916332482716) (lf 13282196222757233557544) (lf 13825064990)) (node (lf 126456052433063) (lf 6241755211) (lf 1693419988130136120) (lf 16107913306)) (node (lf 1360112928808026126) (lf 119861130461395) (lf 3309875) (lf 1360112928808026126))) (node (node (lf 99516339658901) (lf 8120639543) (lf 1008927827197264028) (lf 3441023)) (node (lf 10551960966121102950414) (lf 1745101) (lf 130307900137643) (lf 15435874339)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 16644964576) (lf 16644874360)) (node (lf 97318524493969) (lf 16443482325) (lf 3522881) (lf 97318524493969))))) (node (node (node (node (lf 1161964990027153414) (lf 1080961229026328744) (lf 48934106587207) (lf 3260741)) (node (lf 17044108140563) (lf 3825541145) (lf 6376087583) (lf 85771570872336)) (node (lf 2214846493) (lf 56630687948871) (lf 1062978719843958954) (lf 15033810990)) (node (lf 58827026571307) (lf 114912858300559) (lf 3260675) (lf 136355146301546))) (node (node (lf 1663117) (lf 102266796671155) (lf 66526426882133) (lf 3490135)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 128658297356515) (lf 100065759117336)) (node (lf 352291) (lf 7047094345) (lf 16175145137) (lf 12483076154)) (node (lf 1053944579064430763) (lf 132506252353743) (lf 3359007) (lf 1053944579064430763))) (node (node (lf 25840603766799) (lf 12416622741) (lf 51133398278219) (lf 3539303)) (node (lf 50031738740763) (lf 499771) (lf 128108608643271) (lf 119857237147676)) (node (lf 56628003266567) (lf 129206509478091) (lf 8121131123) (lf 133054732320846)) (node (lf 15906349229) (lf 63228026216531) (lf 3244331) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 100617327796375) (lf 6241869853) (lf 3424633)) (node (lf 8117288054694580748428) (lf 175925887434800) (lf 8855486620552901755048) (lf 1875998)) (node (lf 3288670217) (lf 14027432139) (lf 1121530463204868280) (lf 15705309290)) (node (lf 96768768655502) (lf 5973385299) (lf 3522871) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 63225878454323) (lf 12617996333166656798742) (lf 3211591)) (node (lf 30238650327059) (lf 136901614297269) (lf 15101305049) (lf 102264245534736)) (node (lf 18143888220177) (lf 98531217785703672605851654) (lf 7315742765) (lf 113261912113206)) (node (lf 10994736874783114616866) (lf 936862535504150670) (lf 3350935) (lf 10994736874783114616866))) (node (node (lf 1400987) (lf 3825639475) (lf 136903762043093) (lf 3490139)) (node (lf 119307280490633) (lf 103916399583387) (lf 860261) (lf 119856968712216)) (node (lf 1417385) (lf 15638012103) (lf 1990771) (lf 136351925076026)) (node (lf 7315234859) (lf 132505178579089) (lf 3490079) (lf 7315234859))) (node (node (lf 43432789794823) (lf 16443154581) (lf 12765570287955624935450) (lf 3391851)) (node (lf 120409073885339) (lf 4094009373) (lf 127558852821158) (lf 128653330300956)) (node (lf 100617059377319) (lf 15772262603) (lf 136905641320629) (lf 14362124374)) (node (lf 26941189349415) (lf 102157552558725185994768402) (lf 3440943) (lf 26941189349415))) (node (node (lf 1812111379) (lf 101167352037526) (lf 123709890977949) (lf 3375485)) (node (lf 8117414157133615890572) (lf 581699) (lf 59930565173323) (lf 16241279006)) (node (lf 12416524455) (lf 15906513101) (lf 208914994790460) (lf 15435874405)) (node (lf 3288719401) (lf 7852433429) (lf 3522875) (lf 3288719401)))) (node (node (node (lf 92919001391241) (lf 63225878437907) (lf 119311441649815) (lf 3457359)) (node (lf 47832447049751) (lf 136901614280857) (lf 15101206689) (lf 15033565200)) (node (lf 88521223381137) (lf 127008023109831) (lf 130307900154029) (lf 12214640694)) (node (lf 129204361732267) (lf 1712209) (lf 3547567) (lf 129204361732267))) (node (node (lf 10537279629) (lf 7852204085) (lf 123709622509721) (lf 3162467)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 1908965) (lf 128653061865496)) (node (lf 1876149) (lf 14027399305) (lf 1666395641519685682) (lf 16643981379)) (node (lf 7315234829) (lf 8855446076609906966728) (lf 3227941) (lf 7315234829))) (node (node (lf 11745239183) (lf 31339772698647) (lf 120960977617098) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 66527500755017) (lf 11677319198)) (node (lf 100067236446375) (lf 15772377291) (lf 2039929) (lf 14630559834)) (node (lf 1360113478899417126) (lf 133605092925651) (lf 3211569) (lf 1360113478899417126))) (node (node (lf 3422773267) (lf 66524279136309) (lf 123709890863261) (lf 3359103)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 13825064995)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 2040049) (lf 1966309)) (node (lf 11215841098488869093392) (lf 14295916693) (lf 3440961) (lf 11215841098488869093392)))) (node (node (node (lf 109962438312073) (lf 102816619602099) (lf 972895731106496662) (lf 3162451)) (node (lf 14362542231) (lf 33539064487979) (lf 106993846205060452603936802) (lf 16107307024)) (node (lf 123156108116120) (lf 1646665) (lf 1067481769849749676) (lf 136351656640566)) (node (lf 12550791339) (lf 114912858316945) (lf 3375385) (lf 12550791339))) (node (node (lf 95118293082253) (lf 12685058227) (lf 123709622493337) (lf 3359079)) (node (lf 50029859676187) (lf 1548349) (lf 1612345848116297798) (lf 10469269532)) (node (lf 56628003282983) (lf 58829979639883) (lf 134156727894194) (lf 13825253454)) (node (lf 15906218155) (lf 1728595) (lf 3162407) (lf 15906218155))) (node (node (lf 114908697043081) (lf 1396146674501730326) (lf 120410617757850) (lf 3424627)) (node (lf 121508719763613) (lf 103915929829532) (lf 132506789404873) (lf 14362001438)) (node (lf 1384489) (lf 6241787981) (lf 1693419987324829752) (lf 136354072559706)) (node (lf 97318524477583) (lf 133055269994707) (lf 3359031) (lf 97318524477583))) (node (node (lf 117108525703317) (lf 66524279136297) (lf 995415378645057692) (lf 3473791)) (node (lf 10551960965571011592206) (lf 125358554317000) (lf 129207851638955) (lf 15704342563)) (node (lf 15637749897) (lf 12322848423588720623630) (lf 3162371) (lf 128658296356966)) (node (lf 132503030849705) (lf 14832803989) (lf 3547567) (lf 132503030849705))))) (node (node (node (node (lf 1006706695) (lf 1466419) (lf 47834326425623) (lf 3293509)) (node (lf 30238650343447) (lf 8120639529) (lf 6376054863) (lf 9663922192)) (node (lf 18144022437905) (lf 47834057990151) (lf 129207784521898) (lf 16107552814)) (node (lf 58827831877675) (lf 114912858267791) (lf 3285391) (lf 16242311282))) (node (node (lf 1269903) (lf 133053122248883) (lf 66526426882121) (lf 3539287)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 133056343867619) (lf 102264782405656)) (node (lf 417827) (lf 7047159881) (lf 132506789224625) (lf 126456320278586)) (node (lf 1417261) (lf 123709085573265) (lf 3408159) (lf 1417261))) (node (node (lf 43432789811215) (lf 16443187381) (lf 51133398278171) (lf 3211625)) (node (lf 10404369013426366930962) (lf 4094124077) (lf 128108608413863) (lf 15033663516)) (node (lf 56628540137479) (lf 13893214411) (lf 7852679253) (lf 136353267253326)) (node (lf 15906218125) (lf 50033618214931) (lf 3309867) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 101167352135846) (lf 12839352759550854397980) (lf 3449251)) (node (lf 8117414157133615939732) (lf 175925887434784) (lf 9150634525732254580904) (lf 15435874334)) (node (lf 7046832169) (lf 14832738507) (lf 7852630109) (lf 1966304)) (node (lf 96218677297294) (lf 6241820755) (lf 3359035) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 32439284424723) (lf 12617996332616565440534) (lf 3162443)) (node (lf 47830836371475) (lf 101717107875993) (lf 123709890961569) (lf 9664225296)) (node (lf 2214830105) (lf 118211393167559) (lf 13429720636300764741676) (lf 117659958689846)) (node (lf 10994736881380184383522) (lf 114363102478478) (lf 3449251) (lf 10994736881380184383522))) (node (node (lf 1663131) (lf 4094074931) (lf 119311441764505) (lf 3244381)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 893029) (lf 15033630744)) (node (lf 1482921) (lf 13490512009) (lf 64329148424243) (lf 14630469699)) (node (lf 4094042157) (lf 123709085524113) (lf 3522847) (lf 4094042157))) (node (node (lf 43433863536647) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3457387)) (node (lf 14698373275) (lf 499757) (lf 127558852591782) (lf 16107405340)) (node (lf 127005338443943) (lf 129207314800843) (lf 134706483601589) (lf 16107880534)) (node (lf 26941189349391) (lf 102158438002440724053245970) (lf 3457327) (lf 26941189349391))) (node (node (lf 1812127763) (lf 100617260679318) (lf 121510733455517) (lf 3391869)) (node (lf 18144022454295) (lf 614467) (lf 59930564976683) (lf 16643981342)) (node (lf 11342766217) (lf 15906611405) (lf 208914994659388) (lf 15436914790)) (node (lf 3288719377) (lf 14564368595) (lf 3350935) (lf 3288719377)))) (node (node (node (lf 110511187435657) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3490127)) (node (lf 84023517546404981246148614) (lf 1116994424628740264) (lf 1013430876934635680) (lf 9664503824)) (node (lf 123705863938201) (lf 117661570236615) (lf 132507057627309) (lf 126456051843126)) (node (lf 12550774955) (lf 1513254010118275088) (lf 3383707) (lf 12550774955))) (node (node (lf 11611021453) (lf 4094074901) (lf 136903762043081) (lf 3228003)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 1941733) (lf 16107372568)) (node (lf 125356406571176) (lf 15638143177) (lf 1666395090623021106) (lf 117661569302606)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 3260709) (lf 11879686315))) (node (node (lf 13892722831) (lf 30239992635415) (lf 990912328639266970) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 103916332548268) (lf 66527500754985) (lf 12214255646)) (node (lf 126455515512999) (lf 1053962173398221003) (lf 1693419988130267224) (lf 126458467762266)) (node (lf 1360113478899417102) (lf 133605361361107) (lf 3162419) (lf 1360113478899417102))) (node (node (lf 5570256915) (lf 3825655849) (lf 1008927827197329612) (lf 3383707)) (node (lf 10551960966121102983190) (lf 1679561) (lf 1630362445917274154) (lf 14630469667)) (node (lf 15637815465) (lf 1695823) (lf 2040033) (lf 16241279077)) (node (lf 97318524526737) (lf 14832836821) (lf 3473729) (lf 97318524526737)))) (node (node (node (lf 1171597) (lf 133602945179827) (lf 118761685827734) (lf 3293523)) (node (lf 14362787991) (lf 33539064487963) (lf 106994141352965631956762658) (lf 136349106503696)) (node (lf 123156108116112) (lf 5436416071) (lf 1080994217999302828) (lf 113262180548666)) (node (lf 129205167055019) (lf 123709085573321) (lf 3490073) (lf 129205167055019))) (node (node (lf 112710479126669) (lf 12148170901) (lf 123709622395033) (lf 3408231)) (node (lf 50031738724379) (lf 4094124085) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 56628540153895) (lf 12175328513094859710530) (lf 134156727763122) (lf 126457662455886)) (node (lf 12685025453) (lf 50033618231379) (lf 3211559) (lf 12685025453))) (node (node (lf 114910844559497) (lf 1396146124410372118) (lf 1810525) (lf 3539315)) (node (lf 121508719730837) (lf 4094107681) (lf 132506789404841) (lf 14630469662)) (node (lf 3288670247) (lf 7315529805) (lf 16712114361) (lf 1835109)) (node (lf 792729753094504590) (lf 133055538430163) (lf 3424567) (lf 792729753094504590))) (node (node (lf 116560313385109) (lf 66524279136281) (lf 1008927826794610844) (lf 3506559)) (node (lf 1318945) (lf 1630279) (lf 129758144512202) (lf 1966115)) (node (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 3187075) (lf 16108011622)) (node (lf 132503030849681) (lf 16443416725) (lf 3178821) (lf 132503030849681))))) (node (node (node (node (lf 1543626759) (lf 32439284441139) (lf 12617996333166656897094) (lf 3342661)) (node (lf 47830836387863) (lf 8120639513) (lf 6376054815) (lf 9663963152)) (node (lf 2214846489) (lf 56630151012359) (lf 1941613) (lf 102266795671606)) (node (lf 58827831894059) (lf 113813078204559) (lf 3293443) (lf 16644964472))) (node (node (lf 1400975) (lf 133053390684339) (lf 66526426882073) (lf 3359067)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 133056612303075) (lf 113259898847256)) (node (lf 811043) (lf 14027399367) (lf 16174948529) (lf 128655343566906)) (node (lf 3288703019) (lf 132505178595473) (lf 3440927) (lf 3288703019))) (node (node (lf 43433863553039) (lf 12685058197) (lf 12765570287955625001034) (lf 3309929)) (node (lf 12550643867) (lf 4094124061) (lf 127008828350631) (lf 10469810204)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 7852679221) (lf 119861129461846)) (node (lf 8707709976289488486540) (lf 63227757748243) (lf 3359023) (lf 8707709976289488486540))) (node (node (lf 7674638256168252850312) (lf 101167352135830) (lf 123709890978005) (lf 3187075)) (node (lf 8117414157133615939724) (lf 175925887369248) (lf 9150666052578913616040) (lf 15704342558)) (node (lf 7046897705) (lf 15906480331) (lf 7852630077) (lf 16242180210)) (node (lf 1450033) (lf 7852433491) (lf 3391803) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 63225878470707) (lf 119311441748167) (lf 3342667)) (node (lf 30238650327047) (lf 136901614297257) (lf 15101305041) (lf 113259361976336)) (node (lf 2214830097) (lf 127007486189767) (lf 132507057873101) (lf 119858981978166)) (node (lf 102816082665643) (lf 114363102445710) (lf 3482023) (lf 102816082665643))) (node (node (lf 1663147) (lf 7852171315) (lf 123709622509769) (lf 3318163)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 958565) (lf 10201374744)) (node (lf 1876137) (lf 14564335817) (lf 1666395641519816786) (lf 1835075)) (node (lf 7315267629) (lf 132505178546321) (lf 3178789) (lf 7315267629))) (node (node (lf 43433863667727) (lf 1499191) (lf 121510733439179) (lf 3244397)) (node (lf 119859250954395) (lf 499741) (lf 127008761233574) (lf 136349911810076)) (node (lf 127005875314855) (lf 14698537163) (lf 1103514964915290292) (lf 136353804124246)) (node (lf 26941189316623) (lf 102158438020455122562727954) (lf 3506479) (lf 26941189316623))) (node (node (lf 3422740499) (lf 1515577) (lf 121510733389981) (lf 3416479)) (node (lf 18144022454287) (lf 680003) (lf 58830516477995) (lf 12214255651)) (node (lf 15637749927) (lf 14832738445) (lf 208914457788476) (lf 15704342629)) (node (lf 3288702993) (lf 14832804051) (lf 3375425) (lf 3288702993)))) (node (node (node (lf 110512261243017) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3211601)) (node (lf 118209782161559) (lf 1116994424494424216) (lf 1859683) (lf 126453501706256)) (node (lf 123705863938193) (lf 126457663258823) (lf 1080994218402152652) (lf 128655075131446)) (node (lf 129205167038635) (lf 123709085573325) (lf 3244303) (lf 129205167038635))) (node (node (lf 13758505101) (lf 7852236853) (lf 119311441666201) (lf 3309923)) (node (lf 1269787) (lf 846779546229620890) (lf 2007269) (lf 136349643374616)) (node (lf 1368103) (lf 1663051) (lf 133605898215603) (lf 119860592590926)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 3309861) (lf 12684992683))) (node (node (lf 113811198713999) (lf 1396146674501828646) (lf 120960977617050) (lf 3359091)) (node (lf 121506840682651) (lf 103916332548252) (lf 13282128667113555558440) (lf 12482723870)) (node (lf 126456052383911) (lf 5436448843) (lf 1693419988130267192) (lf 128657491050586)) (node (lf 1360113478899384334) (lf 133605361377491) (lf 3277107) (lf 1360113478899384334))) (node (node (lf 5570453523) (lf 3825655833) (lf 1008927827197329564) (lf 3408255)) (node (lf 10551960966121102983182) (lf 1745097) (lf 1630361895557480490) (lf 1835043)) (node (lf 12416524425) (lf 43435743043599) (lf 1974497) (lf 16643981413)) (node (lf 132503030849709) (lf 16443449557) (lf 3506497) (lf 132503030849709)))) (node (node (node (lf 1269901) (lf 133603213615283) (lf 118211594469526) (lf 3342675)) (node (lf 1253401) (lf 33539064422427) (lf 106994141370980030466244642) (lf 85772107743256)) (node (lf 123156108083344) (lf 5973286983) (lf 16175177937) (lf 119859250413626)) (node (lf 15772016811) (lf 132505178595529) (lf 3244315) (lf 15772016811))) (node (node (lf 1171471) (lf 16443154611) (lf 9150593986187708924056) (lf 3424615)) (node (lf 32437673615379) (lf 4094124077) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 30239724199943) (lf 12175328519691929477186) (lf 133605831098546) (lf 128656685744206)) (node (lf 15906250925) (lf 63227757764691) (lf 3309863) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 101717107957927) (lf 6241869909) (lf 3252619)) (node (lf 121508719730829) (lf 4094042145) (lf 136904835915977) (lf 1835038)) (node (lf 3825541159) (lf 7315628109) (lf 136905641238745) (lf 1876192)) (node (lf 96768768688294) (lf 133055538446547) (lf 3473719) (lf 96768768688294))) (node (node (lf 116560313417877) (lf 3825639449) (lf 6376087639) (lf 3539327)) (node (lf 18144022470681) (lf 47834058006599) (lf 129758144512170) (lf 16643981347)) (node (lf 1400875) (lf 12322848423038629232654) (lf 3195139) (lf 136354877866086)) (node (lf 132503030833297) (lf 9003002018649834406036) (lf 3195205) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbea3c4c3d7082d 0xc9c1c6478b865e 0x19d431d478d8722 0x168e33a85a28c77) (w 0x19942e5478f8bde 0x1e4633a85ee8b97 0x3d23c9c78f05cd 0xe6c1c647958186)) (q (w 0x17e62c985f88f2f 0x1e6631f86650b4d 0x16ac17485910bed 0x198e33286628bef) (w 0x30c39045f38be6 0x1e7625084c88f37 0x1c923cfc43705f5 0x15c23d0c7550186))) (q (q (w 0x1e962c887a38cfa 0x1ea607c87a78b56 0x16562ca86730ae1 0x19d42f247ab8cc2) (w 0x181431785b68bcb 0x15623d6c2f30252 0x163c32047af8f56 0x99a3d8c4c10c83)) (q (w 0x1e442e347b382d6 0x1ed61a684528b8f 0x114a3dbc16f09cd 0xd8c3c547b987ae) (w 0xbea3dec38f0f77 0xbea1cdc39b0742 0x1e3418c47bf868a 0x164c2d647c18722)))) (q (q (q (w 0x1f0e0ce81e48b5b 0xac23e2c14103a5 0x164c33f47c78442 0x19542d447c98ae2) (w 0xb0436647cb8b9a 0xb9416086c28f9b 0x1f4604082668f9f 0x3da33cc6790ae1)) (q (w 0x1ef41c847d38186 0xe4401284588f7b 0x1b7a3ebc34f0fab 0x7523ecc7510906) (w 0x1b4c36b87db830e 0x1f7e08486928fbb 0x16bc2eac6670ba9 0x95a3f0c129042e))) (q (q (w 0xb0c17147e384f2 0x1f9e12285508fcb 0x1fa6193832f0839 0x88a3f5c7cb01ed) (w 0x17942f747ed8472 0x1eee1f687ba8fdf 0xbcc316865f0c01 0x544265446588ca)) (q (w 0xb9c3c780f88c03 0x1fc632a86128c5b 0x173c30ac6310c29 0x16362c685dc8b9f) (w 0x1fce336866f0be1 0x189a3fac47f0db9 0x19bc2f346278cea 0x1c7a3fcc5a50fef))))) (q (q (q (q (w 0x19aa3fdc0c70192 0xe7417d46278c4e 0x1ffe18983888ffb 0x178a3fec4690ff9) (w 0x10b43cf47c98f92 0x163e2c785cc8f3f 0xbea2fac5f503ae 0x121c39a4801872e)) (q (w 0x121436d47358db2 0x176a39ac7350912 0x17cc2ac45db8cea 0x176e2ed85ee9007) (w 0x96c2f0c5910bc1 0x199431048058b56 0x972403c5a70c43 0x19ea404c5ab0bc2))) (q (q (w 0x17362b885cd0caa 0x164c2e8480b83ae 0x6460c881e08ba3 0x19b2406c15104d9) (w 0x16442d5480f8cde 0x1c4413c87688b23 0x8642c285d68b57 0x17f417945858b6a)) (q (w 0x4a42c585b88b6b 0x16e601281e48b17 0x63c15a82b104be 0x20461a7845884bf) (w 0x14ea409c4870dbd 0xac1584815896e 0x140240cc2b3102f 0x128427f481b833a)))) (q (q (q (w 0x207e3378628903b 0x1772410c7f10b51 0xa41c445cb8b96 0x1fd436d45dd871e) (w 0x121c24187468feb 0xd3c22947478fea 0x208e0a881e48feb 0xe3418c8825805e)) (q (w 0x1d52413c059071e 0x1e4433948298786 0xb3c339c57105ce 0x17de2fb80f88f23) (w 0x1b9a415c8130e91 0x12643b1482d8932 0x1fa418c767105f 0x12dc29c4833847a))) (q (q (w 0x66c0f048358962 0x1f2c07c483780b2 0x1454294483983ae 0x18c433e45158732) (w 0xb428084a68cfb 0x1b1423187509077 0x6dc0e18500907b 0x12d41b5851c907f)) (q (w 0xbdc17c83b89083 0xb1c0c382a49087 0x211e0f682e8908b 0x17a32dc6650cb5) (w 0x195a424c021004e 0x4c414a46578cea 0x1fcc17246758256 0x12d428d47f38ada)))))) (q (q (q (q (q (w 0x8e412082b29097 0xb943f782a2909b 0x172e2e581d8909f 0x16bc428c6670af5) (w 0x60c429c1290006 0x215e2a186ec90ab 0x76232cc66f0cb1 0x9e43c14859830e)) (q (w 0x7542e382e690b7 0x15f42bd80028b8f 0x15f62a185328af7 0x1ada2e4c66f0b91) (w 0xbea42ec27704f2 0x164c2f5485f873e 0x17ae2a1856c8b27 0x1292430c1410981))) (q (q (w 0x179433544a58962 0x218e15c87208bcb 0x2196015802d0a09 0x219e01380290a09) (w 0x21a639c84890dbd 0x16ba435c7d9069a 0x186e094861b0cce 0x17a4326c6550c99)) (q (w 0x6dc0de81e08bd3 0x21be0b481e090db 0xa92438c20f0545 0x17a60c384f50bd2) (w 0xa82439c66f0c95 0x172432548758b26 0x1836333860c8b93 0x1a6a325c4670ff9)))) (q (q (q (w 0x21de38287fd83da 0x1064186842905f5 0xca418b4879883e 0x107243dc41f0832) (w 0x21fe217887d861a 0x18fa440c3d708b5 0x1ecc0aa463f8cca 0x1ece18983908ccb)) (q (w 0xbea441c0250719 0xfd417d488588d2 0x22261868388910f 0x115a445c3290831) (w 0x1eec20e488d86ca 0x10a421782fa8f77 0x22460958296911f 0x2212449c3ef05f5))) (q (q (w 0xe0420b489588ce 0x20061ce88008703 0x55244bc58f03a9 0x1994136489982d6) (w 0xc42885fc9137 0x83442945fd85e6 0x125c29d420d840e 0x2276110826c90a3)) (q (w 0x128a44fc2210571 0xca418a44a38962 0x11dc17c84789143 0x11e6016839088ef) (w 0x14e2451c3d70831 0xf5422b88a587f2 0x22a61a68388914f 0x1a22445c88b083d))))) (q (q (q (q (w 0x1c0638088ab8086 0x21da2c2c5850251 0x1eb2456c1e703c2 0xa141f583610366) (w 0x3542b6856f0502 0x168433582e501a6 0x223422d40d38bde 0x121c04380f481ab)) (q (w 0xd86110853e8367 0x1eba1f5c66f0b49 0x207c33b45a18a86 0x22be2b88447111b) (w 0x34a458c3390bf9 0x34e08182cf0176 0x22ce19883270999 0xa9245ac4a10a71))) (q (q (w 0xb422948b78ff2 0xb3c17248b988ae 0x200e40182e49177 0xffa28dc36d0a35) (w 0x18a21ffc4150826 0xef42fe43eb87d6 0x19ec2b84629878a 0xbea32ac6550cf7)) (q (w 0x18aa21dc43d0876 0x92415847a58f4a 0x2e407a48bd847e 0x1a04080869e917f) (w 0x230e189841e9183 0x220a437c86f03c9 0x19dc2b84883805a 0x156e3d5855a8cef)))) (q (q (q (w 0x9623d5c2210a75 0x178431147c98f92 0x184e32a86128bc3 0x1ea232ac7a701e9) (w 0xcc01848c5808a 0x23260d0889e918f 0x19da465c16902a9 0x19b6336866f8cde)) (q (w 0x19f62b8867d0c45 0x1e9c3ca48cd8816 0x23463368568919f 0x1c12303c60705e5) (w 0x18c431148d38aee 0x233604988cc8c47 0x15c415385930cfd 0xa8c2f2856e854f))) (q (q (w 0x17ec2f145e5858e 0x105a2fdc25d0bc7 0xc641c448d5862e 0x23660aa826491af) (w 0x132a46dc09301e9 0x237e27088dd829e 0x23862a5821d0a75 0x1ede26487b7099d)) (q (w 0xa942f3c66f0bcd 0x238e12482b28cdf 0x1414472c0270719 0x5bc27148e786a2) (w 0x23ae2a0856c91d3 0xbca476c0c30895 0x8fc2a846058c0a 0x1402477c5390a7e))))))) (q (q (q (q (q (q (w 0x18c431548f191ca 0x23ce066845a8c57 0xa8a47ac09304b1 0x10a446a45e78bce) (w 0x23e601784fc91ef 0x17cc17248fb89fe 0x15c444684488be7 0x23f623387b4911b)) (q (w 0x23e640e84a111f1 0x3da47fc313082d 0x12dc2a74901808a 0x1f9e25b87e68a9f) (w 0x138a2a8c4b70aa1 0x12cc27344e38966 0x147625a851c89cf 0x146228bc4b50a2d))) (q (q (w 0x12cc2724519896a 0x62e091818a89cb 0xcfa26bc4ab09ad 0xbb419e433f85da) (w 0x636091818c867b 0x86226cc4ab09b1 0x49410b4219824a 0x8560928214842f)) (q (w 0xf3a286c4ad0a19 0xbbc1e543cf85de 0xf3617783cc8797 0x5220c4c1230311) (w 0x4840a341498242 0xc2e175830a828f 0x1272184c2eb0611 0x49c24d449d824e)))) (q (q (q (w 0x127e093849e8937 0x1f823cac4830f29 0x48c42a47e1824a 0x22c617688b090ab) (w 0xa314c2ef0c51 0x162400145878b0e 0x15fe2bf80028b13 0xa2c0c5810005)) (q (w 0x16bc09440038b06 0x16be2d881288b07 0x4a22d8c5b30251 0x17fc17941298b6e) (w 0xbce30182f28b67 0x16722b8c67f0ae1 0x199c319459d8c62 0x17fe33386088b6f))) (q (q (w 0x17022ddc6670b75 0x19a42bf45c18cce 0x16be33485ae8aff 0x18d22d9c6690b65) (w 0x197c2c046038cbe 0x16c632f85b08b03 0xbca001c6530005 0x18bc30e42f38ca6)) (q (w 0x161e31785868c13 0x1622302c62f0c09 0xbc424e45898bda 0x126e178849a893b) (w 0x127224fc2f1093d 0x12a424d449d8952 0x127e254849e8937 0x236a253c4b1094d))))) (q (q (q (q (w 0xac41d45ed890e 0x18be24388cc8c3b 0x113420680f306fd 0x19ec40f86210fe2) (w 0x1fb2318c6770cf2 0xb04172426184c2 0x134c26a87ac8c67 0x194e2ca85ee8c6b)) (q (w 0xa8a32fc5870bb1 0x235a333c2c10172 0xfbc45246698682 0x14ec1f8853e8cff) (w 0x20ee166858a8fdb 0x2f42b786270895 0x17f2313c2c708c6 0xba2452c30505fe))) (q (q (w 0x184c1bd48cd8ca6 0x236e2c4861e8c27 0x2142481c3bb0a79 0x141c47d4851840a) (w 0x194e32982e4920b 0x111c29784eb0ad1 0x6ec28e44eb901e 0x13f4484c505120f)) (q (w 0x1f4610287d09217 0xc14486c2ff1161 0x14343028650921f 0x16bc32284d68c0b) (w 0x19463d389008c8b 0x19ca3d3c3bb0831 0x118c22449118586 0xcec45749138176)))) (q (q (q (w 0x24561ee8416915f 0x132248bc64f0a19 0x128448cc31109b6 0x247625088ee9237) (w 0x107248fc4a109f9 0xd641bc4921812e 0x94410a492386b6 0x14bc03b83ca924b)) (q (w 0xd1c27e49278a62 0x32422c49298a1e 0x15aa496c3531257 0xd64278492f8586) (w 0x162c324493186be 0x24d618884169267 0x116249bc0c91101 0x5f249cc0cd06a6))) (q (q (w 0xac282417d8026 0x132a49dc35308b2 0x154249ec4cf0656 0x8ec112493f8492) (w 0x9624a0c2b9056a 0x17bc1744943840a 0x251e06382b4928b 0x101a4a4c0911161)) (q (w 0x118c069494b8606 0xbdc188891481a7 0x253e1ed88b8929b 0xbea4a8c22104c9) (w 0x241a4a9c46f08da 0x241e27e850506da 0x62e2d885c30315 0x89a4aac1530995)))))) (q (q (q (q (q (w 0x255e136826b0472 0x25661e3808d0819 0x10d621a842b05f5 0x1e2e1fa83690f15) (w 0x51a4adc2c305c9 0x196c29741478b7a 0x4c059495d8cf2 0x19f41e1894a92bf)) (q (w 0x252e1b482fa8cfb 0x23624b0c2210565 0x16dc2c149638442 0x259e18984c892cb) (w 0x25a61c4832911ad 0x174a4b5c3ed0f69 0xe420f9c1f30b5e 0x183419e45d380aa))) (q (q (w 0xfc43da433d8b6a 0xa41c7460d87f2 0xc4c4b7c7ff12db 0x25ce4a9845892e3) (w 0x25d62a382090a61 0x25de17b830d1229 0x11624b5c3f512d5 0xd3c3ff49799106)) (q (w 0x25f61dd841e92f7 0x25fe26a813d0979 0x1f824c0c09301f1 0xd9444349838456) (w 0x261e1a8838c930b 0x217a3cbc3430f2d 0xe7c444485f8732 0x51e0ae81469113)))) (q (q (q (w 0x17724c4c5070a51 0x8ec111498b861a 0x224e1b28892931b 0x13da4c7c5d70429) (w 0xfb41ee499182fe 0x132419a87b69327 0x265e16082a4932b 0xbea4ccc16902a5)) (q (w 0xf0c204499b86d6 0x267e1e18406933b 0x200a469c8d30e05 0xc343c448038a86) (w 0x268e2f1825a9343 0x14724d2c4a10f6d 0x7824d3c5510262 0xad24d4c5010a42))) (q (q (w 0xa1c38d49ab8336 0x26be0ce82b8935b 0xae24d8c4a10a09 0xb2417249b38342) (w 0x8cc2b649b58502 0x160a4dbc2c905ca 0x161a4dcc1e903d6 0x11c417d49bb8182)) (q (w 0x9fc17249bd88e6 0x7ac09442bd857a 0x8ec15c49bf83d2 0x76c4cc49c1856a) (w 0xfdc1f6853883b7 0x270e16185ea9333 0x7824ccc4a11331 0x1641c849c583ee))))) (q (q (q (q (w 0x27261f683d8938f 0x272e437815703c9 0x55a442c3f51109 0x128448449cd82de) (w 0x5340ef4909923e 0x274618782fa939f 0x1f6420a802508b5 0x274e43483871056)) (q (w 0x17bc32b85350ecd 0xa5c2b9887705c6 0xb6c0958019015e 0x89c15a82bb023a) (w 0x9bc11c82051066 0x1c44418826b04da 0xeec20781410a0a 0x1c0c25283ef12a6))) (q (q (w 0x164440845908b6 0x1d7c0138055004a 0xe1c18681370fb2 0x20ac43483130ec2) (w 0x1541c6411d93a6 0xbec1fa8456870f 0x1e2c01284549067 0x274e1a783890722)) (q (w 0x21a4415875f082e 0x141c27949d58fb2 0x27661b588e693af 0x20ac3af830d05f6) (w 0x276e435886909fa 0xdac420888905f5 0x14140dd89db1152 0xf5c1e884a509fa)))) (q (q (q (w 0x1f64434882b0ebe 0x274c47f48a990d6 0x21a4415875f0626 0x14a43b249db8fb2) (w 0x277e1b4888293bb 0x27861a080d508a6 0x17924f1c7d910d2 0x33428087210a0e)) (q (w 0x2dc36282050056 0x220422e846d0a7a 0x1f6443587b50c1a 0x275418689e305f6) (w 0x17963af882b10d2 0x1794251867f0fe9 0x1f643af89e305f6 0x21a44ea830d13b6))) (q (q (w 0xb1c36245e59056 0x183622e846d0ada 0x1b123dac5730ec9 0x2dc05c845508da) (w 0x82c26a861a93c7 0xa8c25d8927030a 0x164c31d8657054a 0x1b14338866b058e)) (q (w 0x1104409846d0c1a 0xf8437b875d0fb2 0x1ed43b487f50a86 0xd3c479872113c6) (w 0x1d843ec87631062 0x21a44ea82fd13b6 0xf8636f85e50ece 0x21ac282802b08b5)))))))) (q (q (q (q (q (q (q (w 0x179425287d907c2 0x278417d43e193b6 0x1d7c4ea830d07c2 0xf8641587d910d2) (w 0x75226ac1cb09e5 0xe643b245e58ba2 0xf841e882fb10d2 0x25e43af87d91056)) (q (w 0x1f52306c7d910d2 0x20ac434860d061a 0xe7c3b2460d8fb2 0xd3c306439f85f6) (w 0x218a306c7d910d2 0x14d40bf8187040a 0x18f42e8865903b2 0x1d9c1dd84bd0c86))) (q (q (w 0x20c43b1860d08a2 0x1f641f083d71152 0x2772228c7611056 0x174426881d703ce) (w 0x1c0c1b6864308a2 0x47402c82fb0982 0xe3417e830d007e 0x1d8445488310712)) (q (w 0xf5c434875f0ffe 0x1834227882b07a2 0xe7a08ec7d907c2 0xf841e8860d06d2) (w 0x4743af87d91056 0x8ec16d411d90d2 0x252a1f0c1bd073f 0x114622d845907de)))) (q (q (q (w 0x8fc111460d864e 0xe3a30dc53f0a72 0x142c2b5463b8f76 0x190e1eb853e8c7b) (w 0xf5c29c823f0a7d 0x6a60d488528caf 0xf5c32b82230a7d 0x19c60cd89408caf)) (q (w 0x106406a83291065 0x5441354703883e 0xc4c01789ca8f77 0x54a3eac38f071a) (w 0x1f6626484cf02de 0x1fd6160810f05cd 0x1d94409c3a70d25 0xdb428e482b83da))) (q (q (w 0x13d62e484f49063 0x133a2e4c3350999 0x18341c648338626 0xc4417d460d8722) (w 0x21a618987d890c7 0x99a435c3bb0a69 0x554096816b044e 0x4ec42948a992ae)) (q (w 0x141c280413b8286 0x17042c14927866e 0x27561b483b89297 0x74a4edc6590a65) (w 0x259c3b649dd8ba2 0x230a4f0c4b10966 0x18ee18987b30c76 0x103e1f6840f0f79))))) (q (q (q (q (w 0xbc617884a910a5 0x10724f1c3130999 0x158a4f2c3350656 0x70c28e44e389c6) (w 0x27a6188841c93cf 0x262a4f5c2bb0b8d 0xfbc22c49ed8fd2 0xf6a4f7c8f307b6)) (q (w 0x5043b049f187de 0x27d618785c893e7 0x14c24fbc3290631 0xd9c28249f98932) (w 0x13c34249fb89fe 0x10c3474047808e 0xdf24fec0470db2 0x17340ec49ff8606))) (q (q (w 0x280e02787a89403 0x10224f9c9f30e21 0xb3c3624a058126 0x1ba405c86cc940f) (w 0x2e43624a098e52 0x283628884fe9417 0xad2507c8bb0d71 0x279e4fd84ff13ce)) (q (w 0xb0c43ac8750ae1 0x6242c385c49423 0x284e01281e08313 0x1b8c09a4a15856a) (w 0x14ec3f687e6942f 0x286649e83148fcf 0x132a50dc4a1099d 0x9041584a1d8942)))) (q (q (q (w 0x5c40b581de943f 0x288e1f783d89443 0x28960c7886d0569 0x139250fc239143d) (w 0x18e424e49e593ca 0xcec1bc4a278b16 0x28ae17e837e9453 0x1c523a1c5430e85)) (q (w 0xa44404a2d8932 0x28c60ce8504945f 0x11ea481c5411205 0x1062519c2f505ee) (w 0x14c0f04a358132 0xeb417d4a378336 0xbe41da4a398752 0x288401381e2876b))) (q (q (w 0x249251dc17102d6 0x184a492c22b00de 0x782309c4810676 0xcec2254a3d807e) (w 0xebe1d782fa947f 0x2452520c0cb08ad 0xcd42734a43862e 0x13ca2b0c56102f2)) (q (w 0xca43ce4a45830e 0x53c1114a47866a 0x247c25089d89493 0xaec0744a4b86a2) (w 0x2f41508a4d8d72 0x1b5c33b82a70fee 0x5fc0d0802b0042 0x1b743a383510a0a)))))) (q (q (q (q (q (w 0x81433f83d507e6 0x132a05ec4a10fda 0x68450b84dd1492 0x247c28289090376) (w 0x13742944a4f8942 0x294e273895494a3 0x14e42a68351149d 0x292c17d87ed017a)) (q (w 0x12843718313061e 0x292e1a983d8817b 0x23ba2e7c5cf03ad 0x1b8c17b83111496) (w 0x118c5264a4b8942 0x165433585690ad6 0xf4c29c854107fa 0x1204011802d062a))) (q (q (w 0xbec33f83530dba 0x13fc4fd85071496 0x1b6425086e3005e 0x153452743fd817a) (w 0xbe43f683d30a72 0x143c37445698942 0x1b8c18a856905f6 0x15a61fe891f017a)) (q (w 0x74c4fe81e700c5 0x15dc36f4a4b83b2 0x1b4c2e68a4a949b 0x5fc433819f0042) (w 0xcb419383fd0a0a 0x4dc18880bd0e6a 0x2f62508569127a 0x1ba21fec26b0445)))) (q (q (q (w 0xbea05ec0bd0ae6 0x24222b4c50f09b6 0x152c2b484e705ea 0x285c10e853b0fda) (w 0x67c0cc891f0fb2 0x133c0b786e3005e 0x1b4e05e879d0942 0x1ae4011802d01d1)) (q (w 0xf5436e87470c4e 0x8f429c86d707a6 0x1fb42a6821f0476 0x28342b48a170cfe) (w 0x133c0b786e30dd2 0x141419b80bd0f3a 0x128436984ff0a0e 0x189e1a6838c817b))) (q (q (w 0x1b4e1d280570719 0xb5e16b813105b1 0xb6624c87b10cf5 0x1cd638d84270d45) (w 0x1ab23a3c33109cd 0x1ec63a48769084e 0x292e20b832b11a9 0x992527c02703bd)) (q (w 0x1643ea4a55844e 0x293e52781e28fab 0x295e1d183b113f9 0x78252cc0bd0dd5) (w 0x296e441802b0a4e 0x2d23efc7df0dbd 0x13c3854a5d80f2 0x2216217888494bf))))) (q (q (q (q (w 0x23a228dc4b50a35 0x120c47648e98966 0x28162438a0491db 0x27124cec47f1339) (w 0x12c430e41938326 0x244e24189128c3b 0x1f4a480c4891201 0x121c4ac47d38906)) (q (w 0x2606243898092b3 0x15a2178c12705e1 0x20d44774569896a 0xbb6176833c91df) (w 0x62219ec4810cf9 0xbd433441898246 0x4ee090813a8cd3 0x18c231ac4ab0c69))) (q (q (w 0x11fc4cf46318912 0x19f624088ae88ff 0x1462c0859700a1 0x165e3f685510a75) (w 0x12f2457c3150f39 0x13144e6499f8932 0x93616b824c938b 0x107216bc4b511f5)) (q (w 0xbc3e04a61862e 0x29960158a1294c7 0x299e265893d09cd 0x1472534c5370949) (w 0x4d2535c4ff13f6 0x28642674a6d8ef2 0x29be1a887c09433 0x1d9c3a8899d0e91)))) (q (q (q (w 0x29ce19d84f694e3 0x99a425c3671095 0x8843f34a75812e 0x165c0a784a294ef) (w 0x14ba53cc22112a2 0x11cc4474a7b8786 0x29fe227841694fb 0x4d2540c4b10269)) (q (w 0xfc42a74a838436 0x153e2a1878487e3 0xad2542c5430e35 0x1cd43864a87805a) (w 0x2a261eb85388e6b 0x23ca545c0cb08b1 0x20c42804a8d86a6 0x2a0c16982b4951f))) (q (q (w 0x2a4e0fe81e09523 0x221a548ca910571 0x221e20c841f0652 0x21b254ac0251045) (w 0x2a5e15882b9004a 0x2a6653581bf09fd 0x17aa54dc15104c9 0x240c2b6466d8cda)) (q (w 0x18ac33589038892 0x1b9a54ec7a30b2a 0x2a0205ec6eb017a 0x2a0250fca1f1442) (w 0x1eaa54fc28b051e 0x15dc08e48e391c6 0xac01788809543 0x105c22783889547))))))) (q (q (q (q (q (q (w 0x17d62fa82e2954b 0x2a9e39e81410e15 0x1f4c554c0b90d85 0x13d43ed4aab81ee) (w 0xcec3a844f5830e 0xeac17d4aad8e72 0x2aa60618aa8955f 0x1aa2558c157149d)) (q (w 0x1c5a354c093010a 0x1afa559c707030e 0x21c3864ab58176 0x1a4a354c6a90d46) (w 0x1d7c09a470d820a 0x1db63b68134956f 0x1dfa4eec9dd0ae1 0x1c0a55cc71b0282))) (q (q (w 0xcd43c4470387ae 0xcbc3c443358656 0xd3c5254abb864e 0x261433f87890986) (w 0x354440833505f6 0x96a19ac3d708ae 0x6a40e944c38126 0x141453482b88f13)) (q (w 0x292e47980cd0342 0x1f8c25e854110a1 0x198c2c6863f0aae 0x29dc2ae87aa90a3) (w 0x9dc08382e494d3 0x13fc2908a98957b 0xdc61b8851c8a43 0xa2e149828b0131)))) (q (q (q (w 0x20e2149c04f0e71 0xc9426b4a99809e 0x29c63118a70957f 0x1f6c38b81410ef5) (w 0x5cc1014ac183ae 0x1b92561c06500c2 0x2332562c6b1020e 0x4c444848cd84f2)) (q (w 0x7140df80649123 0x2b2622e80e6958f 0x285241dc2c91075 0x13fc53585210386) (w 0xd4c2824acb833a 0x74e0c681d2959b 0x8842cb81a11179 0x54452748bd8f56))) (q (q (w 0x150c2a48a26959f 0x2a5e0cd8a96944f 0x5445338175149d 0xfc1c74ad18c02) (w 0x2b5602a898695a7 0x13ca0c8c0530321 0x1640f04ad78c9a 0x292e1a98a4a95b3)) (q (w 0x1d2256dc05514dd 0xe3256ec74d0aee 0x245a56fc055069e 0x134426545b18b62) (w 0x143c1a38500922f 0x14fc3f683d895c3 0x203c40f890295c7 0x2b9601f81e29207))))) (q (q (q (q (w 0x2b9e01f813703b9 0x26f2574c08f0af5 0x83c2f34aeb802a 0x1e344ea838c95db) (w 0x130419084d893ab 0x2fc2bd4aef897a 0x2ba2579c58315e3 0x4e41064ae98116)) (q (w 0x21d2106c181027e 0x16dc24d4875830e 0x2bde024858695eb 0x99a36dc6a90db5) (w 0x128450c4af98fce 0x219c015860c95f7 0xcec4764afd8a0a 0x6d40df850095ff))) (q (q (w 0xebe1d583ae9603 0xa9415080731305 0x260e0bf88228543 0x2372581c03b00c9) (w 0x4dc13448dd82f2 0x2c163248aee84d3 0x9041324b078b16 0x2bdc4df42658476)) (q (w 0x2c2e13c86bc9613 0x4a210cc65f0431 0x66c4a3465f9376 0x16042cf80c4928f) (w 0x3e43e581d8818b 0x2c362c389be8b3f 0x234a489c7a51225 0xfc09b81cf03c6)))) (q (q (q (w 0x1cc10c4b0f83ce 0x17942b84219824a 0x2c4602c886e8bcb 0x18b2589c02101d1) (w 0x144c2804b158086 0x2c5e18188608a27 0x31258cc2710b05 0x65c2894b1b8096)) (q (w 0x2c560f68b148a27 0x211a58ec0430d05 0x1b52423c5950bde 0x26b43514a5f94be) (w 0x1bd406249ad90ba 0x1aa404486a0963f 0x65c5064b218802 0x2c9602780f89647))) (q (q (w 0x1a22405c1411015 0x194a593c69d04f2 0xb3c3664b2984f2 0x1b3405d87589657) (w 0x106e515841a965b 0x28ae36a8b290dd9 0x173e0a085cf13fd 0x2952594c2050bcd)) (q (w 0x7343e94a55829e 0x1e8c488866f0b22 0x1552597c0c30586 0x9aa598c4af0956) (w 0x752599c13704de 0x2ccc174429f853e 0x3042fe4b3383ae 0x2c0e0ff8b02966b)))))) (q (q (q (q (q (w 0xb9259bc1950569 0x8fc09a4b399656 0x2cf615d81c69677 0x38a59fc0c30e0d) (w 0xb41b94b41807a 0x2d1603d80e29687 0x1e40564b4788da 0x257e146895e9693)) (q (w 0x76204ac5990129 0x29d22ccc1230242 0x5225a5c289043a 0x9725a6c9b90b76) (w 0xcc03045cb8b96 0x65c28881c6969f 0x2d0c073403b8076 0x2d0e24b84c0838f))) (q (q (w 0x285a5a8c3030981 0x1b3a5a9c2d305a2 0x9e43a24b0b9616 0x1cc43d64b558e16) (w 0x1923d6c6fd0ee2 0x545a74b57807e 0x5560b6815496b3 0x4d21dfc3bf0bf9)) (q (w 0x5044cf4b5b836a 0x54e0a98a6696bb 0x1b3c37680b91089 0x61c3c04b5f8e56) (w 0x13c36b4b618e52 0x4043624b638e3a 0x250e04989428203 0x1df25b2c7730269)))) (q (q (q (w 0x10c3454b678606 0x3dc1f58a3e96d3 0x22f625088bc96d7 0x10725b6c3650061) (w 0xda423a4b6f932a 0x1a44061868a96e3 0x2dce07c80f50086 0x11525afcb5f0f05)) (q (w 0x16843c24b758192 0xc4c4f08b6e96ef 0x2de61a885d296df 0x1edc3a3897b1299) (w 0xc4c4f08967132a 0x12e45b747478972 0x26560968a5492f7 0x140252acb770f0d))) (q (q (w 0xc4c20e4b6f9082 0x2dee0d0850496ef 0x1c7a5bec4131141 0x27e25bfc6bf0176) (w 0x27e63c287810a9e 0x2e0645f87950d85 0x2e0e0a781750995 0x2b1a3f5c7eb03a9)) (q (w 0x145e28c851706d6 0x17c03283330035 0x7160e283708667 0x64219ac4b30669) (w 0x93c590419183ea 0x121624289fe86e3 0x2a624ffc4811451 0x86c4714a298912))))) (q (q (q (q (w 0xee0ff803a91c7 0x289a0ffc4ad0c09 0x12b42d84605824e 0x836092820c8b63) (w 0x2c52513c72d163d 0x12245014a998212 0x29e60968a789407 0x1942558c12b1561)) (q (w 0x16452d46518912 0xee169803a94b7 0x1812240c481147d 0xbdc1da4605895e) (w 0x1e1c4fc877c876b 0x6ee0dd813493f3 0x13ae40f865909d5 0x1a82082c1050d05))) (q (q (w 0x3fc08248c19182 0xc0c3aa40ff9182 0x29aa082c40b133a 0x5445334a3f8386) (w 0x263e001898e94d7 0x40634981010dbd 0x259c419816f0e8d 0x24d649a82fa8e8f)) (q (w 0x1f842de80010291 0x1b9a000c1250b5e 0x42c34245af8fba 0x3fe07f88c10d72) (w 0x42e1a88b6f130d 0x28ba2dec14b149d 0x1f7655181e11426 0x232425188e30b2d)))) (q (q (q (w 0x199444e48c18442 0xfe429e46658442 0x2c5615d82ae945f 0x25ca460c0c71181) (w 0x5fc4f549738192 0x22a24f5c2b90566 0x67c56648a98a56 0x2c7e00a8060959b)) (q (w 0x2982590c23d01d1 0x29861ee82f707da 0x2dbe09281270a69 0x2a4a472c02f11c9) (w 0x7dc09a4b8580a6 0x219c29081e0970f 0x2986530887a8a43 0x2e2636c867d0dcd))) (q (q (w 0x14822dec1fb0b79 0x52c0ef4521833e 0x13444c44b8b83f6 0x2e3642f83889313) (w 0x1f025c7c1a70fc1 0x26a25c8c02d004a 0x26a601680250056 0x2e4e37384810db1)) (q (w 0x29ca5cac3a715a9 0x19fc23a4b978932 0x2a4e02b8a929733 0x2d1c0328015155d) (w 0x2e1401980531092 0xe9c1c74aaf83fa 0xefe1e383be9737 0x18321e3c3a715bd))))))))) (q (q (q (q (q (q (q (q (w 0x2a843744adf869a 0x1ba25cecadd090e 0x223a243cadd090e 0x1d025cfc11d0ee6) (w 0x1a9a244c6e90912 0xb3c35f4ba1820e 0x1ba424187589747 0x2e960cd82b88907)) (q (w 0xe5c40083d310f1 0x27be06689ee90f3 0xbea1c0c38108a5 0x10bc4bb4ba78ee6) (w 0x25e61a7897892ef 0x2002244caa10911 0x2a842414ba987a2 0x237646e89948907))) (q (q (w 0x12224cac341111d 0x1dcc4004aa192f2 0xe8c5cf838107a2 0x4742448aa1072e) (w 0xe5e1a789ee8703 0x47455083a3090d 0xe0624183810912 0x2e9a1b8c3710db5)) (q (w 0x15dc2458aa5061a 0x122408e846708d2 0x123c1c044698702 0x120c5ce8469023a) (w 0x23bc4498906823b 0x5043f143818cfe 0x120e1ea88b888d3 0x11a638c84690ef9)))) (q (q (q (w 0x66c4e544878e0a 0x2cc121807e8913 0x4742ca407f815e 0x207c22487588db7) (w 0x4745154705823a 0x42408186829127 0x28ae5c486dc93df 0x1b7a1dac3b516e1)) (q (w 0x1c12386c6ad0e1a 0x2442382c0810f4e 0x4743d247a7823a 0x1b0a488c4810f4b) (w 0x1a7a550c6dd0206 0x2bfc374469f820e 0x2ca454e4aa58eb2 0x19fc23d4a9d823a))) (q (q (w 0x2bfe47c84a106da 0xb5a594c2c31539 0xbdc23a42d78962 0x30c5944b7185ea) (w 0x24041f584809653 0x2a760618a9c9203 0x280608e81411401 0x23e4250836d1731)) (q (w 0xb0c54e86de91f3 0x15dc3a8857708ba 0x24d25c4c6e9153b 0x8a42a84835906a) (w 0x11745948b88926b 0x165a54eca9d0eb2 0x96a099c1330962 0x1a7a13dc27b027a))))) (q (q (q (q (w 0x2a943c0469f8206 0x1b64084868e954b 0x2ca633e87628d1f 0x12c409784b312a9) (w 0x1b1408186de825f 0x12ce0fe81e28963 0x2e2608e880501e9 0x2e6625083110fb1)) (q (w 0x11da5cec11d0ce5 0x4743294b9f8aee 0x4744d68652974f 0x22ec48185f08ca7) (w 0x1ad43748b2d050e 0x2eae08e87870d9a 0x1a7c350810d0d71 0x1b0433e86ca821b))) (q (q (w 0x19dc40f84490176 0x1a7e1dd811d1456 0x2eaa329cb2b0ca5 0x194c11088190576) (w 0x117454e8b9f0e52 0x1a7c46a4653821a 0x19dc38286548d3f 0x2cac4498b2d023a)) (q (w 0x131c57c46c188ba 0x88404b826d083a 0x1a7c23b84330d82 0x1ca432984331466) (w 0x117423b8b9f153a 0x1b3408186e88ca7 0x194e5cf86530d3f 0x23541dd89130dad)))) (q (q (q (w 0x2bfc23b8a33091a 0x123608e8a9d0d7e 0x79c3458b5701ed 0x15c433986510b5a) (w 0xb3c38e86d70176 0x1b5a167c11d0d7e 0xda41b782cf0206 0xb3e54e86bf08f6)) (q (w 0xb3a1b7c3ef11ed 0x194c57f836f091a 0x1402167ca3308ee 0xd94167848d8342) (w 0x2bfc1b7847b06da 0xb3e3298a3308ee 0xb3e1678b9f0eb1 0x1a221b7c5770eb1))) (q (q (w 0xb3a23dc6970282 0x10fa167c4770aea 0x11de5b883f50ae6 0x36c54e89470e41) (w 0x28ba328c2cf0aee 0x79c2f2465387de 0x4d22f2c11d11a6 0x17940ca851b14a2)) (q (w 0x5fc10f8221025e 0x27f439082b50566 0x35c06d8a9d076a 0xed646982cf0aee) (w 0x28d439c83bb1651 0x44c39082b30442 0x36c54e845d076a 0x1944167857701ae)))))) (q (q (q (q (q (w 0x17321dac5770ea2 0x7b434945cd823a 0xad40bf81d50bcb 0x27f446987210b9a) (w 0x11dc089865111a6 0x35c06d8a9d076a 0x1c8206bc2cf0aee 0x11de54e83b58aee)) (q (w 0xeec3f880810835 0x11433e867b118a 0x1d8c36f86930676 0x120220dc11d0e72) (w 0x207c04785490cbe 0x10843d781ef03e2 0x106c4668677118a 0x1b7c34987110b56))) (q (q (w 0x1cbc37b87390ec6 0x106e08e87690eba 0x287a2a4c57708ba 0x25c53b88910336) (w 0x8840a8826d12a2 0x15262b984770a92 0xb4455b814d149d 0x19460fe894705a6)) (q (w 0xb3c23b85770a92 0x152432887de8a93 0x1d44167857708ee 0x2dc48045498aee) (w 0x106c0f6822113d6 0x1ce43b186930dbe 0x15dc2b988d313fa 0x152454e845d076a)))) (q (q (q (w 0x194608e8b6a8837 0x1d404789b71619 0x280c328880f0bde 0x233433b85950cfa) (w 0x1da436f8711009e 0x1cbc37b87390ec6 0x15dc469811d0eba 0x25822cac45d0a92)) (q (w 0x17a328c7c70056 0x9c53c820102ee 0x37c16982b9026a 0x4cc32880d905a2) (w 0x35c16785950442 0x37e2b984770836 0x37c20dc5770ea1 0x8641fa893481bf))) (q (q (w 0x81409f84170a7a 0xdfc3e4825b05fa 0x120436f804f01da 0x207c2c687f10776) (w 0x19dc33c867b0cfa 0x1d8c38885ab0676 0x14ac22e872f0e72 0x2a7408e88d30aee)) (q (w 0x21222a4c54901be 0x29e40b887df02ee 0xb4416982b9026a 0x884099865101b2) (w 0x37c06b87210a92 0x1d4454e82cf0aee 0x1ce206bc5770ae6 0xeec22e85771652))))) (q (q (q (q (w 0x35c251867f11de 0x1e0206bc41b0ae6 0xeec22e87410cfa 0x11c4245883501bf) (w 0xb3c06b857908e6 0x5de2ba87648267 0x5da2a4c0d91749 0x2c92099c13301ae)) (q (w 0x1c6437486b5010a 0x4cc3ac4595823a 0x37c477413381ae 0x35c09984a30cfe) (w 0x1d942ba80d70eb2 0x152432840d781ae 0x11dc39440df8442 0x15dc3944133953a))) (q (q (w 0x79c15d8a1488ef 0x5c05a454985ca 0x287c06f8537146a 0xb4c4f382b91502) (w 0x251c06c82d101ba 0xb5c44782fb0922 0xb3c23884730aee 0x206a00bc0d7033a)) (q (w 0x235206ec36d06ca 0x11d406fc3ef07ea 0x5c5b888f901ba 0xe0200bc13301ae) (w 0x376250812f1732 0x5fc15c80d90561 0x504027820503b2 0x1df438c86e908d2)))) (q (q (q (w 0x163446981330e82 0x37433d858f0cf2 0xb3c06b80170aee 0x5e2bb8787023a) (w 0x230206ec27910a1 0x35c1678017117a 0xd9424640178266 0x4cc06f847506da)) (q (w 0x5c097c8f916e2 0x1c6200bc57501ae 0x4ba099c77d0282 0x19e200bc0d7002e) (w 0x201459240d7823a 0x474466412f823a 0x1ae40878684859f 0x1524174410f93de))) (q (q (w 0xe06301864e85af 0x290a1fac11d1119 0x1d12234c01701be 0x29f44a6448d8e86) (w 0x79c5734549937a 0x178c17480f904b6 0x180e08e85f90b5a 0x9b41378205109d)) (q (w 0x3d2327c1510f76 0x47407c40f5823a 0x101e08e840681f3 0x3ea07bc11d01ed) (w 0x47422540fb823a 0x112608e84488897 0x102a223c11d088d 0x474206440b823a))))))) (q (q (q (q (q (q (w 0x102608e8408881b 0xdea226c11d0899 0x4741be437b823a 0xde608e837886fb) (w 0x18b21bfc11d06fd 0x4743d4462d823a 0x19ce08e88388cbf 0x1e422fbc11d0bed)) (q (w 0x4742d04679823a 0x1b0608e88be8b43 0x1eba382c11d0f91 0x4742b84743823a) (w 0x19de08e86768ae3 0x19ea3c8c11d0f45 0x474153467b823a 0x195608e8654854f))) (q (q (w 0x28423d1c11d1245 0x47416c47a9823a 0x1ebe08e895c85b3 0x2aaa3e4c11d11a1) (w 0x4743364805823a 0x179e08e85e68cdb 0x240a40cc11d10e9 0x4744ee481b823a)) (q (w 0x202e08e880a906b 0x19ba2e7c11d0b9d 0x47454c466f823a 0x213e08e88c49073) (w 0x2bb2428c11d165d 0x4743f54875823a 0x223608e8a548fd7 0x4122cfc11d0b3d)))) (q (q (q (w 0x4745c04105823a 0x22f608e8b729123 0x13aa2adc11d0ab5 0x47442344eb823a) (w 0x22fe08e88ce908f 0x11a208ec11d1649 0x78446948c1912a 0x2336311840a918b)) (q (w 0xdc635483710da9 0x103227ac33b09e9 0x27340ef4807900e 0x3d43ca8ab4919f) (w 0x11602280f891a3 0x23de0ce8a870a09 0x38a47cc3410ffd 0x11ac2a449018066))) (q (q (w 0x79c56788d28a93 0x1fd43c780f69207 0x1541c747f58172 0x106411f83f09227) (w 0x2e407b423f84ce 0x248e0658a9087e3 0x24d61f280750bf9 0x1b4006815f0351)) (q (w 0x3e407b81d703aa 0x6a611885ad0ba2 0x53c26e828d02f9 0xba40d482e682fb) (w 0x1ac07a41a98bf2 0x2cca035c0830142 0x158a041c5f90ba2 0x1e2c05a4231847e))))) (q (q (q (q (w 0x16b42b840b581c6 0x14022b1c0fb047f 0x1545a7494d86d6 0x26de36d85ee92bb) (w 0x203c33b49cd85c6 0x7140e180ea93bb 0x2ac03441c58a3a 0x10ec4f5c03d01c6)) (q (w 0x4b42734a11892a 0x28be0f38b9c9457 0x113251ac187054d 0x5442674a43903e) (w 0x29461f081e0899f 0xde252ac3c307e9 0xf0c22643798726 0x2a4624c878294ef))) (q (q (w 0x4d254cc3eb0899 0x9c53141938326 0x2a76158872894c7 0x220c47280590061) (w 0x7944694aab869e 0x2b9e167869c956b 0x6ae0d881ab0549 0x3da0d8c6db1289)) (q (w 0x202c38349458086 0x197a560cac10e4a 0xf0c2064aed807e 0x2c3605b865495ff) (w 0x1b12592c26f0361 0x1c7a594c7210c66 0x8fc448c89111a2 0x2cbe32d80d691a3)))) (q (q (q (w 0x12ea599c19d05ad 0x21c20443018602 0x188c3c84087884e 0x2dae107870496af) (w 0x41c0d94b738126 0x2e065ab840c8367 0x19525ccc5e30ae1 0x10141bf4b9f8126)) (q (w 0x19da202c61501f6 0x2eae1e189db93b6 0x118422f8b350899 0x19f418282ff103e) (w 0x2cd619d86310cee 0x2eb625784a90f5d 0x2ebe091812709ed 0x18c45d682eb1669))) (q (q (w 0x19dc4398baf0786 0x13c07d42eb8676 0x3ec1bb840c8c63 0x1fc433d4b35889a) (w 0x155c3248abe975b 0x2ebe41d85a1157f 0x2d02599cb3311a5 0x20432a447388e6)) (q (w 0x2ec63c780f49683 0xeae01e83ab00d1 0x80e09681310405 0x3da5d9c64d0cf5) (w 0x55c0ef4bb58b46 0x2ee6320867a976f 0xe341c7834113a1 0x1bc2c249d18736)))))) (q (q (q (q (q (w 0x2ef611685849777 0xe3a322c1650c89 0x26dc45d41db83b6 0x2f0611f80f6977f) (w 0x4d2545c3471515 0x11325e1c2d305a2 0x1bac1e18bc58676 0x1bae36c86dd0dce)) (q (w 0x15ba5e3c5d11581 0x61442949dd93ba 0x195407b82a5000e 0x19dc3fb87910b22) (w 0x2f2e1608b9c9793 0x233618188cd0f21 0x140d6823510a5 0xba403580a102c6))) (q (q (w 0x2772002c0f90146 0x150c3e4406b8586 0x26b41b885f68143 0x58e08186328147) (w 0x2a0c5b2824104cd 0x2efa11ac14b0ee6 0x1ba4081826704de 0x8d416986cd0552)) (q (w 0x8140bb89f88553 0x17e4172826f04ce 0xaec06b85710cb6 0x227c25284ff0d3e) (w 0x70c0db82d30552 0x26ac11ac151046a 0xbf44be874c8553 0x118c16c8a5507ea)))) (q (q (q (w 0x1d6447b86cd0f02 0x1df409b80cd018e 0x12943c282a9016e 0x63c11a87c702a2) (w 0x18cc54188168c67 0xaa411a814b0ee6 0x6c2154c26b046b 0x14c0f3869b0212)) (q (w 0x1ba413781e503be 0x8d611a819b0552 0x1ba2154c1091739 0x141724633820e) (w 0x1f265d882e4800b 0x1b3437481030ca9 0x20415c80b7018e 0x4243164817846a))) (q (q (w 0x14c0f3869b0dd2 0x98c0f281df007e 0x8d404082bb102e 0xad413185b8902f) (w 0x66c11a88170562 0x16e61758758846b 0x205e5088aeb00cd 0x12544de801512b9)) (q (w 0x2d9403c84730876 0x15c40b81f903ea 0x1a6c35a86cd074a 0x3f408481070206) (w 0x93240bc6e90ee6 0x1f5404e424d8572 0x936058824d04c6 0x220a3eacbb309ed))))) (q (q (q (q (w 0x10ec24a48f7874a 0x277613c872a92fb 0x10ea40bc8f7102d 0x932508c6d3068a) (w 0xbec1fc83fb164a 0x7940308015137a 0x23dc40b88e50046 0x1b4c1d2849506ca)) (q (w 0x79c0fe8a11026a 0x9360fc805703ea 0x1afa1b2cbc70ae1 0x1afe35c86c311da) (w 0x1f3e38f8aa10f9d 0x1afc05dc0bb0895 0x19dc2fc881f0f9e 0x1f3e374826f0ae2))) (q (q (w 0x224435f80bb1541 0x15c433b85ad103e 0x1ba43e780b10102 0xfec56181bd150e) (w 0x12544de82fb08ba 0x18421d80150aee 0xa40178023068a 0xd3c19b824d074a)) (q (w 0x2ec1d283868177 0x93608186ce8177 0xe1e3ac80c30e51 0x16c21fdc9af11a5) (w 0x1f3e2b586bf86be 0x15c228dc1c30a35 0x150c29845fb8bf6 0xa9e10782a6902f)))) (q (q (q (w 0x273a333c7f90ccd 0xcbc1dc48ed83f6 0x10341f183ce8773 0x24c32f48f78816) (w 0x284611f87d2935f 0x2bf235fc1af0d7d 0x5a43e14a87869a 0xdfa3e1c19d03c2)) (q (w 0x10c3394aa1809e 0xa2410d82669587 0x2e2c5c381de95d7 0x41c36f421b8436) (w 0x20bc3b04afd8d5a 0x2c965018738905f 0x253257fc30315fd 0x66c10d494d86c6))) (q (q (w 0x2cae59582e696cb 0x14025c5c0811405 0x20845504bb38696 0x31c4804821823a) (w 0x2efe07e84b10fbe 0x1f7a5e3c5750f69 0x129a5e6c0fd00be 0x2f3e41987b306a2)) (q (w 0xcca5e8c6550dbd 0x53c4a84035806a 0x213409a428f851e 0x15cc38c433382d6) (w 0x2242054bd38e36 0xac4118b9097ab 0xe441b1838e97af 0x199e33386c097b3)))))))) (q (q (q (q (q (q (q (w 0x179a5edc0b701c5 0x23a23e8c6550fa2 0xeec20344c5898a 0x2f762bb873891d3) (w 0x144441f83830a51 0x2adc12f886d03ee 0xa3444d84a313ca 0x2d2c53a80970b2e)) (q (w 0x298c44f425f8442 0x1ab42b9825f1722 0x239444182b884bf 0x20dc41c88d28707) (w 0xe0c1d385270d26 0x20436f86510576 0x10c36f45278442 0xe9c41586930bea))) (q (q (w 0x88432883830576 0x99c469813704de 0x97c293880d04da 0x1c345d3425f8442) (w 0x19441c182bb074e 0x15cc1108769050e 0x15dc5ee825f013e 0x149e5d086d884bf)) (q (w 0x1eaa2fac25f0e81 0x26a2aec55d153e 0x254453484a30f66 0x139c26583188e1b) (w 0x1c3414680971502 0xbc1c8878d0aba 0x25440db81a1004e 0x1ba22aec65104ca)))) (q (q (q (w 0x1c3625883a513de 0x1c341728bb10dd1 0x157415c80b7018e 0x194415d895104de) (w 0x157604082210706 0x29941d2882b11a5 0xac17381e7115a 0x234a415c5ef004a)) (q (w 0x3d4374483794ca 0xaec386882b0b46 0xe0c06380b70ca2 0xd821c1c0810442) (w 0xe443e084a3082a 0x238c25b813486c3 0xd840a784c70a76 0x6dc013802f0722))) (q (q (w 0x15741c1889f1192 0x20521b0c6510442 0x227c0db83331502 0x6de120816b0442) (w 0x131c5408a971131 0xb4012839114d2 0x99c0b58241036e 0x884328836104da)) (q (w 0x258212fc25f0bea 0x884133826d036e 0xaae1558a12836f 0x6ea199c30311d1) (w 0x8040be41bb896a 0xd8608b847282fb 0xd205dc1190175 0xbdc06f40358256))))) (q (q (q (q (w 0x62e091818a81bf 0x19121c1c1030fe9 0x945eb44738956 0x15761778934896b) (w 0xefa2fac11313d5 0x44c55742ef85de 0x1e4c07b43bf8192 0x2e92322c04303da)) (q (w 0x9e436a470d819a 0x176e2ed87e28f27 0xe323fac1e715c9 0x18f240ac78d1336) (w 0xcdc1bc42c5858a 0x18f604080f886f3 0x113422380b71591 0xcae19584c49057))) (q (q (w 0xd21aac36306a9 0x20432f4035804a 0x21b613b8ba6898b 0x3da44cc8670f85) (w 0x23ea1f5c44907d6 0xb0c5d144498a3a 0x33c00f80ea91d3 0x24d613e8742819f)) (q (w 0x1b6439b80c30e39 0x266e0618bc492c3 0x22de55488b71009 0x20164028b7f01ed) (w 0x96c4f2c22b0431 0x39c25849eb84ba 0x1e4c37649ef81fa 0x27764ee870694c7)))) (q (q (q (w 0x2a5e38c82790f0d 0x1fae4fe87fd0fd5 0x256a1fbc3f70aa1 0x2abe3ad8a9f84f2) (w 0x1a22149c2930dbd 0x13c3a04ab795ce 0x33c0724ac98dd2 0x7ee0fd8b86819f)) (q (w 0x792572c303080d 0xf40734ae780b2 0x11644f8845a970f 0x13f40dd850493e3) (w 0x14161a789728377 0x24da4b9cb670e81 0xfc1bf493786a6 0x2e861a987b896cf))) (q (q (w 0x62a5d1c8771739 0x25b4444418b834e 0x285a4b6c30d10be 0x285e51b81f503f2) (w 0x13ca5d8c5770dd1 0xd7c2324bc58c0a 0x285e0968a1697af 0x251a5efcbb10961)) (q (w 0x285e5ef8a1716a6 0x1b225efcb571339 0xdfa364c6e30206 0xdea371c67b0fe2) (w 0x90c0574be18676 0x2aa45bf42438166 0x2dfe0c3873e9553 0x19ba202c5910809)))))) (q (q (q (q (q (w 0x126c3d74be3830e 0x2f9e014837297cb 0x6a259fcb3f0e1d 0x1cc43fe869b0212) (w 0xb925f4c6fd0ee2 0x10145214beb952e 0x13c19d86770f22 0x1bb421386a09487)) (q (w 0x7040dc87c697db 0x70644080168373 0xd761ab835d09e1 0x57e0b3815f0979) (w 0x59e1e9842d0831 0x13623e3ca2d0e2d 0x18fc58b4a2d8c92 0xdfc50080d709de))) (q (q (w 0x63258bc303175a 0x16b41f845c58b8a 0xc1c2fe4bef8ae2 0xd7418e83c90782) (w 0x2f8433e849906fe 0x19ec32687f10676 0xe941d187fc863b 0x179c106866e97e3)) (q (w 0x1a6c08486e8841b 0x2b9e57388d297e7 0x10f621e839d0929 0xbea5fac351138d) (w 0x39a4ccc999148e 0xcc03e8247848e 0x7b402181a8948f 0x2fe61f680ae97ef)))) (q (q (q (w 0x1d4c3ba8a7b0e95 0x1ba23a5c4af0952 0x1e423bac69b0086 0x41c3764a7194e2) (w 0x18cc35a4a7b8d6e 0x2fde5fb857097f7 0x1ba41c381b30d69 0x256c3c787948367)) (q (w 0xb940f38b3c97fb 0xa245a44b3d85d2 0x2fe61f98bf89693 0x1222478c35111e1) (w 0xdb4294448980b2 0x23940184bff86d2 0x1544418345006e 0x194011838c9803))) (q (q (w 0x3f41d280550176 0x1b24087810d0962 0x300e10287048d93 0x2e02602c5750961) (w 0x23a45d34c078126 0x1b342bb86c49813 0x148e29184ca9817 0x5e6265817914cd)) (q (w 0x156a265cbad06f9 0x13fa2adc4cd09a2 0x1c245e444ff947e 0x48c03782510e26) (w 0x179c32a81f10456 0xb0c3d38ba70cde 0x20cc29281da83e3 0xbea0edc31312ce))))) (q (q (q (q (w 0x2634590470997b2 0x2784384498d8446 0x23fc1e987098626 0x18dc2a28be493c3) (w 0x151619d85871162 0x1bea51fc21d15c5 0x1bee091812714e6 0x24463b189110e71)) (q (w 0xef622f83bd0cf9 0x6c215ec2bd15e5 0x1132579c1eb0506 0x18ac060865500e2) (w 0x236c1e74b218f22 0x236e13e825a879f 0x2f523fcc7f907e1 0x23459a4427884e))) (q (q (w 0x8e440643c5878a 0x2f260178390966b 0x27160f189c5071d 0x2f560ba81690999) (w 0x1d9a5d6cbad13fd 0x1c123b3c7850aee 0xa7632a8ba7053a 0x7ea3c2c61f11ed)) (q (w 0x23de54d8acf043a 0x234a5ecc0c301f5 0x15dc35a4be583be 0x25b617b896c981b) (w 0x179a607c2051535 0x11144ed4c11858e 0x150c107866d10ea 0x286e50d8766888b)))) (q (q (q (w 0x304e33782df1069 0x1d9a035c50700d5 0x2e45b446438c86 0x197c58e86550cbe) (w 0x130c0b081d6963b 0x163c2d3858d0272 0x2146064b698b52 0x12de25b8b3a982b)) (q (w 0x1d9a59dc3a30719 0x13c5ec453f8a7e 0xc4c01689c697b3 0x1dc1658584982f) (w 0xb9c13a82710786 0x18842f7825d081a 0x2e242d385a30b1a 0x4dc17e80930bda))) (q (q (w 0x1b3c0f283910e36 0x12d43a7824d0eb6 0x3340638059005a 0x1bfc3bb8c170dda) (w 0x284c0f38299016e 0xb645188782849b 0x4dc17e8767094a 0x12240f289c704be)) (q (w 0x1dfc1ba8059005a 0x6f456c424d849a 0x2c444e082b514da 0x2d943c3424d849a) (w 0x1a72165c1510ef2 0x77c02981e70552 0x1bb415a82bb03ca 0x2e9c0f78b188553))))))) (q (q (q (q (q (q (w 0x1ddc3998ae9173a 0x7be084815b0dfe 0x4240f788090089 0xaec15c82050e8a) (w 0x4dc38d86ed056a 0x55c0b48a370d3a 0x7be12682a9113e 0x1e1c18e81fb1479)) (q (w 0x1bfc3bb87330aca 0x35c32d85310ef2 0x126419d84f1040a 0x2b2a154c67b0c9a) (w 0x1e0c43388990326 0x9343a287790552 0x1d9c4e084a50eb6 0x214a0c9c1ef0efe))) (q (q (w 0x2e74007807102ca 0x213c16c899f034a 0x4dc09a86ed0212 0x2e145b285bd0d3a) (w 0x14d429885470f0e 0x126406b863f0cb6 0xaec0c98acd0f06 0x8144e082b50ce2)) (q (w 0x1de437f87770e66 0x1d9c126877f0e8a 0x1eba0c9c1ef094a 0x1934278867d0aca) (w 0xae20f7c33b0cf6 0x289453641938326 0x9360ce89c10f86 0xad45368029107d)))) (q (q (q (w 0x936126819d1382 0x5d450e82cb0ce1 0xae412689cf029a 0x1da20bac19d0326) (w 0x9363c3819d8aee 0x1ca43e6869f1739 0xb2e0818c0a8553 0x12c418ec5770d3d)) (q (w 0x15960278bc089e3 0x159439b88510e39 0x28e40168b448b0b 0x14c46945a78046) (w 0x19f608486968b7b 0x16e637485b90f01 0x1cce34281070d01 0x1ccc08881090d41))) (q (q (w 0x49409085ca8223 0x13c26545cb8246 0xf0c2a187ae8997 0x30c16182a28e67) (w 0xf1606083c48ef3 0x22d241fc90f06f5 0x231a2a6c91d0a9a 0x254c5ba484f80a6)) (q (w 0x2ea42294853869e 0x262a44cc34f12f2 0x226644c88950c96 0xa9c10781d10bf5) (w 0xa9e40e876683a3 0x89a1ebc3d70ecd 0x8743b342278a56 0x87e10f8766843b))))) (q (q (q (q (w 0x1d9a2a5c54b0ecd 0x14e43b3453b8a76 0x14f629e87668a73 0x129a250c4a10ecd) (w 0x14dc3b344a78a56 0x89629582248a6f 0x1d9a1eec52b07b9 0xf543b343d387a6)) (q (w 0xf6e29583da87ab 0x1d9a1efc52b07bd 0x14ac30e42218442 0x207644087668c3b) (w 0x1d9a252c52b0949 0x23bc3b34881914e 0x22d64648766914f 0x1d9a44ec89d0ecd))) (q (q (w 0x14ac48a48c7923a 0x23be48d87669193 0x1d9a3cec79d0ecd 0x1fb43b3467f8cfe) (w 0x243e48f87668fdb 0x1d9a48ac52b129d 0x26943b3491b92c6 0x247e4d08766923b)) (q (w 0x255a32bc6570ecd 0x24243b3494f8a56 0x19c629586709213 0x1d9a3f3c7e70ecd) (w 0x22bc3b345978b2e 0x255e5448766915f 0x1d9a2a7c52b0a9d 0x25443b347ab8f56)))) (q (q (q (w 0x258e53c876692a3 0x1d9a30dc61b0ecd 0x238c3b349799546 0x228e451876691c7) (w 0x1d9a19ac3350ecd 0x1c0c3b3498b9576 0x268653487668e07 0x1d9a470c8e10ecd)) (q (w 0x206c3b349a595c6 0x26c64d887669037 0x1d9a518caf90ecd 0x14ac4464a379696) (w 0x1d1e2958746911b 0x25da4fcc52b13f1 0x21e43b349778a56 0x28f62958a6090f3))) (q (q (w 0x23723eec7dd0ecd 0x14ac1cb48dd8a56 0x5e00b8766872f 0x1d9a241c4830ecd) (w 0x19443b347b98f72 0x37606e87668ca3 0x1d9a246c52b0919 0x14ac118489f913e)) (q (w 0x287650e87668463 0x1d9a375c52b0dd5 0xa3c3b3425f84be 0x6de0db8766851f) (w 0x264a4a0c52b1281 0x14ac5e749938a56 0x27c629589f094c3 0x1d9a534cba10ecd)))))) (q (q (q (q (q (w 0x24dc3b341c18382 0x19963328766926f 0x1d9a0dcc1b90ecd 0x26643b34a3f947e) (w 0x1d2e295874a9333 0x1d9a4f0c9e10ecd 0x14ac538416782ce 0x14ae295854894e3)) (q (w 0x1d9a2a4c8f70ecd 0x194c3b348f795f6 0x15362a687668ca7 0x155a3b3c7cd0e51) (w 0x7d409a47cd8a86 0x26b40d841f583f2 0x2a260158b1294f3 0x2a8e33d849915ad))) (q (q (w 0x28d2404c80901f5 0x12c07d4abb841e 0x2b8e2bb871895af 0x150c2f58bd70ad5) (w 0x2bee1f683da95f3 0x1552588c0ab00c1 0x2b8c3884b138a86 0x2d160de82d49633)) (q (w 0x25f214ac2410529 0x544de803d00b6 0x25f6102853c80b7 0x14a2565cacb12a9) (w 0xe9c1c689c51096 0xfc405484b80ae 0x2d2e0f58b06938b 0x63e095818f176d)))) (q (q (q (w 0x17ce13c85f30aad 0x1722431c8630fb1 0x7442b143298652 0x25f62a0897c8b93) (w 0x892180c3230601 0x39615980e5047a 0xb9211ec0810105 0xe04286432384f2)) (q (w 0x109423943818936 0x14362bb877288e7 0x1dce3f28b0f0ac5 0x29023e8c26f0fa1) (w 0xe4c24a4a4188d6 0x1436286875e961f 0xf7a3afc0550fbd 0x2d961ba825f072e))) (q (q (w 0x1b7a5bacb570811 0xe6c4894b899762 0x25b43df8b8c9227 0x143448947bf8a1a) (w 0x1541cd838a9227 0x2e86083865e92db 0x2044008afd15d9 0x2e241c4850d012e)) (q (w 0xfc2628b889753 0x3f4071810e979f 0x9400e8bcf17af 0x2ea41f783f30ba6) (w 0x2ea6021865e8ba7 0x2a622e9c5d30721 0x1a2c45e8a998186 0x9fc1744bcf8d22))))) (q (q (q (q (w 0x1242f78855039a 0x1b6c5798b210faa 0x1a6412f84990cbe 0xd3c1a88691179e) (w 0x1a5434686810d2e 0xeec5d4833706ea 0x298445989e084ff 0x7b456146818972)) (q (w 0x1f5415c8bce8fab 0xb4340813704c6 0xeec13f834f005e 0x174c1c78111066e) (w 0x2045c48411012e 0x1a0654c879484ff 0x2e7415d82af0d16 0xfcc40046918d22))) (q (q (w 0x117441580e9023e 0xeec22684471552 0xaf23d2c7a50a1a 0x3e407a82830082) (w 0x15c42fc85ad05d2 0x1d4c355871f057e 0xabc3d2872d0dea 0x2e72020c1110576)) (q (w 0xe3c01180410222 0x79c0f282630d22 0xd3c017802d03c2 0x25c088827f11a6) (w 0xeec5c485d3066e 0x1062e980290102 0xe940f0c3a70ec9 0x1060208055071e)))) (q (q (q (w 0x2e7213fcad30cbd 0x11ac3eb428391d2 0xe2c1d08450855f 0x324157875f0fbe) (w 0xaf6286834f0d92 0x1f7c019847901c5 0xafe27880fd0ebe 0xe2e012801d17ad)) (q (w 0xe86011802d01c5 0x12541d2838b0721 0x3f427883a1057e 0x272451183d907e6) (w 0x128c4d242bd857a 0xafe41181e504c6 0x174e3a886810e41 0xd4402083df057d))) (q (q (w 0xe8215fc029005e 0x211436143df822a 0x207c22687570e3e 0x224455485a50fee) (w 0xaec41c8bce8d23 0x1a441d080e90226 0x8c01682bf11a6 0xeec040833706a2)) (q (w 0x288c5c4809b057a 0x1045b283d907e6 0x234c11f88bc81d3 0x2c3407142bf938e) (w 0xafe15f81130066 0x2342348caed0721 0xfcc5b280e9057e 0xaf40408a2307b2)))))))))) (q (q (q (q (q (q (q (w 0x3a65c480410136 0x1a4215fc50d12d9 0x1045c482bd0102 0x2e02020c0e9069e) (w 0x2b7417e80e98776 0x10602084150102 0x2ada15ec1131201 0x1b0e1d28bf10086)) (q (w 0x1ba411f877501f1 0x272396c7df11a6 0x269c29d47538082 0x1b7c1a886908eaf) (w 0x1d4c20a80810fbe 0x1a463a9841516f2 0x2e3415f89c70e59 0x1d4c1e884150102))) (q (q (w 0x1c1a396c34f0a1a 0x2b623d2c70f0d02 0x21a40ed80591792 0x9e414e41db894e) (w 0x1a06340875b0fab 0x1a044ee86030ae1 0x15cc19b87df0f4a 0x122402c89c71792)) (q (w 0x17741d381db02b2 0x19c4434815883b7 0x56425888d082b3 0x1541c8802d057a) (w 0x2642ee81db1086 0x1b7c02083bb0102 0xfbc1f98691094e 0x1d4c20884151192)))) (q (q (q (w 0xe8425841598e5a 0x2f240f241db81fa 0xaf4448460380b2 0x741c84681917a) (w 0x1c82348c0e30742 0x1a4455480fb03a2 0x74634080fd1632 0x744340c02508f1)) (q (w 0x180c46987910b22 0xfcc36f80810132 0x104420a88c907de 0x1043a981590e5a) (w 0x2dc017894082b3 0x197c01f83910caa 0xfcc1f78159177e 0x104402080811192))) (q (q (w 0x1b7c3a9872d082a 0x1a3423d89ea82b3 0x234c38080430092 0x197c2f182990912) (w 0xae20e8c5710caa 0xbc19889670a6e 0x25bc25c839113c2 0x18b429b8b148c07)) (q (w 0x164013886910ee 0xf4c3df8603007e 0x20448981d10d02 0x5641e986df0822) (w 0x7460208753082a 0x104615a82bb1745 0x174a13fc08104fd 0x22f446989c7066e))))) (q (q (q (q (w 0xe6c1dd87910b22 0x74413f850d07a6 0x56436f872d0102 0xbea0e8c753082a) (w 0xafc1a28023163e 0x9fe286839b00aa 0x2640e880fd0fbe 0x5641e984150082)) (q (w 0x1b0c32f41598ea6 0x7461d188d30dd2 0xe2c08783df0721 0x200424783f303a2) (w 0x2042ba85dd074a 0x2640ac8753082a 0x272a0e8c50d0082 0xf4c25385750e8e))) (q (q (w 0xe3c01788010746 0x7445fa8059138e 0x1043a9841502b2 0x113c51140418a1a) (w 0x7460f68bca82b3 0x1434209842d0f79 0xe2e1ee8016868b 0x234c253886306c9)) (q (w 0x2db407343658a1a 0x143417d40398072 0x104e286879e85f7 0x223a2e9c50d1001) (w 0x14343db46038a1a 0x1a0628687bc8c5b 0x231a21dc50d0875 0x143409a468d8a1a)))) (q (q (q (w 0x10d62868434826b 0x254a348c50d0f15 0x143448e46c38a1a 0x1d4e28689d28e5b) (w 0x114231dc50d0c75 0x143430644518a1a 0x103e286840e8c1b 0x192a3c5c50d1471)) (q (w 0x143442f464b8a1a 0x1e9628689848f3f 0x221a3dbc50d1505 0x143438147bd8a1a) (w 0x1f5e2868b8c8e07 0x2652400c50d10f1 0x14341df48398a1a 0x210e2868894877f))) (q (q (w 0x26f242fc50d14f9 0x14341d748638a1a 0x2d628680b4875f 0x248a43cc50d1181) (w 0x14345e148878a1a 0x2ee28680ba911f 0xe6a448c50d16b5 0x1434543439b8a1a)) (q (w 0x86e286821a912b 0x141240ac50d1029 0x14340fd45058a1a 0x22ce28689d083f7) (w 0x266245ec50d15bd 0x143429548c18a1a 0x169e28685a68a57 0x15222a6c50d0a99)))))) (q (q (q (q (q (w 0x143442945498a1a 0x2266286889890a7 0x16a0fac50d03e9 0x1434442405b8a1a) (w 0x221603c80e08a1b 0xf3a044c08911b5 0x23345c083e300ea 0x197c32a804b0606)) (q (w 0xb744a182b2879f 0x16ac47a43e38576 0x20fe41f837c918f 0x2dda468c2530361) (w 0x1cba46dc8ff0082 0x10d446d472f8aee 0x24064b587d691ff 0x255c17d83f914d1))) (q (q (w 0x23be25088ef1252 0xd3446d83131201 0x1cbe39787309203 0x1ffa035c06b121d) (w 0x3e2348c8db0d22 0x17e42d682e90fea 0x236c214868085d3 0x14843ec46818626)) (q (w 0xbdc34647318942 0x12dc50685750e5a 0x5bc25085390a7e 0x1cb225bca1b0f3a) (w 0x28fc09a8575141a 0x5bc25082f707a6 0x1cc425b8a1b0f3a 0x137c13187568a73)))) (q (q (q (w 0xf6417d8569083a 0x27ec46084b70a72 0x1e7450d84a1054e 0xbd448444b78e62) (w 0x23843f6856909ce 0xbc48781bb043a 0x1e740b784a1096e 0x1a320b7c7311436)) (q (w 0xbec18883d90aea 0xf660b784a113f6 0x4ac2738351115d 0xf4c2bb84b78a3a) (w 0xbdc4fd89b1054e 0x137e2ba84a107b2 0x139c1318acb0c35 0x12dc095841914ce))) (q (q (w 0x26c415385770a3a 0x1fb417b89fb1182 0x137c2ba84a107b2 0xf64017890e87b3) (w 0x137e2bb8908896f 0xf6425b84f905f2 0x4b410e89548a3b 0x29240dd45398942)) (q (w 0x6ee2508a1d0a72 0x139c0bc812d07f9 0x5e625081bb0656 0x165c518812d14a5) (w 0x105429081a102f2 0x143c2ba868d062a 0x13e40b784a105f6 0x5be28e83d9096e))))) (q (q (q (q (w 0x12dc27c82f509bd 0x276417d417987b2 0x12dc0bc816f0942 0x13842a8416f8a3a) (w 0x1e3c1724179825a 0xff6235849487b3 0x12de1e880df08ad 0xbea26fc78b0929)) (q (w 0xd3440e44f987a2 0x11d41f787bc8a3b 0x13e627c87bc88eb 0x17b412e89e50985) (w 0x14e639785ad0bc6 0x281a270c4e11439 0x2b722a8c2bb128e 0x15a617e83130c5e))) (q (q (w 0x1cb617d88c113d1 0x1c643c38a9f0e51 0x88c51581ba8e63 0x165c09681528eaf) (w 0x27ec1b3819f0eae 0x186c1e9872d05ea 0xf4c20c41538942 0x54a396c8c10e5a)) (q (w 0x1284287836716f6 0xe1c3f541538e5a 0x5ec4f7806306cf 0x4d416a81bb1706) (w 0x1284433816f0b2e 0x20120bdca5911a6 0x1d0402781d90f96 0x24fc12589ef1512)))) (q (q (q (w 0x874533853b026e 0x54c52c817b025a 0x840e088d30a1e 0x684487836b11ce) (w 0xac017819f0332 0x1cb44fd817f05f2 0x4d20a9c16f0942 0x5ee25088df11c2)) (q (w 0x18c5e6836714b1 0x4d4270816902da 0x5a6250886702de 0x2b2445b83eb0e3d) (w 0x20f460288e91552 0x152c29d898d14b2 0x5ec30d83bb02d2 0x13f4469850f06d6))) (q (q (w 0x6640d0863b0382 0x219c010834b033e 0x1cb44fd817f10ca 0x25e40a9816f0942) (w 0x86250872d13f6 0x54e36d85ef17d5 0x48446887130351 0x15c4501804f03ae)) (q (w 0x5a6397867b0b1e 0x136397804d0af5 0x2a720bdc72f15d1 0x1340ec817f0536) (w 0x814037822d1372 0x2a5c12d8257059e 0x1bf438c81330f0e 0x35c2c687410ee2))))))) (q (q (w 0x54c15d867b0b1e 0x26e457486e8809b 0x1634243825b045a 0x4cc06b8153059e) (w 0x1c6437e87710392 0x6663978a970f0e 0x20456e80550c75 0x164438c865f1302)) (q (w 0x8b42c141bb8f22 0x73c12d825715d2 0x7a43fe81eb0376 0x35c0a982cf0b1a) (w 0x1e1c38c86fd0ee2 0x54e3978199152e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805979736741134342),(2,3568508561317665567577733999289327619426951190),(11,995415378846400626),(16,1058472920454709362),(26,6494033124652630605969),(28,61964384996721368115658894),(29,8892389092256384262289),(32,14161666199),(34,10551893412126692392977),(35,79170139185167),(38,74962256289203565623631904),(40,193138595101796551330933891078),(45,68007981018575742002372745),(53,8671010157215737413691),(63,65289816399338940839149704),(65,130872972157180921396854798),(67,12618117929806504124441),(68,11437526309087280939033),(74,118477903405421912725274630),(80,66528171884636),(81,614082943732197415374876303374),(90,4239479217460481894408915371786376),(93,1013423727491358865),(94,127001244287006),(98,222849156487367541195838472198),(103,66498963705999737239085204),(105,8356652368420498398775396960296989),(106,120410617782426),(107,420),(110,127243907139973097386860582),(111,1035949424760234190),(114,544750443698991235197847158899),(116,116004315774998),(122,1288047087694594070),(123,1288047087694594062),(124,1288047087694561294),(125,1288046537603203086),(127,85772108693537),(128,123155772473377),(130,846820508149126327687409426454),(133,8855495615104014434446),(134,10470228001),(135,10470162465),(136,10201727009),(142,10551893420373096783894),(148,14905419600110310195234),(151,195611453197918226425913270294),(153,1080990366620311591),(154,12081004712),(157,255045873673483133110347685906),(163,14462706747891402465286),(164,10847144912192706764806),(169,74962256185607570994757663),(170,126455515504777),(172,121510397894859),(175,1612345298024603689),(177,1441184320109928477),(179,968391028141899890),(180,6714970653592272502815),(183,1058472921126355058),(186,9150643509288452178040),(187,2040048),(188,1103510017314291881),(189,1751930493898842135),(190,8892371075658583056529),(196,19949416053143706691321862),(197,32040223802816536785543208),(198,1342130966965354539),(199,8486344547104082747565),(200,11745468561),(201,74961887160650264221007992),(204,9150666050926557913120),(206,16644972664),(212,8782530966338077492384473463119886),(213,1414190210337841178),(216,3758489632),(217,10552618593931683364951),(219,842273745968218226),(220,842273747243212914),(224,8154429267762761384050),(226,72544293924472767756083348),(227,584374197137547170308611612812),(232,265738218685833233),(233,747805852612901954708832616486),(237,1008927276434358305),(240,123159329759377),(247,4243233075995502854223),(248,55010072661427373574668305),(249,247603725700719154157431570448),(250,98967926202513),(253,132503232192687),(255,32947139672586426409041964),(257,131953543487662),(262,247607957346974727824092749850),(266,11289668611578937106450),(267,11289920813158069854226),(268,34456821090472030252523526),(269,72844680538322124993282214),(270,100617462112370),(271,102816485367922),(272,102816619585650),(274,100067639189619),(275,102266662445171),(280,616564265231618840321659682931),(282,131953946189999),(286,130872971697813208642543630),(287,287),(289,7969808679346279465096),(291,66497598520821549844570252),(294,2031736),(303,102816619053134),(304,102266997989527),(306,103916131229862),(308,828762948696719399),(317,11437526317883373985814),(319,7822351841238105399441),(321,102265050759200),(325,136901614280855),(327,9187518983037898793074),(329,123159127121935),(330,1116996623853338792),(334,2176968032515577339926),(335,91276150149420264703877134),(336,52174511276858908223245567086349860904),(339,1062978720179241074),(340,131953878859824),(341,851283145722814619),(343,1013430326574760093),(350,8117274542246364086417),(351,954876934013632657),(354,1711431637256331309),(357,10469253151),(359,66524144861216),(363,11806758476523107713056),(364,517972787932479526),(372,130872677081337733121826838),(373,4243233072146943696927),(374,32040223946947669793529928),(375,284756435391235138336973930502),(376,3652689537967054798854),(377,14794739153262386675778),(381,14228750536),(384,13208332681419567013961),(388,12027664488512367419398),(389,12027736546106405347334),(398,15100772385),(401,1441218405239021600),(404,127008157278374),(405,131957033328807),(409,12618523262569463603279),(410,1049459124130234482),(414,4243215057748501389391),(415,1486246157188956235),(418,8006855315719552426126),(426,1053962173599563979),(430,1630361895557537869),(432,8301958157414907936913),(434,38884280119721813128387634034729418766),(439,15101280346),(440,117659959230487),(444,1504317188130594886),(445,1504246261309063182),(446,1504246261309030414),(447,1504245711217672206),(448,4021867645710920941612),(449,2176931990524217401358),(451,1080983769818849307),(453,8154442783510117376206),(459,986405980031377523),(461,116562259992721),(463,103915862720668),(464,990903529190432916),(469,72845344589573134576918664),(471,132505379938449),(474,16174759994),(476,8855446081008154804368),(478,481935193746874447),(479,8892317028064202793105),(482,856757880895007686586643243027),(483,132505849684113),(485,12470404365078758055954),(486,12470512451469814947858),(487,18943588250979731433760804757630607382),(489,118211795902578),(490,120410819158130),(491,120410953375858),(492,157783945576480),(493,117661972979827),(494,119860996235379),(495,8302025736698287300756),(496,103915862761628),(497,767579347320991775760293568543),(504,10551803340134145040398),(506,50583642456090),(507,136355885293748),(509,1058448728715903022),(510,8302021240248908120221),(511,73752592532275843088703636),(514,1062178850905948235338357096462),(515,1540279456911474758),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(519,977399330801049742),(520,72542449042881121841446944),(521,119311441690777),(525,16175022170),(531,12618117929805699014681),(538,136903762043084),(541,123709622419609),(542,8302025738900263403673),(546,4464630029826665177143),(547,1558296054712647754),(548,1080993118353457324),(549,1558296054712582170),(550,1558295504352788506),(552,986403230916870298),(562,247616118703174372530829410332),(564,69521389070625237620080840),(569,2454431560280994363615268649140258),(570,8265136760400725508246),(571,15101018170),(572,113812742299790),(573,8486322008206566809616),(575,12618090910408166268998),(576,12765628834750780792858),(577,120960977641586),(578,12322888959833724805134),(580,1035941726299537583),(582,1117005965138223182),(589,194620672491619),(590,194621209362531),(591,194621209395299),(592,129208120270962),(593,15705358563),(594,15436898419),(595,15705333875),(600,15033663521),(601,1085463728604979342),(602,963884131993116827),(603,8486488680436583743642),(609,11437373169657520111647),(610,83015275634702),(613,360331405596942367),(615,1040455772025577647),(618,109411771653782901061181479),(619,1621353597059530792),(620,1621361843598065704),(623,8302025743848803926161),(625,616567892894588971334980010152),(626,1117020816129196200),(627,1117024664621220008),(629,126034796857422979273547858),(632,1277985),(634,267427390608980068933149515790),(636,8154447287109207785622),(639,1080993118353334442),(642,120410416414877),(646,1013431426891849943),(649,1058458625931436205),(650,8892375592454766067885),(651,8855504637145870639246),(652,131957302050988),(653,130307833176253),(654,8670956121173276180594),(656,15772434607),(657,1085494518957351078),(659,113259898847265),(661,8523409193480435769459),(667,124808731189362),(668,71946777681972486200700469567958466566),(669,134155586650226),(670,134154512908402),(671,124258908258418),(674,1282431700738410423162823065898940926821285894),(676,8892371076209278574706),(678,9150643533480057020530),(679,131949516464243),(680,123157853102141),(685,8523287566047618203704),(686,247616118444883924500303011846),(688,131957033476281),(689,17044175241230),(690,355810211233259546),(692,8523328116583991533599),(696,432),(701,1751936541212688390),(702,1666398390298755122),(703,1769950939722170374),(704,1787965338231652358),(705,14315123789751604543522),(706,65894058065251029718655002),(707,1823994135250616326),(708,1842008533760098310),(709,15089887040847405711394),(710,3449143),(711,3481903),(712,3514655),(713,3547451),(714,86447051359340066943393824),(715,1117016964482875506),(716,166029410197518),(718,3514649),(719,14206428078128464511811598),(720,66528171720760),(721,3383583),(723,557139516310153269815631093905),(725,136354475720761),(726,3547423),(727,91282533294896190184472590),(728,32947139636544433371283490),(729,14499591248083033849922),(730,14315123807345938333762),(731,3187043),(732,8855491117547875131471),(733,3186983),(734,9731956782),(736,3186987),(738,1819512527466627115),(739,2213825487468602064910),(740,34758794277445106609111062),(741,247723820377620494),(742,303),(743,255041945181199821217651351566),(744,3547439),(745,123709286916303),(746,3186995),(749,1445722004530806822),(750,13960339654),(752,2810167),(753,3547447),(754,123154966388783),(755,32989308665882),(756,32644945066126123295170586),(757,1711434386572542012),(758,10551929453568162258970),(761,4464634540573118095392),(762,4462667441652123926058495919726737),(763,2066251526631850164238),(764,3547457),(765,30239925518358),(766,247613398103517356855681761286),(767,3187015),(768,1044962122311065775),(769,123709622509772),(770,4464639043075850993704),(771,15052993570294320398402),(772,3318099),(774,986402131404865678),(777,481935193277063182),(778,3514703),(781,1017928976990388338),(782,129757607059571),(784,3449175),(785,3514711),(787,1058466322915647630),(788,247615514129579597174357114886),(789,3514715),(790,9150666051479267770566),(791,396364600662482975),(792,10551893420373029634070),(793,16106397721),(794,2454431560583041301546289728946210),(797,1040449725315334286),(798,1288112508703596558),(799,3449191),(800,3481959),(801,1017933926738837618),(802,2213820975621899239441),(805,1013431426891784399),(806,3481963),(807,571983612963129055019895357466),(808,103366643867762),(809,121510330515570),(810,17594266632214),(811,8338914727845095194738),(812,3416435),(813,3449203),(815,17594266599438),(817,3449209),(818,8486344547653704138866),(819,2176940998273362272278),(820,8486488679886492393677),(822,66528171753532),(823,32989308600346),(824,842273197621723251),(825,14508844000472858901004302),(826,136351858475181),(827,416),(828,3221487645),(829,424),(830,1035907085977788447),(831,124259646742642),(832,1040455223410811022),(838,9150643533480191475826),(839,113259361976353),(840,1040453024387555530),(847,16107405345),(852,963870386016215063),(863,32947139713105627372126242),(864,10551803340134145040406),(865,121510733349021),(868,13892812833),(873,1013423729169260689),(877,413),(881,43435675926542),(885,856725237389638826925274415130),(893,1630431714076123171),(896,6715398548333900587023),(897,986406526230118514),(898,30790016974870),(900,69823399137573463825432678),(902,120409074057391),(919,67),(920,11807033231835579990048),(921,544998783407841367),(922,9150548930945954291766),(929,66528238829624),(931,74962256293718162583183475),(933,1666451723256750181),(937,986407629500309702),(943,123159195017249),(947,131953878859837),(950,1035926881885814886),(953,96716242537194053393661974),(954,131951059394575),(956,1414180314733232159),(962,1010262439420710375717817466898),(964,3367548648892260790728930442054176270729756678),(965,123709286916241),(966,113813011112078),(968,428),(969,100063678767134),(970,10551947470165694996502),(971,1058459725644046478),(972,2941215),(973,1008908577219534875),(974,1058473471284658290),(975,132505379938511),(976,8486484160886587252763),(977,1504253408134668358),(978,121510599155912),(979,3959816224),(980,3959832618),(981,1099002566443196530),(982,72538648572195291275821096),(983,63779392733266),(984,1117015867252736089),(985,1040449725315760270),(986,2040032),(987,842273747646120104),(988,990912328974811250),(989,1040432681274695830),(990,995413729243398294),(991,1085485721925050566),(992,1035945575932575886),(993,1058448728514699406),(994,11142297321521979711530),(995,8634112154473641828406),(996,2213861508018545573910),(998,1693419988063158328),(999,7707602883516714553753683089489954),(1000,55310570122401846132989978),(1001,10551947470165694996494),(1002,4464377808454443851798),(1003,1085484072322023622),(1004,1040455772025569454),(1005,11142315338119512449038),(1006,986406527706718322),(1007,15033565217),(1008,282280554095039643588122443794),(1009,1396182408629731366),(1010,175925820325936),(1011,1117016964818419826),(1012,118211527385238),(1014,124259109585010),(1015,2629947),(1016,3481935),(1017,522468138336845856),(1019,3416379),(1020,11621714496409299034126),(1021,86322065391674),(1022,131951059410991),(1023,1040449725382910154),(1024,8302003222002040750194),(1025,4464630028177397710880),(1027,1292580927314640918),(1028,16624574865262352122691598),(1029,463901001410535438),(1030,1040432131183337622),(1031,3416445),(1032,120960977592474),(1033,1085490669526048784),(1034,1067469673812541582),(1035,1666398390298886194),(1036,481918149437308975),(1037,126037084249176273226006554),(1038,986406529451376754),(1039,3416411),(1040,23879015370789649801011222),(1041,1040432130981970062),(1042,1040443126635159694),(1043,7896143326083057901743),(1044,8486484121853924925523),(1045,856711332602670283501880361034),(1046,1053905541636317214),(1047,1053968771675218019),(1048,131957301944492),(1049,1040455773166624934),(1050,26391433527334),(1051,11812429870),(1052,8302021240799134081227),(1053,1842027227269890082),(1055,55497297290311987246705503494408912910),(1056,131957301846188),(1057,123709890977992),(1058,11585037195888474431514),(1059,30789479956497),(1060,792727553399988360),(1061,596757828733772546724802691217),(1062,102816753819802),(1063,7453272829182474403985),(1064,409860004838113311),(1065,986403781008228509),(1066,2170465435547780508135207559380998),(1067,136347294523422),(1068,11142315338119445266446),(1069,1117021357562339383),(1070,136349642858551),(1071,1013431426757615773),(1072,13208332681418425950255),(1073,123709890822301),(1074,15772434587),(1076,8523413693780991590574),(1077,1666447868322136114),(1078,32989040082969),(1079,96218677321870),(1080,11585073225236054728730),(1081,3416427),(1082,517946946456313882),(1083,131953073455153),(1084,69521536658088626178605256),(1085,1035946125889749142),(1086,972895730905194646),(1087,1013428127551529110),(1088,1017933926604423282),(1089,13960339611),(1090,56826191963904516446953612),(1091,8080516178031825715357),(1092,1085485721589465289),(1093,118211594494102),(1094,1117024656701456440),(1095,103916399558813),(1096,98967926169768),(1097,1116992767172804638),(1098,129207784661199),(1099,1914056233065988110),(1100,123709756727503),(1101,1035928531555958934),(1102,842273746773524594),(1103,842273747041992818),(1104,119311374598343),(1105,986407080079573106),(1106,2028456387322359838346025126608914),(1107,1117016966630621298),(1108,8486340044054076768371),(1109,6715263390866586460175),(1110,1080957378722119729),(1112,2028466290842674116885172300431366),(1113,8523382166934332252302),(1114,1058448729051447410),(1116,14765744338),(1117,175925618802717),(1118,1058466322848104590),(1119,409860003831472150),(1120,1058472920589369458),(1121,1040449725517127830),(1122,96768432914478),(1123,767597786022712925432796561439),(1124,8043753311868605218931),(1125,126455716888743),(1126,463919145969901590),(1127,8597218666330316988586),(1128,247724370401951767),(1129,1425454),(1130,8486475169637500305608),(1131,8486466158589753508040),(1132,8486331036855090659496),(1133,127008090284239),(1134,8523413677836462268531),(1137,8338770595064497520754),(1138,13960339627),(1140,12483526717),(1141,208923651702844),(1142,1085494515534741673),(1143,8892389116448727556210),(1144,129758144364751),(1145,120410617757883),(1146,11437373169657520209951),(1147,8671010163818981802098),(1148,8523382168583667310797),(1149,15839617250),(1150,8670983144970466771151),(1151,1121523315238363340),(1152,8892389116448727556303),(1153,127005874331694),(1154,15772434541),(1155,1080993118353596618),(1157,1080993118353457354),(1158,16617195862012337906097615151594356742),(1160,8634085146068473569306),(1162,990912328907784307),(1163,127008760971369),(1164,1085494518957662409),(1165,69520134538887693346340978),(1167,8080646800015688802418),(1168,972895730301067417),(1170,1378133375638200343),(1171,129204025663563),(1172,1085496717980950733),(1173,120960977551517),(1174,129207382007965),(1175,208914994790459),(1176,1630361895557636173),(1177,13318999609771288756258),(1178,544999332492271641),(1179,1058466323385000050),(1180,129207382007995),(1181,129207784669403),(1182,127008761258150),(1183,136355885252797),(1184,842273197286178931),(1186,10551749296938616569873),(1188,136128068501605072126751667825461470355474),(1189,11031603344631304355874),(1190,129206643695786),(1191,837770147146154099),(1192,842274297670320242),(1196,12618090908207934595091),(1197,175925820325920),(1198,7674777867757506666632),(1199,65288746528717261354746001),(1200,981897980947316763),(1201,74962034734607802572284018),(1202,13097638680886774136866),(1203,1044962122311327951),(1204,8486479672687237652682),(1208,127008023118031),(1209,1080990368231252039),(1210,1666395090622799925),(1211,8302016736099458162803),(1212,120410953048178),(1213,74962256293718162583183510),(1214,115456573587507),(1215,13208413748962376736809),(1216,10551929453568162258958),(1217,1040432130981740587),(1219,129206576603278),(1220,1085481871217631337),(1221,986406529921523826),(1223,163425616602537183590800834566),(1224,1630397080533745738),(1225,119861331779699),(1227,1414162721406165018),(1229,104576031409769848825667615),(1230,12618090910408166268950),(1231,13208386729564038815782),(1232,1017916332539568242),(1233,1950089428668301334),(1234,1017933376915914866),(1236,132506923163803),(1237,103366643802266),(1238,136351656902713),(1239,391843406298734606),(1240,1058472919582457970),(1241,129205167079578),(1242,175929981050912),(1243,321),(1244,14315123789751940145186),(1245,122407096840658888262115334),(1247,14905419600110645796898),(1248,102816485294234),(1249,1711434386572542011),(1250,644071375254192175),(1253,1035927981598785678),(1254,4026990640),(1255,1040428282691272873),(1258,72543814313632103021019278),(1259,1630433364417462314),(1261,63779392602162),(1262,1116994974383554617),(1263,121509928083611),(1265,1044962121573064870),(1267,8855495625550381531290),(1270,118211393167510),(1271,8265132240304329556001),(1272,986405979695562867),(1273,1035951071811723303),(1274,1040450824827379878),(1275,126458401571015),(1276,111834788980406327463272498),(1278,113259361722383),(1279,12322906976431257542726),(1280,463901001343385614),(1281,355810211233259542),(1282,12617969311018801094687),(1284,131953878859803),(1285,1008892082397634587),(1286,1085496717980573866),(1287,1441237646423883806),(1288,409860003831472142),(1289,96768768688283),(1290,846779546095444138),(1291,842269347316768798),(1292,1040455773099507878),(1294,1058473471284396146),(1295,8375664084311025746090),(1296,101716571013289),(1297,121510666354899),(1298,842269349196808334),(1299,65889777844154731103141894),(1300,23878056036510077672480790),(1302,1837534625711849512),(1303,11878760480),(1305,121510666248348),(1306,481917599077490714),(1307,968374537346556018),(1309,12416573609),(1310,8486484176836486152307),(1312,1013430326775996573),(1313,32342123373969347006685210),(1314,13355929156955920621615),(1315,544757696257672149703024877713),(1317,129208053096635),(1318,1974302),(1319,11812593830),(1320,6973675500414187045006),(1322,517964540790104090),(1323,1085491219280551951),(1324,129208119345182),(1325,132505044115611),(1326,65288783476248604570755208),(1327,927841582420713487),(1329,136351656124446),(1330,11812593819),(1332,1058466873409724530),(1333,74962256293718160435437736),(1334,1116991675178483832),(1335,1058472370632253582),(1336,8265123247396108304406),(1337,13355924648408021327914),(1338,968375087236792473),(1339,12765664862997775466522),(1340,1116992773346951200),(1341,136349643374625),(1343,8154447287659701821638),(1344,124806650757288),(1346,1116992770998689846),(1349,8670960626971792859293),(1350,129207314825403),(1351,8855495622802609111210),(1352,9150638968851158327395),(1353,1085481321395208337),(1354,1040432130981970075),(1355,136355549462585),(1357,1040432681274720431),(1359,1441218405171912736),(1360,12322780866295170981919),(1361,517973337956999210),(1362,104580938887782969943646267),(1363,8486430115490425069607),(1365,986402681496395916),(1366,1008926177123721291),(1367,96723216136065094663987232),(1368,1035927981665935533),(1369,8633913996085943459883),(1370,93469629595694),(1372,9150620988537844391975),(1373,4243233054552609906714),(1374,1441184869798633497),(1375,1010272715548548618935660380200),(1376,747786514375157185341655736334),(1378,126454038577185),(1379,8744693534779314937998),(1380,131955220144143),(1382,129207784661167),(1383,127005875372207),(1384,9150666051479267631279),(1386,129206576603281),(1387,10551893411576601034759),(1389,1058472370632253585),(1390,1753174),(1392,1085496717511073962),(1393,15100985398),(1394,12618036865563303231567),(1395,113810863341614),(1397,842273747780182166),(1399,108816532174561988472799270),(1400,117570471193471488694116358),(1401,25841274978329),(1402,213862125977699),(1403,122406174417886809864421391),(1404,63140784256101981316972237160154890268),(1405,119311374639219),(1406,15033630753),(1407,103367400792108542871592982),(1408,129206173704365),(1409,72845455256526777952116878),(1410,123323642009937538569273382),(1411,59485386955573298366970991795922845730),(1412,2028404384168196360188290884845583),(1413,1116992773615460380),(1414,85214298890262),(1415,1013430876934242385),(1416,537328847096122236276697055372),(1417,1693419988063158360),(1419,32342566095827116572925966),(1420,1490998),(1421,14955417426364607916704153666395979791),(1422,56220806644775441016283158),(1424,409868250168680467),(1425,1085496717980688557),(1426,8265069112385788436502),(1427,1116992772810154000),(1428,11806925115755694850080),(1429,1441283832623267872),(1430,1080983767805583387),(1431,371),(1432,206716307021912),(1433,11806974655894640771104),(1434,8523229028602338467990),(1435,103366643785882),(1436,1441283832623333408),(1437,1085491219147604110),(1438,96722773211589328304013344),(1439,8043618185727237677083),(1440,83015275634714),(1441,1612413468081176614),(1442,103916332548273),(1443,66196547657538609962229900),(1444,55315034689386229911437448),(1445,487304289940056460222226387314046782455842),(1446,16949685320931284633034605010952142854),(1447,7674566196924947480712),(1448,13208332681419566997542),(1449,851283145185796126),(1450,1117005969499996217),(1451,343),(1452,62871558931740610635374734),(1454,108203104088588605979025455),(1455,94909827478753528008081455),(1456,1080992565912002603),(1457,927843781712404495),(1459,1504280895925338182),(1460,86743637538542289527496718),(1461,517946396499173398),(1463,203417369329699),(1464,123160135155913),(1465,4243142982560129671199),(1466,48384350765078),(1469,129207784521915),(1470,119310837670039),(1471,8634004010904221769771),(1472,47834259308566),(1474,132502896590993),(1475,66498484090639526938230929),(1476,30),(1477,680086977596620831),(1479,2312442299146564760276648040136722),(1480,126458200187035),(1481,104580717400684026562592794),(1482,132506923425937),(1483,109412029908202684592807978),(1484,311),(1485,1085481322938507406),(1486,4026925088),(1487,391843406298734618),(1488,17044108132366),(1490,102816284008602),(1491,4026990624),(1493,522480784801194034),(1494,481935193277063238),(1495,62476170260689937373708558354300076066),(1496,1843230),(1497,129758144340138),(1498,1860004240370647054),(1499,8486322025807343861928),(1500,359),(1501,2312442300355490579888528234397719),(1502,2312442301262406305528384630046738),(1503,1008927275360616481),(1504,17594266632206),(1506,7342531893376476957884493351698472),(1507,249),(1509,32438814507037),(1510,8264934056631018258465),(1512,123147450007574),(1513,12214796342),(1514,127006882013353),(1516,86441553765684210439544854),(1517,8117288054694178029595),(1518,16174923854),(1519,517963990832963606),(1520,12322906976431257542670),(1521,481918149437284378),(1522,96768433111086),(1523,8707854109071897649292),(1524,15975961310911032188942),(1525,11807033231835310555168),(1526,1116976276444995614),(1527,265729972281516046),(1529,16107307041),(1531,30225580672271335360290833),(1532,7859263322892843270280),(1533,16107372577),(1534,3357573164581626568726),(1535,1085495068377850032),(1536,114363102503057),(1537,98410049232918),(1539,391858252256043039),(1540,102265050824736),(1541,1277980),(1542,15100739608),(1543,1040432681274695731),(1544,32438948700186),(1545,2176927492972508094490),(1546,1013393482733314071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b740ddc0810c75 0x1240e785388497 0x24c32f85710362 0x8b411b8baa8537) (w 0x12ec18f8554846f 0x1e8c2fe436789a6 0x109421188b1088e 0x1be21f5c72f0786)) (q (w 0x121e090812716a2 0x2ca2269c7d1174d 0x1cbc45244e1850e 0x152e1cd8ad489fb) (w 0x105c02a86030771 0x1d1a1c4c3910712 0x279a1dcc8db0872 0x6844d884a1005a))) (q (q (w 0x16440e683f0805b 0x1ba43c882a90cde 0x1a7c3b386cd0e52 0x30421f8c0b70553) (w 0x5841504555841e 0x17e42c982e705ca 0x203c475853c8543 0x1b0433385a5040a)) (q (w 0x1cc22fec2c70126 0x192426b46c18bf2 0x192604286e889af 0x20d22e6c5cd0fb5) (w 0x19ec2c788591612 0x79c034472d8e5e 0x12643c047318726 0x1e4430a883e8eaf)))) (q (q (q (w 0x50404447678726 0x1ca41c387728f1f 0x1923b9c6db0bde 0xe9405d806700b6) (w 0x1ba4564856280b7 0x1f2e397885480cf 0x1602069c72f01a5 0x1cbc00145818e5e)) (q (w 0x161e39785868007 0xbca2c4c72f0b11 0x1cbc2da42f38e5e 0x181e39786068b6b) (w 0x15ea2d9c72f0b65 0x1cbc2bf457b8e5e 0x119639784648aff 0x6223e8c72f1375))) (q (q (w 0x1cbc09d41898e5e 0x18d639786348277 0x1e220ffc72f03fd 0x1cbc57b47898e5e) (w 0x1fd63978af08fd7 0x862062c72f0189 0x1cbc58d42198e5e 0x6a639781a8900b)) (q (w 0x142002c72f0009 0x1cbc5fb40518e5e 0x836397820c907b 0x263a2a2c72f0a89) (w 0x1cbc57c48558e5e 0xf3e39783ce90cf 0x234c09989a30ae1 0x6b40f9472f8e32))))) (q (q (q (q (w 0x11455e81b1045a 0x50409e86e9020e 0x1bf43b8825b04b2 0x1e442c887410efa) (w 0x15c42f186db0bde 0x1c64324871904ee 0x2296063889e808b 0x19442cf82db02fe)) (q (w 0x4dc096812b0102 0x9bc4a8891b0cca 0x1996083823511a6 0x194408e82bb07b1) (w 0x199444d83d98102 0x88446981071592 0x1ba43a08045046a 0x17bc05b8bb4808b))) (q (q (w 0xf661ec82e5036e 0xf641378b8b04cd 0x194437482bb020e 0x8d411088d31592) (w 0x33438143d98e82 0x1c3452889aa8ccb 0x20844bc802911a6 0x105c48f82fd0e82)) (q (w 0x115c19b850d1086 0x2904366810308b6 0x40c58683d70eca 0xf5c3b28a410d9a) (w 0x199633286e90102 0x1432880850e31 0x16742c885f90576 0x1dc43c88571174e)))) (q (q (q (w 0xa1c21086e90dfa 0x2fec35a84310f0e 0x192439744318866 0x97c38c848904ee) (w 0xb5a022c04506ea 0x165216bc19b136e 0xb5c46987910b22 0xf643a0871904ee)) (q (w 0x10c435a804511b6 0x4644158b38808b 0x18ac2fc82bb006e 0x15c45d382d710ee) (w 0x1c6454b82cf0f22 0x131c2cb40378f0e 0xdc1108a3704da 0x1e0417d833b0aea))) (q (q (w 0x10743ac80210622 0x10c420c83d30776 0xde3328741008a 0x1b6c37480d30d99) (w 0x15d424a8787022a 0xdc18b831b0fd2 0x1d6437e8771002e 0x114218841d0cca)) (q (w 0x234c2ba8198806f 0xdd446d825f0912 0x2fca01bc431006e 0x11607e84950f16) (w 0x21fc069c86309e1 0xf4c01b8045002e 0x1d9433284310832 0xdd412f8488806f)))))) (q (q (q (q (q (w 0x14fc17e8b42808b 0x97421c8205082e 0x2a5c2c6863f0d6a 0x1cbc09980d704ee) (w 0x2043be804511a6 0x97c38c80370082 0x10cc3b2404586ea 0xb5e02288db0233)) (q (w 0x278c49a855f0f0d 0x96c29e81370a82 0x35c382858d040a 0x1ad413b88db0842) (w 0xdc020808105ae 0x1141ba825f0e32 0x1d0c4be8704808b 0x13c40638ba485af))) (q (q (w 0x1ba401b808105d2 0x1634102825b026e 0x2a5c06b85710e0a 0x5dc38c80370102) (w 0x8bc10c844c85d3 0x1c1416b87430776 0x16241178abe85af 0xb5c03380730432)) (q (w 0x1bf40b787810676 0x1c143c387590532 0x12e433187910c56 0x96c09c813f0e5e) (w 0x1d0433280d70b1a 0x2a5c01b8081008a 0x1d9417488d30e32 0x2b245d0406782ee)))) (q (q (q (w 0x25c46986b50dd2 0x2040228067046a 0xe2c5114037806e 0x236c4c988c2808b) (w 0x2dc06482a880cf 0xdd412f834f08b6 0x12d41f888d285af 0xf5c1ba825f0192)) (q (w 0xba43cf838c85d3 0xba61ea834f004a 0x1a0c36386bb1079 0x1c8c378883c8717) (w 0xe2c5f783d98d16 0x1b5c0e886b88717 0x234c278838b0d0a 0xe2e0f687a683a3))) (q (q (w 0xfc646986850dae 0x3dc14fc29f05cd 0x15c42c885f90ba2 0x17941ec82e78f22) (w 0x234c1ba825f07e2 0x1640e8846b0ebe 0x97c1e3860d007e 0xf661a7845906ea)) (q (w 0x2bf43af839b16b1 0x13c4282846b0fbe 0x6d40d143f181fa 0xcb40188aab00c6) (w 0xe6c2a582bf0066 0x18320d1c34f00aa 0x2fa43744431869e 0xfc02c88d30ae2))))) (q (q (q (q (w 0xdd412f81a30862 0xd3c22d83d507b2 0xfc02c81d08347 0x10c402a837504be) (w 0x2d842e341a38346 0x234c01f805510ee 0x23a41b688f10c1a 0x114428282fb104e)) (q (w 0x20741ba825f0346 0x116c1ea83f107b2 0x17720d1c34f08b2 0xd3c3c641d1861e) (w 0x22e21b6c1a3004a 0xf660d182e913be 0x42c4ea8b010069 0x1ef404b811b0a3e))) (q (q (w 0x128c53786270a02 0xac1ec82fb0cfe 0xdb4421834f004a 0x68c17480c91172) (w 0x208c16b88d2806b 0xba401280350056 0x191434c410b8346 0x28d4390411b8dce)) (q (w 0x81408583c70236 0xda417d83f90a7a 0x26c4411838d11a6 0xdb442188e9006a) (w 0x9417488b909e2 0x68c05b802b0192 0xd61a7837504be 0x1b5a085c1090dad)))) (q (q (q (w 0x1bc439188d3107a 0x14941c6410b8216 0x54402c8601149e 0xf1c085868a8237) (w 0xd3c01a84a70236 0x2cec3ef838a8217 0x27c20d1c3c7069e 0x9442c81371066)) (q (w 0x234c01a81a3007e 0xd3c08d85710ba2 0x68c2bb87628347 0x68e0858035094e) (w 0x3456e80e910a5 0x20cc49e86830022 0x26fc09b80b90b0e 0xfc3ed88590d0a))) (q (q (w 0x17441e386950d0e 0x2cec34940118ae2 0x2f8c10582130022 0x68c34c82c31032) (w 0x129c08d88d3078e 0x46085834f006a 0x236c3df83ed0ea5 0xe5c00840e98626)) (q (w 0x27c2008c03501d2 0xd41a784011722 0x1a140f685ae8217 0x15dc3ef411b91a6) (w 0x3e404088a88347 0x16442e8811b0346 0xfc02c87910ae2 0x46e00883c7006a))))))) (q (q (q (q (q (q (w 0x10b43b484e10d59 0x282c39042d7886a 0x106404086df17a2 0xf442b885f905ae) (w 0xe641e888530202 0xf1c59d838d0f3e 0x440858add1112 0x1452085c11b069e)) (q (w 0xe7c1f0812b09ca 0x9c27c82b50572 0x222430680410d86 0x334479857308b2) (w 0xd3c008810b072e 0x191436f4011806a 0x43c59d88d30d26 0x32401284b511d2))) (q (q (w 0x3a41cb89f1016e 0xf1c0088895094a 0x2992008c035069e 0x4415440e9945e) (w 0x23a407488d3016e 0xe9405d806481d3 0x3f4258810f021a 0x2ee012801f01d2)) (q (w 0x1ca436683830d35 0x16446987fd0dd2 0x3a6008803f00aa 0x22a2085c34f13e1) (w 0xd41a7845b0082 0x2ec074860c8237 0x16430640bb869e 0x2ec064834f01d3)))) (q (q (q (w 0xbd418683888553 0x46a16bc34f10a6 0x42c01a411b8192 0x89a085c0bb0192) (w 0x47c13380e70476 0x129c4b383b90ac2 0xfb449685d30082 0x1ffc16b8055003a)) (q (w 0x42c3d988db0d22 0x2ec06482a90236 0x760088035069e 0x154013875f0821) (w 0xe5c008860d1132 0x74066834f006a 0xd643f88428023 0x7406680e90021))) (q (q (w 0xac4e54011869e 0x4402c834f0f66 0x7602c834f0c1a 0x32406684b10505) (w 0x1f2205dca6503ce 0x1ba45fc86a9135a 0x6422988e9021e 0x15d442185d30926)) (q (w 0x21bc52d80bb0da6 0xd3c02c838d0f1a 0x334064802b016e 0x6600e8011013a) (w 0x7604988070bd9 0xd3c02c80190c19 0x1c9c54f87828033 0x1fc07f40598e2e))))) (q (q (q (q (w 0xff43af40bb81fa 0x27dc17b832d0176 0x3f402a83850632 0x2ee2188011013a) (w 0xaba074c75f0861 0x15408780e90176 0x192c0e840bb8862 0x1d7c1a784591086)) (q (w 0x3a205dc4310176 0x28a05dc0bb1132 0x1ba43fe832d00fe 0x15d424584910bba) (w 0x234c008809d0aee 0x2ec02a803f0032 0x119c325884308d6 0xd203fc4311022))) (q (q (w 0x204403f845b0082 0x1f5c3b24035869e 0x1fe01a834f07a2 0x15c42fc87fd1655) (w 0x2ec218805511a6 0x23a433640a38032 0x11742b98b5f01d3 0x28c4a085710b26)) (q (w 0x225403f830d0a0a 0x4422c8691094a 0x10c4013801911a6 0xd3c22d834f103a) (w 0xfc4d7871080ff 0x2b7401a80bb0862 0xd436f801100fe 0x27cc0218808806b)))) (q (q (q (w 0x21041e386df0d26 0x81411180810262 0xf5c47e86530f7a 0x20541b58b190f72) (w 0x14043138a6f094a 0x234c008834f112a 0x9401580b70032 0x1a5a03fc035019a)) (q (w 0x251434c847b05b2 0x195c3c885910dbe 0x2cec08087c105fa 0x441a783c70722) (w 0x33401280c9016e 0x234c03f84a3006a 0x2aec34540a38032 0x3dc4a287010d32))) (q (q (w 0x2ee46987910b22 0x1644049870101ed 0x2b743c88b1d01ff 0x2dc00880bb0cae) (w 0x128c01a80cd0192 0x2ee00c88d300fe 0x1af438381e71795 0xc64196809300c6)) (q (w 0xf541cd82bf0caa 0xd3c32b8add0c36 0x7c01280c9016e 0x33403f84a30176) (w 0x1c1a00fc011006a 0x2dc55986bd132e 0x3342b885930192 0x234c03f8011006a)))))) (q (q (q (q (q (w 0x2aec39440638032 0x1c9c2aa86ca8177 0x2dc00f80630176 0x28c00c88d30192) (w 0x7e01a80cd00fe 0x972031c0c909e1 0x1a7c00f407f8422 0xd406480a30dd2)) (q (w 0x18e0318034803f 0x14d41dd88fd0dbd 0x140424b8815165e 0x2aec10786e7112a) (w 0xac05b801911a6 0x941a780110daa 0x28e01a80cd0dae 0x28c05e82c117c5))) (q (q (w 0x6446986b90dae 0x7c06680c9016e 0x3fc32a40a3806a 0x2dc00c88b30f22) (w 0xd3c00f87b315ba 0x18c0088035004a 0x17f436540bb8146 0x8143908a350e2e)) (q (w 0x117442183f90a7a 0x234c05d83d51172 0x33406480b70032 0x943d98add0f1a) (w 0x26c405180630022 0x7c01a802b069e 0x1c1c163866e8177 0x2e7c4698ab30d7a)))) (q (q (q (w 0x33406480b70032 0x1ecc56e80a300c6 0xd4012834f003e 0x83c33340ff8022) (w 0xeec47e86c50e42 0x32405b8093003a 0x18c1c882fd019a 0x1ecc56e80bb0146)) (q (w 0x3fc0158501102a 0x7c01a8025069e 0xe943808bc0803b 0x18c051801d0e22) (w 0xd405b8025071a 0x461a780110032 0x16d200cc3d708ad 0x2ee44cf401d8af6))) (q (q (w 0xe6428788f0803f 0x18e0d48570806b 0x962051c17f0cdd 0x2ee13c85590a5a) (w 0x3fe0a880570965 0x6c416682850b05 0x1b6c2f789b5173a 0x179c12886548203)) (q (w 0x46e2bd85828217 0x206a08fc4a10c35 0x117452a4131840a 0x16cc30b839483a3) (w 0x89e04e80b28447 0x297405684330139 0xc0c37140ad80f2 0x1ad44b984268477))))) (q (q (q (q (w 0xa0e59a87ba84a3 0xaa643887ef0645 0x12c04ac57f0129 0x21d2157c7d30f2a) (w 0x19b43b442bf8576 0x91411c853c858f 0x91660686ac8473 0x182a16bc9f30bf5)) (q (w 0x2d8c2b142e98afe 0x5ec2b143198b92 0x4e409f85830fea 0x17440ea81d70302) (w 0xd1446d41818ae2 0xc4417d41d58c76 0x1d8c2e68720868b 0xdb625188a6869f))) (q (q (w 0x91e01e824706c1 0x18ca1b0c2010ec9 0x22421c1cc0d0762 0xe160f181e502e2) (w 0x10b41d784390af1 0x24ac25843898fbe 0xb840c088d28717 0x15b45b5884f0466)) (q (w 0x19ac07780ed02fe 0x83c36d85e70f52 0x1bdc3ae86df0586 0x6063ef87210962) (w 0x79c280834f11a5 0x6d40df803f00a6 0x1fa409a806100d2 0x2c6404b8b4912be)))) (q (q (q (w 0x104c22e80fd0302 0x1b0c00a803308de 0x440e087df15fa 0x60625880c90716) (w 0xaf407380791689 0xc9c53f81b58066 0xbec00a806100be 0xa41a48b470826)) (q (w 0x12c457e80fd0066 0x12c40c080c90fbe 0x234c4fe83648303 0x132404b8ab1115a) (w 0xc9c3f48b4505aa 0x1e41db80e70662 0xbc01180290f16 0x11641e883df06c6))) (q (q (w 0x129c21984951172 0x3f42bb80c90032 0x604008846b125a 0x291c1f988b88047) (w 0x8c088803301c6 0x60407e846b0192 0x1cc40eb402389e2 0x15c430a85d106fa)) (q (w 0x5cc00d41818f22 0x19b200dc06100ca 0x18cc60641c18586 0xd26265873e8467) (w 0x1fec38e8b630c25 0x1b9a1b1c0b717c6 0x208c46983630692 0x25c20e82fd062e)))))))) (q (q (q (q (q (q (q (w 0x3f403d80cf0576 0xa521b1c02308e2 0x2be05880af0026 0xa5643a83190dad) (w 0xc6636b8be30dcd 0x2f8c3fd8bad0e39 0x105c17e83190692 0x2c6405b829507a6)) (q (w 0x17412080ac852b 0xaf40c88a6505aa 0x2b63c5847100f6 0x204056829511a5) (w 0xac2808363015e 0xaf40e282bb004a 0x15d403d85a7019e 0xe4c01180fd08e2))) (q (q (w 0x180c3c583ad0762 0x2b627883830752 0x2be43a82dd16d5 0x2b40c8c57717e5) (w 0x7164cd86de815b 0xa564ff8611103e 0xaf216ac2f907b9 0xb5417d847500f6)) (q (w 0x2bf404b87df0962 0x234c26586de85f3 0xbe4012802b1046 0xe4c14a87630042) (w 0x1ce401187510e42 0x25c193831705fa 0xa561dd80ad15fa 0x8c3a883931759)))) (q (q (q (w 0xbe605682fd0e72 0x8447d84c7129d 0x104c1b582f90ec6 0x2bf404b82950832) (w 0xa561938317015a 0x2eb43b184450041 0xe4c21c8b7d0ed2 0xc5c17e873915fa)) (q (w 0x1de436f42f9864e 0x150c299865d0b26 0x106401083bb041e 0x47c1618444841f) (w 0x1d44390820f082a 0xeca107cb190046 0x2f3218cc36b0ae6 0xaf40da8027014a))) (q (q (w 0x15cc1d98369129a 0x2bf407e88fb0c3a 0x47c3ef84b10066 0x83c3b48319082a) (w 0xa5458c82c305f2 0xc5c39080230ea2 0xeca08fc0ad064e 0x1064010857305aa)) (q (w 0xc5c1078769023e 0x2c6416182f9064e 0x1c840118751052a 0x2eb43b1411f815a) (w 0x8c3a88393023e 0x47e17e80ad0e72 0x83e056838915f9 0x2ba14ac3d3082d))))) (q (q (q (q (w 0x105c04083ef17b6 0x1ec14a80fd083a 0x248458c83af015f 0x1f7c258803315fa) (w 0x1741458a5c85ab 0xa9c3b1405d83ea 0x11340ee833b02ae 0x38c1b580b70056)) (q (w 0x4c00a80a50766 0x3f4029805d00be 0x12c4019873915fa 0x2f64374405d8fbe) (w 0x18ac2bc805d11a6 0x1ce43a887910b22 0x1c8416a8afd1242 0x23241dd841d0102))) (q (q (w 0x2b41078417008a 0xcc0578023023e 0x2c6439087df0962 0x2bf408f820f1242) (w 0x7843ef405d815a 0xe8c5f940ad80ba 0x176056805d074a 0xc34020c041082d)) (q (w 0x125443180ad90fe 0x1f7c0878433015f 0x34a08fc0fd0222 0x17407e8495015a) (w 0x9bc53a85aa81a7 0x14ec56a84a283bb 0x78608f85410a86 0x7842b589890aad)))) (q (q (q (w 0x8140ee89cd03ce 0x1fdc3b282c30ef2 0x1b6c3308677101e 0x1c8402e86df0ed2) (w 0x34e06980230ea2 0x7863b182c317c5 0xd408c420f8186 0x1d4439086df041e)) (q (w 0x10dc21682fb0046 0x466069843311a6 0x15c03281fd0af1 0xbec01e80fd0232) (w 0x17408f8437085a 0x34e06984330962 0x4346008603015d 0x3f408f80d315fa))) (q (q (w 0xa1c2d040d380ba 0x1ca422e8aa48233 0x18ac08c8421092a 0x47e2bb80fd0f22) (w 0x94071824700f9 0x10bc301803d0036 0x1f600b84950852 0x30342938023023e)) (q (w 0x44408680fd00ba 0x47e53d80d315fa 0x6c0128a4701c5 0x8c03e403d807a) (w 0x43407e805d01a6 0x28203ecafd0222 0x125447d845d0a0e 0x1f425281190842)))))) (q (q (q (q (q (w 0x2bf46068a7b023e 0x2b1a03ec05d01fa 0x23ec48384490052 0x2b042de4119892a) (w 0xfc019806903ce 0x15c42e88119169e 0xcb451e809717e6 0x37c17a8a331192)) (q (w 0x10cc24a857710f2 0x34c02e802301fa 0x24ba06fc4a500fa 0x129447d41198a86) (w 0x1b6c33581190a0e 0x47e06f87210ed2 0x82c31a81dd0aad 0x7bc29883c1040a))) (q (q (w 0x1bec24c85090a16 0x19dc32c88730ec6 0x46408f87690a86 0x1b6c33087690cd6) (w 0x1d4406987390ec2 0x1f406f87210046 0x47e2c5860681bf 0xd2c1b9850f0af1)) (q (w 0x7740e2876283bb 0xcc3c8862b0826 0x940da41c58fbe 0xcb40eec06900c2) (w 0xeec0e2841d062e 0x5c02e80fd10f6 0x1ce401187510e42 0x13c4069807d0066)))) (q (q (q (w 0x234a0e2c7df01be 0x79c0fa803f1016 0x1e4052806900c2 0x143c3b241ef8066) (w 0xcec3b182fb06e6 0x1d441dd83d3089a 0x2352107c7910c56 0x18400a820f0152)) (q (w 0x38c1d080b7004a 0x71404b8b1903de 0x1f7c39c87610066 0x5c278805d01fa) (w 0x34c03e80df0046 0x7142198494838b 0x34c03e80df002e 0x1f602e802301fa))) (q (q (w 0xaf45a2802500c9 0x2c62069c033019e 0x37e07e809703de 0x10720e2c03303b9) (w 0x9418b80e301be 0xcc21c87610ebe 0x2bf425881c5002a 0x17403e85750fbe)) (q (w 0x80c06940df81fa 0x10740ab80a503ca 0x220c01583171242 0x5406f8065036a) (w 0x10e401181c50026 0x12c4019857315fa 0x17403e85750fbe 0x29c27140df81fa))))) (q (q (q (q (w 0xbec23a801307f2 0x2dc42348c0112ba 0x1f7c258802301be 0x1742ba8afd0872) (w 0x1f603e857301fa 0x46206fc1c10ed1 0x55e2838677101e 0x125400b852b0639)) (q (w 0x236c02e802301fa 0x2e1446941dd80fa 0x8c4195894e83cb 0x2c6404b89210522) (w 0x1c84163857310ea 0x8c46d801708ba 0x1d4406181dd00fa 0x77401187210586))) (q (q (w 0x34a0f7c1dd0dbe 0x1ec05880cf0482 0x3f404b841907ba 0x1f7c258805d0046) (w 0xafa069c1ef03ba 0x80e07180cf016e 0x1064052c0a50389 0x17407e807b07ba)) (q (w 0x7bc0ee87df0962 0x34c58c82030046 0xcc390802301fa 0x7bc0ee87df0962) (w 0x7161ff829481a7 0x17a4101c1fd11a5 0xdcc2838517041f 0x90405881c505f6)))) (q (q (q (w 0x1d8c09a833b0492 0x26c40098015037a 0xac15d806100ca 0x76c06780b7004a) (w 0x1c8402e80fd01c6 0x236c39c80230ea2 0x1f7c258803300fa 0x2c606981ef03ba)) (q (w 0x1f7c02e80fd0149 0x77425880b103de 0x1a40b880b2814b 0x2f9c03240cf8026) (w 0x33c09a8b450386 0x29420e831105f6 0xcc03e805d01fa 0x1ec03c81ef0fbe))) (q (q (w 0x2960ee84b10162 0x4d417d81bf038d 0x1840328013002a 0x1ec05289ef004a) (w 0xcc0f780b100f2 0x3f40ee84b10fbe 0x9458840a580ba 0x12c407e89ef01d6)) (q (w 0x70400b40b18fbe 0x2c422e87a50d22 0x1c8421b807d00ba 0xcc21c87690046) (w 0x29421987df0962 0x33e22e85ea8163 0x203c06781b50be9 0x1f7c25880fd0cee))))))) (q (q (q (q (q (q (w 0x141c0f384f4819f 0x26c41b985f50ec6 0x1ce446980cf002e 0xa40138053004a) (w 0x1f402e803f0ebe 0xbec01187510e42 0x10e43b4842d086e 0x10cc3ef84b10066)) (q (w 0x9605882bb014a 0xcec283820f0a31 0x76c3b180b706e6 0x1d4400b8021057a) (w 0x1ce43ef84b10066 0xcc0ed837281a7 0x33a075c7df0962 0x34c0ab80eb01b2))) (q (q (w 0x19405480ab037a 0xaec012870900c2 0xbec3b480330162 0x10e425887df0e42) (w 0x294219842d086e 0x12e402e802301fa 0x217c01e402380fa 0x7743018429085e)) (q (w 0x8c57e810d0222 0x2d3a011c0fd00ba 0x1b0c00a898b0052 0x3f40658019103a) (w 0x8c3ef84b115fa 0xcc00b80e6804b 0x8c07e80c70a96 0x12c406389b2807b)))) (q (q (q (w 0xb8412b405d8046 0x50440585710bc6 0x26c4469803f0ec2 0x12c4019884f0062) (w 0xb416b40658fbe 0x234c3f483af0102 0xa417d87c300c2 0x17410280650696)) (q (w 0xb4c16881350026 0x9457e80fd007a 0x2c640d087df0066 0x8c25880c7116a) (w 0xd445ca8a8e807b 0x2efc070801705a6 0x3f40d0803d00f6 0x8c063802515fa))) (q (q (w 0xf63ef84b10066 0x1d941d7820100d1 0xb4403d81350026 0x5c4f78bbf05a6) (w 0x2bf407e80310ebe 0xcc01180c7004a 0x382018c7df0962 0x212202ec07905a2)) (q (w 0x4d4009806586c2 0x1f7c019805d032a 0x8c57e84b1018e 0x1ec05a406981fa) (w 0x17c1aa81710736 0xbea02fc01300c2 0x5c03d827f061a 0xb4c07380e10072))))) (q (q (q (q (w 0xc4014805f026a 0xcc01e805d00d2 0x8c07e8025018e 0x963ef84b115fa) (w 0x8c16980c7166d 0x8041d540318962 0x4c07e84130eca 0x1f7c57e8031026a)) (q (w 0x250401240398962 0x9601184b1018e 0x4d4012809712bd 0x3f457e87df0062) (w 0x12c4063805d0072 0x19407e802315fa 0x31c02e81350026 0x12c457e802301fa))) (q (q (w 0x1f7c01980310fbe 0xfcc3c540138962 0x112012c49501c6 0x218c2358471015a) (w 0x1ec3c54025804a 0x2502018c2bd092a 0x2b40308017004e 0xc42478863002a)) (q (w 0x945208419012e 0x8c07e80c70066 0x2fca00ac0130866 0x4245314017874a) (w 0x6440094023964e 0x9400a8232804b 0x4e27880130aee 0x5620e840f083d)))) (q (q (q (w 0x962da85ff0615 0xb62013c0c10ca9 0x26fa004c0090016 0x7dc46940318fa2) (w 0xf651288d28073 0x1d6a022c2c309a5 0x2ec204405d933a 0x17e331858d0c42)) (q (w 0x1d42030c5870b7d 0x17c02e40658f36 0x2374535405d8c42 0x1e60fb818e80d3) (w 0x108407681d10929 0x188c07e847f1702 0x17b203dc3c30f22 0x1e442c8871100ca))) (q (q (w 0xe143dd407d95ba 0x2a60498b18814b 0x762055c9b51371 0xb8426140ad96c2) (w 0x2d659887768163 0x2960a882830149 0x195407b8081007e 0x19405dc7910b22)) (q (w 0x1da454f8710819f 0x34e2b885f90e42 0x6ac1c040d9819e 0x113419c81190e66) (w 0x1da41e180c31336 0x4c56e87510e42 0x207c3fb84b901b2 0x1592070c677101e)))))) (q (q (q (q (q (w 0x384071c8d300ca 0x18e424d873281cf 0x2f644cd80910b12 0x1c843b483c3078a) (w 0x12e4073801315ba 0x188c2c88677103e 0x234c02785990f22 0x1d442b885d101c2)) (q (w 0x8413087e681c3 0x133c49e83150942 0x39e25081510a92 0x96a06cc0d901c5) (w 0x15fc16189cd028e 0x24c56b86f70b56 0x15c42f180c31632 0x164433b881f078a))) (q (q (w 0x4c56e87910c46 0x77c16180a281c7 0x7240fe80e302a2 0x28e06181a30972) (w 0x12843bc82051349 0x28c4698a430ec6 0x1c8406186770fee 0x38406c801315ba)) (q (w 0x1c4c0c540a38ea2 0x386040864e81b3 0x303a051c5770145 0x1fdc5fe877904de) (w 0xaa2071c7950b4a 0x7f456740eb8586 0xb0c07080e2821b 0xfc0dd40e38186)))) (q (q (q (w 0xcdc409838c8233 0x10c31d8add14ee 0x284440f8081007e 0x51e0618677117e) (w 0x258405d858511a5 0x51c39041578146 0x15dc0ab80cf11a6 0x1d1454f870a819f)) (q (w 0x27742d041478e3a 0x46450841578e56 0x236c2108157117e 0x4642bb807c8233) (w 0x33c2b885f9028e 0x38c469407d8146 0x2d545d340cf90a2 0x28c38e82c3019e))) (q (q (w 0x46606783b481c7 0x26b4461808117f9 0xe643cf841307a6 0x1f41da88db12e2) (w 0x2ff203ec11901c6 0x1da438882790126 0xed408c8add0aee 0x1d8a03ec41b00fa)) (q (w 0x234c1618b9517c6 0xed4061857701fe 0x28c5ee81a30836 0x78446940e380fa) (w 0x7f4581884a81ff 0x3f45ca80ff00ae 0x30c07184f1074e 0x28c5ee85770e42))))) (q (q (q (q (w 0x15e03e841b0346 0x234a03ec19f1045 0x1d92051c5650176 0x15c39440e380ae) (w 0x2b8a067c0cf0233 0x1ca406182c310ea 0x1d6402b80e3019e 0x33c3ac415780ae)) (q (w 0x24142b540cf80ae 0x1b6c399866b092e 0x153c2dc82c302e3 0x1d0439487590f0e) (w 0x55c0098add00ae 0x75c04082688317 0x2a6c46982930c62 0xb7417085e7040a))) (q (q (w 0x15c42d685d104de 0x6461c9807a831f 0xc7c00584230049 0x18c45c08bdf01f6) (w 0x11341ac85710b5a 0x29541e187910c56 0x9613c8b6a8017 0x1ad407dc05500b5)) (q (w 0x1b240dac0fd17e6 0x55c083818b01c6 0x1a0456e415780ae 0x284445f803f0126) (w 0x6ee36085708317 0x15c3a083870146 0x38c0c58ae2837b 0x1d6406781bd0232)))) (q (q (q (w 0x5bc3b240cf80ae 0xfc4c1866e8317 0x266c46984050586 0x1d043c0833b1486) (w 0x18ac061801315ba 0x99444241bd8f22 0x7d401580330136 0x5440f18823014a)) (q (w 0x4640c581bc814b 0x1d64067815700ae 0x1dcc261411980ae 0x2b7458c8093152e) (w 0x46400985710bc6 0x38a08cc057019e 0x41c2788057036a 0x253a02bc119019e))) (q (q (w 0xfc03e40cf82a2 0x1f606780810cbe 0x234c4fe85e505cd 0x19ba03ec72100fa) (w 0x2ac3d340cf839a 0x12439d86f30fea 0x1f3c33640ab809e 0x7a41618543136a)) (q (w 0x2ac2cc829f03d6 0x19ac2b885d10bf2 0x33c3d340e38db6 0x234c07180f70586) (w 0x16b43908769021a 0x1f6274807d0ae2 0xfa4192880f10cd 0x38c2b240cf8be2))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc05c80ce81c7 0x3ac54f88030be6 0x1c442d582c30a86 0x1f4390875d0ed2) (w 0x1f62bc80570882 0x26e2067c0b70145 0x2e9c04887f50502 0x13c501856505ce)) (q (w 0x4662d58ba681d7 0xb0c07588d301ce 0x1f402b88ef15ba 0x1da43ae86f70e42) (w 0x219419a407d8eca 0x843218263143a 0x1f439c40e78942 0x17e049805e80fb))) (q (q (w 0x1f602b801100f9 0x3a20abc5770f0d 0x1162074c45d08d6 0x33e38e80e9019e) (w 0x28a074c57700f9 0x11ac3a08c0b0172 0xac54a418b80ae 0x234c2b287408057)) (q (w 0x62c22c80b70056 0x1f40748787019e 0x3a4394402b80ae 0x15c1a9802a819f) (w 0x107405c8b408057 0x11ac28683111816 0x1c620c5c0571086 0x302c47480b90552)))) (q (q (q (w 0x33c0c58057125a 0xac074878700fa 0x3441088804819f 0x302432a865f0e0a) (w 0x1c7438389dd0126 0x920c5c4410de2 0x2b740c58ae30126 0xac0748787019e)) (q (w 0x1a32012c07d00ae 0x1284233890702b2 0x1f407380e91276 0xae01284a100ae) (w 0x1ca43c387d515c5 0x195c56e80a90aee 0x15c012802b0942 0x9602b801100fa))) (q (q (w 0x13f2015c45d1385 0xeec5c084090846 0x18c405b80bf08ae 0x1f63c886230b22) (w 0xb8c2ab820b08e5 0x63c15181ab0b42 0x15ac1af807d01da 0xac16185430cda)) (q (w 0x17bc330866b0b26 0x43446986db0ae2 0x1c8456e80570972 0x1bdc00987df0ed2) (w 0x1d9401287390eba 0x2c642d58b728057 0x1c8456e802b0153 0x15c00880250026))))) (q (q (q (q (w 0x1a34227806a8057 0x24b4258845d08da 0x94258872100ae 0x11ac496402b8056) (w 0x15c01281031816 0x37c39040258056 0x246448a402b88ba 0x10544a7406b85ee)) (q (w 0x340308148819f 0x2fc3ed859902ba 0x28c0278a0310b2 0x174412784b901c6) (w 0x3432f40618ae2 0x84c05587f50e5a 0x26d43d4866f1372 0x1cfc0c382c30f4e))) (q (q (w 0x17bc030873b0de6 0x2d9c41240618db6 0x33c39c8455066e 0x133c0a880b705fa) (w 0x1da403088d30176 0x185402b802b094e 0x133a067c0250f22 0x1da403088d3062a)) (q (w 0x9439084a7019e 0x94253805700d6 0xae3b280d30056 0xb8409b89170f99) (w 0x234c027834f10b2 0x1b6c33084a7021a 0x2b72030c5710ba2 0x1ae00987210152)))) (q (q (q (w 0x1ce403580610ec9 0x1c843b487df0ec6 0x15a015c0250056 0x16fc0a440618022) (w 0x2e7402487eb0f12 0x2d34396406b85ce 0x61c142828100d6 0xae030802a80d7)) (q (w 0x2e4160810b02c5 0x1f22054c6db0bde 0x15241378c0b0172 0x25c0648702819f) (w 0x152451d8239052e 0x38406740c987ae 0xa4c3fc8844819f 0x1b1405c80cf11a6))) (q (q (w 0x4dc2cf40cf8586 0xc4444584cd0102 0x1b0c149818709b6 0x33c06488b911a6) (w 0x15c01283d70ec6 0x240a064c7210056 0x1ce416187a701d6 0x32456e86f70eba)) (q (w 0x3262bc87210ed2 0x15b424b893108c9 0x1d0c21184250b2e 0x8140008229045e) (w 0xb840f581e91032 0xa4c1a7885905be 0x93c25c810d11a6 0x1b6c335875d15ba)))))) (q (q (q (q (q (w 0x600985710ba2 0x1d92029c0530149 0x40c33b88730002 0x32439087df0ec6) (w 0x15c01580250882 0x23c07c40018ed2 0x3263818adc814b 0x14ea067c00101a5)) (q (w 0x142c2a084f3092e 0x1fd2069c185058a 0x7cc2c1820d027e 0xb0c3f2815d01a6) (w 0x17bc3ae86f70212 0x19dc43986db0cd6 0x24c3828207040a 0x1c8406b858d0986))) (q (q (w 0x16ac58c801315ba 0x9400080cf0ec6 0x602b80110056 0x2ac32a402b8aee) (w 0x164436d85ef01f2 0x3442c40ab8f22 0x1dc43c0895b00d6 0x2b2407b8599017e)) (q (w 0x234c3c387290156 0x16442e8802b00d2 0x1b6c3c885710bde 0x94253824f0972) (w 0x1d0450480a280d3 0x1314406406b88d6 0x115c4128537007e 0x2ec56880b708b2)))) (q (q (q (w 0x2d8416182a08147 0x2b2417381e90ee2 0x1ac05188d30e52 0x401285710aee) (w 0x1a602b8069049e 0x3bc0278b7f1825 0x15c42e88729015a 0x3f40298bf280d7)) (q (w 0x1f2029c4f10026 0xb0c152850901da 0x1dc43c08b61148a 0x4840098add0e82) (w 0x15c42c9878700d6 0x234c394867710e6 0x13c4235857700a6 0x94034800100ae))) (q (q (w 0x1f424b8a1880fb 0x14c469806b026e 0x403485770026 0x6ea012c061004a) (w 0x1ee2015c0250056 0x2dac39440539072 0x2b740498b19152e 0x15dc0128b190026)) (q (w 0x139a030c0010056 0xeec266853d02f2 0xca43178a0505fa 0x2fcc3c583fd0842) (w 0x163410284c3026e 0x1e4406b87050c46 0x15dc54b80930906 0x2c6403084f108d6))))) (q (q (q (q (w 0xac07e801315ba 0x601280570002 0x139c29e812d07ed 0x15a450284cd0776) (w 0x814261813713ea 0x35c38286230b1a 0x9621080930f22 0x1afa015c9110ea1)) (q (w 0x26d42b6856b050a 0x150c161895b0f4e 0x19ac39086f70ed2 0x15e27486db0bde) (w 0x47a030c0110e89 0xb140b0893107ca 0x2e9c33689b506ce 0x1984335863f10e6))) (q (q (w 0xb0c3d387af0bde 0x150c36d80d70cee 0x1bdc3ae87690ec2 0x15c41787630e42) (w 0x16c202bc5770002 0x2e9c14081610dfa 0x15ac0d7866d06be 0x150c16186db0cd6)) (q (w 0x1eb2034c7a70f0e 0x12643d7836707ca 0xd7c0d780690efa 0x18fc0b082810ad6) (w 0x2e9c33686610cd6 0x150c36d80d70f4e 0x15c3c387290586 0x4f43f140578002)))) (q (q (q (w 0x1ae2bb876080d3 0x16ac38880930539 0x8ec07983ce80fb 0x20404980c88147) (w 0xf342c4861e8157 0x2ee2bb8386815b 0x11dc39040c980ca 0x1160648045019f)) (q (w 0x2a7c337828501b1 0x33c16187a712b6 0x17bc4da84e90aca 0x11412680c90db6) (w 0xe34400872081a7 0x1a940b382fb0686 0x541868707010a 0x1bc04a40d98102))) (q (q (w 0x2a7c2f382870dde 0x51c06c82c312b6 0x3dc01f800701a6 0x17bc2c880c90caa) (w 0x100402286db0f22 0x2e7204ac24d00ae 0x51410c40c9859a 0x27742f684c311ea)) (q (w 0x15c00087250e0e 0x19bc0468b8e81a7 0x2cfc38986550bce 0x1e9c4ad8a9f050a) (w 0x26d402280d30586 0x35c2f785910b1a 0x25456e86db0f22 0x2b204ac057049a))))))) (q (q (q (q (q (q (w 0x1204590844d08be 0x3dc003862b0676 0x2b632a87910b22 0x36613d8bbd04b1) (w 0x5ec10c80690b05 0x1a606080d9011e 0x10cc08a8801015d 0x2140a386a50e42)) (q (w 0x1a432a80ad0102 0x26d419188e9059a 0x1c9438f870713ba 0x163439186f10e56) (w 0x1b6c2f7805901ae 0x100402280950002 0x30c55740af80ae 0xabc38740df967e))) (q (q (w 0x494037800700a2 0x179c07b8be30216 0x27c06f81f10caa 0x2bc161895b135a) (w 0x1643c885910802 0x11404a86db0bde 0x1cac4da80d280a3 0x37c2f68b1880b3)) (q (w 0x16340288add00b2 0x1e4406b85ef0b22 0x402022c0450db6 0x26d43f5857b137e) (w 0xdb2028c6db0bde 0x166367846d06a6 0x1641228287174d 0x1c0c40e8019012e)))) (q (q (q (w 0x18202cc0b707ae 0x11ac22c83370146 0x1bfc3bf86cf0ed2 0x16456e80b70882) (w 0x1d82030c2c30172 0x35c31f8487079e 0x69c3ae8128812b 0x161c2eb82170f52)) (q (w 0x121c04a80910006 0x35c31f87a702c2 0x1ce41618ba70502 0x2fc2208011049e) (w 0x2e402c806115ba 0x12b42b540038586 0xf3c3be4095895e 0x35c31f84870882))) (q (q (w 0x160c0d28134812f 0x99c3fa814b043a 0x25c040809104d6 0x121c07588d30aee) (w 0x35c31f87a702c2 0x2545d3828104de 0x25e16186db0cd6 0x25c00885770e81)) (q (w 0x16456e80610006 0x11402b80010172 0x15b2001c0cf0586 0x128c2a08a6908ba) (w 0xa8c10286430a7a 0x1661eb87f7101e 0x1d12030c37510f5 0x228c286806100a6))))) (q (q (q (q (w 0x1642d280f50102 0x14e1eb82c30ed2 0x1660d380950fc1 0x584335828100de) (w 0x2e9c32a85e70cde 0x93c02987a70db6 0x8ac02c40538586 0x19bc0b0866b011a)) (q (w 0x1b6c5d386550bce 0xc0298add0f4e 0x412780cf0586 0x2012001c04500ae) (w 0x344382865f00e6 0x20438386f108fa 0x147425b84770e3a 0x1c0c00c80d50946))) (q (q (w 0x110400083d70cae 0xc4ee8057008a 0x9ec5de4019816e 0x1c142c682cd00e6) (w 0x2b7404980d7174e 0x1bc439180570032 0x1c1c00087250e56 0x195400cc00313ba)) (q (w 0x1a94219872080a7 0x14c04080851146 0xc383804500ae 0x14c5cf8adc80a7) (w 0x6600187070032 0x2a425189371615 0xb0c5d38b190cae 0x2a5c2bb807c80a7)))) (q (q (q (w 0xb0c5d3805315ba 0x11400080030032 0x21f417d400380ae 0x2441f540198826) (w 0xcf418183c515fe 0x18ac31186150b22 0x4c56d40458f22 0x20bc39940538fbe)) (q (w 0x1d84022873900a6 0x1d7437b87690002 0x1d44001801315ba 0x1dfc57f875a80a7) (w 0x1c7c161886680af 0x109421187a115fe 0x3b44b0810500ae 0x1b6c335810315ba))) (q (q (w 0x196c3a587910c46 0x1d9a02cc01301ae 0xcf403d83e901e2 0xc0c52a8aff078a) (w 0x1bfc3bf875b0e8a 0x18ac311859115ba 0x35c32d874b0f22 0x150c0b840618026)) (q (w 0x20a44cd877b0586 0x18ac56e87250eaa 0x16403080130f22 0x1f6000800300a6) (w 0x121c03e804506dd 0x196c3a5863f15ba 0x164030801301ae 0x166000800300a6)))))) (q (q (q (q (q (w 0x16602c8bdd0e81 0x125203ec0bb00a5 0x3f408883a512d2 0x5c46b40958026) (w 0x3f404a843d0aee 0x29dc22e83370026 0x18ac0098add14aa 0x16403e836f0f22)) (q (w 0x5e02980030002 0x14e22589270add 0x12c46684250c51 0x2b74226823b01e2) (w 0x10944a440598026 0x1642218ae51702 0x188c1e2846108be 0xc0c3c8862b0b22))) (q (q (w 0xaa03ec01315ba 0x19bc0bf807d00a6 0x1d7437b87510586 0x1e4431586db0cd6) (w 0x1e8c02c402b8e72 0x2b7418184810676 0x6ac0ff40598026 0x150424b856b06ce)) (q (w 0x19841dd853d0a7e 0x15c42c980d70c7e 0x14c22f846109d2 0x1e44315866f02fe) (w 0xbb204ac6db0cd6 0x113419b88d70636 0x14c230845f012a 0x1b6c335801309d2)))) (q (q (q (w 0x5fc1ba87910c56 0x2a4c07f40538cde 0x19bc102817f00a6 0x1d441d382c30ef2) (w 0x15c42c9875d0fbe 0x1d943b087690056 0x1943908001002e 0x15dc3be402b8006)) (q (w 0x19601580538002 0x33a04ac1570055 0x4c43bc40978186 0x1bf43b8807d0586) (w 0x164c33b87410e52 0x25404b85770ae2 0xc00b802b00ca 0x6cc07d8bf2802f))) (q (q (w 0x13c40098add01fa 0x16440158577002e 0xac1b780030f22 0x108c1ab8222802f) (w 0x2334242823b084a 0x1e4430a801315ba 0x19600887388057 0x1d7407680ef0056)) (q (w 0xae08487610ed2 0x2b5c206842505dd 0x1d8a03ec303119a 0x8ec19b84ed0a06) (w 0xd7c283807d01e2 0x12942a1866d0ad6 0x1b6c335801315ba 0x1d843c886230b22))))) (q (q (q (q (w 0x16243c2407d82fe 0x164456b840d00ee 0x13bc18040958c46 0x183c30c833f072a) (w 0x121411d83570b12 0x2540788091011a 0x4c56e830300fa 0x18fc3c886150212)) (q (w 0x1d7437b876101ae 0x194161866f0bce 0x110439087690056 0xae00b80030002) (w 0x10841fe405380a6 0xeec1ea84090f16 0x3f405b80ed08ae 0x1f6235801315ba))) (q (q (w 0xeec1fe837908a5 0x11ac205840d0842 0x114c2108332812b 0x8ec1c9833707fa) (w 0xc0c04a80f1090a 0x18540098add01fa 0x1d0423587910c46 0x40c605857700a6)) (q (w 0x14e00b80030056 0xff4334843b0d69 0x15dc0298bf3074a 0x4c07e802b1816) (w 0xc08381030002 0x16640d44001802e 0x12c05240038ba2 0xae3ee88d2802f)))) (q (q (q (w 0xd12025c7b50001 0x14e20c841d07a2 0x12e446d842b0e11 0x25e09b855a812b) (w 0xf2a04fc41300a5 0x28e29a853107ce 0x23c04582e90611 0x8ac10c40a58126)) (q (w 0x504024825d04b6 0x69c2c385c48153 0x23c0798a011016 0x10400c40af8116) (w 0x6617d830d0826 0x178c07a80a901f1 0xda43dc40418b5a 0x1ad2054c8f90682))) (q (q (w 0x67c46940b98f1e 0x2fe0cd88d28177 0x234a061c15111a5 0x7e446940cf829a) (w 0x37e43788d281a7 0x234a070c1c91235 0x72444d40e39396 0x3a633888d281cf)) (q (w 0x21a2075c1c90fb1 0x273c46940ff8392 0x41650a88d28203 0x234a084ca1311a5) (w 0x72446c410b9442 0x45650f88d2821b 0x234a08fc9a911a5 0xefc46941218a42)))))))) (q (q (q (q (q (q (w 0x4f60e488ca8263 0x234a0a2c1c902a9 0x8d44694147919e 0x5365db88d28297) (w 0x234a0a8c8ed11a5 0x2a6c46941558556 0x56610d88d282af 0x234a0aeca1711a5)) (q (w 0x1224469416183f6 0x5c60ba88d282c7 0x234a0bac19311a5 0x212c469407980f2) (w 0x61656688d282f3 0x2b720c3c55111a5 0xbf404b418b8026 0x63e00086de812f))) (q (q (w 0x1df405c85e104a1 0x76212801c8173 0x63a00cc1670031 0x2ad2000c0011762) (w 0x12a42984167826e 0x12c374418f895e 0x2025c0010aea 0x4d2000c04b0ae6)) (q (w 0x2cc121867502d6 0x2ce0b3825c8097 0x109a0b3c7570ef9 0x24cc26c4097812e) (w 0x60c0f487c482d7 0x6c41648b4a8327 0x18fc36d85ef05ca 0x9d4583419b81ae)))) (q (q (q (w 0xb240f58bba833f 0xb940d8825704b6 0x15c42f186db0bde 0x9f404b8088834b) (w 0x1e4431185710bc6 0x25e41d84d68113 0x25647f82f50129 0x6ae316839d071d)) (q (w 0x2f320d7c2870d69 0x60209ec145027a 0x4dc0a2813d007e 0x62c3b0830301fa) (w 0x51614c8000827b 0x20b1c1630001 0x3a400041819496 0x2fe05f800081d3))) (q (q (w 0x20d9c21f0001 0x65c00041b585a2 0x6860d08000832f 0x2066c0cd0001) (w 0xab400040cb8196 0x31e06380008377 0x20dec2b10001 0xadc00041bf856a)) (q (w 0x70e15980008383 0x6320e2c2b90001 0x51410a418d828a 0x7261108000838f) (w 0x20cac1950001 0x227400041d185a6 0x77649c800083b7 0x2070c0e10001))))) (q (q (q (q (w 0x5140c441df91e6 0x41608280008313 0x20f0c1451249 0x2134000403d807a) (w 0x7be3db800083c7 0x20f8ca8d0001 0x254400041f38f56 0x7de4b1800083eb)) (q (w 0x20e9c14503a5 0x268400041f991c6 0x45608a800083f7 0x289a0fec5130001) (w 0x51406241ff828a 0xee01d8000818b 0x2100cb530001 0x2dec00042078ca2))) (q (q (w 0x83644f80008417 0x2107c3fb0001 0x223c0004213910e 0x52e0a58000842b) (w 0x210bcb330001 0xa3c000421984be 0x5560aa80008437 0x20acc1590001)) (q (w 0x250400041b7836e 0x87e5918000843b 0x2110caeb0001 0x6e4000415d82ba) (w 0x88e0a288548373 0x20b8c1710001 0x2704000417582ea 0x39607280008457)))) (q (q (q (w 0x203cc0790001 0x2a2c000422f9482 0x8ce1f180008463 0x14e211ac8a50001) (w 0x61c0004239828a 0x9060a2829a830f 0x2016c02d0001 0x51406c4001806e)) (q (w 0x2be0a280ae806f 0x2ef2034c14500d1 0x51402040d9828a 0x5160a281a48083) (w 0x14d206fc0df0269 0x22c03780710f8e 0x8ac01e80de834b 0x37e4b98b80807b))) (q (q (w 0x14ba121c2790e09 0x1dfa122c7c7150a 0x28bc0aa42479522 0x5560de81c50576) (w 0x6f605f80cd0439 0x21c197804b0d59 0x1b7c5ab852901b6 0x2ffc28d82fb08fa)) (q (w 0x77c22c83bb07aa 0xac0148add013a 0x23140a3816d02ea 0x4d45f28109020a) (w 0x6f40aa81b302c2 0x1d9403c80bf0302 0x12c409887de8057 0x80c0bc404b95fa)))))) (q (q (w 0x1d94025802a810f 0x12940c2402b8f6a 0x12e06680bb041a 0x714102882f102d) (w 0x35c32d80bf02ea 0x165a04ec04b0ae6 0x2742b981c903f2 0xac3b2804b0946)) (w 0x2b819a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107888754),(1,130869909538296972857040910),(2,435608955238972847604334823373357428449302),(4,517972787932028935),(5,20106906165921267037176037952750567446),(8,1794255),(9,1761313),(10,968387732626915470),(11,10551893424771143294983),(12,7933032308978427805810),(13,62871522038249713900306572),(14,2454419176951518795591074252472326),(15,517972787999858726),(16,1058472920454709362),(17,1116992772810154017),(18,41210936219631158473945051550911488031),(19,409845160357314579),(21,126458871373870),(22,131957167808626),(24,2028466281170160629202035841130502),(26,132506923425997),(27,3456780221381424596885025958611646686370643986),(28,132503030833198),(29,1085496714423672977),(30,93468824289326),(32,1072090532207275337998464704534),(34,2454456319384417372527687511588895),(35,79170139185167),(38,74962256289203565623631904),(40,2454419164255842100553733996929030),(41,8523382169133892862102),(43,6937198172229634782358807857717270),(44,3858483556694748086393184231991066363693359130),(45,68009715026031669142495374),(46,1042420474522404676952757035030),(47,127243907144467899847467039),(48,41210733380680143680404701278867021850),(49,30224916589484681816432654),(50,15034179662),(51,8523377664983972364403),(52,231980593754575915399220515360751206622569535277096987),(53,16175120486),(60,1085493966248714286),(61,557135886064202096774431907871),(62,6937141223661031260738377006440475),(63,11437499269896189689875),(65,130872972157180921396854798),(67,72846414640353093813936174),(68,8522940745993075220505),(74,1121523315238363278),(75,31738066351074601834184738),(79,8523382168583398432918),(80,66528171884636),(81,916177787546131378791088799762),(82,23576710133417695477227543),(84,8523382168583600185458),(85,8080367521303252688919),(86,2312459641490933091725371234312218),(87,262474420197709230964178378775),(88,93694961001327506592374815),(89,93698023552660209299472406),(90,206724829847640),(92,594280739692353545167113216047),(93,15771983918),(94,127001244287006),(95,1400878),(97,127005875298350),(98,3320567071050024763398),(99,1286299),(100,3221594144),(101,14698127515),(102,1794203),(103,127004935774254),(105,97318121644078),(106,120410617782426),(107,420),(108,282280554353289553171869614098),(110,127243907139973097386860582),(111,8855473096550416793622),(112,8486331036854419079215),(113,1035927981263011886),(114,66497856874319423049252979),(115,1035928531555762223),(116,100065893834798),(117,1040455772025569327),(122,1288047087694594070),(123,1288047087694594062),(124,1288047087694561294),(125,8301967166263631487121),(127,8523413693780991590447),(128,1040428282355720238),(133,101716235460654),(134,8486331036855090610223),(135,10470162465),(136,10201727009),(138,1022418831782789166),(140,1117015865104498720),(141,30225064149929771279728646),(142,10551893420373096783894),(143,132506922999854),(144,15772434478),(148,14905419600110310195234),(151,195611453197918226425913270294),(153,1080990366620311591),(154,12081004712),(157,31133529438104465258635282),(158,569520124079038965223455580193),(162,2312442299751138332531257260654624),(164,10847144912192706764806),(165,16107626542),(166,8486322025807008301102),(168,1085494515199189038),(169,74962256185607570994757663),(171,1040432681274720302),(172,8892154900677513232430),(174,79717680291870),(175,1612345298024603689),(176,132503232192558),(177,126457730220078),(179,1080992568865349731),(180,6714970653592272502815),(181,297137347420929252496962289698),(183,1058472921126355058),(184,1117021910539894830),(186,9150620981943056924718),(187,2040048),(189,1751930493898842135),(190,8892371075658583056529),(195,15032885294),(196,207189775000682502),(197,704545),(198,163834346438699),(199,203417369485362),(200,557107777653434323411017146399),(201,11142315362309238022189),(202,1417387),(203,15772000427),(204,9150666050926557913120),(205,19940509272580542821514415495455195168),(206,16644972664),(207,487304289940056460222410881779130421264418),(208,1925291),(209,16174415905),(210,916146359717950851494646571027),(212,1072086298937728802744458010638),(213,614090803558139193378997846158),(215,131951596871737),(216,3758489632),(217,12148170866),(218,12685058205),(219,100615649935474),(220,100616924930162),(221,12013887643),(223,12617859226),(224,103366039781530),(225,12617924762),(226,11946770586),(227,1378131176279400466),(228,12282388594),(232,12684992669),(233,91284894117780385517895718),(234,1040449725315358862),(237,100616455241842),(238,15772385499),(240,168229104672791),(241,12416622746),(242,132502560841774),(247,100617327837352),(248,15772377298),(249,134155586691186),(250,101167352037490),(251,9150639004040094359666),(253,124257230577778),(254,129206375235757),(255,8043185755498802724870),(256,103915124400158),(259,12617965682),(261,15772434634),(262,100616723710066),(263,129204562903086),(265,986388935117963421),(266,12684951709),(267,1441281077133295648),(268,12281856078),(269,1121523313090568306),(270,100066967896179),(271,132506923581613),(272,100617461899414),(273,1992482575181083197446),(274,100067639189619),(275,65289890294415920855195784),(277,12148097178),(279,123709756686493),(280,1058466873409642653),(281,93697433009155169958764575),(282,100616723734642),(283,517963990765641781),(284,8782565635006296249892509514383366),(285,463918595677175822),(286,130872971697813208642543630),(287,287),(288,34457595844717575797997599),(289,66524144877590),(290,916150591106109664907825397814),(291,9150639029324633497699),(293,1040445322906222615),(294,2031736),(329,123159127121935),(357,10469253151),(359,66524144861216),(364,517972787932479526),(372,179772432990214),(373,4243233072146943696927),(376,3652689537967054798854),(377,1805998431794724936),(381,14228750536),(389,12027736546106405347334),(401,1441218405239021600),(430,1630361895557537869),(435,113652235457531251960594505),(440,117659959230487),(445,1504246261309063182),(447,1504245711217672206),(464,990903529190432916),(478,481935193746874447),(482,856757880895007686586643243027),(489,118211795902578),(490,120410819158130),(491,120410953375858),(493,117661972979827),(496,103915862761628),(506,50583642456090),(510,8302021240248908120221),(515,1540279456911474758),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(521,119311441690777),(525,16175022170),(541,123709622419609),(547,1558296054712647754),(550,1558295504352788506),(572,113812742299790),(579,1612415116274950179),(582,1117005965138223182),(589,194620672491619),(590,194621209362531),(591,194621209395299),(592,129208120270962),(593,15705358563),(594,15436898419),(595,15705333875),(600,15033663521),(609,11437373169657520111647),(613,360331405596942367),(618,109411771653782901061181479),(623,8302025743848803926161),(629,126034796857422979273547858),(632,1277985),(638,247614305093061503704348508178),(639,1080993118353334442),(657,1085494518957351078),(659,113259898847265),(671,124258908258418),(674,156546838469044241108743050036489664741382),(678,9150643533480057020530),(686,247616118444883924500303011846),(689,17044175241230),(690,355810211233259546),(696,432),(701,213857293451270),(702,1666398390298755122),(704,218255339962374),(707,222653386473478),(708,224852409729030),(710,3449143),(711,3481903),(712,3514655),(715,1117016964482875506),(716,166029410197518),(719,14206428078128464511811598),(720,66528171720760),(721,3383583),(725,136354475720761),(726,3547423),(731,3187043),(733,3186983),(736,3186987),(741,247723820377620494),(743,255041945181199821217651351566),(744,3547439),(745,123709286916303),(746,3186995),(749,1445722004530806822),(750,13960339654),(753,3547447),(758,10551929453568162258970),(763,2066251526631850164238),(764,3547457),(770,4464639043075850993704),(772,3318099),(778,3514703),(784,3449175),(785,3514711),(789,3514715),(790,9150666051479267770566),(792,10551893420373029634070),(798,1288112508703596558),(799,3449191),(800,3481959),(806,3481963),(810,17594266632214),(813,3449203),(815,17594266599438),(822,66528171753532),(825,14508844000472858901004302),(827,416),(828,3221487645),(829,424),(830,1035907085977788447),(839,113259361976353),(865,121510733349021),(877,413),(885,856725237389638826925274415130),(898,30790016974870),(921,544998783407841367),(922,9150548930945954291766),(931,74962256293718162583183475),(933,1666451723256750181),(950,1035926881885814886),(954,131951059394575),(965,123709286916241),(967,93696215596118192817561625),(968,428),(969,100063678767134),(971,1058459725644046478),(972,2941215),(974,1058473471284658290),(983,63779392733266),(984,1117015867252736089),(986,2040032),(991,1085485721925050566),(995,8634112154473641828406),(997,264949393471234821048244518918),(998,1693419988063158328),(1000,14942272545964605792262),(1007,15033565217),(1009,1396182408629731366),(1013,14942074387581001416719),(1014,124259109585010),(1016,3481935),(1022,131951059410991),(1029,463901001410535438),(1033,1085490669526048784),(1035,1666398390298886194),(1039,3416411),(1046,1053905541636317214),(1047,1053968771675218019),(1048,131957301944492),(1050,26391433527334),(1051,11812429870),(1054,3689560502618242146321),(1055,55497297290311987246705503494408912910),(1059,30789479956497),(1060,792727553399988360),(1067,136347294523422),(1069,1117021357562339383),(1070,136349642858551),(1072,13208332681418425950255),(1073,123709890822301),(1074,15772434587),(1075,7707615265637448891231962543915036),(1077,1666447868322136114),(1078,32989040082969),(1081,3416427),(1088,1017933926604423282),(1094,1117024656701456440),(1097,1116992767172804638),(1099,1914056233065988110),(1104,119311374598343),(1109,6715263390866586460175),(1117,175925618802717),(1118,1058466322848104590),(1120,1058472920589369458),(1121,1040449725517127830),(1123,767597786022712925432796561439),(1128,247724370401951767),(1133,127008090284239),(1138,13960339627),(1146,11437373169657520209951),(1147,8671010163818981802098),(1152,8892389116448727556303),(1157,1080993118353457354),(1158,16617195862012337906097615151594356742),(1164,1085494518957662409),(1172,1085496717980950733),(1173,120960977551517),(1183,136355885252797),(1189,11031603344631304355874),(1196,12618090908207934595091),(1202,13097638680886774136866),(1203,1044962122311327951),(1209,1080990368231252039),(1210,1666395090622799925),(1211,8302016736099458162803),(1213,74962256293718162583183510),(1215,13208413748962376736809),(1216,10551929453568162258958),(1219,129206576603278),(1224,1630397080533745738),(1231,13208386729564038815782),(1234,1017933376915914866),(1238,136351656902713),(1239,391843406298734606),(1242,175929981050912),(1244,14315123789751940145186),(1247,14905419600110645796898),(1250,644071375254192175),(1254,4026990640),(1259,1630433364417462314),(1261,63779392602162),(1270,118211393167510),(1272,986405979695562867),(1273,1035951071811723303),(1276,111834788980406327463272498),(1278,113259361722383),(1280,463901001343385614),(1281,355810211233259542),(1286,1085496717980573866),(1287,1441237646423883806),(1294,1058473471284396146),(1300,23878056036510077672480790),(1302,1837534625711849512),(1313,32342123373969347006685210),(1318,1974302),(1323,1085491219280551951),(1324,129208119345182),(1327,927841582420713487),(1329,136351656124446),(1334,1116991675178483832),(1336,8265123247396108304406),(1337,13355924648408021327914),(1340,1116992773346951200),(1341,136349643374625),(1344,124806650757288),(1346,1116992770998689846),(1355,136355549462585),(1360,12322780866295170981919),(1361,517973337956999210),(1363,8486430115490425069607),(1366,1008926177123721291),(1372,9150620988537844391975),(1378,126454038577185),(1380,131955220144143),(1389,1058472370632253585),(1390,1753174),(1392,1085496717511073962),(1393,15100985398),(1395,113810863341614),(1399,108816532174561988472799270),(1401,25841274978329),(1402,213862125977699),(1405,119311374639219),(1406,15033630753),(1410,123323642009937538569273382),(1415,1013430876934242385),(1417,1693419988063158360),(1419,32342566095827116572925966),(1420,1490998),(1424,409868250168680467),(1426,8265069112385788436502),(1430,1080983767805583387),(1438,96722773211589328304013344),(1450,1117005969499996217),(1454,108203104088588605979025455),(1460,86743637538542289527496718),(1463,203417369329699),(1466,48384350765078),(1472,47834259308566),(1475,66498484090639526938230929),(1476,30),(1481,104580717400684026562592794),(1482,132506923425937),(1483,109412029908202684592807978),(1484,311),(1485,1085481322938507406),(1486,4026925088),(1491,4026990624),(1495,62476170260689937373708558354300076066),(1496,1843230),(1497,129758144340138),(1506,7342531893376476957884493351698472),(1507,249),(1513,12214796342),(1514,127006882013353),(1518,16174923854),(1519,517963990832963606),(1520,12322906976431257542670),(1522,96768433111086),(1525,11807033231835310555168),(1526,1116976276444995614),(1529,16107307041),(1533,16107372577),(1537,98410049232918),(1539,391858252256043039),(1541,1277980),(1546,1013393482733314071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6fa025c3230e31 0xb3c36a409d8576 0x4161e1875881b7 0x16b407b803f01c5) (w 0x17e410b40e38ae2 0x1d942b985ab0ae2 0x4240f287de8213 0x70a084c7650176)) (q (w 0x61c08c4131840a 0x21c3ef87650ae6 0x1e6084876500f2 0x24c16480690159) (w 0x6b40c48b97006e 0x178c32682cf002e 0x19ec2d58b210b5a 0x1da408c8aad0ae2))) (q (q (w 0x1bdc3a887390ec6 0x1c4436f87610eba 0x15cc08480790056 0x1643b440378eca) (w 0x3bc24385730eba 0x8ec30a862b0c82 0x57419d87910cf6 0x1d843a887df0e72)) (q (w 0x1e401b818b0ec6 0xde01587650212 0x15e202cc4a50241 0x2ec02c820d023e) (w 0x14240504059806e 0x71c2eb82f308c2 0x14c41b383c10792 0x93c2a189b50f5e)))) (q (q (q (w 0x1b6c33085710bf2 0x35c32d867b0c82 0x1d8c3a8875d0ec2 0x1ccc0c54069905e) (w 0x1d443b4882f00d2 0xae01b802b00b2 0x7cc3f6893f040d 0x164251802b0392)) (q (w 0x15cc0a5402b806e 0x115a015c0370056 0x53201bc46707aa 0x11ac16d83e10256) (w 0x8ac01e802908b2 0x2740254029838a 0x2fc36d85ef02ea 0x1bb201ec02b0aee))) (q (q (w 0x5c5aa404b81b6 0x24c2f184c30472 0x15dc07186e8802f 0xf405f80b70056) (w 0x5cc0b68be4807b 0x1bb43c98a0e80b3 0x8141218b1880d3 0x1e404986e880f3)) (q (w 0xac0b8820f0aee 0x1e601e8b190316 0xf4043c0c709e1 0x40c0ae407980f2) (w 0x2760658c0b021e 0x1bac082809301bd 0x3a405b8577013a 0x62c01587910c56))))) (q (q (q (q (w 0x1e40b1803d1632 0x2fc01481be813b 0x9e40ba40298056 0x269410288f5017e) (w 0xa42b885e30dd2 0x62c009802b0aee 0x1e4251803d1632 0x6ec0594029813a)) (q (w 0x158c01f89a5040a 0x15c42f186e90126 0x2dc27885770196 0x1e4251809d0052) (w 0xf4009818b1632 0x52c01585750056 0x1952014c02b0aee 0x1e442c880f7000e))) (q (q (w 0x1c441e18c06800f 0x712015cadd0ea2 0x231c388403d817e 0x6fc15d8bea80f3) (w 0x2762b885f9017e 0x2f5408888a1044d 0x42c02c8ae701a6 0x74409a80cf0202)) (q (w 0x27407e801309e2 0x2fc07481b3037e 0xc8a01ec029007a 0x13c409b87110bb6) (w 0x81412681d117ca 0x71415d813502c2 0x2fc0a881bf0456 0xf6014803d0aee)))) (q (q (q (w 0x16653984971349 0x19e204ec8370079 0x31c605809d03ce 0xf601e8087007a) (w 0x45429140878296 0x2f940ac803902ae 0xf404380c3017e 0x118c5c940298052)) (q (w 0xa201cc6dd0d72 0xa6014857302ee 0x1ba40998a970985 0x6640c58b19007b) (w 0x21e01480d70b1a 0x27632f80af01ed 0x4a2050c94b03a5 0x95a057c7550fa2))) (q (q (w 0x74a059c20904e2 0x170c4df8b9d059a 0xcdc59085810fd6 0x443cb87591216) (w 0x27401f8ac90092 0x1bf441e869b09d2 0x19ec2c787710dd2 0x64c0cf819a8177)) (q (w 0x1d8a05fc1670f02 0x5dc04340c38aea 0x16442cc809c810f 0x27633d858f0f22) (w 0x1304255812700a1 0x22c00a82fd097e 0x50433d86410102 0x9e412d8049007e)))))) (q (q (q (q (q (w 0x16340a084e9013a 0x96a00ac02901ae 0x2cc16789b902f6 0x16345aa873b0de6) (w 0x130a067c04f01ae 0x33c00a8add04f2 0x2740a080d70b1a 0x32200ac02909d2)) (q (w 0x13043f582f1137e 0xe3c19b82fd1642 0x22f41d3875b071a 0x1d1434e80b302b6) (w 0x543bb86ff14da 0xfc024804f0086 0x13a40148141013a 0x190404384a5043e))) (q (q (w 0x5606b858d0cf6 0x2eba059c325012d 0x150c13c832302b6 0x1be43b5877f0eda) (w 0x1b6c2f78661002a 0x562528087043e 0xc8c2ab80b30ab1 0x2ce13c85ef0cc2)) (q (w 0xaec2c681310fc5 0x1e4c0a08ba701ae 0xa400a86e50dda 0x326389813a802b) (w 0x324069c18d03b1 0x1b40f489b90b82 0x13a432f80f70006 0x16442b887130dde)))) (q (q (q (w 0xe33d858f0f22 0x1c3c1c683371641 0x297c02888bd074e 0x26d4001803f0092) (w 0x1b6c41e85ef0d12 0x1c4c38a86d50e36 0x21c01480150dde 0x82413982568007)) (q (w 0x25fc2558128802b 0x60c24c8b5d0b0e 0x280404e81a5011e 0x19042c7865f0b32) (w 0x50400a865b0cf6 0x2c12064c0d70b1a 0x69404781650b12 0x35c32d865f1016))) (q (q (w 0x19ec3208141097a 0x38e255855681bf 0x19840d2827900a2 0x150c06b865b0db6) (w 0x95c09280c90092 0x35c2c6827904b6 0x2e6c3a240c98282 0x1a7417e803f009e)) (q (w 0x91c41e886101be 0x190406487770dfe 0x7ac05940c98cf6 0x1dac3bf8543059e) (w 0xa436d80c90df2 0x24285811a81bf 0x96a004ca011546 0x243e5800f14c6))))) (q (q (q (q (w 0x218429880150422 0x1b9c416814112fe 0x1b8437288570dda 0x19ec32080df0da2) (w 0xa406b865b0b1a 0x15ac1af855c8013 0x1dc111822d0cda 0x50c00782d8802b)) (q (w 0x164432f80f7002a 0x196c298866b0f22 0x19ec320836701ae 0x1c4200ac6db0cc2) (w 0x21c00180090aee 0xe3c52b88128007 0x37e01f802900ef 0x28040b2818302d5))) (q (q (w 0x162451640e99016 0x75c007832102ca 0xa00fc2d9003e 0x202a001c0870ae6) (w 0xbf4015410185c2 0xe9c2bb88bd071e 0x40401f804f17ba 0x163412d80130346)) (q (w 0x5040c5809301ae 0x21c0018b190052 0x2bba082c08700d6 0x216c24c827902be) (w 0x4043f586470ae6 0x96c12e81250422 0x62c58c80930282 0x35c2c6867b0c82)))) (q (q (q (w 0x21c082806b0052 0xe0438a4d0006 0x2ea043c17f0455 0x1df43c885910282) (w 0xa40018229094a 0xc8405240bb8e32 0x1bf43b880be814b 0x8a40a081990aa6)) (q (w 0x1df433d86410b1e 0xc01480bb0e32 0x2fe0a088348177 0x2ba080c8970cf5) (w 0xb3439e80f5117a 0x4fc09c88d1007e 0x4045ce81690b22 0x8a40148791106a))) (q (q (w 0x1b943b586f90006 0x9543e880a2815f 0x197c4c080f70116 0x1644304813f039e) (w 0x28e06b865b0f22 0x7643f5817b00fd 0x35c2c7858d0146 0x26e42db849b0cf6)) (q (w 0x8a401480af137e 0x1dac37c84e90006 0x28e00180870dca 0x282057c5730175) (w 0xb3c13a82cd0eee 0x2fc09181b1173a 0x13a433d858f0282 0x22c03f40a18052))))))) (q (q (q (q (q (q (w 0x37c067874480ff 0x1fc17884c105fa 0x2bc05081eb03d2 0x274024804f0086) (w 0x13a405d80030452 0x163433d86410282 0x1fe01480a301ae 0x4c2043c087017d)) (q (w 0x1bb403487e3036a 0x504001807f015e 0x35c2c686db0bde 0x1a658c80290146) (w 0x1a405d85730011 0x60c0d2813a8013 0x163c08081d70cbe 0x1fe06b865b0cf6))) (q (q (w 0xe3419b89910455 0xfc52f88ab074e 0x1c5c36a867b0c9a 0x7c0f4813a8143) (w 0x1c4c37782290aa6 0x91454280148147 0x1fc0d280a30e36 0x163c11480a10cbe)) (q (w 0x1bbc06b865b0cf6 0x1f1c36a87150e26 0x2ec03480090e2e 0x1aa004c0030052) (w 0xc58c8029010e 0x1a62c680b08007 0xa4035814101ae 0x29340048b190316)))) (q (q (q (w 0x163401e40038006 0x2c640c580d702ee 0xe01480030012 0x2600184a510c9) (w 0x12f201ec5430165 0x1bf40b38861014a 0x1fe0a0867b0c82 0x322043c06b0ef9)) (q (w 0xa400480870ae6 0x159432a808700fe 0xa40048003016e 0x14c410887ca80ff) (w 0x2804074854312fe 0xc8406b865b12ea 0x19045ae814105b2 0x3c12d40878cf6))) (q (q (w 0x163407480870f26 0x196c4ba86e10da2 0x50416c832101ae 0x21e33d864116ba) (w 0x13dc0e685730095 0xfc23c86d906ee 0x19ec416864d010e 0x50437382d905fa)) (q (w 0xc03f86e90dca 0x2f4a03fc0290012 0x69438986ef00a2 0x1b5432a800701ee) (w 0x35c2d6865b00fe 0xc00480b70ae2 0x17b412540078052 0x262b885ad0caa))))) (q (q (q (q (w 0x1d1406781cf059d 0x73c12d407f809e 0x28646881d6810f 0x21a051c9af15b9) (w 0x15c453c80a58bc6 0x280c01440af90ba 0x20c40d08bb28163 0x27c1a381fd03ba)) (q (w 0x197c04080850d6a 0x26fc24d89748177 0x1d6405fc7d10c6e 0x1bf405080f70ee2) (w 0x17442d6865b011e 0x2ec2b880d70cbe 0x13a425c89af15ba 0xf43c340bb8052))) (q (q (w 0x5a40f586fd0ee2 0x1a064c7410db6 0x14d205dc6e90176 0x5fc1dd81d904aa) (w 0x24a457080d5092e 0x35c32d85710ba2 0x21742d086b6819f 0x33c029809f0842)) (q (w 0x1d6a029c0810052 0xf205fc777017e 0x33e13c854301c6 0x14c0f58661017e) (w 0x3dc0508599016e 0x23c2c885d10cb6 0x15c436d80d7010a 0x12e4014865f0f22)))) (q (q (q (w 0x14e2b980a309d2 0x1a01ec1eb0079 0x2ea029c0bb00a6 0xf402540a38ae6) (w 0x1bb436d86e10da2 0xa402980a3007b 0x2b22051c0070972 0x2ee01480a30ae6)) (q (w 0x28e051802900fe 0xa405180bb0079 0x22ea051c0070972 0x31405dc9b904e2) (w 0xbf4550833b02f6 0x1e0435a8439083a 0x2042cc80a10ee2 0x185404780850116))) (q (q (w 0x260456e80f70bf2 0x174432f87910b22 0x1d0401480a30ae2 0x32205fc0291592) (w 0x1c05f80290972 0x44c3618b86817f 0x2e9c45d82bb0d9e 0x762064c5710bf2)) (q (w 0x9c412980d58f96 0x1d6c064809e81c7 0x2e9c16489bf0fa2 0x1ddc35b869d01c6) (w 0x22c04085990f06 0x3dc05b808f010a 0x7ac0f687910b22 0x15c42e8865f0142)))))) (q (q (q (q (q (w 0x2840f580cf0052 0x197c36d86610972 0x15c42e880290b32 0x260456e89190ae6) (w 0x1fc25387910b22 0xa400380bf0ae6 0x27e374807f8146 0x27c01ec5730079)) (q (w 0x1fc01480070972 0x2540ea80ae80ff 0xfc003807f0052 0xa40bb8152812b) (w 0x2dbc174409f80fe 0xc7c20180270616 0x196c538802b0ea2 0x19e2013cadd01ae))) (q (q (w 0x1bd40ff857b0176 0x2b744ac840d0786 0x22f404a82fd0e96 0x196c05b80f301be) (w 0x35c00486230bf2 0x1fc04f87910ae2 0x10c024803f000e 0x9a004c02900a6)) (q (w 0x12456e809306ea 0x12e432f80110aee 0x3fc56e8093013e 0x1c03f8009094e) (w 0xf437480098052 0x1c25c80290012 0x8f450140079632 0x4d2004c04f0ae2)))) (q (q (q (w 0x7140f1814f032e 0xc2013c26704da 0x18f4041402b936a 0x6bc44640318b5a) (w 0x1e1c20c84210866 0x1d340488586807b 0x71c2be83bb007a 0x26d44df89b90baa)) (q (w 0x17e432d808100da 0x35c031865f0aca 0x93c2ba87870ae2 0x1d0437e87710052) (w 0x5600a87ae807b 0x1c3b28ac90079 0x15cc01ec6e90052 0x16ec0a480d48087))) (q (q (w 0x14c2029c1eb1372 0x26d42a189b915ea 0x9c102818f0ed2 0x196c04080b70b32) (w 0x159400485f90ba2 0x12e42b880d71406 0x26fa03fc4e9009e 0xa2041c5990b0e)) (q (w 0x13bc298407f80fe 0x340e38aa103b2 0x26e402985d5001e 0x150c3ae8763001f) (w 0x12e41278769136a 0x196c2fc87910c2a 0x280c2b2806d01ae 0x13c2b885d10b32))))) (q (q (q (q (w 0x10c014807f0012 0x340694009800e 0x1b44dc80830b82 0x15dc004400d83d2) (w 0x18540074009807a 0x166406b865b0f22 0x3e02785710ba2 0x14403a80730af9)) (q (w 0x196c32a865f0092 0x1c44ed405381ae 0x124028406f80de 0xf40048bdc80e3) (w 0x6a44da800c8013 0x16642fc876b0efe 0x1704069400d8ba2 0x6a40f489b90276))) (q (q (w 0x88a03ac5d10b32 0x12a40c784bb060e 0x6744da80750956 0x15942cc806d001a) (w 0x17e4127804f1406 0x196c31f85710ba2 0x36274802901ae 0x15c42fc89b500e9)) (q (w 0x1c403ac05300de 0x1d14246805300de 0x3439e873b0de6 0x2e9a006c02909d2) (w 0xb242ec853103c2 0x50c09d85870a8e 0x91c0d481e9003e 0x196c3bb87830efe)))) (q (q (q (w 0x1744027859901ae 0x280c2b2806d0ae2 0x1dec00781a8803f 0x174402785990ed6) (w 0x280c2b2806d0ae2 0x1d424c8014801f 0x150c2b885d10b32 0x267c0a18222802b)) (q (w 0x54255876f031e 0x7c2a189b5001e 0x280c2b2859900da 0x15c42e885f9009e) (w 0x3e06b865b0c7e 0x54029806f00e1 0x1cec3798745091a 0x24006800f0e7a))) (q (q (w 0x1c12780290086 0x293401e4009807a 0x81443540098012 0x25ec01388c3092e) (w 0x20c4da8786801b 0x244008874b0062 0x2dc036800d15ba 0x174432d808101ee)) (q (w 0x35c32f85910bf2 0x2f1c01487910ae2 0x261a006c009000e 0xfc3b28775074a) (w 0x360048029001a 0x4a41408237174d 0x7a40f580910fa2 0x18c3c3874d0eb2)))))))) (q (q (q (q (q (q (q (w 0x197c07b80110e96 0x35c32d87910b22 0x142007c0290dfa 0x1d3c2a1805300de) (w 0x1443c3401f8092 0x1d940d582fd12b2 0x124008874b003e 0x196c37e800f007e)) (q (w 0x1d1c3c880d70c46 0x24014800d094e 0xd44105400d978e 0x6a00fc4a5001f) (w 0xe9408b803300b6 0x39c10289f88037 0x6c59686550102 0x1d944bb869b00aa))) (q (q (w 0x35c32d8771107a 0x7c00880290dfa 0x1d640b387328037 0x4400d87870e9a) (w 0x245e3800d003e 0x204033400d800e 0x6e480802900a6 0x9e0928127102d)) (q (w 0x108405a87690036 0x196c36d866111b6 0x18a00dc57701ae 0x23404880510106) (w 0x17e44da85d100a6 0x1da401380318ae2 0x6c56e80110e96 0x15dc01480d70cb6)))) (q (q (q (w 0x1b6c3308b128037 0x13440ce88db0842 0x6e00d84a712ce 0x9c3a580310e91) (w 0x6742bb80d70cb6 0x2f1c014801b0022 0x7c00dc009001a 0x88c29840098012)) (q (w 0x150c029804900de 0x1d843ae8015136a 0x93c3b486f7105e 0x35c32d85710bf2) (w 0x6c00680290aee 0x1e0048007178e 0x1e0038a4d0dd2 0x2639b800b0e89))) (q (q (w 0x8940e284fb01d5 0x3945c081b505fa 0x8bc23583bb1256 0x3f460580cb0af2) (w 0xa40c58b190126 0x2e003810302ee 0x111c1bd845d161d 0x2e0418f83050a8a)) (q (w 0x13c3ac83c3078a 0x188c30a859101fa 0x1dc437e87910c56 0x35c02e84210052) (w 0x15e43a0818b0126 0x2c640bb800b001b 0x872005c4b9000e 0x15e4235892b005e))))) (q (q (q (q (w 0x40c0bb8c0b0196 0xbac3a84015800e 0x62c06185750e72 0x2c00a800d000e) (w 0x2e25c80071632 0x109409c809710cd 0x17c3e684c30846 0x1d742b987690b56)) (q (w 0x24c2e581030972 0x2f74027818b1632 0x178c330866b0aee 0x11042b886db01ae) (w 0x36014800b000e 0x243441f835b088d 0x67200ac30509fa 0x1d2c2b980150846))) (q (q (w 0x18ac32d80c11702 0x158c1e18bdf0c2a 0x3420d879101ae 0x2c5ee804f0b96) (w 0x2c6404980130052 0x302a005c0070316 0x15d45aa400d8196 0x13c1498aa70986)) (q (w 0x24c2b885630bc6 0xa4003818b1632 0xe0058003016e 0xeb429784970c59) (w 0xdea005c68f091a 0xff41c9800b009e 0x2e0420482fd0842 0xcdc11783bb01fa)))) (q (q (q (w 0x188c30a846b1256 0x62c06b865b0f22 0xe4c57d84948017 0xcdc00980fd06f6) (w 0x185400580f10e82 0x8bc235892b0f22 0x40c3b28c0b0aea 0x1a005c029000e)) (q (w 0xfa4223401b8596 0xc7c18280150a8a 0x18ac30a8bdf1702 0x20fa00ac3c30f22) (w 0x151422f82ff0322 0x3b4048844d07ea 0x1d641e183c5002a 0x188c30a85910972))) (q (q (w 0x1d2c37e87910c56 0x4c0c580d70cb6 0x1d04003800b0eca 0x3c40778008803f) (w 0x1d2c0bb801f009e 0xa400580d70cb6 0x12e4003818b0026 0x70c0ca81ee8013)) (q (w 0x32c0be82150426 0x2e2bb84b115fa 0x20401d82210269 0x5f417580150ec6) (w 0xf1425c84b115fa 0x18ac20d8bdd0b22 0x196c3a587910c46 0x68c005818b01ae)))))) (q (q (q (q (q (w 0x17442cc85770026 0x245ee804f0ae2 0xe00180070052 0x13c11d833713e1) (w 0x1d8425887390196 0xe82004c18b0026 0x11ac4f883db07e6 0x2400d80cb045e)) (q (w 0xc003801301fa 0x2f1c3b440098052 0x1d8439c8751008a 0x62c06b865b0e96) (w 0x3b4030400b8026 0x62c3c8862300ae 0x54022877c802b 0x196c3a585750eb2))) (q (q (w 0x1bf4005801301ae 0x1c00180090316 0x1ec00540158e82 0x132c2e883930b32) (w 0x13c004841b0ae2 0x540358bdd0606 0x1c0c580290006 0x1772004c0110007)) (q (w 0xe9403d800b85fa 0x1d943ac8bf30316 0x5600480070006 0x256420380910039) (w 0x2c3c886231702 0x12a4275845f08c2 0xf0c33b8733024e 0x2e543b185430316)))) (q (q (q (w 0x15cc3b480090836 0x5400181a3074e 0xe00a8577000e 0xc36f40078dd2) (w 0xc2bb80068007 0x1e3fe81008007 0x3e2004c0990041 0x18942d6801714be)) (q (w 0x3ac09b82fd0816 0xa42508a5911ee 0x6da005cadd0006 0x47407b8081016e) (w 0x13c00182190052 0x5600182190052 0x9dc3854017847e 0x1ec4005401b8d4e))) (q (q (w 0x241b88afd0f6a 0x2c43a0400b8006 0x137a00ec00314b2 0x11ac11888811182) (w 0x3f427881110196 0x7e001816f0942 0x2c00f85770039 0x26001800906e2)) (q (w 0x1b52005c0030001 0x4ba00fc6a104ee 0x1ac2013c71113e6 0x1c440148085013a) (w 0x13a40148027009e 0xc60208570805f 0x1a9c385873d010a 0x1b7c0148003005e))))) (q (q (q (q (w 0xbc2b989ac805f 0xbe0048afd0016 0xc01382410e15 0x7a013c6df0052) (w 0xdc4013801b0162 0x2457e802f15ba 0x4bc2bb8132804f 0x3054571402f95c6)) (q (w 0xbe014802f0077 0x1c2c39e8c150061 0x9c0148003005e 0x7a40a2402f8012) (w 0x504021c1b1007b 0x1b4437086d50dca 0x240148003005e 0x6c01d80b0805f))) (q (q (w 0xbc00f8027005e 0x29ec2bb80b8803f 0x7c0c58b190aea 0x260148009004e) (w 0x92427f8a0d0269 0x7d410381a1029e 0xc25081f303f6 0x7640bf8234803f)) (q (w 0x4b4095813705b6 0xc07081f5040e 0x5c36f40278052 0xee0048afd005f) (w 0xec022c0171761 0xec2bb8bfb0012 0x1c2c00d82408013 0x5a4014401b8162)))) (q (q (q (w 0x214356403b8e72 0x1260148a030e22 0x2140a281cf0cbd 0x1cec37986a70e16) (w 0x42b989ad0092 0xa4001803b03d2 0xc00d403b95fa 0x6e56e83710052)) (q (w 0x51201dcafd0076 0x1b7a024c86d059a 0x15dc000403b8076 0x6c01d80518006) (w 0x13f424e835c8037 0x2f841bf80538c6e 0x4fc1de833b0fa2 0x1cc03e84c30d56))) (q (q (w 0x185431185e310e6 0x19dc58b85630e0a 0x1abc35987910ae2 0x13c4d685cb020e) (w 0x44429383710aea 0x4c0c584f11632 0xa400480030036 0x6e01d8bb10076)) (q (w 0xbe0288afd005e 0xee001809b036d 0xc10c85650051 0x1acc52186aa80ab) (w 0x62c0838103001a 0xc10c802900aa 0x6c017803b016e 0x33401c400d8012))))))) (q (q (q (q (q (q (w 0x343c8862b018e 0x6c017803b016e 0xc01640098012 0x27cc13b8048801b) (w 0x1bdc3ae86ad0e22 0x90200dc0030052 0x1ad4014800304ee 0x2c56e86e90e32)) (q (w 0xc00483750432 0xfc03b402d8ae6 0xf4c2bb843e805f 0x197c04088c313da) (w 0xc4c4238001005e 0x6001802911b6 0x17bc2cd85ad0009 0x1bbc38986a30e6a))) (q (q (w 0xdc412086db0ae2 0x26b4014800115ba 0x241ba8219005a 0x181426a40018006) (w 0x2cc43981450ace 0x2bcc36d867703d2 0x2f4376804b1126 0x1b4437086a10daa)) (q (w 0x26b401484b90002 0x241ba8219005a 0x29432f40018006 0x1601485710362) (w 0xa40a985770035 0x400183750432 0x36a00dc009005a 0xa437086d1007a)))) (q (q (q (w 0x504017c6d50006 0x1b5401cc6e50dda 0xb44d680010036 0x241ba82190052) (w 0xc3c43140018006 0x15dc01284950bba 0x2c64278818b01fa 0x15d44d68111074a)) (q (w 0x241ba821915fa 0x130a00dc0010006 0x2b140a080259732 0x2c640c580290036) (w 0x457e8575135a 0xc00483750432 0x2b145cc878e8037 0x6c3508bed0112))) (q (q (w 0x2bf458c857514f6 0x86401480010316 0x6001800906ea 0x15c450180410e79) (w 0xa2004c0290006 0x7c200dc0030062 0x2182016c00307ae 0x25cc3be89810f32)) (q (w 0x2592018c6e91592 0x4bc24f81a704e2 0x26045b4859f1452 0x4cc3b880310126) (w 0x1ba456486fd0e82 0x8c2018c0290006 0x6c3b0403b88de 0x12841a9820a807b))))) (q (q (q (q (w 0x6c3be403f8006 0x2c56e87190126 0x72006c6e9001a 0x90456e401b8126) (w 0x8d416d401d952e 0x4340d0812d0256 0x40148291040e 0x15e400f80030392)) (q (w 0x1062b9800d801a 0x177c3f88aa10e71 0x137450e813704ba 0x14fc19b8135040a) (w 0xbf420a820b0a9a 0xa4010808101d6 0x8600184a1043e 0x8456e80931649))) (q (q (w 0x1c44020800d0052 0x3e00184a1001e 0x1f8c255812501b1 0x1d84010c14101ba) (w 0x163404581e903d6 0x35c00482cf174e 0xc014876904f2 0x26020800f0e22)) (q (w 0x1404080350031 0xc000876904f2 0x24020800d0e22 0x1c44049803c800b) (w 0x16007800515ba 0x1b545318a590071 0xc0148041000a 0x65c2888b3c800b)))) (q (q (q (w 0xa240fd8a810372 0x17bc013826f051a 0x13c2d485a30b1e 0x8640008029002a) (w 0x140068003003e 0x262ba80058dbe 0x15dc008801b0e31 0x36002802d15ba)) (q (w 0x4457185770061 0x13a4006802d15ba 0x15dc026400d800a 0xc006816f0052) (w 0x2ae2007c009000a 0x562fb867304f2 0x2b6a00cc0510009 0x5200dc00302de))) (q (q (w 0xa400d87fd0eea 0x34007800302de 0x2b7404980050012 0x2b8c00285770032) (w 0x15d45314009800a 0x296437281410086 0x2436886e10daa 0x11400280030052)) (q (w 0x12844d24005800a 0x16ac01f8c030006 0x62c0498013178e 0x92004c0051632) (w 0x244f987b50b56 0x140c58b190052 0x68411a40098dbe 0x173c33e400d8006)))))) (q (q (q (q (q (w 0x1e7434780470ffa 0xcc419383930f16 0x10ec1a682fb07fa 0x32c01d892b006e) (w 0x62c07e802908d6 0x3400485771632 0xc00284f10002 0x560b7877c801f)) (q (w 0x340048577001e 0x66002800309e2 0x13c06b80691015 0x643a081410316) (w 0x2c6400485770052 0x6600284f1001a 0x5600185770029 0x8c17089c500b5))) (q (q (w 0x50406b858d0986 0xa40078019002a 0x34004818b1632 0x400284f101fa) (w 0x242bb86e9178e 0x1600284f1001a 0xc014800b0039 0x2e38c87b50013)) (q (w 0x1d145aa8087059d 0x35c2c68a030cbe 0x2dc2b28738801b 0x1ed4001800d0156) (w 0x2a4209400f8052 0x4001800f11b6 0x440068028801f 0x1ed40078add0126)))) (q (q (q (w 0xac056400f8e22 0x1bdc3b187510e72 0x23c3b482cf0eba 0xa436d85ef001a) (w 0x1400780030f6a 0x10b43df400d8802 0x400688db0626 0x16ac120400b8016)) (q (w 0xc014800b15ba 0x197a005c7110f6a 0x84014400d810e 0x22c3b0858d0006) (w 0xc8c0f481eb001a 0x17bc3b48279059e 0xa406b858d0db6 0x2e38887b50016))) (q (q (w 0x21cc05985671789 0x4e40a081cb03d2 0x36c44986770db6 0xa437086d1005e) (w 0x1b9c3768a630daa 0x1ed4005800d800a 0x312005c6df002e 0x4fc032863100e6)) (q (w 0x9e437b80790986 0x1da427880d10882 0x35c2c680930f6a 0x2c6401487910b22) (w 0x14a007c00b0316 0xf145f08aa10fa2 0xa4c5568a43077a 0x1d8c0c580030e72))))) (q (q (q (q (w 0x188433b8873103e 0x164433d87f101ae 0x1d4400280290f22 0x4637b875d0016) (w 0x14a200ac8e50381 0x72c24b84dd13ae 0xb8c2cb813503ce 0x5415d81d1036a)) (q (w 0x1d9400883a7018e 0x81409f814113e6 0x3c13c80790986 0x35c43985ef0b1a) (w 0xc27886770db6 0x1401487df0ec6 0x1ed43b4818b1632 0x2122007c6df0016))) (q (q (w 0x79c0ed81f5014e 0xa40ec8101026e 0x163c0bf80010006 0xa340fb40118cf6) (w 0x5600080030436 0x7d200cc003040d 0x41468015027a 0xa400780330432)) (q (w 0x1f7c00184f1000a 0x80400c40158016 0x8d400a8011009e 0x13c43ef800f0432) (w 0xc014800b01fa 0x2c2bb80088017 0x260058ae3178e 0x2c00485750019)))) (q (q (q (w 0x27f41bd868e8013 0xff41c985d30f16 0x19ec5ba87f10842 0x24ac1dd83d5066e) (w 0x3f40c5846b045e 0x2c001800909e2 0x72c02c400d8052 0x1c1426189cd040a)) (q (w 0x4c54b87810e82 0x35c2c6867710e6 0x3400280290aee 0x62c58c8093178e) (w 0x1d64001800b0012 0x16342b180b70466 0x62c049800d01ae 0x2c00485771632))) (q (q (w 0xa400585771592 0x2407e84f101f6 0x15dc5f9800b0002 0x15dc37480090016) (w 0x1600b80018016 0xa40008011000d 0x13c42bb823502fe 0xa4027800501fa)) (w 0x2c00080030432 0x1712 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h62 h67 h69 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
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
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1227,Z2170,Z3635⟩,⟨Z512,(R u32 Z1407 32),(R u63 Z2396 63),Z3895⟩,⟨Z779,Z1754,(R (R Z2750 u119 119) u125 125),Z4017⟩,⟨Z1025,Z1985,Z3321,(R Z4158 u56 56)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1274,Z2223,Z3719⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),Z2525,(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R u128 Z2900 128),(R Z4056 u48 48)⟩,⟨(R u69 Z1069 69),Z2044,Z3451,(R u69 Z1069 69)⟩⟩,⟨⟨Z305,(R u82 Z1325 82),Z2276,Z3789⟩,⟨Z631,(R u32 Z1503 32),(R (R Z2620 u55 55) u59 59),Z3949⟩,⟨Z935,Z1880,Z2965,(R Z4110 u56 56)⟩,⟨(R u82 Z1119 82),Z2070,Z3517,(R u82 Z1119 82)⟩⟩,⟨⟨Z401,Z1370,(R u62 Z2337 62),Z3858⟩,⟨Z718,(R u32 Z1623 32),Z2682,(R Z3973 u79 79)⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),Z3117,(R Z4135 u48 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2117,Z3578,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,(R Z2193 u59 59),Z3642⟩,⟨Z522,Z1423,(R u63 Z2402 63),Z3901⟩,⟨(R u32 Z785 32),Z1768,(R u62 Z2761 62),Z4036⟩,⟨(R Z1044 u5 5),(R (R Z2005 u111 111) u119 119),Z3327,(R Z1044 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1288,Z2250,Z3735⟩,⟨Z600,Z1479,(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R Z2908 u119 119),(R Z4061 u56 56)⟩,⟨(R u18 Z1081 18),Z2052,Z3464,(R u18 Z1081 18)⟩⟩,⟨⟨Z317,(R u82 Z1332 82),(R Z2299 u61 61),Z3800⟩,⟨(R u69 Z653 69),(R u62 (R u32 Z1513 32) 62),(R (R Z2641 u119 119) u123 123),Z3954⟩,⟨Z941,(R u69 Z1887 69),(R u62 Z2978 62),(R Z4115 u48 48)⟩,⟨Z1129,Z2083,Z3538,Z1129⟩⟩,⟨⟨Z405,(R Z1391 u123 123),Z2357,Z3868⟩,⟨Z722,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2700,(R (R Z3977 u56 56) u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4139 u48 48)⟩,⟨(R u32 Z1184 32),(R u34 Z2128 34),Z3594,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1251,Z2200,Z3682⟩,⟨Z530,Z1430,(R u128 Z2477 128),Z3908⟩,⟨(R u32 Z794 32),Z1780,Z2783,(R Z4041 u48 48)⟩,⟨(R u69 Z1052 69),(R (R Z2010 u111 111) u119 119),Z3337,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1299 18),Z2255,Z3763⟩,⟨Z614,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),(R Z4095 u56 56)⟩,⟨(R u18 Z1094 18),Z2057,Z3489,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z323 u5 5),Z1344,Z2309,Z3816⟩,⟨Z671,Z1532,Z2647,(R Z3961 u79 79)⟩,⟨Z961,(R u69 Z1894 69),(R Z3017 u126 126),(R Z4124 u48 48)⟩,⟨Z1141,Z2091,Z3543,Z1141⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1395 32),Z2368,Z3879⟩,⟨Z729,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3985⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4145 u56 56)⟩,⟨(R u32 Z1199 32),(R u98 Z2151 98),Z3615,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1260,(R (R Z2219 u111 111) u123 123),Z3696⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1447,Z2499,Z3913⟩,⟨Z821,(R (R Z1796 u67 67) u97 97),(R Z2801 u126 126),(R Z4046 u56 56)⟩,⟨(R u69 Z1059 69),Z2040,Z3424,(R u69 Z1059 69)⟩⟩,⟨⟨(R u69 Z282 69),(R u82 Z1316 82),Z2259,Z3774⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2594,(R Z3940 u79 79)⟩,⟨Z922,Z1854,(R (R Z2959 u123 123) u125 125),(R Z4105 u48 48)⟩,⟨(R u82 Z1108 82),Z2063,Z3496,(R u82 Z1108 82)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3835⟩,⟨Z707,(R (R Z1550 u96 96) u126 126),(R Z2673 u56 56),(R Z3969 u79 79)⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64),(R Z4129 u56 56)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3560,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z497,(R u32 Z1401 32),(R Z2379 u126 126),Z3883⟩,⟨(R Z749 u31 31),(R u98 Z1739 98),Z2736,Z4005⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4150⟩,⟨Z1214,(R u98 Z2160 98),Z3619,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1230 u96 96),Z2172,Z3637⟩,⟨Z513,(R u32 Z1411 32),(R u63 Z2398 63),Z3896⟩,⟨(R u32 Z780 32),Z1763,(R Z2751 u125 125),(R Z4025 u48 48)⟩,⟨Z1027,Z1988,Z3323,Z4160⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1282 u73 73) u81 81),Z2226,Z3722⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),(R (R Z2537 u81 81) u97 97),Z3923⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R u128 Z2903 128),Z4057⟩,⟨(R Z1071 u81 81),Z2045,Z3460,(R Z1071 u81 81)⟩⟩,⟨⟨Z308,(R u82 Z1328 82),Z2281,Z3792⟩,⟨Z634,(R u62 (R u32 Z1504 32) 62),Z2623,Z3951⟩,⟨Z936,Z1881,(R u62 Z2966 62),Z4111⟩,⟨(R u82 Z1120 82),Z2076,Z3521,(R u82 Z1120 82)⟩⟩,⟨⟨Z402,Z1381,(R u62 Z2339 62),Z3860⟩,⟨Z719,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2696,(R Z3974 u79 79)⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R Z3121 u123 123),(R Z4136 u48 48)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3579,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1242,(R Z2195 u59 59),Z3644⟩,⟨Z524,Z1424,(R u128 Z2473 128),Z3902⟩,⟨Z788,Z1769,(R u62 Z2762 62),Z4038⟩,⟨(R Z1046 u5 5),(R Z2006 u111 111),Z3328,(R Z1046 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1290 18),Z2252,Z3739⟩,⟨Z606,Z1481,(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2912,Z4063⟩,⟨(R u18 Z1083 18),Z2053,Z3465,(R u18 Z1083 18)⟩⟩,⟨⟨Z318,(R u82 Z1334 82),(R Z2300 u61 61),Z3803⟩,⟨Z654,(R u32 Z1514 32),(R (R Z2642 u119 119) u123 123),Z3956⟩,⟨Z948,(R u69 Z1888 69),Z2995,Z4116⟩,⟨Z1130,Z2086,Z3539,Z1130⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1392 u95 95) u123 123),Z2359,Z3873⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2706,(R Z3978 u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4141⟩,⟨(R u32 Z1187 32),(R u34 Z2137 34),Z3596,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z184,Z1254,Z2205,Z3684⟩,⟨Z531,Z1436,(R u128 Z2481 128),(R Z3909 u48 48)⟩,⟨Z814,Z1789,Z2789,Z4042⟩,⟨Z1053,Z2011,Z3339,Z1053⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1303 18),Z2256,Z3765⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨(R u82 Z914 82),(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),Z4099⟩,⟨(R u18 Z1095 18),Z2058,Z3491,(R u18 Z1095 18)⟩⟩,⟨⟨(R u69 Z329 69),Z1349,(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z694,Z1534,Z2655,(R Z3963 u79 79)⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1898 69),Z3071,Z4125⟩,⟨(R (R Z1151 u31 31) u55 55),Z2093,Z3546,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z423 1),Z1398,Z2370,Z3880⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3993⟩,⟨(R u82 Z1008 82),Z1955,(R u128 (R u127 Z3295 127) 128),(R Z4146 u56 56)⟩,⟨(R Z1205 u56 56),(R u98 Z2152 98),Z3616,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1262,(R Z2220 u123 123),Z3697⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1452,Z2511,(R Z3914 u56 56)⟩,⟨(R (R Z826 u79 79) u96 96),Z1799,(R Z2804 u126 126),Z4048⟩,⟨(R u69 Z1063 69),Z2041,Z3432,(R u69 Z1063 69)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2262,Z3784⟩,⟨Z622,Z1500,(R (R Z2615 u55 55) u59 59),Z3941⟩,⟨Z924,Z1866,(R (R Z2960 u123 123) u125 125),Z4106⟩,⟨(R u82 Z1109 82),Z2064,Z3498,(R u82 Z1109 82)⟩⟩,⟨⟨Z392,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3837⟩,⟨Z713,(R (R Z1552 u96 96) u126 126),Z2679,(R Z3970 u79 79)⟩,⟨Z970,(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),Z4131⟩,⟨Z1161,(R (R Z2114 u73 73) u97 97),Z3572,Z1161⟩⟩,⟨⟨Z498,Z1403,(R Z2380 u126 126),Z3884⟩,⟨(R Z750 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z4007⟩,⟨(R u82 Z1012 82),(R Z1982 u55 55),Z3317,Z4153⟩,⟨Z1215,(R u98 Z2161 98),Z3620,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1235,Z2185,Z3639⟩,⟨Z518,(R u32 Z1412 32),(R u63 Z2399 63),(R Z3897 u79 79)⟩,⟨Z782,Z1764,(R (R Z2752 u119 119) u125 125),(R Z4030 u56 56)⟩,⟨Z1032,Z1991,Z3324,(R Z4162 u56 56)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1285 u73 73) u81 81),Z2231,Z3724⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2904,Z4059⟩,⟨Z1076,Z2046,Z3462,Z1076⟩⟩,⟨⟨Z309,(R u82 Z1329 82),Z2283,Z3794⟩,⟨(R Z643 u5 5),(R u62 Z1509 62),Z2630,(R Z3952 u48 48)⟩,⟨Z937,(R u69 Z1882 69),(R u62 Z2971 62),Z4112⟩,⟨(R u82 Z1121 82),Z2077,Z3524,(R u82 Z1121 82)⟩⟩,⟨⟨Z403,(R (R Z1389 u95 95) u123 123),(R Z2351 u48 48),Z3861⟩,⟨Z720,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2697,(R Z3975 u79 79)⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u62 Z3194 62),(R (R Z4137 u48 48) u56 56)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3589,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1247,(R Z2196 u59 59),Z3661⟩,⟨Z525,Z1428,Z2474,Z3904⟩,⟨(R u32 Z789 32),Z1777,(R Z2776 u56 56),Z4039⟩,⟨(R Z1048 u5 5),(R (R Z2008 u111 111) u119 119),Z3333,(R Z1048 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1293 18),Z2253,Z3745⟩,⟨Z612,Z1490,(R u34 (R u18 Z2560 18) 34),(R Z3931 u48 48)⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2922,Z4083⟩,⟨(R u18 Z1087 18),Z2055,Z3467,(R u18 Z1087 18)⟩⟩,⟨⟨Z319,Z1337,(R Z2302 u61 61),Z3806⟩,⟨(R u69 Z664 69),(R u62 (R u32 Z1515 32) 62),(R (R Z2645 u119 119) u123 123),(R Z3957 u56 56)⟩,⟨Z950,Z1892,Z3001,(R Z4120 u56 56)⟩,⟨Z1132,Z2088,Z3540,Z1132⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2362,Z3874⟩,⟨Z725,(R u34 (R u1 Z1666 1) 34),Z2710,(R Z3979 u79 79)⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4142⟩,⟨(R u32 Z1190 32),(R u98 Z2145 98),Z3613,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨Z185,Z1256,Z2211,Z3686⟩,⟨Z536,(R Z1442 u96 96),(R Z2483 u111 111),Z3910⟩,⟨Z816,(R (R Z1794 u67 67) u97 97),Z2795,Z4044⟩,⟨(R u69 Z1057 69),(R (R Z2037 u48 48) u56 56),Z3341,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z276 69),(R u18 Z1305 18),Z2257,Z3769⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z3936 u56 56)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4103⟩,⟨(R u82 Z1103 82),Z2059,Z3493,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z330 69),Z1355,(R Z2324 u111 111),Z3830⟩,⟨Z695,(R (R Z1548 u96 96) u126 126),Z2656,(R Z3964 u79 79)⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1899 u97 97),(R (R Z3092 u59 59) u64 64),Z4127⟩,⟨(R (R Z1153 u31 31) u55 55),Z2096,Z3553,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1399 32),(R Z2376 u126 126),Z3881⟩,⟨(R Z747 u31 31),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3997⟩,⟨(R u82 Z1009 82),Z1958,(R u128 (R u127 Z3296 127) 128),Z4147⟩,⟨Z1211,(R u98 Z2154 98),Z3617,Z1211⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1265,(R (R Z2221 u111 111) u123 123),Z3704⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1453,Z2512,Z3916⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1800 34),(R Z2805 u126 126),Z4053⟩,⟨Z1064,Z2042,Z3437,Z1064⟩⟩,⟨⟨Z288,(R u82 Z1322 82),Z2267,Z3786⟩,⟨Z628,(R u32 Z1501 32),(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨Z926,(R Z1875 u5 5),(R (R Z2961 u123 123) u125 125),Z4108⟩,⟨(R u82 Z1113 82),Z2065,Z3500,(R u82 Z1113 82)⟩⟩,⟨⟨Z398,(R (R Z1367 u31 31) u59 59),Z2329,Z3841⟩,⟨Z716,(R u32 Z1618 32),Z2680,(R Z3971 u79 79)⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),(R u128 Z3110 128),(R Z4133 u48 48)⟩,⟨(R Z1176 u95 95),(R (R Z2115 u73 73) u97 97),Z3575,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1404,(R Z2381 u126 126),Z3885⟩,⟨Z777,Z1746,(R (R Z2747 u119 119) u125 125),(R Z4009 u56 56)⟩,⟨Z1021,(R Z1983 u55 55),Z3318,(R Z4154 u56 56)⟩,⟨Z1218,(R u98 Z2163 98),Z3632,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1236,(R Z2191 u59 59),Z3641⟩,⟨Z519,(R u32 Z1413 32),(R u63 Z2401 63),Z3898⟩,⟨(R u32 Z783 32),Z1765,Z2753,Z4034⟩,⟨Z1038,Z1997,Z3325,(R Z4163 u56 56)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1286 u73 73) u81 81),Z2233,Z3733⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3928⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R u128 Z2905 128),Z4060⟩,⟨(R u18 Z1077 18),Z2047,Z3463,(R u18 Z1077 18)⟩⟩,⟨⟨Z310,(R u82 Z1331 82),(R Z2297 u61 61),Z3799⟩,⟨(R u69 Z652 69),(R u62 Z1510 62),Z2636,Z3953⟩,⟨Z940,Z1886,(R u62 Z2972 62),Z4114⟩,⟨Z1126,Z2080,Z3536,Z1126⟩⟩,⟨⟨Z404,(R (R Z1390 u95 95) u123 123),Z2356,Z3866⟩,⟨Z721,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2699,(R Z3976 u79 79)⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u62 Z3195 62),(R Z4138 u48 48)⟩,⟨Z1182,(R u34 Z2125 34),Z3591,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1248,Z2198,Z3670⟩,⟨Z529,Z1429,(R u128 Z2475 128),Z3906⟩,⟨(R u32 Z791 32),Z1778,Z2782,Z4040⟩,⟨Z1051,(R (R Z2009 u111 111) u119 119),Z3335,Z1051⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1297 18),Z2254,Z3756⟩,⟨Z613,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),(R Z4085 u48 48)⟩,⟨(R u18 Z1089 18),Z2056,Z3488,(R u18 Z1089 18)⟩⟩,⟨⟨Z320,Z1341,Z2307,Z3813⟩,⟨(R (R Z667 u73 73) u79 79),(R u62 (R u32 Z1516 32) 62),(R (R Z2646 u119 119) u123 123),Z3959⟩,⟨Z952,(R u69 Z1893 69),(R Z3016 u126 126),Z4122⟩,⟨Z1135,Z2089,Z3542,Z1135⟩⟩,⟨⟨(R u1 Z420 1),Z1394,Z2364,Z3875⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),Z2719,Z3983⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4143⟩,⟨(R u32 Z1196 32),(R u98 Z2148 98),Z3614,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨Z187,Z1259,(R (R Z2217 u111 111) u123 123),Z3690⟩,⟨Z548,(R Z1446 u96 96),Z2488,Z3912⟩,⟨Z818,(R (R Z1795 u67 67) u97 97),(R Z2800 u126 126),Z4045⟩,⟨Z1058,Z2039,Z3385,Z1058⟩⟩,⟨⟨(R u69 Z277 69),(R u18 Z1306 18),Z2258,Z3773⟩,⟨Z618,(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨Z917,Z1852,Z2958,Z4104⟩,⟨(R u82 Z1107 82),Z2060,Z3495,(R u82 Z1107 82)⟩⟩,⟨⟨Z336,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3833⟩,⟨Z701,(R (R Z1549 u96 96) u126 126),(R Z2670 u56 56),(R Z3965 u79 79)⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),Z4128⟩,⟨(R (R Z1154 u31 31) u55 55),Z2102,Z3559,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1400 32),(R Z2378 u126 126),Z3882⟩,⟨(R Z748 u31 31),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),(R Z3999 u48 48)⟩,⟨(R u82 Z1010 82),Z1971,(R u128 (R u127 Z3298 127) 128),Z4149⟩,⟨Z1212,(R u98 Z2157 98),Z3618,Z1212⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1268,(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z565,Z1455,Z2513,Z3918⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1801 34),(R u128 Z2899 128),Z4055⟩,⟨(R u69 Z1065 69),Z2043,Z3445,(R u69 Z1065 69)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2275,Z3787⟩,⟨Z630,(R u32 Z1502 32),(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨Z934,(R Z1877 u5 5),(R (R Z2964 u123 123) u125 125),Z4109⟩,⟨(R u82 Z1115 82),Z2067,Z3505,(R u82 Z1115 82)⟩⟩,⟨⟨Z400,Z1369,(R u62 Z2335 62),Z3854⟩,⟨Z717,(R u32 Z1620 32),Z2681,(R (R Z3972 u48 48) u79 79)⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),Z3111,(R Z4134 u48 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2116 u73 73) u97 97),Z3577,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u32 Z1406 32),(R u63 Z2394 63),Z3886⟩,⟨Z778,Z1751,(R (R Z2748 u119 119) u125 125),Z4013⟩,⟨Z1023,(R Z1984 u55 55),Z3319,Z4156⟩,⟨Z1224,Z2166,Z3633,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
