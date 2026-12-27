import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2485004 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16845856947) (lf 16175194287) (lf 141838208024582)) (node (lf 6493974569610265067656) (lf 1504246261309063182) (lf 3293449) (lf 6493974569610265067656)) (node (lf 1417385) (lf 999917878962176198) (lf 3539303) (lf 1417385)) (node (lf 131403519221927) (lf 1859683) (lf 128656685744206) (lf 131403519221927))) (node (node (lf 11208417415) (lf 56630151028807) (lf 1085498367919587536) (lf 11208417415)) (node (lf 3691192343) (lf 62128917192783) (lf 3309861) (lf 3691192343)) (node (lf 819750800968704134) (lf 123709622509769) (lf 3416479) (lf 819750800968704134)) (node (lf 132503030849705) (lf 1071984270166999206) (lf 136355146301546) (lf 132503030849705))) (node (node (lf 13624369291) (lf 4899528713) (lf 70926621024345) (lf 13624369291)) (node (lf 1253401) (lf 8265082710607389065360) (lf 3391803) (lf 1253401)) (node (lf 32438747488267) (lf 23220420682) (lf 136349106503696) (lf 32438747488267)) (node (lf 3691405331) (lf 136904835670185) (lf 3691405331) (lf 3691405331))) (node (node (lf 81605370723237347941498886) (lf 129206509478091) (lf 8658034801) (lf 81605370723237347941498886)) (node (lf 1318945) (lf 14832804051) (lf 3424599) (lf 1318945)) (node (lf 7315234859) (lf 12987084341976316444704) (lf 117659958689846) (lf 7315234859)) (node (lf 1396146674501730326) (lf 138004481728715) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 9799024774) (lf 1532085) (lf 16040911055) (lf 9799024774)) (node (lf 10134659219) (lf 114912858300559) (lf 3375385) (lf 10134659219)) (node (lf 1368103) (lf 1777753) (lf 3457387) (lf 1368103)) (node (lf 1071953480082866342) (lf 1892455) (lf 123159664394326) (lf 1071953480082866342))) (node (node (lf 22541666230281) (lf 47834057990151) (lf 1085497268139327664) (lf 22541666230281)) (node (lf 5838659603) (lf 123709085573325) (lf 3408175) (lf 5838659603)) (node (lf 2751782921) (lf 119311441666201) (lf 3441023) (lf 2751782921)) (node (lf 16174686381) (lf 1908841) (lf 16174686381) (lf 16174686381))) (node (node (lf 5167521805) (lf 15638012103) (lf 136905641238745) (lf 5167521805)) (node (lf 119307817394327) (lf 47834460741651) (lf 3350935) (lf 119307817394327)) (node (lf 102816082665643) (lf 6510321741) (lf 113259898847256) (lf 102816082665643)) (node (lf 100067639189650) (lf 1117024664621220008) (lf 100067639189650) (lf 100067639189650))) (node (node (lf 113811198697611) (lf 1679437) (lf 3187075) (lf 113811198697611)) (node (lf 2214797329) (lf 16443449557) (lf 3359067) (lf 2214797329)) (node (lf 1450157) (lf 123710025212113) (lf 131953610063926) (lf 1450157)) (node (lf 12282380454) (lf 8781713157805590528170) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 79187223900077411688054791) (lf 1441952) (lf 70926084186193) (lf 79187223900077411688054791)) (node (lf 14161207443) (lf 8781650092566125297862) (lf 3408159) (lf 14161207443)) (node (lf 10847144907794660253702) (lf 66526963769431) (lf 3391859) (lf 10847144907794660253702)) (node (lf 1450033) (lf 1612345848116068390) (lf 126458870415456) (lf 1450033))) (node (node (lf 900812294652502150) (lf 127008023060679) (lf 203416228479026) (lf 900812294652502150)) (node (lf 100615582834835) (lf 132506252353743) (lf 3522863) (lf 100615582834835)) (node (lf 11342766217) (lf 136903762026649) (lf 83572547584016) (lf 11342766217)) (node (lf 16174686353) (lf 13282196222757367775272) (lf 16174686353) (lf 16174686353))) (node (node (lf 3154255887) (lf 15638143177) (lf 16712007896) (lf 3154255887)) (node (lf 972865490711134344) (lf 679955) (lf 3342661) (lf 972865490711134344)) (node (lf 102816082649227) (lf 15034196180) (lf 1245208) (lf 102816082649227)) (node (lf 7852171315) (lf 58830516477995) (lf 7852171315) (lf 7852171315))) (node (node (lf 927837190414786698) (lf 15906480331) (lf 3350935) (lf 927837190414786698)) (node (lf 6509830169) (lf 1761367) (lf 3318163) (lf 6509830169)) (node (lf 26941189316623) (lf 123710025113761) (lf 117660227125306) (lf 26941189316623)) (node (lf 31339772715033) (lf 132507057873101) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 13355786375) (lf 1745101) (lf 132507057856721) (lf 13355786375)) (node (lf 5704458261) (lf 1712209) (lf 3522847) (lf 5704458261)) (node (lf 127005875314855) (lf 66526963769417) (lf 3375481) (lf 127005875314855)) (node (lf 11879702701) (lf 131407277777063) (lf 128658296356966) (lf 11879702701))) (node (node (lf 10403045515) (lf 963883583378350214) (lf 16443408564) (lf 10403045515)) (node (lf 118209782145171) (lf 123709085556881) (lf 3473719) (lf 118209782145171)) (node (lf 15637749897) (lf 136903761928345) (lf 117657408552976) (lf 15637749897)) (node (lf 3691421747) (lf 136904835915977) (lf 3691421747) (lf 3691421747))) (node (node (lf 5301723147) (lf 5302231115) (lf 2056431) (lf 5301723147)) (node (lf 19193397270) (lf 1744981) (lf 3440975) (lf 19193397270)) (node (lf 1053944578930204810) (lf 15101321423) (lf 131953073193006) (lf 1053944578930204810)) (node (lf 1482901) (lf 1630361895557480490) (lf 1482901) (lf 1482901))) (node (node (lf 82209907429036952849072136) (lf 15906611405) (lf 3514795) (lf 82209907429036952849072136)) (node (lf 15100813465) (lf 1540278906820018198) (lf 3408231) (lf 15100813465)) (node (lf 1360113478899384334) (lf 1013431976714764448) (lf 136351925076026) (lf 1360113478899384334)) (node (lf 21072666674) (lf 131957301805228) (lf 21072666674) (lf 21072666674))))) (node (node (node (node (lf 1138823) (lf 12550758555) (lf 16040943847) (lf 1138823)) (node (lf 7674638247921714299016) (lf 1504246261309030414) (lf 3244303) (lf 7674638247921714299016)) (node (lf 1482921) (lf 999917878962176150) (lf 3211625) (lf 1482921)) (node (lf 96218744414351) (lf 7181492323) (lf 131955220676686) (lf 96218744414351))) (node (node (lf 13355901063) (lf 43435608825863) (lf 1085498367919587504) (lf 13355901063)) (node (lf 5838675991) (lf 53331750412305) (lf 3326245) (lf 5838675991)) (node (lf 1035923583082487942) (lf 136904298930391) (lf 3359103) (lf 1035923583082487942)) (node (lf 11879702673) (lf 1044962122311188646) (lf 1917034) (lf 11879702673))) (node (node (lf 13624500363) (lf 5973352521) (lf 70926621024313) (lf 13624500363)) (node (lf 48930482233367) (lf 8855378520966094717072) (lf 3440955) (lf 48930482233367)) (node (lf 58827831894059) (lf 23220338762) (lf 1179664) (lf 58827831894059)) (node (lf 3959840787) (lf 1117024664621465768) (lf 3959840787) (lf 3959840787))) (node (node (lf 96216999387275) (lf 129206509461643) (lf 8658034785) (lf 96216999387275)) (node (lf 270361) (lf 16443416787) (lf 3473751) (lf 270361)) (node (lf 11879686315) (lf 12987084341976316379168) (lf 123157516910646) (lf 11879686315)) (node (lf 1396146124410372118) (lf 138004481728683) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 1105927) (lf 1532077) (lf 16040911023) (lf 1105927)) (node (lf 12013707411) (lf 131405666967751) (lf 3424537) (lf 12013707411)) (node (lf 30239724216359) (lf 53332287348821) (lf 3375473) (lf 30239724216359)) (node (lf 1071953480082866318) (lf 56631493189671) (lf 128657222615126) (lf 1071953480082866318))) (node (node (lf 40133852274697) (lf 56630151012359) (lf 6644457523) (lf 40133852274697)) (node (lf 3691175943) (lf 132505178595533) (lf 3440943) (lf 3691175943)) (node (lf 3825606697) (lf 136903762043033) (lf 3473791) (lf 3825606697)) (node (lf 11879653521) (lf 66528037642343) (lf 11879653521) (lf 11879653521))) (node (node (lf 112161729912970) (lf 14564335817) (lf 136905574121688) (lf 112161729912970)) (node (lf 720660063086346376) (lf 696403) (lf 3547567) (lf 720660063086346376)) (node (lf 96218878664843) (lf 794717) (lf 117657945423896) (lf 96218878664843)) (node (lf 102266662445202) (lf 1925227) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 113811198697607) (lf 5436448843) (lf 3227907) (lf 113811198697607)) (node (lf 6509830169) (lf 16443482325) (lf 3391835) (lf 6509830169)) (node (lf 15906250925) (lf 123710025212065) (lf 136351656640566) (lf 15906250925)) (node (lf 12282380438) (lf 9224444023324234301610) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 9597689991) (lf 178126521466952) (lf 13577312604388730732592) (lf 9597689991)) (node (lf 14161436819) (lf 8781650092566125297806) (lf 3440927) (lf 14161436819)) (node (lf 100617059377319) (lf 53332287348761) (lf 3424627) (lf 100617059377319)) (node (lf 26941189333009) (lf 1612345298024710182) (lf 128657893703776) (lf 26941189333009))) (node (node (lf 1138699) (lf 127008023109831) (lf 2007157) (lf 1138699)) (node (lf 118207768879251) (lf 123709085573265) (lf 3244337) (lf 118207768879251)) (node (lf 15637749927) (lf 136904298930377) (lf 100065222246416) (lf 15637749927)) (node (lf 8855234388183685070992) (lf 13282196226605859799080) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 5301739535) (lf 14564270217) (lf 16846250171) (lf 5301739535)) (node (lf 972865490711117960) (lf 118211795902611) (lf 3293511) (lf 972865490711117960)) (node (lf 129205167055019) (lf 15034196172) (lf 100067235512366) (lf 129205167055019)) (node (lf 1482931) (lf 1630362445917470794) (lf 1482931) (lf 1482931))) (node (node (lf 927837190414786694) (lf 14832771277) (lf 3416479) (lf 927837190414786694)) (node (lf 6509830161) (lf 1540279456911474758) (lf 3375457) (lf 6509830161)) (node (lf 25841409253391) (lf 123709890896033) (lf 123157785346106) (lf 25841409253391)) (node (lf 66524279136281) (lf 132507057873069) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 10134610055) (lf 14228750536) (lf 132507057856689) (lf 10134610055)) (node (lf 98966248267922) (lf 53331750412365) (lf 3178789) (lf 98966248267922)) (node (lf 100617059360903) (lf 123709622509781) (lf 3449251) (lf 100617059360903)) (node (lf 132503030849709) (lf 128108608413863) (lf 136354877866086) (lf 132503030849709))) (node (node (lf 11476787339) (lf 1035941177416278150) (lf 2039929) (lf 11476787339)) (node (lf 118209782145159) (lf 132506252353737) (lf 3506487) (lf 118209782145159)) (node (lf 1400875) (lf 8265118743802991411352) (lf 123154966773776) (lf 1400875)) (node (lf 32439150206995) (lf 136904835915945) (lf 32439150206995) (lf 32439150206995))) (node (node (lf 3154239495) (lf 7181295691) (lf 2056415) (lf 3154239495)) (node (lf 19193397262) (lf 5973385299) (lf 3457359) (lf 19193397262)) (node (lf 1417261) (lf 14967038159) (lf 1425454) (lf 1417261)) (node (lf 2007221) (lf 138004616012003) (lf 2007221) (lf 2007221))) (node (node (lf 114908697059465) (lf 1695823) (lf 3547567) (lf 114908697059465)) (node (lf 15100813457) (lf 119311441748119) (lf 3424615) (lf 15100813457)) (node (lf 1360112928808026126) (lf 1013431976714698912) (lf 1523770) (lf 1360112928808026126)) (node (lf 21072666666) (lf 16175194347) (lf 21072666666) (lf 21072666666))))) (node (node (node (node (lf 1204359) (lf 16845856939) (lf 16040943823) (lf 1204359)) (node (lf 7674638256168252850312) (lf 1504245711217672206) (lf 3375377) (lf 7674638256168252850312)) (node (lf 1482925) (lf 999917878962077846) (lf 3342697) (lf 1482925)) (node (lf 131403384971431) (lf 1884387) (lf 136353267253326) (lf 131403384971431))) (node (node (lf 13356032135) (lf 56630687899719) (lf 1085498367919390896) (lf 13356032135)) (node (lf 47832447000599) (lf 62127843434513) (lf 3309863) (lf 47832447000599)) (node (lf 1035927981128999046) (lf 123709622509721) (lf 3383707) (lf 1035927981128999046)) (node (lf 16174686383) (lf 1071984270166769830) (lf 1966192) (lf 16174686383))) (node (node (lf 1140957195) (lf 14027399367) (lf 13872528070710125199448) (lf 1140957195)) (node (lf 84628054252200188107210772) (lf 8855446076609772716176) (lf 3506491) (lf 84628054252200188107210772)) (node (lf 58827026554891) (lf 1810525) (lf 100065759117336) (lf 58827026554891)) (node (lf 102816619602099) (lf 1080992019110232232) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113809185431691) (lf 113263389532298) (lf 8657969249) (lf 113809185431691)) (node (lf 270353) (lf 14295916693) (lf 3490135) (lf 270353)) (node (lf 1417387) (lf 12987084341976047943712) (lf 126456051843126) (lf 1417387)) (node (lf 100617327796375) (lf 9224444023324234498250) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2617319431) (lf 12483723436) (lf 16040714415) (lf 2617319431)) (node (lf 14161191059) (lf 122609573945487) (lf 3391773) (lf 14161191059)) (node (lf 30239724199943) (lf 48934106603545) (lf 3482023) (lf 30239724199943)) (node (lf 1071953480082833550) (lf 1612345848116297798) (lf 136353804124246) (lf 1071953480082833550))) (node (node (lf 9740205152083657170950) (lf 12027736546106405347334) (lf 203417436569682) (lf 9740205152083657170950)) (node (lf 5838659591) (lf 123709085573321) (lf 3457327) (lf 5838659591)) (node (lf 7046897705) (lf 136904298930389) (lf 3506559) (lf 7046897705)) (node (lf 16174686377) (lf 66527500755017) (lf 16174686377) (lf 16174686377))) (node (node (lf 1171471) (lf 15638077641) (lf 16712106216) (lf 1171471)) (node (lf 972865490711134356) (lf 712787) (lf 3178821) (lf 972865490711134356)) (node (lf 129204361732267) (lf 761941) (lf 123155503644696) (lf 129204361732267)) (node (lf 1482805) (lf 59930565173291) (lf 1482805) (lf 1482805))) (node (node (lf 783705509597364358) (lf 14027432139) (lf 3293443) (lf 783705509597364358)) (node (lf 6509830161) (lf 14832803989) (lf 3440987) (lf 6509830161)) (node (lf 1941677) (lf 123710025179345) (lf 1490998) (lf 1941677)) (node (lf 12282282134) (lf 9224444022773874507946) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 10134560903) (lf 1679561) (lf 13577380161132188794928) (lf 10134560903)) (node (lf 1677893651) (lf 8781650092566125265038) (lf 3473695) (lf 1677893651)) (node (lf 127005338443943) (lf 66526426882073) (lf 3506547) (lf 127005338443943)) (node (lf 62125695688721) (lf 128108608643271) (lf 131956428636256) (lf 62125695688721))) (node (node (lf 5033287691) (lf 118211393151111) (lf 136905641074869) (lf 5033287691)) (node (lf 100615582834823) (lf 132505178595473) (lf 3408183) (lf 100615582834823)) (node (lf 11879653513) (lf 123709622395033) (lf 102264245534736) (lf 11879653513)) (node (lf 1466419) (lf 136905372803303) (lf 1466419) (lf 1466419))) (node (node (lf 43433863553039) (lf 15638012041) (lf 16846241978) (lf 43433863553039)) (node (lf 156136825421836) (lf 117661972979858) (lf 3359055) (lf 156136825421836)) (node (lf 129204361715851) (lf 14832795852) (lf 102266258800686) (lf 129204361715851)) (node (lf 12148170901) (lf 1630362445917470762) (lf 12148170901) (lf 12148170901))) (node (node (lf 1187857) (lf 15906513101) (lf 3449251) (lf 1187857)) (node (lf 10805780625) (lf 1540279456911474710) (lf 3490145) (lf 10805780625)) (node (lf 1360113478899417126) (lf 123709622460577) (lf 126456320278586) (lf 1360113478899417126)) (node (lf 11511308765289750364200) (lf 132507057627309) (lf 11511308765289750364200) (lf 11511308765289750364200)))) (node (node (node (lf 11208351879) (lf 1630279) (lf 132507057660081) (lf 11208351879)) (node (lf 116560313360530) (lf 53331750412361) (lf 3195173) (lf 116560313360530)) (node (lf 127005875364007) (lf 136903762043093) (lf 3187075) (lf 127005875364007)) (node (lf 11879702697) (lf 127008828350631) (lf 1884262) (lf 11879702697))) (node (node (lf 13624270987) (lf 1035945575462789254) (lf 66528306077753) (lf 13624270987)) (node (lf 819738705199775878) (lf 123709085524113) (lf 3522871) (lf 819738705199775878)) (node (lf 32438747504683) (lf 190221686292554) (lf 126453501706256) (lf 32438747504683)) (node (lf 32439284424723) (lf 136905372803273) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 5301723143) (lf 5302214667) (lf 1958111) (lf 5301723143)) (node (lf 157232310435854) (lf 7852499029) (lf 3490127) (lf 157232310435854)) (node (lf 3288703019) (lf 123160269340878) (lf 102266795671606) (lf 3288703019)) (node (lf 1499191) (lf 138004616011979) (lf 1499191) (lf 1499191))) (node (node (lf 114909770817679) (lf 43435743043599) (lf 3383707) (lf 114909770817679)) (node (lf 123156108083344) (lf 122610110881943) (lf 3457383) (lf 123156108083344)) (node (lf 97318524510351) (lf 1013431976446263456) (lf 117661569302606) (lf 97318524510351)) (node (lf 172627285393450) (lf 16175194343) (lf 172627285393450) (lf 172627285393450))))) (node (node (node (node (lf 1204363) (lf 1126002723126591642) (lf 16040943791) (lf 1204363)) (node (lf 5570224147) (lf 114912858300615) (lf 3457297) (lf 5570224147)) (node (lf 12081004712) (lf 999917328870719638) (lf 3391851) (lf 12081004712)) (node (lf 792729753094504590) (lf 1917155) (lf 1687630) (lf 792729753094504590))) (node (node (lf 13745036271623) (lf 56630687948871) (lf 1085498367650955440) (lf 13745036271623)) (node (lf 3691175955) (lf 62128917192721) (lf 3309867) (lf 3691175955)) (node (lf 1384489) (lf 136903762043081) (lf 3408255) (lf 1384489)) (node (lf 11879686289) (lf 1071983720075411622) (lf 2031736) (lf 11879686289))) (node (node (lf 3020038157) (lf 14564270279) (lf 13872528070709319761976) (lf 3020038157)) (node (lf 84628054252200188107210760) (lf 1728595) (lf 3522875) (lf 84628054252200188107210760)) (node (lf 10994520702001000833034) (lf 6510321749) (lf 102264782405656) (lf 10994520702001000833034)) (node (lf 102816619585683) (lf 1117020816129196200) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 113811198713999) (lf 128656552321162) (lf 3162371) (lf 113811198713999)) (node (lf 794657) (lf 14832836821) (lf 3539287) (lf 794657)) (node (lf 15906218155) (lf 123710025212121) (lf 128655075131446) (lf 15906218155)) (node (lf 100617260679318) (lf 9224444023324234498218) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1543626759) (lf 1450145) (lf 1974385) (lf 1543626759)) (node (lf 12013723795) (lf 131405666967695) (lf 3359007) (lf 12013723795)) (node (lf 56628540203047) (lf 53332287348809) (lf 3539313) (lf 56628540203047)) (node (lf 1071952929991475342) (lf 1612345848116297766) (lf 1753174) (lf 1071952929991475342))) (node (node (lf 900812294115631238) (lf 118211393167559) (lf 203417436438578) (lf 900812294115631238)) (node (lf 5838921751) (lf 132505178595529) (lf 3506479) (lf 5838921751)) (node (lf 11879653543) (lf 123709622493337) (lf 3539327) (lf 11879653543)) (node (lf 132503030800529) (lf 66527500754985) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 43431850270727) (lf 14027399305) (lf 16712106200) (lf 43431850270727)) (node (lf 972861642219094152) (lf 5839151123) (lf 3293509) (lf 972861642219094152)) (node (lf 129204227498123) (lf 761933) (lf 136349643374616) (lf 129204227498123)) (node (lf 3825639475) (lf 59930564976683) (lf 3825639475) (lf 3825639475))) (node (node (lf 927820697673220230) (lf 14832738507) (lf 3326211) (lf 927820697673220230)) (node (lf 2214797329) (lf 9003002018649834406036) (lf 3490139) (lf 2214797329)) (node (lf 1433647) (lf 123710025179297) (lf 113262180548666) (lf 1433647)) (node (lf 31339772813337) (lf 62129722712109) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 11208302727) (lf 1745097) (lf 13577380161131920359472) (lf 11208302727)) (node (lf 3556974613) (lf 8781650092016033906830) (lf 3490079) (lf 3556974613)) (node (lf 100616656707719) (lf 66526963769429) (lf 3252619) (lf 100616656707719)) (node (lf 11216124826914660876304) (lf 128108608643239) (lf 1835104) (lf 11216124826914660876304))) (node (node (lf 11476770955) (lf 127008023044231) (lf 16645005492) (lf 11476770955)) (node (lf 118209782161559) (lf 132506252353741) (lf 3424567) (lf 118209782161559)) (node (lf 15637815465) (lf 136904298930329) (lf 113259361976336) (lf 15637815465)) (node (lf 32439284441139) (lf 132506789404841) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 3154239499) (lf 1663051) (lf 3129472) (lf 3154239499)) (node (lf 157232310435854) (lf 14228807826) (lf 3408207) (lf 157232310435854)) (node (lf 837765199746654346) (lf 15101321431) (lf 123156980039726) (lf 837765199746654346)) (node (lf 16443154611) (lf 1630362445917274154) (lf 16443154611) (lf 16443154611))) (node (node (lf 82209907429036952849072140) (lf 14027432077) (lf 3482023) (lf 82209907429036952849072140)) (node (lf 123705863905425) (lf 1540279456911376406) (lf 3514795) (lf 123705863905425)) (node (lf 1360113478899417102) (lf 1013431976714764496) (lf 131953878499386) (lf 1360113478899417102)) (node (lf 172627285393450) (lf 130307833036972) (lf 172627285393450) (lf 172627285393450)))) (node (node (node (lf 13355835527) (lf 47834058006599) (lf 132506789224625) (lf 13355835527)) (node (lf 1237015) (lf 44535523123217) (lf 3227941) (lf 1237015)) (node (lf 127005875298439) (lf 119311441764505) (lf 3219847) (lf 127005875298439)) (node (lf 97318524493969) (lf 1071984270166999238) (lf 131957099724906) (lf 97318524493969))) (node (node (lf 11476885643) (lf 7047028807) (lf 66528305946681) (lf 11476885643)) (node (lf 963853893275631750) (lf 132506252353681) (lf 3211577) (lf 963853893275631750)) (node (lf 58827026571307) (lf 23220420690) (lf 131951059927056) (lf 58827026571307)) (node (lf 3959873587) (lf 136905372803241) (lf 3959873587) (lf 3959873587))) (node (node (lf 5301985295) (lf 7181262859) (lf 16779165918) (lf 5301985295)) (node (lf 19193315342) (lf 14564368595) (lf 3539279) (lf 19193315342)) (node (lf 3020251149) (lf 1843297) (lf 113261912113206) (lf 3020251149)) (node (lf 1396146674501828630) (lf 138004616011947) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 114910844559503) (lf 1504246261309063238) (lf 3424519) (lf 114910844559503)) (node (lf 160532187676712) (lf 119311441649815) (lf 3506535) (lf 160532187676712)) (node (lf 97318524477583) (lf 1013430876934635680) (lf 123159127523406) (lf 97318524477583)) (node (lf 12550824107) (lf 16175194319) (lf 12550824107) (lf 12550824107))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155e29d81950aad 0xa4a2d4c24b0435 0x123a2d5c297048a 0x146c255448f8a4a) (w 0xca410d45ad89f6 0x16be24784f28653 0x11f623e852308ad 0x16c627985250a45)) (q (w 0x16d61b285b388ae 0xf2227ec47709f9 0x9b42d445b78266 0x142a2ddc2950b73) (w 0x115c20b85230a4a 0x16f623d84988a47 0x5d22dfc153031d 0x14b422b45c1821e))) (q (q (w 0x115c23d852e8b87 0x143424a44998932 0x2bc06c45c5895a 0x172604f81ea8b8f) (w 0x5da2ddc5bb052d 0xe6c1e345cb8286 0x171406d45cd8492 0x16e616f85b88b9f)) (q (w 0xdf22e8c32b08a1 0xb3417c45d38562 0x13d627b84f48bab 0x14ac26dc50d09b5) (w 0x17660d682108baf 0x13722edc2bb06f9 0x177625784dd89ee 0xd8a25bc475096d)))) (q (q (q (w 0x149427445af8b5e 0x148426044e989e6 0x8322f0c4910bbf 0x13422f1c21102d2) (w 0x1796251821308e2 0x115a2f3c2330521 0xc7c19445298a52 0x17a623b84ac8653)) (q (w 0x13822f5c2a90435 0x17b624984e18a36 0x11ec28745ef85ee 0x143429545f1882e) (w 0x17ce0bc8457095a 0x13622fac47b0961 0x17e617b85f789c2 0x78a2fdc14b0315))) (q (q (w 0xc442b545fd837e 0x125a2ffc5630ac2 0xcac227460188f2 0x8240ce81068c07) (w 0x181e0cc81068c0b 0x11e425746098ab6 0x156a23cc49702f2 0x1826304860b833a)) (q (w 0x128a306c4cd0425 0x10ba238c0ff08e2 0x117a239c4730a22 0x67430344a386ae) (w 0x183e206845e8c0f 0x7e425ac5df0969 0x6fc0fc461183c6 0x18561ac845e8c27))))) (q (q (q (q (w 0x13aa26ac52509a9 0xed42d245258a42 0x8cc14a46178b3a 0x186e27d83908c33) (w 0x169230ec2cd067d 0x125230fc55b034a 0x188e141862189b6 0x138a23ac4750c35)) (q (w 0x4dc083461b89fa 0x5a4227845103b6 0x189e19184508c4b 0x189610883370c49) (w 0xbb404e462981f2 0x125406e462b83b2 0x1b223bc4ad08ee 0x12b614a8291007a))) (q (q (w 0xdec148826f0435 0x18be0e981e88c5b 0x372318c6070302 0x22431545ef8bde) (w 0x47431786068113 0x18ce08e818e8c57 0x27231ac3830b25 0x11dc0bc409d83aa)) (q (w 0xb4e169830283ab 0x9341e3431f863e 0x63231bc4250846 0x14b231cc113033a) (w 0x125e24b852d89ee 0x109a31dc49901b9 0xb1231ec24b04a2 0xa5414b824b04da)))) (q (q (q (w 0x5940b683ea858b 0x18fe13a83f887d7 0x144a320c14303f5 0x190e26185138a36) (w 0x202322c26d04cd 0x119a01bc0370076 0x424d851d8a3a 0x4fc0a2849b81fe)) (q (w 0x192629085108c8f 0x13e6288852109f1 0x2288c253005d 0xa52233c46908ce) (w 0x6fc0fb44698046 0x7dc25a81e28c97 0x58c0ac44b5837e 0x130429084a88c9b))) (q (q (w 0x404081820c8983 0x1946157821a8c9f 0xfb223dc47b098d 0x105a020c03f0082) (w 0x143428444c7854e 0x5940b4818a8a13 0x1956097818a8ca7 0xdda283c5210a0d)) (q (w 0x146c27d46578562 0x1024119829689f7 0x179e20485e68cb3 0xc1232dc2e70435) (w 0xc8410d45b98b72 0xffc22f465d8636 0x198611a83068cbf 0x86a331c2b10849)))))) (q (q (q (q (q (w 0xa1c18046658666 0x199e09b8450850f 0xa42156c2ad0bd5 0xf922f5c3ff0562) (w 0x17c4258466988a6 0xa2e14583008963 0x84c000851d0999 0x2540158027099b)) (q (w 0x3bc06280c70132 0x6dc0de849a8133 0xc0c1708378836f 0xaee15d821a837b) (w 0xde228ec2df05ad 0x3fa2f8c37d04e6 0x5a410845e58bca 0xdec12583788cd7))) (q (q (w 0xd4410c83528cdb 0xd4e153836486a3 0x154e2a980510a65 0x1242337c0a301b1) (w 0x178406d46718a42 0x3ec15c837a8ce7 0x19de2d983608ceb 0x133233cc5250a4d)) (q (w 0x7ea12cc25904ba 0x19f6337867b8bc2 0x108a33fc27907ed 0xd642f54681835a) (w 0x13ae33884ea8bd7 0x19c619a832f0435 0x1992341c3a9084d 0xadc15d4665865a)))) (q (q (q (w 0x1a1612d83408577 0x109c210816b0cfd 0x1a2607285308d0f 0x1a2e1ad8233060d) (w 0x19562068655031d 0x12b614a801d0959 0x13a619f84e906c1 0x125e22b849701b5)) (q (w 0x17b406e468d80be 0xd92348c2f50d1f 0x6ac1084365853a 0x1a5609781228d27) (w 0xbdc22b852d09c9 0x149e293845685ef 0xfb2268c4d10425 0x13dc272452d82ce))) (q (q (w 0x1a5e23d852e89cb 0x12f20fec45703fa 0x8c18144bd8996 0x7c14844cb8602) (w 0x12f40f146998526 0x132c11d83008d37 0xa4434c823c8d3b 0x1a7e19183768d33)) (q (w 0x7a40f580210245 0x1a8e20286988d43 0xe32352c2e3089d 0x6c410846a78756) (w 0x1aae1dd84508d53 0xe7c1d080250471 0xe7c2db83a68d5b 0x112e1da844a8b6f))))) (q (q (q (q (w 0x101415682610d31 0x4cc1e246af8436 0x84e26782128d63 0x115a267c4f709dd) (w 0x10c13244ef8d2e 0x7e227bc3e707ca 0x16c41b144ef89de 0x19e419f45b188ae)) (q (w 0xb9c1be467988ae 0x89c13f469786f6 0x195e1ac865684ff 0x1082359c2330601) (w 0x175c22b46b5876a 0x1ade02980da8baf 0x1ae60f5802103d1 0x1aee029862301b5))) (q (q (w 0x179a045c08b0139 0xd5c34f409d86b6 0x2ce059831e8bcf 0xd4a18fc35b0cc1) (w 0xd64316435388ca 0x11b623680008c5b 0x2237c46f0001 0x11fc008400188d6)) (q (w 0x11ae24e80fe8023 0x3fa23fc49f01fd 0x14bc22b40ff8942 0x115e2958456893b) (w 0x122a246c5210919 0x146c008448b8a36 0x121e28684868023 0x2235c51f08d5)))) (q (q (q (w 0x145c23f40018a2e 0x1206278848088ff 0x11b224fc4f109a5 0x13c4109446d89e2) (w 0x11be264846e8427 0x19f2250c1330b99 0x96c13f44c981c6 0x134e29284d684ff)) (q (w 0x109226bc5df03f1 0xebc2f244f184f2 0x13ac06d43ad875a 0x135e26b8490875f) (w 0xa14286c62101b5 0x146e204845e8a2f 0x99a28fc3fd08bd 0x148614a8291007a))) (q (q (w 0x1084213816b07ed 0xb5604882d48a57 0x14c286c50d0501 0x14c152850c8a5f) (w 0x173602680da8a1b 0x362330c12f03d1 0x96234fc5c30c02 0x100c22f46bd85a2)) (q (w 0x1b06202845e8d7f 0x1a7a361c2cd0cf1 0x7400446c5813e 0x17260da85c88d8f) (w 0x8a4364c21f04b1 0xe04219842c8d97 0x28c07486908d9b 0x126435b46cf862a))))))) (q (q (q (q (q (q (w 0x8440c884168da3 0x5a40d9443d887a 0x10f422346d38422 0x1464222850b0a32) (w 0x1116219844e887b 0x1b02223c3b508a1 0xfcc211451986b2 0x1b5610e83068d83)) (q (w 0xc14180809105ad 0x1b66229845e8daf 0x1b6e212824d0845 0x141236ec11903d9) (w 0x22c06746df88e2 0x1b8e12b82808dc3 0x1b961d382490741 0x72211bc2370609))) (q (q (w 0x3620e4c20703a6 0xaec1bd45af8b5e 0x1ba611382f28dcf 0x226068808901a5) (w 0xd5c373831b06f1 0x85c11886d68637 0x188631082808dd7 0x1132376c3fb08bd)) (q (w 0x9409046ef8866 0xc12090c3a1073e 0x86a378c231064e 0x8da379c327063a) (w 0xcc410d46f58176 0x9cc2d443398672 0xef422845a985ce 0x1be61f884208def)))) (q (q (q (w 0x10b237dc24d08a1 0x10e237ec5290a26 0xefc22846ff83b6 0x9b413785e68e03) (w 0xf1408184388e07 0x1af616586bc8e0b 0x109237cc2bb0df1 0x2ec09147078532)) (q (w 0x1c2e05080d88e13 0x1a62386c3f10435 0x113a34cc291048e 0xed40914435886a) (w 0x8bc36b470f877e 0xec149422f842e 0x1c4e05780dc8e23 0x108232dc26f0cb5))) (q (q (w 0xaac328471584e2 0x85413086a28557 0x14ae38a852a8ca3 0x16da351c3b70d01) (w 0x145238ac39f04a2 0x10cc217451589ca 0x1c6616682f48e2f 0x1a4605182cd0d21)) (q (w 0x1a1238dc1b503d1 0x11ec0fd43af875e 0x1c7e175844e8e3b 0x1992390c1bf0c21) (w 0xbac37f47238552 0x10e2393c44f0e4b 0x1cae226872985d2 0x81a396c2cd09d1))))) (q (q (q (q (w 0xb7c2dd472f82a6 0x8d618f8235060a 0x63a18fc1d3040d 0x63a2ddc655024a) (w 0x17ba326c18d0c9a 0x1be433245ef8146 0xf7c22f4655865a 0xb7c16a4731884a)) (q (w 0xf9c138826485ab 0xacc1bd42df87da 0x1cd627287188e67 0x62239bc1330249) (w 0x8240834115822a 0x5e239dc20b0e73 0x1c14227473d8212 0x13e4216470588a2))) (q (q (w 0x1cfe2fa873c89f3 0xb02258c4b102f1 0x23c004474184da 0x191632282948e87) (w 0x7222dcc5b90529 0x4740f6474582a2 0x1d2626081fa8e8f 0x14d2260c4c103ed)) (q (w 0x6fc217474b832a 0x1d3e1c283e88e9b 0x1a2a3a8c5f502e9 0x16e611986590b72) (w 0x1c6a260c4c102f5 0x5d40fb868b8212 0x1a0a38dc5f508f6 0x18f438646838532)))) (q (q (q (w 0x1d4e391837a8e1b 0x126a3aac1d30395 0x10823abc045008e 0xfb23acc3ff077a) (w 0x14da3adc3e704e2 0xa0a3aec05f00a2 0xa9420b475f844e 0x1d8e02f863a8ec3)) (q (w 0x13623b2c0af05e9 0x11b4253447588ea 0x134c1404147828e 0x62401c86c6894f) (w 0x10040c440398316 0x109c13a83f689a7 0x8140c444d98846 0x1d9e10e83a68d8f))) (q (q (w 0x1da615182a70b05 0x18da3b5c5250c39 0xaec213476d87e6 0x1dc604981ca8edf) (w 0xa023b9c3870741 0x114c16f477584b6 0x9c432e42df880e 0xe9620183a48eef)) (q (w 0x15923bcc2270abd 0x9dc025477b8706 0x1812040c081010a 0x54c16f40858332) (w 0xb7e20385be84ef 0x16fe10a821706a9 0x19b2302c34b0b2d 0x54c26c466d8b7e)))))) (q (q (q (q (q (w 0x1dca3bec4d30802 0xaf410d477388a6 0x840c6477f8572 0x1d0c22e87818036) (w 0x1ac23c1c1ed03d2 0x1e16226844f04a2 0xba410b86b108a1 0x3fa3c3c7850872)) (q (w 0x86416044818902 0xed41fe84228583 0x10a41fe83c68f13 0xaec1bb4429884a) (w 0x89611285e48f17 0xe32156c2e30559 0x1411d44f989f2 0x5e22f2c2d70dae))) (q (q (w 0xffc213478d8bba 0x165c23185a68f1f 0xffc20483c48f23 0x1e5612683c88f27) (w 0x1dc23cbc19d0421 0x864161477183ae 0xb341a14799842e 0x1e7612d85a28f37)) (q (w 0x7aa3cfc1d703d1 0x1dc622783030ee2 0x1a72319c40b0c65 0x41a3d0c3010492) (w 0xec0c447a382da 0x7a404781ca8077 0x93c01747a583da 0xee01d818c8f4f)))) (q (q (q (w 0x176e10a86710bb5 0x1ea615882bf0eb9 0x136422682e90e19 0x8040f4470d88a2) (w 0x145421847ab8f4a 0x63228ac2cd0e32 0x16aa3d6c1370266 0x13622d5c21504ce)) (q (w 0x38c38547af877e 0xc0412484508e17 0x1ec60d481068493 0x15c23747b3835a) (w 0xbec16a47b589a2 0xbee1fe86b485ab 0x1a4a32cc35b0cb1 0xff435146b581ea))) (q (q (w 0x1ace1ad86b28d47 0x452157c2af0eb1 0x11643b941158816 0x8be1ad822e8eb3) (w 0x9223b9c0e30cdd 0xfec32a4249864e 0x16ee20685ba8cab 0x1db22dcc35b0b71)) (q (w 0x4043d7476d8202 0x1abe1ac86ae8f5f 0x1cc237cc3fb0df1 0x118421e473187f6) (w 0x1c40018072887b 0x1ce193822e80e3 0x1d12117c4090b71 0xfec3b64327800e))))) (q (q (q (q (w 0x8d61ad82348b73 0x6000848300c1 0x1552030c0e70b2d 0xe0c1c744838d1a) (w 0x941cd87368aab 0x161c15185428d1b 0x1d16332844e8547 0x7aa3b6c5bf0f15)) (q (w 0x8541fb47b7817e 0xfde1138390842b 0x1ee602681090319 0x1eee0e580050245) (w 0x1ef62c382270b39 0x18da3dfc1d303d5 0x1f06200811d0226 0x1e1210ac215078d))) (q (q (w 0x23c3aa47c3823a 0xe23aac1ed03d2 0x1b941e44039807e 0xeac2d3403f8742) (w 0xb0c1bb46e58b3a 0x1f1610b821905c2 0x55a3e3c1190f49 0x1f261f383e50086)) (q (w 0xec2027c04f00f1 0x4bc3d243b18dbe 0x1f2e22a845e8dbf 0x11a23e6c1db0899) (w 0x7aa234c40d00d6 0xfe23e7c44d03ae 0x16821fcc3e70eb6 0xd0a2d0c5990756)))) (q (q (q (w 0x96c1ec47d184b6 0x35c12d86208fa7 0xad415880fc81af 0x20e03380828c43) (w 0x11423eac13309b1 0x2dc0f5472b8e56 0x1f660e281068faf 0x1e843edc2e30871)) (q (w 0x1b5e3e286d68f43 0x18523e2c2eb0e09 0x102c22f47dd881a 0x1f8618684d08fbf) (w 0x45c3f1c7d903d5 0xc5438c41178042 0x7400d81ec8fcb 0x93412584508fcf))) (q (q (w 0xc8c19b80be8497 0x1fae0e284388fd3 0x13623f6c11b031d 0x2e40f54215842a) (w 0x1fc608e81e88fdf 0x7ac0f681190fb1 0x198e0d686628fe7 0x4523fac3bf0e55)) (q (w 0xeec39547f7833a 0xde409a80888ff3 0x842044c0f90422 0x102430a413581f2) (w 0x1fee28984928c2b 0x482308c0a50c21 0x1ff61da812187fa 0x152a3ffc4010ab5)))))))) (q (q (q (q (q (q (q (w 0x14c22a5c0af0142 0x62a078c0f301e2 0x3ce001801d02b2 0x15c62a380a30ae1) (w 0x152c2a280a30ac1 0x3a4075853a8a8b 0x200608781d48ac3 0x17760bb85dd0501)) (q (w 0x166a3a8c7510939 0xe822b5c56b021e 0x2bc0f0480387fa 0x201e02f81d4900b) (w 0x1d32404c05f01bd 0x1ec017474d859a 0x96c2cc407b849e 0x93e1418281044e))) (q (q (w 0x11321b2c31906c9 0xcdc227480b876a 0x203e04f863a901b 0x1272408c2bf0849) (w 0x66c083471d8e3a 0xe3a40ac1a11027 0xacc1be43ad875a 0x6fc277481786b2)) (q (w 0x206e200845e9033 0x7ec2f0c5e101bd 0x207e0558466903b 0x1442154c2a90ce1) (w 0x76406680cb002e 0x32e00e8736802f 0xde2288c3bd0edd 0x1dfa3b7c6e7065a)))) (q (q (q (w 0x20861bc837b065e 0x208e24885df0c25 0xeca055c0ab01b9 0x8fe1c78393047e) (w 0x109431e82790435 0x29e053881e8767 0x504086810b036d 0xd642e9413d827a)) (q (w 0x174e0a181fc836f 0x109234dc69b0939 0x3ec399481f87f6 0xece17383b28e67) (w 0x109a412c49901bd 0x1e043a148278562 0x4743a381e90076 0x1e140eb87868f03))) (q (q (w 0x1e0e01d87829053 0x1e92415c5c90d3d 0x4243d2482d872e 0x149c28383d8905f) (w 0x1e92419c3831063 0x17c06d48358226 0x20e601e8264906f 0x13ba417c82f02f1)) (q (w 0x3dc410482b9056 0x50c3a485ca81ef 0x40c00b81e68b97 0x1c34211401783a6) (w 0xed40d286a083cf 0x208608d87828e1b 0x5ea41dc04d0c75 0xd822e2c0dd0b8a))))) (q (q (q (q (w 0x6322d9c5b30c0a 0x1440ea483d80d6 0x5c40c6855a907f 0x5c60c8804d0212) (w 0x1242420c1530f5d 0xefc0f3476b8ed6 0x2116329855a9087 0x1e22423c76b0b8d)) (q (w 0x16c2424c16d02d2 0x144c38b484b8c0a 0xcfc18484ed089e 0x18ea274c2cd09d2) (w 0x1ac0c7471780a6 0x15b43028846909b 0x213e24c85c6908f 0xd82428c0e10b8d))) (q (q (w 0x123c27985a70622 0x384302879110a2 0xd842ff872c86c3 0x1e4407082f10c0a) (w 0x213c2a9849686c3 0x1e3c1df873a891f 0xa6415385a50c3e 0x38405785430b5e)) (q (w 0xd742b6816f01ea 0x3d424782f10c0a 0x6b442142a781c2 0x1494302861c891f) (w 0x150c02887130922 0x187c421873a8aa7 0x11942b685a50aa6 0x82c07a80e1054e)))) (q (q (q (w 0x154e12a802e854f 0x14fa153c2a706c1 0xd863b485370542 0x16be10583bf0fb1) (w 0x41a30ec20b0fb1 0x113c099861f83b6 0x7a410580c908a2 0x1bbc217476983d6)) (q (w 0x13b42d285130b5e 0xb34274833f08ca 0x3843028769036a 0x18e408342a7854e) (w 0xc44302872c885f 0x38415387910b4e 0x11cc24842a78b2e 0x109a239c0db059a))) (q (q (w 0x6be15a83bf035e 0x1c62274c05f01b9 0x16be24984ed89c2 0x9ac02b80a70c19) (w 0xcfc1a080db05b6 0x19dc29282430b7a 0x1a7c29385b1093a 0x16c3da40578696)) (q (w 0x36c16882db04d6 0x90c2de833f0682 0x16c424e86770a4a 0x157a02dc34b0a4e) (w 0x16f406d463980ae 0x1cb639f81ec8ddf 0x1cfe087878d0ebd 0x190e30986430e99)))))) (q (q (q (q (q (w 0x18ec24e809f0e59 0x11423a6c0510e5b 0x7a435c80c90e1e 0xe143e446b983d6) (w 0x1e3614c82808ed3 0x16c4292826b0681 0x1a82135c3490a4e 0x1d04212478f8fb2)) (q (w 0x4dc39547b58db6 0x210e37b821a8fb3 0x174c345c68b02f5 0x174e24e85f50286) (w 0xcfa345c68b03ed 0x167235ec3410d7a 0x4243a8473f8e7e 0x213e08783f68ea3))) (q (q (w 0x10c2428c1db089d 0x1362429c1bf059a 0x1f2242ac42302da 0x117422d83e702ca) (w 0x1d9e084876687cf 0x108a42bc34b0d09 0x58c083485982da 0x216e087855482c7)) (q (w 0x1f4a42ec05f0b01 0x39c02d485f8706 0x113419886fe90c3 0x21842ad433188a2) (w 0x149c292868490c7 0x39c31c48658696 0x218e43185968c73 0xe3c27f84cf10ad)))) (q (q (q (w 0x43c1c183310752 0x15b42ce85870b46 0x156c43185970f22 0x18e443285a28663) (w 0x174227fc5970ab6 0xe241ae87910c2e 0xcc627f84650662 0x165a27fc25b0a19)) (q (w 0x39c02b43318662 0x18e623285a480af 0x15ba42bc20b020d 0x120e2ad85d30906) (w 0x174e05b86e10fad 0x6ce08181050365 0x120a370c0f50d51 0x8443ae85a301c2))) (q (q (w 0x120e2ad83310dc2 0x50c0da867303ed 0x1e442d1857b0d72 0x844070875d0906) (w 0x120e19886e10ab6 0x83c00b80b706b9 0x6b40d486e1020e 0x201a241c3310906)) (q (w 0x15ba2c0c58101ce 0x1d240ba46b980be 0x1840ea86b90286 0x4243df809f0b02) (w 0x5a40c8820d0c5e 0xcc42ad80f50422 0x177c0a1868a8b03 0x1a2e24a85e90922))))) (q (q (q (q (w 0x15da260c1430981 0x13042bd47498e96 0x7ac0f681b50212 0x168c3ae8639101e) (w 0x120c2c0833101ce 0x2dc2c744838ab6 0x824083813303da 0x84410582a709b2)) (q (w 0x6b439c42a788ba 0xcc415385818352 0x1a4c39d42a78906 0x14da3a5c0f50663) (w 0x212a432c583032a 0x1d2c07383610c72 0x1ada153c483054e 0xa9c2cb448381c2))) (q (q (w 0x13fe07284fe854f 0x1e442b6880b0e7d 0x212e3ae84968e7f 0x219e2ad86e101ce) (w 0xa8c301873f0b1d 0x76c0c888670f22 0x156c370875d041a 0x1cfe2c3821102d2)) (q (w 0x7ec0fc813d02f1 0x124424a85df0bd2 0x15cc29d80e50d6e 0x1d7439f857f0ac6) (w 0x8440c8855b0dc2 0x1ade41180da827b 0x157239fc8190ad9 0x156c31c873f00ae)))) (q (q (q (w 0x4f62cb813d00af 0x116c1f987b507d5 0x384425473f88ba 0x1ed609e80f50ab6) (w 0x76c3de86030b1d 0x1cfc0f3820d076a 0x734240486788ba 0x340948241005a)) (q (w 0x5dc0bc810702be 0x6b40d4807700f2 0x121c2f488670322 0xa8c06d86bb092a) (w 0x1ed43c885870a86 0x1d7407082a70182 0x362ad813d01ea 0x15a016c60101b5))) (q (q (w 0x184c2b1400d801a 0x120c24885df0ae6 0x3d4006857f0a76 0x394368400d827a) (w 0x4f622e848e80af 0x41c09e8791092d 0x84410580e10412 0x342c0874b0eba)) (q (w 0x1cec006413d8ab6 0x18e40738496801b 0x4f42cb86b50eba 0x41a006c55b001a) (w 0x5a4083413d8e7e 0x4f60e9813d0483 0x1b8409e87d706b9 0x41a09ec2a7001a))))))) (q (q (q (q (q (q (w 0x5a41ae87d703a6 0x7e42b742a3801a 0x124426f85df0502 0xd843ae80db0dde) (w 0x14ea1b0c0f501c2 0xd842bf85950a1a 0x74c08383eb04ae 0x3d41ae87d7036a)) (q (w 0x4f4151821101c2 0x342ad845d08b6 0x193c09ec73b054e 0x1d0410b85d28547) (w 0xfb43ad84270652 0x4c41c281ff07f2 0x7b436e812f0266 0x117422d80b70fae))) (q (q (w 0xa8c1ae86b50202 0x36153800d027a 0x4c629c8051092d 0x36a09ec2410421) (w 0x18402d42a38ed6 0x18608187d880b7 0x3b402886050545 0x18e42c786e10a86)) (q (w 0x165c006835b00b6 0x144348400d8ab6 0xa8e1af85b280b7 0xa9e2a883130b1d) (w 0x36c33780510a61 0xd7e31084248653 0x7b41b0c1330e55 0x120e3f988288903)))) (q (q (q (w 0x137e2a887730b1d 0x1b6202dc05b0a85 0x6a442c450d8806 0x2ec00445b388b2) (w 0x1f3439546dd8172 0x1d2e40385868e7f 0x146a3adc0650cb1 0x115432f451b88aa)) (q (w 0x1ed61da872a8ed7 0x168a3ecc7cf0e55 0x16da403c57b0286 0x1bae11987150dd6) (w 0x1e3a38ac1030f8d 0x40c3fa478f8416 0x6b41db84d88f8f 0x1f1c3c748598202))) (q (q (w 0x21a636281ea90cf 0xc0c06682e50115 0x163a045c0b70fae 0x1e1c3d242e58622) (w 0x1a843dd87a490d7 0x21b635081d30f77 0x4dc1d0486f8c9e 0x173c0bb43a18232)) (q (w 0xa8e17282a290e3 0x1b62131c2630011 0x4c03d42e587f6 0x1ee1ac87328027) (w 0x6ba399c40d1099 0x117441041af87fe 0x1fe608187f89043 0x1e02331c3ff0cc5))))) (q (q (q (q (w 0xefc38647818816 0x1e0e22e87828e1b 0xd7a288c2170a21 0xd6c375435f87fe) (w 0xd9623183648dd7 0x41a160c2170581 0x11ec0fc484d82ce 0x21ce430859688f7)) (q (w 0x4c424e85bd0651 0x21cc07d80f90263 0x38406d432981c2 0x170c43bc60110eb) (w 0x21ee38a86d290f3 0x137a43ec5d90e75 0x41a26fc5c30c02 0x39406d487f8d26))) (q (q (w 0x1804440c54300a2 0x82c43f88838b86 0x84243fc3290412 0x6cc36f4885834e) (w 0xca4108816f0da6 0xd1419f46df90fe 0x149c29282cd01ee 0x137c2cb86df0b1e)) (q (w 0x38c06c40f790c2 0x1b7e338837c89bf 0x4c4344c0e30d11 0xca410880f70362) (w 0x180407280d88263 0xca600b85c3013e 0xcbe1bc832f0dcd 0x170c30086e11101)))) (q (q (q (w 0x18ea07bc0f70262 0x184083413181ca 0x1132373c1690412 0x1c360e981db0e1a) (w 0x2243fc2a50ebd 0x102c01f4887838e 0xa8c2cb403f823a 0x163c33785509113)) (q (w 0x2222445c5c30c02 0xfe2444c5a701c2 0x101c229820b02a6 0x22363c0855a87f3) (w 0x38444480f91115 0x85610a86369113 0xf1c10b863d0ed9 0x1ef402985ee842f))) (q (q (w 0x163c2a185510b0e 0x1db62c78551062a 0x22242ad80850421 0x3c4151488f81ee) (w 0xa8e0d185a70b2e 0x224607380e50a75 0x83400b809f0d3e 0x8440d181990546)) (q (w 0x222407b855b111e 0x224e10486088547 0x156c0d186891115 0xcd432d488b81ee) (w 0x161c1bd837d0d32 0x142c21e87610532 0xcd61d5847d0a86 0x14fc21ec0e50d3d)))))) (q (q (q (q (q (w 0x1e9c0694335866a 0x10f429e469986fa 0x2d434c8309066a 0x76400b8631013e) (w 0x68c0ce8191041a 0x156c31582a30332 0x222444580f7111e 0x41c1948540802f)) (q (w 0x68c0cc888b002e 0x3dc2ad8889033a 0x84200bc8890422 0x5c151c55b034a) (w 0x150a00bc0f71112 0x165c07d80f78e9a 0x156c194c0e110c2 0x1a4c07b43358322))) (q (q (w 0x154207bc191020e 0x82407b843d81c6 0x3de2ad83350416 0x7aa19ac1950a85) (w 0xcd42d24631901e 0xca4430859701f6 0x156c07b82110653 0x38441d818681ef)) (q (w 0x2ec004821102a2 0x71c0e28607013e 0xe3c08481e903da 0x168c2ce86e50706) (w 0x5c29484fb0b4a 0x101c36c433581ee 0x156a07bc0f7066a 0x1cea194c2110652)))) (q (q (q (w 0x2dc0f68329025e 0x41a194c01701ee 0xca410583358226 0x1f5c05b81ed038a) (w 0xe4205bc01701ee 0x4240f280930daa 0x24e0e987a50396 0x1c6a07bc09f09bd)) (q (w 0xb0c1be43298286 0x7ac07b85508dab 0x16f427d80930fae 0x1b942ce849d0a52) (w 0x24e05b80170b4a 0x20d205bc14d0315 0x102437540f78206 0x150c0ca872c8db3))) (q (q (w 0x21842cb80fb00be 0x1b6407085870ab6 0x5c049850d070e 0x3ec368853e8dd7) (w 0x160c2ac88610b2a 0xe1c36c80e10dd6 0x14fe00b80930a1a 0xfc20583a10f01)) (q (w 0x24c28683870a7e 0x165c07d884a8743 0x218407083870db2 0xdd440783048a7f) (w 0xf8432c8291009a 0x100c07082330db2 0x8cc425855a8467 0x100c22f859701f6))))) (q (q (q (q (w 0x38404980170a7e 0x1d1a119c55b10c2 0x18cc02683e1901e 0x1f7c01f838707c6) (w 0xe8438a80e10466 0x17c436a403f8126 0x1fcc1d1823105fe 0x5a43698119026e)) (q (w 0x21cc08381ab0422 0x8241c386d90ab6 0x5a400b80930a1a 0x1cb2118c03f0422) (w 0x8ce2a386b901c6 0x17d4194885d02f1 0xe1c36c8233093a 0x1d6c36e42338ab6))) (q (q (w 0x17c2c3426384c6 0x98c24e85f502f2 0x1efc3eb87ef0466 0x834084811f03a6) (w 0x8c443d855b0eaa 0x5c108819102d2 0x6f2118c03f0126 0x6f615c877f0cba)) (q (w 0xfc118862b0421 0xc94045403f8126 0x24e441855a8117 0x21f404980fb10c5) (w 0x1d72118c86f007e 0xff402687a90c32 0x98e0c8873c8467 0x218c07d823310f1)))) (q (q (q (w 0x156c01f8231002e 0x8cc34484968573 0xae443186a90116 0x156c01f80170462) (w 0x80408981e8802f 0x5c200845f0e76 0x10043e5408b807e 0x74c02686308463)) (q (w 0x16e41ef81070316 0x69432786370462 0xfc00b840108be 0x5bc15180e10116) (w 0x6943c0803f002e 0x125a00bc03f002e 0x1984350403f81c6 0x8c634787e48117))) (q (q (w 0xd4a119c1c70fdd 0x71430340ed81da 0xae608e81e90f02 0xca61d584c70a85) (w 0xe0c10e82c709f1 0xa5e206829686a7 0x1c421d0c0870685 0x44c0c440438086)) (q (w 0xa420d0c4010342 0xa2413243a38556 0x100e20e821084cb 0x107630385fb020d) (w 0x1152125c24b0585 0x1f1422742c38e9e 0xfa40218156898f 0x41413782790cd2))))))))) (q (q (q (q (q (q (q (q (w 0x101417584390436 0x55e37f844e8087 0xed4401812f0f5d 0x5442dd426f8ffa) (w 0x118623085a489f3 0x153229fc0530a85 0x13c2078c0f10ac2 0x199c108427384e6)) (q (w 0x118623085a689e3 0x110622184410131 0x110e22883bf0f1d 0x156629e810f0a65) (w 0x158617082e70d39 0x17922c1c6390b2d 0x1fb22b0c69d0ac2 0x62c2ad45e58036))) (q (q (w 0x186639383788bf7 0xbe22f6c5ed05f1 0x1e3c4364631844e 0x18e600e81248c67) (w 0x113c35081d70f75 0x19942284659888e 0x1e2421382750cc3 0x1cec0794275876a)) (q (w 0x49400e818b02ca 0x562079c7af04ea 0xec0c481650e76 0x113a01dc7af01e6) (w 0x13da079c73106ea 0x113a0acc2b70832 0x76c079866586de 0xec0a98211041a)))) (q (q (q (w 0x743e3812481e7 0x3cc333c4d30316 0x32c0c540f384ea 0x53421180cb89a6) (w 0x9d401d80f307e6 0x96c127858a8077 0x1c9c1bb40f38502 0x93e3e38856829b)) (q (w 0xbcc2a283090cb1 0x1bbc273427585f2 0x5bc3e382cd04ea 0x93c2c7875d0f7a) (w 0x1c0e587b6849f 0xec32987e700de 0x156c0d281070416 0x3ec07c80e1049e))) (q (q (w 0xfc422a403b8f8e 0xdd440d821b084a 0x76c2278665065a 0x72e0d284010a22) (w 0xea127c67303f1 0x72c21c82eb0cae 0x111c32c844f0802 0x195422a403b8c9e)) (q (w 0xed401d836f0a3e 0x112c366839e8077 0x1c6417c8309043a 0x1244249864909c2) (w 0xed401d854501b2 0x38407c82f107fa 0x95c19e403b859a 0x1ef432b85eb068a))))) (q (q (q (q (w 0x1c6417c8309043a 0x1244249852509c2 0x384166803b01b2 0x72e05185508077) (w 0x163c01dc0f90076 0x113c171815684eb 0xffc13941578646 0xd5c3c583550ac2)) (q (w 0xc8c0ab830284e7 0xb5a0abc27506ae 0xb5404882758d4a 0x111c11d409182ae) (w 0xd5c26583010dee 0x163a11dc03b0b1e 0xec11d82d58646 0x1c7c139423b8122))) (q (q (w 0x195c2df8447034a 0x99c021844e84e7 0x1c03682930e06 0x1f1c1398659017a) (w 0x55c07d80f90996 0xe142df83590122 0xffc1588657088e 0xb5401d858f0476)) (q (w 0x1f1c39c403b8076 0xee01d80438416 0x1e1a048c47702ed 0x624104873b0ff2) (w 0x74411240bd8076 0xbe41a782dd07de 0xcfc1ea842d0862 0x141c32484e10706)))) (q (q (q (w 0x1244249859d0a4a 0xb343b981270ff2 0x163c2d285a3020e 0x5242a282090aa2) (w 0xec05e813b02a6 0x89c2ea40bd81f2 0x74624984e102af 0x150c112c05301b9)) (q (w 0x161c2c7859d03a2 0x3e42a2840d0816 0x83c05e80e101f6 0x6440ca888c817b) (w 0x8ee04f822483a3 0x7b2133c79f089d 0x143c08485bd0476 0x8ee02f87610962))) (q (q (w 0xb4a139c3b306f9 0x17c14142d38172 0xa6c1a4836285ab 0xc0c0eb87da8537) (w 0x14404842d783d6 0xc00380be85bb 0xbc609683b085d7 0xc201cc0070071)) (q (w 0x9b4132403184a6 0x996322829684a7 0x37a14bc4530e5d 0x1d9c17c43638bda) (w 0x117425b84e103c6 0x10941c281588763 0x117422d87890846 0x2bc390415986b2)))))) (q (q (q (q (q (w 0xfbe275834287ab 0x10b605185af0cdd 0x892225c1790ab5 0xd8a23bc0530c46) (w 0xbec3284363859a 0xaae15782ab0436 0x11da157c18f0ab5 0x17c2ad42fb8146)) (q (w 0x12c611382fa88ef 0xdda1f7c3ef01b5 0x12541a284db0f1a 0x13ae12d80db075e) (w 0x13de1f2826d09ed 0xe7a287c1130f05 0xb7a1cfc6ad048a 0xe741228239003e))) (q (q (w 0xe7607d8210848b 0x13da288c3590b0d 0x6ac1ce458b8c7e 0x37c13e82f88b5f) (w 0xe1413b45bf8686 0xad41ff84248c47 0x18fe006833a856b 0x18e60c586390311)) (q (w 0x1b1a198c0fb0661 0xed40f3464588b2 0x62c01c806e8c93 0x159c16687d08073) (w 0xd426646518abe 0xcfc1a0808705b6 0x36c00784cf04d6 0x90c34f85c30c02)))) (q (q (q (w 0x1342043c5b10cee 0x9fa121c30b061e 0x89c17b427f8bae 0xa54123865a85b7) (w 0x68c10842478526 0x8c6051823085ef 0x27c08484410721 0x1f8a185c1eb03d2)) (q (w 0xc3e0f6820b0226 0x1cea220c4cf0f35 0x5a266c1e90226 0x195e22e865588c2) (w 0x79432b86070311 0xc3e18784cd038a 0xc3c0a48209085d 0x5f43c18654885f))) (q (q (w 0x60e187842f0306 0x60c0c281ff03d1 0x7fc0c34183861e 0x91c40b41858c0e) (w 0x7f60df81fc861f 0x1c2a217c6e70421 0x7e2266c1bf09ae 0x9441e245e18bc2)) (q (w 0x21ac22681030c0f 0x19a602888708caf 0x101c0c5812f05bd 0x45431142df82a6) (w 0x54c0cf806700c6 0xf412942df85be 0x2bc2f6871284a7 0xece2d483b28bdb))))) (q (q (q (q (w 0x2405c84c90b1d 0x14042de84de8b53 0x5542d18383071e 0x15ec06485510b52) (w 0xea404f873b0422 0x76c3e681eb089e 0x424089810703a6 0x5560b2813b0b3a)) (q (w 0x18bc0f481ff0419 0x35a0aac16502aa 0x150c152879701c2 0x13400d874300c6) (w 0x101c2d185a5013e 0x6240c3840d0b0e 0x7b40d0872b026e 0x2fa089c1070226))) (q (q (w 0x179a26fc323101a 0x2fc03884a3051e 0x1c600d80f901f6 0x1c4147c5830c75) (w 0x44c070804d013e 0xf0426381ff0402 0x4043e386ab09e2 0x215c22881c5038e)) (q (w 0x137c1474071838a 0x714217872901c2 0x18743e3804d013e 0x6e0e3801b00e2) (w 0x7140d0881309a5 0x44e070876280e3 0xa3e22e845b0b15 0x16221e0c6350b21)))) (q (q (q (w 0x1d8c2bf44c78a2a 0x181436185888a03 0x10c2ad858310c2 0x221c3f381850176) (w 0x154228ac1c503ca 0xc242ad858f00b6 0x11ca02dc0fb01c2 0x10cc2c7854300a2)) (q (w 0x3842ad805b089e 0x2ec0da821101f6 0x7143f38185016a 0x1b9c0f288870a2a) (w 0x1c60a8807080b7 0x1c40e287b510cd 0xb12038c1e500b6 0x131a05ac29506ea))) (q (q (w 0x160c43042c58782 0x7940e281848783 0x137a00dc55b0036 0x92c2f341858e52) (w 0x137c1a841e5817e 0x92e0018725089e 0x15fa13ac51d04e9 0x160c1e0842f0226)) (q (w 0x6e038801b013e 0x18a421780fb03c9 0x61422787eb0432 0x1c41258003038a) (w 0x6e00d81c700b6 0x10ba089c4df089d 0xa2c05f418581c2 0x18a40a6845f0fb6))))))) (q (q (q (q (q (q (w 0x2fe1ac81130fd2 0x80405f85830d3d 0x6c0388003013e 0x7140e3805b030a) (w 0x16e17f823c8037 0x1caa038c01b03d9 0x120c0f640bf872e 0x6c0e281070fea)) (q (w 0x156c3c88872830b 0x7140d0873a838b 0x60c43141a183fe 0x82c0c287910342) (w 0x68610483348307 0x82c39c810306c1 0x7120f2c18303d2 0x7a410581e50342))) (q (q (w 0x67428741838306 0x39c3c88086838b 0x1e442e141e58c0a 0xa34212878683ff) (w 0x474329816d020a 0x66422e81650312 0x7ec1e885a28403 0x1d041c7828107d6)) (q (w 0x16741d4829900fa 0x1b6c21184250af6 0x80424c85830b0e 0x6240268109023a) (w 0x8440b2816d0ca6 0x177c27d84db03fe 0x124424984950c02 0x6640c1845d08b6)))) (q (q (q (w 0x11742e6865283f7 0x7ee2cb81fb01ce 0xbf4064862106b9 0x113c15181a5084a) (w 0x8060b7845d0f0a 0x1b12125c35b0b11 0x7942cb428b81c2 0xd7420c8082851b)) (q (w 0x86402587850402 0xc419d80fd05d6 0x1e1422783bd0192 0x40c0fd828d0f9a) (w 0x76c31788210f7e 0x113c0f24031841e 0x165c0ed803105fa 0x18ac3c040318f7e))) (q (q (w 0xa32018c0310097 0x18bc0ed862b0f0a 0x5bc01882a30422 0x7ec0e281068063) (w 0x160c14540318062 0x41c22e8481091e 0x20c03082108107 0x28c1254083820e)) (q (w 0x79641b80d90afe 0x794070888501e1 0x15340fc84c50c02 0xc42ad8573001a) (w 0x17a441741fb8306 0x3c441f4201892a 0xf9a078c53b0aae 0x177c3208593017e))))) (q (q (q (q (w 0x3840b680d90922 0x156c07881a70422 0x16540c18573001a 0x42401881010d42) (w 0x6d40f5809f03d2 0xb205fc08303f6 0x7e42bf84c500be 0x212435081b506be)) (q (w 0x6a410880e102da 0x60c2ad8573017e 0x20c0808031001a 0x40442487ba805b) (w 0x160c04181830062 0xc42ad802d10c2 0x17c01f854c805b 0xfe2ad800d0afe))) (q (q (w 0x20e05180e30d3d 0x153401f835b0b12 0x6d40fc403f801a 0xfe430803e817f) (w 0x34078c0e30a99 0x18040ff41a78062 0x15340d3802d03ca 0x69e018855b001a)) (q (w 0x156c0d3879110c1 0x1c72016c02d0062 0x6d416241a78f22 0x202c22786a10612) (w 0x16240a180a3034e 0x15cc2a681db0b26 0xd6c081800d0ab6 0x50e0c18031005a)))) (q (q (q (w 0x163c40380eb0cf9 0xd6c0a1857b0aa2 0x60c018800d0ab6 0x3ac34580da8287) (w 0x168c2bd855100be 0x340c1855b0b0e 0x50e0a185970062 0x1da20d3c75d03a9)) (q (w 0x1bcc3e783f1076a 0x40c22e865905fa 0x163a0f2c45b020a 0x19640f28309085a) (w 0x21843c8855101d6 0xb4081800d0ab6 0x165c0c180310286 0xbda075c583005b))) (q (q (w 0x1c8c234414381f6 0x76c43541e58fd2 0x5c08e87c303f7 0xe6c05a41ff8eaa) (w 0x2d600b844f089a 0x1a7a125c12f0481 0xb16108828d81c2 0x1b4a125c24b013e)) (q (w 0x2d608181db016a 0xe6c14a82990a45 0x8443e681910752 0x1ea146c28d002e) (w 0x165407d82b3061e 0x40c09180b5051a 0x27c2ad88610496 0x1a5416240b58042)))))) (q (q (q (q (q (w 0x92e010809f0812 0xa362ca855703a9 0xbac04e82ad0d65 0xa3431487e90226) (w 0x3840368007007a 0x42404f81190da6 0x1e12003c04d0042 0x156c430800703f6)) (q (w 0x1534071863a800f 0x2432d80b106f6 0xa2c108807f0522 0x1f3422782510736) (w 0x2184081812303b6 0x134010809f0ab6 0x92c05a800700ca 0x1a4c09e4021802e))) (q (q (w 0x1c010828b007b 0x1e00b824b016a 0x1d52010c4d701b1 0xc8c3b84007800e) (w 0x15c441f4065802e 0x146c414406d8a6a 0x1c00b81eb03da 0x84409786d280ff)) (q (w 0x13bc3a4806c816b 0x4242ad80b501c2 0x7ac0328629036a 0x19600b800703da) (w 0x3ec15986970c59 0xee41cd806500db 0x1fc20288290fb2 0x5c00381eb03da)))) (q (q (q (w 0x1a4c0e9824080cb 0x8bc3dd407f8422 0x18042c480db009a 0x7e401084c50146) (w 0x44e2b981eb036a 0x38408981010419 0x7ac03f80f50a9a 0x156c4308065000e)) (q (w 0x44e00381eb03a6 0x14ec2ab80510be5 0x42403285950226 0x156c430800703da) (w 0x1d7410080da800f 0x156c003886501c2 0x2d43aa406583fe 0x93a032c1ff00ca))) (q (q (w 0x15bc10880e10eba 0x44c0d980648227 0x7fc2ad8007036a 0x2d407081a680cb) (w 0x7ac0f4809f0212 0x156c003886500ca 0xd14361406583fe 0x1d1419186750afa)) (q (w 0x5a408381db089e 0x19407d82110d26 0x156c43080070afe 0x1b2003c01703fe) (w 0xccc3e684090736 0x84440b803d0116 0x160c0f4814301f6 0x160a01ec0070b0e))))) (q (q (q (q (w 0x118401e807f01f6 0x21940d3403d800e 0x1184003406581c2 0x6d404f802080db) (w 0x1e12010c1e903da 0x75c32b407f83b6 0x21ac03f81e904ce 0x23c0f2826680ff)) (q (w 0x1d1c3c081e90c12 0x160c0b7807f023a 0x5e4084875480ff 0x14406d84950bd2) (w 0x156c369819501c2 0x16942c3854300fe 0x1c01e864f00da 0xa4c1ee852a800f))) (q (q (w 0x76c40586a0807b 0x2124319406d83a6 0x1082036c06d020e 0xd5431682790736) (w 0x91c00e86950cda 0xac40db869706f6 0x173c0bc407f87fe 0x22c026803c8117)) (q (w 0x38425684a10842 0x156c0c881b100fe 0xac4084865f07fe 0xf603680170f22) (w 0xa4413883dd0a41 0xf441384250942 0x1b400b87910562 0x1c1ff865f0eaa)))) (q (q (q (w 0x1b63c88016807b 0x84a01ec64f0079 0x1c343d8407f8092 0x161a045c5d90422) (w 0x19c14a403d807a 0x32402d862101fa 0x46c0f583bd089e 0x18bc0e987cd03b6)) (q (w 0x6943c082110802 0xa24161405b80da 0x594329816d084a 0x100432f805b020e) (w 0x1b202dc1a50f02 0x85a02dc05b0f8e 0x109441383f10e8a 0x41c0ed876b0562))) (q (q (w 0xac4212816d0c9e 0x10042c3878100b6 0x1e003803d034a 0xc4075803f0ab5) (w 0x7a2003c0070a22 0x82410581850f0e 0xfe0c18006807b 0x82c0c281a103d1)) (q (w 0x1444003865500b7 0x144432a408f807e 0xe6c35840b5807e 0xc04124801b03d2) (w 0x9d4228844f05ae 0x215a075c2330646 0x44e0ed872b0266 0x1942a480a30af9)))))))) (q (q (q (q (q (q (q (w 0x11341cd8375095a 0x4240898785089e 0x10bc07d86290ab6 0x144405a80eb011e) (w 0x7a2075c007007e 0xe643ec407180e2 0x1c4075801b1052 0x1e1a00dc007016a)) (q (w 0x19420481138412 0x3ac00d81eb013e 0x10bc07d808f0ab6 0x2d40388109007e) (w 0x10c003401b800e 0x144118403f8036 0x169c2a185510b1e 0x6c32f85868087))) (q (q (w 0x6b43ea87aa80cb 0x1164229873b0206 0x6c003820b00ca 0x23e39c800680cb) (w 0x1b3a05ac20b000d 0x156c2a485370eba 0x7140d681350b5e 0x161416680b5011e)) (q (w 0x60c25183590afa 0x1c032845b08ba 0xe8a003c03f0036 0x86437c401b87fe) (w 0x1961fe8858807f 0x1d52047c3ff104d 0xcac2e940b5885e 0x4f6223844281d7)))) (q (q (q (w 0x992065c4010195 0x3a42584183881a 0x6861ab81bc830b 0xca20d3c7c70c65) (w 0x101c0c541b388c6 0x38c11841bd82a6 0x7961fe826e838b 0x18c20fdc3570ac1)) (q (w 0xc443141ff815e 0x1db2036c79100da 0x80607080f901f6 0x20e29880830a71) (w 0x1c041805310f1 0x5c1ab80fb01f2 0x89c1b1401780da 0x166c2c680a300a6))) (q (q (w 0x9ec100854f0a82 0xd5c07d80f9000e 0x11840d2878100da 0x3840214083802e) (w 0x1b41ab80fb01f2 0x35a021c0830ab6 0xff402980a30e0e 0x15442a1858f0b46)) (q (w 0x3e4070827b0402 0x11840d4816d01f6 0x1c03680170b4e 0xc841fa84288107) (w 0xdd404181010cba 0x150c2d1805309d6 0x1b407d80e1000e 0x5c23081a90086))))) (q (q (q (q (w 0x15440e2858e8107 0x2dc2ad40d78b4e 0xfa205bc04d00be 0xb1c1f78257105a) (w 0x26c00482ef029e 0x35c37a82bb05a6 0x14341ba8373016e 0x16e42118437103e)) (q (w 0x6a404183fb07e6 0x3e40708007020a 0x5c021846100da 0xd3c1a682128107) (w 0x354165807e8137 0x44111809b067e 0x3fc0e1846d004e 0x15ec0c9814103f2))) (q (q (w 0x17140ae85510a86 0x177c246849303aa 0x4606e84910a4a 0x10ac024815f0759) (w 0x1fe19f80d50596 0x88411582590501 0xd341bb830b0532 0x70c03f8345069e)) (q (w 0x15ec2ce881d03f2 0x19742d385510a86 0xf7c0c5806f0066 0x156c3e0878107e2) (w 0x122c27d84db0022 0x125424685df0a4a 0x2ec06e84910926 0x18bc0f58109013e)))) (q (q (q (w 0x384003827b03a6 0x41c0e680fb01f2 0xfec041806d0c9e 0x5c23080430dda) (w 0x42405f81e88023 0x12542ef85e902f2 0x6442bd88750922 0x5c23081a50ab6)) (q (w 0x147c40d870880ff 0x74c317845503d6 0x193c083807f0022 0x20c021801708c2) (w 0x1fe032873a8023 0x119c11580838b3a 0x2ec05c80090066 0x183416382d1060e))) (q (q (w 0x149414f821d0686 0x14bc28b834f069a 0x36c12d83af0922 0x4417285430b46) (w 0x1b407d80e1000e 0x35c00b804308c2 0x3e4003854300a6 0x1182008c06d01f6)) (q (w 0x14fc00340178546 0xcc0a1806c8067 0x842019c00708ee 0x129c1a040438352) (w 0x2de00880428137 0x27c084847901bd 0x644019862f03d6 0x74c15180110422)))))) (q (q (q (q (q (w 0x2dc00885d9020e 0x1e5c2308092816f 0x82410581070d26 0x18ba049c0b70022) (w 0xcc008821104c6 0x95c1f5820c8173 0x14942f483430172 0x168c2938457059a)) (q (w 0x24c05b84610b1e 0x1b41ab845d08b6 0x24c00885e28173 0x118440387508177) (w 0x2ec108862f0322 0x2dc00880b90796 0x50c2ad40118126 0x4603680110127))) (q (q (w 0x150c036c0e5092d 0x4405b803308c2 0x612008c0b70caa 0x3ec2a88543054a) (w 0x4400385970c52 0x1e14317403388ca 0xcc21785e303b6 0x12aa019c0110712)) (q (w 0xc2404f817909da 0x113c0f5855b0212 0x74c0c8862b0c5e 0x10bc10885e303b6) (w 0xc3406240b78022 0x25425f821303ea 0x1243ab846b01fe 0x1fe40834047808e)))) (q (q (q (w 0x1dc0148047039a 0x121c114821f00f2 0x124c24a82fb0916 0x28c06e82a503a2) (w 0x2dc07080fb0a86 0x165c2ce86290aa2 0x4421d800703ba 0x31204ac03308ca)) (q (w 0x6ec0e7846f0fc2 0x25e04b80a303f2 0x1c415c81090895 0x11402380970af6) (w 0x1e403b80290092 0x177c24584870bd2 0x124c24a8229043e 0x74406e82fb0922))) (q (q (w 0x15442a180a3054a 0x165c2ce862901f6 0xcc04a866b01c2 0x4421d800703ba) (w 0x3ec2a1402988ca 0x87436b83008067 0xd5c19182a50d76 0x160c07d858f0a86)) (q (w 0x44003827b01c2 0xc8c42840458052 0x10bc2cb858f0bc6 0x119401480450022) (w 0x165c07d853e8053 0x11da023c007008b 0x178c31781db0f86 0x11940088007008e))))) (q (q (q (q (w 0x11c022842e808f 0x4400384650052 0x17e443f40298b4a 0x163c2ce80550f7a) (w 0x1a022c27b0a86 0x18bc3e1855b00be 0x8440b4810703b6 0x1f0c2ad85f30022)) (q (w 0x41c317810903b6 0x44108819102d2 0x4410880610052 0x1c38b8538808f) (w 0xb6c02b853c8093 0x3ec07080290092 0x441918309000e 0x20a40f64049808e))) (q (q (w 0x44024809f03d6 0x21ac0eb88688093 0x384008844f0052 0x15da024c049008e) (w 0x11c07080291056 0x8ec1d4873e80af 0xa9407080290ab6 0x124008805703a2)) (q (w 0x14c1f08007008e 0x12402380e10052 0xf8c3264049800e 0x14d202bc5e5074e) (w 0x38401480491056 0x1cea023c04701f6 0x4402380710232 0x4402380710226)))) (q (q (q (w 0x4441486a0808f 0x12408187868093 0x38405a40498022 0x1240f6809f0ec6) (w 0xa42ad8011000e 0x27c02f85e08093 0x1c40f681b50ae6 0x2184008800703d2)) (q (w 0x18602380290ab6 0x6d40e384ef0ae5 0x11c014855b10c2 0x1534071850080ef) (w 0x1dc0f5809f0162 0x124030811f0012 0x1c13d855b10c2 0x15a024c0470052))) (q (q (w 0x117c3a187e70046 0x102c3f8874700e2 0x1132011c011023a 0x3dc0eb82670c0e) (w 0x11c018802310d6 0x4403881e90092 0x1e140ed878680af 0x11c018802300ef)) (q (w 0x8e02480570022 0x1c0298029092d 0xf400840318a86 0x12603b8010807b) (w 0x18bc0c3814b0419 0x8c0d180630092 0x15ca018c03d0062 0x193c09140218042))))))) (q (q (q (q (q (q (w 0xc42ad88610042 0xc0238029007a 0x76c20e40218046 0x1a540c0817f025e) (w 0x84405a80030f0a 0x8c008802101c2 0x8402580608043 0x8c08e88628047)) (q (w 0x8601480470042 0x1c3c22682e90dfd 0x1c408b816f027a 0x8e00880210416) (w 0x156a014c05b0021 0x1922011c0290046 0xfec0d380299092 0x1712018c0110042))) (q (q (w 0x168c40384c10b92 0x8c2bd805f0062 0x844070800702de 0x1c3408340318212) (w 0x4401881a9035a 0x8c3aa40318042 0x11d43af40318062 0x3ac2ce858f044e)) (q (w 0x1f400982c101fa 0x10941d481090532 0x5b42d9804d09a6 0x9ec080865302ca) (w 0xb440d8401000e 0x156c0d287810422 0x1e01080110062 0x1f9c00487ef0b1d)))) (q (q (q (w 0x4c34885508027 0xc2406480fd00c6 0x74c0ed81eb089e 0x69410880e1041a) (w 0x4401180310ab6 0x1e02680070042 0x6340c5811b02a9 0x6943c08401000e)) (q (w 0x4401080310ab6 0x840458010800f 0x4c01d80108027 0xa2003c021000e) (w 0x39c078401187fa 0x33407a802e8027 0x2842e24021819e 0xa61a580868047))) (q (q (w 0xb620b82a10b0d 0xbe1f2884d07d9 0x1592018c1090bf9 0x186c17c403d815e) (w 0x1d943bc803c808f 0xf1201ec2f505e6 0x159a024c24d083e 0x12e2b4853309fe)) (q (w 0x184c0df83b10985 0x17c2fd4057815e 0x3ca02dc45d009a 0x1eb42ad40618bae) (w 0x1c63bd856680c7 0x1cc200dc2610035 0x4e42a9407782fa 0x21e419859c80fb))))) (q (q (q (q (w 0xf0c1e38251036d 0xc03484f88117 0x95409c83c88007 0xdec154837880d3) (w 0x13e013804e812b 0xdea04bc0a105b9 0xe8434f40a384e6 0x252058c5c3099e)) (q (w 0xdf204ac35901f2 0x16fa05ac359048e 0xa5205bc2cf0152 0x109c05cc18d0d1a) (w 0xac441c83e88177 0x108c40f8397056e 0x100405d40bf8816 0x31607c86de8177))) (q (q (w 0xa12064c1b5052d 0x3a411240cf84b6 0x38e0c4855a81ab 0x3a620081a510a9) (w 0x1832075c1b50fe1 0x157a078c3470692 0x5e207bc53300a6 0x12dc08588050256)) (q (w 0x44e24a85e90926 0xc8c08bc87d08c1 0x46e37f844c8233 0x46a08ec7590c29) (w 0x41c09b811705ce 0x45e10482110cd6 0x46e2c385110ea5 0x1142b680a50aa1)))) (q (q (q (w 0x1162d280070b1e 0xbd208fc4d50ee9 0xf3c16482810bee 0x3fc32384130426) (w 0x26401581ef05e2 0x1224285804f00f2 0x3bc134811f090a 0x19840528055054a)) (q (w 0x1c2b685510a86 0x13e21d8145027e 0x46c02283890b4a 0x41c09381370356) (w 0xcdc0c8858f0612 0x45c10485a30f66 0x1e6108866b0232 0x1e423081ad020d))) (q (q (w 0x1e610482110cd6 0x11842c783570c31 0x82427888568133 0x6e432340a588c2) (w 0x77c085810d0382 0x1c2b640ef83c2 0x1e443e80a481ff 0x21f42c14079900e)) (q (w 0x154203cc079100e 0x65440040a58142 0x1aac085c5a50b3a 0x14407080ff0646) (w 0x43603c80fb0a86 0x8fa085c0510215 0x1aac08541178706 0x41c07f80a50a86)))))) (q (q (q (q (q (w 0x3e407d82090416 0x46603c858301c2 0x42408e804f0b0d 0x42c0ea83890776) (w 0x46418485a5032a 0x49c052810d0b1e 0x1441058209020e 0x3842d180ff0a86)) (q (w 0x1e42c180fb01f2 0x168a027c80708c2 0x37424984b701de 0x43603c80e100a2) (w 0x1c2b581170b35 0x124c27d840f00fe 0x1e4070805101ba 0x1414027880703e6))) (q (q (w 0x168c09f81ef08e2 0x3f203fc10d03e2 0x13c03c807f0076 0x11aa03ac0c100ea) (w 0x4b411f8503039e 0x43c42d838303c6 0xe1c07781e50b3a 0x168c09f816f000e)) (q (w 0x12dc027843b081e 0x3e42a8407f89f6 0x1fc07ec79101df 0x14406e849300ea) (w 0x202a03ac07901c2 0x43c2ce80650c3e 0x196027820b0f22 0x1fe003838703c9)))) (q (q (q (w 0x12cc1ff81970e95 0x6b41df847f09b2 0x73c1048107024e 0x82c03281e103c6) (w 0x103c07085a3027e 0x13c40380750f22 0x1ce2032c4b700f2 0x161c1058543035e)) (q (w 0x1e44032849309d2 0x13c403807501c2 0x1e403a803300f2 0xc1421983528067) (w 0x180c1d486170606 0x154400685d10656 0x3bc032c791081e 0x2bc2c780a1013e))) (q (q (w 0x1e402780ff0066 0x216a019c16f0b46 0x15b2027c5c10b5a 0x3f42a182dd0142) (w 0x1d600380e10076 0x150a03cc0e50cd1 0xec10840ef80a2 0x6bc3d182b4821b)) (q (w 0x1442c385430362 0x163a08bc79100be 0x4c2e2406580ca 0x1fc2ce810f022e) (w 0x2840b780330f22 0x1c2a08cc0ff0aa2 0x3fc104857b0cf6 0xcc2a881190237))))) (q (q (q (q (w 0x6c403c85428233 0xf542c7411d8322 0x8240ed857b0c06 0x1fc2ce8119021e) (w 0x47e0b7879101fe 0x1714389809f00c9 0x12bc300821101c2 0x47408f811702f6)) (q (w 0x167408781190182 0x168c3c880ff00fe 0x8a032c03302de 0x3fc2a1810f00a2) (w 0x844070803b01fa 0x192a011c03300ca 0x434032407f8bbe 0x144050881c8183))) (q (q (w 0x15ec10880ff01fa 0x8c04180c10a86 0x8e032839d0066 0xcc011819100f1) (w 0xe1c0f2855900a3 0x8c0d8816f000e 0x8742f5855e8183 0xf641c9825704b6)) (q (w 0x1c2b3856500e2 0x3f63e6810680e3 0x14f2027c04f0752 0x1c42d1804f00a2) (w 0x12a4255850709f6 0xe1c0f280c102ea 0x6a40d6816f000e 0x8c0d880650322)))) (q (w 0x1604011404f8066 0x22c343837a80a3 0x1c61ac83ff0562 0x141c038885f0b0d) (w 0x6b42ce85c10952 0xcc032819100ea 0x168c01181b101fe 0x4f809e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23575750664013640577925126),(1,8486434621845811880075),(3,183),(6,123160269013145),(8,136905372786864),(9,15033630753),(11,136350180319278),(13,72846451601411730667315398),(16,65289373713508319360090246),(17,1085496164868956207),(20,8590729248),(22,111228776039627134098743344),(23,75566645434563579969175720),(24,1396207697665646614),(25,128651517878315),(27,6494024117452704669832),(28,589321724873593301603923918982),(29,136905372737697),(30,103371644007166285533864018),(31,1085496718383653069),(32,9224444022773874122891),(33,16174653600),(34,594280739987501462990917066799),(35,1616840100485316630),(36,1049465171041722536),(37,8855491097758611922998),(39,1085496168492834863),(40,1085496165607153711),(43,69823805015416702719451191),(45,1004399485336018959),(48,70730646913570407484874766),(49,1071984815761375278),(50,1085496168090181679),(52,136355549880457),(54,8590073870),(57,136903627759817),(58,596755106953406796394993672234),(59,72846451601409529496297615),(60,26391433527313),(61,123709823770769),(62,128102769434758),(63,229252134264874),(64,53199082463660704275710088),(65,132506856153190),(66,12550807727),(67,1035898290220646442),(68,1013431976445943961),(71,1085495068646301872),(72,1771099123350495215630),(73,15100682286),(74,123709823770777),(75,16624501118824501647450129),(76,8855450584054737412182),(77,414375151485403150),(78,1040449725382910154),(81,72846562295392469431746720),(82,10200997911),(83,213858702778378),(85,1288059732145324039),(88,70373710495763),(89,999917329071677587),(90,71939388297313485944258702),(91,12766687287315572318227),(92,4827790432830462314599321404039310),(93,596754201993319784273983955086),(94,75263934269716972233416865),(95,40047780603588694697486276202069287055),(98,1013431975909359769),(100,1058448728514576435),(101,72846377850447738093035690),(103,1504261104716005390),(106,1288072925815160849),(107,136353804386318),(113,1071953479747289134),(116,132506856521903),(117,127005875363891),(118,1585329197751664657),(119,9664061455),(120,213311766110280),(121,100953940049993599566864398),(123,927841588460568591),(126,136904768323752),(127,54),(133,72544034926875477052407825),(137,10588822941716588077070),(138,1040428282691272873),(141,12147048473),(144,72846340961487379959759016),(152,70370220711950),(154,15100936345),(161,15100928145),(163,17531121683048928624328710),(166,1121520017173315792),(171,1540287703248658454),(172,75264524664632913906360496),(177,98967926169768),(184,130845172359183),(193,70730351734178520023285898),(208,8302003221998886633617),(217,111226488611836796655640624),(219,1085491219751624864),(222,1058448728581857422),(228,9224214310052061986962),(229,10201260055),(243,9187564047075007398060),(253,69521536658088626178605256),(254,70372704051242),(255,12618036865013211848759),(266,614091106047884545611942690984),(274,1288072926284922897),(279,1040449725315334286),(282,8781618566815152193671),(283,8523395679932774531207),(289,1837521980254511180),(290,4766938253770728806273945974562991),(291,71939277616853991556767886),(297,14027415695),(309,70375254368288),(314,16711835794),(315,8670987641421523443850),(319,4722848424660461813839),(323,67103352950441144355512523),(327,72544220164528519331299500),(333,12987084341975443939360),(337,16174546990),(339,117657945514073),(341,616566986052672829071034056911),(343,1071950180943773742),(349,132506252378321),(362,1504246261309030447),(366,1771099123350495215633),(367,1058448728514699409),(370,132506923548859),(379,11745362065),(397,1085491220020125856),(399,1126002723327918234),(403,9224214310052397531275),(407,8892344075504718184601),(408,15101026449),(412,136903761952921),(431,8892393606851329269912),(433,47833453608974),(434,12987052816778052313120),(463,71939646596776410226499790),(466,1058473471284658342),(473,1085498366912831664),(499,8707921672963121168558),(507,13208337187767973437478),(508,1080993118353318063),(513,132507057660064),(538,136903694917813),(542,1245217),(544,28790415434),(546,16711876725),(555,3473536),(560,16644964481),(567,224851335921670),(569,522465388886491150),(573,29058621490),(574,3383424),(581,3449113),(587,8590196750),(589,1918659564040838266886),(590,3539072),(591,3318087),(593,137454927225047),(602,265742617403506710),(603,3449143),(606,3547447),(612,47832715575321),(613,999917878962176135),(614,3959873561),(615,3514715),(616,224306009833544),(617,1085464278964977830),(620,8892402628897749205164),(621,3481935),(622,3514703),(624,3449175),(626,3514711),(632,136903694557344),(634,3514721),(635,75566645439072129009721550),(637,3449191),(638,3481959),(643,3416427),(644,3481963),(646,129208120230075),(648,15101321294),(649,3449203),(652,137454725898447),(657,576522881690370096),(658,3416411),(660,3440768),(662,75566645443575728637034669),(674,117659959230487),(677,117657945169943),(682,1612347497450889254),(705,16107962497),(720,9150639029324163661929),(725,71939720343209862184943754),(728,576514084792041504),(730,576514084523606048),(731,74962256325246109491986630),(733,69520872399639044158505094),(734,3547423),(737,3506304),(739,157236001693728),(741,481917598943272974),(742,19194306592),(744,136904768675993),(746,188022327394326),(747,2744448),(748,16174620832),(749,8892344075503443116185),(750,24181431311148993462222862),(751,3416379),(755,1121520017039089872),(758,3210102802481504583694),(759,3247018808625516978190),(760,1013431976446238880),(762,3547439),(765,1071953479747092526),(767,9150593984536427307062),(768,3514655),(769,136905573982361),(773,11879653422),(774,213310893555784),(775,137453853335727),(776,3209999211443402358809),(777,21072666679),(778,137454457462991),(780,1121520017173315744),(783,16443080872),(786,136904298463385),(787,136904768757975),(795,74962293218737005958398120),(796,71939572589096243238879400),(798,1085498366644265136),(799,67708074123674889355853998),(801,63777513365559),(802,1130506322619785382),(807,1523881),(808,12766200854581726601270),(817,1085497267669557417),(818,1121530462735163553),(819,616566986126437265374952415402),(824,123709622419609),(827,576514084792107040),(828,8590688338),(831,130307833176236),(832,1085498367919587497),(833,1085498363892015185),(834,190222693007439),(841,11342708881),(844,4564091871487261640088991546081414),(845,576490992228941846),(846,69521425955105635693084872),(847,8590196758),(849,132506990731433),(851,13208413754460270772294),(853,136904701575337),(855,71032878418060948539039944),(858,11342651537),(859,32439284269070),(860,927843781712404495),(862,1558296053907259398),(863,137454725947614),(864,8892402629447505019053),(865,8590688343),(868,26297235985448174767718406),(869,3210111814629904146450),(877,1085498367919333552),(880,16174489745),(881,1504313881341321230),(882,136354877808745),(884,12618036865563303231567),(886,137455128633566),(888,9187519002281500024982),(889,136903762043084),(893,136903694885065),(894,70376529608786),(895,2007252),(896,136905372663977),(898,9187559539076260069576),(901,19193585689),(905,1288077325875019790),(908,188022394642454),(912,32439284318230),(913,1121520016837714127),(915,16711917784),(921,932341341542989959),(922,235851150450710),(923,1049465169229701254),(925,1532072),(935,8781713157805858963626),(943,12322888959833724805134),(946,1540279456911474743),(948,619041959436878883045118427308),(951,9187564039927511089312),(954,1504261104783187982),(955,1067476821309317323),(958,72846340763301508094984358),(959,123709286916241),(964,1121528814205984944),(968,16644833409),(969,1076488417939357864),(970,1117024664621293736),(971,11745435808),(972,1080981022584717456),(973,23220379722),(974,15704121419),(976,606661047665331078635353391284),(977,15906275496),(982,1071984816164249742),(983,9187564047075141615785),(988,1071953480081793039),(990,126457662332999),(995,16712081577),(996,619041959436878880846095171756),(998,16712007861),(1001,1630361895557521450),(1006,137454054662319),(1007,137454457438383),(1016,127005875388591),(1019,127005338452137),(1020,16711999657),(1021,3039519),(1023,16175194158),(1028,157235464757270),(1029,136905574195431),(1032,8892402629996791070865),(1034,132503232192687),(1035,1013428677307007121),(1036,8590417975),(1037,137455128527023),(1039,1085497268340654256),(1041,19260727351),(1042,8590114830),(1048,576519582752784426),(1054,8781582520977380917383),(1056,616566986126243607292373459113),(1057,1121528812863652044),(1058,130853494702126),(1059,123157516836896),(1063,108202698242195238399959087),(1064,16711876789),(1065,1666385744035799095),(1082,19194454030),(1083,28791021582),(1088,19194314799),(1090,11611144337),(1096,15033565217),(1097,12550807598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2485004,get4 s2485004 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2485004 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x37a038c3450d09 0xc6c2c780ff015e 0x12bc292860100e2 0x1d402a81770952) (w 0x6c42a180330322 0x1c603285a30046 0xdec123804d0b95 0x161c1ac82b1036e)) (q (w 0x15ec02783fd00e2 0x6c403a85a300a2 0xcc03280230322 0x28441180d88047) (w 0xf5c20885a4809f 0x21dc25740518502 0x1692032c03302f6 0x1e742ee40718046))) (q (q (w 0xcc0388195054a 0x43c2ce86150b0e 0x150c22c858301fe 0xcc42c140718046) (w 0x137412d805080eb 0x5dc25484af0a0e 0x161c2d180330322 0x8c2c184590c2a)) (q (w 0x167403880fb0422 0x8c2c180ff021e 0x151421e80dc80a3 0x118422e837d0646) (w 0x12bc30080070b06 0x144032803302f6 0x1e7414040718046 0x118439185870117)))) (q (q (q (w 0x1862060c2990b06 0x1184060810d88ba 0x137403280710b06 0xcc028817b095e) (w 0xcdc08640518046 0x11842c1805101f2 0x8c23040518046 0x1440d580ee80cb)) (q (w 0x84407d80ee80e3 0x1e4a038c05100e2 0x1f342c3844f0666 0x144083805f03b6) (w 0x2212032c07100ca 0x14403280ef01f6 0x1ea028c0230b06 0x1692032c2b3016a))) (q (q (w 0x150c05282dd032a 0xcc07080f901f6 0x1c6011858301fe 0x1942c3407b8422) (w 0x150c2e5804d00be 0x160c028803300f2 0x64403880230b46 0xcdc04c405180f6)) (q (w 0x25c0488551015e 0x1d42a180ef01ca 0x118401980510af6 0x1c4011858301fe) (w 0x1862011c07b0322 0x11ec27340338646 0x3fc028c1bf0e32 0x163c0e586190612))))) (q (q (q (q (w 0x116c229857b0066 0x111432140338046 0x72c07f80510612 0x146437d81fa80cb) (w 0xc8c35f837906fa 0x11c427407186ae 0x14642c34047844e 0x3fc01183a9008e)) (q (w 0x8c038858f08a2 0x161c03a8044808f 0xc2419683330d5e 0xb340e5859d008e) (w 0x11601180710b1e 0x15ec02287f90e75 0x8c038858f00ca 0xd9c39340458066))) (q (q (w 0xfcc0ac40478dda 0x106c3b440658352 0x84410487cd076a 0xfec0b78065020e) (w 0x1dba032c5d90046 0xcc0228065008e 0x184c2bd40338046 0x37424885df0a1a)) (q (w 0x38401180ef0142 0x1162a8803301f6 0x11e2a180a10215 0x3ec01d80450aa2) (w 0x11607f803301c2 0x6e40e082290935 0x1e6c23985ed04ba 0x10d4083815b059a)))) (q (q (q (w 0x114421983b90436 0x1aac07f80e10cca 0x21d4248852506de 0x1961ab858f0a22) (w 0x1c610c81050871 0x44c33280650c3e 0x3bc02388750d56 0xd5c1b7858f01fe)) (q (w 0x3ec01d8551008a 0x35a019c03301c2 0xd642c3805f06ae 0x644341403b8066) (w 0x13f40bc875f109e 0x139c27185f509b6 0x6c44084045821e 0x106420d80a2808f))) (q (q (w 0x154426680fe80cb 0x8c01d82e50af6 0xcba019c03308c2 0x1442bd403b81f2) (w 0xc2402181070412 0x1184351803301f2 0x37a021c0ff015e 0x14605788530ff6)) (q (w 0x14403ac73b0af5 0x10c1bf84f70702 0x163c02a803b08b6 0x3fc04a831b0b0e) (w 0xfec02385430d46 0x8c230803301f2 0xc9426586988087 0xb1c166858f06ae)))))) (q (q (q (q (q (w 0x184c26284cf067e 0xfec02380ff03b2 0x3e4351873b0af6 0x10c1a2802308c2) (w 0x118435181070066 0xc04429858e80f3 0x130c1c083950a26 0x95c0b2861307d2)) (q (w 0x161c17080550136 0xa6415883690576 0x6a440f84230766 0x3fc021834500f2) (w 0x8c1fd80470a86 0x1184351873b0af6 0x2241ed81208087 0x1c1ab86bf00ca))) (q (q (w 0x19c41fd80f902de 0xcc230804307e2 0x100c06240798046 0xe0402b407b81f2) (w 0x3fc39d857b00a2 0x6b409a4051859a 0x1ec02f805100af 0x6dc2c380790b1e)) (q (w 0x8c02183f10ce2 0x10e230803301f2 0x33406980150d31 0x86c02382ed01f2) (w 0x15c03d803b0ce2 0xf1c01f80f90bb6 0x8c1fd80f90bb6 0xcc23080570086)))) (q (q (q (w 0x2bc02f8362802b 0x3fc2ce8587044e 0x541ab83590b1e 0xcc07c86250086) (w 0xce21a8842802b 0xf9c3a782870d39 0xb8c105838502ca 0x1b6c3c4881f0436)) (q (w 0xcc08381a907e6 0xfec0b786f30e02 0x190c2bd403b8046 0xefc01981070416) (w 0xec2c7843301fe 0xfec0d486c08067 0x76c3e381068077 0xce01180330076))) (q (q (w 0xec0f381ad0c3d 0x8c1fd80330892 0x187c1df86808067 0xfec01983f100e2) (w 0xee22680338046 0xfe0f181bf00e9 0x43c38c84e7097a 0x3fc019880b0b3a)) (q (w 0x10e01d8309077e 0x5bc22d873b0f91 0x2022023c02307f6 0x6fc0f184bb0c02) (w 0x161a028c0ff021e 0xe4410e80510036 0x6fc0f184b909fa 0xe1402382e50af6))))) (q (q (q (q (w 0x3fc405859d021e 0xcc01d83bf0752 0x1bcc18e802307e2 0x11200dc0430b1e) (w 0x161c374854300aa 0x18fc15582cd0dc2 0x3fc1fd858f0676 0x8641f883090b3a)) (q (w 0x202c0b7803b077a 0xee00a80230066 0x3fc01d86030149 0x152a01dc01b0066) (w 0x6c01d86f30672 0x6e019844f01fe 0xce42c786110aa1 0xcc0df844f0de6))) (q (q (w 0x15ec07f859d021e 0x5943a7826d0416 0xfcc40f83fb0f12 0x6e00d81a90046) (w 0x1e4400d80150b05 0x5e00b8015802a 0x7401c80c903c5 0x23c0de81530212)) (q (w 0x40420080e90efa 0x4d40528493096e 0x542ad8461034a 0x193c00b80fb01fe) (w 0x13ec2aa401b8f22 0x168c2ce83a90926 0x1c0d280cb02a6 0xedc32780150ab6)))) (q (q (q (w 0x33a011c4610036 0x141c01187d30716 0x167424a84db0922 0x4ec20087ad009a) (w 0xedc06581530b46 0x6c0038461034a 0x8e32780150ab6 0x191401187dd0b0d)) (q (w 0x1e44327801b0266 0x542ad8461034a 0x38405280dc8037 0xd6405c8065009a) (w 0x1c158808f0cc6 0x1e4409a840101fe 0x542ad8461034a 0x29411240238036))) (q (q (w 0x8440a180e10a86 0x6943c8813501fe 0x6c00a855b08c2 0x2ea00dc0230b0e) (w 0x14c2c382b106b2 0x6943c88007009a 0x8e00a855b08c2 0x17bc2c787770139)) (q (w 0x444252849f045a 0x4a401580270712 0xc2431e80c7078e 0x122c2a8801b0802) (w 0x161c1af808f0562 0x542ad8461034a 0x37424984b703c2 0x29407d85430046))))))) (q (q (q (q (q (q (w 0x5c07080ff0f22 0xddc03b867e804f 0x78408484d3004e 0x8c06e8493096e) (w 0x3fc05280fb0a86 0x2e400b835f01c2 0x100404780070562 0x11840d2879106b2)) (q (w 0x9e2c380150ab6 0x7cc10484cd0af1 0x3fc2a88105004e 0x6942c3835f0f46) (w 0x6c00a855b08c2 0x6c3d14027802e 0xc601884d28057 0x542ad8461034a))) (q (q (w 0x8c06e8493096e 0x1e4405280fb0a86 0xce00b80e101fe 0x8c06e807f0921) (w 0x1e4405280fb0a86 0xe600b80e101fe 0x15ec01c813b0061 0x156c23081a50412)) (q (w 0x37424984b7002a 0x29407d85430046 0x5c07080ff0f22 0x54c045402b8056) (w 0x8c06e849509b6 0x69401584250532 0x542ad84610802 0x1e4405280fb0a86)))) (q (q (q (w 0x5c070802701fe 0x5c01c857a802f 0x20c2bd40178276 0x134c0c58033017e) (w 0xac31b8389002e 0x118420081a50f22 0x4d400d80150ab6 0x156c23081a50f22)) (q (w 0x76c2278017802a 0x5c00386668037 0x542ad81a50802 0x156c0d280170022) (w 0x208c06a4011802a 0x542ad840d0b0e 0x3ec2a180ff014a 0x160c10880f90aa2))) (q (q (w 0x1e8422840238022 0x2f41048323089e 0x117420680230af6 0x160c1088017000e) (w 0x8e00a855b0022 0x40410686270179 0x18e400e87370206 0x1c01181890316)) (q (w 0x84400b80150ab6 0xfa00ec0110b06 0x13406e8493096e 0x4540c4818b0212) (w 0x3e4052801d0816 0x542ad821101c2 0x7600880ff0b06 0x66408387cd002d))))) (q (q (q (q (w 0x542ad801d033a 0x824390857a8047 0x6740cc810701fe 0x151400a855b003a) (w 0x442c183370646 0x21440848007002e 0x740ce8199020e 0x9e00b80150ab6)) (q (w 0x542ad80850039 0xac35b857a8057 0x68c2a180e501fe 0x9c0c7804d003a) (w 0x9e00a855b0816 0xccc1e2819901f9 0x740ce80170b06 0x4401380150ab6))) (q (q (w 0xc6393837e8057 0xac0118049041e 0x160c00e819d004e 0x5c00a855b0022) (w 0x67442881628023 0x5c00a855b0422 0x13342bd401d8022 0x1bfa011c0ff0412)) (q (w 0x179c206844f0f32 0x83410280bd0946 0x7407c85510046 0x5940a18017000e) (w 0x542ad85830022 0xdcc1b5814c803b 0x7600e8583002e 0x8440ce801b02c5)))) (q (q (q (w 0x4400a855b003a 0x7600a82a28037 0x187a011c1650021 0x6c00b844f0e02) (w 0x1c4c3dc84b48037 0x6fc0fb84c50c02 0x10040d280110276 0x2bc07080150ab6)) (q (w 0x1cea00ec01d01fe 0x8c00d40279082 0x69401380108037 0x5c00a855b0802) (w 0xae264857a804f 0x542ad8211017a 0x1c2c780110276 0x6c2c183370aa2))) (q (q (w 0x8240154033802e 0x15442c780110276 0x5c00d8583066e 0x154408d81068057) (w 0x4ec00d832b0f8e 0x4600b80230022 0x15ec008801d0b1d 0xc8c0194011804e)) (q (w 0x6c00b80110b06 0x67401581068023 0x6c2c183230332 0x156c00881a5002e) (w 0x1340368011802a 0x5e0708210802b 0x5600a85410346 0x5400dc011092d)))))) (q (q (q (q (q (w 0xbc0794015809a 0x117422d804d04a6 0x170a00ec29906ae 0x4429140238022) (w 0xae2e38650804f 0x84427881690c3d 0xce1b6844f06e2 0x442a180530261)) (q (w 0xe4057856c8073 0x1c28883570b1e 0x13dc296828e8073 0x116c140806104ae) (w 0xa641ab835908ba 0x4401c82bf0a22 0xfe2d0859e8077 0x5ac017805b0dc5))) (q (q (w 0xa3c082810102ce 0xd6422e845b09ee 0xe415f85110532 0x7402f8844805f) (w 0x4043ca839f0076 0xd5c1ac845d020a 0x14442e184dd0066 0x760088039057e)) (q (w 0x10e01f83f70b31 0x116008825b010d 0xfc0218171004d 0xa6422e803b008a) (w 0x169429484fb0066 0x14442e184dd005e 0xfe0088039057e 0x7c09b80370101)))) (q (q (q (w 0x16dc1e480690472 0x117409d803f073e 0xcc1b8835706b2 0x7e01c82bd057e) (w 0x87409b805b0505 0x11741cf85b70792 0xcc14c835706b2 0xe415f8511057a)) (q (w 0x9c1e685a0806f 0xfc02d8191082a 0x7400f80370076 0x142c26e802f0b4a) (w 0xcc14c847d0b86 0x4401c82bf0a22 0x163a00ec3570b1e 0xe7c2ce401f86ae))) (q (q (w 0x156c02d819f0f2a 0x1dd43e9805f0276 0xd5c1ac845d04fe 0xafc28880330532) (w 0x142400f801d0072 0x4401785a308ae 0x10c200ec0110bae 0x7e00e838101d6)) (q (w 0x7c2ad86cb05a9 0x15ec429879b0ada 0x14443bf82d90702 0x7416682990072) (w 0xb543658280803f 0x10fc0f0402780be 0x15b408480af0eca 0x9143ca87f1074a))))) (q (q (q (q (w 0x10c40da801f05be 0x12dc1c082cd0dfa 0x9c2ad85a70a26 0x138430084cf016e) (w 0xcc2e184dd0a52 0x1dfc16c835906ae 0xe415f8511003a 0xe3200fc0110532)) (q (w 0x7c372859d0f7a 0x14a427d83810b4a 0xcc01c82bf003a 0xd5c2c7801106b2) (w 0x1a6a00ec01d070e 0x440fe81bf02e6 0x9e0088676803f 0x1272017c01108f9))) (q (q (w 0x4422b40338022 0xe6008869e806f 0x16c201dc0110b69 0x44135403f8022) (w 0x11600888188087 0xa6a023c0110cf1 0x4436140498022 0x14e008883080a3)) (q (w 0x2092014c0110051 0x4401640558022 0x4600880b0805b 0xbda02bc0f90149) (w 0xeac2aa405b81ea 0x18639a802280bf 0x40420081490c71 0x1a600f805480cb)))) (q (q (q (w 0xcf2036c0450ae5 0x16406d40718d92 0x1534050803880b3 0x1de220802280eb) (w 0xa7402c80a701e1 0x8c01d80270c02 0x1e6206883c8077 0x8d2014c0e70051)) (q (w 0x51a03dc06b081a 0x96c3e983d302c2 0x134412f846e80ff 0x10c1a0800f05a2) (w 0x133c00d8039008e 0xd6c2c3400f8046 0x36c02e86bc808f 0xfe1a5803e8103))) (q (q (w 0x202041c04d0035 0xc5c30640818696 0x202042c0a70076 0x11c267803f053a) (w 0x21201fc0230c02 0x11e011860100b2 0xfe01f83570b2d 0x68c4484017802e)) (q (w 0xd5c009800d002e 0x3942a14017807e 0x1a435c8054807f 0x205c044873b0126) (w 0xc941be81a1013e 0x38421e803f002e 0x1a4a034c0070ada 0x1b2040c10701c2)))))))) (q (q (q (q (q (q (w 0x1b6003856d01ce 0x20604080690416 0x204104806900d9 0x1f2034c0691122) (w 0x5c06883050032 0x1b60c3855a8033 0xa9a033c0670ab5 0x156a03ec54d002e)) (q (w 0x5c2c740818292 0x158a03ec07d0626 0x4c03e800700ea 0x1c2a280388027) (w 0x8a40384075802e 0x16142ea82cd016e 0x154418a830d0186 0x3841bf834506b2))) (q (q (w 0x13943008309003a 0x163c0098023099e 0xc2038c01700ea 0xc24009801d01c2) (w 0x139438c807500e2 0x1c2a2858f0046 0x66c0324013802e 0xc62e3856c803b)) (q (w 0x19607082f71121 0x3e410881a3007d 0x211c2c7403f8026 0x32038c017000e) (w 0x36038801300ca 0x163c01186010061 0x32009c017000e 0x161a009c013007e)))) (q (q (q (w 0x156c01186011012 0x163c2b680af0026 0x341ac8017000e 0x4e0148562801b) (w 0x15e42ae8365008d 0x15cc01184f50092 0xa603d855a802f 0x1f7a018c05d0155)) (q (w 0x206a01fc55b001a 0x13c2a84047801a 0xb841aa4049864a 0x15c18183790be2) (w 0x364027c00d013e 0x174024857a80bb 0x163a024c0230c02 0x8c30080490b8e))) (q (q (w 0x9d2024c0070ada 0xc0c11b8021011a 0x151c18486f10d56 0x2bc050803b0b1e) (w 0x15cc2b78039013e 0x860068049008a 0x1142b780170071 0x5e02480070042)) (q (w 0x5c009c0070025 0x20c11740178092 0x5c04f80af0b1e 0x29200bc0ff0072) (w 0x15b2010c04f064a 0x15ea01dc007008a 0x156c0578055003e 0x5c2b680690b1e))))) (q (q (q (q (w 0x19400b401f800e 0x39429a401f803e 0x13e1a280508093 0x7c030830906f2) (w 0x1c2b680af01c2 0x3400b80690b1e 0x7e1848816802f 0x4a00cc0190ba1)) (q (w 0x62009c57b008a 0x163a00cc05b0656 0x4c05780518042 0x15601c80070ada) (w 0x384024801f00c1 0x4c02280690b1e 0x15b4034858f015e 0x15ba009c00700aa))) (q (q (w 0x1394022857502ae 0x2bc00b80130046 0x1542b680690b1e 0x15c01c4013800e) (w 0x7e0068378802f 0x16aa022c00d0165 0x341724049801a 0x16e006818280ab)) (q (w 0x156a006c00d0c1d 0x54c2ad405d880e 0x1ae035855a80e3 0x156a03ac1a50ab5) (w 0x10342ad407b82a2 0x2160cc855a80fb 0x156a043c5bb0ab5 0x9dc2ad4089864e)))) (q (q (q (w 0x236399855a8117 0x156a023c0470ab5 0x16c2ad40918196 0x2563cb855a80b7) (w 0x156a006c00d0ab5 0xc2ad4097902a 0x2661fc855a8007 0x156a03cc0790ab5)) (q (w 0x742ad4015802a 0x26e3fb855a803b 0x156a00cc0190ab5 0x1a42c7406580ca) (w 0x16c024823c813b 0x9f406d404980fa 0xe0c2c380530d4e 0xdc27e80330b7a))) (q (q (w 0x6ca029c5a50b3a 0xabc07180670322 0x19e03e805f0212 0x4240c885cd00d9) (w 0x142c1d5805f005a 0x13f401985bd005e 0xb62d2859d006e 0x4a02fc2090025)) (q (w 0x1c4009407d88a6 0x28e103801280e3 0x4a053c2050025 0x1ec00940818102) (w 0x2ae105801280f7 0x4a058c2030025 0x22c00940898112 0x2ce44980128117)))))) (q (q (q (q (q (w 0x4a05ac73b0025 0x724009405580aa 0xe0018012816f 0x4a04cc0990025) (w 0x7400940b9863e 0x7601d807e8027 0xc442cd81ff0b09 0xee2c7803d0bfe)) (q (w 0xf63ff80750429 0x1e4012c02500b5 0x29c006405b80d6 0x14e02985a6801b) (w 0x1a404e82cd0075 0x13942d180530077 0xe1404c85970046 0x1672006c13b001a))) (q (q (w 0x168c2cb85a500ce 0x142c2d383850132 0x14e01b84fd005e 0x165c01d802d0b4d) (w 0x26401184e50b46 0x360068053070a 0x22a016c3850131 0xee03e805d0082)) (q (w 0x3b2020c0770b1d 0x423780430486 0xd405480ad0ad2 0x10406c85c701b6) (w 0x13cc01985bd0b1e 0x2240454001805e 0x114382402f8076 0x2842a880090656)))) (q (q (q (w 0x36404f856d0052 0xcc2de800300e6 0x6006827b0002 0xc4004c0110039) (w 0x161c3ce838300b2 0xe1404c859d0b46 0xdc28480330b7a 0x165c03280010ada)) (q (w 0xba006c0550003 0x3a008c07d070a 0xd2c0138319062e 0x168c26c8063002a) (w 0x4c3ff8075007a 0x2d2007c00d0002 0x3c3ff80750f5e 0x362cb8001001a))) (q (q (w 0x400680e10545 0x1e741c180088003 0xdc284859d0b46 0x2601985bd00b2) (w 0x23a000c0070001 0x26404b800d8122 0x1f403880110172 0x842b6400f870a)) (q (w 0x1c4c2b640138072 0x18042c78049009a 0x4c00040158046 0x4007807b002a) (w 0x4c059805a8027 0x4e03d8001001e 0x8c30080310011 0x4c2c380930096))))) (q (q (q (q (w 0x18a00ac001001e 0xf407d84d900de 0x543ff82a300ea 0x3c009807b0102) (w 0x2c00440158002 0x4c00a800f0b0e 0x20c04340098002 0x1ac012808c8017)) (q (w 0x78a001c0030016 0x6c0da80f700ae 0x84422c81090146 0x12f42fd806d0126) (w 0x2e4083400b8066 0x182c09282af08b2 0x2e041800b010a 0x20c22c80b30bf5))) (q (q (w 0xc0058005016e 0x40078009000b 0x11c01640098162 0x24001800b80fa) (w 0x15b402880388013 0x133c30080010056 0x2600480110046 0x8c26786010055)) (q (w 0x254083400f8b1e 0xc24027801e8023 0x38400080af00c2 0x24009c56d013a) (w 0x20402f80108013 0x4400b856c8023 0x2c00280118002 0x1d400640058002)))) (q (q (w 0x2e000802d0076 0x141c280110006 0x29402b80188007 0x15b401c800f013e) (w 0x4400580010006 0x4c0048005070a 0x29c01f4001800e 0x26c05a40038002)) (q (w 0x2202000c0030002 0x41c38585510d6a 0x8c300856d0156 0x3805f0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h62 h78 h79 h92 h94 h95 h96 h97 h109 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u14 := (R (R (R Z3960 u62 62) u78 78) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u13 := (R u45 (R u15 (R u14 Z622 14) 15) 45)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2485004 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u94 Z1480 94),(R u127 Z2841 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z400,(R (R Z1982 u47 47) u55 55),Z3357,Z400⟩,⟨(R u82 Z906 82),(R Z2217 u123 123),Z3792,(R u82 Z906 82)⟩,⟨Z1162,Z2488,Z4109,Z1162⟩⟩,⟨⟨(R u65 Z128 65),Z1752,(R Z2906 u128 128),(R u65 Z128 65)⟩,⟨(R u15 Z518 15),Z2019,Z3495,(R u15 Z518 15)⟩,⟨(R Z964 u81 81),Z2254,Z3875,(R Z964 u81 81)⟩,⟨Z1215,(R Z2642 u123 123),Z4160,Z1215⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1803 34),Z3088,(R u65 Z238 65)⟩,⟨Z565,Z2059,Z3591,Z565⟩,⟨Z1037,(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z3916,Z1037⟩,⟨(R u57 Z1251 57),Z2693,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z323,Z1881,(R u63 Z3269 63),Z323⟩,⟨Z777,(R u98 Z2148 98),Z3719,Z777⟩,⟨(R u18 Z1083 18),(R Z2458 u47 47),Z4039,(R u18 Z1083 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2743,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 (R u94 Z1527 94) 96),(R u127 Z2849 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z434 65),Z1988,Z3432,(R u65 Z434 65)⟩,⟨Z917,Z2223,Z3806,Z917⟩,⟨(R Z1177 u95 95),Z2594,Z4115,(R Z1177 u95 95)⟩⟩,⟨⟨Z158,Z1764,(R Z2911 u128 128),Z158⟩,⟨(R u15 Z525 15),Z2039,Z3538,(R u15 Z525 15)⟩,⟨(R u18 Z973 18),Z2258,Z3883,(R u18 Z973 18)⟩,⟨(R u96 Z1223 96),Z2647,(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u14 Z262 14),(R u98 Z1828 98),Z3111,(R u14 Z262 14)⟩,⟨Z598,Z2068,Z3613,Z598⟩,⟨Z1051,(R u45 Z2331 45),Z3928,Z1051⟩,⟨(R (R Z1285 u81 81) u121 121),(R Z2699 u114 114),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩⟩,⟨⟨Z342,Z1905,Z3318,Z342⟩,⟨(R u15 Z782 15),(R u98 Z2157 98),Z3733,(R u15 Z782 15)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2463,Z4046,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2749,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z113,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2873,Z113⟩,⟨(R u65 Z447 65),Z2005,Z3462,(R u65 Z447 65)⟩,⟨(R Z940 u17 17),Z2229,Z3835,(R Z940 u17 17)⟩,⟨Z1182,(R (R Z2619 u55 55) u59 59),Z4135,Z1182⟩⟩,⟨⟨(R Z191 u66 66),Z1780,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z191 u66 66)⟩,⟨Z541,Z2045,Z3543,Z541⟩,⟨(R u82 Z999 82),Z2265,Z3895,(R u82 Z999 82)⟩,⟨(R u96 Z1228 96),(R Z2671 u50 50),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1839 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u15 Z308 15)⟩,⟨(R Z616 u92 92),(R u57 (R u45 Z2083 45) 57),Z3641,(R Z616 u92 92)⟩,⟨Z1063,(R (R (R Z2378 u78 78) u109 109) u126 126),(R (R Z3939 u62 62) u126 126),Z1063⟩,⟨(R u18 Z1297 18),Z2719,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1937 98),Z3328,(R Z350 u79 79)⟩,⟨(R u14 Z790 14),Z2170,Z3756,(R u14 Z790 14)⟩,⟨Z1135,Z2470,Z4054,Z1135⟩,⟨Z1402,Z2782,Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1739 98),Z2897,(R u65 Z118 65)⟩,⟨(R u14 Z472 14),Z2011,Z3467,(R u14 Z472 14)⟩,⟨Z952,Z2240,Z3858,Z952⟩,⟨(R u96 Z1210 96),Z2627,Z4153,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1794 u97 97),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u65 Z231 65)⟩,⟨Z554,Z2052,Z3577,Z554⟩,⟨(R u82 Z1012 82),Z2269,Z3907,(R u82 Z1012 82)⟩,⟨(R u57 Z1239 57),Z2681,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u15 Z315 15),(R u45 Z1854 45),(R u127 Z3254 127),(R u15 Z315 15)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z2117,Z3683,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R Z1074 u81 81),(R u127 Z2416 127),Z4030,(R Z1074 u81 81)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R Z2726 u55 55) u61 61),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z378,(R u98 Z1948 98),Z3337,Z378⟩,⟨(R u96 Z822 96),(R (R Z2196 u47 47) u59 59),Z3786,(R u96 Z822 96)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2484 u128 128),Z4063,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u31 31) u61 61),(R (R Z2805 u114 114) u126 126),(R (R (R (R Z1470 u13 13) u30 30) u31 31) u61 61),(R (R (R (R Z1470 u13 13) u30 30) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1481 94),(R u127 Z2843 127),(R u65 Z24 65)⟩,⟨Z402,(R (R Z1983 u47 47) u55 55),Z3385,Z402⟩,⟨(R u82 Z907 82),(R Z2219 u123 123),Z3794,(R u82 Z907 82)⟩,⟨Z1167,(R u57 Z2499 57),Z4110,Z1167⟩⟩,⟨⟨(R u65 Z129 65),Z1753,(R Z2907 u128 128),(R u65 Z129 65)⟩,⟨(R u15 Z519 15),Z2020,Z3496,(R u15 Z519 15)⟩,⟨(R Z966 u81 81),Z2255,Z3880,(R Z966 u81 81)⟩,⟨(R u96 Z1216 96),(R Z2644 u123 123),(R (R Z4161 u62 62) u126 126),(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1810 34),Z3089,(R u65 Z239 65)⟩,⟨Z572,Z2060,Z3593,Z572⟩,⟨Z1038,(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),(R (R Z3917 u62 62) u126 126),Z1038⟩,⟨(R u57 Z1254 57),(R Z2695 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z329,Z1894,(R u63 Z3270 63),Z329⟩,⟨(R u15 (R u14 Z778 14) 15),(R u98 Z2151 98),Z3721,(R u15 (R u14 Z778 14) 15)⟩,⟨(R u82 Z1103 82),(R Z2459 u47 47),Z4041,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2744,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u94 Z1528 94) 96),(R u127 Z2850 127),Z88⟩,⟨(R u65 Z440 65),Z1990,Z3434,(R u65 Z440 65)⟩,⟨Z922,Z2224,Z3826,Z922⟩,⟨(R Z1179 u95 95),Z2610,Z4119,(R Z1179 u95 95)⟩⟩,⟨⟨Z159,Z1765,(R u57 Z2932 57),Z159⟩,⟨(R u15 Z529 15),Z2040,Z3539,(R u15 Z529 15)⟩,⟨(R u18 Z981 18),Z2259,Z3884,(R u18 Z981 18)⟩,⟨(R u96 Z1225 96),Z2652,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),(R (R Z298 u66 66) u78 78)⟩,⟨(R Z612 u92 92),(R u57 (R u45 Z2070 45) 57),Z3620,(R Z612 u92 92)⟩,⟨Z1052,(R u45 (R u14 Z2333 14) 45),Z3929,Z1052⟩,⟨(R (R Z1286 u81 81) u121 121),Z2700,(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨Z345,(R u34 Z1906 34),Z3321,Z345⟩,⟨(R u15 Z784 15),(R u98 Z2160 98),Z3735,(R u15 Z784 15)⟩,⟨(R u82 Z1115 82),Z2465,Z4048,(R u82 Z1115 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2750,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2882 u55 55),(R u65 Z115 65)⟩,⟨(R u65 Z452 65),Z2008,Z3463,(R u65 Z452 65)⟩,⟨Z948,Z2230,Z3837,Z948⟩,⟨Z1188,(R (R Z2620 u55 55) u59 59),Z4136,Z1188⟩⟩,⟨⟨Z194,Z1789,Z2965,Z194⟩,⟨Z542,Z2046,Z3547,Z542⟩,⟨(R u82 Z1000 82),Z2266,Z3901,(R u82 Z1000 82)⟩,⟨Z1231,(R Z2673 u50 50),Z1231,Z1231⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1840 98),(R u127 Z3165 127),(R u15 Z309 15)⟩,⟨(R Z617 u92 92),Z2094,Z3649,(R Z617 u92 92)⟩,⟨Z1064,(R (R (R Z2379 u78 78) u109 109) u126 126),Z4017,Z1064⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z2721 u55 55) u61 61),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1942 98),Z3331,(R Z351 u79 79)⟩,⟨(R u14 Z792 14),(R (R Z2191 u47 47) u59 59),Z3758,(R u14 Z792 14)⟩,⟨Z1141,Z2476,Z4056,Z1141⟩,⟨Z1404,Z2783,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2898,(R u65 Z125 65)⟩,⟨(R (R Z506 u66 66) u78 78),Z2013,Z3488,(R (R Z506 u66 66) u78 78)⟩,⟨Z960,Z2250,Z3861,Z960⟩,⟨Z1212,Z2630,Z4156,Z1212⟩⟩,⟨⟨(R u65 Z232 65),(R Z1795 u97 97),Z3071,(R u65 Z232 65)⟩,⟨Z558,Z2054,Z3578,Z558⟩,⟨Z1023,Z2271,Z3909,Z1023⟩,⟨Z1241,Z2682,Z1241,Z1241⟩⟩,⟨⟨(R u15 Z317 15),(R u45 Z1866 45),(R u127 Z3255 127),(R u15 Z317 15)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R u34 Z2119 34),Z3684,(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨Z1076,(R u127 Z2425 127),(R (R Z4033 u62 62) u126 126),Z1076⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2731,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z386,Z1958,Z3339,Z386⟩,⟨(R u96 Z823 96),Z2200,Z3787,(R u96 Z823 96)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2485 u128 128),(R (R Z4064 u62 62) u126 126),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u31 31) u61 61),(R u127 Z2834 127),(R (R (R (R Z1471 u13 13) u30 30) u31 31) u61 61),(R (R (R (R Z1471 u13 13) u30 30) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z1482 94),(R u127 Z2846 127),(R u65 Z25 65)⟩,⟨Z404,(R (R Z1984 u47 47) u55 55),Z3392,Z404⟩,⟨(R u82 Z910 82),(R Z2221 u123 123),Z3800,(R u82 Z910 82)⟩,⟨Z1168,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z4112,Z1168⟩⟩,⟨⟨(R u65 Z130 65),Z1754,(R Z2909 u128 128),(R u65 Z130 65)⟩,⟨Z522,Z2021,Z3505,Z522⟩,⟨(R Z967 u81 81),Z2256,Z3881,(R Z967 u81 81)⟩,⟨(R u96 Z1217 96),(R Z2645 u123 123),(R (R Z4164 u62 62) u126 126),(R u96 Z1217 96)⟩⟩,⟨⟨(R u14 Z249 14),(R u98 Z1826 98),(R Z3092 u59 59),(R u14 Z249 14)⟩,⟨Z588,Z2063,Z3595,Z588⟩,⟨Z1039,Z2329,Z3923,Z1039⟩,⟨Z1262,(R Z2696 u114 114),Z1262,Z1262⟩⟩,⟨⟨Z330,(R (R Z1900 u97 97) u109 109),(R u63 Z3272 63),Z330⟩,⟨(R u15 (R u14 Z779 14) 15),(R u98 Z2152 98),Z3722,(R u15 (R u14 Z779 14) 15)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2460 u47 47),Z4044,(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1381,Z2747,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u94 (R Z1551 u78 78) 94) u126 126),(R u127 Z2852 127),(R u1 Z91 1)⟩,⟨(R u65 Z441 65),Z1993,Z3452,(R u65 Z441 65)⟩,⟨Z934,Z2227,Z3830,Z934⟩,⟨(R Z1180 u95 95),(R (R Z2615 u55 55) u59 59),Z4122,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1769 u33 33),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z165 u2 2)⟩,⟨(R u15 Z530 15),Z2042,Z3540,(R u15 Z530 15)⟩,⟨(R u18 Z985 18),Z2261,Z3885,(R u18 Z985 18)⟩,⟨(R u96 Z1226 96),Z2655,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z300,(R u98 Z1837 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z300⟩,⟨(R Z614 u92 92),(R u57 (R u45 Z2076 45) 57),Z3632,(R Z614 u92 92)⟩,⟨Z1053,(R u45 (R u14 Z2336 14) 45),Z3931,Z1053⟩,⟨Z1288,Z2707,Z1288,Z1288⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1932 98),Z3325,(R Z347 u79 79)⟩,⟨(R u15 Z786 15),(R u98 Z2161 98),Z3737,(R u15 Z786 15)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2466,(R (R Z4049 u62 62) u126 126),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2752,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1735 98),(R Z2883 u55 55),(R u65 Z116 65)⟩,⟨(R u14 Z460 14),Z2009,Z3464,(R u14 Z460 14)⟩,⟨Z950,Z2233,Z3840,Z950⟩,⟨Z1192,Z2623,Z4137,Z1192⟩⟩,⟨⟨(R u1 Z207 1),Z1790,Z3007,(R u1 Z207 1)⟩,⟨Z546,Z2047,Z3574,Z546⟩,⟨(R u82 Z1008 82),Z2267,Z3902,(R u82 Z1008 82)⟩,⟨Z1235,Z2678,Z1235,Z1235⟩⟩,⟨⟨Z310,(R u98 Z1841 98),(R (R (R Z3175 u109 109) u121 121) u126 126),Z310⟩,⟨(R (R u14 (R Z695 u13 13) 14) u30 30),(R (R Z2112 u97 97) u109 109),Z3680,(R (R u14 (R Z695 u13 13) 14) u30 30)⟩,⟨Z1065,(R (R (R Z2380 u78 78) u109 109) u126 126),Z4018,Z1065⟩,⟨(R u82 Z1322 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z353,(R u98 Z1943 98),Z3333,Z353⟩,⟨(R u96 Z820 96),(R (R Z2193 u47 47) u59 59),Z3762,(R u96 Z820 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2479,Z4059,(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1416 u32 32),Z2795,(R Z1416 u32 32),(R Z1416 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1746,Z2901,(R u65 Z126 65)⟩,⟨(R (R Z510 u66 66) u78 78),Z2016,Z3489,(R (R Z510 u66 66) u78 78)⟩,⟨Z961,Z2252,Z3866,Z961⟩,⟨(R u96 Z1213 96),Z2636,(R (R Z4157 u62 62) u126 126),(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1796 u97 97),Z3086,(R u65 Z233 65)⟩,⟨(R Z559 u79 79),Z2055,Z3579,(R Z559 u79 79)⟩,⟨Z1025,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3912,Z1025⟩,⟨Z1247,Z2690,Z1247,Z1247⟩⟩,⟨⟨(R u15 Z318 15),(R u45 Z1867 45),(R u127 Z3260 127),(R u15 Z318 15)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z2134 34),Z3686,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R (R Z2430 u79 79) u109 109),Z4034,(R u18 Z1077 18)⟩,⟨Z1341,Z2734,Z1341,Z1341⟩⟩,⟨⟨Z388,Z1971,Z3341,Z388⟩,⟨(R (R Z825 u78 78) u79 79),Z2203,Z3789,(R (R Z825 u78 78) u79 79)⟩,⟨Z1158,(R Z2486 u128 128),Z4103,Z1158⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),(R u127 Z2837 127),(R (R (R Z1473 u13 13) u31 31) u61 61),(R (R (R Z1473 u13 13) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1499 u95 95),(R u127 Z2847 127),(R u65 Z28 65)⟩,⟨(R u1 Z421 1),Z1985,Z3395,(R u1 Z421 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2222 u123 123),Z3803,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),(R (R Z4113 u62 62) u126 126),(R Z1176 u95 95)⟩⟩,⟨⟨Z146,Z1763,(R Z2910 u128 128),Z146⟩,⟨(R u15 Z524 15),Z2031,Z3524,(R u15 Z524 15)⟩,⟨Z970,Z2257,Z3882,Z970⟩,⟨(R u96 Z1222 96),(R Z2646 u123 123),(R (R Z4167 u62 62) u126 126),(R u96 Z1222 96)⟩⟩,⟨⟨(R u14 Z261 14),(R u98 Z1827 98),(R Z3096 u59 59),(R u14 Z261 14)⟩,⟨Z590,Z2064,Z3596,Z590⟩,⟨(R Z1044 u17 17),(R u45 Z2330 45),Z3924,(R Z1044 u17 17)⟩,⟨Z1273,(R Z2697 u114 114),Z1273,Z1273⟩⟩,⟨⟨Z336,(R (R Z1903 u97 97) u109 109),Z3317,Z336⟩,⟨(R u15 (R u14 Z781 14) 15),(R u98 Z2154 98),Z3724,(R u15 (R u14 Z781 14) 15)⟩,⟨(R u82 Z1109 82),Z2462,Z4045,(R u82 Z1109 82)⟩,⟨(R (R Z1388 u92 92) u95 95),Z2748,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 (R u94 Z1646 94) 96),Z2859,(R u1 Z99 1)⟩,⟨(R u65 Z446 65),Z1994,Z3460,(R u65 Z446 65)⟩,⟨Z935,Z2228,Z3832,Z935⟩,⟨(R Z1181 u95 95),(R (R Z2616 u55 55) u59 59),(R (R Z4123 u62 62) u126 126),(R Z1181 u95 95)⟩⟩,⟨⟨(R Z190 u66 66),Z1777,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z190 u66 66)⟩,⟨(R u15 Z531 15),Z2043,Z3542,(R u15 Z531 15)⟩,⟨(R u82 Z997 82),Z2262,Z3886,(R u82 Z997 82)⟩,⟨Z1227,Z2656,Z1227,Z1227⟩⟩,⟨⟨Z307,(R u98 Z1838 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z307⟩,⟨(R Z615 u92 92),(R u45 Z2077 45),Z3639,(R Z615 u92 92)⟩,⟨Z1059,(R u45 (R u14 Z2338 14) 45),Z3938,Z1059⟩,⟨(R u18 Z1290 18),Z2710,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1936 98),Z3327,(R Z348 u79 79)⟩,⟨(R u14 Z788 14),Z2166,Z3739,(R u14 Z788 14)⟩,⟨Z1129,Z2468,Z4053,Z1129⟩,⟨Z1397,Z2757,Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1736 98),(R Z2884 u55 55),(R u65 Z117 65)⟩,⟨(R u14 Z471 14),Z2010,Z3465,(R u14 Z471 14)⟩,⟨Z951,Z2235,Z3854,Z951⟩,⟨(R Z1208 u32 32),Z2624,(R (R Z4140 u62 62) u126 126),(R Z1208 u32 32)⟩⟩,⟨⟨(R u65 Z226 65),Z1792,(R (R (R Z3013 u114 114) u121 121) u126 126),(R u65 Z226 65)⟩,⟨Z548,Z2051,Z3575,Z548⟩,⟨(R u82 Z1009 82),Z2268,Z3906,(R u82 Z1009 82)⟩,⟨Z1236,Z2680,Z1236,Z1236⟩⟩,⟨⟨(R u15 Z314 15),Z1852,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u15 Z314 15)⟩,⟨(R (R u15 (R Z746 u13 13) 15) u47 47),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3682,(R (R u15 (R Z746 u13 13) 15) u47 47)⟩,⟨(R Z1070 u81 81),(R u127 Z2414 127),Z4025,(R Z1070 u81 81)⟩,⟨(R u82 Z1323 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z377,(R u98 Z1944 98),Z3335,Z377⟩,⟨Z821,(R (R Z2195 u47 47) u59 59),Z3763,Z821⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2482 u128 128),Z4061,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2804 u114 114) u126 126),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1751,Z2904,(R u65 Z127 65)⟩,⟨Z512,Z2018,Z3491,Z512⟩,⟨Z963,Z2253,Z3868,Z963⟩,⟨Z1214,(R Z2641 u123 123),Z4158,Z1214⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1802 34),Z3087,(R u65 Z237 65)⟩,⟨(R Z560 u79 79),Z2057,Z3582,(R Z560 u79 79)⟩,⟨Z1027,(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z3914,Z1027⟩,⟨(R u57 Z1248 57),Z2691,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u15 Z320 15),(R u45 Z1872 45),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R u15 Z320 15)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R u98 Z2145 98),Z3688,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u18 Z1082 18),Z2435,Z4038,(R u18 Z1082 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2735,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z389,(R (R Z1979 u47 47) u55 55),Z3343,Z389⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2205,Z3791,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1161,(R Z2487 u128 128),Z4105,Z1161⟩,⟨(R u94 Z1478 94),(R u127 Z2840 127),(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
