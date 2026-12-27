import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107462768) (lf 90119) (lf 90119)) (lf 32439284441139) (lf 132505178595529) (lf 14020102025498824900700)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 991305) (lf 3359031)) (node (lf 8043618171440365453450) (lf 106115557187741) (lf 1612345848116068390) (lf 3408231)) (node (lf 12416524455) (lf 15638012103) (lf 132506789224625) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 12214681654) (lf 13355786375) (lf 13355786375)) (lf 8929061900174174208146) (lf 120410953392339) (lf 8658067569)) (node (node (lf 47832446984211) (lf 133055537627226) (lf 47832446984211) (lf 47832446984211)) (lf 106115288703129) (lf 990912328639266970) (lf 3408193)) (node (lf 12953297049) (lf 1581121) (lf 108807751456828358694338600) (lf 3285391)) (node (lf 837764100167843978) (lf 113263389532298) (lf 134706483585203) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 12416622741) (lf 761941) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 131956831289446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11584834534455804051498) (lf 139103053652125) (lf 3342667)) (node (lf 1482915) (lf 1745097) (lf 1630362445917470762) (lf 3342709)) (node (lf 15906250925) (lf 15906513101) (lf 134706483601589) (lf 105563585773596))) (node (node (node (lf 114910844559501) (lf 14630469699) (lf 114910844559501) (lf 114910844559501)) (lf 100617327796375) (lf 12617996332616565440534) (lf 3178789)) (node (lf 10404224881745549475850) (lf 68723839311931) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 15503532199) (lf 113812943986823) (lf 132507057627309) (lf 3359103)) (node (lf 62126769446929) (lf 5436465229) (lf 16712106168) (lf 12483584058)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 132505178546321) (lf 16980549869)) (node (node (lf 10182981059645284720658) (lf 15369683030) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 66524816023593) (lf 1794139) (lf 3506487)) (node (lf 10478164998020038606868) (lf 106115557138589) (lf 127558852821190) (lf 3211625)) (node (lf 15637815465) (lf 1663051) (lf 132506722107568) (lf 126453501706256))) (node (node (node (lf 891803995751907463) (lf 138550679928886) (lf 891803995751907463) (lf 891803995751907463)) (lf 4094074931) (lf 133605361377491) (lf 1056889)) (node (node (lf 10268893319) (lf 15436914790) (lf 10268893319) (lf 10268893319)) (lf 136902151184537) (lf 8389369947) (lf 3522881)) (node (lf 1335331) (lf 11806492703664705601584) (lf 132506789404841) (lf 3482023)) (node (lf 7315234859) (lf 6241755211) (lf 1099011914909499570) (lf 10201374744))) (node (node (node (lf 909820593553113227) (lf 117660629778496) (lf 909820593553113227) (lf 909820593553113227)) (lf 9002857885867424759956) (lf 7852433429) (lf 3547567)) (node (node (lf 10268893333) (lf 16107044970) (lf 10268893333) (lf 10268893333)) (lf 11584834533905444192282) (lf 778319) (lf 3457359)) (node (lf 1482925) (lf 1876181) (lf 68727060930667) (lf 3424633)) (node (lf 11812552870) (lf 44535523139655) (lf 9298276040563618513108) (lf 119857237147676))) (node (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 828762948696850582) (lf 14430126230) (lf 3309861)) (node (lf 12550643867) (lf 68723570860077) (lf 827491) (lf 3244381)) (node (lf 15503646887) (lf 127007486173319) (lf 1974385) (lf 3473791)) (node (lf 16174686381) (lf 62127843434569) (lf 2072819) (lf 13825761358)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 102816619602099) (lf 50033618231379) (lf 16980484285)) (node (node (lf 117110136316053) (lf 133055269191766) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974297) (lf 12765570287955625000986) (lf 3391803)) (node (lf 1269911) (lf 139101174472861) (lf 1908841) (lf 3391851)) (node (lf 1400875) (lf 58829174300683) (lf 64329148555315) (lf 136349106503696))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 7852204085) (lf 981902380739747986) (lf 1056833)) (node (node (lf 118209782161559) (lf 16108003440) (lf 118209782161559) (lf 118209782161559)) (lf 9150449853405433594008) (lf 6241820701) (lf 3227973)) (node (lf 811043) (lf 12953526449) (lf 136905372803241) (lf 3424627)) (node (lf 7315365933) (lf 5436448781) (lf 68727329415253) (lf 131951596797976))) (node (node (node (lf 918828892453707914) (lf 126456722931776) (lf 918828892453707914) (lf 918828892453707914)) (lf 11437260579666835947558) (lf 16443482325) (lf 3457297)) (node (node (lf 1269787) (lf 133057014022256) (lf 1269787) (lf 1269787)) (lf 12550824107) (lf 778333) (lf 3408215)) (node (lf 1368103) (lf 56629748359175) (lf 68726792478765) (lf 3219847)) (node (lf 1392806) (lf 12322848423588720590862) (lf 2039929) (lf 10469851164))) (node (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (lf 35737953558581) (lf 8120885333) (lf 3326247)) (node (lf 102814874558603) (lf 35738221912093) (lf 1876195) (lf 3473761)) (node (lf 1384489) (lf 1035945575462789254) (lf 62129454063665) (lf 85771570872336)) (node (lf 12953460881) (lf 7583965261) (lf 1990843) (lf 14631067738)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 102816619585683) (lf 63227757748243) (lf 1056831)) (node (node (lf 1237015) (lf 15369715802) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 14698569931) (lf 3277117)) (node (lf 1581213) (lf 9298023808193998979228) (lf 66527500755017) (lf 3539307)) (node (lf 10994736873683535806474) (lf 120410416455883) (lf 1666395641519685682) (lf 10939990040))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 12685058227) (lf 1744981) (lf 3227907)) (node (node (lf 12282159239) (lf 16644874360) (lf 12282159239) (lf 12282159239)) (lf 1531963) (lf 105181121517887267174711324) (lf 3162439)) (node (lf 1859747) (lf 680003) (lf 59930565173323) (lf 3178869)) (node (lf 11611234445) (lf 14832738507) (lf 112434676557187076642734132) (lf 10469269532))) (node (node (node (lf 1215980696489771014) (lf 136352327729216) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11437260579116744491030) (lf 5839151175) (lf 3326235)) (node (node (lf 50029725442059) (lf 138554706460786) (lf 50029725442059) (lf 50029725442059)) (lf 1548349) (lf 1859683) (lf 3539287)) (node (lf 10846928731713944436742) (lf 98530627489893313900199942) (lf 110016824868412175078228012) (lf 3441021)) (node (lf 62125695672337) (lf 13960339658) (lf 13872528070710125199416) (lf 138548935098396))) (node (node (node (lf 14161191059) (lf 126457662455886) (lf 14161191059) (lf 14161191059)) (lf 35737953558553) (lf 8120885321) (lf 3211569)) (node (lf 14698111123) (lf 95507501207548606221221916) (lf 1892455) (lf 3162467)) (node (lf 3825606697) (lf 663625) (lf 13577380161131920359472) (lf 102264245534736)) (node (lf 132503030833297) (lf 5436416017) (lf 68727329366109) (lf 15436374118))))) (node (node (node (node (node (lf 155655) (lf 16241279011) (lf 155655) (lf 155655)) (lf 63225610018867) (lf 114912858284177) (lf 14020102025498824900668)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (lf 35737953542169) (lf 598041) (lf 3408183)) (node (lf 1286173) (lf 139101174472891) (lf 1612345298024710182) (lf 3424615)) (node (lf 11342766217) (lf 13490512009) (lf 132506990739664) (lf 119856431841296))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 8929061901273685835922) (lf 133605092925651) (lf 1056893)) (node (node (lf 47832446984199) (lf 136354072559706) (lf 47832446984199) (lf 47832446984199)) (lf 136902151184565) (lf 1810525) (lf 3440961)) (node (lf 12953297041) (lf 35738222010417) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 1417261) (lf 119860459298954) (lf 16309313747) (lf 113259898847256))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 16443187381) (lf 958549) (lf 3449251)) (node (node (lf 1253401) (lf 133056342933606) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 1135028616763703500) (lf 3359055)) (node (lf 1417385) (lf 1876169) (lf 1630362445917274154) (lf 3252619)) (node (lf 15906349229) (lf 15906611405) (lf 139104933028053) (lf 10469531676))) (node (node (node (lf 14027202705) (lf 1876035) (lf 14027202705) (lf 14027202705)) (lf 828762948696850582) (lf 118211661586583) (lf 3195173)) (node (lf 10404368996933625331722) (lf 33539064504349) (lf 126459139874978) (lf 3473755)) (node (lf 100616656707719) (lf 127008023060679) (lf 1135039063399366828) (lf 3383707)) (node (lf 11216124826914660876304) (lf 62127843434573) (lf 136905574121656) (lf 12885426211)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 63225878437907) (lf 941365585509941392) (lf 16980549853)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023577) (lf 50033349713947) (lf 3522871)) (node (lf 10478164998020038606860) (lf 139101174472885) (lf 127558852821158) (lf 3309929)) (node (lf 12416524425) (lf 58829174317131) (lf 1085497268139327664) (lf 9664544784))) (node (node (node (lf 900812294115631238) (lf 105565599039546) (lf 900812294115631238) (lf 900812294115631238)) (lf 7852171315) (lf 120410953375891) (lf 8658034753)) (node (node (lf 12282175639) (lf 868453) (lf 12282175639) (lf 12282175639)) (lf 136901614182553) (lf 6241869853) (lf 3547567)) (node (lf 319523) (lf 11806492703664705568816) (lf 136904835915977) (lf 3506545)) (node (lf 4094042157) (lf 7315497035) (lf 2007157) (lf 15369175064))) (node (node (node (lf 95118293049483) (lf 119859653066816) (lf 95118293049483) (lf 95118293049483)) (lf 1499191) (lf 14832804051) (lf 3383707)) (node (node (lf 12416393367) (lf 16241279082) (lf 12416393367) (lf 12416393367)) (lf 12685107379) (lf 6376087639) (lf 3490127)) (node (lf 1876141) (lf 125358554317000) (lf 62129722712141) (lf 3449251)) (node (lf 11812552870) (lf 44535523106831) (lf 9150688575524852891828) (lf 10469810204))) (node (node (node (lf 5570224147) (lf 16241279043) (lf 5570224147) (lf 5570224147)) (lf 101167352037526) (lf 14430027926) (lf 3326245)) (node (lf 14698127515) (lf 68723570860061) (lf 860261) (lf 3318163)) (node (lf 15503515783) (lf 127008023044231) (lf 62129722695761) (lf 3506559)) (node (lf 12953460905) (lf 7583965263) (lf 2072795) (lf 14362001443)))) (node (node (node (node (lf 89070240874630) (lf 12214362166) (lf 89070240874630) (lf 89070240874630)) (lf 100617462112403) (lf 63227757764691) (lf 139104664527037)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3440955)) (node (lf 1261718) (lf 139100905906333) (lf 66528037642343) (lf 3441003)) (node (lf 58827831877675) (lf 58829979607051) (lf 64329148424243) (lf 138548129792016))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 7852236853) (lf 1089988771796639890) (lf 3162371)) (node (node (lf 12282159251) (lf 16241279077) (lf 12282159251) (lf 12282159251)) (lf 9150418326558640242840) (lf 8389369933) (lf 3260741)) (node (lf 1368227) (lf 106115490054320) (lf 8855486620552901755048) (lf 3473779)) (node (lf 7315234829) (lf 7315628109) (lf 68727329415221) (lf 133051108442136))) (node (node (node (lf 918828892453732493) (lf 12885770304) (lf 918828892453732493) (lf 918828892453732493)) (lf 11437260579666835947542) (lf 16443416725) (lf 3277077)) (node (node (lf 32437539397651) (lf 136355548954736) (lf 32437539397651) (lf 32437539397651)) (lf 12550824091) (lf 761937) (lf 3424599)) (node (lf 30239321546759) (lf 56630687948871) (lf 68727060930637) (lf 3375485)) (node (lf 1450033) (lf 12322848423038629232654) (lf 8121131113) (lf 131951865233436))) (node (node (node (lf 10134659219) (lf 119860592590926) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 712777) (lf 3162411)) (node (lf 120407060603019) (lf 68723839311917) (lf 1908965) (lf 3490145)) (node (lf 3288670247) (lf 1646665) (lf 13577380161132188991568) (lf 9663963152)) (node (lf 16174817457) (lf 5436448785) (lf 1794235) (lf 1876003)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 133603213631667) (lf 63228026183699) (lf 778303)) (node (node (lf 47830433718291) (lf 126458467762266) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 120410684874907) (lf 3326269)) (node (lf 1253521) (lf 4362592315) (lf 66527500754985) (lf 3244397)) (node (lf 12550774955) (lf 113813212455051) (lf 1666395090623021106) (lf 100065759117336))) (node (node (node (lf 5033517067) (lf 12483117114) (lf 5033517067) (lf 5033517067)) (lf 12148170901) (lf 696403) (lf 3260675)) (node (node (lf 14429642887) (lf 16912449637) (lf 14429642887) (lf 14429642887)) (lf 33539064487979) (lf 121510733455517) (lf 3211591)) (node (lf 10773348927599370633250) (lf 811075) (lf 59930565173291) (lf 3228021)) (node (lf 15906218155) (lf 15906480331) (lf 139104933028083) (lf 10940022812))) (node (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 101717107957927) (lf 5839151127) (lf 3375389)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026805) (lf 63229100089443) (lf 3211609)) (node (lf 10847144904496058220550) (lf 98531217821732469624815622) (lf 110016824881924623227781164) (lf 3473789)) (node (lf 35737416572945) (lf 13960339654) (lf 136905641238713) (lf 12214255651))) (node (node (node (lf 10403111059) (lf 13825294414) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 8120885273) (lf 3162419)) (node (lf 12550627467) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3309923)) (node (lf 7046832169) (lf 7047094345) (lf 132507057856721) (lf 105562780467216)) (node (lf 132504104607913) (lf 7583965201) (lf 68727329366077) (lf 868387))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878454323) (lf 132505178595473) (lf 14020102025498824769596)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (lf 66524816023605) (lf 991257) (lf 3424567)) (node (lf 51131384569883) (lf 103916399665309) (lf 128108608643239) (lf 3457383)) (node (lf 15637749927) (lf 15638077641) (lf 132506990739632) (lf 9664503824))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 118211795902611) (lf 8658067521)) (node (node (lf 10268893331) (lf 138553095848026) (lf 10268893331) (lf 10268893331)) (lf 136901614280857) (lf 6241869909) (lf 3473729)) (node (lf 12953264273) (lf 96718788228421268288241712) (lf 136905372803303) (lf 3408241)) (node (lf 3288703019) (lf 1679437) (lf 16309313715) (lf 117657945423896))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 16443220149) (lf 696341) (lf 3482023)) (node (node (lf 1677910025) (lf 136354877866086) (lf 1677910025) (lf 1677910025)) (lf 11584834534455803985946) (lf 778331) (lf 3408207)) (node (lf 1482921) (lf 1745101) (lf 1630361895557480490) (lf 3375481)) (node (lf 15906218125) (lf 15906480269) (lf 139104933028021) (lf 113260167282716))) (node (node (node (lf 936845489248239752) (lf 15435874371) (lf 936845489248239752) (lf 936845489248239752)) (lf 101167352135846) (lf 14430126278) (lf 3227941)) (node (lf 10537361555) (lf 68723570860085) (lf 133056209641634) (lf 3490139)) (node (lf 127005875314855) (lf 127008023109831) (lf 1080994217999302828) (lf 3408255)) (node (lf 12953460909) (lf 44535523155985) (lf 16712007864) (lf 12886237248)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 92484965266054652776169490) (lf 1080978823225868432) (lf 16980549821)) (node (node (lf 99516339658901) (lf 14362165334) (lf 99516339658901) (lf 99516339658901)) (lf 94300641436780481642561560) (lf 12765570287955625001034) (lf 3211577)) (node (lf 12684861581) (lf 106115557073053) (lf 127558852591782) (lf 3342697)) (node (lf 15637881001) (lf 58829979623499) (lf 1990771) (lf 131951059927056))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094107701) (lf 133605092909203) (lf 1056881)) (node (node (lf 14429659287) (lf 1876074) (lf 14429659287) (lf 14429659287)) (lf 7084382990303170461848) (lf 68725718605853) (lf 3178821)) (node (lf 352291) (lf 11806492703664571351088) (lf 136904835915945) (lf 3359091)) (node (lf 3288702989) (lf 6241787981) (lf 68727597867123) (lf 126454038577176))) (node (node (node (lf 112711552868493) (lf 12885729344) (lf 112711552868493) (lf 112711552868493)) (lf 31339772796967) (lf 16443416787) (lf 3211535)) (node (node (lf 12416393353) (lf 16643981418) (lf 12416393353) (lf 12416393353)) (lf 12685107371) (lf 6376087631) (lf 3162451)) (node (lf 1876149) (lf 1630279) (lf 62129722712109) (lf 3473785)) (node (lf 1441962) (lf 12322848423588720623686) (lf 9298262528114529304756) (lf 15369207836))) (node (node (node (lf 3422773267) (lf 16643981379) (lf 3422773267) (lf 3422773267)) (lf 100617260679318) (lf 118211594469526) (lf 3162407)) (node (lf 102814874558611) (lf 35738221977629) (lf 893029) (lf 3375457)) (node (lf 127005875298439) (lf 963883583378350214) (lf 62129722695729) (lf 3539327)) (node (lf 11879653521) (lf 5436465169) (lf 2072763) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 133602945179827) (lf 63228026216531) (lf 1139544861982818492)) (node (node (lf 954862087250813074) (lf 138552827412566) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719529) (lf 12765570287405265141786) (lf 3506491)) (node (lf 1286297) (lf 9298023808194401697964) (lf 62129454243913) (lf 3457387)) (node (lf 58827831861259) (lf 99739700883462732043010058) (lf 1666395641519816786) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 12483076154) (lf 5033287691) (lf 5033287691)) (lf 7852171285) (lf 1089990970819895442) (lf 3187075)) (node (node (lf 14429642899) (lf 16242221170) (lf 14429642899) (lf 14429642899)) (lf 9150449853405433495704) (lf 6241755165) (lf 3293509)) (node (lf 1400995) (lf 581699) (lf 9150634525732254580904) (lf 3506547)) (node (lf 11879686315) (lf 7315496973) (lf 112434528969722038816768052) (lf 136349643374616))) (node (node (node (lf 43431850270731) (lf 131954281152576) (lf 43431850270731) (lf 43431850270731)) (lf 11437233557518980268054) (lf 1098999269653364884) (lf 3162395)) (node (node (lf 50029725442067) (lf 138554572243056) (lf 50029725442067) (lf 50029725442067)) (lf 12550758555) (lf 8657805393) (lf 3473751)) (node (lf 56628540153895) (lf 47834057990151) (lf 68727060930605) (lf 3391869)) (node (lf 35737416605713) (lf 114912858300615) (lf 8121131065) (lf 133051376877596))) (node (node (node (lf 10403094675) (lf 13825253454) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 991319) (lf 3244331)) (node (lf 120409073885339) (lf 68723839311901) (lf 1941733) (lf 3514795)) (node (lf 3825541159) (lf 598087) (lf 13577380161132188991536) (lf 10939924496)) (node (lf 16174686353) (lf 62127843418129) (lf 138554707230906) (lf 1876131)))) (node (node (node (node (lf 4765048839) (lf 15369420854) (lf 4765048839) (lf 4765048839)) (lf 133602945163411) (lf 102157552558725185994768402) (lf 210015311609918)) (node (node (lf 30238247673863) (lf 14630600794) (lf 30238247673863) (lf 30238247673863)) (lf 136901614297257) (lf 14698569883) (lf 3350935)) (node (lf 1581209) (lf 4362592311) (lf 66528037642313) (lf 3309933)) (node (lf 11611234443) (lf 120410416439435) (lf 16443662515) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 16443154611) (lf 6241820755) (lf 3293443)) (node (node (lf 14429905047) (lf 16913309820) (lf 14429905047) (lf 14429905047)) (lf 33539064422427) (lf 121510733389981) (lf 3162443)) (node (lf 1384611) (lf 11953940565911115726914) (lf 59930564976683) (lf 3277173)) (node (lf 12685025453) (lf 13758980237) (lf 136905641320661) (lf 100066027552796))) (node (node (node (lf 44533509398541) (lf 13825065027) (lf 44533509398541) (lf 44533509398541)) (lf 101717107957911) (lf 5839052823) (lf 3490077)) (node (lf 50031738707987) (lf 35738222026797) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 12282306727) (lf 118211393167559) (lf 139104396091597) (lf 3506557)) (node (lf 62126769446953) (lf 13893189830) (lf 16712106216) (lf 12215148598))) (node (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (lf 31339772715033) (lf 991317) (lf 3277107)) (node (lf 14698111115) (lf 106115557187765) (lf 1612345848116297798) (lf 3342691)) (node (lf 7046897705) (lf 860233) (lf 132507057856689) (lf 9664225296)) (node (lf 8855301943827363070096) (lf 132505178595533) (lf 68727329235005) (lf 1335402))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 132505178579089) (lf 14020102025498287898684)) (node (node (lf 15944596496403) (lf 14362124374) (lf 15944596496403) (lf 15944596496403)) (lf 35737953443865) (lf 12691900401952093700120) (lf 3473719)) (node (lf 51131384569869) (lf 103916399599773) (lf 128108608413863) (lf 3506535)) (node (lf 12416589993) (lf 15638012041) (lf 132506990543024) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 3825639475) (lf 133605361361107) (lf 8658034801)) (node (node (lf 100615582834835) (lf 15435874405) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184553) (lf 6241869901) (lf 3506497)) (node (lf 105563586494608) (lf 11806492703664705601592) (lf 132506789404873) (lf 3457393)) (node (lf 4094009387) (lf 5436448843) (lf 16309182643) (lf 119856968712216))) (node (node (node (lf 13624500363) (lf 113262583201856) (lf 13624500363) (lf 13624500363)) (lf 16443154581) (lf 7852499029) (lf 3514795)) (node (node (lf 3825410069) (lf 138553901154406) (lf 3825410069) (lf 3825410069)) (lf 11584825526706189451290) (lf 778327) (lf 3440975)) (node (lf 1876137) (lf 1876173) (lf 1941613) (lf 3408249)) (node (lf 11879669927) (lf 1695823) (lf 136905641074869) (lf 117658213859356))) (node (node (node (lf 5570207763) (lf 868419) (lf 5570207763) (lf 5570207763)) (lf 101167352135830) (lf 118211594469526) (lf 3260709)) (node (lf 10537361547) (lf 33539064438813) (lf 1876069) (lf 3539291)) (node (lf 12282290311) (lf 118211393151111) (lf 1135037413527748780) (lf 3441023)) (node (lf 11879686289) (lf 5436465225) (lf 136905574121656) (lf 13825064995)))) (node (node (node (node (lf 1335435) (lf 102266795671606) (lf 1335435) (lf 1335435)) (lf 92487031301390908245950482) (lf 1728595) (lf 16980484317)) (node (node (lf 117108525703317) (lf 131955757547606) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719541) (lf 104575551798932480008470554) (lf 3359035)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 127008761233574) (lf 3359083)) (node (lf 15637749897) (lf 58829979639883) (lf 64329148555347) (lf 133050571571216))) (node (node (node (lf 1138699) (lf 113262180548666) (lf 1138699) (lf 1138699)) (lf 3825639445) (lf 1089990970954121427) (lf 8657969217)) (node (node (lf 100615582834823) (lf 16107044965) (lf 100615582834823) (lf 100615582834823)) (lf 9150449853405433594024) (lf 8389369941) (lf 3195205)) (node (lf 417827) (lf 12953559217) (lf 136905372803273) (lf 3391859)) (node (lf 7315267629) (lf 7315529805) (lf 66528306159669) (lf 10201415704))) (node (node (node (lf 918828891648401546) (lf 15369502784) (lf 918828891648401546) (lf 918828891648401546)) (lf 34638307581975) (lf 14295916693) (lf 3326223)) (node (node (lf 828746454143238280) (lf 16912449642) (lf 828746454143238280) (lf 828746454143238280)) (lf 102816351084699) (lf 6376054863) (lf 3359063)) (node (lf 1026919682631073954) (lf 56630151028807) (lf 68726792478797) (lf 3187075)) (node (lf 1441958) (lf 12322848423588720623630) (lf 9298276040562678857908) (lf 126454307012636))) (node (node (node (lf 5570256915) (lf 16912449603) (lf 5570256915) (lf 5570256915)) (lf 1515577) (lf 712789) (lf 3211559)) (node (lf 120407060603027) (lf 68723839311925) (lf 958565) (lf 3408225)) (node (lf 8486322021408760414342) (lf 1035941177416278150) (lf 62129722499121) (lf 83572547584016)) (node (lf 16174686377) (lf 62127843434513) (lf 1990875) (lf 14630469667)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 102816485367955) (lf 50033618214931) (lf 1056863)) (node (node (lf 954862087519248530) (lf 14630559834) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288719513) (lf 121510733439179) (lf 3522875)) (node (lf 1286289) (lf 9298010295745849426076) (lf 62129454243881) (lf 3506539)) (node (lf 10994520700901422022666) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 10200834072))) (node (node (node (lf 2885902347) (lf 15369453626) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 1089990970954113170) (lf 3195139)) (node (node (lf 118209782145171) (lf 16643981413) (lf 118209782145171) (lf 118209782145171)) (lf 9150449853405299277976) (lf 8389369885) (lf 3342661)) (node (lf 1466531) (lf 614467) (lf 9150666052578913616040) (lf 3539315)) (node (lf 12684992683) (lf 14027432139) (lf 112434676543674628493180980) (lf 138548666662936))) (node (node (node (lf 43431850270727) (lf 133053792796736) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579666835849238) (lf 1761367) (lf 3244315)) (node (node (lf 32437539397643) (lf 136355683172466) (lf 32437539397643) (lf 32437539397643)) (lf 846779546229620890) (lf 1585337443887579216) (lf 3490135)) (node (lf 56628540137479) (lf 56630151012359) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 62126769446957) (lf 114363102478534) (lf 8121032761) (lf 136349911810076))) (node (node (node (lf 12013707411) (lf 15369617486) (lf 12013707411) (lf 12013707411)) (lf 35737953558569) (lf 712729) (lf 3309867)) (node (lf 12550627475) (lf 68723570810909) (lf 2007269) (lf 3539297)) (node (lf 7046766631) (lf 7047028807) (lf 13577380161132188794928) (lf 100065222246416)) (node (lf 132504104607917) (lf 7583965257) (lf 2072701) (lf 15435874339)))) (node (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 8929043885775664726162) (lf 102158438002440724053245970) (lf 8658067577)) (node (node (lf 47832447000599) (lf 131956025983066) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 14698504347) (lf 3375425)) (node (lf 1581201) (lf 4228341815) (lf 66528037642281) (lf 3342701)) (node (lf 12550758539) (lf 119860593524939) (lf 134706483716307) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 133053390143546) (lf 11476770955) (lf 11476770955)) (lf 12685090997) (lf 7852433491) (lf 3326211)) (node (node (lf 118209782145159) (lf 15435907174) (lf 118209782145159) (lf 118209782145159)) (lf 32439015923739) (lf 139103053717661) (lf 3244363)) (node (lf 1417379) (lf 1679561) (lf 1630362445917470794) (lf 3309941)) (node (lf 11879686285) (lf 14832771277) (lf 136905641320629) (lf 102265050841116))) (node (node (node (lf 10035389090457605734408) (lf 14362001475) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 101717107859607) (lf 47834326425623) (lf 3522845)) (node (lf 50031738707979) (lf 35738222026781) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 11342766215) (lf 127007486189767) (lf 139104396091565) (lf 3539325)) (node (lf 62125695639569) (lf 1712209) (lf 136905574121656) (lf 12482723875))) (node (node (node (lf 14161207443) (lf 133054732320846) (lf 14161207443) (lf 14161207443)) (lf 66524279136297) (lf 696345) (lf 3326259)) (node (lf 14698373275) (lf 106115557187757) (lf 1612345848116297766) (lf 3359079)) (node (lf 11879653543) (lf 14027399367) (lf 132507057660081) (lf 113259361976336)) (node (lf 1466419) (lf 114912858316945) (lf 68726792364093) (lf 16107044899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfac46ec4c90799 0xcd419d84fc91bf 0x4ac09884fe91c3 0xf741bf83d891c7) (w 0x239e1a6846491cb 0x1eb2474c7630dfd 0x23b628988eb890a 0x1ec2477c7630d3d)) (q (w 0xf62478c8d3090a 0x192435448f387fe 0x23ae47588c48d53 0x1a8c3a4c74b0e91) (w 0x187247ac32b0bb2 0x1d8247bc64b0ec2 0x23e630e86ed0ec6 0x1bb4347c7630d1d))) (q (q (w 0x23041fd878891f7 0x1ad4375866891fb 0x240619e88ff8276 0x140c481c6450e09) (w 0x241e3a285d8920b 0x14da484c26f04cd 0x1d8c391490b830a 0xd2a487c761121b)) (q (w 0x1c6a1ffc3ff0806 0xcf42ac86b10e86 0x227c25587d28807 0x1dae3b5861c8ab3) (w 0x244630e86490ed9 0x203a489c2df0fa5 0x15e248ac31b063a 0x1c8c19589178bae)))) (q (q (q (w 0xd9444d49198d3e 0x1d3c33d491b910a 0x4ec10786610cf7 0x247605e8112841f) (w 0x14d248fc27b04a1 0xc92490c3810a0e 0x90c2e7492385c2 0x24961bf846a8b9f)) (q (w 0x14042b9890d0dfd 0x1bfe30f85490a26 0xdfc1b783fd0695 0x249e347869e921b) (w 0x142a494c5250b09 0x1fb4009492b82d2 0x24be3258752925b 0x1bca498c31b0651))) (q (q (w 0x1ca436449338dea 0x1b2e37a86ca8d93 0x1a8249ac6430d09 0x4a49bc7550eae) (w 0x1b7249cc0ef01e6 0x24f6376893b8ec6 0x1a4249fc6470d29 0x24fc37246918eae)) (q (w 0x2506318882a927f 0x20ca4a1c6311095 0x4a49cc7e11272 0x3b407887f18fe2) (w 0x1d4a076c93901ea 0x203400940f19276 0x24e63f2801281eb 0x199a3f0c7e10025))))) (q (q (q (q (w 0x22409d86530e42 0x194e1b283d68113 0x1a2a3b3c7670c39 0xe7442349119222) (w 0x251e2638848928b 0x1fd61a587f50025 0x252607c80fd0025 0x1a024a5c4c51149)) (q (w 0x253e34f894d8ec6 0x1d2c369495184ae 0x1b3e3b186ce8da7 0x7323eec7dd0025) (w 0x9ec4494953833a 0x9b24aac849102e 0x11d4413495782d2 0x1d5c3aa4959902e))) (q (q (w 0x25760c2814e92b7 0x124449c80fd1095 0x198a4afc40f0106 0x1a3609d868d0ea2) (w 0x191e32386f309ad 0x22f440681e5029d 0x1fb40a7496183d6 0x1ab419e47ed9112)) (q (w 0x22f4406814e92c7 0x4ec320866a901b 0xcf411788fe8c83 0x23fe2dd85e08cd7) (w 0x179427b85bf12b9 0xf724aec1330bc2 0x131c418496588c6 0x4cc09b826c92cf)))) (q (q (q (w 0x3ec07b87f092d3 0x3ec089496b81fe 0x3ec07b801292db 0x25c60f9833292df) (w 0x1b0a4b9c4c709ad 0x1d5c36f46c38ec6 0x23524bac6d10dbf 0x16ec2ee497783e6)) (q (w 0x223c292888a92f3 0x18c4314885892f7 0x25fe314882692fb 0x7424c0c9030da9) (w 0xdc4023898382d2 0x226a4c2c3db07b2 0x1f624c3c8c3082a 0x1d824c4c2e105be))) (q (q (w 0x1d8630e832911de 0xb7c3e748ef85ea 0xb7c41f498b9072 0x67c0e8498d8faa) (w 0x212c20a8856931f 0x264e2f985f11323 0x4a4cac5130a01 0x1fa4009496992d2)) (q (w 0x265e11d80968fd3 0x16224ccc19f0399 0xe1429a490d921a 0x8824cdc5870b0a) (w 0x73a4cec23d0b3a 0x234a4cfc15d03d6 0x177a4d0c62d0c52 0x99a4d1c4f309ee)))))) (q (q (q (q (q (w 0x269e05389a58432 0x10324d4c6450e4d 0x1c3a4d5c341068a 0xda41ed470f8ec6) (w 0xad40a282b0935b 0x50c0a482b28563 0x26be3a58730856b 0xedc1d149b18d26)) (q (w 0x1cb24d9c3db07ba 0xf042b347638ec6 0x51c0c685890b0a 0x181449b8326936b) (w 0x26e63b18722936f 0xaca396c92f0e59 0x2d4009492f823a 0x13d42b349bb8176))) (q (q (w 0x1d1e4ad8746937b 0xc9a4dfc94d0ea5 0x1d3c31949c18d3e 0x4ec00286611387) (w 0x1cbe3ab872e938b 0x271e2cb87630e89 0x124e4c11d0f49 0xdc2319c6350c66)) (q (w 0x256c392463586fe 0xf6a4e5c6070e4b 0x16b42cc49cd804a 0xf7431a83d8939f) (w 0x1a0432589c08c6b 0x6d40d0468184ae 0x274e0e881cf13a3 0x2756099813503a1)))) (q (q (q (w 0x9ec3da49d393a6 0x249c16249d784f2 0x276618b8332924f 0x276e0a1814503f6) (w 0x20524eec4c910fd 0x132444049df8992 0x278e264888293c3 0x279626284c910e5)) (q (w 0x1a5a4f3c4010695 0x16b430246498c92 0x12dc17586048d2f 0x27ae04c811293d3) (w 0x27b63d3811d1095 0x1a1a4f7c4b70c01 0x9ec19549f18c8a 0x27d632286a493e7))) (q (q (w 0x1c9a4fbc027039d 0x4543e4472793ea 0x27b614089ec93eb 0x8242cd49f984f6) (w 0xc9c4a7825293f7 0x27fe394871493fb 0x28060db81bd0399 0x742501c17f0399)) (q (w 0x1c12502c9d30086 0x275400949f193e2 0x281e10482c293ab 0x1fa2388c7570e21) (w 0xa044e44a098992 0x49a4e4c24b12aa 0xa541994a0b880a 0x283e20083da941b))))) (q (q (q (q (w 0x1c4a2bfc57f0ac9 0x165429f87310e96 0x284632482c08e63 0x190e321868504a1) (w 0x226a342c5470b05 0x1d3c3664a13898a 0x1af250ac6ad0d9b 0x16b444146bd8e9e)) (q (w 0x28660a88256942f 0x216250dc5490c0d 0x8c0894a1d8502 0x28862a48576943f) (w 0x44a381c74b0e05 0x59c3f2874b9292 0xf72511c947017a 0x13144254a2586ca))) (q (q (w 0x1f02511ca23144f 0x9c2364a2985d6 0x136c2814a2b8046 0xd341b2870510a2) (w 0x96434383dd0c8a 0x20ac10484690132 0x17bc42b85f310a6 0x54430d84c51096)) (q (w 0x19165118811128e 0x1914382c4c9108d 0x211c01383dc8c8b 0x118c0894a2d8992) (w 0x211c516894907ba 0x191426284c91096 0x682322c9470fca 0x11c4dd811312de)))) (q (q (q (w 0x19144a387e5039a 0xd940b7814302fe 0x9c51189470fca 0x3e408947058e0a) (w 0x251c4dd8a271293 0x212a4b7c7e50026 0x251626284c9128a 0x25ba511c14903f9)) (q (w 0x251a322c645128a 0x8c382896f88d6 0x62429a46458c8a 0xe8a382c5830b0e) (w 0xd9c2364a2d893e 0x28c60ff826c945f 0x274a519c143056d 0x173251ac0fd01fe))) (q (q (w 0x28de2ee85e50486 0x1d2a51cc1b70391 0x1324425884706ce 0x1f944b78947098a) (w 0x25964b284a08e97 0x25be3f289bb01fa 0x49c51dc063039d 0xdfc1df834b0976)) (q (w 0x25144b783d907ba 0x132442389bb015a 0x1d2c32287e5109e 0x1d2e26d88528c8b) (w 0x1f944dd494590a2 0x25be2d585dc8fcb 0x14ca4ddc5110bc9 0x28f62ee85e1031a))))))) (q (q (q (q (q (q (w 0x7f40c381890bc9 0x28fe0e781d1033a 0x150a322c645144d 0x19144a34a2793fe) (w 0x1e663cc80128c8b 0x192e32587530c0d 0xcf400289c30d59 0x80410389c48d5b)) (q (w 0x4f609e8012928f 0x270e2ee84f7146d 0x1f1a4e2c5110bbd 0x138a520c88501b6) (w 0x132443d44e389e2 0x188c318885a9487 0x291e37a872a948b 0x11a2524c21b04d9))) (q (q (w 0x6342f04a4b8852 0x253c1954a4d8bba 0x84c133494f84a6 0x294636f8764949f) (w 0x12a4529c61d091a 0xc9a52ac4c50c46 0x159a52bc62505ea 0xafc2cd45678786)) (q (w 0x192c36e4a598a8a 0x7ec2c2464b891a 0x296e2a4853e8dbb 0x62c01083830059) (w 0x62e29285888043 0x297620b84110d59 0x123438a87290dc5 0x297e1c787158a8a)))) (q (q (q (w 0x584009819d029d 0x12a42494a6182d6 0x280e50181d094c7 0x1cd2532c04507b1) (w 0x299e37285950dea 0x15ca523ca470de5 0x94a534c51507ee 0x1da430e4a6b9222)) (q (w 0x29b61f585728ed3 0x1d92537c7650c39 0x1d5630e87550eae 0x1adc19e47578c02) (w 0x1d9649b86068d6f 0x135a538c2e1064e 0x15ec2ee4a7387be 0x1b5e37a86d694eb))) (q (q (w 0xb2453bc6490ed9 0x1aac3454a798c3a 0x119401284688d17 0x29f614f85e094f7) (w 0x181a53fc2eb0585 0x1bce37986f50eba 0x2a0653d836f08c9 0x2a0e013802504d5)) (q (w 0x135a542c29d0bc9 0x243c30e4a87927a 0x2a2628984fc921f 0x1792545c18704d5) (w 0x2a36296850b0302 0x14b4547c1650a15 0x1ac6358833c9523 0x2a4e2b987250c01))))) (q (q (q (q (w 0x1424285802706d9 0x2a5e1b4850e952b 0x242e284890b0a1d 0x14ca54cc5250bb9) (w 0x2a762f28a9b830a 0xcf254fc5ab0c09 0x6bc20146b58d6a 0x140c0bb85228807)) (q (w 0x285419e417789fa 0x1b9637a86e4942b 0x115253bca770c39 0x29dc1614455811e) (w 0x23e647c84d694ef 0x294630e8a510921 0xf32550c18d0665 0xd4c46f4aa386a6))) (q (q (w 0x2a961b2846491bf 0x13fa553c5250b05 0xa642f04aa982a2 0x265e03b89969557) (w 0x882271c13909c5 0x13dc2e44221826e 0x172e27b85ca8b93 0x13922e6c4f70b99)) (q (w 0x4dc10f44e58272 0x68609a81a0843f 0x88a0b7c13302dd 0x13cc4904223826e) (w 0x173e27b85ce9243 0x14ca2b2c4f50ac9 0x13cc29b453389e6 0x158e27a85628a6f)))) (q (q (q (w 0x267229ac4f30a69 0x4d44e8499d826e 0x666096819893a3 0xd6a2dbc4ef0b6d) (w 0xcdc1cb435b866a 0xe5619b8394872f 0x148a290c4eb0a41 0x13bc2dc452389d6)) (q (w 0x16d627785b48b73 0x562106c12f0419 0x13b42ad41598256 0x155e27685568ab7) (w 0x107a20ec3390839 0x4b40cb441f8672 0x56e095815a832f 0x137a1acc33506b1))) (q (q (w 0x4c426e44df8262 0x138609884e089bb 0x298a2bfc4f50afd 0xc6c4914a63898a) (w 0x247e18e891e9247 0x83a4e4c9c91125 0x4d4530420f825e 0x297619c8a5c94c3)) (q (w 0x23ba4afc64512bd 0xc6c53848ef8c4a 0x2466315891894e3 0x1231ec63d0009) (w 0x18dc002463f8c7e 0x18e631c80048c6f 0x4ea002c63b0009 0x198c09d463b8cc2)))))) (q (q (q (q (q (w 0x198e332813a8cc3 0x4ea332c6670275 0x1abc19e413b8cd2 0xcf6359833c8ccf) (w 0x194230ec76d0c39 0x1bd432e46518e52 0x197e355865e8cbb 0x1ae2334c74f0df1)) (q (w 0x1d3c32a46ab8e9e 0x19b63a7866c8cab 0x18da339c74f0ce5 0x1d4433046378ea2) (w 0x199e3a886668cc3 0x18e2357c7430e75 0x1d0c33146398e86 0x1ac63a186b08cc7))) (q (q (w 0x1992002c7210009 0x1c8419e46658e42 0x18f6375863c867b 0x193a359c6eb0d69) (w 0x1a7432c464f8d3a 0x19c634e86708cb3 0x1a6a33fc69d0cfd 0x1a7431f469b8d3a)) (q (w 0x4ce09980128c7f 0x4a0a0c1410025 0x4a400941398272 0x4d609a80128253) (w 0x4a09bc1370025 0x1fe4009413f827e 0x1ad640280128d3b 0x4a35cc8010025)))) (q (q (q (w 0x202400946eb8f76 0x1be63fe80128deb 0x53a009c7750025 0x3c0a7400b8016) (w 0x46008814e801f 0x13720a7c33b09bd 0xcec27044dd8676 0x53e274814e89bf)) (q (w 0x137a26ec4e909b9 0x13c427244df89d2 0x13960c2892089c3 0x248a2bfc3c10afd) (w 0x1c4c247218c4a 0x1cee068895e8e53 0x11c623c84710d65 0x272a23cc38f1545))) (q (q (w 0x1b7c36247438a92 0x1d4606d8a7e8e9f 0x15d430183230bb1 0x23dc4d4895b0e8a) (w 0x4da3b6c76914de 0xc9a3bac00f0016 0x1b7c53747bb85be 0x1ff61c78a528ff3)) (q (w 0x2402400c3c30b0d 0x1574382480586f2 0x146428d89008e0b 0x202647b869e8a33) (w 0x9aa490c90f0aed 0x7044de492382a2 0x19024afc5830b12 0x3c4249498585e6))))) (q (q (q (q (w 0xbac25680db0c0e 0x272e2de8a9881e3 0xca2487c90f0ae5 0x20241954a538eca) (w 0x2a8e34f893094ff 0x402556c0bd08d5 0x64c4804aaf8012 0x87405982669563)) (q (w 0x24260ff89089567 0x16242a381d314a5 0x14fa529c5250b06 0x15244904ab58e22) (w 0x2ade05a81349243 0xf4255cc95b0c09 0x123255dc05706ae 0x256c380474f8e9e))) (q (q (w 0x15241c7864a957b 0x12343728706957f 0x2b061c7835309fa 0x180255ccab914dd) (w 0x256c24685950a72 0x1d7c354832c9587 0x2b1e1b883da958b 0x2b261ec83a3000e)) (q (w 0x1c2a565c5ab0b29 0x1acc38e4acd8d66 0x24022abc1b10aae 0x15ca38ec5550aa6) (w 0x149454a4acf8a92 0x2b4e207846895a3 0x9bc56ac5ab0bc1 0x1d8256cc60515af)))) (q (q (q (w 0x299c2464adb85c2 0x11b61a6846c94cf 0xd3456ec40f08c9 0x107e50a841e95bf) (w 0x11a250ac01906b5 0x13041a54ae1815a 0x5e42ec44bf897e 0x1802260c51f0af2)) (q (w 0x1fc21a4ae38a92 0xd8c572c46b08ca 0x149e293850895cf 0x14443424ae986c6) (w 0x2bae2a8813a8d0b 0x11aa576c3630a11 0xdfc2c14aef815a 0xe142c24af18702))) (q (q (w 0x28541e64af38b0e 0x2c42354a15879e 0xeb41d483cc95eb 0xd400a863e95ef) (w 0xe8257cc3d1079a 0x1ba425c43a18776 0x1c420e44b98d62 0xe5a038c5970b2a)) (q (w 0xd61e883cd006a 0x15cc2bc83b30805 0xd3423543978a26 0xecc1d4853e8807) (w 0x1ba6320870c8d63 0x142a571c5ad15c5 0x11aa57dc50f0702 0x17543024afd86d6)))))))) (q (q (q (q (q (q (q (w 0x2c062a9857295ff 0x2c0e1a0837f15c9 0xd2a573c34115cd 0x177a25ec4bd0976) (w 0x2c1e1378b058b56 0x1aa44ad83270c0a 0xf7c26b86f70dde 0x19d40cc4a5394a6)) (q (w 0x2ec57e41998cc6 0x294e2928a528ceb 0x1af601a86bd12c5 0x135a584c2990665) (w 0x2c2e25b82eb0de6 0x9b413582370441 0x5b605c816d161b 0xc9c587c26f0bc1))) (q (q (w 0x2c4e137832a9623 0xd2a58ac26f0bbd 0x14ac2844b178a5e 0x2bb62958aec9633) (w 0x2a64228c451146d 0x14bc51b4b1b8a4a 0xaa42f24b1d8682 0x2c861708326963f)) (q (w 0x9a2591c2e11261 0x177a134c26f03fe 0x28da592c5c50526 0x65a593c341070a) (w 0x1652339c63b0ce6 0x136c594c767135e 0x2cb628885089657 0x1782597c21904d9)))) (q (q (q (w 0xfac26b4b318526 0x2cc62df8b309667 0x2b3a59aca4709ad 0x103c5404acf87d6) (w 0x2ce61778326966f 0x142259dc2ff0665 0x136c27e4b3d86ca 0x171c2f04b3f869a)) (q (w 0x78c33086789683 0x19e61b383da83c7 0x2d0e1a085c31479 0x44a5a2c44d0695) (w 0x8ac2dc4b4781a2 0x135a5a4c5950b36 0xd745724b4b87f6 0x199c35d4b4d8682))) (q (q (w 0x75c0ee86408d77 0x146c0aa84fe969f 0x83e113820e96a3 0x2d4e359873f0b69) (w 0x11a25aac2330886 0x18025abc42d016e 0x160a5aac60716aa 0x14943298b598776)) (q (w 0xff44f34b5b87fa 0x10b6216846893cf 0xf6a5aec1870b11 0xd741ed4b5f86ca) (w 0x2d665ac895e96c3 0x257a5b1c0ab04cd 0x100419f83db0702 0x19f633e820c96cb))))) (q (q (q (q (w 0x2c625b3c1950a89 0xf041a54b1986be 0x2dae28b815896d3 0x11825b6ca470af1) (w 0xb124bac48d12ea 0x7fc132493f927e 0x83433f86b696df 0x2dc62e285e08cff)) (q (w 0x1d3e1c7874f08f1 0x13f25b9c6490589 0x14942844b7593e2 0x28de2f78a3696ef) (w 0x1cfa5bcc2a70bc9 0x74c1994b7b8c7a 0x9142ef4b7d85b2 0x9ac059822096ff))) (q (q (w 0xef40274b8184ca 0x2e0e06d8490809f 0x2e16011807f0265 0x2225c3c063024d) (w 0x31c222822f00ce 0x4242488179035a 0x24ec19389310216 0x1bdc37686a90cbe)) (q (w 0x1114335406785be 0x4240bc81ad0762 0x3943ee40898216 0x6b61458826818f) (w 0x256424280ad0f35 0xbac303422f904e 0x11160c881cc8763 0x1c72335c36708d5)))) (q (q (q (w 0x31a28ec51d0a3e 0x1d9459140c781ce 0x2e2608b87bc8ecb 0x2ce2393c7271441) (w 0x24f42474b39850a 0xa0c193448f89ae 0xb7c5514b8b85b6 0x3c3ee4aa391ee)) (q (w 0x16525c6c81d0022 0x7cc0e54b8f8b5a 0x2e360058b8c9723 0x7325c9c4d91659) (w 0x16040e74b9583ea 0x7325ccc505172f 0x2d43ee4b9b83d2 0x2940894b9d8176))) (q (q (w 0x7425d0c0f9173f 0x7425d1ca0302de 0x17b40d04ba5804e 0x2ea60fa81ce974f) (w 0x1f725d5c1610a15 0x2e325d6c0fb01ee 0x6140b74b8d903a 0x135c25b87bc975f)) (q (w 0x5840e54bb18232 0x2ed60de85869767 0x13fa1afc35f0695 0x17725dbc7130e06) (w 0x8f410f445188a2 0x11945c2846a9773 0x27c64f885029777 0x2ef60a181e91335)))))) (q (q (q (q (q (w 0x2eda5dfc5810399 0x2d44a44bb782a2 0x249e49389309783 0x186c30b827913f9) (w 0x253e13c894e93fb 0x10324a8c9510655 0x1f409b4bc38736 0x1c01189d2978b)) (q (w 0x5bc0a181a0978f 0x274a5e4c9d31746 0x127c1ee4bcb8572 0x2f3e5e58bcd804e) (w 0x2f265d180431791 0x2f4614f8331024d 0x2f4e0488291019d 0x185c16f82790d01))) (q (q (w 0xd945d14bd58c36 0x10ae215846897af 0x1c5e5849d1455 0x2ec08980ff105e) (w 0x13244f284c710e2 0x186c30b894e9797 0x288425b8742929f 0xfec2f589e305d6)) (q (w 0x7cc3e2877f10fa 0x253c3228119023e 0x290c04c80ad0f46 0x1fa40e980430226) (w 0x185c5e081cf03a2 0x279426384c910e2 0x1d0e4ee82091796 0x13243a185f3105d)))) (q (q (q (w 0x1d0e4f285ef13ca 0x279407e80f91411 0x7843938b2293c7 0x278624289e08e4f) (w 0x257c23285071501 0x27941a5840b0842 0x28dc2928bae9413 0x278458e8a09068a)) (q (w 0x92c4f288770bde 0x44c05687a30e86 0x131c4388bcb13c6 0x286a4f0c5f70992) (w 0x8241758259137e 0x17bc08c89dd0f8a 0xfec39384d10c8a 0x185c3bf89e110fa))) (q (q (w 0x1d0c0a889e50c36 0x2f2c4f181130132 0x134652184c9105e 0x45c4238bd50f89) (w 0x17ac44149bf823e 0x20bc4df89e509a2 0x131c43880ad0f46 0x1d0c0a881130132)) (q (w 0x17cc2648bcb13c6 0x59c4e944d193ca 0x277c07e89e30e87 0x26fe4f285f309a2) (w 0x44a4eec16904d5 0x13444ef80bd137e 0x134626484c710e2 0x103421983bf0941))))) (q (q (q (q (w 0x18c28585811356 0x5a42f781cf09c2 0xf741ec837f06e2 0x2cc05c892d073a) (w 0x134408984c7017a 0x142c2c0888e937f 0x191427088950e4e 0x259c08e85ef0bd6)) (q (w 0x3041b8888d0f02 0x26fc08984c70c2e 0xf741bf83df001a 0xe741ec81cf00c6) (w 0x1c9e26881d1033e 0x207441b8209129d 0x49c25e88b50f56 0xefc20681f30c8a))) (q (q (w 0x2b42f784630942 0x74c031819f0e4e 0x44c04c81cf03a2 0xf741ec837f137e) (w 0x1a02393c4d1073a 0x1a0630d861713ae 0x210c42086ff1079 0x1a044c4898b1076)) (q (w 0xc5c1998645045e 0x159c25e84510b0a 0x5140a381810bd6 0x17cc250819d038e) (w 0x118c5d18baf02de 0x26405685ef06ca 0xdfc1ef834d0226 0x5441ce83dd07b2)))) (q (q (q (w 0x26242d689b688a3 0x225425b88931392 0x19142f289671122 0x17cc2f785eb0f8e) (w 0x45408e80cb0a0e 0x114440b80c106e2 0xf741ec837f0e4e 0x186c30b800d073a)) (q (w 0x26fc2688113098e 0x1a062f9883088a3 0x82434046ff85c2 0x2252340c6ff13fa) (w 0x26432286810bd6 0x2943d289bf102e 0x22440898451125a 0x7cc0e64681898e))) (q (q (w 0x286c0c8888f0dff 0x1a0c348895b0582 0x824175815104b2 0x17cc4b389d3111a) (w 0x1f1c2f58895096e 0x185c44886810232 0x26fc40b80990c36 0x17bc263811308a2)) (q (w 0x1a045e089d48d03 0x17cc5e3445188a2 0x259a228c11308a2 0x3f407c89d5179e) (w 0x1a06268845101fe 0xd9c517849b07b9 0x3e44ea8bc70d02 0x134422880ff01fa))))))) (q (q (q (q (q (q (w 0x1a0605d866a88a3 0x1fc4393c08308d1 0x22143408113008a 0x13442628451098e) (w 0x1fc4393811292cf 0x114426388850d02 0x49a4dfc4d1098a 0x26ac06789c983e6)) (q (w 0x169c11084350476 0x39c006896b04b6 0xac1b28ba303a2 0xd741ec81cd00c6) (w 0x280c340896707ba 0x134408989bf0086 0x1314228888508d2 0x144c44f423b898e))) (q (q (w 0x3c47481e90a02 0x228c19582910d3e 0xcc45e88645024e 0x18c11d826704de) (w 0x2e8c0e6815103a6 0x39c02181d11406 0xd3448d8365137e 0x44c4b383dd07b2)) (q (w 0x2214340861b0c2e 0x13142288899098e 0x28940b7423b89a2 0x73c0e68181008e) (w 0x26fe0238ba292cf 0x277e1ed83d906ca 0x90c4f0c5810bb9 0x61c15882ad03fa)))) (q (q (q (w 0x180a4f1c0630662 0x252c31e82e115d6 0x17a42d5815502ae 0x25344ad85a904ae) (w 0x81c34f86a11142 0xcac0ff82010412 0x186c30b8279129e 0x26443087ef112e)) (q (w 0xbc40c80ad0f4e 0x22740cf88331426 0x11c1ee846309c6 0x2d43f880bd1746) (w 0x221411d84d10d02 0x81e26384c508a2 0x14cc2f284851145 0x81c32281eb03e6))) (q (q (w 0x11c1ee835d13c6 0x2b43d38ba3033a 0x2d43f889df03a6 0x2214340823b017a) (w 0x131422884d1098e 0x11942d18b3c840f 0x7cc2068b03070a 0xe6c05e89df00c6)) (q (w 0x1fc4103836507ba 0x2214340823b016a 0x13442628451098e 0x253e13c895086bb) (w 0x7440a8835d0c8a 0x81c1b283dd008e 0x26430d861703a6 0x2f440c80ad0f4e))))) (q (q (q (q (w 0x1a0411d80b50fe2 0x131422884c7110a 0x17a44a5420789a2 0xc9c26d82e11142) (w 0x2534481869f0a06 0x185c13c82570d0e 0x2b43d380990c36 0x22740a888331032)) (q (w 0x11c1ee891b069a 0x81c4cc81cf039a 0x2d426886810fe2 0x1144442823b017a) (w 0x27621aec4c7098a 0x27c412c46178bd2 0x185c450820909b6 0x5141ae86450232))) (q (q (w 0xd3448d836502de 0x674023889d07ba 0x7344b3883302a2 0x186c1038999039e) (w 0x1fc405e88190132 0x2214340823b016a 0x13442628451098e 0x2ec05a87f0840f)) (q (w 0xd761b2850e8477 0x22e2228c2090b31 0x1aec1ac44d19346 0x144427f4359866a) (w 0x19161df840c8c2f 0x94235dc72f0b31 0x2cf4454494b8412 0x11aa4a8c4f109e6)))) (q (q (q (w 0xd94286496786ca 0x27661c0846a8a1b 0x140c2a287110e01 0x185e30b85de93c7) (w 0x23424f2c5ad0bb1 0x24945b049f187f6 0x27f6397859a924b 0x282605c80b31259)) (q (w 0x284e003800d0181 0x2f12517ca090225 0x28de13582650172 0x283a3a3c7470c05) (w 0x1494285436186c2 0x290e2008370941f 0xc7c10082e50581 0xb960a88a308403))) (q (q (w 0xdc21dcc3b90745 0x15243014aeb8702 0x2f1e16a81d096c3 0x21c0844bcb804e) (w 0x136c2cb408781aa 0x2f462978582979f 0x15e21e8c35307a1 0x18b45364bd587de)) (q (w 0xb84508861c94db 0x12ac54384929423 0x19da5ecc61b0c32 0x215a0cbc1970c7a) (w 0x1ad233bc78f03e2 0x2f6e45a800f0016 0x2f760f581e50015 0x2f7e0f581e50ee9)))))) (q (q (q (q (q (w 0x72a5f0c1b70341 0x4cc007800b026a 0x1f825f1c00f0016 0x2f9641b800f0016) (w 0x2f9e3ee831f0fc1 0x2fa6419831f1031 0x87a5f5c01117c9 0x4d25f6c2d70be2)) (q (w 0x445f14bef833e 0x271e4e385d897c7 0x1d1e30c87470bb1 0x2c5f8c0111271) (w 0x2fce427819b033e 0x213c005800f17e1 0x59c057826c97e3 0x1524289874697eb))) (q (q (w 0x2fde1e089bc8e8f 0x72a5fcc5850b12 0x17cc4254bfb859a 0x20ac5f981d097fb) (w 0x73a5ffc811063e 0x3dc0894c01830e 0x212a602c0a51807 0xfb45ec4c07871e)) (q (w 0x2f1c4154c09871e 0x44c08e8811063e 0x7440cf81410152 0xc7c4158c0117fe) (w 0x20ac602811d1022 0x2ffe08e8811063e 0x73a600c08104d9 0x6d40e74c0b83d2)))) (q (q (q (w 0xa445f88c0d83a2 0x2ffe5ff811d0536 0x240c42484030a01 0x124437184750ba6) (w 0x4543e084ad01b6 0x17bc207882b1096 0x2ac12d85a90be2 0x215c2d581510c36)) (q (w 0x20aa607c11d0b5a 0x303c408831f0be2 0x47442885ad10ae 0x211a607cbff09c6) (w 0x1dec42589b31812 0x46c06880ff0f82 0x2a40038113022a 0x5bc18f80271056))) (q (q (w 0x60408e8c119022 0x36c6044c1397fe 0x305e23a8848982b 0x240260cc11d15c2) (w 0x181428d83f305ee 0x1bb43a985d909ae 0x24ec240847d0e92 0x44c06884910dc2)) (q (w 0x1f043bd840f095a 0x186408a811b1832 0x2134422826f0c36 0x2fc40d180ab0fc6) (w 0x2ffc60981810522 0x146e08e8851181e 0x44c07e81671271 0x146c42580ab1742))))) (q (q (q (q (w 0x146e5ff811d1826 0x146c42c829f1821 0x146e08e8bff0302 0x2ffe07b80fb1271) (w 0x20440b5831f1056 0x32c0894c0f82d2 0x47428d8c0f1823 0x9b40ff82c6981f)) (q (w 0xbac58588110a7a 0xda45ff882b063e 0xe241ec83dd07be 0x1bb4324893b14c6) (w 0x34430d86190dee 0x274a163c8470226 0x304e4d68a6517fe 0x3f449c83690051))) (q (q (w 0x135c163884b01f2 0x211c0898c1307be 0xa625b861b0c32 0x3446048a351095) (w 0x46c3bd80290226 0x32c06681150f82 0xa6607851b023a 0x1f02066cafb06d9)) (q (w 0xd4c42442c7822a 0xa4429451b90a2 0x6040e54029823a 0x12ac59a4a35830e) (w 0x136c47484fe981f 0x1acc0ef813a9827 0xd3448286e29833 0x2124570846b0e76)))) (q (q (q (w 0x4543e084ab08ea 0x47442984db0226 0x5440b4816710a2 0x47414f88590156) (w 0x17ac42b884b181a 0xa4414d8bf10bd2 0x1cee08e802910b6 0x20aa606c44b0861)) (q (w 0x1cec408831f0bda 0xa608e802910b6 0x2ef239dc46b0861 0xb544074c1b8abe) (w 0xa418e8c110636 0x2eec23a8816983b 0xa9441381d1004e 0xc6c4078bad01f6))) (q (q (w 0x3074014831d1822 0xbd42f68828983f 0x135c37b86a9065a 0x2e6c41181e107f6) (w 0x307460f8a35171a 0x1ef408d87770956 0x203c07f80e91032 0xc6c137861b0c32)) (q (w 0x30766088029063a 0x307e1f683fb10f9 0x308625484ab0fb1 0x3074611c16703a1) (w 0x1efc6048832984b 0x309e41d882f0ef2 0x30a606880fb01fa 0x34407b80f9184d))))))))) (q (q (q (q (q (q (q (q (w 0x1f84604896a984f 0x4c37c87e90dd6 0x4e0688c29184e 0xfec2558b350af1) (w 0x1de43df88330a26 0x3e4420883d1072 0x186c30c80f701ca 0x303c4194b358636)) (q (w 0x39c07e85790f7e 0x1de43f0851307f6 0x1864420883d1072 0x303e59a831b0c36) (w 0x303c613c0fb13a9 0x7a40f38169166a 0x30940e681d103a6 0x307414f8c110052))) (q (q (w 0x30966118968966b 0x2b840418be501f6 0x30a6055829b0522 0x30ae07b88370021) (w 0x30b600584751171 0x3ec61487ed12d2 0xc6c59a8c2b17ca 0xa7c1488c110052)) (q (w 0x2cd660e80ab0536 0x30ac3f68c2d0269 0x2102614c0430636 0xa7c615c83108ea) (w 0x66c014831b183a 0xa7c14880291852 0x304459a8c1d0536 0xa6e0138bba8053)))) (q (q (q (w 0x3dc167813504da 0x402614c0ab0086 0x88408a8ae10852 0x2fd6148800917ea) (w 0x2fd44b4808315c1 0x2cd402180291852 0xa66088c1d0156 0x1c9e05e872712d1)) (q (w 0x2fc2078c38f01e1 0x12140f388590526 0xdbc1bf812700ca 0xa43cf846b0042) (w 0x604393803d01ce 0x2f9259ac0bd02d2 0x19442081e70526 0xa43ce8127090a))) (q (q (w 0x11ac010836f06fe 0xf4073800d0052 0xc6c05e81690302 0x732010c727166a) (w 0xa40108a65170e 0x8639380e70086 0xf63eb84850f29 0x2cd645184850f4d)) (q (w 0xcc45c3c0430399 0x11a2010c7270042 0x840e84bf5817a 0x14d2010c7270086) (w 0x2b1434b472793b2 0x3046270850a958b 0x140a010c0211239 0x6040e7474b8e96))))) (q (q (q (q (w 0xc6c5f84c1d830e 0x1c3a14c2997ca 0x2042010c021185b 0x30be48a882b063e) (w 0x30bc618c331039d 0xc7c5c64c338042 0x12ac3df4be597ca 0x2e3418f8836986b)) (q (w 0x7940e64c378022 0xa9c18f8b8d1873 0x30ee0108c2f0546 0x28ac089849d0201) (w 0x2052515c1350046 0x5bc5f48967182a 0x28ac00480b51782 0x46408f87bd0eee))) (q (q (w 0x2e3461d819d1042 0x30bc15182a7063e 0x4a60acc330042 0x2d40b7811312ce) (w 0x6745154c3b8012 0x47c61d8be5039a 0x30cc08c82a70546 0x30540108c2f0662)) (q (w 0x305619881cc9457 0x28ac619c485104d 0x8418f80290f36 0x30f624288409877) (w 0xa461d879d1456 0xf361c783cc9457 0xab411b823f05ad 0x30ee51a81cd0662)))) (q (q (q (w 0x74461fc02708d5 0x310e05a81129883 0x2ec0894c4581ee 0x311c6218134988f) (w 0x25a2624ca2b033e 0xc745d64c4b817a 0x313607b89691272 0x3122627c16704d9)) (q (w 0x30ea624ca2b05aa 0x313261dc0fb123a 0x8fc16b81111882 0x30ec51a82ad046e) (w 0x28d60148a2b1892 0x30ec51a80bd1849 0x30540148a2b1892 0x28d65158c451892))) (q (q (w 0x229260ac2d104d9 0x309661087c9096e 0x232a50bca1710fd 0x1f45f64c3b8b5a) (w 0x136c40f4c4185ae 0x312610b82d6988b 0x31365f8831d1719 0x31463de831d0f81)) (q (w 0x13c41a184f31529 0x206418e884a98a7 0x216c18e882898ab 0x1ddc18e877a98af) (w 0x316e0b581ce98b3 0x73a608c5f11821 0xd0454e4c5d8046 0x201254ec5e10b9a)))))) (q (q (q (q (q (w 0x6ac0bc822d075a 0x15d430186010ae6 0xd1420548058c42 0x317e0e382648817) (w 0xcca630c5130ae9 0x14140e54c638606 0x2d762988b5c98cb 0x171430a823f0bbd)) (q (w 0x31a61c7849298cf 0xdba204c4090695 0x31ae21a8ae50012 0x243e3108549121d) (w 0x2cea33dc67b0c75 0x18a446d4c6d8532 0xc4c30a4c6f8c46 0xa641324c71897e))) (q (q (w 0x17b46148be718e7 0x29fa5f3c1370266 0x1da263ac63104f2 0x25d2482c4db120a) (w 0x11ec3ce4c77882a 0x24cc5d84c799082 0x17142bc88290e56 0x7944118b8d07f6)) (q (w 0x1ddc0e981eb03e6 0x183418b4bb1823e 0x205c51585e1048a 0xa6a63dc31f0572) (w 0x6dc0e6429b800e 0x2ec41998c7b18fb 0x28ac2f085e50a22 0x186408c8477102e)))) (q (q (q (w 0xae418d88110c36 0xe1429b4a2b863e 0x1e6c5158c329763 0xa642f2431f863e) (w 0x30ce0998a369457 0x31ee23a84770f69 0x88263fc4850f49 0x8f42d08c81810a)) (q (w 0xe145df85328b43 0x3e407e8132977f 0x1e7c23b88489907 0x2162643c31b190b) (w 0x16842f08c89890a 0x2f4010846904ce 0xc6c15c879f190e 0x4640804021863e))) (q (q (w 0x321e04181cd0086 0x322e63d8c7f1125 0x2041338c8d8532 0x73423480430202) (w 0x321e64381190222 0x12ac1fd8a871705 0x2a1e30d86190fae 0xd044d583d906dd)) (q (w 0x11a423585a7086a 0x31ec4788a8718fe 0x4044ce80451556 0x99c0b481670102) (w 0x7cc08c811104d6 0xae418f8c870662 0x322a543c05b0042 0x11a4040899d1556))))) (q (q (q (q (w 0x103c647c11104ce 0xc7c6438331150e 0x1e42543c0210572 0x99c2d084851556) (w 0x7c43b78111191e 0xae46438331150e 0x233a543c021063e 0x11dc4384c87871e)) (q (w 0x8f41324c8f8f46 0x11a42d082669923 0x228c44282991556 0x1e9c088848508ee) (w 0x8418f82b9150e 0x28d414c8892950f 0x3f44b4816704d6 0x121423b811101f2))) (q (q (w 0xa6463d87a49927 0x1e640b3826b146a 0x324c08880f901fa 0x2a1e010831f150e) (w 0x2a02396c72d0c05 0x13fa649c4650702 0x13fa399c7331206 0x136c3028abd957a)) (q (w 0x225444884b705d6 0x18643e3888d1116 0x325e23b87ae992b 0x11dc3ca89e90f6d) (w 0x326623b87b293d3 0x27a43d68c130ea5 0x325c64c861908ee 0x16ac2f585ef192a)))) (q (q (q (w 0x322c51585111556 0x4640a88169063e 0x8418f8a87123a 0x994059899c93d3) (w 0x322c55589e904d6 0x8415c8a87123a 0x24746458299063e 0x26765438021063e)) (q (w 0xc5a4f4ca351919 0xcca51cc32f1472 0x8842dd8a3917be 0xcca51cc261047a) (w 0x2f7e4ae81e51402 0x25c4609ca0117c5 0x32364d18a9d03e6 0x1e9c3d6835318ed))) (q (q (w 0x326430d8477191e 0x307c5ec4c95984a 0x22143e387811482 0xf6c0248389192a) (w 0xcfc593813300a6 0x25c41998a9b038e 0x2646468149048a 0x2e45158aeb02ba)) (q (w 0x28e4132816917be 0x2cc15c81191346 0x322c555811f0226 0xc7c4f48a87123a) (w 0x2f9a4cec021133a 0x183419981e5001e 0x5744ce85c51346 0x2cc05c8a3904ca))))))) (q (q (q (q (q (q (w 0x268c08c82b90226 0x27a448e8c8b1556 0x8618f8021150e 0xc7e0f2830f0665) (w 0x216423a8aef1091 0xac1c383830bca 0x2ac135815d02ce 0x178460b88588707)) (q (w 0x265c227845315c2 0x46c08a8383019e 0xa461780ab04ce 0x8418d82b9023a) (w 0x2e0416582648043 0x265e0c281ce8707 0x2d44ea499d8312 0x3ec07b896893d3))) (q (q (w 0xf6a51cc0bd123a 0x2392543caeb177e 0x2fe2577c33f0746 0xe042f24bdf8a62) (w 0x2cc4d24be788ca 0x300c4b68132934b 0x305e2f28c8a9807 0x323607d80f70265)) (q (w 0x325627b84f30bb9 0x326e40b831d1091 0x327641183eb1029 0x1f72028c04100a1) (w 0x15fa64fc0a50152 0x104027457f8382 0x159e27a8566809f 0x282254dc4f31535)))) (q (q (q (w 0x11d463f4a09817a 0x327e0558c9e9943 0x2882591c6251645 0x443ba4a218c42) (w 0x2f462008bd08eeb 0x286a34bc61f0d2d 0x52c60d4a1b8c42 0x328e05f8c4e9837)) (q (w 0x11e25f2cc3717c9 0xd0c58e4479899a 0x2ce630f8b38963b 0x28ba5c5c31b1715) (w 0x18b45994a2f923a 0x30de31883269667 0x107a538c62314e1 0xd245a1441f8672))) (q (q (w 0x5b6004816c9687 0x2b3a5a9c4ef16a5 0x1c4ef4acf8c5a 0x65e096819693bf) (w 0x2f7a638c14b18e1 0x133452f4bdf8286 0x2a4e3108a9294bf 0x26da260c6270981)) (q (w 0x13b438e49b78c4a 0x25d626589748e3b 0x1472247c4c5091d 0xc6c56d451d89d6) (w 0x253e18e894e95b7 0x146218dc31b1421 0xc7463a451989d6 0x2b062678ac09423))))) (q (q (q (q (w 0x19a3b6c61f0ed9 0x18b453440678042 0x13262648b3294d3 0x2ef2571c62715c5) (w 0x13343fe4b338296 0x2c2e3118b0a8ffb 0x2b6a3a7c4cf0e9d 0x189418d4bbd8c4a)) (q (w 0x132e2658c768637 0xe5a543ca03150d 0x18c452943978c4e 0x19e06d806694a7) (w 0x2faa2b2c1bb0ac9 0x59c5864beb906e 0x2f865f081c898eb 0x209a63bc16b13a5))) (q (q (w 0x6c44804ca58d2e 0x32a626d84fe994f 0xcca557c007155d 0x141c5d74cab856a) (w 0x562657c027195b 0xc2c1994cb1803a 0x32d65f18cb3851e 0x32de44183ed0f25)) (q (w 0x32e602381bb0341 0x128265dc3d9039a 0xa3c1994cbd881e 0x2f8a660cbe3197f) (w 0x26f2661c295051e 0xfb43bd4cc5867e 0x293e0598a4e998f 0x44a664c151039d)))) (q (q (q (w 0x2040894ccb9906 0x290c1ee4ccd84ce 0x2142344a4387b2 0x333e51a826712d2) (w 0x334627984f50b09 0x231a669c5a509c1 0x11aa66ac88306a6 0x5744cd436f86de)) (q (w 0x331429a4cd782d2 0x33660b481ce998b 0x9b266dc0e50225 0xdc210ec0b3043a) (w 0x18d266ec9b315de 0x2bec29b4cdf808e 0x2cc09a45378a16 0x231c28988da99c3))) (q (q (w 0x33962f788a299c7 0x14820acc66f02b1 0x17a45c045218dd2 0x33a629285de99cf) (w 0x28de51b81670265 0x33ae05980b913a9 0x235a676c5bf0bc1 0x2752677c8c30a26)) (q (w 0x2f740078cf18022 0x1a72679c1e503d6 0x7945ee800f0022 0x2e41314cf583d6) (w 0x4437a4cf782ce 0x33e645c800b001e 0x61c0f2828f0532 0x336066850e99f7)))))) (q (q (q (q (q (w 0x333651b8ceb1999 0x99c23485a10bc1 0x2cc0894cfd817a 0x34061c7849499ff) (w 0x340e44885ad1129 0x142c066858107b1 0x341e1c785449a0b 0x99a2e0c5c10b51)) (q (w 0x12a442d4d09946a 0x343616c89709a17 0x343e0e784e507b5 0x344617f82fd17c5) (w 0x99a506c1fb1419 0x10542ca4d138162 0x136c55e86029a2b 0x22f255ec6190a92))) (q (q (w 0x345e45c88b50b5a 0x1bd407a85ad17b5 0x345c005800f0022 0x3c00881389a2f) (w 0x14da68cc4f10016 0x8443ba4d1b82d2 0x347e00881329a3b 0x79459d4d21801e)) (q (w 0x348e22685cc9677 0x349646a85ad11a1 0x349e3eb84ad1145 0x15d2694c15d1a21) (w 0x136c28985971372 0x69c33949b98c32 0x34ae096803b034f 0x92234cc6650d31)))) (q (q (q (w 0xf72696c44f089a 0x16b441349f793ee 0xa9c0f583329a5f 0x34ce28985d89a63) (w 0x2d2a69ac1a5032d 0x288230dc61b0c32 0x2882392ca1b0e4a 0x84416b4b4b9352)) (q (w 0x34741334d37860a 0x1ada69cc02302c6 0x18644e34d3b969e 0x34f62e185e0938f) (w 0x34fe10d82110b99 0x86416b807b04cd 0x16b42898abc9a83 0x5663308158957b))) (q (q (w 0x2b026a1c1890a6d 0x33145fc4d45882a 0x351e05b8266998b 0x34726a4c16904c9) (w 0x352e133826b02ca 0x1d5630f87550d2d 0x3536153852d0bc9 0x27726a7c2a70bbd)) (q (w 0x11c6824d51817a 0x5a44c181cf13a6 0x94a682c4e102da 0x1cb42cb4d538412) (w 0x353c1518d188e5b 0xa7468c4d4f8bbe 0x113453d4d558526 0x2b922e6c5cd14f7))))) (q (q (q (q (w 0x24dc34b4a7b94f6 0x2c37c49378652 0x355e4568011001e 0x3566008800b0269) (w 0x44007800b0fd1 0x136c6a24d5b90ee 0x4cc09a8b909a8b 0x35761978cd09723)) (q (w 0x25c4187830b0016 0x2e446ae800e9abf 0x357c4b8830f0616 0x357c6ae80109abf) (w 0x35764b8830b061e 0x14c42ef86130db9 0x148a309cd5d12e2 0x18442c24acd959a))) (q (q (w 0x357e26d889a9abb 0x3c008800b1721 0xa9c15184f50abe 0x33445f14b918c26) (w 0x184c15382a303e6 0x358e0b781ce9ac3 0x4040894d658012 0x358c0038c5d18e2)) (q (w 0x17b42f58d6515e6 0xa642c285db0a4a 0x35840fb8613054e 0x7cc2c241019722) (w 0x2e4631488f88c27 0x1eca6b0c4850f39 0x844a54d65890a 0x1e6c01089111297)))) (q (q (q (w 0x18a4242879d0f66 0xd341e688809223 0x5ba6b3c509167a 0x1a1c3648d670536) (w 0x210446688271296 0x322c48888d71146 0x544103826f09c2 0x1c0d081cc9223)) (q (w 0x2f8c15089109acf 0x13d46618c1d039e 0x157c198858907be 0x17ac2f681010c26) (w 0x2c34e46138bd2 0x2446454800f0022 0x184e3098d5d0665 0x184a5edc01117b5))) (q (q (w 0x18843b4461383e6 0x8453b4cc38042 0x29142e2897c94ef 0x114620a84509abb) (w 0x214a6b4c5b30275 0x29fa6b5c8cf0e42 0x269451b4a7f84f6 0x28ca6b7c9991adb)) (q (w 0xfbc4904a338292 0x24fc2494d718c42 0x57e0af81ce927f 0x135a6b9c68b123d) (w 0x4ec49986b307e6 0x26dc30282850eba 0x1aca6bac48108fa 0xbbc4c24d77895e)))))))) (q (q (q (q (q (q (q (w 0x15d41f88ca6930b 0xfc45804ca78af2 0x35e65a787409603 0x176423e82330b6e) (w 0x7b43f64d7b864e 0x12bc35b4d7d83ce 0x35e42da4d7f8966 0x12cc6bb4d818462)) (q (w 0x360e2c68b809aef 0x350a54bc16b152d 0x56a6a1c92b02d2 0x11f46534d858036) (w 0x142c4ce8536994f 0x9fc13a86409b0f 0x3626037841e84ff 0x13fa106c67b0419))) (q (q (w 0x19ee2898a891962 0x32c615d856d0a81 0x135a6c5c9ff0a81 0x12dc3e34d8d8952) (w 0xb641808a1b1b1f 0x23dc3a98afe8603 0x2e1257fc8f71382 0xe741ec4b85873a)) (q (w 0x2d8e0148b629b23 0x2fe26c9c0f71259 0x330a6cac9290376 0x18726cbc5491b16) (w 0x7a43f64b7396e6 0x146427f4d9983de 0x367604c8b469b37 0x1c6cfc0271365)))) (q (q (q (w 0x2f526d0c1d11746 0x74c0e64bd583c2 0xc6c5de81911b47 0x369e10388f69b4b) (w 0x2b543024da98042 0xc9c13789550952 0x1a7c3a988490c4a 0xb8431280211b52)) (q (w 0x36ae2f788851092 0xc9c6d6cda70d3d 0x181c29e84929b5f 0x36ae6d588308a7b) (w 0x21246d2c2071b49 0x36ac40b88910412 0x5440e54dab9062 0xfec25b88f89b63))) (q (q (w 0x26a46614db3840e 0x36de15185e09b6b 0x4643e34db98b7e 0x18841fd8d8c9b77) (w 0x36ce3108db29b1b 0x7c43c080211b76 0x20c46d581f3111e 0x21c465d85869b77)) (q (w 0x36cc1ef83ed111e 0x1f1c31184b711f2 0x47c08c82070f02 0x36ac6dd88310042) (w 0x8e411b89709977 0x36ce01088f69b57 0x2e0a6ddc3f11a75 0x10fc2dc4dbd8956))))) (q (q (q (q (w 0x3706336863a9b7f 0x22526e1c55f0fd9 0x81c30e4dc58bd2 0x371665d8dc49b8f) (w 0x74c6d6cdad0655 0x1e9413c86310042 0x1a2c664894a9b93 0x9e401082070c3a)) (q (w 0x1e946e48dc51122 0x21243188817022a 0x17ac5204dc99062 0x281e0108a069483) (w 0x824520ca4114ed 0x205c1038dc51122 0x1f1c16f8cbb112a 0x371642488311b92))) (q (q (w 0x37146e4c6311091 0x372e02389d29b8b 0x1a3e34f868f140d 0x1916472864507b1) (w 0x370a539ca730b0d 0x4746454dc3983a 0x36da6e7cdc51b9b 0x7943f68db78b8a)) (q (w 0x12ac47c4dd183d6 0x55c12c4dd38042 0x18fc5d9809d1116 0xb0406b80d30322) (w 0x1adc4488209140e 0x120c23f84b511fe 0x1d9c47c8691126a 0x1fac443885f14de)))) (q (q (q (w 0x1e943c083fb0042 0x1f1c08e82a7023e 0xc2c18783110fda 0x404447862d05b2) (w 0xb8c60c805e813b 0x120c23f84b5020e 0x23e452080c50ca2 0x221c42f8a6b0ed2)) (q (w 0x1f1c31680210fd6 0x824080888f07f6 0x1e940d185e91122 0x9bc15187810fda) (w 0x47c6988119023a 0x205c103809d0666 0x22546e28dcf1ba2 0x2a6202fc8311976))) (q (q (w 0x25ec2f2409d8b56 0x18743548b10818b 0x140c1bb852281a7 0x15242ba410789fe) (w 0x137e26f84fe85c7 0x279a328c55d0695 0x36fc2cd497b8b86 0x16bc2cb4a418b2e)) (q (w 0x2c4637d813b09ba 0x8444284a915fd 0x20c41708631040e 0x2bfe44a88930bde) (w 0x20c41708021136d 0x2ece08a8d8e936f 0x2bfc6818c8b136e 0x35d24dbc893112a)))))) (q (q (q (q (q (w 0x46c49b878103aa 0x1fac443885f1766 0xb8431882070042 0x2bfc4488d031062) (w 0x26dc14582890f4a 0x161a49bc8951126 0xa743f649b783ea 0x1b6c2434aff8526)) (q (w 0x158458b44878cce 0x10222b0c5870b12 0x29ca203c561080e 0x1a9c53889330a8e) (w 0x9bc57f832703d2 0x18c4103805f0042 0x24dc418889505c2 0x7bc59887ec8813))) (q (q (w 0x25722b0c05f03d2 0x15840e781cd033a 0x12a42048ab3146e 0x225402f85ef110a) (w 0x1b41074409926e 0x83e01082c50582 0x1a844ad8a1b1119 0x7340ce87ec8ac3)) (q (w 0x2acc0e78a3702ba 0x2c8c13781d319da 0x18c40108561064e 0x1024447883105c2) (w 0x24dc2f788850952 0x34a204c89500be 0x1c2a069c631153e 0x13fc08383771aee)))) (q (q (q (w 0x24c22b0c4db120a 0x81c01081d31012 0x1c2e17086310db7 0xc9a538c831112a) (w 0x81c010826f1012 0x20c444a82e10c62 0x34c0bc856094e7 0x1a7c3a98703064e)) (q (w 0x5445de88f70ece 0x29c453981cf018a 0x221c42f8569111a 0xb8431882070042) (w 0x24dc2e88831112a 0x1f1a062c4091122 0x24aa069c781022e 0x81c56d45618a22))) (q (q (w 0x225441889378c62 0x222c26d8d9694e3 0x73c0e681690322 0x223c4468a7103a6) (w 0x81c02f8831018a 0x21242048891112a 0x178411e8a9c818b 0x29c626d859a8813)) (q (w 0x1fb2539c15d039d 0x322c1488d051836 0x2a7e02f8c1d0bd2 0x136c27f85d30b2d) (w 0x27740ff81511116 0x1c0c055826704d6 0x29bc3b38c8b0e5e 0x8444685e91122))))) (q (q (q (q (w 0x17c31882071062 0x3144248a9f1126 0x17ac4424a9f911e 0x1a9c49984d70956) (w 0x31c43e382df064e 0x161c57985db07be 0x2bfc6cc8dc30b0a 0x20c4010826f0526)) (q (w 0x366256dc05f0c62 0x13fa58bc88f16e2 0x1d9c3818bb39376 0x17a40a8889109b6) (w 0x2c5c66c81cf1116 0x223c54f8adb111a 0x81c02f88310042 0x2a7e06288490c62))) (q (q (w 0x1d1456dcd7b0655 0x24b258bc6310d3e 0x17a42704c19814e 0xb6c6e0867a9977) (w 0xc9c26d81dd03ae 0x1a7c58b87030656 0x222c28988f70ece 0x92c01087eb110e)) (q (w 0x20c4449863100be 0x24641fb8ca6962f 0x217c0e98ca78ec2 0x23dc39187eb110e) (w 0x83a682c6310042 0x19bc33d84db088a 0x221c0eb83230cc2 0xa2402f824b0fd6)))) (q (q (q (w 0x1c0c30e8649050a 0x20c401082070ece 0x1c8c6828ca70c62 0x144c47b8289050a) (w 0x221c42f888b162e 0x18c410380210fd6 0x187641888930bee 0x15a466c8cbb1a85)) (q (w 0x2124446861d00be 0x18f230eca9f018a 0xe4c27f84fd003a 0xaec2a085450ada) (w 0x4ec3a08a410416 0xc9c5c581dd169e 0x1c4439787030656 0x23dc53787670d3e))) (q (q (w 0x17ac448888509b6 0x221c42f888b0bd2 0x17dc31880210fd6 0x9bc44688310ba2) (w 0x2bfc0d1829f0f4a 0x15842bc439380be 0x1a941fd84e11352 0x35f419587810bd2)) (q (w 0x18c4418802103a6 0xe4c0b481cf00be 0xe4e02f826f0526 0x17c5c081511765) (w 0x8444587670e06 0x224426d8b711062 0x1586103888b0bd2 0x7f45e280630e51))))))) (q (q (q (q (q (q (w 0x143c0a4802506da 0x13845c08a9115f6 0x277466c826511fe 0x22341c9856102d2) (w 0x17c54f85690c3a 0x3144248631040e 0xe4e0c68a8e818b 0x15862ec84430b6d)) (q (w 0x29021d5c3ab0ab5 0x8fc13245b78e82 0x1444554461d8472 0x19ee0ae8b808cdf) (w 0x2a3e46d84a91145 0x43a548c1e911a1 0xfb444041b98372 0x118254fc4d708ea))) (q (q (w 0x332257fc3350672 0x14c42c44b1783a6 0x329e0ed832a9767 0x1a6417d4cbb84ee) (w 0x1a6601f810e85f7 0x1f12682c4a90c09 0x6f44944d4385ea 0x11d43c84d758386)) (q (w 0x11d43eb4a9f953e 0x12dc23a88da9af7 0x208a54fca9f1af6 0xaa6bdc81f0a4a) (w 0xfac3c64d7d870e 0x1e7a3bfcc1f0efe 0x12a455c4c1f88ee 0x66c0f381cc9573)))) (q (q (q (w 0x275c0d6879a9b1f 0x275c50e879e835b 0x35660078d58943b 0xe825edc8b517b5) (w 0x291c53643a1808e 0x114c04b4dbf8992 0x2db4264407580ea 0x12a43c1409787d6)) (q (w 0xbd446a4b6d8f26 0x12c435b4dc38fa6 0xa244c244b1896a 0x21cc06d87c49b8b) (w 0x37460b28b809b9f 0x155a6eac5250bc9 0x155e3008605075e 0x23e436f83a70925))) (q (q (w 0x35fa6ebc4a714de 0x8546894dd9930a 0xdec5a94ddb8522 0x34fe69f85e09bbb) (w 0x19326efc20914ed 0x195c07046378c6e 0x193603786398c72 0x195e3e2838f0fa1)) (q (w 0x140a676c2a519d9 0x152443e4de186a6 0x9ec4404de390f6 0x9ec67c4de5902a) (w 0x9c43204de7971a 0x2c00886ea9bd3 0x4435c4deb801e 0x166a6f6c00f0016))))) (q (q (q (q (w 0x2a8a6f7c209082a 0x21a44804aa38c62 0x2fe26f8c7ff115e 0x22726f9c5850386) (w 0x18f26fac8cf0952 0x29b26fbc0dd01be 0xa32596c34d165a 0x16fc2ef428d8d1a)) (q (w 0x104e20986ac8d1b 0x18642cd89b10591 0x2a4e2a48a929363 0x35626fcc4ab0f81) (w 0x4044664dfb836a 0x23326fec8cf1192 0x37fe45f88c91a66 0x20e441e8d331081))) (q (q (w 0x18b431188d49c03 0x38163a98a1a9c07 0x1fc20fbc1f70665 0x381e008800f0016) (w 0x23026f6c8b11bd9 0x12144404e0986a6 0x22647034e0b8f46 0x3836242876e9c0f)) (q (w 0x135c70583ed0f22 0x38461498b709c1f 0x384e3db848511b5 0x1f5a70acc3d0f39) (w 0x12dc4414e17896e 0x12dc3e94e198f8a 0x12a47094e1b91aa 0x11dc44a4e1d9c1e)))) (q (q (q (w 0x385c46d4e1f8f6e 0x382c1f588f09c2f 0x11dc3d64e2189ae 0x389630e8b809c47) (w 0x389e4418de30c0d 0x22544498d030c09 0x38ae26887749c53 0x1282716ce1d1669)) (q (w 0xfb43c74e2f81e6 0x2e143294e3190fe 0x242c5d88aa515ce 0x13e41b28951167a) (w 0x5146e846538a6e 0x7de18781f695cf 0x2e16007800b1a3d 0x20ca68fc23d0441))) (q (q (w 0x14a45fc4dd1986a 0x38d60a181fb1c67 0x2c468985a708d1 0x268c54e8b809c6f) (w 0x23246928bce9c73 0x152461d4e3b91a2 0x22fc2d68b609877 0x2d8646088c71186)) (q (w 0x1d5a71ec3fb1441 0x6242854e3f8a92 0x1f346f5416582ca 0x390622780ce9bd7) (w 0x390e3d88477111d 0x39163b883fb0fa5 0x1dfa723ca1b113d 0x2232724c3df07b6)))))) (q (q (q (q (q (w 0x11dc4184e4b992e 0x11dc3e34e4d8f3a 0x8470a4e4f8f2a 0x1d612380749ca3) (w 0x3422729c5e916c9 0x841614d09817a 0xb1601082c48587 0xb02164c0210591)) (q (w 0x843a842c18042 0x33d64548cf48ea3 0xf321e8c4cf07a1 0x18bc5ea43cd899a) (w 0x18be2628dbc899f 0x27ba580c6211601 0x189c63049ef8c46 0x31862628d8c97ab))) (q (q (w 0x266a65dc31d1975 0xd0c593499b99a2 0x2c9e05e8cce8687 0x19ca290c4eb0a41) (w 0x4b40d34673825a 0x24fe010893e834f 0x29e2486ccd11219 0xc7453f4a798042)) (q (w 0x251e097894694ff 0x2ae2203c14b080d 0x845b94ab98c46 0x4e010801296e7) (w 0x358a54ec9a31539 0x268c2044ccf8286 0x131e2638a9e8813 0x341254fc0211aa5)))) (q (q (q (w 0x13346344d058c46 0x25e3168096899b 0x248253fc62b14fd 0x7e420349218c42) (w 0x101e2628ab883f3 0x27ba205c3410815 0x203468b8deb0a92 0x3382262cd571bda)) (q (w 0x38ec46049ef8172 0x15243c54ab991a6 0x31a62bc857507f6 0x28e605e8c3f1471) (w 0x11a2670c1bb1ab1 0x2b0a640c2671902 0x20c2561c6df0e5e 0x36c3ec4c7998f2))) (q (q (w 0x20cc25687be9aa7 0xbfc17e8cf89b1b 0x37ae2a48bd49b7b 0x33271dcaff10bd) (w 0x2c00780110266 0x1f3c06d889a9cab 0xe0e0ae83829caf 0x136c0a88b6f0e59)) (q (w 0x1cb655e85ad0a92 0x4da55ec119062d 0x66c0e641378432 0x8423a883096df) (w 0x16002867c9063 0x73233ec8050bb1 0x7cc0e74e598376 0x33144cd4e5b82d2))))) (q (q (q (q (w 0x5a42d28264998b 0x8441888409cbb 0x398623a88949cbf 0x2fe4731c9971989) (w 0x2aa655482649ccb 0x399e39181ff11d2 0x39a627f801d06b1 0x2f451a8a3904d5)) (q (w 0x8440ae84c49473 0x39ae59d826704d6 0xa541988b6f0989 0x2f408c8e6b051e) (w 0x373451c88f70ea6 0x355c6f58dec898b 0x7940f581d319ea 0x13162f884c49bd7))) (q (q (w 0x25846f68db51bd5 0x25860f281eb17d6 0x15244dc8e6717a9 0x20e42d684db0a26) (w 0x210c41f883d1076 0x144c63449b98042 0x31a647b872311d6 0x233c4638ce31951)) (q (w 0x2c340a88c6911b2 0x7fc1098ab9017a 0x25840f881d31b9a 0x1d9c3818a6f0e5e) (w 0x2f41334c69898a 0x74c4dc8c691b6b 0xe524dcc4c51b9a 0x198c2fa86bf0912)))) (q (q (q (w 0xfd40c981950a2e 0x1c8c4ff85750a7e 0x24846b882251b2e 0x36cc0108cc30a92) (w 0x233467c879109b6 0x236c46988c51082 0x26e446b8807116e 0x74c0f581f103ca)) (q (w 0x1cb441c4395898a 0x8441f883d1076 0x214236850087eb 0x2e04110815104c2) (w 0x144c6da82398472 0xb641fa87670e06 0x10f40a88d9a88db 0x7fc1028b2904ca))) (q (q (w 0x180c2a7855109b6 0x232455c883d0eaa 0x23443ff88691a4a 0x1cbc3818b6108da) (w 0x23dc53787670ea6 0x2aa2102c2d907ea 0x843b387030472 0x231c671884309b6)) (q (w 0x8e646c88d5119e 0x13fc28b85151201 0x1ac40c98e2502a2 0x181c2a085b30b62) (w 0x1d4c48189ff0c06 0x36cc661854909b6 0x234c4628841119a 0x235c403886d116e)))))))))) (q (q (q (q (q (w 0xccc16c8239040a 0xe52102cdcd098a 0x2582102c205023a 0x33ec102828f098a) (w 0xec3394239840a 0x14fc2a08bd502e6 0x23a438789a909fe 0x271c3a2874d0452)) (q (w 0x136c3a381a31c02 0x2fac2d685130a92 0x20f441a883b1072 0xee0108843107e) (w 0x1d142ec85ad1ac9 0xd34556439591ee 0x236446784db1512 0xa5c6e68513072a))) (q (q (w 0xa5401d87670e06 0x81413784c5051e 0x81414b88eb11e2 0x111c2d989008077) (w 0xbac1d886030d62 0x1b342d98070872b 0x1ac46bb89630276 0x31841fd847f11f2)) (q (w 0xe543eb81230f22 0x21b440385170a2a 0x68c26d8549116e 0x27fc6d987530dda) (w 0x84537872f1986 0xe546d884fe872b 0x240c4ff85410322 0x33e4661854909b6)))) (q (q (q (w 0x23143da8841119a 0xec46b88db11a6 0xa3c14b82950472 0x13146e68457040a) (w 0x8160108d608077 0x8e630385ef1b19 0x3422102c4c50409 0xfec3234395842a)) (q (w 0x8e43bc875d096e 0x48409282d90f7e 0x8146ed89610666 0x84421883b0a92) (w 0x81601d84c51b9a 0x46416c8c251435 0x2f540e983330bde 0x8546da42398a92))) (q (q (w 0x11b608e8e1287eb 0x153e242811d0f5d 0x153a2d8c4850f5d 0x1c8c3a9846d0472) (w 0x81601d820511ee 0x226a11cc3f519e9 0xb6450d85ef0952 0x23dc3a982390666)) (q (w 0x231c41c88bf0042 0xec2628dcd040a 0x373471b88f0840b 0x3852102c03b040a) (w 0x8e62628205052e 0x46461283b10079 0x23dc3a985ef0a92 0xa5c01d82390042))))) (q (q (w 0x81414b85b1040a 0x23c410282971c26 0x349a102c205052e 0x8e63eb83b10bde) (w 0x1e4446d8c6119c9 0x1bb43a982390246 0x1524420802111ee 0x81446d88d3119a)) (w 0x1dc4c50076 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,7600761205132020990015),(16,516155),(20,12416393279),(26,6775141880085588885621298107613254),(29,623996742056120854968024432734),(30,136349912072220),(39,111611974123661),(40,918845935957803149),(47,117660227911766),(51,58654781710055101314142523415201071133),(56,916177787583101432530488442964),(58,134700644655253),(67,85837127803408787347546131),(68,3166841946425881866471200815241582892791603226),(75,508963938672173104),(78,136905372786805),(98,117660630597718),(99,819741454247182390),(102,8523413693231168536710),(105,117653515763728),(118,707150362641645626),(120,2596457946922180315549132560752669),(122,1134987379708313724),(128,139104932995265),(131,891425031574052344718489354278),(148,80273610948643),(153,91819019944070),(154,94018043199622),(155,842273747645841542),(156,124804368777350),(157,14905419600110310195234),(158,92918531571846),(159,95117554827398),(160,99515601338502),(167,194621209362531),(172,247604330274300416515931127814),(173,1324114368224616454),(175,11812544647),(178,1040455771018895529),(182,1089998115900416135),(183,1035927981128999046),(187,7302553858654636807934968194465862),(197,1121528813870252208),(203,19949416044135956002979846),(204,262473513392650549699564290058),(208,102266125508746),(211,30225396254380090508771338),(214,1116992773347090489),(220,66497856833793073716871316),(241,277328793864097631546246447120),(251,1139543209829400749),(252,1121528812594897041),(256,11585118260682304167978),(259,95),(262,2028384577732141402395546015252498),(263,52174511276858908223245567086349860904),(270,133602945056915),(271,1089971177462849682),(272,1089973376486105234),(273,1089973376620322962),(279,136351656894518),(285,981902926401323098),(308,824250001340702771),(319,123617129618052973334986786),(326,2434136759790973803798492227059736),(333,14429773959),(344,1116998273120780440),(346,1116994424628682904),(352,1414163272303001642),(353,1414163272303001626),(354,1414163272302936090),(355,105563384447004),(356,1414162721943142426),(369,111225898334040836727963696),(370,100615380688935),(381,2515266397298923014271456770277404),(384,7707845546062093411765189583134806),(397,4612109392530448465962),(399,139101174431917),(414,14794739153262386675778),(417,1135044011537080521),(428,247614002861602096447494873094),(429,12027736550504451858438),(430,1040455773166624934),(431,8523422699330979070151),(432,132505044328583),(439,8486470661089399062662),(449,8929075413172348158121),(457,1040455771153162409),(458,1094492919233421375),(459,4103505916690493054526937070523963172245274690),(464,130305953980587),(469,13429788193594314154028),(472,114852675792881974466011165),(476,121510666264714),(486,12322906976431257542726),(488,12322888959833724805134),(511,1026937277300465809),(513,14429634631),(515,563013731203137596),(516,623997044361407791257462661287),(517,117112015798416),(521,156546505898354161178027518096747805097990),(526,12470404365078758055954),(527,282280555275775397087943393298),(533,120410952876179),(534,133605092409491),(546,1441835),(552,111829918476942290041921591),(554,9003002017000365203609),(568,14942407690241069121602),(572,100949254004974105169363023),(579,297135835747199956538173702168),(583,38689020838450347584864282),(600,15052993575241854238749),(604,2515266406971510306941989988876316),(606,1026942225773822109),(607,1139536064882999453),(608,113652604392412726822567977),(611,871585959134056323021737558103),(612,193521630543951),(613,34760011924705551143452694),(614,12765628834750780792858),(615,13577312602188029632529),(616,15369437304),(622,194620672491619),(623,108211921663782136115421222),(624,1982691),(625,1884387),(626,136355079839911),(646,1044962121573064870),(652,2454431560583041301546289728946210),(653,8486466149785069477952),(654,2535600816102142132265419658395682),(656,297137347494716228791800496162),(657,13282196226605859799080),(659,1085494518957547718),(665,1080992019110232232),(666,1117020816129196200),(667,9150666051479267508390),(670,517286689427102108695301729244003095109658),(683,4237315833064222388369022851401518292576829506),(684,1080983767806247005),(685,13429788193594314162220),(688,7627107077052457967525339045756980),(689,138554573168812),(690,131957301805227),(691,138554371711148),(703,15906513073),(720,134704335896755),(728,10201538666),(730,13724918087124272185396),(731,1010270902270517682980094640178),(732,13724936103172250435636),(736,8966135550450710519986),(740,1135043461982863572),(741,1117027414004367540),(742,9298262528113656627335),(743,1135043461982617785),(777,139104396050625),(779,108208048433037489554079782),(781,1585329197415915537),(782,103916131229862),(791,1558295504352665629),(793,14351864145614343323654),(794,1035945575932575878),(795,9998432544218889142278),(796,163425615864559321056148537350),(797,14315123789751604543522),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,15532437764030356406310),(802,1080985420496978064),(804,3547451),(805,2596457946921700691196017059119164),(806,205517995937372217347250667526),(807,3350799),(808,9335137999114659856584),(809,5030636817228700979763500968902807),(810,3186971),(811,927827291252809756),(812,3350811),(814,3514653),(815,3547421),(816,14499591230488700059682),(818,14794739135668052885538),(819,14499591248083033849922),(820,3187043),(821,118211392749703),(822,3186983),(823,1612416770911297634),(824,3350823),(825,30225285546889652440727562),(826,15503908999),(827,1089968424253653008),(828,118211460325511),(829,8929061902373466046633),(830,284384107951089109857426779120311886742292981197848610),(831,16617053857906804222975521130776256530),(832,14430101639),(834,132505110683753),(837,3547447),(838,1121529913448792245),(839,11843327642267988451354),(840,3416379),(843,14020088512500852293692),(844,66497856824778177679360139),(845,3350845),(846,1035908187906162790),(852,3547457),(853,3187015),(854,2028448957264014187361744988487686),(855,3252597),(856,1630361895557636173),(857,14942313105852063088706),(858,1089951383434608754),(859,15052993570294320398402),(860,1080944184179867760),(861,1878064824006098994),(862,3724368744495445259213762556098501381221564482),(865,3383631),(868,3481935),(869,3514703),(870,3187027),(871,3383639),(873,3449175),(875,3514711),(877,797207507151323195),(878,1085497268139204777),(879,3416411),(882,3514715),(884,13318999609771288756258),(885,702641815480746012),(889,13023977845517972111420),(890,1116972981198831736),(892,80273610948714),(895,16174817450),(897,3449191),(898,626472622171585122908373622984),(901,97315168198715),(903,3383659),(904,3416427),(906,264948790558054204299589271594),(910,2535581007851665260734022372622370),(912,11806479192865622130736),(914,37783101309053563100954672),(915,9150634525731381903510),(916,7896143326083057901707),(919,3416435),(920,35063092006408789468790858),(921,1670892643272114214),(925,8043735295270132564114),(929,102266863435911),(932,3449209),(933,108205944923204202298605606),(935,264950301641537240492568870991),(936,11585118278274758623261),(938,37783396492988639789695036),(939,38690238436163497690366014),(944,4722789856972907184176),(945,3383667),(946,316950432973831394361021521968),(947,230906032537662),(948,233105055793214),(949,235304079048766),(950,2535600817008984084450777093382206),(954,1026919683100868776),(959,131955220938833),(972,684627416971264024),(989,96718788228421268221132829),(1006,819735405792378934),(1008,837749804301860922),(1010,968379483135492160),(1012,927821796849270862),(1014,963869287847886934),(1016,981864992377716826),(1018,7822338331537795268742),(1020,190773858123838),(1022,38689574245281106435366974),(1024,1085489020191482032),(1026,4237642504136466491770432380115202040134049826),(1028,176480206962750),(1030,1135006073687965820),(1048,117660227412031),(1134,1504246261309063238),(1135,12322934004626561294410),(1136,196819561537603),(1137,196819561537571),(1138,13893189833),(1139,14430126151),(1140,3383655),(1141,136354878128230),(1142,1035911485300023401),(1143,4612109392530649776157),(1144,136355549216880),(1145,113813212446865),(1146,316949224343213728106862280752),(1147,227057741840446),(1148,576512435524599870),(1149,2892091),(1150,1080990364070625361),(1151,139104933011640),(1152,2028448957264014187371642338213922),(1153,3481959),(1154,316947410622438425180156444710),(1155,15200693644017212915768),(1156,100615380738099),(1157,74962256293719262832951494),(1158,72846340956976084891861126),(1159,37783101309060161110409278),(1160,1035926881885814886),(1161,8855139778499468304443),(1162,102266795728959),(1163,111225898316026436406157360),(1164,124523824041323385426788400),(1165,8043712770668483002454),(1166,14429905050),(1167,11437526296992653131814),(1168,37783101309054662612598832),(1169,101167351906343),(1170,118211393167510),(1171,316932297389292601654705995802),(1172,1121528814205984944),(1173,127558852821175),(1174,963850593868234838),(1175,9150454357005060964520),(1176,11806492703664571375664),(1177,3514721),(1178,3449143),(1179,68723839295536),(1180,864771402066083904),(1181,3383643),(1182,2892123),(1183,232760536037143348928926007322),(1184,105565599572026),(1185,119859653386330),(1186,1035933475129811008),(1187,2028404386284037923462673126735878),(1188,14698070163),(1189,11437499272096421175334),(1190,3383607),(1191,38688024552122086167093270),(1192,125908511481958),(1193,11812577419),(1194,9150548936445525671993),(1195,127005875388566),(1196,136353804632118),(1197,3416445),(1198,1121529910227468455),(1199,1135039612819472588),(1201,14315123807345938333762),(1202,66499000721096622287831191),(1203,127008023109782),(1204,824241204979908742),(1205,102814740168794),(1206,12550586507),(1207,16712007797),(1208,132504104698040),(1209,1585337443753320528),(1210,27808651550416138681237526),(1211,1135013220848730224),(1212,139104933011688),(1213,76473745672688417816322255),(1214,16644571265),(1215,136351656714294),(1216,2941271),(1217,15503646890),(1218,123617277192009961460531234),(1219,8929260079443331440723),(1220,1134992872366907451),(1221,8486340029205837258813),(1222,8929061886975671803965),(1223,12550717579),(1224,8929206021953145167936),(1225,864793938631483456),(1226,13208413754460270542886),(1227,15637807273),(1228,12550799499),(1229,9150670557827942449320),(1230,1908905),(1231,12953510057),(1232,16644964481),(1233,16711983288),(1234,102816686727315),(1235,842274297670213779),(1236,3481969),(1237,131955691233424),(1238,127007553347719),(1239,3449203),(1240,319423290368873197568212156442),(1241,119860660584586),(1242,9298244482376448442537),(1243,132506990542993),(1245,16711614569),(1246,138554371571884),(1247,1035939526940385414),(1248,15200693613227263098936),(1249,1135044011537268948),(1250,136905573728361),(1252,1085464827445575824),(1253,1121529914053157077),(1254,114363102060679),(1255,13651153631026661179442),(1256,102266461053066),(1257,12483608714),(1258,9799024774),(1259,1116976274834137143),(1260,128107534688406),(1261,76171218835662161023672476),(1262,127005942538390),(1263,968388282986971275),(1264,1121530463808790705),(1265,32342566145363964701524006),(1266,113643749973274493660758072),(1267,1085492868750647503),(1268,118207634555014),(1269,1261591),(1270,8043325401174595018807),(1271,100616790794378),(1272,1090003058870067217),(1273,96718788480624496822640688),(1274,119857035821084),(1275,113813010907271),(1276,981851245260513335),(1277,13651108582383788974135),(1278,1878064273109434418),(1279,3481963),(1280,1548461),(1281,1392809),(1282,12483608731),(1283,11585073225236054728730),(1284,100615448510550),(1285,8892272009662463967384),(1286,1085473625686335657),(1287,1121528813870399654),(1288,423374102792110105),(1289,963870386017198219),(1290,6775131975356348764950071230414920),(1291,9298248997517256466510),(1292,11437733460926311882774),(1293,14020088508102268911676),(1294,1116998270905163831),(1295,11208441991),(1296,13577366650333239574576),(1297,8855301946026721869968),(1298,127008023109834),(1299,1914089222441615402),(1300,7084252354570109820987),(1301,136904768495799),(1302,112163810402442),(1303,100615649837142),(1304,100616455241779),(1305,1116998273120706712),(1306,14429921343),(1307,101167351873674),(1308,118210050842687),(1309,14027112593),(1310,9187577558973267345608),(1311,9187559518182183141515),(1312,921139219441970303187357696050),(1313,8892366589103936454790),(1314,16913006721),(1315,3023201),(1316,1094477526070509718),(1317,133605361377430),(1318,16712106153),(1319,101167352160403),(1320,38689094629935189986885658),(1321,5050916748228279681007576045568060),(1322,562999986703908926),(1323,11806479192865823457309),(1324,7505387856700126030729720984199195),(1325,13356005721448725102666),(1326,2028466291749516060052333485178886),(1327,32342381650910976496230442),(1328,8523422681736376803474),(1329,1558314196654440474),(1330,114363102093451),(1331,287236849347507371761057022026),(1332,1657386792527913033),(1333,38689094494807957900247062),(1334,1657386792527921231),(1335,228707009282110),(1336,13651108587333000773682),(1337,12282364073),(1338,1121530463809020113),(1339,4722789854223926706202),(1340,4722789853673566847002),(1341,9039994587088701407367),(1342,136905573720217),(1343,544987236320862256),(1344,1035946125889749192),(1345,109413756493959),(1346,136904768413865),(1347,8597218683924583366790),(1348,13208413754460270772294),(1349,824256049930616982),(1350,136904701657257),(1351,1135043460169924701),(1352,1089968428213485680),(1353,37783212016547851070570576),(1354,8560329705974331457736),(1355,127008761307271),(1356,136905574195431),(1357,1080992019110232231),(1358,623997044361407791257462669479),(1359,11437499272096421175318),(1360,1049444828667314345),(1361,3468280653921995063325),(1362,127008023134415),(1363,1121528814205984976),(1365,136905573802167),(1367,981886983818403975),(1368,145657470096019569166547312004427082432546),(1369,133603012305043),(1370,1878060425422848074),(1371,968367938263400582),(1372,916151800548492188689950965810),(1373,100949106390483070995275783),(1374,9298028311794029068460),(1375,21270183513565901537836806884918157372),(1376,2170475350252355925755882562535503),(1377,69288605738238080202272175032671887442),(1378,2596457950851484368180362550378544),(1379,8486466158589753491590),(1380,69521278372141998269890760),(1381,1666466560019808338),(1382,2434166482744992868098160277864488),(1383,13577366650333239771215),(1384,75264524642109967228846280),(1385,14429634643),(1386,16711614581),(1387,16711065657),(1388,114857139918467956908458041),(1389,34348856770753160829398245299835047990856245510178),(1390,14430027859),(1391,14429085767),(1392,14430126233),(1393,114852565094406983399596124),(1394,1089990971021230278),(1395,8929264565456276480169),(1396,1085494518957662409),(1397,1049465171377447046),(1398,1121523315976626377),(1399,119860660609162),(1400,132506990485703),(1401,132506990485680),(1402,118210789040281),(1403,12322848430735546228806),(1404,67963555842068352477073370509482319890),(1405,127008761258150),(1406,127008022642823),(1407,1540282755446235158),(1408,1657393389933232205),(1409,1089990971021205705),(1410,136904768422005),(1411,136904767873081),(1412,1121502422705299632),(1413,4612172458869559615517),(1414,8929061901822569136274),(1415,16712106041),(1416,549957784193497929607120731413282958934050),(1417,11806749443478283337776),(1418,136905574121529),(1419,401447),(1420,1121523315976560841),(1421,76171514204273961842016477),(1422,1135044011537342665),(1423,136904768495769),(1424,96718788498638895332155448),(1425,1441220604597854256),(1426,1139547610493149365),(1427,968374534460719167),(1428,38689906390261073732845630),(1429,316947713149059253364725530686),(1430,111229698818183583326920775),(1431,842273746773524627),(1432,136905506611381),(1433,1117025214578606253),(1434,136354072821850),(1435,1035946125621264467),(1436,11806479223652350410805),(1437,106115422945453),(1438,1044962122311327951),(1439,13208765036330985783399),(1440,136903493353653),(1441,1139547611030405333),(1442,1103507267192979656),(1443,1228827),(1444,921139219441970303187357958226),(1445,15680295474736128458800),(1446,1089990971021189321),(1447,123616834470152191827386402),(1448,13208413748962376736809),(1449,297140974714950986839901093940),(1450,517250467903357363642553964616032482558018),(1451,133605092679827),(1452,1135039612819472587),(1453,9187564043225576104141),(1454,1121528812326559913),(1455,127008023118031),(1457,100617260572735),(1458,138554640031945),(1459,13355924648406880313355),(1460,1067478470241165512),(1461,88860217178770492046499846),(1462,1135026962529230864),(1463,12550799533),(1464,139104932528309),(1465,4722789854223926640666),(1466,1400676665629884486),(1467,1121528813870399686),(1468,136904768495785),(1469,13761568335255637671942),(1470,106115220611121),(1471,1121523863249158325),(1472,8929061902373466046630),(1473,104575551798932480008347677),(1474,1026919682631073959),(1475,11812429963),(1476,100065289355292),(1477,11806492703664504217625),(1478,819754099772031030),(1479,13651153631026661310546),(1480,544987238133006398),(1481,127006881423459),(1482,16174629009),(1483,132506789224614),(1484,1085495618804932817),(1485,16174653610),(1486,968373985577353270),(1487,10336018579),(1488,14698094739),(1489,126456052400262),(1490,13356056711),(1491,139099765039242),(1492,16174596241),(1493,127558852821161),(1494,842273196279382070),(1495,1049465169229701254),(1496,1117024664621293736),(1497,1121528812326486185),(1498,1085497266528559277),(1499,1634898480936575074),(1500,1103514961828012178),(1501,118210788909194),(1502,563001634830377008),(1503,1049465171041665192),(1504,14698602643),(1505,72543260848257297793810571),(1506,98416425255046),(1507,12550717595),(1508,1035930181091680390),(1509,109413957591175),(1510,986402129056063623),(1511,13651113095330943262770),(1512,1121528814205788361),(1513,7859137233648148988040),(1514,13577348635934797389872),(1515,7933032306231595057286),(1516,3357667750071486357530),(1517,1089970077414260850),(1518,1026926829993599111),(1519,1135044011469701289),(1520,851282595966926986),(1521,1026919682899542184),(1522,6863008549519725232191),(1523,1121514518809747640),(1524,981886985562701887),(1525,837768498281513018),(1526,56826413423925238221193362),(1527,102815814008966),(1528,864790096045736000),(1529,7084391996402309595200),(1530,14430126263),(1531,138554371612844),(1532,1135039612819210412),(1533,103916399624358),(1534,105565666361408),(1535,864793943195304000),(1536,824250001677009043),(1537,102815545606278),(1538,12550611091),(1539,8043645166094993940544),(1540,32342123337931752686698513),(1541,16174653606),(1542,995415378779332754),(1543,41210936217145907301946027787164311600),(1544,127558852501670),(1545,1026924630970335400),(1546,842273747109200022),(1547,127557711626392),(1548,64684283546847403920375894),(1549,1139547061341700269),(1550,1515689),(1551,105563317526592),(1552,138548934844507),(1553,12282314887),(1554,138553096110173),(1555,102814740267142),(1556,58035302341040122541260863),(1557,136353804664890),(1558,12483747975),(1559,105565600006207),(1560,12953526438),(1561,828762946549137542),(1562,837755298839748666),(1563,1441187619047702584),(1564,12953428138),(1565,8928787148157150437485),(1566,136351924568089),(1567,118208708395143),(1568,56826413423925238221193367),(1569,14429667475),(1570,8486321992267675230262),(1571,14429667463),(1572,6936818044362321772691),(1573,968374534997622918),(1574,7084369478404239851583),(1575,100617260548231),(1576,864791194482761756),(1577,127008962691278),(1578,981890284097585215),(1579,1135012671428460607),(1580,864791193677455376),(1581,15503589511),(1582,11812397191),(1583,828762948696940715),(1584,1585335795895197713),(1585,1139516821147680944),(1586,1049465722005487786),(1587,9335174027362191507637),(1589,599232500292500700848365093064),(1590,9187347846252058771629),(1591,16913465473),(1592,9335151509361906786461),(1593,1121502422369714342),(1594,8929061901821495361671),(1595,127006076387463),(1596,1117010367815548986),(1597,16644243543),(1598,12685017261),(1599,117657945710678),(1600,73147945024407458219982998),(1601,120407731691654),(1602,117660630319168),(1603,1134975281925840971),(1604,136352327270425),(1605,16644751512),(1606,102815545647238),(1607,117661569843278),(1608,1103483076057931942),(1609,1049465171444646094),(1610,2040037),(1611,10201415767),(1612,133051108442199),(1613,963875885588070463),(1614,1080977172481056822),(1615,84122774093878),(1616,14362542201),(1617,118209782366343),(1618,940909389972882971943957397558),(1619,96718788228421268019683345),(1620,13208386729564038815782),(1621,74960522106096258035064984),(1622,1049448126799470726),(1623,128106460790951),(1624,7342512083313423121744144143638577),(1625,1139516820879220912),(1626,76472970675218252064719016),(1627,1135020365459718225),(1628,130305752514731),(1629,11806492703664235683857),(1630,990912328102002771),(1631,869298094457921712),(1632,68915893008023661917339816),(1633,1909594969065898043),(1634,76171477306276163790143656),(1635,864770298728800320),(1636,1441831),(1637,120407731650694),(1638,12349530250),(1639,1035927981665919110),(1640,16175112368),(1641,1859763),(1642,9298194954321929101383),(1643,74962293209725405503029415),(1644,15503646896),(1645,10537320595),(1646,8486484176286797348998),(1647,8486466158037581258886),(1648,1067478468093370536),(1649,9298276032309361516649),(1651,9334890271995076182182),(1652,1121530463808970936),(1653,12282159242),(1654,136905506594969),(1655,9150675058121249792105),(1656,8412526040113757634694),(1657,125357279051953),(1659,101167352135815),(1660,1116991675178483832),(1662,1121514517198995639),(1663,12282183827),(1664,104576031423285595711594522),(1665,9298249001915302977622),(1666,1711436585662898236),(1667,13355924648408021327914),(1668,118209782366271),(1669,1135012665455501376),(1670,132504104665149),(1671,1117020814652858544),(1672,8412584596256037666984),(1673,968375087236792473),(1674,13651113095330339184727),(1675,76171477310752275358351477),(1676,124806650757288),(1677,9150666051479267631272),(1678,8412557571359201657000),(1679,1103514962096447634),(1680,8412526040113757872262),(1681,1135041812513841332),(1682,9298249016208954138736),(1684,68915893012529461037760679),(1685,30225912776728252397215784),(1686,7859263338288086687922),(1687,9150404784419448447030),(1688,136902151209129),(1689,113643749955257346237980728),(1690,19949416066653954139832326),(1691,6899906541816393212058),(1692,68915671629080378624761991),(1693,18777373889419200718953653516160606242),(1694,139104932765880),(1695,76171514069136283052466355),(1696,6936818046012461760659),(1697,7600761188634916823101),(1698,284758551638698843234070356047),(1699,968375087236792467),(1700,127005942538418),(1701,69823878640316744065187990),(1702,136904701386921),(1703,9187577554575019221164),(1704,127008022921399),(1705,9297861642867312123931),(1706,1121521114201645228),(1707,98967590600810),(1708,1026919682631098536),(1709,927840490828922958),(1710,134703060787329),(1711,8486484121854260568154),(1713,1035927981665878150),(1714,133051108499570),(1715,102266393952391),(1716,1000293334991506301463919132706),(1717,96723363592932890121797680),(1718,102816686727306),(1719,102816686727344),(1720,309519165923775795572653817873),(1721,15975425339125202829350),(1722,1121528813870096557),(1723,14942425704639981224002),(1724,112736502093620529255030818),(1725,9187527987483609186358),(1726,1049431081818857606),(1727,15053106169082238533698),(1728,19940793260981850140194676532354359330),(1729,6863017558368784269427),(1730,1324114368224616471),(1731,1117024664487215270),(1732,282280555275775397087943393307),(1733,1914089222441812010),(1734,8043618171438351753274),(1735,12550774929),(1736,120410483581067),(1737,7896048721899419648086),(1738,76171514199765414411894955),(1739,37783101309056862575353898),(1740,1085485170021507158),(1742,221207),(1743,981898529428553863),(1744,1035947774955667626),(1745,1392689),(1746,68723839295538),(1747,27717009470),(1748,27717009467),(1749,132504104640691),(1750,576496490592534576),(1751,576496490592567352),(1755,139104932602037),(1756,136905506693301),(1757,18777373889420711876228171802628988962),(1758,9150454359204419666040),(1759,508966138500841551),(1760,10884029392041627942946),(1761,9298239962829606625341),(1762,1012672735531866483567863734306),(1763,28992077886),(1764,117660630130774),(1765,111612913868966),(1766,16644751553),(1767,8043708243427744768027),(1768,981886983817895994),(1769,4722789871267766296605),(1770,136905372786872),(1771,4722789871267564994586),(1772,2535548816574497813508442351271970),(1773,1094492919233421465),(1774,2434178864865653283477311055216692),(1775,38689869402176441069002778),(1776,13208332681419566997542),(1777,1080977168656080974),(1778,9150512902143969075257),(1779,74960116241692341310070841),(1780,1012665177679264895597375979554),(1782,1080962878159519856),(1783,111829881506892948957519927),(1784,594245071879327059109264850984),(1785,1135039612819316912),(1786,138553095700573),(1787,122407096840672632358789126),(1788,864776896603971648),(1789,1026919682966642856),(1790,869262905857409130),(1791,931005871798895127404382863416),(1793,16913399937),(1794,15200680128819680215100),(1795,981883686357368922),(1796,8855473044873370263623),(1797,136353267515470),(1798,83572548378640),(1799,871584748658467005222938722396),(1800,139104932520117),(1801,138555109343356),(1802,136351925338170),(1803,1135043456009175133),(1804,1135020366264770638),(1805,1135039057962598493),(1806,7140032177226189380179675566555227),(1807,138552827641980),(1808,871584749913088801013112750172),(1809,126454038577239),(1811,940910601038889697840082829372),(1812,7707939646129764596837884078243900),(1813,6789212565475876470904),(1814,7140032177226632345236223594332254),(1815,8117553796212875042955),(1816,1089984369185931345),(1817,9298244507665215881385),(1818,1135039612752240809),(1819,1094492919300546713),(1820,5111783787408652625982233968566452),(1821,1540348726613663766),(1822,13577366650333239312401),(1823,316950433269073898224575283262),(1824,7859263336086982803592),(1825,131955757875312),(1826,1080949682140225564),(1827,940906973449409311594649436220),(1828,131954684067921),(1829,14362542186),(1830,117660227665978),(1831,117658214400028),(1832,136351925338175),(1833,133606837706953),(1834,571997215260455925765106925736),(1835,8486484144393913065499),(1836,15906242733),(1837,132506654875831),(1838,1094501718279258295),(1839,136353804664895),(1840,138552827412601),(1841,76171477306277816681496748),(1842,9298276038363789525164),(1844,487301631484064890391735115939970007236679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca102c1450cf5 0x201211cc30d03ca 0x614329430d8e3a 0xfd659e835d12ce) (w 0x138468d816519b1 0x7ac29b446d8076 0x5a41328cd90b4a 0xec23681691862)) (q (w 0x399472c8b328077 0xa54102446d83e6 0x3364236803a898b 0x17b401dc03b03e6) (w 0x7cc60d8cc088db 0x11d467c454f941a 0x11d444746478fda 0x12ac451465391a6))) (q (q (w 0x544399859a8cc7 0x11a413581ff081e 0x144c05882971a26 0x20e441d879d09b6) (w 0x2cfc3d7467b907e 0x2f408e846b0f66 0x1d9c38184850a26 0x17ac44d46bf8042)) (q (w 0x48447e87cf1ba6 0x19ec35f88eb024a 0x11b401d8dcd090a 0x1cf425a833c8cf7) (w 0x11fc2418b4911f2 0x1f5c3da840f07f6 0x46408e84690f22 0x22dc43680bd023e)))) (q (q (q (w 0x140a35fca6f0e5e 0x103c1a6859b05ca 0x1afa172c46908d6 0x233442084db0042) (w 0x17dc33d88c511ae 0x19ee01d8dcd08da 0x12ac264893d0999 0x17a433d46bf81b6)) (q (w 0x17a4468467b8076 0x9ac1a68151120a 0x84058829708d6 0x2304464883d11e2) (w 0xec6e6846d0cf6 0x153c14a8382852f 0x334465985e917c6 0xec14b81f31836))) (q (q (w 0x13842628d1a852f 0xec14b85e90bda 0x351a01dc2971cb6 0x136c17242978432) (w 0x11b602381cc8707 0x1d143d9851313c9 0x12144758e1311e2 0xfac1e844c591ee)) (q (w 0x98418382d687a3 0x266450181d103fa 0x322a2a7c0fb033e 0x1524402467b9472) (w 0x238447187a90f5e 0x11f44758e1311e2 0x1c0c2eb85d5090a 0x1d9c26287230ea6))))) (q (q (q (q (w 0x13162f8867b11ee 0x1adc5de8b39169d 0x23dc4d4869f1602 0x1e5c3d0879f1986) (w 0x384c47888ed0f52 0x121423e84811c2a 0x131601d84c51ca2 0x2ac4d2896d12d1)) (q (w 0x1c7233dc4c50052 0x25a238ec7fb10ce 0x152433e472d8162 0x215c42985130b5a) (w 0x21343f1885110b6 0x34ec5ea467d908a 0x2c04401886b1186 0x13bc2e985ad1876))) (q (q (w 0x1db2399c48108fa 0x223428987478a92 0x1d1c465474d9116 0x35fc571474799de) (w 0x9bc1958dff169e 0xcec27481ff1a26 0x1d1c2ca85990262 0x1d340588469081e)) (q (w 0x120423a8b390e66 0x1d4c3a287230d3e 0x1cce537872f11ee 0x398446780b10705) (w 0x19f439988c711b2 0x1d14391847d0076 0x29bc39788f70ea6 0x2caa1c1c7670e06)))) (q (q (q (w 0x2c423488c9081e 0x230469288d10ca6 0x17c4262867b0706 0x17640a882688707) (w 0x144c4ca85ad0b32 0x9a6428885b10ae 0x7844188c0f1239 0x20ac41e811b0ef2)) (q (w 0x214586467b8042 0x1ccc463408584da 0x1cbc3818269132a 0x23dc53787670e8a) (w 0x544235834d081e 0x3140588469010a 0x131433d803b08ea 0x2322134c3830076))) (q (q (w 0x9a446088d1120a 0x11ac1a6808502a2 0x11d406280b108d2 0xe0c262803b0cf6) (w 0x19ee0148e3684d3 0xe2442383df07b1 0x12a452a87fd121e 0x216c42588530a26)) (q (w 0x2d3c589467d90a2 0x13a40a886b704d6 0x238c27e89951602 0x1cce59c851311c2) (w 0x22fc17084a91435 0x1c0c39988391136 0x1d9c34f87230ea6 0xd34240847d11ee)))))) (q (q (q (q (q (w 0x11d406280b108d6 0xfac1e647338076 0x5442d3826c8e8f 0x231c3b38703132a) (w 0xd34207867d0e66 0x2c4234842908d6 0x9a423a80c50cf6 0x169e01d84c50706)) (q (w 0x174c303853909f9 0x1d9c20387530e06 0x12a44648a5511ee 0x230441e889f05c2) (w 0x19ec2d3885511aa 0x11ac2078429069a 0x11d406280b108d2 0xec262838304d2))) (q (q (w 0x24b21c1c5ed04d3 0xa405589a512da 0x10a651c84751916 0x46c3bc81e1181d) (w 0x8470a8c2b123a 0x8401d83831056 0xe0c2f6883c8707 0x30621c1c2690042)) (q (w 0x3a437544c58162 0x11a4062453981ee 0x28244b445a788ea 0x13143cc45d381f2) (w 0x3942ac44c580f6 0x2ac645467b81f2 0x1cce089891d0cfb 0x2b6a3a6cd790ac1)))) (q (q (q (w 0x2c34135858d04de 0x2654544815109d2 0x18ba3b6c51311c6 0x20ac3e0884b0ff2) (w 0x1d14381876c8f2f 0x1db647b87670d3e 0x12ac47e806709ad 0x23ac3e7889b0236)) (q (w 0x1db43fb88a71072 0x11ac207834d0f2e 0x11d406280bd0b4e 0xec07d80e701fa) (w 0xe0c13485f7001a 0x1cb43cc42698e66 0x50406182b68e5b 0x4f63968c33027a))) (q (q (w 0x11d424284c512d1 0x13166fc884a856f 0x1ccc13480f7056d 0xadc03d80830b4e) (w 0x9a639982690076 0x214c4258d01108d 0x9a448e8652856f 0x196c02e810a8ca7)) (q (w 0xb7c47b8aa31ba6 0x12143d8811b0f1a 0x20f43e9889f0ab2 0x215407d80e701fa) (w 0x3dc2d3405d81a2 0x17435c807b0106 0x9a41c1803b0ca6 0x28e433e896c80bb))))) (q (q (q (q (w 0x17b447788da84d3 0x2164134899903a6 0x153a134c05d0076 0x9a43eb896d022e) (w 0x1bd2134c05d0076 0x174134838399fe 0x10ec1138d3a8a9f 0xc9c6eb8a7707ee)) (q (w 0x2a8c06d8dd30c5e 0x1b9447b869f05be 0x322a113c0210ed6 0x89c3eb843b822a) (w 0x21b445b88411146 0x153c469891d100e 0x194e01d805d10b2 0x1cb60f081170f21))) (q (q (w 0x128c17284630941 0x235c46688f909b6 0xf641ee85ef07be 0x29bc397839d0c6a) (w 0x210401087670e06 0x194c02e88c50a9e 0x1db62f58e1685cb 0x15e41d985150971)) (q (w 0x40c3968bbd0aee 0xfac26484410eda 0x194c24482e51102 0x21b447b86ed0e46) (w 0x231401d8859116e 0x153c420802111a6 0xb9602e838300ba 0x1dac3728ad30921)))) (q (q (q (w 0x89c07387d68707 0x22dc43688071146 0xb9413480fd1082 0x174469803b10b2) (w 0x9a407b86f484d3 0x1f5a28ac2e500ba 0x21b4403822701ca 0x234c4518841116e)) (q (w 0x9a437a803b10b2 0x3e402e851505ca 0xb9402e82690dea 0x3dc07d86f480bb) (w 0x2e54055812684d3 0x10ec01d819f12da 0xd041b742e580ba 0x2474172436f886a))) (q (q (w 0x4bc098859a85cb 0x106c1d7867e8a2b 0xbbc56187570b2e 0x29bc7148e611a06) (w 0x23dc3a98767135e 0x153e448888710be 0xf62029c3fd00a5 0x153c47c4653808e)) (q (w 0x29c22a7c4a909b6 0x153c446467f882a 0x3984424888b1122 0x17b423a847d0902) (w 0xec214824b0572 0x215c48288528a9f 0x74c486472d90a2 0xd3439688090656))))))) (q (q (q (q (q (q (w 0x544234846b084a 0xa5c13780b7165e 0x2dc597815d0e4e 0xec214854f027a) (w 0xa5e2f882e500ba 0xa5c1728cff0fe1 0xb961b78468852f 0x329a1b7c4750189)) (q (w 0x24741b744258512 0xa5e01d82970853 0x7a40678291001d 0x153e5ca81cd0056) (w 0x1eda382c7050695 0x7bc5394727822a 0x1e5e08a87b28edb 0x1c161a283fd0e09))) (q (q (w 0x72a1b7c03b06dd 0xa5a3d4c1ef02ba 0xa5e01d84290be6 0xf5a214c51b108d) (w 0x3ec14b451b93ce 0x3dc23a892c8fe3 0x201407b813c900b 0x1fc614b803b0fe2)) (q (w 0x12dc3e048058bea 0x3f42e9480990b6 0xa5c40284750ba7 0x20c609e892c900b) (w 0x49a476c34d07b5 0x2e541a4844f0a9e 0x39c21a815d11ca 0x2c3417280450086)))) (q (q (q (w 0x31405e88310b4e 0xa5c02e803b08ea 0x2e54093454f8fe2 0x1ec04185a69063) (w 0xec3f882970a9e 0x153e022863480f7 0x1ea2e9c4570ba5 0xdba03dc8050bd6)) (q (w 0xe54614436f8fe2 0x20346ed8e12872b 0xe0e2548382900b 0xe0c4258bbd1065) (w 0xe54402803b017a 0x1db40e68b9b03a6 0xa5c068813d0086 0x17403d85e906de))) (q (q (w 0xdbc5ab803b0fe2 0x17bc03d413d80f6 0x136c683407b827a 0x212c429813d908e) (w 0x1064209429790ae 0xe0e2028d9086df 0x1a5419389090585 0x138428743958d4e)) (q (w 0x106607e81128827 0x1fc66798953001d 0x43a2e0c2150b81 0x182c2ee4805812a) (w 0x13cc27a858291ef 0x10ae05b842a9213 0xf0e1e1860f12bd 0x1c72486c39315cd))))) (q (q (q (q (w 0x2d4216471d8a92 0x24b62f6805e885b 0x1c924b0cdcf0589 0xbd450d472583c2) (w 0x1ddc267882292d3 0x17b444a44cf902a 0x26e60a8894a932b 0x1ae24e3c4e11519)) (q (w 0x2e8a4f2c0f701f6 0x7843bc4a0d833e 0x1c9617a872494e3 0x235253bca1d1021) (w 0x2292554c6270c3e 0x2ab64678883099a 0x2272561cd531149 0x18840784adb9c8e))) (q (q (w 0x214c423885b0a92 0x81c42a87c11096 0x187c31088d281e3 0x2c060108b2095cf) (w 0x13343fcc2070ff1 0x36c175893e9627 0x2f1249fc38f040e 0x45c5384b218176)) (q (w 0x2cae2df8a9894e3 0x2a12400c3bf1001 0x81c55f4a858a62 0x2cfe630877a957f) (w 0x14fc567834d1725 0x1b0c38789a9079a 0x15241f587530eb6 0x344a5b0c38f1436)))) (q (q (q (w 0x325451e4b93853e 0x2aa655488da947b 0x227a47cc20711f1 0x20425dec87307d6) (w 0x2f561038a7714d6 0x2702607c1d319a1 0x18c442a49c185be 0x18a44404c198c5a)) (q (w 0x30ee3148cf89863 0x2152634c6291145 0x6b419549139226 0x33066a18882994f) (w 0x1c92554cae71551 0x50c71943ef87de 0xc402b864c8e4b 0x24ec1e7848d099a))) (q (q (w 0xfb426b86ed0d86 0xd6a018c207071e 0x7bc0af435b8d56 0x1936311888282bf) (w 0xdae1b5816b0a1d 0x20f2672c1210565 0x81c5284cef8992 0x33d66d386ec94a3)) (q (w 0x4d247fc18711fd 0x2de1368ca3016e 0x1242249c2070925 0x81c2464491840e) (w 0x135e10384d6891b 0x1252230c20708c1 0x81c1e74495840e 0xf4e10383d2879f)))))) (q (q (q (q (q (w 0x192a477c20711dd 0x81c535464b840e 0x1d9e103876694d7 0x1daa537c20714dd) (w 0x81c3b4476b840e 0x299e1038a668ed3 0x285201ac2070069 0x81c57c4a15840e)) (q (w 0x29e61038a7895f3 0x2bda55dc2071575 0x81c5854af7840e 0x294e1038a529617) (w 0x19a35ec2070d79 0x81c38a4067840e 0xc6e103831a8e2b 0x243a5c1c2071705))) (q (q (w 0x81c482490f840e 0x2ca61038b28920b 0x1d5a508c2071421 0x81c3aa4757840e) (w 0x29fe1038a7e8eab 0x2e4267dc2071ae1 0x81c6614b91840e 0x34061038d969987)) (q (w 0x248229ec2070a79 0x81c3b04921840e 0x34961038dd28ec3 0x2dca693c2071bad) (w 0x81c57f4b73840e 0x34ee1038e0e95ff 0x38826a1c2071c39 0x81c5514d47840e)))) (q (q (q (w 0x354e1038dde9547 0x38b26b0c2071c7d 0x81c71d4d71840e 0xee103803a9af3) (w 0x1cb203dc20700f5 0x81c15b472d840e 0x176103805c856f 0x2972103c207044d)) (q (w 0xf4c1f2805500ae 0x1561a9838f08f2 0x188c468810111b1 0x14c45bc42278c5a) (w 0x29761518b4087cb 0x2b1c1ec80070771 0xa9c1518be28773 0x297652e87f0958f))) (q (q (w 0x2a646ea82431a45 0x348e25488a09683 0x365e23f84830d6d 0x17826cdc2430559) (w 0x15da6d8c2931922 0x1bb439184d70766 0x14bc5a243f187e2 0x135a5a2c5e50bc2)) (q (w 0x7f26d9c3e1094e 0x2764299406180c2 0x7160e2810e93b3 0x33a26dac1870409) (w 0x1ab2648c2931922 0x2ed221ec43d00de 0x170c54c46ad8abe 0x2a9c0e0818a976b))))) (q (q (q (q (w 0x14860be85208383 0x373e05480a50d69 0xea1ebc3d710fd 0x256c5374a2b9456) (w 0x375e08b87d49ba7 0x89e314822711ad 0x17826efc1ab0c81 0x2ffc00f80cf00ea)) (q (w 0x84415826b0226 0x28da00fc0ab0052 0xa405589a712da 0x269e2f6885a80eb) (w 0x844158deb8952 0x37fe08d8c1e9bf3 0x331e6fc874f198e 0x211c6fcc3ed09ad))) (q (q (w 0x124449d86ed0c32 0x3444248857082a 0x37fc3bd4e019096 0x1e7a6ffc8491c02) (w 0x10546634e018236 0x383e03d8858998f 0x14e1ec80530091 0x99c0b382190265)) (q (w 0x16b442d421984d6 0x149417188549c2f 0x73c28581d30a22 0x29460f42e38c32) (w 0x1b8c4d482e29c3b 0x1384246885110b2 0x163420a8cc708f6 0x215a171c853071e)))) (q (q (q (w 0x12a41718cc78be2 0x8c42580211056 0x26cc42380a90f3e 0x269c70e8939004a) (w 0x2a4a171c0211056 0x32bc2d588551c92 0x17942f08dd50a22 0x280c42d885902de)) (q (w 0x12ac2f6847503a2 0xa408d81150f82 0xb8c003819f1426 0x8441584571096) (w 0x8441585f310a6 0xbdc0bd81a685c7 0xb8c0558c1e934f 0x1654115820c85c7))) (q (q (w 0x20aa106c0210b36 0x143a549c02117fa 0x5ac6014e1d82d2 0x38965e381129c43) (w 0xda44d94e2d9c42 0x37fa71bc96d1c67 0x2a4c2448457078e 0x93c3a54dff8b1a)) (q (w 0xd341c488110996 0x1e7c1ed83d9003e 0x21444b9847707be 0x1bb46ff88471c6e) (w 0x1244371893b1206 0x2ffc07487c10956 0x84415861901a2 0x2a4c20a848905c6)))))))) (q (q (q (q (q (q (q (w 0x11d442c82e30226 0x93e6cf8bc6803f 0x84415801f198d 0xb8e031840c803f) (w 0x1d2e00f87e51091 0x211a4b9cc890f3d 0x32bc031809707b6 0x177c42a81fd0a22)) (q (w 0x524254897319d2 0x216c42581d302de 0x7445018bb9043e 0x17c42f685f3039a) (w 0x2d40568b21033e 0x212451a80bd0176 0x87e010882b003e 0x8441582d30225))) (q (q (w 0xe245ec421f843e 0x1f0442583dd07be 0x3a407f83670cf2 0x8441580d117fe) (w 0x49a549c01f1092 0x6f40318c4d060a 0x280c4cc89df05ae 0x44c056874b033e)) (q (w 0x8441588471526 0x7c424821f1a12 0x1f8c6f580309527 0x214c5498619108a) (w 0x20ac08b877b0206 0x2d840b74b218042 0xb6450181d110b6 0x2e5416b88550bda)))) (q (q (q (w 0x2b43a58127033e 0x1f0425581130176 0x214c2f9884b1642 0x87c68480211056) (w 0x87e549801f1092 0x6440e7895d052d 0x2e540fa88591b1e 0x19d442a848510a2)) (q (w 0x46c1f589ff0f3e 0x13343bd8bd90dc6 0xf1c51a8c09071e 0x21245ff80d11526) (w 0x3a43e084ab003e 0x20ac10f80ff1096 0x294200fc8530042 0x105424a421f882a))) (q (q (w 0x1d2e26d8ac0852f 0x2576007800b19e1 0x6a40368357032d 0x13f44708a59006e) (w 0x1254683853f0b36 0x1b7c388872f0e06 0xe3c26d86c50d8e 0x1b163188bf080db)) (q (w 0x14c46ae86c783d2 0x1b12528c5e50bc2 0x29662af85dd1aba 0x2a4e5228bd10a5e) (w 0x2c860b789df13a5 0x19e436285ed0526 0x61c549834b16b6 0x294464a89e7148a))))) (q (q (q (q (w 0x1942528c1e912fa 0x29442c485870a5e 0x29144be8c9513ce 0x280436246519832) (w 0x170c2f08a4d047e 0x2946522865112fa 0x1b1433c82931ac5 0x18542af857d0af6)) (q (w 0x178452685dd0896 0x30644be8bb50b86 0x2dd454f4a93948a 0x214c42b881109b6) (w 0x25025adc63110a2 0x14445228b5b0bda 0x2642f0826f0bba 0x11a4232834d017a))) (q (q (w 0x2ed42f48a511526 0x194460c897d0b86 0x52c3624651948a 0x2912528c14d028e) (w 0x170c2ee4a938bda 0x2e9a5adc58113ce 0x6d45228b758ca6 0x29145288b5a974f)) (q (w 0x2d6e4be8ba71832 0x824408829f183d 0x136c06d84151362 0x214c42887c110ae) (w 0x17a44a08d3d0c62 0x26c652281911526 0x2a4e0d0800719bd 0x26c25d3c0d10921)))) (q (q (q (w 0x19446e48401097e 0x33444f38bb51286 0x25f460c8a4516b6 0x2f4631888509363) (w 0x2ffe2af81b70c29 0x26641d189f71485 0x2ed44d88bff1526 0xff466889e70b86)) (q (w 0x25f43288a451832 0xe8c1ec49b196b6 0x30642c386530aba 0x26c65228b5b1362) (w 0xaae15582a51ab1 0x7324fbc63110a5 0xd2c2e189e11362 0x29442008a4507fa))) (q (q (w 0x14bc56449b192fa 0x161c0c585890aba 0x1ab411f86c493c3 0xee430a46ad948a) (w 0x14bc292857d0bb6 0x29642c143b993c2 0x291432886ad0772 0x176e4be89b116ba)) (q (w 0x179c2e281ef0d89 0x290e522855f0afa 0x14c42f085c50d8d 0x27842ed8a430b06) (w 0x25f43288a451362 0x18c442b45db9832 0x29142f585da8ca3 0x26c62f58a448bb7)))))) (q (q (q (q (q (w 0x13324f0c5e91489 0x18c44234a438dca 0x13542664a598bb6 0x1b141128a41057e) (w 0x156c38d81e90d5e 0x1cbc1e68d070326 0x1c0436586e50e22 0x29142fb84fd0e0e)) (q (w 0x30642b4897d0ba2 0x194215fc4db14b2 0x319c36344d58bd2 0x29142928929151a) (w 0x1b122adcc1912fa 0x16040f481ef18ce 0x1abe60c897d148a 0x1c6e6838bb7039d))) (q (q (w 0x1c6a564ccc909fd 0x204238dc44509b6 0xb125adc79f013e 0x29da5aec1b10352) (w 0x324c2ee4a77835a 0x2a025ffca99176f 0x18243058af10ab6 0x11942ed8a4517fe)) (q (w 0x17b406284e112fa 0x16342078c19148a 0x182c522455b882a 0x2912604c5db17fe) (w 0x156e2ad84d589aa 0x29142ad85eb1285 0x1abe35785848ab7 0x23dc4be4c898b06)))) (q (q (q (w 0x23de60c8c89148a 0x1c6a635cc6b085d 0x2d1430a86ad0b02 0x27dc63583450b86) (w 0x26c44a18a510bb6 0x2f44298852f0a22 0x194460c88f70a4a 0x1ab6522897d0bd2)) (q (w 0x31aa38dc5c318d5 0x1494356844b0bd2 0x176c52288f70a5e 0x1ab64d8897d1832) (w 0x238424a83571bed 0x1b9439f84fd11c6 0x1c4c38b85b90e06 0x194426d853f0e62))) (q (q (w 0x8942f6894113c2 0xd2c3628bd10872 0x144429785310a4a 0x294460c8a450bee) (w 0x27dc1c7897d0ba2 0x136c4b787308d8b 0x25f44bc8651071e 0xd8c2174651948a)) (q (w 0x2f445da85090696 0x1b144bc84e10ca2 0x151c2af855d13ee 0x156c60c8a450d5a) (w 0x26c44a18a5112fa 0x1ab63048a98885f 0x14942f281870d8d 0x1ab44948a990b8a))))) (q (q (q (q (w 0x1ab660c8a4512fa 0x13f415f8ab50e01 0x11e41a98ac1075a 0x1444649806d1b92) (w 0x17b42c185871282 0xe3c2ad85db148a 0x2f444fb84db1286 0x26c421784d50d5a)) (q (w 0x11e46e442bf9832 0x176c2888c9300da 0xf7c60c86af17a2 0x27dc4a1855b057e) (w 0x26c421784d50d5a 0x25f460e85e480db 0x30644be806d0a62 0x1d2c28885dc80db))) (q (q (w 0x30245338dc90b56 0xe3c26d806d0946 0x2f444a1855b13ee 0x25f421784d50d5a) (w 0x3722036cc191362 0x1c0c27e835317fe 0x14fc28885ab0e26 0xe3c26d86510e62)) (q (w 0x2f44036854713ee 0x250c21784d50d5a 0x30642ed897d1362 0x754320406d8ab6) (w 0x10be5688788857f 0x13562988979138d 0x24a2036c06d14b1 0x356c2af855b83d2)))) (q (q (q (w 0x176e54c85c509aa 0x2c2ae8b190fe9 0x2a9c68c8011001e 0x17142ed89e70382) (w 0x2a645da84d509ee 0x160c30485dc8abb 0x157c2be8be28bb7 0x19462ed85311212)) (q (w 0x1d9c38188ed09f9 0x14440368c33189a 0x1be42f48bdb09b6 0x14c400780110016) (w 0x17b461446ad9212 0x2444356826f1b5a 0x2424036801117e2 0x161c0e985db0a62))) (q (q (w 0x19442c381e90ca2 0x19460f485868023 0x14c41dc86791641 0x178411f85eb0526) (w 0x17b42ed80110b8a 0x20fc26588328023 0x176e20a84608773 0x25ea008c55d0021)) (q (w 0x1c4d9467989ee 0x16040e78baf195e 0x1ab62f586790bba 0x10145f18c71024d) (w 0x29d45428c950802 0xa7c14985dd0b02 0x4433c86ad0bc2 0x2fd443840118aba))))))) (q (q (q (q (q (q (w 0x2702200c40f082a 0x17b441780211b52 0x14bc1378c710f8a 0x356c2af85dd0bc2) (w 0x1d9a356ca851c22 0x2ca2357c597135e 0x21cc01084db0802 0x17b42f5882f10f6)) (q (w 0x1ab42d585bb10fe 0x4443c884700da 0x2ffc43844018aba 0x166c6f785ab081e) (w 0x136c3b389af0b2e 0x21ec439887f0412 0x17b42f585e9105e 0x2054423831d10f2))) (q (q (w 0x1b42ae80110802 0x2a541bf85088803 0x15e46d387228abb 0x1b166f288468d5b) (w 0x1da46d689a9122d 0x1cc636b84608d8f 0x29ba3a5cdd30c05 0x4c42a246bb8d76)) (q (w 0x160463247f5825a 0x238e513876891c3 0x1a32476c23f16fd 0xbfc3f6468d8546) (w 0x366c2f242ff85fa 0x27fc3b448f78bba 0x1524310874a9213 0xf6c1cc835e8e97)))) (q (q (q (w 0x135a1afc3ff07b2 0x17c4448491787f6 0x1b46d3494180be 0xdec6bb49439936) (w 0xbcc2bb85750276 0x16ac6b086030646 0x221c44685490bc2 0x326c036885f0fd6)) (q (w 0x9c413b895504de 0x1d4c3918849102e 0x17c2f688951286 0x250e255849285e7) (w 0x34a4b7c16b03a1 0x1a7c6d68a5703c2 0xbcc49688951b4e 0x34e0368c9b1092))) (q (q (w 0x12dc5108a47122d 0x22340e985ed112a 0x1e041fd81190f8e 0x2dbc3f642f3823e) (w 0x2b8c4498d310546 0x12dc48b86ef12b6 0x265402f83330c5a 0x1e0408c87c7111a)) (q (w 0x17c31682f3023e 0x1d74499891685e7 0xc0c44a8301096e 0x47c3e3878105e6) (w 0x34c02f862d0232 0x38f2069c941111a 0x5840e742f383c2 0x25063f68d990603))))) (q (q (q (q (w 0x71c16b80fb1b25 0x524476823717f2 0x36645b7894092f7 0x9c2ef897b1283) (w 0x224c292850b0a12 0x3754121894092f7 0x224c496805f12f6 0x21224a0c0d3111e)) (q (w 0x7340e981f314fe 0x25ee069888f102e 0x1d242ec85111821 0x21244aa832b0d46) (w 0x74c0f981c71936 0x1744069888f00be 0x13940e746a38c3e 0x369c48344e59366))) (q (q (w 0x241e2e88c9b12aa 0xb344b882a118fd 0x2fe43f68511120e 0x25ec0cd86a30e4a) (w 0x17c4a0861f1a06 0x24b444a80d3111e 0x6145fd83328d47 0x66c6628bf9031a)) (q (w 0x17c37f81f30ba2 0x241a392c0d3111e 0x17c0cd8bf90a22 0x225430f80d3111e) (w 0x74c53f4907839a 0x205c3928849120e 0x41a392c6a3125a 0x165c3868907849a)))) (q (q (q (w 0x240c4d78277130a 0x1da43b38dad0ec2 0x1fac443888d09b6 0x1daa4a0c1d31116) (w 0x240c56449558d96 0x2fe426d87690a22 0x25040e6819b111a 0x205c0368c9b1092)) (q (w 0x34c447805f1122 0x1a8c445892d112a 0xbfc19949418e4a 0x22240cd8bdf158e) (w 0x250417fc6ff03e6 0x223c02f87251126 0x17a392c92d01a6 0xbfe069888f05fe))) (q (q (w 0x17e42c383df11f1 0x1da44ff85410a8e 0x7340c8888d09b6 0x1b444580d3111e) (w 0x16b444982ff1936 0x34ac2a040d3912a 0x27fc13b85fb0a7e 0x136c3b48dad0ec2)) (q (w 0x212406981d3111a 0x224c17f806d1936 0x222c39285ad0b66 0x221c49688950d46) (w 0x224402f82b9102e 0x144447a40d389c2 0xbfe2c3858303a6 0x34a2fcc38f11c5)))))) (q (q (q (q (q (w 0x23e202fc05f0be2 0xa844b840d38952 0x133e26788108543 0x12522fdc991056d) (w 0x208420a86a3871e 0x181a392c819102a 0x11cc35b48179ba6 0x255423c48e388de)) (q (w 0xfa41f186b691eb 0x188c25b88f887c7 0x24b606d894287d3 0x205a4a0c1e10ec1) (w 0x16b43ab481785c2 0x25ee56984909287 0x25f6089816713c9 0x25f64be8c1503a2))) (q (q (w 0x25f210cc96d0431 0x97c4c7899199d6 0x279416b499592fa 0x25f461181d104c2) (w 0x9940b4807a9363 0x308c55489b10596 0xb2e46989950bda 0xb2c4be819f13dd)) (q (w 0x26c612285e08597 0x98416b85ed153a 0x17c4165899512fa 0x67c4c1800713ca) (w 0x26440cf81d11322 0x233c25687d08597 0x2426484854492fb 0x2646420827b1055)))) (q (q (q (w 0x11b24cac4cb1095 0x277c59e8a250b02 0x157c4cd49c1817a 0x82453c499b8286) (w 0x27860598b2e938f 0x27de5328043177d 0x2474543819f1525 0xa4c666800713ee)) (q (w 0x2e5a4fbc149028a 0x289e0038653175e 0x2bac0d080b51c49 0x4d40e7858107b6) (w 0x682522ca27175e 0xf6c4e68caf1c4a 0x287c51683dc94a3 0xff42c081cf195e))) (q (q (w 0x289e5138a4514a2 0x2efc516ccaf07b5 0x14944fb8a2703a2 0x1e72522c149028a) (w 0x284c0894a5188ee 0x14fc4334a598086 0x16d2533c3370676 0xb8440b8603088e)) (q (w 0x20fa53acda70ea6 0x9e412b4aa99b52 0x14cc1a08d3e956b 0x7a43ba4ac18bca) (w 0x8443d481cb1593 0x1abe26d86ae8f53 0x742568c3eb1241 0x19fc4384ae385a2))))) (q (q (q (q (w 0x21cc43f887b10f2 0x2c6623b876e95d7 0x1422edc3530bb5 0x2e409b4051877a) (w 0x1ea60cf87a8877b 0x2284590cbcf1139 0xef413087a896ff 0x263a3d4c25d1346)) (q (w 0x2dfa5dac3bd04c2 0x23e25bfc599082a 0x113421a4bbf8956 0x7240c48ac0979f) (w 0x98412e85e51306 0x9761de819f0f52 0x10221decbcf0bc1 0xa74542826b1a96))) (q (q (w 0x2ed4108821b0eea 0x1ea60f98cd08eeb 0x323a523ca4709ad 0x2e02542ce4307d6) (w 0x193247fc17f11fe 0x7e2326cc310202 0xdec29041f99396 0xa4c2df8ce89583)) (q (w 0x33400389d2979f 0x8ec0894bd182d2 0xd9c5d1896b033e 0x11dc02f4bf586ca) (w 0x4743d38bf517ff 0x7c12580211066 0x39425fac3dd063a 0x136c27e85110bca)))) (q (q (q (w 0x28d41b288e91072 0x11dc26b805f0dda 0x186408e879d096e 0xf7c1ee834d0496) (w 0x17ac421883b07b2 0xc7400f81190f7e 0x17cc01085ef107e 0xd945578bc89813)) (q (w 0x464604847700be 0xc7400f811d0f3a 0x304601083dd0496 0x1794513899d0a65) (w 0x2e8c51a88e51c2a 0x11dc02f836506ce 0xc7400f811d0f3a 0x67401083dd0496))) (q (q (w 0x2e8c08980b513aa 0x17c1b28c1106ce 0x8408e879d08ee 0xf7418e801f0496) (w 0x67c5eb8a128a67 0x1b3c2304a27804a 0x135c64c86ed082a 0x17c72784ab0be2)) (q (w 0x9451389d5016a 0x4641a686190132 0xc7400f824b023a 0x3dc5e589d48d9f) (w 0xf74367811312da 0x30245fa83d907be 0x2f2e56383328d9f 0x2f5e0e68d110336))))))))) (q (q (q (q (q (q (q (q (w 0x26ca299c6cf0a65 0x2c0c20646cf8be6 0xe6c4ef85f103e6 0x27540608999073a) (w 0x1c01286ce881b 0x103608e811f081a 0x73c4cc8c5d0265 0x302623b87a697eb)) (q (w 0xd3460484cb1931 0x17b42f989b3184a 0x7c08e81190be2 0x17c0068099063a) (w 0x732604c24b016a 0x30242064c11859a 0xc7400f824b0712 0x3dc12789d4881b))) (q (q (w 0x1034089896d01fe 0x302608c8aae881b 0x5bc246836515b9 0x44c50f893b0182) (w 0x2f6426b80d10dda 0xe2430c88331ba2 0x1de441e83fb0f7e 0x127c50f4add8042)) (q (w 0x47456e839d0fc2 0x7cc0f5824b0232 0x8418e801f03e2 0x74402389d095bb) (w 0x2f6441949d195ba 0x2b7601080d101f2 0x2b7408980b51c99 0x1efc1fd811d15bb)))) (q (q (q (w 0x20f41c489d10232 0x7c0f8877903e6 0x26ca4e8c021063a 0x1f8450f8027093e) (w 0x73402381cf0042 0x32bc2c4449f93a2 0xf7c1fd83db107a 0x4743bc87bf15ba)) (q (w 0x73c24f811f0232 0x14cc1c4840d13a2 0xc7400f824b0042 0x38645238a20881b) (w 0x21f40e985ed1106 0x28d45ff449f90f6 0x256c71382d90666 0x17b470c84d70dde))) (q (q (w 0x844178619093e 0x1dfc08e87a30232 0xc7400f824b023e 0x17c42f68a16893f) (w 0x7c08e8e0a8a67 0x28d464749d1863a 0x4045ef8d1112e2 0x7cc08e887713a2)) (q (w 0x84417831d003e 0x2f0a206c40d093e 0xf740318b031382 0x67c51389df1746) (w 0x44c05a87dd17ea 0x11dc02f8681175a 0x17cc2f884e10186 0x1034010880f102a))))) (q (q (q (q (w 0x1a046018e24893f 0x93c5d649d1815a 0x93e2f9811312da 0x375416b8a0103f9) (w 0x17845d18a031772 0x327c0548bf5033e 0x46c60289d112b2 0x127c3cd811d0052)) (q (w 0x205412781110be2 0x93e2068021101e 0x2f1a206c2cf04d9 0x1794399449f82ce) (w 0x260c4e8ca8704be 0x2e407d819f131e 0x39341278ceb017a 0x93c01080bd0156))) (q (q (w 0x289e003854e942f 0x44c01489dd199a 0x3943a189d4948f 0x291c09380e70e87) (w 0x24ec4bd4a478226 0x37441ef84d70dda 0x174c0738a651066 0x291c51a866b199a)) (q (w 0x44c06886190042 0xa41678cf68cd7 0x2754093816703a2 0x19ac4b680f701d2) (w 0x19ae1278a170226 0x285e01d89f71455 0x285c515c1691b61 0xa644d18ccd0fe2)))) (q (q (q (w 0x1864335899f0076 0x260c2a7466b849e 0x28ec329454f8086 0x74251dc98302d2) (w 0x28ec31a804713a2 0x2e405e8ceb0a9e 0x2e1c0318a6493a3 0x2046848e4c9477)) (q (w 0x840b38c030266 0x299660089d4948f 0x291c0e8840d1525 0x291c53283670226) (w 0x2044ea440d8226 0xf6c20689ad12ae 0x28ec08d81e700c6 0x73a040c9d10226))) (q (q (w 0x46c51d8081148e 0x93c33589d10226 0x3dc24f89d48103 0x2041278021105e) (w 0x204417896d0226 0x263c417440d8042 0x2e405987e90042 0x127e040824f081a)) (q (w 0x91423d85e11101 0x97c16b8a011ab6 0x67c24f815d04c2 0x2ac3f487a301f6) (w 0x21c420680b90166 0x93c040882f1472 0x57468e40818042 0x93e13582671676)))))) (q (q (q (q (q (w 0x38ac18f859d0811 0x17844ee815d047a 0xa642e8826b04ce 0x2ac64744098076) (w 0x2f8a204c409017a 0x2cc463e840d94e6 0xec14c83331346 0x18341228e38893f)) (q (w 0x3364199849f0bc2 0x38e224fc03b0532 0xec14c8169142e 0x16746d88b808b3b) (w 0x33ca2cec03b0532 0x268c2ce85e10b8a 0x33ca2cec03b0532 0x127c2ce85e10b7e))) (q (q (w 0xec14c89a30812 0xf741db83da8813 0x5140ae8ce6876f 0x380c204449f852a) (w 0x2684204459d893e 0x2c6908b808c1b 0x167418f85e916e2 0x380c30682991346)) (q (w 0x31bc01d400b8812 0x320c48e8c8e8813 0x2e6a2cec1670bea 0x16745988be3036e) (w 0x404668811d039e 0x193401d81f31612 0xec0808bdf0016 0x167600581f30c9a)))) (q (q (q (w 0x31bc306ccd91335 0xa6414a803b17c6 0xa3e0f98cd1051e 0x23b214ac31f1969) (w 0xa3c66c897113ee 0xa54609840903e6 0x7cc147897119a2 0x5140a1840c851f)) (q (w 0x16740f98cd1051e 0xa3e2f6800b8016 0x32fc0e3811105ad 0x5740b38d2105fa) (w 0x2cec127877504ca 0xa3c20482991346 0x141c54d400b8016 0xa3e5da826a849f))) (q (q (w 0x212a14ac29918e6 0x214442488570cfe 0x1abc42b459d90a6 0x19ae036885310a2) (w 0x44a147c28f04c9 0xa7414746af8172 0xf1c008416382c6 0x1dd627a8ce08023)) (q (w 0x14e2113c22700d9 0x404200453981f6 0x1936326806c8803 0x2e6a4d6c6251601) (w 0x18b448b49d1833a 0x1ee314807a922f 0xfc249fc4ad127d 0x843dd43f18c5a))))) (q (q (q (q (w 0x109631584248f77 0x1cb24fbc0211545 0x188455f472d803e 0x291e0368e0e942f) (w 0x205a0ccc12d0331 0x18846b048178042 0x10f619c843c8c43 0xdba180c1ef0601)) (q (w 0x7c335436f8672 0x29960368bd48cd7 0xbfa1cac0210729 0x1b419442ff8c56) (w 0x174403d462b8642 0x1cb6036872c80f7 0x205a30fc61f1285 0x1c2a746258c4a))) (q (q (w 0x205e00f8a648a9f 0x2d822ddc5bb0e35 0x18c4103471b8952 0x18c62928bf8840f) (w 0x24a40c581f917ed 0x250e054811283f3 0xf62532cda30655 0x1192539c8e516d2)) (q (w 0x335c0e7459f8b3e 0x32cc3068be29547 0x184c279899f03e6 0xee01d84091342) (w 0x51401d829911fd 0x38ac5c282648813 0xec14c85d109a2 0x93e1c0824e8c1b)))) (q (q (q (w 0xa6418f849f0c19 0x2d2c41d43818076 0x2c2417e860c893f 0x183217ec03b18da) (w 0xa642048e11063e 0x318c1c044098076 0x102401d82991966 0xa544e943818bda)) (q (w 0x38e2204c03b02d2 0x10241c082991b62 0x2c2247fc03b052a 0x17442688bdd17c2) (w 0x23fc6dc82950532 0x9ac03e8c330076 0xa5601d829918e6 0x2c2247fc5491615))) (q (q (w 0x36e430681e51402 0x183614a815d0076 0x183454e8a4f0265 0xec20482990702) (w 0x33f214ac29502ce 0x393a204c03b0532 0x267e70f860d87d2 0x1dfc08e8e4d0042)) (q (w 0x102400583c70702 0xcbc17e400b8232 0x67c12e815d05ae 0xa64147838112da) (w 0x97614a80fb0076 0x9143f8400b8016 0x174426885e102ba 0xa640f88b09052a))))))) (q (q (q (q (q (q (w 0xc5a17ec00b0076 0xbf430e81c9033a 0xec0f88b090246 0x97400582950702) (w 0x7cc69489708017 0xa3c00585d109a2 0x18c20e4c03b0532 0x914555425d9aea)) (q (w 0x13440e68a011ab2 0x4644ed89710ba2 0xa6408081c903e6 0x261a005c00b0076) (w 0xee35d872f16fe 0x21020e4ccf51a8d 0x2a2a14ac79d0516 0x321c452417f82fe))) (q (q (w 0xbf60f086c68533 0x234a18bc991101d 0xe06411885504f6 0x26b2204c3df0381) (w 0x12143cf463184f6 0x1efc17a88428d8f 0x342c42547f19312 0x26260f78ac8930f)) (q (w 0x4ec5a782870655 0x264624386b30d6e 0x24e23b2c2e10ec9 0x2592527c0fd01f2) (w 0x311c5e08939073a 0x212c3cf84771092 0x1f0425184a9022a 0x7c03683e911f2)))) (q (q (q (w 0x2e8449c49658226 0xf7c4b24a8b9286 0x287c2f989d292cb 0x3fc5e689d2943f) (w 0x2f046424a1f943e 0x287c52789391516 0x216a545c0fd143f 0x287c6c885eb12ca)) (q (w 0x382443e49659516 0x2a2e0a881d0943f 0x316062800b00bd 0x2a7642a83eb108d) (w 0x2eca555c3eb1079 0xe1c0674abf83de 0xea419b86bc870f 0x6940cc46bd91ba))) (q (q (w 0x69616182c1006e 0x1402044c3790111 0xf0c2c149239246 0x2b262d58ce88787) (w 0x214c41089f31199 0x1b46d6884a93e7 0x2c061c783ce95bb 0x211a584c4db1511)) (q (w 0x17ea585c7c505be 0x212a2fdc06d0ff2 0x1e0a59dc7a704f2 0x13f25a5c78b0bf2) (w 0xb7c5b94b619cd2 0x7cc0c54b6981b6 0x23e41ef84850f22 0x35469a4b7f8ede))))) (q (q (q (q (w 0x150c510801901b2 0x1c3c4d483cd099a 0x1bb437886c31276 0x1e343bf85490992) (w 0xe3c25b83c70efa 0x5dc26d841e9767 0x199c266870901aa 0x11dc24286e51206)) (q (w 0xf841f383cb08fe 0x23e452a876b0ed2 0x2ecc2b48b7f0f12 0x188c15c87850efa) (w 0x5de3b7838f096e 0xf4a1e5c58d1639 0x11dc365878111ce 0x103c3bc81770ed6))) (q (q (w 0x12dc311848d125a 0x188c3fc876f071e 0x2ecc3618b0082ef 0x1dfc26486bf0dda) (w 0xf9e25b83c70f1a 0x1620bbc11d02ed 0xf3c1e680190c6e 0x36406a86ed0d86)) (q (w 0xf3e1c78bd909ae 0x163c20fc5f10f1d 0x256c246853f0c02 0x1bb4377893b0e1e) (w 0x28d44b84637871e 0x2afc23b8d110f02 0x161c2a386371a86 0x4743b783cf07be)))) (q (q (q (w 0x5dc010877903e6 0xf1c3b9877d0f0e 0xf9c25b86230bee 0xf9e0cd8b9a82ef) (w 0x2a9c2888d450f11 0x1d3c21746378b06 0x1e4431b83df0686 0x24ec2a387530d2e)) (q (w 0x138420a848d0c96 0x17dc1e385f10f1e 0x107a1a1c781071e 0xd0c3c68a17082a) (w 0x31643bc8a390f02 0xbd403684ad0042 0x36c58943438ef6 0x5dc1a1806d095a))) (q (q (w 0x9dc0a98642883f 0x16cc6838673032e 0x17c43c785930b1e 0x181406c80d50aa2) (w 0x1c444ad84cd0c0e 0x29bc3b387fd0dbe 0x1b425687850efa 0x5dc3bd82f50686)) (q (w 0x3563bb841f0ef2 0x54e1d383af0a7d 0x65e0be817509fd 0xe9e49483c10315) (w 0xebe42c8a1d186d 0x20e220fc6230ead 0x2082217c83b09b6 0xa445f8458f988a)))))) (q (q (q (q (q (w 0x63e0c78d7c8c6f 0x190e42c80ad0d8d 0x199e2f785e9130d 0x25a23a7c0ff0d5d) (w 0x232c3ea88d9096e 0x22cc68a88868eaf 0x1dbe27784e9112e 0xa5c45288ef0f91)) (q (w 0xee01d8a6e8ee7 0x943becae304d9 0x1d3c00381671366 0x347414882628e9f) (w 0x1d3c4e942639bf6 0x31d23c2c167000e 0x188c6fe47878012 0x28323c4c06d0c52))) (q (q (w 0xe6c28d47f9800e 0x268c2328b45089a 0x1c5d781ce8a37 0x7340db81a117f2) (w 0x72a473c97103e6 0x23be0b3819b03d2 0x24dc47c856f0c49 0x28360a28a22930f)) (q (w 0x14da511c5f10fe1 0xc320c6c50b031a 0xa1614282890bae 0xa2605980b90dd5) (w 0x377a057c0af0f0d 0xc363018577045a 0x9fe005827f0f79 0x130418687c10aaa)))) (q (q (q (w 0x12042698d7f050a 0x369c39187450ea6 0x189c3e187b90f96 0x1f02186c4af0b5a) (w 0x1efc3f882e904fe 0x9fe2fb87b90f96 0x273c129806b0839 0x190400582290f7a)) (q (w 0x24844c281ab0f82 0x26bc03884dd0e96 0x147c6e387670d16 0x369c3a285d91a66) (w 0x35dc4b186fb0d9a 0x11d424084d31afe 0x308425784b3061a 0x189c3e187b90f96))) (q (q (w 0xc363eb85ad0bee 0x147c28e82291621 0x16b431385d91a66 0xae417c44c18aaa) (w 0x1304142822d04fe 0x154c35b86b30d36 0x1c8c3a989af0aaa 0x369c3b387550c3e)) (q (w 0x189c3e187b90f96 0x369c3a285ad0c42 0x1f5c313847d0902 0x16ac682427f861a) (w 0x39c07286f4850b 0x26744e08bb085f3 0x2ba2186cb3d13be 0x257c1a5837f0b3e))))) (q (q (q (q (w 0xe9c4e58a9912f2 0x283a1bfc52519a2 0xd2a260cb851a32 0x7843c944dd876e) (w 0xd944a884dc8aa7 0x9460a8b0c89bb 0x138420980cd0012 0x94712816c8827)) (q (w 0x5b60b48e1d019a 0xc7461785f11049 0x2b2441e4555803e 0x25a4302826f052a) (w 0x1c3c3548753065a 0x1efc6c68d070e32 0x260c0c8819f1076 0x4e40e78a2303a6))) (q (q (w 0x8424480b90156 0x87426c80810c32 0xa562fb816909c2 0x138414a85a512ad) (w 0x2f4214ac555003e 0x35422cfc081078e 0x8dc6fd461f946a 0xe4c0e789570c4f)) (q (w 0x3345418983004a 0x387449584f30c3e 0xf1c2aa829502d2 0x187c0b642958102) (w 0x16342aac081078e 0xa542c684e1052a 0x1a6c7168c2e8d37 0x67c55b80cc8e33)))) (q (q (q (w 0x1f2e28781d1004a 0x25a641381ad1589 0x25a447b871b1af5 0x2b43ee899903a6) (w 0x12b427c8619016a 0x5ac4108c5105ea 0x138438c87cb02c2 0x7c18e82950b1a)) (q (w 0x1a6c04083c7185e 0x2ddc3a98ca48e37 0x12341a688231276 0x17c20a8975142e) (w 0xe3c38c80990e36 0x12b417a882109c2 0xa542c6869b18a2 0xa5600f831d0102))) (q (q (w 0x316425480311041 0x843ed8813022e 0x7c18e80810c32 0x1c6614a869b8206) (w 0x17c42aac4e10aa9 0x20f45d487788e37 0x23741e983e300ae 0x38431c865906aa)) (q (w 0x1c5c36586e5099a 0x297c6838411082e 0x274c01789830322 0x20ec1c7859f09b2) (w 0x20d43ef81690102 0x187c0628021105a 0x1c6414a81030e36 0x5fc31340578952)))))))) (q (q (q (q (q (q (w 0x7440e78a3704da 0x1f8405c8167106e 0x386072802101ce 0x8448e81151c99) (w 0x38600f891501c2 0x1245c28347073d 0xc1c08681d11406 0x34dc0898bb505ae)) (q (w 0x3a404083c7033e 0xe3c2548974821b 0x1ad437c8353082a 0x26405980b91412) (w 0x3a42f881130102 0x43624480e1021a 0x222c0bfc1151c45 0x38434d8a39021a))) (q (q (w 0x1d471140e180ae 0x43651c80571116 0x140214ac9eb12e9 0x97c2d588cd138a) (w 0x744302869702a2 0x1b440cf890312b6 0x2e423086f90daa 0xd4c30c80990166)) (q (w 0x76c19643078102 0xd0c043820d032e 0x1aa432f8903135e 0x1b9c37186e1172a) (w 0x192c16581910352 0x186450b8715091a 0x7c17a84ad063a 0x21e040838f09b6)))) (q (q (q (w 0x6a60e5866f0b09 0x91471481510c2d 0xb5c4ad861d047e 0x366419682110d42) (w 0x14fc2a381a903a6 0x136c30c890313fe 0x278a0d4ca391122 0x19cc0a8863306ae)) (q (w 0x3642d981cb0c76 0x133430281d303b6 0x1a94371875b065a 0xbd430c80210352) (w 0x136c3f5885f110e 0xe3c08685f11122 0x7c25683ef0596 0x2042fb8a39111a))) (q (q (w 0x8360cf8a2e81b3 0x36435281d50659 0x4342f886190352 0xb2c106838f05ea) (w 0x223400f84ad07de 0x36604085f71472 0x341c29f85510ce5 0x144427f87010e22)) (q (w 0x8440a882d711da 0x28dc6cc828f005e 0xa1c4d28d6f1126 0x364137828b0506) (w 0x12b401083ef0596 0x2041c784db003e 0x1fac44680870836 0x17c4448810d110e))))) (q (q (q (q (w 0x1d43d28a39041a 0xa52043ca390f02 0x223a06cc415071e 0x16c5ca83cf07d6) (w 0x1fac4468087041a 0x20430c87c710be 0x3842fb8c251472 0xc1c089405b8912)) (q (w 0x4342f888cb082a 0x122407085f7184a 0x1d464c408780b6 0x21c1c78295082a) (w 0x30942f8801f05ea 0xd4c24480e10bee 0x21e040810d00b6 0x21c3e880d90fa9))) (q (q (w 0x1224612805b06a6 0x17c407085f70102 0xa24627405b821a 0x3232043c0fb0a72) (w 0x132a06cc26d02ce 0xe3c50481a986a6 0x26405c86f90d6a 0xb4c04384ad01b2)) (q (w 0x43402d80f701f6 0x16e07080810be2 0x140c235835300bd 0x240c7128151004e) (w 0x20842c784cd0dc6 0x15c40f8081104a 0x3440708c51095a 0x16c00f831d175a)))) (q (q (q (w 0x17a043c1130be2 0x17c441281a9173a 0x2643fc8821071e 0x207c62884ad010e) (w 0x7c18e808100b6 0x31e202dc0e100ae 0xd4c4ae83b91662 0x33ac062876d13a2)) (q (w 0x122404c80bd0156 0x8441b89150102 0x2e1c0fa8012810f 0x2041e380070226) (w 0x136c28c8b528027 0x8d41da81b306f6 0x140430386050892 0x42408584790a06))) (q (q (w 0x197c36489030ea6 0x133437386e31276 0x42604083530c32 0x422085c3df0d09) (w 0x59c59380c5168e 0x1f7c41c89d302a2 0x21c0098021105a 0x36343df89151072)) (q (w 0x16c3f884890042 0xe3c00f80e10bee 0x1322009c0570102 0x20f450d875d1266) (w 0x846c680810026 0x17dc02d87f10912 0x1de2009c01f01c2 0x20ea02bc11b1bf2)))))) (q (q (q (q (q (w 0x4e02d80210026 0x44a02dc32f1a21 0x284a043c0bb1812 0xa472640e1946a) (w 0x186a084c021146a 0xccc06a82d90de6 0x7943df8d8d023e 0x20430c84890472)) (q (w 0x152408480130016 0x34c2086c0211076 0x6a60058be5157a 0x186a0d9c8ed0665) (w 0x288406a872b1266 0xfac0d981d303e2 0x1efc41d800b0102 0x42408681a90232))) (q (q (w 0x363401080130bee 0x4c01084890232 0x7cc6f9897081ab 0x842fb80d5107a) (w 0x239a06ac1090026 0x36fa086c00b0a4a 0x20f42a481191b1a 0x42406a8511021a)) (q (w 0x4c2fb80810912 0x385206ac0211076 0x4c0108109823a 0x179446640d581aa) (w 0x4367258485146a 0xcc03789a70c71 0x150c2bb86070032 0x133424687f514ce)))) (q (q (q (w 0x26a44ad83cd1602 0x1bbc361893b0e1e 0x186401086ed0de2 0x1dfc2448119184a) (w 0x17dc1e3811f0ad2 0x2041c784eb0026 0x43426481a98a92 0x309408e80810a22)) (q (w 0x122400985f70232 0x30942a48dbe8367 0x17dc04084890232 0xa142f0420d8026) (w 0x233438e895b05ee 0x36fc0ef8a350dde 0x25c242847f0906 0x1f443c58e4b0c36))) (q (q (w 0x47408f8081041a 0x4c2fb8119184a 0x83204bc1b30912 0x18643d784d70352) (w 0x122408c8c25023a 0xf1c08f85690efe 0x25c00985f70102 0x2040bb878a812f)) (q (w 0x12320bbc013023e 0x6a61c783cd15be 0x2334298805b12e1 0x6a4456810d1192) (w 0x121423b805f146a 0x24ec361811d0102 0x2c30c84d70dda 0x25c040817707da))))) (q (q (q (w 0x3542448119184a 0x1fea086c5f70026 0x5de09681311a0e 0x1f0c3b880310fa1) (w 0x1864010810d0f72 0x464612811f0102 0x43624480130bee 0x32820c2c18517f5)) (q (w 0x2f5c4b887b5146a 0x66c5fc899d00b6 0x1eac3d881f3039a 0x17dc06a811d021a) (w 0x2fe2009c0970026 0xa845f1409787ce 0x350a086ccd100b6 0x139400985f719ea))) (w 0x122404b8c6f1332 0x4bc11d0bee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1581239),(7,1026919682631073931),(8,1139547611097325760),(9,8389353535),(15,12885426239),(16,516155),(20,12416393279),(24,21269818378194717900985311825171283985),(26,827043686533867342118183862342),(29,4908912642392955575482632607612978),(30,136349912072220),(39,111611974123661),(40,111611974221965),(41,4888573282713417055802934101672075),(42,454635022720153215127120197213664087130129),(43,106392335004003905233870906),(45,1026926830597660840),(46,9150666050926625734784),(47,14362787926),(48,72543260780689007853240461),(51,7160007532965636818142349983236125),(54,1572993),(56,916177787583101432530488442964),(58,102816619372607),(61,126456119214201),(64,639039),(66,8929174493463661822102),(67,981902929220288647),(68,386577386038315655714612651900768574742554),(75,614091104387465880106634813531),(78,136905372786805),(87,1089973376687218823),(91,7932924208294927843466),(98,14362820694),(99,819741454247182390),(102,8523413693231168536710),(105,576529477887721534),(106,102262970736703),(108,842273747578871958),(112,6826115045977733816383),(118,707150362641645626),(120,623994323392716799523829579835),(122,1134987379708313724),(128,139104932995265),(131,891425031574052344718489354278),(132,136352395378746),(133,132498466873425),(134,72844901917263758548598937),(148,80273610948643),(153,91819019944070),(154,94018043199622),(155,842273747645841542),(156,124804368777350),(157,14905419600110310195234),(158,7342742365850772844723108072390698),(159,95117554827398),(160,99515601338502),(167,194621209362531),(169,1630361895557537869),(172,247604330274300416515931127814),(173,1324114368224616454),(175,16174620807),(177,1121499123834757255),(178,1040455771018895529),(182,8929264587448522490039),(183,1035927981128999046),(187,199017712181283),(191,126454374121559),(194,1049442629576949929),(197,1121528813870252208),(198,9150666051479267647654),(199,128102769434758),(203,1612345298024603689),(204,32040223802813787805122570),(208,102266125508746),(210,6368939089060312379133258705018920),(211,30225396254380090508771338),(212,856755460424002859205160206415),(214,1116992773347090489),(220,66497856833793073716871316),(224,1121528813870252205),(226,71636972226331059042861204),(228,74962256181087484129280062),(241,277328793864097631546246447120),(251,1139543209829400749),(252,76171514208777561468960913),(256,11585118260682304167978),(258,1089973376754573481),(259,279804675381591002585202180125),(263,52174511276858908223245567086349860904),(268,102816686727318),(270,133602945056915),(271,38689869393186286123597850),(272,1089973376486105234),(273,1089973376620322962),(275,16241401970),(279,136351656894518),(284,106115221528733),(285,981902926401323098),(295,131957033328807),(302,9298280541963484111024),(305,37886791143605540932545076570524688534),(308,1116995522328051832),(319,74959156763271189135605788),(326,2434136759790973803798492227059736),(327,102816686727334),(331,12765664862997775466522),(332,1135026961186938955),(333,14429773959),(336,1085473625686319257),(341,9187505471138766872729),(344,1116998273120780440),(346,1116994424628682904),(347,104580127104928642834628634),(351,1012665177679242374300435759121),(352,1414163272303001642),(353,1414163272303001626),(354,1414163272302936090),(355,105563384447004),(356,1414162721943142426),(357,131953946189936),(369,1080978823225868465),(370,599232500292500697545736077446),(377,13577366650333239451665),(380,1116979029653635192),(381,2515266397298923014271456770277404),(382,38690090848684714022649873),(383,596758433233301089616807837752),(384,16175128745),(390,614088083290528070233075409035),(395,9150449853955188408377),(397,562985691509047338),(399,139101174431917),(414,14794739153262386675778),(428,247614002861602096447494873094),(429,14352026303791855362054),(430,1040455773166624934),(431,8523422703179605336209),(432,132505044328583),(437,127008761372807),(439,2332724718724998253256490438705158),(447,9187573055923462791344),(448,9150666030035837517881),(449,1085487920612253835),(451,8597088063039091163284),(457,1040455771153162409),(458,1059731987519132603201716969498),(459,4103505916690493054526937070523963172245274690),(464,130305953980587),(467,1121528813870227632),(469,13429788193594314154028),(471,792356585627693820366958329911),(472,114852675792881974466011165),(475,13893214406),(478,9187568539678109270162),(481,132506722214096),(485,1135044011469906035),(486,12322906976431257542726),(488,12322934004626561294350),(489,1504245711217672206),(491,8929160991461878939726),(498,136905372475561),(499,16174768301),(500,68724845953053),(504,226506979254320),(506,74962330121229603585056975),(511,1026937277300465809),(512,139104932995150),(513,14429634631),(515,563013731203137596),(516,1121528813869965393),(517,117112015798416),(518,1026921332435452076),(521,73148535446330701119840422),(524,14698070155),(526,12470404365078758055954),(527,563013732344234046),(530,11806461178467313852433),(532,8486466157489234174016),(533,120410953146515),(534,16309215379),(535,1035930176594927674),(541,16644751517),(542,2028471242300489109506482273075206),(546,1441835),(552,111829918476942290041921591),(554,9003002017000365203609),(560,1540278906820018198),(566,13624541323),(568,14942407690241069121602),(572,100949254004974105169363023),(579,297135835747199956538173702168),(582,1558296054712647754),(583,38689020838450347584864282),(584,1558296054712647706),(585,1558296054712582170),(586,1558295504352788506),(591,128455231085861850963198000),(600,15052993575241854238749),(604,2515266406971510306941989988876316),(606,1026942225773822109),(607,1139536064882999453),(608,75264524642111064458494120),(610,981890282352779328),(611,871585959134056323021737558103),(612,193521630543951),(613,34760011924705551143452694),(614,12765628834750780792858),(615,911196412064140109638250856502),(616,15369437304),(618,1139547611097522345),(619,193522637176912),(622,8523364152535823220838),(623,108211921663782136115421222),(624,1982691),(625,1884387),(626,9150634519133775331466),(646,1044962121573064870),(650,203417369329699),(652,2454431560583041301546289728946210),(653,616568195162869804197345689739),(654,2535600816102142132265419658395682),(656,297137347494716231541116469282),(657,13282196226605859799080),(659,1085494518957547718),(665,927844335696650318),(666,1117020816129196200),(667,9150666051479267508390),(670,63145347830456800377835441619514777626),(679,963884131992952971),(681,9297807599673260122161),(682,133056410607679),(683,4237315833064222388369022851401518292576829506),(684,1080983767806247005),(685,1121528814205984941),(686,8560329705974331482318),(688,7627107077052457967525339045756980),(689,138554573168812),(690,131957301805227),(691,138554371711148),(703,15906513073),(711,1035927977571672118),(718,916148777569752264776211759154),(720,134704335896755),(723,945861487347548281),(728,10201538666),(730,13724918087124272185396),(731,1010270902270517682980094640178),(732,13724936103172250435636),(733,626472924550613973657986908360),(736,8966135550450710536373),(740,1135043461982863572),(741,1117027414004367540),(742,9298262528113656627335),(743,1135043461982617785),(745,986406528176316550),(749,103367400792108542871592982),(764,38689611206323248063561770),(765,599228873072216347671039295514),(774,7895909108660830863422),(777,139104396050625),(784,4612208498113751253054),(786,563009333223759931),(789,1441187619047702576),(791,1558295504352665629),(792,11806479223652350386231),(793,14351864145614343323654),(794,1035945575932575878),(795,58035265461062774004326464),(797,14315123789751604543522),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,1117010917974007872),(802,1080985420496978064),(803,1117010367413059752),(804,3547451),(806,132504976629838),(807,3350799),(808,132506990543021),(809,114363102224523),(810,3186971),(811,927827291252809756),(814,3514653),(816,14499591230488700059682),(817,1117012562409136157),(818,14794739135668052885538),(819,133603548438592),(820,3187043),(821,8929260065150619615282),(822,3186983),(824,3350823),(826,15503908999),(827,1089968424253653008),(828,9335174032310597722319),(829,1080949132585992285),(830,136353804640407),(831,111829881547431942942285874),(832,14430101639),(837,3547447),(838,1121529913448865973),(839,11843327642267988451354),(840,3416379),(844,66497856824778177679360139),(846,1035908187906162790),(849,12765628834200420999194),(852,3547457),(853,3187015),(854,4722875446807511941168),(855,12282183815),(856,1630361895557636173),(857,14942313105852063088706),(858,1089951383434608754),(859,15052993570294320398402),(860,1080944184179867760),(861,4722888963653842223154),(862,55497419007054343473973257905663180870),(863,4169446095851568455709),(865,3383631),(866,9150512907648506642489),(867,105563317805120),(868,3481935),(869,3514703),(870,3187027),(871,113812742561930),(873,3449175),(875,3514711),(877,797207507151323195),(878,1085497268139204777),(879,3416411),(882,3514715),(884,13318999609771288756258),(885,702641815480746012),(890,1116972981198831736),(892,80273610948714),(895,16174817450),(897,3449191),(898,626472622171585122908306514120),(901,97315168198715),(904,3416427),(909,127006143864895),(910,37783101318056363772248104),(912,11806479192865622130736),(914,856720401243530424248489656346),(915,138549002207256),(916,7896143326083057901707),(918,8929260065147532607526),(919,3416435),(920,1932092074401251350),(921,16644497562),(925,8043735295270132564114),(929,837770146542215306),(931,12322934006825852985414),(932,3449209),(933,4612208498113751007292),(934,34346715893769085416363877286143451656974466687010),(935,113812004331655),(936,11585118278274758623261),(938,4612231017210392854588),(939,114857251112359800593064001),(944,576496490592567344),(945,3383667),(946,38690238400125902631952432),(947,28186771518),(948,28455206974),(949,28723642430),(950,16174735529),(951,1666464917665529957),(953,470992670922397623931455498365760291864602),(954,130304208887976),(958,102816619479190),(959,131955220938833),(962,13893034119),(963,1089973376687194247),(964,8657961066),(971,133051443986456),(972,684627416971264024),(980,16175112385),(989,11806492703664504242205),(997,8523413688831846957207),(1006,819735405792378934),(1008,837749804301860922),(1010,968379483135492160),(1012,927821796849270862),(1014,963869287847886934),(1016,1135009371148263485),(1020,126456388042891),(1022,38689574245281106435366974),(1024,132505983885488),(1026,4462655056206179551408873255616652),(1028,1135012669683376192),(1030,1135006073687965820),(1035,74960485185570012660121622),(1048,1085473074722341016),(1134,1504246261309063238),(1135,12322934004626561294410),(1136,8892380109250009637034),(1137,1837523629387644994),(1138,13893189833),(1139,76171219002299195661418678),(1140,3383655),(1141,136354878128230),(1143,1085470326815826055),(1144,136355549216880),(1145,113813212446865),(1146,316944992623171196288982704190),(1147,9187523489386238115992),(1148,70374918848574),(1149,2892091),(1150,1080990364070625361),(1151,4612194984014522048541),(1152,2028448957264014187371642338213922),(1153,3481959),(1154,38689869460746876463071270),(1155,59822521210098784730594229708680224808),(1156,4722848421910810181674),(1157,74962256293719262832951494),(1158,8929264587446643253417),(1159,4612194984016132833342),(1160,1035926881885814886),(1161,8855301932278463569979),(1162,102266795728959),(1163,193521630543889),(1164,124523824041323385426788400),(1165,8043712770668483002454),(1166,14429905050),(1167,11437526296992653131814),(1168,4612194984014522073136),(1169,108205650081569638412247110),(1170,118211393167510),(1171,316932297389292601654705995802),(1172,1121528814205984944),(1173,127558852821175),(1174,1558295503815794717),(1175,9150454357005060964520),(1176,11806492703664571375664),(1177,3514721),(1178,3449143),(1179,68723839295536),(1180,864771402066083904),(1181,3383643),(1182,2892123),(1183,37782879876059936313393181),(1184,4722875425365827223569),(1185,10336018567),(1186,1035933475129811008),(1187,2028404386284037923462673126735878),(1188,14698070163),(1189,11437499272096421175334),(1190,3383607),(1191,38688024552122086167093270),(1192,125908511481958),(1193,11812577419),(1194,22482518078),(1195,127005875388566),(1196,136353804632118),(1197,3416445),(1198,125356406571176),(1199,1135039612819472588),(1200,777492238729148972721857060906),(1201,14315123807345938333762),(1202,120410416349248),(1203,127008023109782),(1204,337590351005718272780062162434310594281520),(1205,102814740168794),(1206,12550586507),(1207,15503540359),(1208,132504104698040),(1209,136352327991360),(1211,1135013220848730224),(1213,12766115255396441219098),(1214,1134992875118633051),(1215,136351656714294),(1216,2941271),(1217,15503646890),(1218,123617277192009961460531234),(1219,38690238422643900768829499),(1220,1085492866602918065),(1221,8486340029205837258813),(1222,8929061886975671803965),(1223,12550717579),(1224,1961690084242164264965058131417394249605757888512737509410),(1225,864793938631483456),(1226,4422040697331161645130067583959062),(1227,15637807273),(1228,12550799499),(1229,9335169526511208628397),(1230,1908905),(1231,9298122869241979469886),(1232,16644964481),(1233,16711983288),(1234,102816686727315),(1236,3481969),(1237,131955691233424),(1238,1441220604597854264),(1239,3449203),(1240,136901882740917),(1241,119860660584586),(1242,9298244482376448442537),(1243,132506990542993),(1244,11437733490063571353655),(1245,16711614569),(1246,138554371571884),(1247,1035939526940385414),(1248,72846304045475188767383691),(1249,1135044011537268948),(1251,4722884429266077171738),(1252,1085464827445575824),(1254,114363102060679),(1255,13651153631026661179442),(1256,16174653579),(1257,12483608714),(1258,9799024774),(1259,1116976274834137143),(1260,8855486620552029077654),(1261,76171218835662161023672476),(1262,127005942538390),(1263,968388282986971275),(1264,102816619479187),(1266,1080966725309087856),(1267,1085492868750647503),(1268,118207634555014),(1269,1261591),(1270,8043325401174595018807),(1271,100616790794378),(1272,1090003058870067217),(1273,792356585627828932756778762288),(1274,119857035821084),(1275,35738087718941),(1276,981851245260513335),(1277,13651108582383788974135),(1278,1878064273109434418),(1279,3481963),(1280,1548461),(1281,1392809),(1282,12483608731),(1283,11585073225236054728730),(1285,8892272009662463967384),(1286,1080969475833340048),(1287,1121528813870399654),(1288,35737819283481),(1289,963870386017198219),(1290,827042477460455760500823244872),(1292,11437733460926311882774),(1293,14020088508102268911676),(1294,1116998270905163831),(1295,8855473096552094556231),(1296,13577366650333239574576),(1298,127008023109834),(1299,1035945575932190859),(1300,7084252354570109820987),(1301,136904701305013),(1302,1049453076279640231),(1303,100615649837142),(1304,100616455241779),(1305,1116998273120706712),(1306,14429921343),(1307,101167351873674),(1308,118210050842687),(1309,113809856536715),(1310,1121530463741853896),(1311,9187559518182183141515),(1312,921139219441970303187357696050),(1313,15827788350986566361114),(1314,1121528814004461749),(1315,9150620994039631102016),(1316,1094477526070509718),(1317,133605361377430),(1318,16712106153),(1319,986393881913376832),(1320,102264782643258),(1321,616566985867709920896671531068),(1322,562999986703908926),(1323,11806479192865823457309),(1324,963870387292274827),(1325,13356005721448725102666),(1326,9187505486533338923147),(1328,8523422681736376803474),(1329,1558314196654440474),(1330,11806681889483872780344),(1331,24294293571),(1332,1657386792527913033),(1333,4722645736836559159318),(1334,1657386792527921231),(1335,27918336062),(1336,6862895922688219889713),(1337,1067478470241149130),(1338,61811698261949137306118874455045791796),(1339,1116998272919207993),(1340,576493191252230170),(1341,9039994587088701407367),(1342,136905573720217),(1343,66524816007216),(1344,1035946125889749192),(1346,1080981572138762321),(1347,8597218683924583366790),(1348,13208413754460270772294),(1349,1392679),(1350,136904701657257),(1351,1135043460169924701),(1352,1089968428213485680),(1353,8486466158038588162219),(1354,8560329705974331457736),(1355,127008761307271),(1356,136905574195431),(1357,1080992019110232231),(1358,1080977173152145472),(1359,11437499272096421175318),(1360,1049444828667314345),(1361,9150670557827808288944),(1362,127008023134415),(1363,1121528814205984976),(1364,1860119699494273138),(1365,1080966170586767418),(1366,104581381537576550012780570),(1367,981886983818403975),(1368,145657470096019569166547312004427082432546),(1369,133603012305043),(1370,93694149376116759298514966),(1372,916151800548492188689950965810),(1373,12322888955985366491143),(1375,136905372598441),(1376,297137347494756763937762803746),(1377,9298140883638609731611),(1379,9187505475537685840044),(1381,1666466560019808338),(1382,2434166482744992868098160277864488),(1383,13577366650333239771215),(1384,4612194984014454964272),(1385,14429634643),(1386,16711614581),(1387,16711065657),(1388,114857139918467956908458041),(1389,114856808282398596600119356),(1390,8043645156748004098096),(1391,14429085767),(1392,14430126233),(1394,1089990971021230278),(1395,136355549028477),(1397,916148777569752264777151397938),(1398,1121523315976626377),(1399,119860660609162),(1400,132506990485703),(1401,132506990485680),(1402,118210789040281),(1403,1504253408134668358),(1404,8296332496021207130562548075782162),(1405,127008761258150),(1406,127008022642823),(1407,188022327369750),(1408,12322906976431257542670),(1409,1089990971021205705),(1410,136904768422005),(1411,136904767873081),(1412,108203325485551235583762502),(1413,7600923335263932358715),(1414,8929061901822569136274),(1415,16712106041),(1418,136905574121529),(1419,401447),(1420,83572548100112),(1421,76171514204273961842016477),(1422,1135044011537342665),(1423,136904768495769),(1424,111833681617250121631350834),(1425,1441220604597854256),(1426,1139547610493149365),(1428,4722888963654916128830),(1429,1121529914053157045),(1430,111229698818183583326920775),(1431,842273746773524627),(1432,136905506611381),(1433,1117025214578606253),(1434,136354072821850),(1435,1035946125621264467),(1436,11806479223652350410805),(1437,8043645190834743615543),(1438,1044962122311327951),(1439,106392556324398745244098624),(1440,9298280542513911357651),(1441,1139547611030405333),(1442,9187564041576040202424),(1444,921139219441970303187357958226),(1445,539785383180784841570579202064),(1446,1089990971021189321),(1447,123616834470152191827386402),(1448,13208413748962376736809),(1450,517250467903357363642553964616032482558018),(1451,133605092679827),(1452,1135039612819472587),(1453,7084369463005371957271),(1454,1414190210337841178),(1455,127008023118031),(1456,59485062437019639940397353020015870024),(1457,100617260572735),(1458,138554640031945),(1459,13355924648406880313355),(1460,4722776346173823598621),(1461,88860217178770492046499846),(1462,1135026962529230864),(1463,12550799533),(1464,139104932528309),(1465,576493741612023834),(1466,1139525068826968235),(1468,136904768495785),(1469,13761568335255637671942),(1470,106115220611121),(1472,8929061902373466046630),(1473,12765561280206010277917),(1474,1026919682631073959),(1475,11812429963),(1476,100065289355292),(1477,11806492703664504217625),(1478,819754099772031030),(1479,13651153631026661310546),(1480,66526628151358),(1481,1121514516997619865),(1482,16174629009),(1483,132506789224614),(1484,1085495618804932817),(1487,10336018579),(1488,14698094739),(1489,126456052400262),(1490,13356056711),(1491,1558330689396105298),(1492,16174596241),(1493,127558852821161),(1495,1049465169229701254),(1496,1117024664621293736),(1498,102816619585687),(1499,9187577553474702426318),(1501,118210788909194),(1502,1080983771161509969),(1503,576510785451704349),(1504,14698602643),(1506,98416425255046),(1507,12550717595),(1508,1035930181091680390),(1509,9187505475537887166636),(1511,9187573055923462529205),(1513,7859137233648148988040),(1515,9187505475537820057768),(1517,1089970077414260850),(1519,1135044011469701289),(1521,1026919682899542184),(1522,6863008549519725232191),(1523,1121514518809747640),(1524,981886985562701887),(1525,837768498281513018),(1526,56826413423925238221193362),(1527,102815814008966),(1528,864790096045736000),(1529,7084391996402309595200),(1532,1135039612819210412),(1534,105565666361408),(1535,14362787865),(1537,102815545606278),(1538,12550611091),(1539,8043645166094993940544),(1541,16174653606),(1542,995415378779332754),(1543,16175112241),(1544,12685107376),(1547,127557711626392),(1549,1139547061341700269),(1550,1515689),(1551,105563317526592),(1552,138548934844507),(1554,138553096110173),(1555,102814740267142),(1557,136353804664890),(1558,12483747975),(1559,105565600006207),(1561,828762946549137542),(1562,837755298839748666),(1563,1441187619047702584),(1564,12953428138),(1565,1116991675178483841),(1566,136351924568089),(1567,118208708395143),(1568,56826413423925238221193367),(1569,14429667475),(1571,14429667463),(1572,6936818044362321772691),(1573,968374534997622918),(1577,127008962691278),(1578,981890284097585215),(1579,1135012671428460607),(1581,15503589511),(1582,11812397191),(1583,828762948696940715),(1584,1585335795895197713),(1587,9335174027362191507637),(1588,136354072633434),(1589,73148498570860252624437448),(1591,16913465473),(1595,127006076387463),(1597,16644243543),(1598,12685017261),(1600,73147945024407458219982998),(1601,120407731691654),(1602,117660630319168),(1605,16644751512),(1607,117661569843278),(1608,9187564043223428407462),(1609,1049465171444646094),(1610,2040037),(1611,10201415767),(1612,133051108442199),(1614,1080977172481056822),(1617,118209782366343),(1619,792356585258758943291015151664),(1620,13208386729564038815782),(1621,74960522106096258035064984),(1622,1049448126799470726),(1623,128106460790951),(1624,7342512083313423121744144143638577),(1627,1135020365459718225),(1628,130305752514731),(1629,11806492703664235683857),(1630,990912328102002771),(1632,9298086840439994327101),(1633,233104854622267),(1634,76171477306276163790143656),(1636,1441831),(1637,120407731650694),(1638,12349530250),(1639,1035927981665919110),(1640,16175112368),(1641,1859763),(1642,9298194954321929101383),(1644,15503646896),(1645,10537320595),(1646,8486484176286797348998),(1649,9298276032309361516649),(1650,74960522092585459421347997),(1652,1121530463808970936),(1653,12282159242),(1654,136905506594969),(1655,12987588794062849302586),(1657,125357279051953),(1660,1116991675178483832),(1661,37783101309046415067316241),(1663,12282183827),(1664,4612194984015730008106),(1667,13355924648408021327914),(1668,118209782366271),(1670,132504104665149),(1671,1117020814652858544),(1672,8412584596256037666984),(1673,968375087236792473),(1675,76171477310752275358351477),(1677,9150666051479267631272),(1679,1103514962096447634),(1681,1089990964980629597),(1682,576510785451679773),(1683,576510785250377754),(1686,7859263338288086687922),(1687,9150404784419448447030),(1688,136902151209129),(1692,68915671629080378624761991),(1693,106394622638973023098503260),(1696,6936818046012461760659),(1700,127005942538418),(1702,136904701386921),(1703,9187577554575019221164),(1705,4722884429816101527578),(1706,1121521114201645228),(1707,98967590600810),(1708,1026919682631098536),(1711,8486484121854260568154),(1713,1035927981665878150),(1714,133051108499570),(1715,102266393952391),(1716,1000293334991506301463919132706),(1717,96723363592932890121797680),(1718,102816686727306),(1720,871585959134110393705593700480),(1721,15975425339125202829350),(1723,14942425704639981224002),(1724,188030850195478),(1727,15053106169082238533698),(1728,19940793260981850140194676532354359330),(1729,6863017558368784269427),(1730,1324114368224616471),(1731,1117024664487215270),(1732,282280555275775397087943393307),(1733,1914089222441812010),(1738,76171514199765414411894955),(1739,1837523628649365529),(1742,221207),(1743,981898529428553863),(1744,1035947774955667626),(1745,1392689),(1746,68723839295538),(1747,27717009470),(1748,27717009467),(1749,132504104640691),(1750,576496490592534576),(1751,576496490592567352),(1752,136901480063142),(1753,1585337443686146125),(1754,1089973376687415465),(1755,139104932602037),(1756,136905506693301),(1757,18777373889420711876228171802628988962),(1758,9150454359204419666040),(1760,10884029392041627942946),(1761,9298239962829606625341),(1762,1012672735531866483567863734306),(1763,28992077886),(1765,111612913868966),(1766,16644751553),(1767,1089955232597753970),(1768,981886983817895994),(1770,136905372786872),(1771,133050638680092),(1772,2535548816574497813508442351271970),(1773,1094492919233421465),(1774,2434178864865653283477311055216692),(1776,13208332681419566997542),(1777,1080977168656080974),(1778,9150512902143969075257),(1779,74960116241692341310070841),(1780,1012665177679264895597375979554),(1782,1080962878159519856),(1784,594245071879327059109264850984),(1785,1135039612819316912),(1786,138553095700573),(1789,1026919682966642856),(1790,869262905857409130),(1792,105562847576088),(1793,16913399937),(1794,15200680128819680215100),(1795,981883686357368922),(1797,136353267515470),(1798,83572548378640),(1800,139104932520117),(1801,138555109343356),(1802,136351925338170),(1803,9298023770806375309376),(1804,1135020366264770638),(1805,1135039057962598493),(1806,127008761233591),(1807,138552827641980),(1808,127006143733910),(1809,126454038577239),(1810,12550717590),(1815,8117553796212875042955),(1816,1089984369185931345),(1817,1040451374582677639),(1818,1135039612752240809),(1824,7859263336086982803592),(1825,131955757875312),(1826,1080949682140225564),(1829,14362542186),(1830,117660227665978),(1831,117658214400028),(1833,133606837706953),(1834,571997215260455925765106925736),(1835,8486484144393913065499),(1838,1094501718279258295),(1839,136353804664895),(1840,138552827412601),(1841,76171477306277816681496748),(1842,9298276038363789525164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7344b8819b158d 0x334404b8bdf00b6 0x398a04bc11f0bee 0x23e20d9c1cd036e) (w 0x161c1ef8489184a 0x25c463782390386 0x343a0e1c0130bee 0x77e26b8d7107be)) (q (w 0x2e1c52c830d0225 0x8360e684e51732 0x232a108c0db0079 0x103c2c988e10b52) (w 0xb1424881910a7a 0x151c2c382110586 0x24ec4ad86050c0e 0x1bdc37686ef0c92))) (q (q (w 0x17dc6128c6f03be 0x83468741df8912 0x4740ef8e14841b 0x36ac1848245023e) (w 0x6cc71a81c317c6 0x37cc16c809719a2 0x358a0d9c5f712e2 0x31f40e681a1000e)) (q (w 0x37cc0d98bdf0a4a 0x25c00585f712e2 0x21c009860c8367 0x34a043c4890232) (w 0x21c0b740d38c46 0xf7c1548097183a 0x14940e681bb0b0e 0x6cc6688ac70016)))) (q (q (q (w 0x2b1c0e6819d13a6 0x21e0d9809719a2 0x16440d9c74114e9 0x8042a0831b169e) (w 0x192466189ff0a92 0x84170874b1b8e 0x845a781b28387 0x16446ee85748367)) (q (w 0x8042a0831b0386 0x192466189ff1352 0xb843a584471b8e 0x152431283ad0042) (w 0x77c1bd8ab083bf 0x24842ba8277075a 0x1aa466189a90e42 0xb843a584471b8e))) (q (q (w 0x77e2a486250042 0x77c0e984450385 0x2b9c45b886d100e 0x70e42088cd0ad2) (w 0x1aa40e182711359 0x842b48ae71b8e 0x17ac46d41c39082 0x7cc46983fb11fe)) (q (w 0x1f5c06d88a3088a 0x77e46688410232 0x77c3c881f10399 0x1b6c22241df8322) (w 0x21640368841057a 0x4c42a041df83be 0x4c46c4201825a 0x20fc2f985ed1142))))) (q (q (q (q (w 0x24b43ea42118042 0x8e608c87d4846b 0x365a141c323041d 0xa163b589331b66) (w 0x5f41be85d71599 0x200c191874c82fb 0xfec69242899166 0x228408c878f0faa)) (q (w 0x1e3a14ac5eb023e 0x26346d681e1022e 0x84415c829510ae 0xbac11c8856852b) (w 0xa5446c423985c2 0x182c08742398472 0x34073804b012a 0x2f6c2f085c3199a))) (q (q (w 0x9e441282051c22 0x1e3c0f0832b0f66 0x12e1088da70d3e 0x2ec14acc991121) (w 0x2ea44e442a99b9e 0x2d414a42bd839e 0xa566e782a90d6a 0x2f6c52285070a69)) (q (w 0xf6c4e88b6516b2 0x45c3ab42a987b2 0x23441fd878f0cee 0x23e43a983df0552) (w 0x236445084a91b4e 0x263c50185ed0be6 0x67c1138211039a 0x248446c42a9852a)))) (q (q (q (w 0x8444cc81d30bda 0x21fc14a88d107d6 0x348c46c42d38552 0x38c42f685f311f2) (w 0x84446582d3172a 0xaa414a819f044e 0xaa61948856852b 0x2fe204bc1f3012d)) (q (w 0x5ec2b042d3838e 0x6ac17082db0c76 0x1d9c53f8daf0e92 0x1b410888b31006) (w 0xfa217bc73910ae 0x32b2183c21107be 0x1ad42c580d119fe 0x194c65c802716e6))) (q (q (w 0x20fc0e681cf0322 0xca61ec83db044e 0xca40e981f30551 0x23446e386a9060e) (w 0x1f5417582270422 0x3812154c8d9107e 0xaa425b88cb1552 0x20fc3ea82eb044e)) (q (w 0x12dc50d42a991b2 0x151c4db430791b2 0xfa430383df1c62 0x1d4c18388d1096e) (w 0x236410888cb1b4e 0xfac1f44307844e 0xbac15483068653 0xaa646c883f0faa)))))) (q (q (q (q (q (w 0x3be07780f30d69 0x2dca079c2a50491 0xaa2183c22705c2 0x215c2fb82b90232) (w 0x12143cb4307860e 0xa2c3cb432d91ae 0x20941a1cb2511ae 0x171404680f2868f)) (q (w 0x9ec13c88d70f66 0xd5c2be834686af 0x215c0f781e917b6 0x235a1a3c1ff03e6) (w 0x92444885c508ea 0x1852046c08d1a26 0x235c2e2852f097e 0x22d404687b30516))) (q (q (w 0xd0c1ab882504de 0x36b41ab8825068e 0x7bc42b8bdb131a 0xae40e981f303d2) (w 0x2360ff821105b2 0x235c32082850801 0x4543d9828b050e 0x844459886b1006)) (q (w 0x324c23c8890850f 0x19e42dd84011186 0xa1c2ec88d70a4a 0x18542f585ab1142) (w 0x144425f83df1196 0x22d42c28af30b0e 0x1d9c3a4876b0d96 0x365c3d942878422)))) (q (q (q (w 0x43c0ed808f0c82 0x10145c3803f0f1e 0x29cc0e683d90342 0x22842fc838d10fe) (w 0x21ac40185eb0c1e 0x151c10888b51166 0x150c1c488cb0abe 0x263414385471196)) (q (w 0x8a404682dd0572 0x236453c8b7305b2 0x8443b489ff060e 0x4414588d68687) (w 0x17e443f81150f66 0xd0c6d685eb1142 0x263414385471196 0xb6415c832105ba))) (q (q (w 0x29e404682290422 0xa1e18388d916e6 0x359c0b784f9029d 0x151c2af81cf0a82) (w 0x128c47c43439196 0xd0c2c3861507be 0x15842d587390cd2 0x1d2430985110bb2)) (q (w 0x8443b489ff0ece 0x9bc08088d70016 0x215c46c8971183a 0xb64114808d050e) (w 0x236415c8b7314f2 0x2242046c227060e 0xa2c3d98d1308ea 0xd5c4128e1111ae))))) (q (q (q (q (w 0x29e46d681ff04de 0x2f6c49382d9131a 0xc1c46c82b90422 0x8a642b806d03a6) (w 0x24642bc89bb11ad 0x36b4137872307f6 0x2aa4036821110ae 0x23446882b9050f)) (q (w 0x79c3c7806d03a6 0xa1c3c742298452 0xae4036822903da 0x8a60e9808d11a2) (w 0x1acc46b851f0275 0xdf42a38b5d18ce 0x11042bc85770a22 0x1c8c1f886490946))) (q (q (w 0xfec5548dc711f2 0x22cc4358803044e 0xc1c46c82b90422 0x19dc0e9808d11a2) (w 0x7945ed82250642 0x8e2114c22903d6 0x2dcc16c833304de 0x8a604688d10452)) (q (w 0x349c11cc5eb1141 0x326423f84831322 0x215c459886b1006 0x23441088da70d3e) (w 0xa1e46c84850186 0x1e5a145c29f04cd 0xb7416d898d050e 0x23418382b916e6)))) (q (q (q (w 0x8a6113822910ae 0x215c33b81f313e1 0xc1e2c488d0850f 0x27721a3c23712ad) (w 0x11c4d943578156 0x11c577437b87ba 0x2b921c6c3710c6a 0x28541a684f91686)) (q (w 0xe7e244838f079a 0x3074068891d02dd 0x93c1b285e50452 0x21fc340837b039e) (w 0x20fc0e68191073e 0x235c4b186ab0bda 0x326424284831122 0x1f5446581150f66))) (q (q (w 0x12a425384ab11b2 0x1b24459886b0912 0x84447c84410ed2 0x8e4114c569044e) (w 0x93e08a8c988473 0x26143a582311b5d 0x6e40e6439f969e 0x17345ed82d901de)) (q (w 0xa9c22988910e96 0x270c64c85ab0486 0x128c58f85dd0bca 0xfa43ea82291142) (w 0x35fc1cf88570a22 0x5ec43588f906fa 0x369c3918a21121e 0x89c465823911b2))))))) (q (q (q (q (q (q (w 0xcb440188b30422 0x8e446c83e90faa 0x4543ea41b98422 0x8e615d891e8453) (w 0x17ac45084ab0451 0x23e446b84850f66 0x18fa114c2270422 0x64404680dd01be)) (q (w 0xdd400c81cd0d6e 0x129c58083cd107e 0x200c2f588a10bda 0x100422088b310d6) (w 0x23e43b486c90452 0x6e446882270422 0x14946ca408d9196 0x5e40d7828281bb))) (q (q (w 0x26b449b85ab0c06 0xa4c42b85e105c2 0x73c0b7824b0016 0x22cc5ed81a1000e) (w 0x1a446d387530d3e 0x64441f821114de 0x2eec12788908453 0x1c0c0a88501069a)) (q (w 0x93e10882270ece 0x6742c28511039e 0x2f7c2f982290376 0x6e446883e90faa) (w 0x23446c84a91142 0x230c113821111f2 0x114c0e24229839a 0xd2c0778df317f2)))) (q (q (q (w 0x316c29289291532 0x22d458e8229074e 0x1f540dc88d10946 0x236425488a107d2) (w 0x89c10888f9011a 0x23641f487d5065a 0x1472046c211011a 0x2f6c2bc8577044a)) (q (w 0x7cc0f281eb11a2 0x3be0e9886b1006 0x215c3b08dc51b59 0x21ac4018d7f01de) (w 0x11046d387231166 0x120404681d311f2 0x1ea077c2270422 0x11ac4ee826b004e))) (q (q (w 0x209413780b10373 0x2340e98a7f1b5a 0x12143d984751122 0x20fa0e2c2270422) (w 0x17b43ea88a11a4a 0x71442b81210bd6 0x12143d980ef11b2 0x26ea077c22711ae)) (q (w 0x23445ed85790546 0x1c8c0f981e503d6 0x74c11382111b4e 0x2f6a0e2c0ef011a) (w 0x14440c485791522 0x7960e98b710bca 0x2c8c45085f3107d 0x9bc0f288d90952))))) (q (q (q (q (w 0x3bc0e288571b5a 0x1a7c47c808d03a6 0x8441138da70e46 0x22441b38a7a811b) (w 0x261406788e3031e 0x209450882770f66 0xfcc11e824704ce 0x2f6c2f085e50be6)) (q (w 0x7a40f7878f1c62 0x22cc435880303ea 0x36b41378761011a 0x1a7c591883f052a) (w 0x3be10882271b4e 0xfc45aa85491195 0x1d4c459886b11a2 0x8441138da711b2))) (q (q (w 0x71604684d306f2 0x161c2d58547083d 0x9bc1ef80ef0bc2 0x134c10882271b5a) (w 0x23642e881c5011a 0x22440dc882481df 0x3bc46b847514fe 0x20fc14a8dad04de)) (q (w 0x369c34f88d91646 0xf62077c211044e 0x17b407741b98712 0x30cc4e888d0838b) (w 0x45408b80b30096 0x12e0a48b8102ce 0x2ce4128a110f2d 0x359423a80b11121)))) (q (q (q (w 0x8140258bda83cb 0xb640f288d71c22 0x26340778dad04de 0x12e11382110ec2) (w 0x144468f800d049d 0x17942f08b8104ce 0x8a64ee88c31c22 0x235c6b280af00f5)) (q (w 0x9bc02589dd0452 0x1d844c680ef1b5a 0x263405982270422 0x71410882270ec2) (w 0x5a404285a68097 0x794190878700f6 0xa22057c8d70bda 0x8e41a140b38ae2))) (q (q (w 0x16240e7899702a2 0x19a405988d10b0e 0x1d2441f82f705b6 0x1da44ff8767126a) (w 0x17dc0e9832107be 0x1a7c412827b064e 0x2bc2f682111b4e 0x235c025808d044e)) (q (w 0xd341e483d6815f 0x1402059c38907be 0x150c05980ef9992 0x232c46181cd0322) (w 0x1c0c2c3818b0a8e 0x89c3b489ff0ece 0x74c04683df0422 0x7962a188ca838b)))))) (q (q (q (q (q (w 0x7341ec81910712 0x23441f5856f10fe 0x1da44ff81c50453 0x2341ef8211044e) (w 0x15c418341c583a6 0xf7c05781c50a22 0x2be02581d3011a 0x2cc0e6819103c9)) (q (w 0x844113876913fe 0x12c0e985870a8e 0x1444077808d07be 0x1c0c0c585891186) (w 0xf7c10882270ece 0x2ce02581d3011a 0x1aca077c169165d 0xfe41f9813b08fa))) (q (q (w 0x1a7c59c842503aa 0x5a403d41c59b4e 0x295c6eb41e582ce 0x73c0f2882504f6) (w 0x1e3c6d3869f03a6 0x236405988d7038a 0x89c046804b015e 0x200c43588b30422)) (q (w 0x27fc02581d30452 0xf7c10882270ed2 0x47c3c7404b811a 0xaa2057c04b10ae) (w 0x2b1c4b8805b0612 0x161c0e681bb0eea 0x2bc1fd88d1157e 0xa1c1ef88b50bee)))) (q (q (q (w 0x2be0258857011a 0x17ac09182351141 0x21fc3c783d90712 0x234441f83eb07f6) (w 0x2bc46c81010bda 0x89c1088a6f0dbe 0x12c42b808d07be 0x215c0928d64815f)) (q (w 0x2ce05788d70096 0x73a091c08d1c62 0x343c2c44125945a 0x2cc3c783fb11a2) (w 0x12c14380af0246 0x1622025c08d07be 0x2f44ab408d824a 0xf6448e80cc815f))) (q (q (w 0x28ac29b80b38b02 0x37ec0038043008e 0x213c48681cf13a6 0x2c270892b02d2) (w 0x11ec3cf412385a2 0xa4c148884910b2 0x2c0cf8bf3016e 0x4fc0538a32824b)) (q (w 0x2ca053c00b0342 0x63405381cf008e 0x941c981251256 0x387409189571a92) (w 0x73a059c16909c2 0x5a442782931bf6 0x13840918d490726 0x10c05941c58016))))) (q (q (q (q (w 0xe4c09281c5014e 0x48c4ab8d49004a 0x260c2708e1d02d2 0x336410a8988814f) (w 0x61c72e40b39a92 0x6d405381fd02ca 0x2c0b481cf1306 0x49623d88488247)) (q (w 0x596023879f144a 0x13642f78c071211 0x594423891d019a 0x7c03680070086) (w 0x2f3c42c819110a6 0x2fc442780b30522 0x260c0da812303de 0x2c0538169039e))) (q (q (w 0x2fc410a895713de 0x73c0da812303de 0x2c05381691306 0x2c0c386368247) (w 0x29c10a80ae82cb 0x2c0f381ed17e2 0x1e7c42c81250246 0x8546a481650526)) (q (w 0x2c0f381ed17e2 0x2be66c8123014e 0x1e9a091c0db0f81 0x17cc092c7b70026) (w 0x596010879d0bda 0x1d520dac5ef0095 0x16b43a541c585d6 0x8462f8804a83cb)))) (q (q (q (w 0x7cc6f98cab17f1 0x25541e642278016 0xb8456c89ac8453 0x12942538962846b) (w 0x8f6104831a8473 0x18b43da81010f61 0x91e31187b70c52 0x227a127c62d1045)) (q (w 0x11ec45142678c5a 0xa0e23084150f4e 0x2032143c62d0f11 0x188c46342898c46) (w 0x91e123806c852b 0x1b400586231051 0xbde22f805e8553 0x2102183c5a108d1))) (q (q (w 0x188c42143278c52 0x50c67281f6865b 0xd0e080800b0292 0x1b21c9c30b1875) (w 0xc3c1c943b5823a 0x17a4025439380da 0x7ec55086128773 0x18b441e41fb80da)) (q (w 0xf3e31687d28793 0x37b21ebc9470581 0x18b446043e38c5a 0x36c2f5826687df) (w 0x1a0c34882c907e3 0xee404f8209153e 0xfe60368119079e 0x2292202c2a307c5)))))))) (q (q (q (q (q (q (q (w 0xa8c14444118c46 0x101220bc06d054e 0x102a202c06d054e 0x20041a5811f041a) (w 0x2c15082430c2a 0x14d42c38cd112e2 0x17ac0fd858515e6 0x83603689a103e6)) (q (w 0x7ec10683b50565 0x1b44d089710016 0xe3c222854283f7 0xf6c343864d13fe) (w 0x31a40a88caf1296 0xc9c0e7804b0af6 0x17b42f486130bd6 0xa1c137800b12fe))) (q (q (w 0x7ec4b8854703e6 0x1b20fdc9a100da 0x30e4036420d8232 0x264255897a8567) (w 0x1a4c3728935153e 0x17ac16482670d2a 0xf3c1fc805f07e2 0x91c18f826f041a)) (q (w 0x4041278209023a 0x12c036800b03f6 0xf2415981910bd2 0x83603681fb0202) (w 0x34c41068db707c5 0x17b403681fb0202 0x836036832f03f7 0x1b44d089970c25)))) (q (q (q (w 0x99e0fd8393041a 0x165c2d589970bbd 0x136c1048693135e 0xa1c2708a8d07de) (w 0xb642f4804b140e 0x99c08083e3080a 0x1b40fd830b061e 0x4041e783f1041a)) (q (w 0x1b40fd831104ce 0x25fc080824e841b 0x836106806d0016 0xc0c10681010791) (w 0x834193806d03f6 0x7ee03681fb0606 0x7cc701420d98de 0x380a127c1fb00da))) (q (q (w 0x93c0e6426783f6 0xf941228288849f 0x7ec20b83330bc2 0x1b413381f3041a) (w 0x166a0dbc24f036e 0x240c39784fd08b2 0x27c12986870d06 0x144413783b5048e)) (q (w 0x66c19682090b0a 0x24a414a84db0552 0x7cc69882a30eea 0x6dc4b88417050e) (w 0x93c30c81fb00da 0x166a123c20d04ce 0x240c39784fd15be 0x161428886870d06))))) (q (q (q (q (w 0xaa40cd832d0412 0x1dd4494829509b6 0xa1c0f98d310546 0x93c0db8971082e) (w 0x1b4005824700be 0x91e0fd820d04ce 0x8241238cc904a1 0x66c196826f0552)) (q (w 0x7cc12781fb082e 0x186413381b712e2 0x333a123c20d00da 0x105c0058c0b0536) (w 0xa8c3ba892903f6 0x93c0db8d3112e2 0x834133806d03e6 0x17bc20880871c3e))) (q (q (w 0x1dd42c282470096 0x6dc4b88d310546 0x1b413381f3076a 0x1b6127820d03f6) (w 0x9a20dbc0ff1365 0x74c3b041fb92de 0xb641e38081039a 0x8360368dbd10b2)) (q (w 0x69c2a2838907b9 0x241426d834d032e 0x350437a802f119a 0x9bc116890313fe) (w 0x23146d687610ed2 0x260c0e9815102ce 0xae445b81cd03a2 0x2c42c83c70102)))) (q (q (q (w 0x1b410685f10096 0x9643458dc6834f 0xf1c04081d102a2 0xb5c0ff81a7104e) (w 0x742106c06d041a 0x1c0db42479b3e 0x7ec5d1820d004e 0x69e0e8820d034e)) (q (w 0x3dc50181130132 0x7ee12386f4836f 0x14241ed85811761 0x69c04c896c841b) (w 0x17cc0db81fb1406 0x236c00988a2834f 0x214c0f28854836f 0x2cac26041fb90b6))) (q (q (w 0x35442141c18382 0x91e036876a81ab 0x692127c06d0d59 0x6960bc820904e2) (w 0x99e1ce84bd1c5d 0x12a110c58d0441 0x16fc0254215842a 0xa262d4804a850f)) (q (w 0x172a14ac58d0b91 0x163427042a38b1a 0xace2d1804a8553 0xcaa181c5a50095) (w 0x1b4192430f80da 0xc962c684348623 0x12a193c06d0bb1 0x109c025432b8846)))))) (q (q (q (q (q (w 0xe4e2c68432865b 0x15da1dac58d086d 0x1b42b943c980da 0xf8e0368600879f) (w 0x15d21f2c06d0c0d 0x1b430143ef80da 0xfe603684d687e3 0x17d2202c06d0c09)) (q (w 0x163411144118b1a 0x86e10d804a8447 0x15e220bc5bd0095 0x1b4498441b80da) (w 0x109e2c689c28847 0x12a219c06d14d5 0x163457244359492 0x11260368da6886f))) (q (q (w 0x1d9a229c06d1b8d 0x1b4537447980da 0x1246036876888f7 0x12a25ec06d0ff9) (w 0x163458d44d79566 0x14762c68b0289c3 0x36a2033c06d00cd 0x1b4247451f80da)) (q (w 0x14c62c68b4c891f 0x12a29cc06d1715 0x163458645719ca6 0x15d6036894e8ae7) (w 0x2ca22bbc06d1209 0x1b447c457980da 0x164e2c68d168b13 0x1d8229ec06d0a79)))) (q (q (q (w 0x1b42b0459f80da 0x168e0368d248ac3 0x155a2d2cddb0095 0x1b45b9455780da) (w 0x16a60368cba8b4f 0x34ea263c06d098d 0x1b46a945bb80da 0xfd62c683f48b7b)) (q (w 0x35c22dfc58d1901 0x163455c45c980da 0xec603683b08b97 0x1cb2102c58d0409) (w 0x1b402e45cd8b1a 0xe56036839480bb 0xb92042c58d0109 0x163448642e58b1a))) (q (q (w 0x17062e0804a8baf 0x12a2ecc06d194d 0x1b4018442d885a 0x17a62c68b408063) (w 0x87a2f7c06d1b65 0x16346da421f80da 0x17d60368dac8be3 0x12a300c58d18d5)) (q (w 0x1b44e346039b72 0x181e03687ba8c0b 0x2422305c68d0095 0x1b42fc460d80da) (w 0x185e03688f48bf3 0x16720fcc1f90095 0x16341de459d8b1a 0x18662c68aea877b))))) (q (q (q (q (w 0x299230dc58d0cd5 0x1b435d461d80da 0x188e598804a8c3f 0x17ea312c06d1695) (w 0x1b40e445fb8b1a 0x189e0368b688393 0x36ba314c06d1281 0x1b417e462d80da)) (q (w 0x18de036876485fb 0x27ca31ccb570095 0x1b402b464b80da 0x15562c6855480af) (w 0x25a2326c06d130d 0x199c025465980da 0x1634036803a8cbf 0x199e2c6876e8077))) (q (q (w 0x1e1a142c06d0509 0x16340b646698b1a 0x19ae525804a82db 0x6ca1bfc37f0095) (w 0x163420941b380da 0x87610e804a8827 0xe7a337c06d177d 0x1634053439f80da)) (q (w 0x2ce059804a814f 0x8d2114c06d0451 0x704025406d80da 0x12e676804a8383) (w 0xaa11ac9131079 0x2406781830236 0x1f612d807d00ee 0x17845c980b1060d)))) (q (q (q (w 0x1dc1c34183853e 0x38442f2822100fa 0xb7c3164077853e 0x7cc12e897080fb) (w 0x24d423c42218202 0x9760c8860484b7 0xc1e05d8c3f1c49 0xe1e62a801318ad)) (q (w 0x212a18ec31d003d 0x2e1209ec851027a 0x163619283491a5a 0x334468881851be5) (w 0x50c4da418583e6 0x33445eb82268ce7 0x6144b88673023a 0x2dbc563467783e6))) (q (q (w 0x16ea33cc1f319a2 0x309427284490dda 0x28d433b86790be6 0x47c08e818512e2) (w 0x17b40f989990232 0x20640098828830b 0x44c3fc89e889cb 0x4c07a4677860e)) (q (w 0x19da11dc0b50476 0xa040db46798016 0x54416b81ff04aa 0x67c4cc87cb065e) (w 0x1a2c08989eb0476 0x139409285c90dee 0x47c005811d060e 0xaa433c83f50be6))))))) (q (q (q (q (q (q (w 0x16242f68211030a 0xfd43bf85f3184a 0x47c10882a90cf2 0x6de2f681850232) (w 0x288211dcc250b11 0x4c44f8adb16fa 0x9540d488a484ab 0x24ec3618a350102)) (q (w 0x256c37889a90dda 0x309411d83f90dde 0x47c3bf81190be6 0x233a12ac1850bda) (w 0x95433cc89d0026 0x1dfc08c85f30476 0x6160c285ed023e 0x137211dc4490ea5))) (q (q (w 0x35344ea895114ba 0x2d415484f915da 0x61408982110cee 0x6160058307036e) (w 0x4c2568a43048d 0x9562f680f4836f 0x137607b8307184d 0xc1c4ea4185830a)) (q (w 0x18b233bc4dd1886 0x11243a2468384f2 0x1a1e62587dc8d0b 0xb5c50089b11709) (w 0x96412b81ff04de 0x167c427897304b6 0x280c4b680ad0132 0x24740c285ed070e)))) (q (q (q (w 0x26640e985f309ba 0x19dc0cf81d102a2 0x294c50d88228d1b 0x12a4350865912b6) (w 0x208440c88290c56 0x25b4056868d1022 0xc1c0cf8ba30422 0x24740c285ed070e)) (q (w 0x26640e985f309ba 0xc440a46598cee 0x45c50687771382 0x20a417a84a90f7a) (w 0x1f6c40888211032 0x25b40c282b91026 0x2e8c4cc85ed0be6 0x2fb410882a9060e))) (q (q (w 0x137448e865905b2 0xc633b819f001a 0xc417ac25b04b1 0x196416c82d703fe) (w 0x17b40e8838702a2 0x25b448e80990be6 0x61426e8677033e 0xf7c5af80f08063)) (q (w 0x21540fe8921022e 0x214c018882b10b6 0x3c60a4814503a6 0x12b4175853d0589) (w 0x277c423418581b6 0x12a41fc83df07da 0xc461784490dda 0x3c40fa877b058b))))) (q (q (q (q (w 0x216c0188c2f1096 0x205c29288f681e3 0x20ac0da80990412 0x2152183c031015a) (w 0x2594423830715a2 0x216c617814501e2 0x3c60e988530062 0x7b60f681e7001d)) (q (w 0x33ec42a81ef060d 0xc46178965108e 0x212a183c1d310a6 0x7b43bd8307058a) (w 0x3c642d884f01e2 0x212c42a85490bf1 0x82453b81b506fe 0x11e449a825904ae))) (q (q (w 0x11c0a88a25108e 0x3c40e681cf0322 0x216c6178099015a 0x3c642980311056) (w 0x211c42581b70f81 0x259c06880fd01ce 0x214c42d80f10226 0x6de63b893881e3)) (q (w 0x1dec162c3ed0b11 0x6143e081170952 0x91c37284490ea6 0xc4415847b0d22) (w 0xc1c5e0884a860f 0x1f944b38847036e 0x216c617885301e2 0xb1442340f18062)))) (q (q (q (w 0xb161ef83f8836f 0x252a183c0e70225 0x11b44ea44dd84b6 0x74c2fa446d944a) (w 0x96c12b453d839e 0x74c5c381130132 0x14f40a8831d0bea 0x6b42fa4659863a)) (q (w 0x133c4fb8b888d1b 0x24741908031101e 0x1ec41f5824e899f 0x17d439184cf04f2) (w 0xc8448e8c2f0892 0x1e8c08980ad0062 0xc84288865904f2 0xbd2267c113015a))) (q (q (w 0x264056879d0412 0x27dc3ca4695863a 0x8a43e446978f3a 0x181458582df0332) (w 0x15a34dc321063a 0x13ac34d882f1ba2 0x24cc39182350836 0x68c12384490b3e)) (q (w 0x1a5c08d877f03fa 0x74c190831d0062 0xb642c6846880af 0x74c02b89d10b3e) (w 0xc1c06880fd170e 0xd340a886950226 0x9bc13c827104ee 0x14245d5850b167a)))))) (q (q (q (q (q (w 0xc8418e802f0cb2 0xc4006824b0446 0x74c02184ce80af 0x5440e781d106ba) (w 0x824292825b04b2 0x29dc3cc879d00ae 0x2d404c836b04f2 0x2f448a8321015a)) (q (w 0x82421940578062 0xdac02b86590fc2 0x245419080b50132 0x203a02bc031017a) (w 0x1a6212dc0210bda 0x17e440a436b8086 0x277a2c6ca25099f 0x17e40e788150afe))) (q (q (w 0x151c0a2858d02de 0x87a0a2c821000e 0x36c0a2805f0956 0x203c40c87bd0042) (w 0x104e0b48412828b 0x163624884db1b15 0x1966040887910f6 0x27fc2fc8d5f0a81)) (q (w 0x374467746958922 0x2474617811912e2 0x24cc2ed80c5146a 0x26438987170da6) (w 0x10c30881131a0e 0x10444198839085e 0x840dd81910342 0x1c4c36985da8d2f)))) (q (q (q (w 0x4c2a188c7112a 0x11d44514699871e 0x13f428884270d37 0x136c2a087130e06) (w 0x1a64442889b06a6 0x27ac1a285470d2a 0x17b416a89bd0062 0x6442a386950d2e)) (q (w 0x239c61746958376 0x2fe234bca35123a 0x2c0f981cf175e 0x16441f84699800e) (w 0x1a64428831b05c2 0x150426d842f118e 0x1124248875313fe 0x12841a283930d2e))) (q (q (w 0x26f42b1800d0086 0x17cc2f581a10ace 0x6ec0c885470d2a 0x151c0c886590742) (w 0x18063008a808b23 0x26f41a2833f0be6 0x178234ac1bb0bda 0x107c46685ab0556)) (q (w 0x22347258df508ea 0x17cc33c88cf0d2a 0x151c0dd84f50bda 0x27ac2ed42ab8b22) (w 0xd141c9441f913a 0x17ac2b389bd0942 0x1a56021800d0376 0x68402180c5083e))))) (q (q (q (q (w 0x8412386d70376 0x2474410441f9076 0x1a64429831b0412 0x10c2f58563119e) (w 0x107c41d81bb0342 0x64432c88bf0556 0x1a5e2c883a10a8e 0x9e43e8811910a5)) (q (w 0x1ebc3028a9f01b6 0x26448e80ad1042 0x107c34b889d05ca 0x10c01084530d16) (w 0x68441d8007001a 0x19642c888bf0556 0xe840dd81910a8e 0x247402b88208557))) (q (q (w 0x346a20fc2a90226 0x73c3ba857d1b62 0xaa40b4892b0bae 0x10c20f82aa8b23) (w 0x32406582488cb3 0x88c53081131426 0x13d432c8413019a 0x3400382ab0552)) (q (w 0x17b430486110086 0xb2447d83f88193 0x189406d84ab07da 0x227408c811f0fa2) (w 0x214c41082090042 0x17b441d80c9015e 0x21ec15581910a8e 0x3240cf84108193)))) (q (q (q (w 0x5a405b84128193 0x22e045810e8593 0x15f462d86770199 0x17b42b182a90a16) (w 0xaac06481bb0342 0x9ec4b888528827 0x1d643a4832704de 0x16b4045897d07c6)) (q (w 0x2fe43ba88cd0a22 0x5840b5813301ba 0xb244108413038e 0x26f42b188cf078a) (w 0xb5416682d10ace 0x227406481a10bda 0x22e15581bb0a8e 0xb04064c26f1a19))) (q (q (w 0xf1634586491296 0x54446689cf0e6e 0x6440f981cf01ba 0x214a209c209119e) (w 0x103c4108413083e 0x10c34a84a10b22 0x68441d85670ac6 0x6ec04585f30bd6)) (q (w 0x372045c2ab0742 0x209a209ca0f038e 0xc9a11ec841047a 0x1d4c1f8441f8d0a) (w 0xc8418b82e10892 0xb4c2854321922a 0x16b4190841e85a7 0x114a11ec915047a))))))))) (q (q (q (q (q (q (q (q (w 0x20a446d82091ae6 0x8f648a823d1086 0x8410483c508a5 0xc86421882910b6) (w 0xb041378d0d10b1 0xf16104894b139e 0x32619380c907e1 0xf1469788271022)) (q (w 0x19243a489af0ea6 0x114c23c84490d16 0x1d243a980c8878b 0x20ac23c84490b5a) (w 0x592064c3c51082 0x30bc420811d090a 0x8f419080c90042 0x14442be81cf02a2))) (q (q (w 0x1644207841305a6 0x10442b385630942 0xaa41d081910a8e 0x3260dd80430556) (w 0x25c415080e10225 0x20bc419882b0bf2 0xdac26e814481c3 0x6444b8826f0482)) (q (w 0x183c30885eb0742 0x211a0a2c0210192 0x840a2884b0bf2 0x13d40a88a6101c2) (w 0x3404581910a8e 0x32430885eb0086 0x142a070c2ab015e 0x252a0a2c1cf0afa)))) (q (q (q (w 0x228c40c868b04f6 0x43a0b2c5f908a6 0x379426e40938126 0x20ca11ec165102a) (w 0x8f4190c82f0bf2 0x6442a380e1122a 0x54406485eb0116 0xaac154814502d2)) (q (w 0x32430482ab1532 0x8244f5825881c3 0xe862678818847b 0xc84229868b047a) (w 0x8f45e58c2e847b 0x13d40a88169038e 0x22c15581910a8e 0x18442f581bb0086))) (q (q (w 0x36dc617423d8192 0x2a346db8774878b 0x107e06482ab0552 0x212c2fc85f5108d) (w 0x107c2f0826f0bea 0x73c0e98591078a 0x151c5468775047a 0x22c15582a90322)) (q (w 0x8f606485eb0c12 0x59643981651095 0x17e440a86c51295 0x252c1d0416582ca) (w 0x1a2c0b2833304de 0xcca0b2c32108a6 0xdb40b28c2f146a 0x242c0a88169038e))))) (q (q (q (q (w 0x159419f823d1b0e 0x6442a384f501c2 0x1c04582ab0552 0x67c06486110bd6) (w 0x92403981128193 0xb5416682d10562 0x104c1a28295180a 0x316c09a82d10592)) (q (w 0xb4c29487750afa 0x26f42b182ab0552 0x6ec06481a10bda 0x14cc2d6829881c3) (w 0x5962f985ed064e 0x220411ec5f91145 0x1d244ff854302ca 0xccc13784790922))) (q (q (w 0x22c0c8854701c2 0x15f428884130be6 0x158c15582a905a6 0x3240d082cd0bda) (w 0x37341c3408b8376 0x104c164808b0062 0x17b42f982d10ac6 0xaa415580c90342)) (q (w 0x354419408b8376 0xc8441d40c98042 0x211c49f87c081ab 0x17e43e240e190a6) (w 0xaae256897d02cb 0xf943af86a9186d 0x35407087f10556 0x8fc2b3824106d6)))) (q (q (q (w 0xee40648c1d0eea 0x8440da81bb0342 0x3862a381910116 0xb265c186570919) (w 0x1d4c1d881650fa1 0xa2420782c91276 0x89c15581cf0a0a 0x38434c81f30542)) (q (w 0x158c0c8854701aa 0xd142e781b50192 0x9041b58237137a 0x8fc0d083b90ace) (w 0x8440dd8c1d0eea 0x17e444140e18116 0x6442a380e1119e 0x8441dc81b50192))) (q (q (w 0x30941f240e18116 0x1f2417584490ea6 0xdac07088a51066 0x30743ba823f0482) (w 0x6ec0d085670a8e 0x8440da83b90192 0x85462f40e18116 0x1db40598775198a)) (q (w 0x6ec1dc856309ea 0x8de0e98e6482cb 0x229434c884b0e42 0x11ac062423f9066) (w 0x95c23880990483 0x53c0a88caf0df6 0x8fc27c82d3028a 0x1a2c4ff854109b2)))))) (q (q (q (q (q (w 0x112422984910d3e 0x218444b889d1032 0x158c0d081910a8e 0x3240dd89bd074a) (w 0x59410881b50772 0x20820a2c08b01c2 0x1cec144414f899e 0x94412b81ff0132)) (q (w 0xc9c34585ab029e 0x6d41dc80c908a6 0x32bc282800d0422 0x14442be81cf02a2) (w 0x6842b181910a8e 0xee44de83450422 0x22c07081650376 0x211a070c745028a))) (q (q (w 0x35ac2fc88830e42 0x7cc06ac0c901aa 0x1a7c0708bf903a6 0x8440da81910a8e) (w 0x22c0dd83b90ac6 0xee40648449028a 0x3860458211036a 0x114c354823701a9)) (q (w 0x151c0a280e10d32 0x6ec2b181a10322 0x8440da83b90192 0x17e442940e18116) (w 0x17e44b041458d8a 0x25f416442378642 0xa2420782371076 0x14146d582450612)))) (q (q (q (w 0x2fe44cb8baf0eea 0x158c0c88547039e 0xb640dd81a1000e 0x91c37284530c92) (w 0x8440da83b90192 0x5144b881f30116 0x6442a3814f04f6 0xee406481bb0ac6)) (q (w 0x9bc0b28211036a 0x20620a2c08b01c2 0x9bc0b2814513f2 0x38604581b501c2) (w 0x384440823d1199 0xee406481910a8e 0x3860458211036a 0x3540a2c4490d3d))) (q (q (w 0x33a46a781d304de 0xa1c209852501ba 0x26f41e08abf0eea 0x3240dd856301c2) (w 0x22c10881b50772 0x3520a7c5470322 0x1aa40e9857d162a 0x1a640b78453039e)) (q (w 0x1c0c88547029e 0x188c14380c90342 0xf041088abf0eea 0xee42b180e1137a) (w 0x35604581b50376 0x74c2be8b150621 0x5bc42581cf05c2 0x150426c84130d32))))) (q (q (q (q (w 0x114c24886a913fe 0x35444e88a51066 0x2afc3ba82870c46 0x1c1e080c901c2) (w 0xee40d089bd0ac6 0x151c0458211036a 0xf62045c1bb0322 0x6ec4de83fd0776)) (q (w 0x247c45140d58116 0x1a4c048893501e6 0x82423b82c10f4e 0x1f24425881905be) (w 0x19c1fc40919066 0x201c42c87d70956 0x100423a8841116e 0x31411180930122))) (q (q (w 0x644512816914c2 0x18442f583b9078e 0x10c00686090c1e 0xf7c27a8a73007e) (w 0x5442bd86131972 0x22c329857f039e 0x6ec06a85ed0342 0x1f442bb87ce80cf)) (q (w 0x15dc41c40918cde 0x16c446640939076 0x3842bb88ea81c3 0x246a047c10f011e) (w 0x23c048889d0aee 0x19c31a84570022 0xd3430981cf02a2 0x29cc1ef857b0afe)))) (q (q (q (w 0x10c01f865307ba 0x183c0d08cb9000e 0x17b41dc85eb0c22 0x2040dd84f501aa) (w 0x2dd2008c08b078e 0x442b285630782 0x1c8a008c1bb0116 0x18bc3eb40678a3e)) (q (w 0x8244fc8432811f 0x841dc88a31032 0x2462f585ed1066 0x103c22c84650189) (w 0x17b413281ff0b36 0x17ac44e83b909b6 0x9bc56e40d5869a 0x2a24654815101aa))) (q (q (w 0x346c44d84db0a26 0x227415481d30be2 0x1cbc2488903113e 0x841dc88a308f6) (w 0x2c2f585ed1066 0x3866648ca881ab 0x35466c889b0a26 0x1244481889f113a)) (q (w 0x20cc01083b91146 0x26404885eb0bda 0x166c518809081ab 0x11ac062845908ba) (w 0x226c26d8a89069a 0x227c44e82a9031a 0x11ec39784911206 0x20cc01083b91146))))))) (q (q (q (q (q (q (w 0x3ce06a85eb0bda 0x226c0a7c5131951 0x6044a588191a36 0xaa413780f302a2) (w 0x114c345889f113a 0xee445184911206 0x17ac2f688330042 0x252c48f89ec81e7)) (q (w 0x226c0b488190412 0x227c44e8151029e 0x124448184530d16 0x20cc01083b91146) (w 0x226a0b2c5eb0bda 0xd3412041819b0e 0x136c544859b08b6 0x8240c083b90bda))) (q (q (w 0x59413588190122 0x240c39780d501e6 0xaa4451849108f6 0x8444f889d0772) (w 0x2462f585ed1066 0x8cc0358b7b0b71 0x6542cb859b087e 0x367430285bd0a76)) (q (w 0x142c2888b1707de 0x252c12981510036 0x1fbc43082a90bee 0x2442e8889f113a) (w 0x26a4229868b0412 0xee423d872f0922 0x17ac2f688330042 0x29040358b7a81ab)))) (q (q (q (w 0x2b041f740f38b36 0x1b3420e41658792 0x1ac051c7390146 0x166c52080f3087e) (w 0x8b40b2853b0b2e 0x18142de81950326 0x1cbc24889a90412 0x28a0c0c02108f6)) (q (w 0x166c52080f3087e 0x28e0b2853b0b2e 0x9c4703831f1095 0x28a079c26f044a) (w 0x26a410481950326 0x8423d872f0922 0x381a034c18100d2 0x2a342f5831f1b6e))) (q (q (w 0x27d2051c3b90552 0x28c4258b3b05be 0x21842fb80690582 0x8242e8889d0fde) (w 0x20cc01084530c92 0x3cc13784f90bda 0x17ac1dc82a9151a 0xccc1858e0680d3)) (q (w 0x1e0a0b2c5eb063e 0x2cec0f081818236 0x1a40e981651096 0x17ac1dc82a9151a) (w 0xc8c160406984de 0x5940e5884b0322 0x17ac2f6883303a6 0x38c302416584de))))) (q (q (q (q (w 0xb04051884b05be 0x290400180010a76 0x1954336874102b6 0xfbc2a6863b0c82) (w 0x144429680f302ca 0x9640a881750a16 0x13e406a826f00d2 0x225c3f782a90bee)) (q (w 0x2442e8889f113a 0x114c324868b0412 0x11ec39784911352 0x17b441980210772) (w 0x178404840018bd6 0x444d8b210b56 0x8423d872f0412 0xee42f585ed1066))) (q (q (w 0x13f422f80c48007 0x177404c851113b2 0xc1378253183a 0x136c590859b0b56) (w 0x240c39780011136 0x114c248847b0d16 0x8444e83b90412 0x2442f585ed1066)) (q (w 0x14e45a785b68003 0xa7c3d38021061e 0x2c842d585df04de 0x20cc44b87ef0bee) (w 0x2c42585d10bda 0x17ac44e83b909b6 0xc3c658862c8007 0x1a6010849113fe)))) (q (q (q (w 0xc034826f0bc9 0x212c048889f0a22 0x136c00088190016 0x1cbc28f869f113a) (w 0x20cc01083b908f6 0x562001c5eb0bda 0x68c29c830f02e6 0xa7414f8e070f4e)) (q (w 0x747088d8304de 0xc65484fd02a2 0x136c248869f1206 0x225c3f783b90a3e) (w 0x17b44198021113a 0x2064005884b0122 0x14f2001c5eb0002 0x17ac2f688330042))) (q (q (w 0x2064005884b04de 0x20640b485eb0002 0x17ac001889b0002 0x40b4881880d3) (w 0xe2f580031136 0x1a40018db11b05 0x17b404880011032 0x36ea000c3b90bd6)) (q (w 0x82430d400387ee 0x36c10f40699022 0x96c2f984e48123 0x2062051c021101e) (w 0x12dc0e240d58bd6 0x566369847881e7 0xc520a2c1450621 0xb84316415b837a)))))) (q (q (q (q (q (w 0x12420b2c80f1052 0x8ac002418d8d92 0x1a844ad83f0800b 0x112439183ee8347) (w 0x6ee41488210a92 0xb020decdd10b11 0x7a42c541c583be 0x18020e5c52f0abe)) (q (w 0x185c41c42238a3a 0xec104883b1066 0xf1c125822300be 0x10042ad865107be) (w 0x17b430a85ab0b86 0x157c1dc8101063a 0x12fa01dc5eb0626 0x72e01d814b0396))) (q (q (w 0x72c1ef84a30b11 0xee01d8101063a 0x12fa0e5caf10a4d 0x157c15481cb0296) (w 0x10cc5708a1c8397 0x264104831d0447 0xbfc1ef82288457 0x20ac18b883b105e)) (q (w 0x2a9418e824b0456 0x82413d84328457 0x26411588331096 0x11941a6831d08d2) (w 0x17ac125847500be 0x11342d583430bda 0x185401d81490546 0x8ae2af83130396)))) (q (q (q (w 0xc7423480990445 0x17c20a861e8447 0x228c42082090446 0x16ac151844d0456) (w 0x52412581cb0c2a 0xc742af85ed0bd6 0x306c01d83130686 0xbea01dc3b90076)) (q (w 0x24bc0fb41cb84e2 0x50c0a4824b0202 0x63c720846883ef 0x63c067422395fa) (w 0x19d4111832500f2 0x228a03cc0ad15c2 0x1e42c2408f811e 0xee42af81e91666))) (q (q (w 0x46c0a18149055e 0x1e60fb824b0bd6 0x162423a86630fad 0x7a42c383df019f) (w 0x157c125807900be 0x7dc18e803b0bd6 0x1f1403e882e80f3 0x1a34425407d908e)) (q (w 0x143c1a68229162e 0x252c0de418f82a2 0x92c53b82a9031e 0xf7c18e84530d16) (w 0x63c505807c831f 0x157c0f4899b0b0e 0x17b418e803b0bd6 0x92c03c8a770772))))) (q (q (q (q (w 0xb7c347418f83ee 0x214c41d80db0c0e 0x29dc0c7889d0fa2 0xec2f5824b00f2) (w 0x1e61dc85ed03ee 0x20ec06d82df0b79 0x17ac44e87d110a6 0xee42f681f70076)) (q (w 0xb7c68387c8831f 0x395c160813d09b6 0x1244302864913fe 0x82418e83c708a6) (w 0x17ac0e681910802 0x1e42ad81f70076 0x7a42af818f0772 0x1c344838a4080f3))) (q (q (w 0x9dc33286410e7a 0xf7c337413d84e2 0x1efc41981e90b0e 0x17ac2af85ed00f2) (w 0xee0fb831d0076 0x94203cc1231095 0xfc2091c2531b0a 0x2b3c2a48511160a)) (q (w 0x1bbc4ad86f11352 0x7de4ce895c831f 0x30943bf83870b11 0x8ae54285888447) (w 0x1efc41783291079 0x12ac04842339086 0x2463ca87a70f3a 0x260a11bc9af08f1)))) (q (q (q (w 0x50211ec957059e 0x24f41fc423f8152 0x2a6412184c08483 0x94e0f781e91baa) (w 0x3952115cc250455 0x314c14e82931aaa 0x1be41c787e884b7 0x34407b896b052e)) (q (w 0x99436f847a84cb 0xa5e13d8c36850f 0xa8607f8e3304d1 0x301436c86a90bb1) (w 0xda420a8bef08c2 0x2644d988a3069a 0x6ea150c2a10226 0x30942fa84cb1676))) (q (q (w 0x6ee2cf8dc30be6 0x6ec4b28c251329 0x45c03183d90712 0x74c1e3808103fa) (w 0x21642f982a08377 0x44c04c81bb0a4a 0x6241a680f7180a 0x143c4ea81d30a22)) (q (w 0x263c0e881cf0a16 0xaa454b83c70102 0x1b5c2f982828313 0x26453b82570d12) (w 0x9a45f78113180a 0xf1c0408827034e 0x9a60b088f68377 0x9a2150c731048d)))))))) (q (q (q (q (q (w 0x1792134c507180a 0x27544b68a130196 0xd3428381bb04d2 0x6240a882a9152e) (w 0x16040318a0c8313 0x7dc36783db1332 0xaa40c4850909e6 0x27bc0778bee8313)) (q (w 0x5a43a78983131e 0xd340ac828281df 0xf1c04085f31366 0x2642e88c0502b3) (w 0x62407b8113001a 0x2a5a0ddc0ef00be 0x141c4af41f78552 0x14c106839b07aa))) (q (q (w 0x46c08a82a903fa 0x25b407d8a031426 0x27545f7898f1332 0x6242e881bb03ee) (w 0x284a0c4c0ef00be 0x2b1a0ddc96d023a 0xccc0ac820d992a 0x387a0acc1bb00be)) (q (w 0x16ac7258e430c42 0x14dc64a8d590492 0x7ac0f981c70662 0xf1c04082cd02b2) (w 0x1cc5e28099180a 0x309407b81130552 0x7dc4ea81190be6 0x5660c480ef0376)))) (q (q (q (w 0x5640e6832f05ad 0x275407b8113178a 0x3bc0c481bb03ee 0x5ac3e58e2481df) (w 0x312406041598552 0x2e140e38e210222 0x7ac0058c53019a 0xcbc0ac82a9023a)) (q (w 0x492088c5ed01de 0x4644cf812588ee 0x2c02f877f0be6 0x566077811d023e) (w 0x56406e810d1915 0x4440e781cd02c2 0x454111410d8bda 0x29dc60281408223))) (q (q (w 0x5662f983868283 0x1f043aa84ad17f9 0x74c2cf885b10b2 0x56416c83051822) (w 0x62421d83188313 0x18ac0fd88588313 0xc040e984530d52 0x6ee0ac8161039e)) (q (w 0x7940a28c0f1bd9 0x33e44ae8de71aae 0x5640dd8bf1101a 0x5ac0a0862c828b) (w 0x167c0e981cf1332 0x79623a88588377 0x17c0a281590376 0xc9c12b8826828b))))) (q (q (q (w 0x144423c8749126a 0x16ac14a8341152a 0x85c03982b10492 0x50404c8133180a) (w 0x54415481591c42 0x1bb4263407382d6 0x284c08a811b0892 0x56402f807312da)) (q (w 0x322c602823e80e7 0x228a0a0c1d1033e 0x29fc3b98cc1071e 0x3a42fd87250c96) (w 0x1b7c08980d101fe 0x50422986a908f6 0x73c0e9815900be 0x26745d5407380e6))) (q (w 0xaa40a280730c8e 0x17b408680ef0312 0x44c07f822a80e7 0x7f4012811b022e) (w 0x73c50780cd0a1e 0xaa4546815901de 0x283 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,2292159898610926715681485860773922),(2,2373205349243847972272472651284486),(5,1581239),(7,1026919682631073931),(8,1941675),(9,8389353535),(15,12885426239),(16,516155),(20,12416393279),(24,1761467),(26,827043686533867342118183862342),(29,139104395567159),(30,136349912072220),(37,136901345615986),(39,111611974123661),(40,111611974221965),(41,4888573282713417055802934101672075),(42,454635022720153215127120197213664087130129),(43,69823804979423092287217719),(45,1026926830597660840),(46,1117024664419754118),(47,14362787926),(48,72543260780689007853240461),(51,3022907),(52,69520318997284393587310651),(54,114859759901061978576658491),(56,916177787583101432530488442964),(57,74961924175742199454335091),(58,102816619372607),(59,5132066180085239663282941448077427),(60,8043645193032022056987),(61,126456119214201),(62,62266764097633004798066744),(64,639039),(66,7785363769252576936051),(67,75264524651099021990928475),(68,386577386038315655714612651900768574742554),(69,15906488491),(70,1085481873298604208),(71,104581233963596472277155899),(72,539798077935106641481139994648),(73,69520097334589041714610214),(75,1085473625618751579),(78,136905372786805),(81,12214329398),(83,127005874872384),(87,15503646784),(89,8892371100398601560178),(91,7932924208294927843466),(98,14362820694),(99,819741454247182390),(100,138553096355903),(102,8523413693231168536710),(103,9150566931046450462782),(105,68725584298046),(106,139100435464246),(108,842273747578871958),(110,9298280541963484004523),(112,13208661453539556261991),(118,707150362641645626),(119,76170849995367824080863347),(120,76170849999863177034596407),(121,4612231017208379564061),(122,1134987379708313724),(128,139104932995265),(131,891425031574052344718489354278),(132,136352395378746),(133,132498466873425),(134,8523359638489492979827),(136,623994323392716799525575139472),(145,767611684168092490685460398120),(146,1135026963066052671),(148,80273610948643),(153,91819019944070),(154,94018043199622),(155,842273747645841542),(156,124804368777350),(157,14905419600110310195234),(158,276899572657911084732245871725231149004965029429477410),(159,95117554827398),(160,41875732759209142027992552430531559539),(167,108203325485551235583762470),(169,1630361895557537869),(172,1135012671764480063),(173,9298023808194401697969),(175,16174620807),(177,1121499123834757255),(178,76169189644207928430231606),(182,8523413693231168675955),(183,1035927981128999046),(187,199017712181283),(190,33853797215871243223842873),(191,126454374121559),(192,119857035821072),(193,1121514517198987417),(194,940939013525403961419945697309),(197,1121528813870252208),(198,2744382),(199,874060930156714315953031733308),(203,1612345298024603689),(204,32040223802813787805122570),(208,102266125508746),(209,1445724207648178236),(210,52174531574135881825911143057186021425),(211,1117006519592108152),(212,856755460424002859205160206415),(214,1116992773347090489),(217,170161124192880507379636556270046649131042),(218,1794162),(219,7600923300078620753937),(220,13960339531),(222,8043618171435331600442),(224,75264524642111066337509490),(225,74960263567918360487796791),(226,777501304934764180010028122139),(228,9150666037730405482558),(229,168796670661240459779924057783216931880988),(239,1116994970222682139),(241,277328793864097631546246447120),(242,136352327458880),(246,1026919682966429835),(252,76171514199764860964839538),(256,199018853261347),(258,837770698042974323),(259,279804675381591002585202180125),(262,1121502422503915692),(263,52174511276858908223245567086349860904),(264,1532018),(266,100617462112370),(268,102816686727318),(269,102816619585650),(270,100616455217266),(271,4243165518152533000218),(272,1121528813870129336),(275,9298276038363923882136),(276,3948013103325702045758),(279,136351656894518),(281,76171182000720806880460858),(282,8855301948774091194429),(283,3039294),(284,14315123812294747291714),(285,3121214),(286,1040434330541973654),(288,23287529552),(291,3506238),(295,508963937866727472),(297,1121528813870416049),(298,842253403929231484),(301,75264155630656302309892268),(302,770178762158825498),(305,37886791143605540932545076570524688534),(306,856716773764973721017601908823),(307,68916852337807882366197899),(319,74959156763271189135605788),(321,846825948315481241548315213846),(322,123314123359377918960058393),(323,510087819186755890445892116542),(324,1099002567986659442),(325,1121496924475826326),(326,2434136759790973803798492227059736),(327,102816686727334),(331,11806461178467314008119),(332,1135026961186938955),(333,14429773959),(336,391858252256100374),(340,1859699),(345,15235440754),(346,1116994424628682904),(347,104580127104928642834628634),(350,132502292496536),(351,1012665177679242374300435759121),(352,1414163272303001642),(353,1414163272303001626),(354,23624032348),(355,105563384447004),(357,131953946189936),(361,76171219011327288321343659),(369,1080978823225868465),(370,569518312461471699435135221875),(377,13577366650333239451665),(378,279253416822489110),(379,963870381386031127),(380,1116979029653635192),(381,2515266397298923014271456770277404),(382,4464621016580432052241),(385,15235178610),(387,10537320587),(390,614088083290528070233075409035),(391,1441187619047669808),(395,9150449853955188408377),(397,562985691509047338),(398,12885418039),(403,1693419988130267192),(404,563012081130389533),(405,118211795902578),(406,120410819158130),(414,14794739153262386675778),(419,1040433231030558870),(427,127005942538393),(428,247614002861602096447494873094),(429,14352026303791855362054),(430,1040455773166624934),(431,8523422703179605336209),(432,132505044328583),(439,2332724718724998253256490438705158),(445,119860660584619),(447,9187564043225575850098),(448,9150666030035837517881),(449,1085487920612253835),(454,69521278372141447976935558),(457,963886882650996851),(458,129361814882671981649944602),(459,4103505916690493054526937070523963172245274690),(463,67959316865511071794822345626707361826),(467,1121528813870227632),(469,13429788193594314154028),(471,792356585627693820366958329911),(472,14020088505352482938909),(474,981902380672106611),(475,13893214406),(476,2072690),(478,9187460449436949430387),(481,132506722214096),(484,1657386792527724592),(485,1135044011469906035),(486,12322906976431257542726),(487,1657386792527921232),(488,12322934004626561294350),(489,1504245711217672206),(491,427411269541433626037819477481425268195334),(497,1711436585663037532),(498,1711436585126035516),(499,16174768301),(500,68724845953053),(504,1711436585663037500),(506,74962256293718162583183475),(508,23623073872),(511,1026937277300465809),(512,139104932995150),(513,14429634631),(514,1711436585662906428),(515,563013731203137596),(516,1121528813869965393),(517,117112015798416),(518,1026921332435452076),(520,138553096355955),(521,9298280541963484414123),(523,136905641074802),(524,14698070155),(525,1657386792259289136),(529,1441187618913476656),(530,11806461178467313852433),(531,1135044010866016371),(532,8486466157489234174016),(533,120410953146515),(534,14429610098),(535,1035930176594927674),(537,279253966913945622),(538,842273746773524594),(539,981902930495455347),(541,16644751517),(542,2028471242300489109506482273075206),(546,1441835),(548,3383358),(552,111829918476942290041921591),(553,3539006),(554,9003002017000365203609),(560,1540278906820018198),(566,8523364149784963334278),(572,3440702),(573,3407934),(579,297135835747199956538173702168),(582,1558296054712647754),(583,3394610782213994266650),(584,3473470),(585,1558296054712582170),(586,1558295504352788506),(591,128455231085861850963198000),(600,15052993575241854238749),(604,2515266406971510306941989988876316),(606,3948017612972844769342),(608,75264524642111064458494120),(610,981890282352779328),(611,106394770402106484743864407),(612,193521630543951),(614,12765628834750780792858),(616,15369437304),(618,1139547611097522345),(619,101167351881842),(623,108211921663782136115421222),(624,76171514199764864455123059),(625,1884387),(646,1044962121573064870),(650,203417369329699),(652,2454431560583041301546289728946210),(653,616568195162869804197345689739),(655,3383355),(656,297137347494716231541116469282),(657,13282196226605859799080),(664,981902930159935603),(666,1117020816129196200),(668,1441187618846318617),(679,963884131992952971),(681,9297807599673260122161),(682,127005874872383),(683,517249969260297448407461202620828797698114),(684,1080983767806247005),(686,8560329705974331482318),(688,931043344219167655751412285492),(696,132505044328562),(697,6863013045421294633075),(698,2398324453952576495638),(699,4243233078742872473638),(700,522480785270915134),(708,6174670910),(710,4243237584543737692202),(711,1035927977571672118),(713,76171477031524700146016371),(718,916145150349553536621353631794),(719,35738289143856),(720,134704335896755),(721,50033148256285),(722,968374537346556018),(723,32989308600346),(724,1441187618577784849),(730,13724918087124272185396),(733,12987624833859011608668),(734,517946946456313882),(735,64986625821844686924595315),(736,8338887703498350567538),(740,106394770402113085169139856),(741,916151800548483175985420566578),(742,8486367028261465620518),(745,986406528176316550),(747,8523413677836462268531),(749,103367400792108542871592982),(756,9298280541963484291187),(759,193520154042445),(760,837770147884507251),(762,35738289111088),(764,3984978655114472964138),(765,539804123892203639353182240794),(769,136902151151730),(770,517946396431958042),(771,1441187618846343197),(773,1121523863517569138),(774,481939041164967978),(777,139104396050625),(779,32342566113845914806902846),(780,916145150349553544317935140914),(781,8486367028814241333298),(782,1441245343609503800),(783,522480784197009458),(784,4612208498113751253054),(785,136901480063090),(787,409863304178384925),(788,508942496182009873),(789,1441187619047702576),(790,35738289143864),(791,1558295504352665629),(792,11806479223652350386231),(793,14351864145614343323654),(794,1035945575932575878),(795,4612172457769041354800),(796,118209782112370),(797,14315123789751604543522),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,1117010917974007872),(802,1080985420496978064),(803,1117010367413059752),(804,3547451),(806,4612194975767178231867),(807,3350799),(809,114363102224523),(810,3186971),(814,3514653),(815,105560767438912),(816,14499591230488700059682),(818,14794739135668052885538),(819,1666451723256750181),(820,837770146072289395),(821,120410952876146),(823,50033148280861),(824,3350823),(825,1135039609665093801),(826,15503908999),(828,138553095700543),(829,1080949132585992285),(830,136353804640407),(831,111829881547431942942285874),(832,14430101639),(833,292768064666525721),(835,968354193495605302),(837,3547447),(840,3416379),(845,136354072313943),(846,1035908187906162790),(849,12765628834200420999194),(852,3547457),(853,3187015),(855,12282183815),(856,1630361895557636173),(857,14942313105852063088706),(859,15052993570294320398402),(860,1080944184179867760),(862,55497419007054343473973257905663180870),(863,4169446095851568455709),(865,3383631),(867,105563317805120),(868,3481935),(869,3514703),(870,3187027),(873,3449175),(875,3514711),(878,1085497268139204777),(879,3416411),(882,3514715),(884,13318999609771288756258),(885,702641815480746012),(890,1116972981198831736),(892,80273610948714),(895,16174817450),(897,3449191),(898,626472622171585122908306514120),(901,97315168198715),(904,3416427),(909,127006143864895),(910,37783101318056363772248104),(914,856720401243530424248489656346),(915,138549002207256),(916,7896143326083057901707),(921,16644497562),(929,837770146542215306),(931,12322934006825852985414),(933,4612208498113751007292),(936,11585118278274758623261),(938,4612231017210392854588),(945,3383667),(950,16174735529),(954,130304208887976),(958,102816619479190),(959,131955220938833),(962,13893034119),(972,684627416971264024),(980,16175112385),(1006,819735405792378934),(1008,837749804301860922),(1010,968379483135492160),(1012,927821796849270862),(1014,963869287847886934),(1016,1135009371148263485),(1020,126456388042891),(1026,4462655056206179551408873255616652),(1028,1135012669683376192),(1030,1135006073687965820),(1035,74960485185570012660121622),(1048,1085473074722341016),(1134,1504246261309063238),(1135,12322934004626561294410),(1137,1837523629387644994),(1138,13893189833),(1140,3383655),(1141,136354878128230),(1143,1085470326815826055),(1144,136355549216880),(1145,113813212446865),(1147,9187523489386238115992),(1150,1080990364070625361),(1151,4612194984014522048541),(1152,2028448957264014187371642338213922),(1153,3481959),(1159,4612194984016132833342),(1160,1035926881885814886),(1163,193521630543889),(1164,124523824041323385426788400),(1166,14429905050),(1167,11437526296992653131814),(1169,108205650081569638412247110),(1170,118211393167510),(1172,1121528814205984944),(1173,127558852821175),(1174,1558295503815794717),(1177,3514721),(1178,3449143),(1179,68723839295536),(1181,3383643),(1185,10336018567),(1186,1035933475129811008),(1188,14698070163),(1189,11437499272096421175334),(1190,3383607),(1192,125908511481958),(1193,11812577419),(1195,127005875388566),(1196,136353804632118),(1197,3416445),(1198,125356406571176),(1201,14315123807345938333762),(1202,120410416349248),(1203,127008023109782),(1205,102814740168794),(1206,12550586507),(1207,15503540359),(1208,132504104698040),(1211,1135013220848730224),(1216,2941271),(1217,15503646890),(1218,123617277192009961460531234),(1221,8486340029205837258813),(1223,12550717579),(1225,864793938631483456),(1228,12550799499),(1231,9298122869241979469886),(1233,16711983288),(1234,102816686727315),(1237,131955691233424),(1238,1441220604597854264),(1239,3449203),(1241,119860660584586),(1244,11437733490063571353655),(1245,16711614569),(1247,1035939526940385414),(1254,114363102060679),(1256,16174653579),(1257,12483608714),(1258,9799024774),(1259,1116976274834137143),(1261,76171218835662161023672476),(1262,127005942538390),(1263,968388282986971275),(1264,102816619479187),(1266,1080966725309087856),(1267,1085492868750647503),(1271,100616790794378),(1275,35738087718941),(1277,13651108582383788974135),(1278,1878064273109434418),(1279,3481963),(1280,1548461),(1281,1392809),(1282,12483608731),(1283,11585073225236054728730),(1286,1080969475833340048),(1287,1121528813870399654),(1288,35737819283481),(1289,963870386017198219),(1290,827042477460455760500823244872),(1292,11437733460926311882774),(1293,14020088508102268911676),(1295,8855473096552094556231),(1298,127008023109834),(1299,1035945575932190859),(1300,7084252354570109820987),(1303,100615649837142),(1306,14429921343),(1307,101167351873674),(1308,118210050842687),(1309,113809856536715),(1310,1121530463741853896),(1311,9187559518182183141515),(1312,921139219441970303187357696050),(1314,1121528814004461749),(1315,9150620994039631102016),(1318,16712106153),(1319,986393881913376832),(1320,102264782643258),(1322,562999986703908926),(1323,11806479192865823457309),(1325,13356005721448725102666),(1329,1558314196654440474),(1331,24294293571),(1332,1657386792527913033),(1334,1657386792527921231),(1336,6862895922688219889713),(1339,1116998272919207993),(1342,136905573720217),(1343,66524816007216),(1344,1035946125889749192),(1347,8597218683924583366790),(1348,13208413754460270772294),(1349,1392679),(1350,136904701657257),(1351,1135043460169924701),(1353,8486466158038588162219),(1356,136905574195431),(1357,1080992019110232231),(1358,1080977173152145472),(1359,11437499272096421175318),(1361,9150670557827808288944),(1362,127008023134415),(1363,1121528814205984976),(1365,1080966170586767418),(1366,104581381537576550012780570),(1367,981886983818403975),(1370,93694149376116759298514966),(1373,12322888955985366491143),(1375,136905372598441),(1377,9298140883638609731611),(1381,1666466560019808338),(1383,13577366650333239771215),(1384,4612194984014454964272),(1385,14429634643),(1386,16711614581),(1387,16711065657),(1389,114856808282398596600119356),(1391,14429085767),(1392,14430126233),(1402,118210789040281),(1403,1504253408134668358),(1404,8296332496021207130562548075782162),(1405,127008761258150),(1407,188022327369750),(1408,12322906976431257542670),(1410,136904768422005),(1411,136904767873081),(1412,108203325485551235583762502),(1415,16712106041),(1419,401447),(1420,83572548100112),(1424,111833681617250121631350834),(1425,1441220604597854256),(1430,111229698818183583326920775),(1433,1117025214578606253),(1434,136354072821850),(1435,1035946125621264467),(1436,11806479223652350410805),(1437,8043645190834743615543),(1438,1044962122311327951),(1439,106392556324398745244098624),(1441,1139547611030405333),(1442,9187564041576040202424),(1444,921139219441970303187357958226),(1447,123616834470152191827386402),(1448,13208413748962376736809),(1453,7084369463005371957271),(1455,127008023118031),(1456,59485062437019639940397353020015870024),(1457,100617260572735),(1458,138554640031945),(1459,13355924648406880313355),(1461,88860217178770492046499846),(1462,1135026962529230864),(1463,12550799533),(1468,136904768495785),(1474,1026919682631073959),(1475,11812429963),(1478,819754099772031030),(1479,13651153631026661310546),(1480,66526628151358),(1481,1121514516997619865),(1482,16174629009),(1483,132506789224614),(1487,10336018579),(1488,14698094739),(1489,126456052400262),(1490,13356056711),(1491,1558330689396105298),(1492,16174596241),(1495,1049465169229701254),(1498,102816619585687),(1499,9187577553474702426318),(1502,1080983771161509969),(1504,14698602643),(1507,12550717595),(1508,1035930181091680390),(1513,7859137233648148988040),(1519,1135044011469701289),(1522,6863008549519725232191),(1523,1121514518809747640),(1524,981886985562701887),(1525,837768498281513018),(1527,102815814008966),(1528,864790096045736000),(1532,1135039612819210412),(1535,14362787865),(1537,102815545606278),(1538,12550611091),(1541,16174653606),(1542,995415378779332754),(1544,12685107376),(1547,127557711626392),(1549,1139547061341700269),(1550,1515689),(1551,105563317526592),(1552,138548934844507),(1554,138553096110173),(1557,136353804664890),(1558,12483747975),(1562,837755298839748666),(1563,1441187619047702584),(1566,136351924568089),(1568,56826413423925238221193367),(1571,14429667463),(1573,968374534997622918),(1577,127008962691278),(1581,15503589511),(1582,11812397191),(1584,1585335795895197713),(1595,127006076387463),(1597,16644243543),(1598,12685017261),(1601,120407731691654),(1602,117660630319168),(1605,16644751512),(1607,117661569843278),(1608,9187564043223428407462),(1610,2040037),(1611,10201415767),(1614,1080977172481056822),(1617,118209782366343),(1620,13208386729564038815782),(1623,128106460790951),(1627,1135020365459718225),(1630,990912328102002771),(1634,76171477306276163790143656),(1637,120407731650694),(1638,12349530250),(1640,16175112368),(1641,1859763),(1642,9298194954321929101383),(1645,10537320595),(1646,8486484176286797348998),(1649,9298276032309361516649),(1652,1121530463808970936),(1653,12282159242),(1657,125357279051953),(1663,12282183827),(1664,4612194984015730008106),(1667,13355924648408021327914),(1668,118209782366271),(1672,8412584596256037666984),(1677,9150666051479267631272),(1692,68915671629080378624761991),(1700,127005942538418),(1706,1121521114201645228),(1708,1026919682631098536),(1713,1035927981665878150),(1715,102266393952391),(1716,1000293334991506301463919132706),(1718,102816686727306),(1723,14942425704639981224002),(1724,188030850195478),(1727,15053106169082238533698),(1728,19940793260981850140194676532354359330),(1729,6863017558368784269427),(1731,1117024664487215270),(1732,282280555275775397087943393307),(1739,1837523628649365529),(1744,1035947774955667626),(1745,1392689),(1746,68723839295538),(1755,139104932602037),(1760,10884029392041627942946),(1765,111612913868966),(1768,981886983817895994),(1770,136905372786872),(1772,2535548816574497813508442351271970),(1776,13208332681419566997542),(1777,1080977168656080974),(1779,74960116241692341310070841),(1780,1012665177679264895597375979554),(1784,594245071879327059109264850984),(1786,138553095700573),(1789,1026919682966642856),(1790,869262905857409130),(1792,105562847576088),(1797,136353267515470),(1798,83572548378640),(1800,139104932520117),(1801,138555109343356),(1802,136351925338170),(1803,9298023770806375309376),(1804,1135020366264770638),(1805,1135039057962598493),(1807,138552827641980),(1808,127006143733910),(1809,126454038577239),(1818,1135039612752240809),(1825,131955757875312),(1826,1080949682140225564),(1829,14362542186),(1830,117660227665978),(1831,117658214400028),(1835,8486484144393913065499),(1839,136353804664895),(1840,138552827412601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264c42584a90979 0x516423885b10a6 0x6262fc85ff0979 0x6ee40c8b3b04ad) (w 0x7ae4148ab50f6d 0x10546478189192d 0x24d40a281bb03d6 0x2640a8805f08f2)) (q (w 0x62408d81108313 0x4441528dd48223 0x56471085f30312 0x85c12c87dc8223) (w 0x4440c882d703fe 0x56423c8935050e 0x388404c816b02a2 0x37540fe411180be))) (q (q (w 0x266450982a50236 0xdd409789008313 0x11842cc81af0882 0x7ac20a83f1080a) (w 0xd2c60283a50376 0x26bc36989350266 0x54423d895b08f2 0x5e42f085ab0b8e)) (q (w 0x5142cf862d04de 0xb64088412f844a 0xd0429584268223 0x17cc3338111025e) (w 0x388404c8d790312 0x26bc4ae814102d6 0xaa423c8a8d0da6 0x3bc629815900be)))) (q (q (q (w 0x43608685ed00e6 0x434088c2a902d9 0x1f82077c5ed01de 0x216a086c0f901fa) (w 0x286a097c7f11452 0x15242c641418476 0x121409087aa828b 0x842f9883682b3)) (q (w 0x4c2f688bc8313 0x8441b81891132 0x160c1ef80d28313 0x20340c484f509e6) (w 0x22640a6814b028e 0x4543d541bb8be6 0x2fc43858cd083d7 0x5340a58147101a))) (q (q (w 0x167a0ddc1bb106e 0x51c5f88cd103a6 0x7de0c4814b029a 0xf0c0fdc3df0b11) (w 0x7dc16c86150946 0x62427a84f309ee 0x2fc33441bb8376 0x24ac10bc05d03ef)) (q (w 0x88e0dd84f309e2 0x254445c834d1611 0x132443b8c95086e 0x22c423c87030692) (w 0x1912112c1890376 0x123443b8389022e 0x8943f68415097a 0x1b7c28f86ed0946))))) (q (q (q (q (w 0x81c3e6818908f6 0x51c5f888630fe6 0x6ec458814b029a 0x30b402e422589ce) (w 0x1f3423b81ea8457 0x2fc443187f3040e 0x22c40a5814d028e 0x6ec000883709ce)) (q (w 0x268c1118de683d7 0x7ac4448c3704de 0x1a7c112861505b2 0x2fc427a84f70a3e) (w 0x6240a5814d028e 0x42f583b9106e 0x35fa0f5c1bb115a 0x139c2a4839f14d2))) (q (q (w 0x7740c488630fe6 0x52c0a6814717e2 0x2c8c45681bb1162 0x22c441b8bf10c9a) (w 0x51c0f5880d0376 0x1c8c0c4814d0296 0x244441b851f0d3e 0x88e0a6814b028e)) (q (w 0x94413785df1bcd 0x2fc427b84530d16 0x5340a581470312 0x13c4279850b02a2) (w 0x24ac40e8209103a 0x88c41b84f309e2 0x12a40da88988447 0x6ec45881890282)))) (q (q (q (w 0x2fc40f5880d05c2 0x20dc0a5814d028e 0x62601888ad0446 0x51c0a68c950c8d) (w 0x1f320c4c1890296 0x18bc0ddc7ab0242 0x11ec20a86df08ee 0x1fb430980010772)) (q (w 0x17b45f2883709e6 0x5340c4800b0296 0xd343a341eb828e 0x22a44a8850910ee) (w 0x22e2111c4f309e2 0x10dc64a834d1512 0x1b2411184db0692 0x1c0c00088ad0922))) (q (q (w 0x52c2f68be508f2 0x22c40a3814d0016 0x17ac1dc84f30c26 0x22e20f5c18903d6) (w 0x6143e68c9502b2 0x11ec36f84490ea6 0x22642298649106e 0x6240058be5036a)) (q (w 0x51c0f5880d115a 0x6220acc14d0296 0x3cc0dd42238f52 0x203413784d10502) (w 0x56441b881d03d6 0x624005814b17ca 0x35a20ddc147029a 0x29a40c985971aee)))))) (q (q (q (q (q (w 0x22b42a4814509b6 0x203443187f309ce 0x147c391820903d6 0x11e44d78159106e) (w 0x142c488815517ca 0x52c27884f302a2 0x2c40e814d028e 0x1ac31e42258312)) (q (w 0xba40ca859b0276 0x5040a284db0b66 0x218c3f984e70c42 0x624005881d0412) (w 0x8944568479135e 0x544285891102aa 0x252c00d84f109e6 0x1a2c40e81bb153e))) (q (q (w 0x2c5f2815908a6 0x51c0f5880d106e 0x6e0c4814d0296 0x6e00d82231161) (w 0x22c43108c950b25 0x22b400984a90446 0x6c2f982111132 0x52c0a381eb101a)) (q (w 0x17cc1da401b829a 0x2e5c2f341478422 0x53673088da8297 0x4be09787f11055) (w 0x56600d89e71399 0x6d20c4c07f13a9 0x5a454941958726 0x6ee0e681cf12a6)))) (q (q (q (w 0x1ca20f5c1950861 0x7ac1a0834505c6 0x1fc4ea81470376 0x216a0a3c0bd0172) (w 0x214c42a882b11fe 0x45c02741bb8f82 0x2e40c4404f80a2 0x309408b8b6c80a3)) (q (w 0x1ccc1da86228447 0x8962a783dd073a 0x8941b88a991915 0x25740f58341089a) (w 0x2e4055876d13a2 0x1fc05e8051028e 0x125c60640518036 0x12ac087803c828f))) (q (q (w 0x30dc1fc82d9166a 0x95a112c69f0dda 0x11c112894d1516 0x10841d180450082) (w 0x279c1fe844f0896 0x6c1e3808107be 0x322c231809907b6 0x293452282ac808b)) (q (w 0xff42268b450bba 0x14423183db13ce 0x43a022c01b008a 0x356402782bd060a) (w 0x274c0e88c0b02be 0xedc22783a30936 0x51c011802502b2 0x1fc02280c11426))))) (q (q (q (q (w 0x20a2022c01b00a2 0x1234254822f0802 0x1a9c30e404f8dca 0xe740238819009e) (w 0xf1c04080bb0fba 0xe24028807f081e 0x144022879b17fe 0x2734226814a808b)) (q (w 0x1fc060802302b2 0x9e43cc404f80a2 0x118c2f0851b0fba 0x9bc53b804f0176) (w 0x116028807f008a 0x2042008a5510b5 0x1f941ce884b0c86 0x1141e38389081e))) (q (q (w 0x144022879f17fe 0x13e05d8188808b 0x51e05d80511745 0x2cf41c282e308d9) (w 0x52c15482b28297 0x2ec03f814716be 0x114027839b008e 0x284c24c83a2808b)) (q (w 0x10c2027c051008a 0x13c0a3c3450732 0xaf2022c07f008a 0x1fc02880c10046) (w 0x8c4d583da8047 0x1fc02880c1004a 0xe8c08c811f032a 0x14403f8a13028e)))) (q (q (q (w 0x23c4204023808a 0x2040fd83da809f 0x4646128463078e 0x126423184370772) (w 0x52a022c0450046 0x2d7c59e830d0a4a 0x2e8c05d805100fe 0xcac1d182a9008e)) (q (w 0x14424c8045068a 0xe8a011c0230176 0xacc2844045937e 0xf6c0e689ab0b02) (w 0xf1c04082a1069a 0x26408d8045081e 0xed4028805f0152 0x51c1d180470862))) (q (q (w 0x11603f8023015a 0x2a4022839d13a9 0xa82011c07f0046 0x103c04c83c70102) (w 0x144231805f069a 0xa22011c02307ba 0x16b40a6404589c6 0x6c1a54051864e)) (q (w 0x3e00d800e80ff 0x33ca047c01b09c1 0x6c69c40a98036 0x30600d8d108177) (w 0x1c120a3c01b1ab1 0x6c4ae414b8036 0x57e00d8dfa82b3 0x10320c4c01b07fd))))))) (q (q (q (q (q (q (w 0x6c5c241958036 0x89600d835e83f7 0x16a11dc01b0981 0x6c551405b8036) (w 0x92600d8262847f 0x702059c01b0165 0x6c13341c18036 0x7b600d81ec84c7)) (q (w 0x5ba00dc01b04a5 0x2c0808bdf01ba 0x94e3398cc481bb 0x18b42cf84471b01) (w 0xa3a133c74b0282 0x2ee0a482930176 0x9a619c833b171d 0x17cc2a38c2507c5))) (q (q (w 0x14442c282270242 0x1d143a9826f064e 0x1d8c0f980c112e2 0x21bc71a85ad04d2) (w 0x3062e882110bda 0x21bc2f9809710c1 0x306060886d0202 0x486552802312cd)) (q (w 0x9a64b380b508d9 0x7cc140c4450c19 0xcdc060882d0042 0xcdc14040c18676) (w 0x30418e82818676 0x29fc553886c850f 0x237453383df0a8e 0x91c23d86cb0e22)))) (q (q (q (w 0xc744228337066a 0x217414381d30182 0x115c1f380ee850f 0x48442f42898422) (w 0x1f0a144c2870512 0x34408a8a0705be 0x26404f87a10226 0x1cd432486d715fe)) (q (w 0xcec104859b0e6e 0xf7c0e0428f8672 0x12ac23a848f10da 0x58464187c310c2) (w 0x344502811502d6 0x26404f81130f42 0x20b41478339066e 0x58614480c1108a))) (q (q (w 0x12540b58c8310c1 0xce419b80d1140a 0x9ec30387c28383 0x32c6ea886d022a) (w 0x44c41680c1108a 0x274c13c8a188197 0x44c0658a130f42 0x1aa434586df0382)) (q (w 0x58457f86d90da2 0x30418e88450496 0x15d2065c4570512 0x2b428687a102a2) (w 0xf6c0e985810132 0xd94340826912ce 0x30442280cb10be 0xb8414b40c1850e))))) (q (q (q (q (w 0xce419d89fa8197 0x306060886682c3 0x11e438189bb09f9 0xcec19a827b10da) (w 0x70613780c110ca 0x47442f84770f41 0x8414042698062 0x219c0f98269105a)) (q (w 0x2374085853e8503 0x1c0c36489ff09fa 0xcdc19a84790922 0x2194140831d0676) (w 0xc3a085c8670182 0x74c22986a90382 0x1c0c27e85110b0a 0x14fc2a3833508f2))) (q (q (w 0xcec040849113fe 0xcdc060886510ce 0x7cc42241c18216 0x14442a385850382) (w 0x1c0c4ff84fd0a7e 0x42c04084790922 0x219c19d8337066a 0x11e2060c0c110ca)) (q (w 0x8dc0b0410b8e06 0x9a418e41618042 0x21ba0e0c021105a 0x12444ff8a5b0bda) (w 0x21a419d833710ce 0x20b211bc1c10182 0x21ba0b0c23702c2 0x12444ff8a5b0772)))) (q (q (q (w 0xcec19b816110ce 0x3060e080c110d2 0x4c19c833714a9 0x6d443083b910de) (w 0x7064fe847a82c3 0x20b423b80750f41 0x217c06088130042 0x204c010882d1472)) (q (w 0xcec0e040758182 0x5860ff81610672 0x21b43d080ab0516 0x204c03a847508ee) (w 0x1d40b041c18182 0xcd4085850282c3 0x255c432410b8676 0x58413681510216))) (q (q (w 0x1d40e0885f017a 0x51a03ac0c11026 0x10ca05dc0bb02c6 0x1832060c61f15ae) (w 0x212200fc01f128a 0x32c41e410b8bf6 0x235442a882311a6 0x8408081088197)) (q (w 0x47451a8e4c8213 0x31f44b841478042 0x20ea0a3c1f3028e 0x151c2c2851101c2) (w 0xb6467483e51072 0x8345f28971048a 0x256c47481f3028e 0x1bb40da8e150dde)))))) (q (q (q (q (q (w 0x210c3df84b707f2 0x204005877907da 0x47408480c90232 0x276a070c11f0042) (w 0x46470a80e1054e 0x38608e80210212 0x3844b881f31821 0x3842f681f30ce6)) (q (w 0x94c03982108213 0x832039c031056a 0x16c4b8807316de 0x47407085ed0212) (w 0xfe202dc00b03e6 0x1efc1f5818f096e 0x16c41e80810232 0xb642f58843146a))) (q (q (w 0x30f401080311076 0x84018811d0f3a 0x132424f86f080e7 0x74c3bf87bf096e) (w 0x1cc199811f0232 0x16c41e8081078e 0x842f58843146a 0x6a441d40738062)) (q (w 0x132437686c31276 0x46408f877f186a 0xf1c010883d17d2 0x1cc02d800b0102) (w 0x294402f405b8062 0x16c00580210bda 0x16c7264073823a 0x4942f9811d0042)))) (q (q (q (w 0x16c02f8073023a 0x1064172405b8016 0x19a42df82130d0e 0xf1c05e8d09146a) (w 0xc74010880f0102 0x434089407380b6 0xc74010880f0cd2 0x2ac72640e180b6)) (q (w 0x84407807301c2 0x9aa070c05b063a 0x2d8c14f80ab00ee 0x397c07080c91c9a) (w 0x16c18e880f00e6 0x6d406440738042 0x1ce03980c98772 0x203c03985550191))) (q (q (w 0x1ce02d831d0042 0xc403940c98e36 0x4262f6807281c3 0x176a086c21900e5) (w 0x1ca092c5031302 0x136c09241479ada 0x4c44a8cd5118e 0xa0a092c081078e)) (q (w 0x140c38386d70bc2 0x226c44284db06a6 0x28040ac8245024a 0x17cc10882d70cf2) (w 0x2040a3819f0bda 0x26407080c900e6 0x9840ae81510156 0x3ec51b40c9821a))))) (q (q (q (q (w 0x32603989a50192 0x1cc064898f028d 0x25ac00982548193 0x1cc07b80fb0172) (w 0xcc04d800481c3 0x118433f8595002a 0x1b4c4d783d31a0e 0x1b8c37086c913fe)) (q (w 0x99420a838f09b6 0x25ac09487990df2 0x3ec18e83c70042 0xd4c02d807301ee) (w 0x1df2002c0750102 0xa4002807302ce 0x362002c0e10192 0x1cc07080050436))) (q (q (w 0x4e40b6869c800b 0x32451a8081078e 0x5603980f701f6 0x5405c823d1c45) (w 0x14064802900e6 0x2252002c0730422 0x1444280130212 0x32451a807301fe)) (q (w 0x278409a40058d5e 0x744039819f000a 0x97c0028c028027 0x1603980c90026) (w 0x1402d831d0145 0x1fda009c18d000b 0x5609581311bc2 0x2c62010ce231115)))) (q (q (q (w 0xa6002899f07da 0x114a019c005048d 0x102c213405b800a 0xdd411440738316) (w 0x1d400284d30472 0x215411a862c8103 0x5e4107409b800a 0x1aa43248423186e)) (q (w 0x46c3bf40a3800a 0x36600283e88193 0xbd2070c0f919fd 0x44c04c89d302a2) (w 0x20f410480f9001a 0x208a07cc005036a 0x3862f980f901c2 0x22207cc0050d05))) (q (q (w 0x1422440ff8cb6 0x43633d8b9e8213 0x26c4fb80ff0cdd 0x47442a82350892) (w 0x39441e87d3021a 0x245cf80d113ca 0x38444f88af0ffe 0x87207fc00500ea)) (q (w 0x3fc721410d82d2 0x34412e8ba2824b 0x24411811312ce 0x394137809a8253) (w 0xae40068cff199a 0x49421681290016 0x4a405a81248253 0x14e415f8284824b)))))))) (q (q (q (q (q (q (q (w 0x1e3442a8a110b52 0x112434f81170232 0x3fc3d888af0ffe 0x49443e80e1113e) (w 0x208a092c00500ea 0x496072812519fe 0x227c7218ad30c5d 0x1412386e50fa6)) (q (w 0x3840928e43016a 0xc441e40e181fe 0x38607f8e4301c2 0x18aa07fc005061d) (w 0x1412b4125800a 0x4e60028c368253 0x9420a3c0051231 0x1412c4161800a))) (q (q (w 0x5e60028a5482c7 0x10ca0c6c00514ad 0x1423c418f800a 0x706002847a8353) (w 0x12f20ffc0050921 0x1d431e420d800a 0x84e03a863e841f 0x12e210cc075072d)) (q (w 0x1d419e421b80ea 0x8d603a86b2843b 0x1ada11bc07512c5 0x1d4319423980ea) (w 0x91603a8af8847b 0x1462123c0051671 0x14487425180ea 0x956002857684a7)))) (q (q (q (w 0x162212bc0050af1 0x1d46bb4259800a 0x996002875484bb 0x2e42134c0751afd) (w 0x142cf4281800a 0xa1e00284068507 0x155a144c0750961 0x14310428f80ea)) (q (w 0x81e03a82068527 0x365a10fc005043d 0x142fa429580ea 0xa9e00284248547) (w 0x1d2a155c075090d 0x1d447142ad800a 0xac6002860c855f 0x267a159c0050c2d))) (q (q (w 0x1430f42b5800a 0x72600281c88573 0x18b215fc0050c51 0x1417e42c9800a) (w 0xe03a8002859b 0x1932044c0750111 0x1414242d1800a 0x141d7428580ea)) (q (w 0x5f603a817c85ab 0xca213fc00504fd 0x1433742e3800a 0xbd60028ad085d3) (w 0xe7a127c005049d 0x1d46ec42fd800a 0x1d603a83d685ff 0x33a114c0050451))))) (q (q (q (q (w 0x1403e40cf800a 0x3ce00280f280fb 0x8ca14bc005052d 0x140db4233800a) (w 0x5160028144836f 0x34a150c0050541 0x140a040d3800a 0x24600280908283)) (q (w 0x24a180c0050b19 0x140914093800a 0x6f600281bc8247 0x99a0b2c00502c9) (w 0x140604267800a 0x42e002810a8183 0x5f2002c0050195 0x92c07840cb89d6))) (q (q (w 0x2c2f881fc81e3 0xe74003863482fb 0x74c1414305923a 0xc140538169039e) (w 0x6d4005812f01fa 0x98c0118418814f 0x17cc053839d11ca 0x50c0b740a78bd6)) (q (w 0x20ac2de88108287 0x1c0218ba2860b 0x10e053839d144a 0x108425084a304b1) (w 0xc2e01181128613 0xf7c184430d8942 0xc261ce804307b2 0xc2403f83bf0619)))) (q (q (q (w 0xe741ec88e50086 0x19140f584a08087 0xe741ec800d1356 0x47c0f5c0fd0086) (w 0xc366578bf88613 0xc240f981cf12a6 0xe742f583dd014e 0xc3618681ce8613)) (q (w 0xb4c029830b04c5 0x29c1ee830d0b02 0xf640da82a90bd6 0x1c47280430c6a) (w 0x27441ce80fd0706 0x6740df804880a7 0x1245018060837f 0x18c0fe4049837e))) (q (q (w 0x71c2858d870a5a 0x18d41ec81bf0092 0x6d41548043000e 0x14c18480fd073a) (w 0x179408d81ac8087 0x4bc0dd82c904de 0x17ac1ec83df022e 0x32bc02983090be6)) (q (w 0x10c0e783dd014e 0x10e02981eb073a 0x214c41d86311199 0x276a024c8cf1042) (w 0x5a464840538ce6 0x32a448181fe80c3 0x1f6417488a4814f 0xaba0d6c3ed022a)))))) (q (q (q (q (q (w 0xb240ea81db1bd2 0x22ec46789f70716 0x17cc09788431016 0x1f641a988dd035a) (w 0x387c08e885b022a 0x6b6009889507da 0xa7c5d080fd146d 0x11d446d8e1f0226)) (q (w 0x4c46e88950532 0x6b44148e1f0156 0x4e1f6889506a6 0x11741228af7055d) (w 0x27dc42d40a18142 0x39c3ec80fb1086 0x210c1fd85a2835b 0x1f6407e88a501f6))) (q (q (w 0x7c43c9897701ce 0x6b65c381d3035a 0x1ce292801b00e5 0xb0a0ddc39116cd) (w 0x4f20dfc2c1006e 0x136c16e8903135e 0xa0c0ff81a90546 0x22bc4648a7f126e)) (q (w 0x8f431d41c78ffe 0x6840a189d283d7 0x7f60a882548287 0x8b4122c37d0a41) (w 0x8b634f812501fe 0x2a62131c4fb0b2d 0x2772121cdd50486 0x5440b04299868e)))) (q (q (q (w 0x6c411642c384de 0x1f4a0d8c41b0792 0x58a13fc7d904fe 0xd8c03f42d382a2) (w 0x97612e813a8613 0x73c0e8818702bd 0x61e09785bc82bf 0x8e20e1c1c311b5)) (q (w 0xba444e430b8c82 0x233c04b889c861f 0x274a04bc5ed0be6 0xaf2188c0070536) (w 0x7cc029807302de 0x1f4408f82e31192 0x1be4021811910f6 0x17cc46783111782))) (q (q (w 0x121446681b50bd6 0x4743d7800b1c96 0x7cc20981cc80e7 0x16143ba81cc8627) (w 0x37f420880870c06 0x7cc0808bdf012e 0x21e466889d0ad2 0xfac18781190fa1)) (q (w 0x121404388c910f6 0x25e039811d0f5e 0xa6c5d78b7902dd 0x3184467429b8016) (w 0x7c4054878b1b6e 0x424376829b039e 0x21c46480970242 0x1ebc7258485119a))))) (q (q (q (q (w 0x1ce039889d023a 0x5e00b801904a9 0xde01b80390561 0x108a01cc2e101f1) (w 0xc8c0d2408785ba 0x2a60578810812f 0x26b20d2c5d71a35 0x42434f8937012e)) (q (w 0xa820f8c1c10d22 0x57c4ee429b86de 0xc3e17082668543 0xaca18acac31559) (w 0x234c46288cd07d6 0xd5a18cc8811146 0x11d4440431d853e 0x48a190c4c9063f))) (q (q (w 0xa6415041239b82 0x4bc164429982d2 0x2bc05983b904de 0xc8e09080c48543) (w 0x220440a86311105 0x260a192c847105e 0x51a194c36506f6 0xc8a0a3c1e107f6)) (q (w 0x8b420d432388ea 0x2b7c1e6422d87d6 0xf8425983f88657 0x4bc25b8264865f) (w 0x20a2132c8430f7e 0x8b2198c93714fe 0x774091422d8e46 0x8b2199c2dd05b6)))) (q (q (q (w 0x234a043c69f010e 0x212116c4750642 0x372c4c1408588c6 0x69615481a48643) (w 0xcd61d98b2d15ed 0xcde27584ed14d9 0x8e2199c333052d 0xce6197848108fa)) (q (w 0x70a19dc1930581 0xb9219ec38104f6 0x19a423487330106 0xd0e58b8502867f) (w 0xd9c1a3c4750189 0xd840a583a307ba 0x7dc03d4349800e 0x120423e82188697))) (q (q (w 0x86619b83eb0992 0x82453f827b0665 0x230445387f7103e 0x6a449a81090d3e) (w 0x120435883588667 0x62423a82810872 0x1e4a1abc3c707be 0x120414743598026)) (q (w 0x1d4c25480d308fa 0x15442a0428f8212 0x2bd4709435f8326 0x103c233414d829a) (w 0x63c2cd80510132 0x534414820904f6 0x136c6718a89069a 0x231c46d88cf11aa))))))) (q (q (q (q (q (q (w 0x26bc38181090e8a 0x29a413440518352 0x15041d582b0829b 0x1c7c3a08a410576) (w 0x26bc16d82dd0c82 0x6bc2a0418f8352 0x5cc05341af8326 0xb24151818f02f6)) (q (w 0xdd411c417b89b6 0x151c0d181388563 0x3141a580688347 0xaee41584750baa) (w 0xd2e32087410ac1 0x9ac10ac21502bd 0x2fe05f81671946 0x206441086a31029))) (q (q (w 0x13bc27683f086c3 0x152c1d683ce86c7 0xd9e2e1807e86cb 0xcda1b4c2a91255) (w 0x77407f406780ce 0x20cc069884281ff 0xdb6555882e86d7 0x10da07fc27701fd)) (q (w 0x1444583436f9686 0xb8412982ad135a 0xdc60088586855b 0x143a1c1c26f1ba9) (w 0x14440534385810a 0x81614e8204870f 0xa94494855f1719 0x13546ea801b11ee)))) (q (q (q (w 0x68c494429d8a4a 0x6c170826f0b56 0x68e4148dd51532 0x136c0bd81af0279) (w 0x22ac0f888ce854b 0x1c8c0d8828283e3 0x103c56541b18212 0x71a1c5ca81147a)) (q (w 0x340440542a5854a 0x4b609681310ff6 0x1f12098c2fd0299 0xc220a6c87b030a) (w 0xc26234846b0842 0x256c36f86910299 0x4041548312829b 0xe4e1d4843c8627))) (q (q (w 0xe5e1ee8ba51745 0x220a1ccc6410529 0xa3a0a6c873029a 0x318441e428f8b5a) (w 0xe7641987791086 0x3260e480c904b1 0x13241a983370d79 0x726239846f07d6)) (q (w 0x8b61168475151d 0x1ae43f482e30dd5 0x12045b0439f81ea 0x136c28984a7094a) (w 0x21d4439887d1102 0xe860d4870310f2 0x103c28882531691 0xe8e2e88bb70bba))))) (q (q (q (q (w 0x16ac12b832b00e1 0x874366873d0746 0x1ac41c58373046e 0x10bc1b684c90882) (w 0x24cc3658835107a 0x1c440d489af0066 0xa6a038c4570382 0x28457b8391002e)) (q (w 0x237c1e884c908e6 0x20e441e836d06a6 0xcc49986cb106a 0x95e0d48703002a) (w 0x1dfa14dc6ab1429 0x1f4a195c0d3022e 0xdb45de88d5030a 0x1b9461282590992))) (q (q (w 0x16c32480331266 0x20ba1c8c1090ea6 0x11dc048414d829a 0x1e0a1d4c0c50123) (w 0x227a1d5c7930ea2 0xeac1fd88d50ea2 0x1924722839d0412 0xcc02d82591266)) (q (w 0x484475439d984a 0xeb625b83b08757 0x168c49683df0371 0x1b9470a8b35007a) (w 0x245c3bc41b98066 0x168a1d7c83d1ba2 0x136c44d87cf11fa 0x48451e85ab0b2e)))) (q (q (q (w 0xea40d489af0a62 0x17ac0dc83af0412 0x47403980331266 0xeb21d4c119023e) (w 0xfec06c43ad8a92 0x20f442187790f7e 0x3d41d686ea8763 0x1d4c0218bc10d02)) (q (w 0x1a0435c40f58212 0x3d602180f501c2 0xece1fd83ad0f25 0x3d415a8e451c86) (w 0xea43a9839d0762 0x47c08e80730212 0xb8c70940f58232 0x1afc000427f84fe))) (q (q (w 0xf470588f105c7 0x1cc08c811d1c2a 0x168c00043a981ea 0x1dfc08c882f0f8a) (w 0x39321dac0f5023e 0xd341b743b780e2 0xdbe3e48e4f079a 0x166c2d5840f176d)) (q (w 0x136c59080c50777 0x1afc3d3889b08ee 0xedc10485eb06de 0x6a44d780330d96) (w 0x1dfc2f581bc86df 0x11dc241829a837b 0x1f243ca838f0102 0xb8c12c80330d96)))))) (q (q (q (q (q (w 0xdbc27c81bd0bd6 0x1cc08c811d066e 0x47c3bf81090e46 0x6f61da83a901ea) (w 0x4640de85eb0ab1 0x3d408f877f04b2 0xe2c1a08426837b 0x1f3c12984db0a22)) (q (w 0x16ac1d1429b8fb2 0x136c10e85970e7a 0x12d43db88c70906 0x6a44d7829b01b2) (w 0x386c13f82b50882 0x190214dc2591c32 0x1e4c0ec829504e6 0x94c12783650f6e))) (q (q (w 0x9bc0ba85e50a22 0x44c04c8a9f02c6 0xa6c33a839f01fa 0x19c096827f1782) (w 0xe7470c8e1b0412 0x9640de8233056a 0x47c3bf8119023a 0x1c8c02d868b00e6)) (q (w 0x1012033c0f50212 0x1d4c25b82eb15aa 0x19c1dc40f58212 0x31840da87c881fb) (w 0x22920bac7d90ee2 0xecc2d183ad036a 0x24cc0ba81090ea6 0x6d444f41758066)))) (q (q (q (w 0x5d43e988d5030a 0x1d4c08f81190762 0x16c08486e50c92 0x1cc03380fd0066) (w 0x3f623b87b680cf 0xec02181a10dfd 0x2c0f9808c82eb 0x4740ba81b8837b)) (q (w 0x5d603381010232 0x89c0298b650a69 0x11ac15a405383e6 0x3741ef8c5d004e) (w 0x7cc15e86ff037a 0x19c0298119023a 0x14e0ba8119023a 0x1e4c3b881850f05))) (q (q (w 0x12d413a825081bb 0x11040c981df014e 0x16f416088eb007a 0x25c42a382d90402) (w 0x2ebc4a58c1d0dba 0x73c6b3815102de 0x464039800b03e6 0x16c324868b0076)) (q (w 0x24cc2dd81c10e22 0x40470a82090066 0x14c08e811f00ce 0xfb406c40a78772) (w 0x210c3bc87bf105e 0x384c25b85ba8373 0x2cdc2cd41d9807a 0x1f3c72784db0796))))) (q (q (q (q (w 0x41465b825883bf 0x192430282c105d6 0x1bfa082c20900b6 0x4140ef41f38322) (w 0x4160d489af0412 0x3740a683ed04b1 0x16c32481c1184a 0x3760dc81090ea6)) (q (w 0x7640f98105036a 0xcc37289330372 0x47408f8119014e 0x14e039806700a6) (w 0x29e27c83ab1915 0x16ec25585eb1669 0xcc4998175007a 0x46408f811d0202))) (q (q (w 0xb0c110403d80ce 0x4161548209141e 0x29e08e80a700a5 0x309411d840904b1) (w 0xc4c29281b50c16 0x19c01e8e35014e 0x762053c11900a6 0x6d20a6c0331266)) (q (w 0x1b9434580dd020a 0x534019805b0372 0x19c01e8073014e 0x46408f811d00a6) (w 0x252c1318326807b 0x1e42029c2090b5a 0x1054060405580aa 0x14ac1b385e080cf)))) (q (q (q (w 0x2c01e882080e7 0x208c0808826814f 0x2c2d183fb090a 0x4643de85eb1032) (w 0x4743cd811f0eee 0x306005803d101e 0x5041ef81bd1045 0x12dc17580a701b2)) (q (w 0x4643de80c11052 0x306005803d101e 0x37623b812100bd 0x1ef42f580d91051) (w 0x30440a83ed0232 0x2c01e811f0eee 0x12ac12084cc8203 0xfb4080881901b6))) (q (q (w 0x1ddc05380c1102a 0x203c08c811f0f7a 0x23c201ec00b007a 0x2c5c15140a7822a) (w 0x30602d868b1296 0x406060811513ad 0x3854082c11b0ef1 0x20f40848119828e)) (q (w 0x50601e882b1082 0x7740eb82db0695 0x42453f82c90e8a 0x29c04d414d84f6) (w 0x38043bd409b807a 0x25944258c61090a 0x45436340a790b6 0x1a0421689d482eb))))))))) (q (q (q (q (q (q (q (q (w 0x76608a87d6837b 0x11dc0efc1150f3d 0x80608d879c83e7 0x1de40a88129013e) (w 0xa8c0e981e1039e 0x1fa04fc05b0d16 0x165a110c5311686 0x2c12113c4ef09d2)) (q (w 0x103c28082b90a22 0x2642358469069a 0x1c0c02d868b02c6 0x29c43df42338352) (w 0xf4415818d0546 0x212a0c6c1090d3e 0x90642d8a9d01a6 0x1d4c34f84a900d9))) (q (q (w 0x46c0dc424f8212 0x6dc3bd4251822a 0x98e08a811b1012 0x252c16e81550c81) (w 0xa1413c80f90a72 0x16c34581090d3e 0x8240d489af044e 0x55608a87c481f3)) (q (w 0x9d649b8a110f6d 0x210470a82cd0209 0xdb441e803d1056 0x77e0ef87c0820b) (w 0x2a7442585a3090a 0x4ac091427f90b2 0x252c16e82db02e6 0x16c34582c90546)))) (q (q (q (w 0x8240d489af044e 0x1ce03985e48247 0xdac1ef801b0315 0x8e41ba803482e7) (w 0x29a412e40358d82 0x95c038805e84bb 0x1c641d824b105e 0xa0c15182e90395)) (q (w 0x153427e856d0ad6 0x6441bd8301069a 0x1c42f588331b42 0x6a4381824b0bee) (w 0x10bc41c88350fbe 0x20f407f81411076 0xf441581090d3e 0xe241cb80708397))) (q (q (w 0x210c0a28a5b0322 0x20ec0a0883d0396 0x1c441258839085e 0x18c51f40718382) (w 0x2b44ef81cf14ee 0x58c1c6814302a2 0x44c04c8025153e 0x6441bd860501a2)) (q (w 0x92c01e85eb1b42 0x506104805b0d16 0x233443d8219117d 0x42439186ed1192) (w 0x72e19988c4828b 0x251403483bb0b39 0x1a60d489af04fe 0x1ac0eb82db03d5))))) (q (q (q (q (w 0xa8c164812b02ae 0x16c345894b153e 0x6a44d78209044e 0x1ae084869f01fe) (w 0x228c155834f0451 0x6ec03585d504f2 0x10fc11383a107d6 0x6a44d785970b36)) (q (w 0x70438886b10412 0x7ae12581cb09b6 0x7ae0f584750631 0x16bc24081af1be1) (w 0x7ac46981c716a2 0x1c4438180c90d62 0x165c2cd843f0382 0x26bc12581cb09b6))) (q (q (w 0x3260a282090352 0x1ebc0a2c1150fa1 0x22fc44e80f9040e 0x89c3fd88c910f6) (w 0x7ae0d489af0412 0x6a44d78bb70c31 0x11cc11a873e8433 0x2edc138805f1482)) (q (w 0x13240dd86b100d6 0x103c21f85ab0432 0x92c26d859b0b2e 0x70438881090dda) (w 0x6a44d78209044e 0x129415842198ba2 0x13245a785ef0452 0x21c44d827107d6)))) (q (q (q (w 0x8643fb812310f2 0x82411381090dda 0x7ac2e881a9135e 0x1ffc15288c08433) (w 0x89c0e087110e06 0x8640d489af0412 0x1a406485d103d6 0xf42fb81410bd6)) (q (w 0x1a603882090496 0xf406880eb030d 0x274c04c82d28193 0x32f20a0c0430226) (w 0x13242cd83890946 0x211c429894514b6 0x424376885b10aa 0x70438881a9135e))) (q (q (w 0x72c02981c2830f 0xf42e5833d00a2 0x1a2c08487450496 0x8240d489af00b6) (w 0x6ec587806a80a3 0x16ac2cd81c10e22 0x6a44d784db0b2e 0x16cc12e40538412)) (q (w 0x220c1af854905a2 0x1c8c26d859700a6 0x82411381c10e22 0x1a7c07f81a9135e) (w 0x75c12240538212 0x231c0438271159e 0x4b4029812310f2 0x17440f881090e46)))))) (q (q (q (q (q (w 0x8f41bc8aba80a7 0x10fc0378df103c6 0x16f413882770c76 0xcbc2cd85970376) (w 0x136c17089ad035e 0x230446a81c710fa 0x1a7c02880530ffe 0xcc36581090dda)) (q (w 0x26bc11381c10e22 0x5040c381f10352 0x824064805b0d16 0x1460388069007a) (w 0x19140878a0d0129 0x11c01f81cf1356 0x50c0a880b513be 0x2640128163071a))) (q (q (w 0x4bc0898115022e 0x181416080d105b2 0xf46d0819106f6 0x16c324868b0496) (w 0x14403480710412 0xe4407c872680a7 0x7c44638883114a 0xbcc11182d080d7)) (q (w 0x424391812d00d6 0x144029824103e2 0x1ae0388069007a 0x21f444f832b0721) (w 0x9040f8806b11aa 0x1a401e805100a6 0x3240a0405180e2 0x16f2029c05b0d16)))) (q (q (q (w 0x42434f8297038a 0x1a6104805b0c92 0x1ae1fa81e500bd 0x1e7c52780ad0225) (w 0x9fc02f84850cea 0x92c42c806b03ca 0xf441580510552 0x18bc1638b5a80d7)) (q (w 0x2594425841500ce 0x824125812100be 0x2038c0330dca 0x2064c3750452) (w 0x3e627c8a15071e 0x3e405080670001 0xcd406482370d56 0x211c54e84c90882))) (q (q (w 0x82442687e300e2 0x1b2c08487230dda 0xaa403588550066 0xf4429882b00a2) (w 0x17c1fa810480cf 0x92c01e8317013e 0x20f403380510552 0x1c6201822880d7)) (q (w 0x259c000882f06da 0x20ec03382a900ae 0xe2447940a180a2 0x4546e883af091a) (w 0xabc5a781b08193 0x1cc1d280c906da 0x42f5879d082a 0x27c137827104f2))))) (q (q (q (q (w 0x13e412580a100be 0x424376806700a2 0x20d43ef80330dca 0x1ae03585d1107a) (w 0x1a44eb82df03b1 0x1ce27c812304f6 0x27e02f8ad508a1 0x6a44d7824b0242)) (q (w 0x28627c812304de 0x1f9c3d1820702a9 0x21c03880968193 0x3240bb827b07d6) (w 0x1c4402d86490212 0x26bc10482270382 0x1c609182790352 0x3843d883bd15c1))) (q (q (w 0x9bc154805700e2 0x28427c812304f2 0x92c00085eb013e 0x48c13781a9135e) (w 0x19c035807309f2 0x8043bc405780a2 0x1c8c0c682f304f2 0xf4415883b0212)) (q (w 0x19e02b8843107a 0x17c1d681f30f81 0x216c42a80f110a6 0x46c2a9406b8496) (w 0x369444187b7010e 0x9ec1048109025a 0x2352038c12304f2 0x484038809f9b4a)))) (q (q (q (w 0x14a038c4f90412 0x1f62029c4110412 0x4542398b4f0512 0x220c3db84c9010e) (w 0x4b40298da50dda 0x26bc10482270212 0x9e4138827b0352 0x1c402f809f0246)) (q (w 0x13e4125803d00d6 0x4243a9805700a2 0x2102028c0670412 0x42401e882b0232) (w 0x15e02883b880a7 0xa4c033c4430b69 0xfdc1be825280d7 0x26143a0806b05fe))) (q (q (w 0x14c2e8826705de 0xf441588350fbe 0x144084869f01fe 0x15c421803d1056) (w 0x3832029c83b107a 0x26a035c115022e 0x1c601e824b0702 0x532043c0a710b1)) (q (w 0x70c4d688bb19c6 0x140968051067a 0x14c12581090d3e 0x2b3c192409b807a) (w 0x216c42c80870a26 0x14024809b10a2 0x42434f86ed0e46 0x1601e80570496))))))) (q (q (q (q (q (q (w 0x1260f280f100bd 0x1ac09740878496 0x70c15182c903c2 0x140388087067a) (w 0x1601e80570496 0x25944258117167d 0x6d4120406b807a 0x1d4c1d687c100d6)) (q (w 0x14c02881090dda 0x15c42d885310aa 0xcb422a406b807a 0x1c611284170976) (w 0x22fc0ab83510a01 0x66403a871d0ada 0x75c0d9830f095e 0x16c324812d05a2))) (q (q (w 0xd8c49b81a90e06 0x9dc138875305c2 0x1d6084869f135a 0x75c29c84830615) (w 0x9d43db8441094e 0x22941ef80ad04b2 0x6d40d689df0226 0x14c028824b037a)) (q (w 0x235407f88bb1016 0x15c084869f00d6 0x1e4c0f08124810f 0xf408a811b025e) (w 0x1a7c03580871c3e 0x21e02b88d50212 0x45408b855304e9 0x14c02881b50722)))) (q (q (q (w 0x220c46a88cf00d6 0x137a043c057010e 0x15b437e88bf049a 0x6cc5a7830f037e) (w 0x16c324812d00ea 0xd8c49b81a90e06 0x26b4138875305c2 0x37c203ac1090d3e)) (q (w 0x7541bc83f30886 0x386c3c680d9080a 0x1d4c08a811b0fa6 0x9dc138893705c2) (w 0x1ec4084869f135a 0x1ac04380750072 0x14c02b80050ba2 0xd46f1407580a2))) (q (q (w 0x1f443d7878b00e2 0x12a4259856f1bea 0x2d3c18784b7095e 0x4b416882bf0366) (w 0xcc36589370ba2 0xb84084875306c6 0x10c0c28ada806b 0x316c09a87d31c36)) (q (w 0x1d4c07081cd022a 0x1b9402d86490212 0x232449b81d30066 0xb2413880350f62) (w 0x144002807505c2 0x14c03580870072 0x34c44f407180ae 0x1c408d877f036a))))) (q (q (q (q (w 0xb2413880350f62 0x1402b80510072 0x14c04382e100ea 0x29dc4dc400580d6) (w 0x92c0fa811b039e 0xd601e80051056 0x1460c982e70581 0x1312029ca050225)) (q (w 0x211c1f682590bd6 0x54404c805280af 0x1c64a58a9f00d7 0xf402d868b1056) (w 0xf419182ba80eb 0x1dec42c807500ae 0xf402d868b006a 0x205c035894a806b))) (q (q (w 0x1a2c01a811514ee 0x20ac104824b00b6 0x96201ac3b9007a 0x1904144823907e6) (w 0x80c3bc87bf054e 0x120448f811b022a 0x73c0a88e1508fa 0x1a7c34581d30356)) (q (w 0x42402d8a7f0592 0x210441a87df006a 0x15e01e824b062e 0x10c5d08c7713a9) (w 0x247c58b8a7e80d7 0x136c09e817a80eb 0x1d44668807118a 0x17dc2b4806905ba)))) (q (q (q (w 0x1c0c02d868b006a 0x26bc11381c10e22 0x1402b82090352 0xee402b803500e6) (w 0x5c410182fa806b 0x359c0a8816f02c2 0xa8c0e981ab039e 0xec2fb824b0592)) (q (w 0xf441588350fbe 0xee402d868b000a 0x20ac08a879d04f2 0x2faa02bc103007a) (w 0xee41548a8d0486 0xd401d805700eb 0x1ba42914057800a 0x24c654817106ee))) (q (q (w 0x73c6b3815102de 0xa8c17882ed03a6 0x174401d85690592 0x20ac41d88350fbe) (w 0x6a43818839007a 0x92c00280350772 0xa0c0ea8778810f 0x4f43ce82f10236)) (q (w 0xee4217808704f2 0x20e40d48703135e 0xd42e885f70ad2 0xf441588350fbe) (w 0x1d402b87bf000a 0x15e01a80050076 0x54404c830713a5 0x38a03ac94b153e)))))) (q (q (q (q (q (w 0x1814245803700de 0x19543328193003e 0x9f452087390e7a 0x4543cf807504e6) (w 0x1a2c2e885f70206 0x214c3f1822700b6 0x82401e89450b36 0x7e01a81a9135e)) (q (w 0xde02d868b00e1 0x290439e80510cc9 0x1f0401b8231032e 0x186c4288945003e) (w 0x17dc01e87e310a6 0x1c0c02d86490ba2 0x6a44d78209044e 0x4f200fc057006a))) (q (q (w 0x27dc0a240378676 0x16c32480970f5e 0x6a44d78209044e 0x63c01b405184f2) (w 0x1c0c02d864909b6 0x82411381c10e22 0xde13b81a9135e 0x262c50385eb1cad)) (q (w 0x15a401b87ad022a 0x16c32485d10bee 0x30413c8005006a 0x58c11982f680eb) (w 0x4ac28a87f704aa 0x304137805100ea 0x1a2c1258209003e 0x15c0d489af00b6)))) (q (q (q (w 0x33a200fc3b9006a 0x5442e2894b04de 0xaa4546850b0476 0x7c1dc85250076) (w 0x1402b805b0d16 0x74c046401f806a 0x454132403587be 0x7c01e88411c2a)) (q (w 0x216470b861a8077 0x1a4080812e80a3 0xf401d820900a2 0xb142c3403b803e) (w 0x64418085470bfe 0x4e415181d3039a 0x14608486ed0d3e 0x1efc141803501b1))) (q (q (w 0x46c08a812f0372 0x210c02882790f3a 0xf441d882b1072 0xd6002801f0496) (w 0x36944058037118d 0x6fc037820e806f 0x1f8c104824b060a 0x54c14a4051807a)) (q (w 0x55c02885fd07f2 0x19843208709020e 0x1c40cb828d0276 0x216c2d9835f0b36) (w 0x214c30d8851128a 0x42437685690fc6 0x1c0c02d86490d16 0x89c2e881c10e22))))) (q (q (q (q (w 0xd40d489af0412 0xf4002801f0076 0x48c405817a80a3 0x1c44084869f135a) (w 0x26bc10482270382 0x1440f880370352 0x142b480350412 0xd601d85d1003e)) (q (w 0xa5c09781151c29 0x20ac084869f1082 0x73201bc01f007a 0x12c3ce403b86e2) (w 0x74c0f48a1117d6 0x34c1ef8abf0076 0xd401b81b51066 0x7c421803d1056))) (q (q (w 0x6140ef404b800a 0x6d442d884b090a 0x19240848753006a 0x12c01986e500b6) (w 0x14600f803d10a6 0x2fc43bd8a45036d 0x4540f481f511ee 0xf7c3e08abf0076)) (q (w 0x197c4258259030a 0x216c0288859036a 0xd4125803d10a6 0x16c32481090ea6) (w 0x12c00f80330dca 0x4547094051800a 0xf446d8297025e 0x15e00f81090d3e)))) (q (q (q (w 0x6d4451406980a2 0x199439e8067050e 0x9dc08d879103aa 0x26b440382d504e2) (w 0xb841b18631126e 0xd401e806900cf 0x12c08487530d3e 0x16a43c9406980a2)) (q (w 0x129c14a81170c82 0xec3db83df04b2 0x4bc16d81d3022a 0xf409c82a305ba) (w 0x14402581090d3e 0x6d445288bb1016 0xee00f8005006a 0x2b0c14180890b45))) (q (q (w 0x45409787d91842 0x229401d82790f6e 0x196c01e880b1176 0x144025801f0212) (w 0x358a01dc035036a 0x6442d380d11286 0x140348bdf039a 0x7c125893703a6)) (q (w 0x144025803b05c2 0x1bc12787a680df 0x1a40da803b0072 0xd6025803500a2) (w 0xd201cc24f10e5 0x92c00f803d0092 0xf403380570077 0x1cc08487530d3e)))))))) (q (q (q (q (q (w 0xde01a803b006e 0x24a42a3809d07e1 0x216c00d81090ea6 0x7c07880348037) (w 0x7cc02f403b807a 0x92c00d812f0076 0x7c0028035006e 0xf542ae401b807a)) (q (w 0x62c1d383090942 0x2642f4808f01da 0xa8c094812f03a6 0x142400d803d0592) (w 0x7c02d868b0a4a 0x141548a0f02a2 0xe0c2448037006a 0x283c0b5801f02e6))) (q (q (w 0xd401b80050552 0xec1c181228077 0xd4002801b09f2 0x16a417f403b806e) (w 0x1de42a383e308e6 0x7e449485ab00be 0xa8c0e98a9906fe 0xd4002824b0592)) (q (w 0x1d4c34f801b006e 0x210c41a87df0212 0xd401b8383003e 0x387a024c03b000a) (w 0x4bc0e9837f022a 0xf416489ad0546 0x6c01b8035000a 0x7c084869f0076)))) (q (q (q (w 0x1401b83830092 0x12a41684005806a 0x203c41188291032 0x6e002803d1022) (w 0xf6a00fc7430225 0x1ddc00e834d06ae 0x51c0a7851309fa 0x209c40f88210b1e)) (q (w 0xf4408881b1046 0x6a43818109000a 0xd611581c10e22 0x6a00fc307003d) (w 0x8ac00dc1b50772 0xc8c4134035806a 0x19f201bc005006a 0xd401b8299017a))) (q (q (w 0x14e428b8398806b 0x1e6c2a5854d09fa 0xdec08a8301069a 0x81c6d087bd0322) (w 0x206c3ed80010bd6 0x1a7c2c788211046 0x6a4381881f0a3e 0xb440cb8130806f)) (q (w 0x20a40b28549126e 0x6a43918703006e 0x207c410858f0a3e 0x203c3ed881b1046) (w 0xde002803d1022 0x79c0c4804d00c9 0x7c1a2802d024e 0x2f411081830a62))))) (q (q (q (q (w 0x38440ac8785007a 0x305a016c5eb040a 0x74454380ab04be 0x18d451380470226) (w 0x1e142f5802d19ba 0x33ac4a489d4805b 0x126208803b8086 0xd401b8785005a)) (q (w 0xde4a98194805b 0x11a454d85a10bc5 0x2e4c14f80b104d6 0x75c051875e8097) (w 0x1524254863707ca 0x20840c8882905c2 0x6d440c8da10772 0x2044407881b1046))) (q (q (w 0x1360168005007a 0x249451d804b024d 0x2f448e89d5003e 0x7e3c2803d0c72) (w 0x49c20b84c31009 0x8c0558261008a 0x44c0ad81ed03a2 0xdc02380410736)) (q (w 0x18d466e800d144e 0xee401d8623003e 0xf4016804d0f0a 0x4543cd400d806a) (w 0x1f6c10387bd01ba 0x12bc001401f9036 0xb4449b82ad0a72 0x403588290f36)))) (q (q (q (w 0x42434f801f1032 0x1f6c40d88231042 0x1401e8811101e 0x5f2001c00d006a) (w 0x274c0ce865300c6 0xc0b48983039e 0x56c087401f801a 0x28343228127012a)) (q (w 0x194c01f80631356 0x7440e789d30642 0xee418e810d140a 0x3400f800302d2) (w 0x3522001c03d006a 0x8bc089400d8606 0xc2f583491792 0x1ef200fc005104e))) (w 0x5940798a77022a 0xf4408801f1052 0x7e0028827101e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980508762),(1,16107823290),(2,1523767),(5,1581239),(6,1040456320841867378),(7,98967590600843),(8,1941675),(9,9298122851646505082897),(10,1612415116274950179),(11,517972787932028935),(13,131953879072882),(15,9150621002286170030195),(16,126458199736422),(17,14161666199),(20,76170222544830300112478287),(24,1761467),(25,428),(27,100617394978955),(28,75263675979237051440046139),(29,120410416275590),(30,1581242),(33,14698537099),(36,9298091360539343110259),(39,104581233963612967367802962),(41,12483608726),(42,30511612167709800151641673470340260763679257591842),(45,432),(46,1117024664419754118),(47,14362787926),(48,1121528813870047413),(54,114859759901061978576658491),(59,5132066180085239663282941448077427),(60,8043645193032022056987),(61,126456119214201),(62,7600923351761841406008),(63,14228750536),(64,14315155341340563955791),(66,64987548226604016281632883),(68,47189622319130328845350733151530623002),(69,15906488491),(72,8043618171440163872855),(84,127006478434358),(87,15503646784),(89,1085494516138827890),(91,7932924208294927843466),(93,9187320822454533054599),(95,118209782014066),(98,14362820694),(99,819741454247182390),(101,504460888263721017),(102,8523413693231168536710),(103,1117012564825006160),(105,8389353552),(106,139100435464246),(108,8389263389),(112,16107331696),(119,1040449174217523315),(122,1121497470674100253),(126,138548666662999),(132,413),(133,65894353303307921782210586),(136,1040449175492681843),(144,15503909071),(151,1135012671697158205),(153,91819019944070),(155,842273747645841542),(159,95117554827398),(163,1855549574513958929),(165,76473708761179823164465352),(175,12416614566),(178,9297996782740225589302),(182,8523413693231168675955),(186,105563653349440),(188,68725584314442),(191,126454374121559),(192,119857035821072),(193,1121514517198987417),(202,100617394978988),(208,102266125508746),(209,623997044324473744317131218998),(210,9150666051476583276659),(211,1117006519592108152),(212,420),(216,36271944012010680419221538),(218,1794162),(219,927847082529128465),(224,416),(228,7464798344880947003146503293952079),(251,968376186748067955),(253,98967590600871),(254,752164366870962246),(255,424),(262,481935743771099215),(264,1532018),(265,1841990940500246534),(266,833266548391329906),(267,74962256289208513695506547),(269,307039356319764441765379637276),(270,1805998431794724936),(271,517964540790104090),(276,481935193277063238),(277,1117024664419778743),(278,106394770402125180602794071),(279,136351656894518),(284,1837523629186318408),(287,1117025214578221232),(288,9298239996920776360000),(291,1441220608355999797),(292,3793263735438554786575352534868118),(295,1121465032799428667),(296,1135020368278528058),(298,517972787932479526),(300,753744),(301,75264155630656302309892268),(305,1135020368681181248),(308,1837537374155546696),(320,8120926288),(321,4362567728),(323,68727262109756),(325,1121496924475826326),(327,37783396492998536334180443),(331,1441218405574606903),(332,15503646870),(334,76473745654668519332560950),(336,72846303892336856907612274),(337,4362534960),(340,1859699),(341,36271464324609369694601240),(342,792356885387109370616087060539),(343,224307083665484),(345,3948067152569081397327),(346,1135024764311765072),(347,104580127104928642834628634),(356,4362567736),(357,131953946189936),(360,563012082002829371),(370,569518312461471699435135221875),(372,6107562013),(378,563012083009577008),(380,1116979029653635192),(382,8295815047059457006203898740146210),(387,10537320587),(389,247613398103517349159771635746),(390,9298244490073432522924),(391,2535598340524442599377112110948386),(392,14429929607),(394,856730677555827115299032498235),(397,562985691509047338),(398,136904701304985),(399,136353266982990),(404,1040451375120113847),(407,193522435743821),(408,9297978734806611484720),(410,911224822743391341560090714189),(411,202317723639887),(412,15054128499943426261071),(415,5030607100018075736858147146612851),(417,1612345298024710193),(419,14362820729),(428,9298122862643030843471),(429,14352026303791855362054),(430,1040455773166624934),(432,104580127104923145276407834),(436,127558852468851),(438,1080977172749492282),(445,119860660584619),(450,571996610391704227035112325235),(451,1049401942277414950),(453,7505108120034717823776222620835938),(457,2028471242300452216018334853971974),(458,129361814882671981649944602),(476,2072690),(488,12322934004626561294350),(508,23623073872),(512,139104932995150),(514,1711436585662906428),(520,138553096355955),(532,8486466157489234174016),(533,120410953146515),(538,842273746773524594),(541,16644751517),(585,1558296054712582170),(610,981890282352779328),(611,106394770402106484743864407),(612,193521630543951),(614,12765628834750780792858),(619,101167351881842),(625,1884387),(655,3383355),(668,1441187618846318617),(696,132505044328562),(697,6863013045421294633075),(711,1035927977571672118),(722,968374537346556018),(723,32989308600346),(736,8338887703498350567538),(740,106394770402113085169139856),(742,8486367028261465620518),(745,986406528176316550),(749,103367400792108542871592982),(771,1441187618846343197),(785,136901480063090),(787,409863304178384925),(794,1035945575932575878),(796,118209782112370),(807,3350799),(814,3514653),(815,105560767438912),(819,1666451723256750181),(820,837770146072289395),(821,120410952876146),(824,3350823),(830,136353804640407),(835,968354193495605302),(845,136354072313943),(852,3547457),(855,12282183815),(856,1630361895557636173),(860,1080944184179867760),(868,3481935),(869,3514703),(875,3514711),(882,3514715),(890,1116972981198831736),(897,3449191),(904,3416427),(914,856720401243530424248489656346),(916,7896143326083057901707),(921,16644497562),(950,16174735529),(959,131955220938833),(962,13893034119),(1006,819735405792378934),(1020,126456388042891),(1028,1135012669683376192),(1048,1085473074722341016),(1143,1085470326815826055),(1153,3481959),(1166,14429905050),(1169,108205650081569638412247110),(1170,118211393167510),(1173,127558852821175),(1174,1558295503815794717),(1179,68723839295536),(1181,3383643),(1185,10336018567),(1186,1035933475129811008),(1196,136353804632118),(1206,12550586507),(1207,15503540359),(1217,15503646890),(1218,123617277192009961460531234),(1223,12550717579),(1228,12550799499),(1238,1441220604597854264),(1239,3449203),(1241,119860660584586),(1256,16174653579),(1257,12483608714),(1258,9799024774),(1271,100616790794378),(1275,35738087718941),(1279,3481963),(1280,1548461),(1282,12483608731),(1295,8855473096552094556231),(1299,1035945575932190859),(1303,100615649837142),(1307,101167351873674),(1309,113809856536715),(1315,9150620994039631102016),(1319,986393881913376832),(1329,1558314196654440474),(1339,1116998272919207993),(1342,136905573720217),(1347,8597218683924583366790),(1358,1080977173152145472),(1367,981886983818403975),(1373,12322888955985366491143),(1387,16711065657),(1405,127008761258150),(1408,12322906976431257542670),(1433,1117025214578606253),(1444,921139219441970303187357958226),(1447,123616834470152191827386402),(1448,13208413748962376736809),(1461,88860217178770492046499846),(1482,16174629009),(1489,126456052400262),(1491,1558330689396105298),(1492,16174596241),(1498,102816619585687),(1507,12550717595),(1513,7859137233648148988040),(1523,1121514518809747640),(1527,102815814008966),(1541,16174653606),(1549,1139547061341700269),(1551,105563317526592),(1554,138553096110173),(1557,136353804664890),(1558,12483747975),(1568,56826413423925238221193367),(1571,14429667463),(1573,968374534997622918),(1597,16644243543),(1602,117660630319168),(1607,117661569843278),(1614,1080977172481056822),(1637,120407731650694),(1638,12349530250),(1641,1859763),(1645,10537320595),(1646,8486484176286797348998),(1653,12282159242),(1663,12282183827),(1667,13355924648408021327914),(1700,127005942538418),(1706,1121521114201645228),(1729,6863017558368784269427),(1732,282280555275775397087943393307),(1744,1035947774955667626),(1745,1392689),(1800,139104932520117),(1802,136351925338170),(1804,1135020366264770638),(1825,131955757875312),(1829,14362542186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457762 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x274c2f28151070d 0x10440b2804304de 0xc1e3801f0802 0x207c410803d1022) (w 0x74c186401f800a 0x20444138b330662 0xb6002880f007a 0x203c414824f1031)) (q (w 0x44016803d1022 0xee40da8da106f6 0x7e0018005003e 0x2562016c4010345) (w 0x2044407802d0242 0x1401e83c70006 0x2f4c093401f803e 0x247451d80e70056))) (q (q (w 0x20c2015c07f017a 0x27540d0829101ca 0x5740fd802b199a 0x2f448e892500a6) (w 0xae6168003007a 0x30b466e8a270e65 0x24940a5802a805b 0xc60d802d017a)) (q (w 0xae00f8c2d0076 0x7c0158c2d0091 0xec20084108057 0xc1e3802b0f0a) (w 0x7a401b402b803e 0x3e001876d001e 0xb666e863913a9 0x16941838a3b024d)))) (q (q (q (w 0x1fa01ac0bd123a 0xe6c2b880230b82 0xd451386350226 0x138c01d802d001e) (w 0xac001803d185a 0x1604394400f803e 0xd7457d89d3039e 0x5a400182a91256)) (q (w 0x14a011c01f001e 0x5a40da83290cfa 0xae00f800f0046 0x2cc015806102bd) (w 0x7c00781690046 0x45c55740038006 0xba2007c0b90226 0x181c25580db0112))) (q (q (w 0xcc32e82df13ee 0x1f5c00fc1090d3e 0x22dc40388a305f2 0xe52011c07b0e66) (w 0x293c15b402b8dca 0x11a4089840f01a2 0x1b9400181f7017a 0xf400288110066)) (q (w 0x19c400b8b6a805b 0xabc1e885cd09fa 0x1ac401680c50852 0x1c0c3888853128a) (w 0x6a40e082590d96 0x2a7405788510066 0x213442a88471022 0x5e0018005007a))))) (q (q (q (q (w 0x12143bb811b0f35 0x208c4138109028e 0x85a016c017000a 0x5b41154035834a) (w 0xb401a80030552 0x103c1378be6805b 0x1cf45a78b490546 0xaac11c821d0a72)) (q (w 0x163c358838b06e6 0x208c40d87db0ba2 0x1a7c22084571042 0x6a44d7880f0a3e) (w 0xc00281c10e22 0x641ba835a806b 0x458082290102 0xab4414803509f2))) (q (q (w 0xcc12c869f0d96 0x206c407802d0a3e 0xc64e8821102a 0x115c00280171046) (w 0x207c15980d48033 0xd5406f8058806b 0x8a458087250c9e 0x42f582af03c2)) (q (w 0xd427c83350362 0x1b2c37282ad1052 0xcc12c869f0e46 0x208400c80c50212) (w 0x208c40a8c9d0552 0x1440787db1036 0xb42e880170006 0x323c08a8e188003)))) (q (q (q (w 0x4c08d87928033 0x1f3a009c8c70f6e 0x34c06c81c902fe 0x96423b80190026) (w 0x1b2c08487230dda 0x45c70c40358066 0xdb43bf888305a2 0x44a01bc00307d6)) (q (w 0x247201dc0bd0ba6 0x11a401d82e50106 0xfe05e81f70006 0xe1423440418002) (w 0x405e804102d2 0x1dc6c140418552 0x10e14f80ab0516 0x96464780191c22))) (q (q (w 0x46c64740458006 0x10400080450efe 0x1e9a022c02d0006 0x392c01082b30bd6) (w 0xaa40b68e110086 0x861f58003018a 0xbd413481dd05f9 0x11cc01080350026)) (q (w 0x54264833708ee 0x1c8c381804507d6 0x5b408481a90dda 0xc1548041018a) (w 0x56000802d002e 0x15cc0b4803b05c9 0x5e00181f7017a 0x15cc010c0ab1c85)))))) (q (q (q (q (q (w 0x287c464825502a2 0x5c06280031182 0x444000801501c2 0x400a80e1002e) (w 0x3ac40440018006 0x41dc82590482 0x247401e8003153a 0x56002803d1022)) (q (w 0x11dc3cf83b904c5 0xc01e8015018a 0x400d40158002 0xa6405f805c8037) (w 0x2f4335402d817a 0x312a01dc0010036 0x9646128307017e 0x5401d83b9006e))) (q (q (w 0x400d8639017a 0x103c5d3891c8037 0x20a201dc0bd08d2 0x206c3ed830f0772) (w 0x14407882108ea 0x6c06280150002 0x28dc10a826c8083 0x1c00481670172)) (q (w 0x26000804100ba 0x2414c80ab18f5 0x26020801b018a 0x4c15682510f39) (w 0x96401a84770032 0x5408480370d3e 0x241dc8003018a 0x3200ac0010036)))) (q (q (q (w 0x274c4c1819d1aaa 0x5a414c80b9019a 0x6c0208009002a 0xd1a004c0010006) (w 0x208c00088d3005a 0xea006c0050012 0x12a41fc86ed1276 0x344015892c802b)) (q (w 0x1dfc08b891d0fa6 0xe3c46a82e1002a 0x2f4335889f0772 0x32c491401590fa) (w 0x11bc4d6832f053e 0x240c35486ed1c86 0x7fc02d810911aa 0x3141dc8a1f0042))) (q (q (w 0xf442a88c1002a 0x14411887d107a 0x2324001800d0002 0x334c6a440018012) (w 0x3344c1819d04b6 0xa6405c80bd0d72 0xc006800102d2 0x14004882301c2)) (q (w 0x2621580168003 0x312a006c0b90cd1 0xf40544015988e 0xda414e4019800a) (w 0x42928005007a 0x140d1880e8037 0xda400d80190002 0x1e6a00dc0010a4a))))) (q (q (q (q (w 0x860028827090a 0x7d40008011047d 0x291a008c001172a 0x44010402b8046) (w 0x12741b040118236 0x44c23480d1081e 0x1b9423a80c5045e 0xc00288270066)) (q (w 0xc37685c88043 0xd623a88cc805b 0x13a01bc003067d 0x201c44088c500aa) (w 0xd423a84730d36 0x1b2401b80c50cce 0x26bc01986e503fe 0x17ac01ac0030352))) (q (q (w 0xde01080ab022a 0x1c0b381a103a1 0xf40158e14800f 0x306c01b85eb000e) (w 0x1e00880210002 0x424376843b098d 0x8400480c50006 0x2ac08a80348057)) (q (w 0x424003802b005a 0xb22003c0110042 0x1ef44078a7705be 0x46c5d4811702d2) (w 0x40028019007a 0x12bc240830a8023 0x76c0ea84b3048e 0xcc441482810d52)))) (q (q (q (w 0x1ddc2f583ed00b6 0x1f6c40d8815104e 0xae0018005101e 0xac154800902d9) (w 0x1c00c80030022 0x314117846a8033 0x20841148475069a 0x209c3bb881907da)) (q (w 0xae0018005102a 0x5b405e808508d1 0xac0b482a90a1e 0x1c00180190022) (w 0x4608d8e14800f 0x86c109820b0635 0x6443588d070472 0xbc5d1858f1042))) (q (q (w 0x31408980b50fba 0x4543cd84770906 0xfb412c8abb0882 0x40c06381170eee) (w 0x206c3ed803d1022 0x203c40f8003102a 0x7fc4ff86c9000a 0x11dc18880c48033)) (q (w 0x1400c81150f36 0xf460f40198036 0xbe09985728057 0x24dc1a984db0685) (w 0x1e8c3d687af0026 0x11dc06280030f3a 0x3140ff89030056 0x45400d85eb0012))))))) (q (q (q (q (q (q (w 0x28ba004c0070032 0x2f400b830701ca 0x5e003801908ae 0x346758cdb005d) (w 0x1eb200cc0070032 0xae3d187a70bb6 0xc1c04c802f88ee 0x31401986d70032)) (q (w 0xc08a8009002e 0xe4a004c0070036 0x1514036801d069e 0x20a427f859509fa) (w 0x35c2f5858f1042 0x64431385a71032 0x17942d58511039a 0x240c4ff89af0bc2))) (q (q (w 0x74c137869f0ea6 0xb2408481ff0352 0x6c16f881f0506 0x1f6c40d88150f7a) (w 0x1401e8811101e 0x17ac43940178006 0x20bc07a801f1106 0xc42388750fce)) (q (w 0xc3e28019807a 0x9ac0068cca803b 0x2400b829f0156 0x1014009400d800e) (w 0x1dc2d58c25025e 0x4243a9800d14fa 0x7413580c3007a 0xc740c180ab0516)))) (q (q (q (w 0x1c0048017053e 0x1f41378018801b 0x4e00187c5007a 0x2e540fa808b0b0d) (w 0x17ac15a802907be 0x31400080030122 0x2400b803f0026 0x1c00d800d000e)) (q (w 0x1312004c1b5000f 0x3c3bd81b702ea 0x2401e885900f6 0xee2006c0030042) (w 0x4540164013800e 0xee408b8109002f 0x4200cc0070012 0x311a008c00f0046))) (q (q (w 0x103c027807b155e 0x2f401986e508d2 0x6e01080090032 0x30ac011800f002d) (w 0x8408480090026 0x131a007c00d0036 0x2400780110772 0x1c01081090dda)) (q (w 0x3400d80c50006 0x1c01e82a0801b 0x640108001001a 0xee41278828801b) (w 0xf44088007001a 0x140048819101e 0x298c08b8078801f 0xcc0db86e50ef6))))) (q (q (q (q (w 0xee442d865f1056 0x214c0da884b071e 0xf40018847000e 0x4e1ac88c68023) (w 0x11fc23b83e11b11 0x5e437284930906 0xe3c3ce84a901a6 0x45441d88430066)) (q (w 0xc41a882f1066 0x5e00383b90012 0x1a1c00a81671409 0xc1c31c800f000a) (w 0x160078007017a 0x4a00ac0391105 0x28da009c3b9022e 0x9bc0ca84d713a2))) (q (q (w 0x4449b89ad03a6 0x400780070c46 0x6600681090d3e 0x3400180150026) (w 0x1c1dc80090022 0x96a009c005002e 0x4c05981691816 0x1c0008003000a)) (q (w 0xa1a000c00f001a 0x20cc42182c915ae 0x4bc0048011001a 0xc52002c03d0002) (w 0xc01980190dca 0x140048001184a 0x17cc000c0070772 0x1607d80008007)))) (q (q (q (w 0x2003c2cf0001 0x3dc000400981d2 0x3e2f68000801b 0x2008c2d70001) (w 0x66c00040138422 0x5e0cf8000802b 0x200cc4350001 0x3104000401b978e)) (q (w 0x7e4cc8000803b 0x2010c96d0001 0x263c00040238596 0xb65da80008053) (w 0x201ac7f90001 0x23bc00040378492 0xee0d380008073 0x201ecbef0001))) (q (q (w 0x3bc00040318062 0x10609b8000807f 0x1bd2000c0bb0001 0x2d444c2404380f6) (w 0x229414b84db0672 0x1fbc44b889b113a 0x1aa440c88731146 0x240c08486ed00b6)) (q (w 0x1ec01d404583fe 0xd340fe403b8f0a 0x1c4d98cdd016e 0x1ccc00b88c5119a) (w 0x1e3c2803b00f6 0x600a80010079 0x44a01dc4ab043d 0x337401380250036)))))) (q (q (q (q (w 0xc400180351366 0x47408f85c88037 0x116022884a804f 0x11e466828f119d) (w 0x5e4612811501f9 0x1054023838f041a 0x8b42b48027008a 0x1bb402f800f063e)) (q (w 0x6a44d786670212 0x4c001801b0062 0x11625584cc804f 0x1f1a003c0070025) (w 0x22344428871008a 0x21cc01d87c4808b 0x49c0f780368077 0xe45d481d1039e))) (q (q (w 0x33c01d83eb0046 0x6401986e5008a 0x3402180b902ce 0x1ccc0688009000a) (w 0xc003800b0062 0x9466e4007804e 0xc401a81131366 0x29401e8ba28033)) (q (w 0x11dc08980990056 0xc401986d700be 0x8e00980030032 0x44c04c802f0025) (w 0xcc01186d71286 0xc018805f0032 0xfb40c087a68033 0x3c6128259043e)))) (q (q (q (w 0xc02f803b08ee 0x6c00c800901a2 0x1792004c0130062 0x40148a8704be) (w 0x1e1467f811319d6 0x3e0188009000e 0x5e00b89ef0225 0x9bc14f82c91909)) (q (w 0x10400882d9199a 0x6600b800b0062 0xb6414184290b99 0x7440e9801102a2) (w 0x2c010801f005a 0x1abc00c40118062 0x4c00780170022 0x3372007c0070012))) (q (q (w 0xa8a008c0310f0a 0xc4008810b1b46 0x9bc00280d10016 0x3466680010026) (w 0x24001800f000a 0x280400e4001800e 0x25bc09f40038226 0x340028001002a)) (q (w 0xfc0a480150006 0xe00980010062 0xc401f80151305 0x980010006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h44 h48 h55 h59 h61 h71 h79 h80 h87 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4010,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1236,Z2043,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,(R u48 (R u44 Z2240 44) 48),Z3572⟩,⟨Z669,Z1529,(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),Z2904,Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4045 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1286,Z2091,(R u63 Z3266 63)⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,Z1432,(R Z2324 u111 111),Z3615⟩,⟨(R u80 Z815 80),Z1606,Z2671,Z3823⟩,⟨(R Z1074 u117 117),(R (R Z1901 u97 97) u117 117),Z2948,Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1328 82),(R u44 (R u34 Z2128 34) 44),Z3328⟩,⟨⟨Z562,Z4154,Z562,Z562⟩,(R Z1469 u61 61),Z2375,Z3670⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨(R u82 Z1115 82),(R u98 Z1943 98),Z3001,Z3946⟩⟩,⟨⟨⟨Z395,Z4083,Z395,Z395⟩,Z1381,(R Z2196 u59 59),Z3488⟩,⟨(R Z639 u15 15),Z1504,Z2513,Z3737⟩,⟨(R u87 Z950 87),Z1779,Z2795,Z3880⟩,⟨Z1202,(R u48 Z2013 48),(R (R (R Z3120 u108 108) u123 123) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,Z2056,(R u125 Z3208 125)⟩,⟨⟨(R Z483 u2 2),Z4117,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1412,Z2276,Z3578⟩,⟨(R Z694 u16 16),Z1538,(R (R Z2641 u119 119) u123 123),Z3794⟩,⟨(R u82 Z1009 82),Z1852,(R (R Z2910 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4049,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1293 18),Z2102,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z543 79),Z4142,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1439,(R u48 Z2332 48),Z3619⟩,⟨Z830,(R Z1630 u16 16),Z2680,Z3830⟩,⟨(R u18 Z1083 18),(R u34 Z1910 34),(R Z2962 u123 123),Z3932⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4068,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1337,(R u34 Z2137 34),Z3339⟩,⟨⟨(R u80 Z592 80),(R Z4158 u117 117),(R u80 Z592 80),(R u80 Z592 80)⟩,(R Z1473 u61 61),(R u63 (R u48 Z2390 48) 63),Z3684⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),Z2755,Z3860⟩,⟨(R (R u87 (R Z1176 u71 71) 87) u95 95),Z1959,Z3012,Z3951⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4095,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1391 u123 123),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3495⟩,⟨(R u79 Z647 79),Z1509,(R u34 (R u18 Z2551 18) 34),Z3745⟩,⟨(R u87 Z961 87),Z1791,Z2859,Z3884⟩,⟨(R u87 Z1212 87),Z2017,(R u127 (R u125 Z3151 125) 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1262,Z2065,(R u125 Z3212 125)⟩,⟨⟨Z501,Z4121,Z501,Z501⟩,Z1423,(R Z2299 u61 61),Z3591⟩,⟨(R u80 (R u79 Z751 79) 80),Z1542,Z2647,Z3803⟩,⟨Z1023,Z1868,Z2921,Z3916⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1303 18),(R Z2112 u97 97),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,Z1443,(R u48 Z2342 48),Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),(R u80 Z1649 80),Z2691,Z3837⟩,⟨(R u18 Z1094 18),(R u34 Z1918 34),Z2971,Z3936⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4073,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1363 u59 59),(R u98 Z2160 98),Z3395⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,(R u125 Z1491 125),(R u48 (R u44 Z2436 44) 48),Z3718⟩,⟨Z917,Z1756,Z2762,Z3868⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R Z1983 u55 55),Z3071,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4103,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1395,(R u44 Z2226 44),Z3506⟩,⟨Z652,Z1514,(R u98 (R u82 Z2577 82) 98),Z3761⟩,⟨Z970,(R Z1796 u97 97),Z2878,Z3896⟩,⟨(R u87 Z1216 87),(R u48 Z2025 48),(R u127 (R u125 Z3163 125) 127),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1273,Z2080,(R u63 Z3236 63)⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1427,(R u125 Z2319 125),Z3602⟩,⟨(R u80 (R u79 Z806 79) 80),Z1552,Z2655,Z3809⟩,⟨(R Z1046 u23 23),Z1880,(R (R Z2935 u59 59) u61 61),Z3921⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1319 82),Z2117,Z3321⟩,⟨⟨(R u79 Z555 79),Z4150,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1447,Z2354,Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2706,Z3842⟩,⟨(R u82 Z1108 82),(R u98 Z1936 98),Z2991,Z3941⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),Z4077,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,(R Z1367 u59 59),(R u44 Z2172 44),Z3449⟩,⟨⟨Z627,Z4166,Z627,Z627⟩,Z1500,Z2488,Z3724⟩,⟨(R Z938 u23 23),Z1768,Z2778,Z3876⟩,⟨Z1198,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3093 u59 59),Z3960⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1400,(R u44 Z2231 44),Z3546⟩,⟨(R u79 Z657 79),Z1521,Z2594,Z3765⟩,⟨(R u18 Z981 18),(R u44 (R u34 Z1810 34) 44),(R Z2884 u55 55),Z3902⟩,⟨Z1224,(R u48 Z2029 48),Z3194,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4011,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1239,Z2044,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1406,(R u48 (R u44 Z2241 44) 48),Z3574⟩,⟨Z671,Z1530,(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u82 Z999 82),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1287,Z2093,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,Z1433,Z2329,Z3616⟩,⟨(R u80 Z817 80),Z1617,Z2673,Z3826⟩,⟨Z1076,(R (R Z1903 u97 97) u117 117),(R u125 Z2955 125),Z3928⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1329 82),(R u44 (R u34 Z2131 34) 44),Z3333⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,(R Z1470 u61 61),(R Z2376 u112 112),Z3680⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨(R u82 Z1120 82),(R u98 Z1948 98),Z3003,Z3947⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4088,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1388 u95 95),Z2211,Z3489⟩,⟨(R Z640 u15 15),Z1506,(R (R Z2537 u97 97) u117 117),Z3738⟩,⟨Z951,Z1780,(R Z2801 u117 117),Z3881⟩,⟨(R Z1205 u23 23),Z2014,(R (R Z3121 u108 108) u123 123),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1254,(R Z2059 u112 112),(R u125 Z3209 125)⟩,⟨⟨Z491,Z4118,Z491,Z491⟩,Z1413,Z2294,Z3579⟩,⟨(R Z695 u16 16),Z1539,(R (R Z2642 u119 119) u123 123),Z3799⟩,⟨(R u82 Z1010 82),Z1855,(R Z2911 u128 128),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4050,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1297 18),Z2103,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z544 79),(R Z4143 u117 117),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1440,(R u48 Z2333 48),Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1631 u16 16),Z2681,Z3831⟩,⟨(R u18 Z1087 18),(R u34 Z1911 34),Z2965,Z3933⟩⟩,⟨⟨⟨Z281,Z4069,Z281,Z281⟩,Z1341,(R u98 Z2148 98),Z3341⟩,⟨⟨(R u80 Z597 80),(R Z4159 u117 117),(R u80 Z597 80),(R u80 Z597 80)⟩,(R u125 Z1480 125),(R u63 Z2394 63),Z3686⟩,⟨(R u82 Z912 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,Z3861⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z1965,Z3015,Z3953⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4097,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3496⟩,⟨(R u79 Z648 79),Z1510,(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨(R u87 Z962 87),Z1792,Z2871,Z3885⟩,⟨(R u87 Z1213 87),(R u48 Z2019 48),(R u127 (R u125 Z3153 125) 127),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4036,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1264,Z2067,Z3221⟩,⟨⟨Z504,Z4122,Z504,Z504⟩,Z1424,(R Z2300 u61 61),Z3593⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1546,Z2652,Z3805⟩,⟨Z1032,Z1872,Z2922,Z3917⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1306 18),(R Z2114 u97 97),Z3317⟩,⟨⟨(R u79 Z550 79),Z4147,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1444,(R u48 Z2343 48),Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1654 u95 95) u128 128),Z2696,Z3839⟩,⟨(R u18 Z1095 18),(R u34 Z1922 34),Z2972,Z3937⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4074 u117 117),(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1364 u59 59),(R u98 Z2163 98),Z3417⟩,⟨⟨Z624,Z4163,Z624,Z624⟩,(R u125 Z1492 125),(R u48 (R u44 Z2446 44) 48),Z3719⟩,⟨Z925,Z1763,Z2767,Z3873⟩,⟨Z1182,(R Z1984 u55 55),(R u44 Z3085 44),Z3957⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,(R u48 (R u44 Z2228 44) 48),Z3517⟩,⟨Z653,Z1515,(R u98 (R u82 Z2583 82) 98),Z3762⟩,⟨(R u18 Z971 18),Z1799,(R Z2880 u55 55),Z3898⟩,⟨(R u87 Z1217 87),(R u48 Z2026 48),(R u127 (R u125 Z3166 125) 127),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1274,Z2083,(R u63 Z3246 63)⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,Z1428,Z2320,Z3604⟩,⟨(R u80 (R u79 Z808 79) 80),(R u63 Z1557 63),Z2656,Z3813⟩,⟨(R u87 Z1051 87),Z1882,(R (R Z2938 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4060 u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1322 82),(R u44 (R u34 Z2119 34) 44),Z3323⟩,⟨⟨(R u79 Z556 79),Z4151,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1452,Z2362,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),Z2707,Z3845⟩,⟨(R u82 Z1109 82),(R u98 Z1937 98),Z2992,Z3942⟩⟩,⟨⟨⟨Z353,Z4078,Z353,Z353⟩,Z1369,(R u44 Z2174 44),Z3451⟩,⟨⟨Z628,Z4167,Z628,Z628⟩,Z1501,Z2499,Z3726⟩,⟨(R Z940 u23 23),Z1770,Z2779,Z3877⟩,⟨Z1199,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3112,Z3983⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4109 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1401,(R u44 Z2233 44),Z3553⟩,⟨(R u79 Z658 79),Z1525,Z2598,Z3773⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),Z2897,Z3903⟩,⟨Z1226,(R u48 Z2031 48),Z3195,(R Z4007 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1242,Z2047,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z452 65),Z4114,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1407,(R u48 (R u44 Z2242 44) 48),Z3575⟩,⟨Z681,Z1532,Z2624,Z3789⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,Z2094,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z539 79),Z4132,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1436,(R u48 Z2330 48),Z3617⟩,⟨(R u80 Z820 80),Z1628,Z2678,Z3827⟩,⟨(R u18 Z1077 18),Z1905,(R u125 Z2956 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1332 82),(R u44 (R u34 Z2132 34) 44),Z3335⟩,⟨⟨(R u44 Z574 44),Z4156,(R u44 Z574 44),(R u44 Z574 44)⟩,(R Z1471 u61 61),(R u63 (R u48 Z2385 48) 63),Z3682⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨(R u82 Z1121 82),(R u98 Z1950 98),Z3004,Z3949⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4091,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1389 u95 95) u123 123),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3491⟩,⟨(R u79 Z645 79),Z1507,(R (R Z2539 u97 97) u117 117),Z3739⟩,⟨Z952,Z1789,(R Z2802 u117 117),Z3882⟩,⟨(R u87 Z1210 87),Z2015,(R (R (R Z3122 u108 108) u123 123) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1256,(R Z2063 u112 112),(R u125 Z3210 125)⟩,⟨⟨Z497,(R Z4119 u117 117),Z497,Z497⟩,Z1420,(R Z2297 u61 61),Z3582⟩,⟨(R u80 Z711 80),Z1540,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R u82 Z1011 82),Z1860,Z2912,Z3914⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1299 18),Z2106,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z545 79),(R Z4144 u117 117),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1441,Z2339,Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1632 u16 16),Z2682,Z3833⟩,⟨(R u18 Z1088 18),(R u34 Z1916 34),Z2966,Z3934⟩⟩,⟨⟨⟨Z289,Z4071,Z289,Z289⟩,Z1343,(R u98 Z2151 98),Z3384⟩,⟨⟨(R u80 Z608 80),(R Z4160 u117 117),(R u80 Z608 80),(R u80 Z608 80)⟩,(R u125 Z1482 125),(R u63 Z2396 63),Z3697⟩,⟨(R u82 Z914 82),Z1746,Z2757,Z3862⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R Z1979 u55 55),Z3016,Z3954⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4099,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨Z650,Z1512,(R u34 (R u18 Z2560 18) 34),Z3758⟩,⟨Z963,(R Z1794 u97 97),Z2872,Z3886⟩,⟨(R u87 Z1214 87),(R u48 Z2020 48),(R u127 (R u125 Z3154 125) 127),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1265,Z2076,(R Z3229 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4123,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1425,(R Z2302 u61 61),Z3595⟩,⟨(R u80 (R u79 Z804 79) 80),Z1548,Z2653,Z3806⟩,⟨Z1043,Z1874,(R (R Z2933 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4057,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1308 18),(R Z2115 u97 97),Z3318⟩,⟨⟨(R u79 Z551 79),Z4148,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1445,(R u48 Z2344 48),Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),Z2697,Z3840⟩,⟨(R u82 Z1103 82),(R u34 Z1924 34),Z2989,Z3938⟩⟩,⟨⟨⟨Z304,Z4075,Z304,Z304⟩,(R Z1365 u59 59),(R Z2166 u108 108),Z3441⟩,⟨⟨Z625,Z4164,Z625,Z625⟩,(R u125 Z1493 125),(R u48 Z2449 48),Z3721⟩,⟨Z926,Z1764,Z2768,Z3874⟩,⟨Z1196,Z1985,(R u44 Z3087 44),Z3958⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,(R u48 (R u44 Z2229 44) 48),Z3521⟩,⟨Z654,Z1516,(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨(R u18 Z972 18),(R u44 (R u34 Z1801 34) 44),(R Z2881 u55 55),Z3899⟩,⟨(R u87 Z1218 87),Z2027,(R u125 (R Z3175 u117 117) 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1277,Z2086,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z520,(R Z4128 u117 117),Z520,Z520⟩,Z1429,(R u125 Z2321 125),Z3613⟩,⟨(R u80 (R u79 Z809 79) 80),(R u63 Z1560 63),Z2664,Z3816⟩,⟨(R u87 Z1052 87),Z1893,(R u125 Z2945 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1323 82),(R u34 Z2122 34),Z3325⟩,⟨⟨(R u79 Z557 79),Z4152,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1455,Z2364,Z3661⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),Z2710,Z3847⟩,⟨(R u82 Z1113 82),(R u98 Z1938 98),Z2994,Z3944⟩⟩,⟨⟨⟨Z369,Z4079,Z369,Z369⟩,Z1370,(R u44 Z2179 44),Z3456⟩,⟨Z637,Z1502,Z2511,Z3733⟩,⟨(R u87 Z948 87),Z1777,Z2793,Z3878⟩,⟨Z1200,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1402,(R u48 (R u44 Z2235 44) 48),Z3559⟩,⟨(R u79 Z659 79),Z1527,(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R u18 Z985 18),(R u44 (R u34 Z1813 34) 44),Z2898,Z3904⟩,⟨Z1234,Z2040,Z3196,(R Z4008 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,Z2053,(R Z3201 u61 61)⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,Z1411,(R u44 Z2247 44),Z3577⟩,⟨Z691,Z1534,Z2630,Z3791⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),(R (R Z2909 u119 119) u128 128),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1290 18),Z2096,(R u63 Z3269 63)⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1438,(R u48 Z2331 48),Z3618⟩,⟨(R (R u80 Z829 80) u112 112),(R Z1629 u16 16),Z2679,Z3829⟩,⟨(R u18 Z1081 18),(R u34 Z1906 34),(R u125 Z2957 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4067,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1334 82),(R u34 Z2134 34),Z3337⟩,⟨⟨(R u44 Z581 44),Z4157,(R u44 Z581 44),(R u44 Z581 44)⟩,(R Z1472 u61 61),(R u63 (R u48 Z2388 48) 63),Z3683⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),Z2753,Z3859⟩,⟨(R u87 Z1156 87),Z1958,Z3007,Z3950⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4093 u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2218 u108 108) u111 111),Z3493⟩,⟨(R u79 Z646 79),Z1508,Z2541,Z3741⟩,⟨(R u87 Z960 87),Z1790,(R Z2804 u117 117),Z3883⟩,⟨(R u87 Z1211 87),(R u48 Z2016 48),(R (R Z3123 u108 108) u128 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1259,Z2064,(R u125 Z3211 125)⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,Z1421,Z2298,Z3589⟩,⟨Z722,Z1541,(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R u82 Z1012 82),Z1866,Z2920,Z3915⟩⟩,⟨⟨⟨Z194,Z4053,Z194,Z194⟩,(R u18 Z1302 18),(R Z2111 u97 97),(R u63 Z3273 63)⟩,⟨⟨Z546,Z4145,Z546,Z546⟩,Z1442,(R u48 Z2341 48),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R u80 Z1646 80),Z2690,Z3835⟩,⟨(R u18 Z1089 18),(R u34 Z1917 34),Z2969,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4072,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1358,(R u98 Z2152 98),Z3390⟩,⟨⟨(R Z615 u108 108),(R Z4161 u117 117),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1490,(R u63 Z2399 63),Z3716⟩,⟨(R u82 (R Z916 u66 66) 82),Z1752,Z2761,Z3866⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R Z1982 u55 55),Z3017,Z3955⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4101,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1394,(R u48 (R u44 Z2224 44) 48),Z3500⟩,⟨Z651,Z1513,(R u34 (R u18 Z2561 18) 34),Z3759⟩,⟨Z967,(R Z1795 u97 97),Z2875,Z3895⟩,⟨(R u87 Z1215 87),Z2021,(R u127 (R u125 Z3162 125) 127),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1267,Z2077,(R u63 Z3235 63)⟩,⟨⟨(R Z510 u66 66),Z4125,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1426,Z2307,Z3596⟩,⟨(R u80 (R u79 Z805 79) 80),Z1551,Z2654,Z3808⟩,⟨(R Z1044 u23 23),Z1877,(R (R Z2934 u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4058,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),(R Z2116 u97 97),Z3319⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,Z1446,(R u48 Z2345 48),Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2699,Z3841⟩,⟨(R u82 Z1107 82),(R u98 Z1932 98),Z2990,Z3939⟩⟩,⟨⟨⟨Z307,Z4076,Z307,Z307⟩,(R Z1366 u59 59),Z2170,Z3445⟩,⟨⟨Z626,Z4165,Z626,Z626⟩,(R Z1494 u95 95),(R u48 (R Z2459 u16 16) 48),Z3722⟩,⟨Z937,Z1765,Z2776,Z3875⟩,⟨Z1197,(R (R Z2005 u111 111) u119 119),(R u44 Z3091 44),Z3959⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1399,(R u48 (R u44 Z2230 44) 48),Z3524⟩,⟨(R u79 Z656 79),Z1519,(R u98 (R u82 Z2587 82) 98),Z3764⟩,⟨(R u18 Z974 18),(R u34 Z1802 34),(R Z2883 u55 55),Z3901⟩,⟨Z1223,(R u48 Z2028 48),Z3177,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1285,Z2088,(R u63 Z3265 63)⟩,⟨⟨Z522,Z4129,Z522,Z522⟩,Z1430,(R u125 Z2322 125),Z3614⟩,⟨(R u80 (R u79 Z811 79) 80),(R u63 Z1566 63),Z2665,Z3817⟩,⟨(R u87 Z1063 87),(R (R Z1899 u97 97) u117 117),Z2946,Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1325 82),(R u34 Z2125 34),Z3327⟩,⟨⟨Z558,(R Z4153 u117 117),Z558,Z558⟩,Z1464,Z2374,Z3665⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨(R u82 Z1114 82),(R u98 Z1942 98),Z2995,Z3945⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4081,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1375,Z2185,Z3458⟩,⟨Z638,Z1503,Z2512,Z3735⟩,⟨(R u87 Z949 87),Z1778,Z2794,Z3879⟩,⟨Z1201,Z2011,(R (R Z3119 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4111,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1403,(R u48 (R u44 Z2236 44) 48),Z3561⟩,⟨(R u79 Z660 79),Z1528,(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R u82 Z997 82),(R u98 Z1826 98),Z2901,Z3906⟩,⟨Z1235,Z2041,Z3197,Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
