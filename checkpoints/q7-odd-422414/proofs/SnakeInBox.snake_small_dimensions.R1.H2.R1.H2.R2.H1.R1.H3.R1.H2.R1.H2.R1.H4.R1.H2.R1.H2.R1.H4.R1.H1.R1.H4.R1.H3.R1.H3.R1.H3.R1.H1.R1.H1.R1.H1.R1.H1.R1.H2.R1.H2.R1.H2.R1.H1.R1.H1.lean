import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2485004 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136351925076026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 166029410222094) (lf 122609976533143) (lf 3375377)) (node (lf 81605370723237347941498886) (lf 11511308765289616048152) (lf 123709890928797) (lf 3342667)) (node (lf 31337759285257) (lf 4899528713) (lf 136904835915945) (lf 3252619)) (node (lf 1876149) (lf 44535523123217) (lf 2007157) (lf 10469810204))) (node (node (node (lf 79187223900077411688054791) (lf 128656685744206) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 32439284441139) (lf 66526426865689) (lf 3522847)) (node (lf 3422740499) (lf 33539064504349) (lf 15101321425) (lf 3539287)) (node (lf 3959644171) (lf 7181295691) (lf 138004481728715) (lf 3408255)) (node (lf 100617059360903) (lf 132506252353743) (lf 13872528070709319761976) (lf 14362632278))) (node (node (node (lf 5033287691) (lf 131956428636256) (lf 5033287691) (lf 5033287691)) (lf 3825639475) (lf 123709622493337) (lf 3457327)) (node (lf 29139004497941) (lf 1679561) (lf 1908965) (lf 3162467)) (node (lf 10478164998020038606860) (lf 5436448781) (lf 68727060930605) (lf 15033171984)) (node (lf 32438747504683) (lf 14363033811) (lf 14020102025498824769596) (lf 11677491246))) (node (node (node (lf 95118293049483) (lf 15436054630) (lf 95118293049483) (lf 95118293049483)) (lf 1396146674501730326) (lf 6510321749) (lf 3277117)) (node (lf 3691175943) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 3375473)) (node (lf 811043) (lf 1504245711217672206) (lf 62129722695761) (lf 123155503644696)) (node (lf 6862972516324592599178) (lf 14564368533) (lf 3195139) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (lf 11745419407) (lf 999917878962077846) (lf 3277077)) (node (lf 113259295359110) (lf 1414163272303001642) (lf 15101321423) (lf 3457359)) (node (lf 10330573028832560988168) (lf 7047159881) (lf 9150634525732254580904) (lf 3449251)) (node (lf 56628003282983) (lf 62128917192781) (lf 8389566549) (lf 131951865233436))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 66526426767385) (lf 3260709)) (node (lf 5570453523) (lf 68723570860061) (lf 1013431976714764496) (lf 3440987)) (node (lf 102814874558603) (lf 129206509478091) (lf 9224444023324234498218) (lf 3539327)) (node (lf 6715398561535624495238) (lf 1080978823360118984) (lf 16712106200) (lf 15435874339))) (node (node (node (lf 9597722763) (lf 15436914790) (lf 9597722763) (lf 9597722763)) (lf 7852236853) (lf 136903761928345) (lf 3277107)) (node (lf 117110136316053) (lf 1876173) (lf 56631493189671) (lf 3457383)) (node (lf 19193348118) (lf 15906480331) (lf 1080994217999302828) (lf 15704342544)) (node (lf 58827831894059) (lf 1744981) (lf 2056415) (lf 11677769774))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 12282380438) (lf 8389369941) (lf 3178821)) (node (lf 118207768879251) (lf 127008023060679) (lf 66528037642343) (lf 3482023)) (node (lf 1859747) (lf 8781650092566125297862) (lf 1657395039200673872) (lf 128653061865496)) (node (lf 1417261) (lf 48934106587207) (lf 3326211) (lf 131953610063926)))) (node (node (node (node (lf 1006706695) (lf 16107044931) (lf 1006706695) (lf 1006706695)) (lf 16174669997) (lf 48934106603545) (lf 3522841)) (node (lf 1224988445433233416) (lf 138001260109995) (lf 53332555800657) (lf 3244369)) (node (lf 1269787) (lf 15638012103) (lf 58830516477995) (lf 3375485)) (node (lf 56628003266567) (lf 53331750363153) (lf 2039929) (lf 11678277678))) (node (node (node (lf 22541666230281) (lf 128657222615126) (lf 22541666230281) (lf 22541666230281)) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3211559)) (node (lf 10403111059) (lf 11658900734477227950124) (lf 1053968771944571042) (lf 3318163)) (node (lf 102264984453258) (lf 128656552321162) (lf 9224444022773874507946) (lf 286736)) (node (lf 3825541159) (lf 1728595) (lf 16846250171) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 16108003440) (lf 11476885643) (lf 11476885643)) (lf 134152566751380) (lf 6241804315) (lf 3522871)) (node (lf 1677910035) (lf 47834058006599) (lf 1612345298024710182) (lf 3309929)) (node (lf 1286297) (lf 8707854109071898132620) (lf 16175194287) (lf 85772107743256)) (node (lf 90068884478223274941366282) (lf 6241820693) (lf 8658067569) (lf 131953073193006))) (node (node (lf 3154255887) (lf 66524279136309) (lf 8389369885) (lf 3293509)) (node (lf 118209782145171) (lf 127008023044231) (lf 66527500754985) (lf 3391859)) (node (lf 1384611) (lf 8781650092566125265038) (lf 16175145169) (lf 10469269532)) (node (lf 7315365933) (lf 1540279456911376406) (lf 3482023) (lf 113262180548666)))) (node (node (node (node (lf 4764852231) (lf 123159127523406) (lf 4764852231) (lf 4764852231)) (lf 1974445) (lf 66526426882121) (lf 3408159)) (node (lf 1543675923) (lf 137451504287914) (lf 1585337444088873040) (lf 3408215)) (node (lf 237595) (lf 1663051) (lf 1630361895557480490) (lf 3473789)) (node (lf 100617059377319) (lf 123709085573325) (lf 66527500640313) (lf 12483584058))) (node (node (node (lf 1138699) (lf 15033213024) (lf 1138699) (lf 1138699)) (lf 102816619585683) (lf 136903762043081) (lf 3326251)) (node (lf 14161240211) (lf 680003) (lf 860261) (lf 3473761)) (node (lf 51131384569869) (lf 6241755211) (lf 62129722712109) (lf 12482723856)) (node (lf 1384615) (lf 712787) (lf 70926889361469) (lf 1015843))) (node (node (node (lf 1155085) (lf 1876092) (lf 1155085) (lf 1155085)) (lf 31339772698647) (lf 190221686292506) (lf 3391803)) (node (lf 5838675991) (lf 47834057990151) (lf 127008828350631) (lf 3539307)) (node (lf 15033663640) (lf 43435743043599) (lf 16040911055) (lf 102264782405656)) (node (lf 102816082649227) (lf 14832804051) (lf 8657969249) (lf 12214362166))) (node (node (lf 5301723147) (lf 66524279119897) (lf 53332555702301) (lf 3293511)) (node (lf 963870386017198226) (lf 1646665) (lf 108807751488355205353373736) (lf 3539315)) (node (lf 1482921) (lf 62127843434573) (lf 203417436569682) (lf 10469531676)) (node (lf 1433647) (lf 119311441748119) (lf 3424519) (lf 15369453626))))) (node (node (node (node (node (lf 1138823) (lf 12483264570) (lf 1138823) (lf 1138823)) (lf 1360112928808026126) (lf 999917878962176198) (lf 3457297)) (node (lf 113811198697611) (lf 1531963) (lf 123160135106764) (lf 3359055)) (node (lf 48932092846089) (lf 5973352521) (lf 136905372803273) (lf 3375481)) (node (lf 1026919682631073954) (lf 62128917192783) (lf 8389599349) (lf 15369207836))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 3691421747) (lf 66526963769417) (lf 3178789)) (node (lf 5570224147) (lf 68723570860085) (lf 15101305049) (lf 3277145)) (node (lf 221195) (lf 5302214667) (lf 138004481728683) (lf 3441023)) (node (lf 127005875364007) (lf 132506252353741) (lf 136905641238745) (lf 15033172003))) (node (node (node (lf 2885902347) (lf 136354475212896) (lf 2885902347) (lf 2885902347)) (lf 4094074931) (lf 136903762026649) (lf 3506479)) (node (lf 46731190542357) (lf 1745097) (lf 1941733) (lf 3309923)) (node (lf 990878240020267148) (lf 7315628109) (lf 110016382146554406048989228) (lf 827408)) (node (lf 58827026571307) (lf 117661972979858) (lf 14020102025498287898684) (lf 113261375242286))) (node (node (node (lf 112710479093899) (lf 131957099724906) (lf 112710479093899) (lf 112710479093899)) (lf 1396146124410372118) (lf 6510321741) (lf 3326269)) (node (lf 5838659591) (lf 98531217821732469624815622) (lf 1071984270166769830) (lf 3408241)) (node (lf 1368227) (lf 114912858300615) (lf 13577380161132188991568) (lf 10201374744)) (node (lf 8633913991695816810658) (lf 16443482325) (lf 3227907) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 1876035) (lf 1335435) (lf 1335435)) (lf 16040452263) (lf 999917328870719638) (lf 3375385)) (node (lf 113261375774858) (lf 1414163272303001626) (lf 14967038159) (lf 3490127)) (node (lf 14563877015) (lf 7047028745) (lf 9150666052578913616040) (lf 3506553)) (node (lf 56628540153895) (lf 53331750395921) (lf 112434676557187076642734132) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 14362124374) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 103972048137830297584173128) (lf 3309861)) (node (lf 82814444134824463330082835) (lf 68723570810909) (lf 1859683) (lf 3473755)) (node (lf 85772310036618) (lf 129206375243915) (lf 8781713157805590528170) (lf 3309953)) (node (lf 8486285992611741450374) (lf 1080987069898670284) (lf 136905574121688) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 15704342629) (lf 10403045515) (lf 10403045515)) (lf 12148170901) (lf 8265118743802991411352) (lf 3424567)) (node (lf 954848893111279762) (lf 1876181) (lf 1612345848116297798) (lf 3506535)) (node (lf 19193348110) (lf 14832771277) (lf 16175194347) (lf 16107044880)) (node (lf 58827026554891) (lf 5973385299) (lf 1958111) (lf 15369355310))) (node (node (node (lf 1140973579) (lf 16107143280) (lf 1140973579) (lf 1140973579)) (lf 12282282134) (lf 6241820701) (lf 3195205)) (node (lf 100615582834823) (lf 127008023109831) (lf 62129454243913) (lf 3506545)) (node (lf 434217) (lf 8191291231262545068174) (lf 132507192074449) (lf 131951596797976)) (node (lf 4094009387) (lf 48934106587159) (lf 3350935) (lf 136351656640566)))) (node (node (node (node (lf 2617319431) (lf 16643981379) (lf 2617319431) (lf 2617319431)) (lf 1433769) (lf 53332287348809) (lf 3391773)) (node (lf 1225023080250851340) (lf 138001260109979) (lf 12987084341976316444752) (lf 3293521)) (node (lf 1946378259) (lf 14564335817) (lf 1630362445917470794) (lf 3391869)) (node (lf 56628540137479) (lf 62127843385361) (lf 66528306077785) (lf 12214255651))) (node (node (node (lf 40133852274697) (lf 131955757547606) (lf 40133852274697) (lf 40133852274697)) (lf 102816619602099) (lf 123709622509769) (lf 3162411)) (node (lf 12013723795) (lf 11658900734476825231388) (lf 126459139874978) (lf 3375457)) (node (lf 1286173) (lf 128656686538890) (lf 1941613) (lf 1335312)) (node (lf 2751782921) (lf 5839167571) (lf 16846241978) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 16643981413) (lf 13624369291) (lf 13624369291)) (lf 1499191) (lf 6241738779) (lf 3178809)) (node (lf 47830433718291) (lf 56630151028807) (lf 128108608643239) (lf 3342697)) (node (lf 15100780697) (lf 1695823) (lf 16040943847) (lf 10200834072)) (node (lf 102816082665643) (lf 7852433429) (lf 8658067553) (lf 136351119769646))) (node (node (lf 5301739535) (lf 31339772715033) (lf 68725987057749) (lf 3342661)) (node (lf 118209782145159) (lf 963883583378350214) (lf 66528037642313) (lf 3424627)) (node (lf 1417379) (lf 8781650092016033906830) (lf 1085498367919587536) (lf 95667980976156)) (node (lf 1417387) (lf 1540278906820018198) (lf 3514795) (lf 117660227125306)))) (node (node (node (node (lf 2617434119) (lf 13825253454) (lf 2617434119) (lf 2617434119)) (lf 1974441) (lf 66526426882073) (lf 3440927)) (node (lf 1812111379) (lf 137451504287898) (lf 15101321437) (lf 3424599)) (node (lf 3959660571) (lf 5302231115) (lf 138004616012003) (lf 3539325)) (node (lf 127005338443943) (lf 132505178595533) (lf 13872528070710125199448) (lf 13825064995))) (node (node (node (lf 1006739467) (lf 15369764960) (lf 1006739467) (lf 1006739467)) (lf 819754100241744018) (lf 119311441666201) (lf 3359023)) (node (lf 14161436819) (lf 811075) (lf 893029) (lf 3490145)) (node (lf 10478020865789331144716) (lf 7315497035) (lf 68726792478797) (lf 548880)) (node (lf 15637749927) (lf 5839151123) (lf 68727329366109) (lf 1335420))) (node (node (node (lf 15944059559947) (lf 128658296356966) (lf 15944059559947) (lf 15944059559947)) (lf 30239992635415) (lf 190221686226970) (lf 3506491)) (node (lf 47832447000599) (lf 56630151012359) (lf 1071984270166999238) (lf 3244397)) (node (lf 319523) (lf 1504246261309063238) (lf 16040911023) (lf 10201096216)) (node (lf 129205167055019) (lf 16443416787) (lf 14167680481138641338464) (lf 113261912113206))) (node (node (lf 3154239495) (lf 66524279021593) (lf 68725987057693) (lf 3342663)) (node (lf 963870386017198214) (lf 5436416071) (lf 136905372803303) (lf 3178869)) (node (lf 1876137) (lf 44535523155985) (lf 203417436569650) (lf 113260167282716)) (node (lf 25841409253391) (lf 122610110881943) (lf 3211529) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 13825065027) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 999917878962176150) (lf 3424531)) (node (lf 113811198697607) (lf 33539064487963) (lf 121510263619740) (lf 3408207)) (node (lf 10330573011789929414664) (lf 7047094345) (lf 136905372803241) (lf 3408249)) (node (lf 1368103) (lf 53331750412305) (lf 8121131093) (lf 126454307012636))) (node (node (node (lf 11208351879) (lf 136353267253326) (lf 11208351879) (lf 11208351879)) (lf 32439150206995) (lf 53332287234073) (lf 3195173)) (node (lf 3422773267) (lf 33539064438813) (lf 15101305041) (lf 3359067)) (node (lf 483355) (lf 7181262859) (lf 138004481532075) (lf 3473791)) (node (lf 127005338427527) (lf 132506252353737) (lf 136905574121688) (lf 15033720928))) (node (node (node (lf 5033385995) (lf 15033401440) (lf 5033385995) (lf 5033385995)) (lf 7852171315) (lf 136904298930377) (lf 3522863)) (node (lf 10182981059645553156114) (lf 1876169) (lf 2007269) (lf 3408231)) (node (lf 1812127759) (lf 14027432139) (lf 132507057873101) (lf 1875984)) (node (lf 58827831877675) (lf 14228807826) (lf 3129472) (lf 117659421818926))) (node (node (node (lf 112711552966797) (lf 136355146301546) (lf 112711552966797) (lf 112711552966797)) (lf 100617327796375) (lf 8389402717) (lf 3350935)) (node (lf 5838921751) (lf 118211393167559) (lf 1071983720075411622) (lf 3441009)) (node (lf 1400995) (lf 114912858300559) (lf 1657395039200706664) (lf 15369175064)) (node (lf 8633859947400709554314) (lf 16443416725) (lf 3260675) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 1071952929991475342) (lf 1777753) (lf 3424537)) (node (lf 113261375774854) (lf 1414163272302936090) (lf 123160269340878) (lf 3178833)) (node (lf 14563877013) (lf 14027399367) (lf 1925227) (lf 3187075)) (node (lf 30239724199943) (lf 62127843418129) (lf 136905641074869) (lf 10469998620))) (node (node (node (lf 13356032135) (lf 15369683030) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 123709622509781) (lf 3326245)) (node (lf 12013707411) (lf 68723570745373) (lf 7181492323) (lf 3490139)) (node (lf 102265051635858) (lf 129206509461643) (lf 9224444023324234301610) (lf 10200743952)) (node (lf 8486322021408760414342) (lf 1080987069898670280) (lf 16712007896) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 15705350250) (lf 11476787339) (lf 11476787339)) (lf 16443154611) (lf 9150593986187708924056) (lf 3473719)) (node (lf 954862087250813074) (lf 125358554317000) (lf 1612345848116297766) (lf 3178857)) (node (lf 19193315342) (lf 15906513101) (lf 16175194343) (lf 16643981328)) (node (lf 58827831861259) (lf 6241820755) (lf 16779165918) (lf 126455514972206))) (node (node (node (lf 1140973575) (lf 16644014200) (lf 1140973575) (lf 1140973575)) (lf 100617260679318) (lf 8389369933) (lf 3227973)) (node (lf 118207768879239) (lf 118211393151111) (lf 62129454243881) (lf 3539313)) (node (lf 434221) (lf 8781587041621250719886) (lf 16175194345) (lf 136349643374616)) (node (lf 3020251149) (lf 1540279456911474758) (lf 3416479) (lf 12214829110)))) (node (node (node (node (lf 1543626759) (lf 1015875) (lf 1543626759) (lf 1543626759)) (lf 16174669993) (lf 66526963769431) (lf 3490077)) (node (lf 1225023080250851336) (lf 138001260044443) (lf 1585337444088905816) (lf 3375445)) (node (lf 1946378251) (lf 15638077641) (lf 1630362445917470762) (lf 3416479)) (node (lf 88859811084653856798556166) (lf 62128917192721) (lf 66528306077753) (lf 12215148598))) (node (node (node (lf 9740205152083657170950) (lf 136353804124246) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 100617462112403) (lf 136904298930391) (lf 3244331)) (node (lf 14161207443) (lf 581699) (lf 128658163130530) (lf 3408225)) (node (lf 51131384569883) (lf 1679437) (lf 68727060930667) (lf 11677319184)) (node (lf 7046766631) (lf 47834460741651) (lf 70926889558125) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 31339772796967) (lf 5570650139) (lf 3211577)) (node (lf 1677910023) (lf 56630687899719) (lf 131407277777063) (lf 3391851)) (node (lf 1843357) (lf 44535523139655) (lf 16040943823) (lf 95667712540696)) (node (lf 102815948431499) (lf 102762974726248130400632852) (lf 8658034801) (lf 11677958190))) (node (node (lf 43433863553039) (lf 66524279136297) (lf 53332555767837) (lf 3162439)) (node (lf 819738705199775878) (lf 1035941177416278150) (lf 66528037642281) (lf 3473779)) (node (lf 1482915) (lf 1712209) (lf 7852417075) (lf 100066027552796)) (node (lf 1417357) (lf 122610110882003) (lf 3547567) (lf 123157785346106)))) (node (node (node (node (lf 4764917767) (lf 15369617486) (lf 4764917767) (lf 4764917767)) (lf 131953073684648) (lf 66526963769429) (lf 3473695)) (node (lf 3422724115) (lf 137451504222362) (lf 123710025179345) (lf 3473751)) (node (lf 3959644179) (lf 58829174317131) (lf 130307900334251) (lf 3359103)) (node (lf 100616656707719) (lf 123709085573321) (lf 13872528070710125199416) (lf 13825761358))) (node (node (node (lf 1812062219) (lf 126458870415456) (lf 1812062219) (lf 1812062219)) (lf 837768498751226002) (lf 136903762043033) (lf 3408175)) (node (lf 7748434236364146507923) (lf 630857) (lf 958565) (lf 3514795)) (node (lf 10478164980977407000588) (lf 6241787981) (lf 68726792478765) (lf 13825064976)) (node (lf 1908905) (lf 679955) (lf 14020102025498824900700) (lf 100067235512366))) (node (node (node (lf 24740957921293) (lf 131956831289446) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501828646) (lf 190221015138330) (lf 3522875)) (node (lf 3691175955) (lf 56630687883271) (lf 1071984270166999206) (lf 3309933)) (node (lf 352291) (lf 1504246261309063182) (lf 16040714415) (lf 113259898847256)) (node (lf 129204361715851) (lf 14832836821) (lf 3162371) (lf 117659958689846))) (node (node (lf 5301723143) (lf 11511025036863824265240) (lf 68725718556701) (lf 3162443)) (node (lf 1253401) (lf 5973286983) (lf 132506789404873) (lf 3309941)) (node (lf 1482925) (lf 53331750412361) (lf 203417436438578) (lf 117658213859356)) (node (lf 166029410254886) (lf 119311441649815) (lf 3293449) (lf 128655343566906))))) (node (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 11745452175) (lf 972895731106496662) (lf 3178773)) (node (lf 95667109314694) (lf 33539064422427) (lf 15101321431) (lf 3440975)) (node (lf 10330573028832560988180) (lf 5436416009) (lf 8855486620552901755048) (lf 3424633)) (node (lf 30239724216359) (lf 62127843434513) (lf 8121131061) (lf 128653330300956))) (node (node (node (lf 13355835527) (lf 13825441870) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 66526963769369) (lf 3227941)) (node (lf 5570256915) (lf 68723570860077) (lf 15101272273) (lf 3391835)) (node (lf 102814874558611) (lf 99740291179273090748661770) (lf 9224444023324234498250) (lf 3506559)) (node (lf 127005875298439) (lf 1008921229322191048) (lf 16712106216) (lf 1876003))) (node (node (node (lf 5033517067) (lf 15435874405) (lf 5033517067) (lf 5033517067)) (lf 4094107701) (lf 136904298930329) (lf 3162419)) (node (lf 99516339626131) (lf 1745101) (lf 1892455) (lf 3424615)) (node (lf 157231907782670) (lf 14832738507) (lf 1067481769849749676) (lf 15435874320)) (node (lf 32438747488267) (lf 14363025554) (lf 2056431) (lf 123156980039726))) (node (node (node (lf 94568470126730) (lf 15704490090) (lf 94568470126730) (lf 94568470126730)) (lf 12282380454) (lf 6510321693) (lf 3547567)) (node (lf 100615582834835) (lf 127007486189767) (lf 1908841) (lf 3457393)) (node (lf 1466531) (lf 131405666967751) (lf 1657395039200706640) (lf 126454038577176)) (node (lf 8633913990596238000266) (lf 1761367) (lf 3293443) (lf 128655075131446)))) (node (node (node (node (lf 89070240874630) (lf 15704342595) (lf 89070240874630) (lf 89070240874630)) (lf 1433773) (lf 53332287348821) (lf 3490073)) (node (lf 44531361882121) (lf 1414162721943142426) (lf 1843297) (lf 3211601)) (node (lf 972861642219094152) (lf 14564270279) (lf 59930565173323) (lf 3219847)) (node (lf 56628540203047) (lf 62128917192777) (lf 134705476960436) (lf 11677319203))) (node (node (node (lf 13745036271623) (lf 126458199326806) (lf 13745036271623) (lf 13745036271623)) (lf 3959840787) (lf 136903762043093) (lf 3162407)) (node (lf 14161191059) (lf 11658617006051033448476) (lf 106993846205060452603936802) (lf 3539291)) (node (lf 102265051635850) (lf 113263389532298) (lf 9224435015574619766954) (lf 10469212176)) (node (lf 8486322024707295297670) (lf 1080987069898653896) (lf 136905574121688) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 16107044965) (lf 13624270987) (lf 13624270987)) (lf 16443154581) (lf 6241804363) (lf 3506487)) (node (lf 1237015) (lf 1630279) (lf 1612345848116068390) (lf 3211625)) (node (lf 157231907782670) (lf 15906611405) (lf 16175194319) (lf 1015824)) (node (lf 90067113590792198824411146) (lf 7852433491) (lf 8658067577) (lf 128654538260526))) (node (node (lf 43431850270727) (lf 31339772813337) (lf 6241755165) (lf 3260741)) (node (lf 118209782161559) (lf 127007486173319) (lf 66527500755017) (lf 3359091)) (node (lf 10773348927599370633250) (lf 8781650092566125297806) (lf 16175177961) (lf 10201563160)) (node (lf 7315234859) (lf 1540279456911474710) (lf 3449251) (lf 12482797626)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 1974447) (lf 53332287348761) (lf 3359007)) (node (lf 1204243) (lf 102816283967642) (lf 1585337444088905808) (lf 3359063)) (node (lf 3959660571) (lf 15638143177) (lf 1630362445917274154) (lf 3441021)) (node (lf 88859811120682653817520134) (lf 101553901350691461298487368) (lf 66528305946681) (lf 12482723875))) (node (node (node (lf 109962438189190) (lf 14362312790) (lf 109962438189190) (lf 109962438189190)) (lf 102816485367955) (lf 123709622509721) (lf 3309867)) (node (lf 12013756563) (lf 614467) (lf 827491) (lf 3440993)) (node (lf 33537050976269) (lf 5436448843) (lf 62129722712141) (lf 12214255632)) (node (lf 7046897705) (lf 696403) (lf 70926889492541) (lf 16644333688))) (node (node (node (lf 7453250302387237781643) (lf 1015909) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339772796951) (lf 190221686292554) (lf 3359035)) (node (lf 3691192343) (lf 56630687948871) (lf 128108608413863) (lf 3457387)) (node (lf 1843353) (lf 44535523139599) (lf 16040943791) (lf 100065759117336)) (node (lf 129205167038635) (lf 14564368595) (lf 8658034785) (lf 102266795671606))) (node (node (lf 3154239499) (lf 66524279136281) (lf 68725987057741) (lf 3211591)) (node (lf 963853893275631750) (lf 1035945575462789254) (lf 108807456308923179341512744) (lf 3506547)) (node (lf 1417385) (lf 53331750412365) (lf 6644457523) (lf 102265050841116)) (node (lf 1941677) (lf 119311441748167) (lf 3383707) (lf 12483076154)))) (node (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 53332287332377) (lf 3490079)) (node (lf 1812127763) (lf 1126002723126591642) (lf 15101321433) (lf 3490135)) (node (lf 221203) (lf 7181279307) (lf 138004616011979) (lf 3383707)) (node (lf 127005875314855) (lf 132505178595529) (lf 13872528070710125068344) (lf 14362001443))) (node (node (node (lf 2885804043) (lf 128657893703776) (lf 2885804043) (lf 2885804043)) (lf 1482805) (lf 136904298930389) (lf 3440943)) (node (lf 15944596496403) (lf 11953940565911115726914) (lf 1876195) (lf 3539297)) (node (lf 10478164998020038606868) (lf 7315529805) (lf 68727060930637) (lf 14362001424)) (node (lf 1400875) (lf 118211795902611) (lf 14020102025498824900668) (lf 102266258800686))) (node (node (node (lf 42333143965709) (lf 136354877866086) (lf 42333143965709) (lf 42333143965709)) (lf 1396146674501828630) (lf 1810525) (lf 3178813)) (node (lf 5838659603) (lf 98530627489893313900199942) (lf 8781695141208057757862) (lf 3285391)) (node (lf 417827) (lf 1504246261309030414) (lf 1974385) (lf 117657945423896)) (node (lf 129205167022219) (lf 16443449557) (lf 3187075) (lf 123157516910646))) (node (node (lf 5301985295) (lf 11511308765289750364200) (lf 68725718491165) (lf 3244363)) (node (lf 48932092846103) (lf 7047028807) (lf 136904835915977) (lf 3342709)) (node (lf 1876141) (lf 62127843434569) (lf 203416228479026) (lf 123155772080156)) (node (lf 166029410254862) (lf 118211661586583) (lf 3244303) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21be15a82bb0995 0x21c60ad81610999 0xdba439c3130599 0x185a43ac373061a) (w 0x1c2431f48778e3e 0x20f427488428c7f 0x21ee213876690f3 0x21a442084270ed5)) (q (w 0x21fe092814890fb 0x20f2440c04d010d 0xa6a43dc85f10f6 0x1c2438348838222) (w 0x1c1c38486e4910b 0x222609287f4910f 0xb32445c3130899 0x1c7c31d488d8876))) (q (q (w 0x223e38486b68c77 0x167c24c88918e0e 0x2256274859a9127 0x53444bc8770d65) (w 0x17dc38e85c49133 0x227638f86b29137 0x1acc44fc71f0e39 0x228e24c88a18b8a)) (q (w 0x1d1a32bc71f0cad 0x1b22452c85d072a 0x22a626888a78be2 0x1c0a455c0710e8d) (w 0x22b62e2889f913e 0xdc2457c1bb0a15 0xd1443948b18046 0x1b82459c37110e7)))) (q (q (q (w 0x188245ac71d0e3e 0x76c10648b78bea 0x22ee0c781fc9173 0x7fc08881bf0539) (w 0x68413548bd8296 0x18ec37048bf81d6 0x230e39385c49183 0x18842e285f50e51)) (q (w 0x1904374861c8c43 0x231e072887e918b 0x52a464c0cf04d1 0x22cc1b948cb824a) (w 0x23360e481fe9167 0x1422323c70d0c8d 0x52a467c31109ae 0x35c0a648d1918a))) (q (q (w 0x23561d0857291a7 0x16b246bc3d710e5 0xee41f948d9887a 0x23763d0800e91b7) (w 0x1aea2fbc5f70e21 0x1ba434448df8d7a 0x16ba471c72511c3 0x13042628855088e)) (q (w 0x1a2e35e868a8b5f 0x185a2f7c5ef0c95 0x225c24b46178bee 0x1a92473c14711cb) (w 0x23a635986a58e3e 0x1864475c7150cb1 0x23be352871091db 0x3a478c7bb001d))))) (q (q (q (q (w 0x1e6400747a58f4a 0xafc2f586728f33 0xbac1b448f38c5a 0x1c8e39185c491eb) (w 0x1902446c4311119 0x2409648f78be2 0xe64166412d825e 0x23e62f9864e825f)) (q (w 0x186c47dc7090d35 0x1a5a47fc3f111fb 0x17bc30d46978e3e 0x15a42fa86ec9203) (w 0x187c47c82629207 0x1e5400749058456 0x241e37487248f2b 0x804484c5c50c82))) (q (q (w 0x24362fa86449217 0x23ec343490f8402 0x9b60d1826c8d0f 0x1f7c3ee84150fd5) (w 0x244e34b86b29223 0x187a48ac7150e25 0x10f42d445f38be6 0x1f541078182922f)) (q (w 0x1f5248cc8590f76 0x60a48cc9190426 0xafa3d0c82d0f42 0x1eec0c1482d8cd2) (w 0x17ac31647bb90b2 0x1bc42be45eb82de 0x12c106462d8bda 0x247624385cc9237)))) (q (q (q (w 0xa6248fc1f30531 0x1aca490c29b00a2 0x249610089238c76 0x1a0a493c22b0515) (w 0x12242e649298bee 0x1a0e38f86829257 0x1c54353492d8d66 0x116434cc699125f)) (q (w 0x218427d886a9263 0x24d617583709267 0x11622bbc57709a1 0x85c43549378772) (w 0x238430e49398faa 0x210a49ec35f1277 0x210a49fc5d30b9e 0x192a4a0c5d50bb2))) (q (q (w 0x17443b5463f8c7e 0x18740a6464b8ede 0x21a320c6410be2 0x250e1b88369009e) (w 0x138a4a2c8ff0299 0x8324a3c1a30ab6 0x246c14e49498346 0x246e2e585c903b2)) (q (w 0x3a3c8c791001d 0x12b441f479d8f3a 0x253608c877e9297 0x10124a7c6410401) (w 0x6aa4a8c431077e 0x93411e41ab82c6 0x1fec08b878492a7 0x1c9e35e872692ab)))))) (q (q (q (q (q (w 0x18840a6461f8c3e 0x21042eb886892af 0x8cc14c49599282 0x130426285a692b7) (w 0x39c11c826892bb 0xc4c1a283ae92bf 0x1b9a4b0c37106e6 0x10543e945f18be2)) (q (w 0x11c442246e78f8a 0xd342a449638efe 0xb1c1d749658986 0x72414649678586) (w 0xa6c3fa49698552 0x1bce38486f292d7 0x1bba4b6c3450661 0x160c2e0496f8e3e))) (q (q (w 0x17b62f6871312e3 0x1bba4b9c21f0531 0xdd41b845f78bee 0x25d626185468ddf) (w 0x177231fc63f0405 0x431189778e1a 0x70c0e5897982de 0x25f62c2859e92f7)) (q (w 0x1bc24bfc4270b3d 0x1c5436249818e2a 0x177400046f18de2 0xc3417b45dd8bbe) (w 0x177e48a86e2861b 0x15f2371c02b06e1 0xc341b749838b06 0x7cc0f3430d86e6)))) (q (q (q (w 0x196438a863c930b 0x261e115825e8cb3 0x262640081c90fa5 0x19724c5c39f0599) (w 0x9dc4bf45f58bea 0x25fe0c784d08cbb 0x12ce0b484bf0965 0x16f24c6c6570e21)) (q (w 0xa7c3fa498f88f6 0x14c24c8c21f0456 0x2656028899380a6 0x15fa4cbc3950ad1) (w 0x1c43a049998456 0x1b5e37486d69337 0xa2236ac7150da9 0x23040ff499d8bea))) (q (q (w 0x137e0c284de9183 0x19f24cfc5330ae5 0x160c413467d8e1a 0x268e1d084a89343) (w 0x6ba4d2c5350b85 0xb324d3c55d0ab2 0x102c20282e5085a 0x26ae18782f49353)) (q (w 0x10224d6c40b080a 0x10224d7c43305ca 0xf5c1ec84a906c6 0xd8e4d789a9059a) (w 0x1b1a4d7c5350acd 0x196414746c78e12 0x156417583729363 0x23d62ac88f49367))))) (q (q (q (q (w 0x26d6014802d0815 0x142246bc8d70811 0xb324dbc573037a 0x17324dcc42d0866) (w 0xbb420549bb8a9e 0x26fe22282cc937b 0x12ca4e0c30f0599 0xb32297c52f0aa6)) (q (w 0x139c2d649c387b2 0x271e1ec83c4938b 0x4ba4e4c1dd0419 0x23dc0ff412f873a) (w 0x153c1d083689397 0x273e2d88526939b 0x19a2322c9030c89 0x19a615f800112ee))) (q (q (w 0x30c05f8033005e 0x25e2481c1070212 0x3a114c2210452 0xe94166417182e2) (w 0x25de1eb83c4874b 0x274e20589d18812 0x171c14e49d5804e 0x23ce479816e93af)) (q (w 0x12c24ecc11b0ef9 0xc3c17944b1897e 0x27761ca849893b7 0x1baa4efc05306e5) (w 0x1c439b49e18d7a 0x12523dec7bd13c7 0x3640a449e5912e 0x27a6154828c93cf)))) (q (q (q (w 0x9a24f5c4d90965 0x1c5430c49ed846a 0xa2c476814a93df 0x171444f859e93e3) (w 0x12524f9c583113f 0x24bc39049f59142 0x27e62e2845713ef 0x4224fdc5d308ca)) (q (w 0x19a24fec03104f6 0x101218dc31b0646 0x24040a649ff886a 0xd3c2a34a0184be) (w 0x280e29a85128a8f 0x12624e6c4891399 0x1a9a489c3f11226 0x116c43f86a793de))) (q (q (w 0xecc33449ef824a 0x10fc4df43b38776 0xe8e1d183a4937f 0xe96190811908b5) (w 0x21cc166834d0a55 0x93414c4a058626 0x282644b8498940f 0x282e03983850296)) (q (w 0x102a506c1170291 0x116a507c48b05d6 0x6e41064a1188ca 0x944a14a138aba) (w 0x12c1b74a1586e2 0x23a424a4a1780a6 0x187c0a54a1988b2 0x286e03f861f8b8a))))))) (q (q (q (q (q (q (w 0xc9c2f486650d01 0x278435d4a1d8002 0x23e647c869e8d77 0x24060a4890104bd) (w 0x1a6e34d888f0929 0x223e1f788fd0299 0x158a4f0ca090291 0x23fc0a44a098706)) (q (w 0x287e1be849891ff 0x1a7a510c1b90355 0xfc4393c5c50e4e 0x289639085c49447) (w 0x1c82513c46513e9 0x1714389c7130e2a 0x43a514c5bd0e43 0x19cc15f40c98192))) (q (q (w 0x171448386c88ce7 0x241e21f85a88d93 0x227638e889d0925 0x288a34fc6bd0d3d) (w 0x17d43944a2b81ca 0x28be2e2828f145b 0x1012328c6670ca1 0xda2518c4030056)) (q (w 0x9c1b44a3386ea 0x1c4c2df4a3586de 0xaa414547138b8a 0x1c1c38486a8946f) (w 0x28e632882628e0f 0x100a51dc40d0b59 0xbda51eca3105ea 0x52a51fc369146a)))) (q (q (q (w 0x10d42544897912e 0x290e45688949483 0x99c13480290355 0x291e0728148948b) (w 0x12a2524c555147d 0x16a2525c34f069a 0x22d42e24a4d87b6 0x293e27484ca916b)) (q (w 0x9a2528c8fb07dd 0x14042d64a53816a 0x19b633682be94ab 0x177e2b185df0b79) (w 0x136c26e802d05e5 0xbbe17784e494af 0x22be26d88af09c9 0xa3a52cc4fb0b49))) (q (q (w 0xb3c2034a5b824a 0x1c7c359849694bb 0x119438ec5c50e3a 0x297e0dd85068e3f) (w 0x1132530c12508b5 0x1136201840b01de 0x13e2338c671057d 0x6d626584d1036a)) (q (w 0x1712531c4351479 0x24b424b489d913a 0x1ab2532c07306ba 0x28b42e246ad8d7a) (w 0x1f3452187d0945b 0x29a62a589b694cf 0x14a42938055065d 0x28b6516828a94d7))))) (q (q (q (q (w 0x29b63e68a4f0fa1 0x27de2e289f708b1 0xd6a4f4c1bf13d1 0x12244d14a6f85ae) (w 0x29c6273859a9347 0x15ca539c2eb0805 0x238c2e24a7589f6 0x29de039814a91c7)) (q (w 0x1a2453cc2cf06bd 0x1c9406786e90812 0x1a2603985c512ae 0x29ee134802904cd) (w 0x29f6039893d0295 0x12c253fc0730e69 0x59c11e44b182d2 0x6a60b181a8847b))) (q (q (w 0x163a0d7c163035d 0x5a425a458f898a 0x8ee0b3823a896b 0x78a0f0c16503c1) (w 0x5940f341e382ca 0x7960b281e483cf 0x233a0d6c1630359 0x130428348cf8982)) (q (w 0x142e260850a8a0f 0x14222a4c4c30a91 0x59c4a945098982 0x23d624588f492a7) (w 0x26124d3c163134d 0x121c520498582ca 0x7460ae81d09483 0x13da44ac5d51129)))) (q (q (q (w 0xad417144f78972 0xc9e15b832685c7 0x162a27cc4b909f1 0x57c118458b897a) (w 0x150e25d85428463 0x65a0e7c15d039d 0x56c0ca419782b6 0xb8615a82e0832b)) (q (w 0x12ba16fc2b505bd 0x3a44a844af82c2 0x26f624589bc92a3 0x277232ec5d70cb9) (w 0xadc50e49dd8bb2 0x25ee0ae897a943b 0xeca18dc2b70635 0x179c00043b38572))) (q (q (w 0x17a62f480008bcf 0x22f0c5e10001 0x179400045e38bc6 0x862fc80208003) (w 0x5ba055c6050155 0x18940b745e58c46 0x1816313816e8bf3 0x5ba311c62902dd)) (q (w 0x19ac15f416f8c56 0xafe33782be8c4b 0x17121eac69507a9 0x1c942e246278e52) (w 0x176e39585da8b8b 0x1832309c7150c25 0x1c24010460d8e12 0x2ae38480aa8043)))))) (q (q (q (q (q (w 0x183a301c6e90c05 0x1af430a460f8d7a 0x184633386108c2b 0x19d2314c70d0d81) (w 0x1c34317462b8e1a 0x18ce38686328c5f 0x17e22f0c70f0bc1 0x1c3c31245f98e1e)) (q (w 0x178e38085e28c4b 0x19b2302c7010c09 0x1b7c00046678e02 0x188e36f86228003) (w 0x17f215fc6df057d 0x1ac433c45fd8d62 0x19b635886928cd7 0x19c22f3c6b10bcd))) (q (q (w 0x199431c466f8d62 0x198e33286628c73 0x3a2f4c6650bd1 0x5d4007416382c6) (w 0x5a60b4800e82eb 0x3a0b2c165001d 0x5cc007416782ce 0x19963d5800e82e7)) (q (w 0x3a338c7b3001d 0x1ebc00746758f6e 0x3e399800e8cf3 0x60a003c0070305) (w 0x340c1400b8016 0x12dc15d84ae801b 0x12be25f84b48307 0x26a225ac1bb119d)))) (q (q (q (w 0x174c5134693890e 0xd8e24483628d2b 0x12a2358c5d30e3d 0xb3c1b446bd868e) (w 0xfcc0a283608d83 0x24bc47d88e108ba 0x1b7e51287230b8a 0x1a12374c32114dd)) (q (w 0x1ba43e14701925e 0x25d2374c3750742 0x1c364db870983ee 0x21fa387c11b146d) (w 0x1c7e3768715916e 0x1c9623881550ee5 0x1ca6005800702cd 0x23ca395c12513cd))) (q (q (w 0x792399c4ef09e2 0x4ac14d47ab80a2 0x24bc44184588f5f 0x22d42b347b3944a) (w 0x233e353814a8f6f 0x52a4bac119148d 0x289e1b089a99276 0x1cd43b980730232)) (q (w 0x1ab41d24a3782aa 0x15642e64a6f9186 0x2a0e2a685cc9503 0xdc41b4804f0661) (w 0x2a1e53987c2950b 0x1712544c7090ae5 0x1f3c3e88a030dae 0x1c4439285bc9517))))) (q (q (q (q (w 0x2a3606f85e88e4b 0x2892547c14d01c6 0x29fc1ae4a91925e 0x11c41d24a7f86ea) (w 0xf0e05a83c29527 0x1e4254ac04d03c9 0x2a5e005800d000e 0x1cc4d4c9a906b9)) (q (w 0x1cc1c389a89533 0x2a6e088845c9353 0x1dcc54ec11913cd 0x2a7e0ab81550eaa) (w 0x2942550c5350fa1 0x1eda528c61b0836 0x3cc3c847b78a6a 0x18844f34aa381e2))) (q (q (w 0x15e42fb85bc954b 0x17de2c184ad0a6a 0x2a9e46185f30291 0xd7a554c7210b81) (w 0xc6a555c06f05b6 0x14cc5144aad877a 0x1ba43808456955f 0xe843e183210772)) (q (w 0x152c37487ce8e03 0x1f3451e85cd0f8a 0x1c1c44a46e98742 0x1c1e1dc841b08b2) (w 0x29b42de89150d89 0x15543e784ad0a6a 0x28f420182cf0b9a 0x1d5408c87070f8a)))) (q (q (q (w 0xf641ee845f02ae 0x1f542c184810ee6 0x1f443e687cb059a 0x1c4429985bc8e0f) (w 0x11643e786a514d6 0x1f141dc81190bee 0x1c1c2e584870912 0x160c240877308be)) (q (w 0x12cc3e582cd0faa 0x11622fbc7cd0fa2 0x4642de870791de 0x26dc3e285330772) (w 0x160c3e585cb090e 0x1a641f74a6d8fa6 0xee420d80d908b2 0x1f144dd8a3c9563))) (q (q (w 0x55c3aa81191562 0x12043b98a6d07b2 0x1f4c2fb845f0faa 0x12943e582cd07ba) (w 0x16f44778456894b 0x1f3c3e185350642 0x17de2e685530ab2 0xc842de892906b5)) (q (w 0x154c2e648ef8a6a 0xb3c47787cf1253 0x1f1453984030f86 0x27da477c5f70772) (w 0x2a1c3e24a6d8232 0x23bc39a83b9070e 0x117c3ea85830bee 0x1f3a2fbc7d10fa6)))))))) (q (q (q (q (q (q (q (w 0x12ac299853514d6 0x1bcc38885790b7a 0x46422c86a90d4a 0x121c24487c50772) (w 0xf7422f85f70b96 0x160c240877307b2 0x1f2c16687d50fa6 0x29b22fbc7d1094a)) (q (w 0x2a0c24387c50772 0x1dcc22f84a50bee 0x12963e582cd0902 0x17de1f183dd0b51) (w 0x129625287cb059a 0x1162477c1191549 0x4644f38a6d8d4e 0x2aa2543c1570eaa))) (q (q (w 0x1702552c7bf0552 0x2ace154811b0e0e 0x2ad63e785b10f7d 0x2ad255bc5351451) (w 0x17042de82a90a6a 0x160c3e88721156b 0x12043b9845f0fa6 0x1f2c16687d5094a)) (q (w 0x14cc38b85bc9573 0x1c042bc89b70de6 0x1efc2d887cf095a 0x171c3e583b91566) (w 0x1c063e687d30b06 0x2a242a381770a11 0x21fc3df4509936e 0x1c6c45b85090b62)))) (q (q (q (w 0x33c4db85330b7a 0x1f1451e86930742 0xf641ee845f0e02 0x171c2e484810ee6) (w 0x1f543e98583094a 0x142655c87cb059a 0x117c1d08a6f0f85 0x15e428785bc8d27)) (q (w 0x1a944b7891508ae 0x143e2c187030e0a 0x166c20d81570ea9 0x1a4c54484e70a1e) (w 0x2acc3df85b10f9e 0x1dcc22f87c50772 0x160c25285c70902 0x1f2c16687d50fa6))) (q (q (w 0x160c552450f9572 0x1c064978a928d27 0x2892382c8e106c1 0x1a4c2d887cf0e02) (w 0x14242878a730f86 0x1dcc1ec83dd08be 0x1f4c25285c90902 0x12063e582cd0faa)) (q (w 0x1704387857508b1 0x1c44475892f094b 0x46c154889b144a 0x1202287c7bf0a13) (w 0xb341ee83e30b52 0xa5c2d944818f96 0x260410f857c8d27 0x1732380ca250f66))))) (q (q (q (q (w 0xee44fb47178aaa 0xc6c20c83ec8f67 0x52c06f80e306b2 0x230c34f85f3154e) (w 0x1066512892f08ba 0x1062537c8fd028d 0x10660aa87730232 0x121c552c3a90951)) (q (w 0x33c5534ab98902 0x2a7a55ec4051577 0x102255fc8c30be6 0x5241b38ac1819e) (w 0x5543b981190b9a 0x2afc3e28ab90952 0xd9e46185f30902 0x1f143e183b90831))) (q (q (w 0x1f241b384870912 0x1f2c16683c90f1e 0x295c3e643678fa6 0x2a7c06c8a508793) (w 0x10660ab87550772 0xfba464c21f1191 0x103406c88c30d3e 0x1f141dc84410eaa)) (q (w 0x1f2c1668441885a 0x16042bc436786ce 0x26042bc4a518956 0x2b0e08c861e9573) (w 0x1cd40aa877300e6 0x12044d187c3158b 0x144c36b869c958f 0xc8416b84ad07da)))) (q (q (q (w 0x10643e2469d8772 0xb341b38ac7085a 0x1e421b3c7d30f96 0x188453b4ac7809e) (w 0x230c3458a7e9593 0x1dcc08c8abc94ff 0x10643e285c902aa 0xdd43448734957b)) (q (w 0x10643e285c90952 0x1f0c24087d306ce 0x11c43838ab48833 0x1dcc08c87d50b06) (w 0x10644d187d102aa 0x12043e98abd0762 0x45c53b436786ce 0x55439a87730833))) (q (q (w 0x1c1e2388ab28d13 0x1f2c166844106cd 0x150429f88f286cf 0x2ace2c085a88883) (w 0x158a55ac4fb0b59 0x14d42b14abd916a 0x17342a583a88ac7 0x122438b4acb8952)) (q (w 0x1a141dc8ab88e2f 0xf6c53186e90f8a 0x1f342d284ad0b02 0x17341d4854d0ad6) (w 0x1f2c166843f0952 0x10fc2408aca8ad7 0x1a161b387cb059a 0x5543b98471150d)))))) (q (q (q (q (q (w 0x2ae606c89568dd3 0x2afe2438abf0f89 0x12042b546858d0a 0x1a1455f87cf06ce) (w 0x17a433d82e08ad7 0x160444d87248d0b 0x1c5c3e78535120e 0x12042b589a30fa2)) (q (w 0x1f2c1668367087e 0x13ec52b456b8faa 0x241e1d884048e4b 0x1f0c31388b70d11) (w 0x1a262b585b10f7e 0x1a243e7832114fd 0x10fc2e484a90f86 0x15ac24087cb059a))) (q (q (w 0x16042ef468986ce 0x16b42d4847109ce 0x142253fc1550ee6 0x2afe0aa877308e2) (w 0x1296238811b0949 0x16c43e7853514fd 0x1f441ba8abf0f7e 0x1a244d187d5087e)) (q (w 0x12042b585c90952 0xd9c3e582cd087e 0x464238845886cf 0x15ae05d8a528903) (w 0x27e2344c8ad0b35 0x1f2c54b49f98642 0x113e227857894a7 0x13da53fc3831139)))) (q (q (q (w 0x2a5e44f859b036e 0x227255fc3850e69 0x160c514489d881a 0x2b3627a85689597) (w 0xf12567c5350b79 0x2b462048403016a 0x16f42e081f10a85 0x2afe55f849695a7)) (q (w 0x2afa2a1c6db0a85 0xa6a36dc8c311be 0x16c42e64abf849a 0x2b5e23287d495ab) (w 0x1b0c0c146db8db6 0x2b6e067814895b3 0x1b7633786dd15a5 0x1372569c583159d))) (q (q (w 0x52256ec4e50622 0x102256fc0cf116e 0x23940a44ae185e2 0x116414285c095c7) (w 0x1bcc49789150afa 0x136a142c723144a 0xb5c1f64ae5859e 0x160c1dc870095cf)) (q (w 0x2ba60eb829c8e03 0x2bae16182e915a1 0xb042a684fd1511 0x2bb6067890689fb) (w 0x2bbe10f83b10af9 0x1f1a578c1830af1 0xd7236dc6db158a 0x152c2e64ac59276))))) (q (q (q (q (w 0x2bd62c085a695e7 0x137426d802d0351 0xba421c840895ef 0x2be620685a885d3) (w 0x10bc1664afb93ea 0x3cc5704afd8872 0x136c1878a5695ff 0x112422182cc94af)) (q (w 0x112628185ac8887 0x16a2580c5450ae5 0xe0c4514b038b1e 0xa7405b823a960b) (w 0x18cc0e74b078532 0x1bcc2bc46338bca 0x139c2674b098e46 0x2c360888aa69617))) (q (q (w 0x16b2587cab30db9 0xb1c1b34b118a0a 0xd1c52043678586 0x5e42c74b13868a) (w 0xc6422e4b158a0e 0x2c662438ad0962f 0x2c6e16782d70f8a 0x2ab258ec9c50995)) (q (w 0xee45734aad876e 0x1acc24a87c6963f 0x2c02590c40d1136 0x1c9c58f4b018746) (w 0x2c8e37987228e4f 0x52227ec31309f9 0xdd44cf4b2581ae 0x1acc38884930b7a)))) (q (q (q (w 0xc64360499f88ca 0x129615484a48d83 0x2c9e2ac82eb09b5 0x287433d82bd05c1) (w 0x74022809f0bd2 0xfbc1f6845708b2 0x124c35986970d4a 0x1f3425684ca857b)) (q (w 0xda447a8b29859e 0x29cc59484029657 0xc644fd8b298762 0x1a44654b2d9656) (w 0x2cbe36d87c306de 0x2cbc18c81251421 0x17cc2d887bf165f 0x1734598c8c30d5a))) (q (q (w 0x1b6c3e18b2d0f9e 0x2cb639186c709ce 0x1f3c3e885350ac9 0x1b8459685550a9e) (w 0x139c36d87c31136 0x2cce0928458965b 0x294c59ac58d0b51 0x22c42044b378432)) (q (w 0x2cb43ea48b185da 0x14d459887ce965b 0x14cc2b987d10b9a 0x160444d87110b7a) (w 0x2cc63ea8b2d0b4a 0x15542a78aa10f9d 0x226c38885bd1662 0x16043ea86db0f86))))))) (q (q (q (q (q (q (w 0x115a550cb2d0b4a 0x2ca659583191652 0x2c8455083750e39 0x19f41934aa18f8e) (w 0x2acc2de467d905a 0x19f419d87d5165b 0x1143e087c90a1a 0x141427d81aa9663)) (q (w 0xdbc0348a8e9673 0x1b6c3e1878f0f82 0x13ec2b187d09677 0x132a2b1c5ad09ce) (w 0x16942ee84e705ba 0x15e42bf8581014a 0x9142c542dd895a 0x1f5259ec5790afe))) (q (q (w 0xdd416e87cd0ac6 0xc7c41686731676 0x1f043e48b310f9e 0x103c20986db0f1e) (w 0x17cc44d87110dc2 0x27d439186f30d8e 0x115c22c80450632 0x158e1dc88c30d5a)) (q (w 0xc7c598c2dd1059 0x15542ac87cf0f9a 0x115c22c80450ac6 0x103c35686c70de6) (w 0x27d446187230826 0x1f0c3c787c10f92 0x2c3a2b1c3b90db6 0x1f12587c7c10f92)))) (q (q (q (w 0x2c843e38aa10ac6 0x1f4429a8b2c8ac7 0x226c38885ad09f6 0x2b1c1b84aa18f9e) (w 0x2b1e17588f51162 0x159a596c0b30535 0x741704b3b8d76 0x102259fc3ef07da)) (q (w 0x29cc1758ac7016a 0x2d06092814e958f 0x2b1c5a1c6e713e9 0x15542b187c71642) (w 0x2272590c6db0f86 0x259c568489d86ea 0xee415e4b4585d6 0x22745a287c50dce))) (q (q (w 0x1f042638b2106ea 0x1f1c36d87c30f1e 0x1f5215ec50d0ac6 0x15542d887bf165e) (w 0x1ab42f986db0f86 0x1f0c2aa85cd1186 0xdd42b4489d8db6 0x13a42e285f1113a)) (q (w 0x1f1c3e882bd0f9a 0x267a15ec5630fa6 0x1c8c44d888514e2 0x1b7419f8496913b) (w 0x108c20e86dd8b7a 0x289444e88df122a 0x14343e087c91186 0x157c36d87c30aaa))))) (q (q (q (q (w 0x2b4244ec7d50b06 0x1f4a4cfc2c305ca 0x1341b7489d913a 0x1f1c44e82bc809b) (w 0x2ec13442bd8ac6 0x6a41638aa3089a 0x13c01283310f22 0x2b1c47a8371062e)) (q (w 0xbac27281bb0ac6 0xaf42578b270ab2 0x22ba226c6db0f86 0x158c2ac82eb0ae2) (w 0x12bc593844d062a 0x1f2c36d87c3057a 0x11362b187c71686 0x102a448c8910929))) (q (q (w 0x2b4c3ea489d8762 0x29c644d87110fa2 0xec422a8adb0809 0x164c29985790a26) (w 0x29c42a78b29136e 0x1f2c4fa840d133e 0x17cc25686db0f86 0x1bcc36388c30d5a)) (q (w 0x1f3451286d50e46 0xdd424b45938fa6 0x2d0c44d86b30b26 0x189433b45938f9e) (w 0xaf4226859294e3 0x133215ec5630f8e 0x532226c4f10316 0x940d4456381ca)))) (q (q (q (w 0x2a8e27385648b27 0xd242b94ac78b4e 0x153c27d88f515b7 0xe6c4c54b218736) (w 0xb041948a489317 0x1c261a487089493 0x26da56dcadb1511 0xc641b947098e12)) (q (w 0x270e1a389c29653 0xe2422c81230cf9 0x27ec209840f0d5a 0xee44fa88c30d62) (w 0x1f543e387c10f92 0x1f0c15e848b0f8a 0x2cbe28687d10db6 0x160c38082850f7d))) (q (q (w 0xa163e283b90fa6 0x116441682dd0f99 0x1b1c1c483251542 0x104c20786ad1302) (w 0x1c8c35889fb081a 0x1f3c4fa88c3144a 0x1e3c3e087c9165e 0x1f4414287c50772)) (q (w 0x1b6c3e1848b0faa 0xa163e382bd0b92 0x2c3a16ec6490461 0x1ac44fd8711066e) (w 0x1034209840f1136 0x1f543e3850d0d2a 0xaf424587c50772 0xa142af86db0f86)))))) (q (q (q (q (q (w 0xc9459884588c93 0x1ab44c086c7063e 0x230c512872313f6 0x104c2078ab50f9a) (w 0x19243e78695081a 0x1f1c3c787c10f92 0x122c3e283b90faa 0xa1436d87c3057a)) (q (w 0xa143738694850b 0xaf424587d50f8e 0x132a142c6db0f86 0x2b5c14242bd860a) (w 0x25dc50742858f8e 0x1b9e21783c48c93 0x122c20480b514e5 0x2c4507470185d6))) (q (q (w 0xc5c4574aa18172 0x1a7c37b4ad789b6 0x2cbe2c0857c961f 0x15a2598c1b90351) (w 0xee41f74b438d76 0x2d1e1dc83ec968b 0x223a5a4c58314cd 0x2d2e06c888f8772)) (q (w 0x12ba5a6c1550509 0xb0445783690652 0x1f4c4db8b48969f 0xd9c097843505d6) (w 0x1f2c36d87c3050a 0xbac5a74b49881a 0xd9c097848914ce 0x1f2c36d87c3050a)))) (q (q (q (w 0x28542724a678fa6 0xda41948709095e 0x2d3c5578b48969f 0x26e43e9858314ce) (w 0x4bc24484350866 0x1b6c3e1828506ce 0x1dcc3ea84710f96 0x2a1a533c40d169a)) (q (w 0x299c543c7c50772 0x1dcc3ea8471050a 0x27143e94a67969a 0x273c3e78ad31656) (w 0x28943df86c7122a 0x11c43e885090e46 0x12cc52587730faa 0x2d34242834711ea))) (q (q (w 0xd9c0978a670952 0x1f0c14284890f96 0x273c28745098db6 0x4bc47a84b308e2) (w 0x1f0c3e5828506ce 0x1b24595450f8db6 0x15cc273850f0f9e 0x292c3ea87730a12)) (q (w 0x12a45a68485068e 0x1f2c1b3812f14ce 0xa1436d87c30912 0x1dcc1428471150e) (w 0x19a21b3c7d5169a 0x7416a858901a6 0xee45a3857907de 0x10d422387c50eaa))))) (q (q (q (q (w 0x1e3c3e087c9081a 0x34c55185ac81a7 0x1bcc2f88325063e 0x1c8c2e28a8b0d3e) (w 0x1f3414284ad1186 0x15543e785350ab2 0x1f0c1b3854f0fa2 0x2a2a069c7d50db6)) (q (w 0x12b42c18ad3089e 0x1c8c379854f0fa2 0x34c3e98a25122a 0x15543e785590f9a) (w 0xd9c3ea86db0f86 0xa1610f826681a7 0x1f1c16ac5d30fa9 0x1a8445b8a9e86cf))) (q (q (w 0x103421a87c5163e 0x173c3e984fb0f9a 0x113e06985d10fa2 0x14ac47589e90f7d) (w 0x29dc3e786190b62 0xd1c51b81190642 0x2c6c0aa82cd0ee6 0x1cd422784a9166e)) (q (w 0x1f3428287c30f96 0x13ec28183670966 0x17443e885cf0fa6 0x298c543450981a6) (w 0x117c166877307b2 0x113c2548a4b02aa 0x1f2c27d85030a12 0x17443e883670f86)))) (q (q (q (w 0x113e06985cf0fa6 0x1f3c257869d0791 0x10d421f8b010f8a 0x16b42068445137e) (w 0x1f2c22785730a66 0x17443e883670f86 0x173406985cf0fa6 0x1f442b883c98faa)) (q (w 0x113e06987d50ba2 0x173c3e9843f0b59 0xf241d1844f01a6 0x1f2c3ea85d10fa2) (w 0x26a21e4c0d306ce 0x35c500444f8232 0x143e4678a928a13 0x1dcc039869d8232))) (q (q (w 0x152c3e781550e6a 0x1b6e06985d10fa2 0x1cc08c88cf0749 0x1f0c36d87d48f1f) (w 0xd9e1e480d306ce 0x1ba216ac2d501a5 0x10d41e4c7c50772 0x1f1c06985cf0fa6)) (q (w 0x285c34946db85aa 0xdbc44080870a56 0x16a41a3824d146a 0x2cdc10c848514a6) (w 0xf8c2d446938a9e 0x12cc3498a4b090a 0x173c3e984fb0a0a 0xe8436d81551346))))))))) (q (q (q (q (q (q (q (q (w 0x1f541b385d10fa2 0x16b416a87c701a6 0x1f5436d85cf0fa6 0x26ec3e842d581a6) (w 0x34c3ea83670ba2 0x13ec26d42d585aa 0x1a4e1cc89be86cf 0x174c3e384870791)) (q (w 0x34e3ea82d501a6 0xb5624a85ed0d69 0x169c1e4c3df0b1d 0xe5459d89dc8bdb) (w 0x1ba608d84588db7 0x1efe2f884e70ad1 0x1f0e01480b502c5 0x7fa3e4c1d90539))) (q (q (w 0xee450c47cd837e 0x233e0ed829e8f9f 0x27a63418a790811 0xbb420483d71165) (w 0x13d42204a37937a 0x160c3f54a4b89e6 0x47409085e894c7 0x47c09185e694cf)) (q (w 0x34005879494f3 0x160c2bc4a878fc6 0x941048b309517 0x2a1e0038a86953f) (w 0x16c4551c1db0539 0x2c6e0418372955f 0x832595c4d90419 0x14c2598ca13035a)))) (q (q (q (w 0xee44984b2b9656 0x10450e4931968e 0x26164c2820c966f 0x26fa4a2c0d91289) (w 0x137259dc43f1602 0xf5c1e14b498336 0x23a647484568787 0x14c42948349065d)) (q (w 0x2a1e3f18a86865f 0x6b25a6c69f1689 0x2dc14c4b4f8376 0x1a5c5a24b51853a) (w 0x52a5aac6b316a7 0x2944bd4b578232 0x2d6e25784e496b3 0x26925aec08706dd))) (q (q (w 0x2d7e1548969131a 0x16a25b0c1850401 0x15e258ac5ad162a 0x16042d54b638de2) (w 0x2d864868b608b57 0x10225b2c24d0475 0x8025b3c4030f86 0x72446046458c8a)) (q (w 0x280c42248c1935e 0x2dae059816696d3 0xdc24b6c96d06e1 0x68c13548d791ae) (w 0x5940b1820c96db 0x13940dd81a896df 0x8ac12e41a989b6 0x196632c828c96e3))))) (q (q (q (q (w 0xbb44de83d70811 0x2dce1ca873e937b 0x6a25bac2eb09c9 0x8f413441a985d6) (w 0x2dde13581ab02f2 0x25e25bcc8951085 0x15f20c4c1910312 0x155456a4b7b8456)) (q (w 0x2dfe4ae885496fb 0xb7a5c0c4b30a55 0x7f2538c2b514e2 0x2c9c4244b83921a) (w 0x12ba5c2c4bf0982 0x235c5074b87865a 0x22ca46bc2eb1366 0x25e21fbc3d707ee))) (q (q (w 0x10225c4c2bb096e 0x15f25c5c3170622 0x9c4d54ab39566 0x9aa4d5c40b080a) (w 0x13925c6cb77004a 0x14aa5c7c025004e 0x163c2d34b91837e 0x7040e389789727)) (q (w 0x2e5e0c28284972b 0xdc25ccc18f1079 0x153c1cf8a890622 0x2e7627d84dc9737) (w 0xa225cfc18503f9 0xe5a110c2210546 0xcc2151c6250d1e 0xc4417b4ba1868e)))) (q (q (q (w 0x178431881969747 0x2e9618782f6832f 0x25e602d805d12f1 0x15ca5d3c4ad0af5) (w 0x14c25d4c54f0a06 0x29f21a4c5290692 0x1c439e4bab870e 0xb5c1af4bad80fe)) (q (w 0x2ec61c38568975f 0x1f7a5d9c07f12ad 0x45c3bd4b999732 0x45c3c44bb58fe2) (w 0x11ec24a4bb78ffe 0x2eee08c87889773 0x28225dec38306b9 0x26743134a098bb2))) (q (q (w 0x27262ab89c8933b 0x2efe0e785e70c6d 0x2f06109820f000d 0x2f0e109820f0e51) (w 0x1fe400580070f31 0x2f1e20a8a18978b 0x2f124f4c9e90d65 0x8ec14b4bc5801a)) (q (w 0x2f2e0ec81649793 0x1c1e1dc85830e0d 0xbca2cfc8910b3d 0xb3c272489195ba) (w 0x2f1e1dc8bc6979b 0x138c2708553095d 0xbd416183c489c3 0xe544114bcf8812)))))) (q (q (q (q (q (w 0x119c3c64bd1870a 0x24bc49b4bd388ca 0x2f3e4bb8bce926f 0x8f25eac03112f1) (w 0x12bc26e4bd78176 0x1fd4233877697b3 0x2f76190835a97b7 0x1aaa5efc32106b9)) (q (w 0x1aae22b82cf0e0a 0x1c162ab85b1065d 0x1d3a5f0c55309c5 0x15342584be38b06) (w 0x16c40f244b18a96 0xa5c0598bc897cb 0x1a6e34d8b4497cf 0xa5a5f4c4ad0fc9))) (q (q (w 0x83c109800d046e 0x76c3824beb840e 0x22e62ab88b88e0b 0x12125f6c1db0a61) (w 0x258a242c2c10586 0x28c407a496397a6 0x16c45ec4bef880a 0x16a418b8a5e97b3)) (q (w 0x297c2d64bf18b4e 0x2fc42c783df0586 0x2fd62e8856497e7 0xeb22fec5fd02dd) (w 0xa6a1d5c3ab0582 0x17241268a0700a2 0x2fde1c18496875b 0xd725fcc4e90ac9)))) (q (q (q (w 0x2fee19088c30d16 0x12a25fec6f30afd 0xc8422d4bff8746 0x2d8e5b184ca9803) (w 0xf14568800505e9 0x174429a8abc9807 0x30160e48514957b 0x1592603c50109b9)) (q (w 0x172c1b64c09916a 0x175c436436b86d6 0x17121b6c93f108a 0x142a454c4ad1152) (w 0x106c3b0493f862a 0x105c4214c0b882a 0x1d7a606cc0b0eda 0x2f5a607c829084e))) (q (q (w 0x15c42834bd7849a 0xee422e4c11862a 0x303460788349827 0x305e1908866982b) (w 0x30663ae8417102d 0x9a260dc24d04cd 0x30762d4840517ae 0x1da24a4c55b1291)) (q (w 0xf1260fc83f082e 0x2cc11e4c2187b6 0x2eb2611c26b04ce 0x2c3c2bf4c258742) (w 0xdc2587c3b9168a 0x2e6a5d1cba31822 0xcc443a4b9b8582 0xc442d64c118582))))) (q (q (q (q (w 0xb5c4894c278806 0x10342d68c149227 0x130422585a49853 0xb2e16284c50596) (w 0x2a1a31cc6390d01 0x1f6a340c21b0432 0x1f6a543c7e90706 0x1dc2f44c2b80fe)) (q (w 0xfe41e14c2d8ce6 0x151e26185468787 0x2ba252fc4c114bd 0x153453a4ae98b62) (w 0x26ce24589b294eb 0x29ca605cc0b181d 0x17444d74a738916 0x1ca60068728935f))) (q (q (w 0x26f21cfc39f1751 0x173c4b849bd8916 0x26962e889a492e3 0x2dd25d4c5c717b1) (w 0x122c4584b758ab2 0x267e245899e9163 0x274a5c4c1611711 0x17645fb49d38b92)) (q (w 0x2fde21c8c2697b3 0x2cea33ec2b70cf9 0x15745984b3b8a96 0x2d7e2e88b5e9663) (w 0x2efa46bc48b11ad 0x15640d44bbf82ba 0x2fc64ae8bf08353 0x27ca521c5d51485)))) (q (q (q (w 0x17442ef49f38b9e 0x29fe2ec8a7e8bbf 0x2c02566c5d51599 0x12ec2204b018a96) (w 0x1b6e2ec86da8883 0x622525c4b91495 0x12e4399418982b6 0x2e8e2ae8ba28e67)) (q (w 0x22e04580030119 0x23607c800501f5 0x2b4a07cc439133d 0x156446b40fb8baa) (w 0xfd61fa83f68873 0x23021fbc48b146d 0x284c5d148c18ba2 0x178c2ff808091af))) (q (q (w 0x2b4e3fc8bc4946f 0x19ba5d1c47112e1 0x12b42664bc5876a 0xb426b8b4e981f) (w 0x209c1c2874e969f 0x1cbc1c2877a984f 0x30c616b84ce985f 0x29ae16484c314d5)) (q (w 0x140d54c33897e 0xb5c4304c35847a 0x68c5f84c37904e 0x30ee02a830c9873) (w 0x12ba61ecc3904d5 0x2b742854c3f8a46 0xb3c4a34add89ba 0x9f2621c4e71883))))))) (q (q (q (q (q (q (w 0x21b213ec5f90caa 0x2a92622c86109d2 0x2a9616182c707b2 0x782623c19f1845) (w 0x149e294852700aa 0x308a624c06f0129 0x31360bc8c4b8372 0x24c2627c5b30b99)) (q (w 0xe1c40c493192c6 0x2143714c518e82 0x9341344c538aba 0xaa44b84c558b4e) (w 0x14a41a4854898af 0x2c0068b6e8693 0x316610782131782 0x2f04005800d0cc9))) (q (q (w 0x19d262dc213041e 0x2154003800b001a 0x224644884e498bb 0x20a262fc5350db5) (w 0xc8422e4c61968a 0x31962c1883698c7 0x4aa633c3210a31 0xc845624c69800a)) (q (w 0xe840ac4ac5828e 0x17b62f685ac98d7 0x2f9614b8be50535 0xa6a636c0090162) (w 0x31be0be895b0f56 0x2b52638c0ef04d1 0xee42bc4c73890e 0x2ac62388ab098eb)))) (q (q (q (w 0xab40b74c778232 0x21542c1885898f3 0x19d42c188f098f7 0x31ec003800b001a) (w 0x2c006816898fb 0x1ca263fc4bf000e 0x340b14c818466 0x163a642c00b1907)) (q (w 0x160c4354c8787b6 0x322e5528ad09913 0x18ca646c4710f15 0x14c0954c8f83d6) (w 0x2c52648cb51053a 0x13a42ce4c9387c6 0x24ae2ae892a992b 0x13664b284d906d5))) (q (q (w 0xdc264bc4550afd 0x156c2e64c99805a 0x45408985e89937 0x327e06a85e8993b) (w 0x125a650c4110ce5 0x32046374ca3872a 0x329e1968530994b 0x14b2654c233052d)) (q (w 0x3204134452f8a5e 0x32b6014819d1957 0x3da35dc6bb135d 0x106c5a24caf87fa) (w 0x94011826a9963 0xc5418985ac804b 0x10d422380f68627 0x32ce119858e862b))))) (q (q (q (q (w 0x32a265ac1a10419 0x2c41344ca98252 0x14c265bc239052e 0x7dc2944cb98aae) (w 0x3c41344cbb8692 0x32fe0d18266997b 0x9a4135819f1901 0x173c39089709983)) (q (w 0x25c628285ec8e43 0xd9a280c5010bd9 0x1a2c1b043678b8e 0x1c33c4cc39186) (w 0x3316426800d0016 0x232a663c19904d5 0x332e0398cc98c42 0x3336006800702c9))) (q (q (w 0x3400580070f39 0x63c3ed4ccf903a 0x8d41334cd1903e 0x335627d8af699a7) (w 0x2bda66bc3211031 0x336e27d8cd98a9a 0x337607280d70ebd 0x337e3eb81c90fcd)) (q (w 0x1e92670c5d70e39 0x338e005800d000e 0x494672c1190eed 0x1d6406c87f299cf) (w 0x1d5c06c87dc99d3 0x23144654ceb99ba 0x2c0074ced83fe 0x338e41d8ce2801f)))) (q (q (q (w 0x1992491c92303fd 0x2124005800d000e 0x33c60c78b7099df 0x253a679c1570eb1) (w 0x33de0388cf5831e 0x72467cc0710e91 0x33f61fe8a5699f7 0x33b267fc21f1489)) (q (w 0x340e0e48d0180e2 0x23325c1cb830c4d 0x1c44654d0580e2 0x230c684c5f31a0f) (w 0x34362a684dc9a17 0x343e5ec807f1131 0xd82688c5d10b89 0x3941304d1380fe))) (q (q (w 0x345e08b8b249a2b 0x206268cc1bf03f9 0x253a68dc48b00fe 0x17444224d1d80fe) (w 0x266c4a74d1f9082 0x99c0c287c71a43 0x348e1268269019e 0x5325a0c07f1681)) (q (w 0x12ac66a4d2580fe 0x8ac0c7857b107a 0xdb42e888411a3a 0x1f7c2c081790b96) (w 0x349430c89811a46 0x120266ac7c7108a 0x25340a48d278d4e 0x25aa694c1510efe)))))) (q (q (q (q (q (w 0x25ae2e48111024a 0x20a2694c3b91a51 0x2a9c072814b1a36 0x9344b588c30be6) (w 0x346e69187df0f8e 0x187450388f70f99 0x1fc66a814d0fea 0x335668d87c70b92)) (q (w 0xdb427d8a3b18c1 0x186c0c788fb107a 0x25ac4148a471a42 0x93466a88190916) (w 0x346c68f8d230fbe 0x2e543fa496b8f8e 0x7fc0c381bf0532 0x2d5c30e88f70402))) (q (q (w 0x3843b081510efe 0x1c44b580d701ba 0x17243d188391012 0x1f7c3e3824d047e) (w 0x179a3e3c7411a46 0xee45bd496b80ee 0x2dee2c08af89477 0x16925cac5c1092a)) (q (w 0x1eda2d2c4c50982 0x52a630c5d1070e 0x22b42ce4cd580e2 0x346e239866e915b) (w 0x290a690c5830b7d 0x11cc3394d238b06 0x108c50f4d2b88ee 0x346e23b8d1a943f)))) (q (q (q (w 0xbba690c5351a41 0x13cc33942ef834a 0x34be11b829a9a5b 0x2b72698c01b0329) (w 0x17aa699c4dd037a 0x237269ac27504e2 0x1b5c28a4d37824e 0x34ee23284969a73)) (q (w 0x290a621cc4306bd 0x285c46e4d3d98ca 0x34fe09085dc942f 0x16a26a0c4fb0b4d) (w 0x66c6034d43888e 0x150e30285428337 0x3442302c0cf12ad 0x14b2603c5351a72))) (q (q (w 0x28b26a2c5450652 0x35261158d47824a 0x1c726a5c45f0951 0x6141314d4d870a) (w 0x15462a885cc9a9f 0x17446a8c2171065 0x2a9a6aacd471aa7 0x1df40a88ceb1aa6)) (q (w 0x8ac0928d550552 0x53a6a9c7f30fba 0x34ea146c28d11da 0x1c7269dc5d1072a) (w 0x20a41ca8d5588f6 0x3842ee4d578ba2 0x5418186689ab3 0xd0401d83d30132))))) (q (q (q (q (w 0x52424a84970b82 0x1c440a0813f0296 0x195c30a85f311be 0x45c23d828b0cb6) (w 0x2b8a01dc5d30552 0x2662e9812508ca 0x12a21a0c6a70749 0x119c3744615825e)) (q (w 0xf3e1e7858a8caf 0x159a2c5c5f310fd 0x8ac516465b872a 0x35762ea8c949ab7) (w 0x357e24a87150d7d 0x20da6b0c3950e39 0x3840a64d539aa6 0x134417f84f89ac7))) (q (q (w 0x9640a644f9899a 0x9d40c3825c9acb 0x80c0a282629acf 0x34fe08e8d3e9ad3) (w 0xa9c0c681870bca 0x28bc14482211ad2 0x189c2fa8651121a 0x35262e98d488443)) (q (w 0x52c6b5c0710e7d 0x8846a482871adb 0x174c11588c30be6 0x1e7c41588071052) (w 0x20dc6a987c50fba 0x3746ac42878fe6 0x6340c382289a93 0x1df2114c1c1038e)))) (q (q (q (w 0xa2c1548d5982aa 0x4940a5861911d6 0x1f746b5822b106e 0x354c3f982870f8a) (w 0x354e23285c0850f 0x189a4cec1c91339 0x27643f94a399472 0x15ec1e7857e93b3)) (q (w 0x18a437f8183079f 0x15ea6b7c5e50bd6 0x1b0c0b781830b0e 0x161e03d896a8307) (w 0x14b2361c15719d5 0x1b424b5c1f303ee 0x12b46034d719a36 0x2fc41268bf29ae7))) (q (q (w 0x35de464828a9aeb 0x2a9a6bcc4ad0afd 0x1c5431348c99192 0x35ee0c28c228e2b) (w 0x35f651286d50a31 0x6646114d7f895a 0x360e03f88ca9b03 0x16b26c2c0330129)) (q (w 0x9aa6c3c4fb1676 0x35ec1004d89819e 0x23264648d469af7 0x80c0a681851b11) (w 0x72432c88cc9a8f 0x11944f28d068cb3 0x85c5224d898ba6 0x160c3c64d8b89f6)))))))) (q (q (q (q (q (q (q (w 0x363e1dc89829b1b 0x12526c8c46510d9 0xee42be4d9388ca 0x365e44c84989b2b) (w 0x255a33ec0450cf9 0x23141014d9980d2 0x1c44a748c5829a 0x186448a8b949b37)) (q (w 0xfca5cac8770d66 0x18626cec2b50572 0x18845234937926e 0x36862068b449b3f) (w 0x6646ba82111901 0x33c069826b16da 0x25740a5814900e2 0x20c5094da38222))) (q (q (w 0x46449b89749b4b 0x36a64b1871c9b4f 0x1aa42d486f3165d 0xee450c8459081a) (w 0x1cc4ab4dab8232 0x36be1dc84809b5b 0x25d46d8c619125e 0x36d6042820c9b67)) (q (w 0x21126dbc07112ad 0x1cba6dcc77f1b66 0x1ef40a54dbb8232 0x7cc14e8111148e) (w 0x16a412681bd0e52 0x27d42f9840d0b5a 0x258c4ae85c91186 0x93410987289b7b)))) (q (q (q (w 0x25744fa840d0b52 0x177405383ee9b7f 0xa042d48653081a 0x5c62c823f049a) (w 0x1a401e815b0362 0x291c131825f1b3a 0x164410f80e50ac6 0x11ec6df428192ba)) (q (w 0x194414087750fda 0x230c31385f30d3e 0x54407e8dbd041e 0x1e344b18da68503) (w 0xa04329c5d30fda 0x36bc3c5428182a2 0x24bc3598495082a 0x1cba6d3c61910ee))) (q (q (w 0x25d42b18dbd80e2 0x10544fa4dbf8c42 0x12526e0c9750f16 0x1acc4368dc3882a) (w 0xdb46e088771b4e 0x1f3a6d3c15112c6 0x24443ba87cf8232 0x5441f389631b4e)) (q (w 0x34a140c28106da 0x1ef45614da79b7e 0x291a6d3cda70eea 0x220e2e486211106) (w 0x1f9c6dfc3950f6d 0xa6410b81db0fd2 0x172444187ed0e6e 0x194c0a882811b4e))))) (q (q (q (q (w 0xe0c3a5428182a2 0x3202329cbd10e7a 0x16b4441c2190a0a 0x37066d587889b4f) (w 0x37026e2cdab0e5d 0x125469d840d1b4e 0x369e10f85d312ba 0x139c44189971b81)) (q (w 0x87c2e9895d0b5a 0x37066d386b90be2 0x32046e3c1f30539 0xf2413585a70376) (w 0x22dc6d18dc10216 0x8cc6e28da70d7e 0x25740a885c9043e 0xeb40054da38ba6))) (q (q (w 0x16a40dd81631b4f 0x247c08580eb0b5a 0x257c2e4826904ce 0x2bd42be4dc192ba) (w 0x1aa443586f31106 0x4646d584590bb2 0x87c6d1878d0772 0x25740a889631b82)) (q (w 0x17246e342818502 0x540358a8c8d53 0x1abc45b814b0292 0x19cc08c83b90902) (w 0x204c42987b50f16 0xe2c1c88415081e 0x34a546c497092a 0x2bd6034807118b2)))) (q (q (q (w 0x1f3a546c8a11519 0x368e3a6872f082a 0x2a361b68963151a 0x10543c689630f9d) (w 0x1f3e1b68a8d10da 0x21a2140c1510502 0x125c24a8395082a 0xa046dc87de951b)) (q (w 0x2bd45614dab82a2 0x320257ac2331076 0x174442082190436 0x2bd6422883b15ea) (w 0x2d5c1dc862d0c31 0x37162e489209b73 0x257c13480eb0f4a 0x1dfc3a08dab15ea))) (q (q (w 0x2092140c1510502 0xf8c659495f9766 0xf7418b844a95eb 0x2aa26d5c5a90b4e) (w 0xf7c6594aa988ca 0x371e27d8d410b5a 0x3652666c00b1999 0x2d126caca251302)) (q (w 0x27926e4c61b11f6 0x11626e5c97508ce 0x4aa1f5c6ad07d6 0x1d2a6e6c00d0016) (w 0x37140b24dcf80e2 0x329a6e8ca7b0532 0x63c4854ca783be 0x1dc6a4882c9ba7)))))) (q (q (q (q (q (w 0x116c5ab83cb066e 0x24bc18188b708b2 0x289438e862713ea 0x375608c8467154e) (w 0xf2c19b807b1859 0x116422d8b57077a 0x27d44978303116e 0x119c512871d0c4e)) (q (w 0x375e3be8c2d8232 0x1e2a296c32d0a59 0x204c42987b5185a 0x203c3d68c2c9bb3) (w 0x14b26edc7871096 0x14b62e585c903be 0x27d446183eb154d 0x1a7c22883ee87d7))) (q (q (w 0x377646189f5154e 0x172414c8dc503c9 0x37860b182669bbf 0x2eca6f1c0070016) (w 0x17245834de5819e 0x206c6ea877a9bcf 0x37a63ed88050f36 0x37ae1c18b4317b1)) (q (w 0x21aa6f6c17d0475 0x11943a74def88ca 0x37ce45b814a9be3 0x2afa6fac04b0255) (w 0x35941004abf8b92 0x2e417a84069acb 0x3a6095800501d2 0x20443d8884f1ba9)))) (q (q (q (w 0xa7a203c7890fd2 0x37de2e48ccd1b9a 0x19ca6fcc94d0c3d 0x9aa23ac47908ea) (w 0x22dc5ab447996c2 0x1ee4616878c96c3 0xfaa6fdc81510ae 0x37543bb4dfd824a)) (q (w 0x1f5c3cb87ef0fee 0x380608b8aa69bff 0x255c31380cf08f1 0x1ddc08c83ea88f3) (w 0x380e6f88dfc87d7 0x11e2702c1c9145d 0x1c423c4e07975a 0x382e48a84a49c13))) (q (q (w 0x383625e84b90b35 0x29ec0858b390b59 0x149a707c26904ce 0x18846c14e118966) (w 0x38561ba835c9c27 0x16a270bc11f0cd1 0xcdc22d4abf957e 0x118c512871d125e)) (q (w 0x386e0ea829c9c33 0x201c415879f1bad 0x38766408a449baf 0x31a269bc1291a6d) (w 0x1ca46fb4c698006 0x386e2e48e1a9bef 0x3e003800d001d 0x4c270fc1bd0bd9))))) (q (q (q (q (w 0x1fb2098c003000a 0x4943eb4e218d2a 0x389622482cc9c47 0x37826f1c7291bc5) (w 0x26244324e2782ce 0x38a619b867c9313 0x80a715c9090405 0x3742716c15d02b6)) (q (w 0x18fc1314dd18b92 0x2e5e5cb82008c7f 0x1162717ca571569 0xcba556c45b155a) (w 0x208a197c5cb0b92 0x319a718c8210a6a 0x160451d4e338392 0x1c00686709c6b))) (q (q (w 0x38d42d44e378016 0x213c40888f29c6b 0x119443348f38f62 0x38d62218e349c73) (w 0x38be27d85cb1c5d 0x2c2271dca110565 0x87c1314e3d8b06 0x6145e64e3f8532)) (q (w 0x38bc21e8ab49c83 0x296e0e48a5a9c5f 0x1172721c4670749 0x296a192c123064a) (w 0x7cc6664e458456 0x39260c78c0e9c8f 0x146436c85f514b5 0x33c442d46d98642)))) (q (q (q (w 0x146252dc7fd0fce 0x74278832112f6 0x88c3f887f71002 0x98426682b5045a) (w 0x63c454825d16e2 0x1b5439186c70bde 0x1f6a278c4ad144a 0x12b427887d71c66)) (q (w 0x1f92278ca250daa 0x296c27887fb1c8a 0x289447587230bde 0x12b403f882089e3) (w 0x236427384cd1ba6 0x63c39186c7091a 0x33c62568c6694b7 0x1f5c3ed87e70392))) (q (q (w 0x289436a8a5b1c67 0xaa40a8878494b7 0x216c430822b133a 0x1e1a4cec7fb0fca) (w 0x1c442528e4582a2 0x289449788eb1136 0x1462725c7fd10ce 0x7241158a2f192e)) (q (w 0x289436a87230de6 0x14645ac857a992f 0x9c42ca8465155a 0x200440182db0642) (w 0x1bcc64b87f10f2e 0xad451286d5125e 0x6dc25c88a905fe 0x1c8c36384ad099a))))))) (q (q (q (q (q (q (w 0x1b547198e4b031e 0x267452d84f1144a 0x5f41268dde89e3 0x16562d685a70792) (w 0x1b1c0c78c0f1bb5 0x2a4c3ba499d8e46 0x296e3ed87e70fda 0x2676512892f133a)) (q (w 0x2d664308a930f09 0x24bc4ce881f10b6 0x1654273899d944a 0x1e3264bc0d302a2) (w 0x17a4339853b1c86 0x29c1db815d0396 0x27e422d85190a26 0x1b5449782db0642))) (q (q (w 0x2f4c15a84ad144a 0x63c45481511bd2 0x12e40c788a905fe 0x87c48f8dde9c67) (w 0x1fac3f685830af6 0x325c2e484ad1c66 0x376c39186f3133a 0x13c606984f102a2)) (q (w 0x376c2788b59103d 0x34c0a88a25125e 0x2a4c0a8877e89e3 0x20fc4228a25125e) (w 0x1b62278c4f11032 0x1b6611581c9095a 0x390a4cec7ed1006 0x139c26686cb0d5a)))) (q (q (q (w 0x26740a885950f1a 0x209c433818f095a 0xdb42e987ed10c2 0x4444c8857a933b) (w 0x144c60081bf0b6a 0x172419084710a32 0x1b1435686d51302 0x1dfc27384cd0d96)) (q (w 0x1b643fa81510b2a 0x20f4422818f095a 0x267440c883f0fbe 0x13c606984f106da) (w 0x30ba2cac1170295 0x376c190835d1c86 0x28942e2892f11c2 0x37a40698151175a))) (q (q (w 0x1aba2dac15101a6 0x1fc5ab46c596c2 0x22dc0a8877f0d97 0x34c2da88190c4e) (w 0xdb4717886a8b6b 0x210236cc5d30bb2 0x21141b685d11c5e 0x13c436c85b49323)) (q (w 0xc8422746d9895e 0x16d436c8990889f 0x2002278c4af09e2 0x16d63fd87ff192a) (w 0x1b6623388e516ad 0x26462ec85d310d5 0x26763ff81c910c5 0x2a225acc8cb1005))))) (q (q (q (q (w 0xb1416484c1074e 0x377e0068de2992f 0x8726f1c47901a5 0x38be0bc8de982fa) (w 0x378a64bc5cb192d 0x38ce0698de3975a 0x233408b821f1361 0x200c3c68e0f0392)) (q (w 0x38cc2e9836d10ce 0x13c40698151175a 0x383e03f87f09363 0x26c427889911bc5) (w 0x31bc6ef49b181a6 0x325c10c821b1902 0x26c64d884f10b92 0x54432989911b51))) (q (q (w 0x23dc46649b19362 0x10643bf4c978c3a 0x1d464b8da982a2 0x32946714de38e82) (w 0x378c3fa82190436 0x20fc41d80d30b92 0x1dfc2278740994b 0x20fc652884102a2)) (q (w 0x13c627889b11032 0x1c743138b61185d 0x2d5c61749b1975a 0x258c4d84b61892e) (w 0x17f2652c15101a6 0x6cc1808035047e 0x8043dd81ed0026 0x864049809503fe)))) (q (q (q (w 0x187430188f70436 0x1e3408b814b14fa 0x215c413874f184e 0x32942e988030f72) (w 0x34c5d6815101fa 0x17cc4658bda8bfb 0x1dda652c8c30e3a 0x32926f1c8cb16ae)) (q (w 0x194c0698bad02a2 0xa2c15085f89c67 0xc0401a82290bf6 0x7fc0f680130366) (w 0x23dc04980950402 0x186430e88eb0c06 0x1d2c5db8a7d0296 0x1ec442788110f12))) (q (q (w 0x17643ff88230fd2 0x2eb40a880fd1c66 0xd62fe865301a6 0x6ce3298bad1949) (w 0x1f7c42282a9124d 0x1864475877f0fea 0x1dfc3a08da9022e 0x54401a88190fea)) (q (w 0x140c074829a806b 0x10f412683ad09f6 0x12346fb891711b2 0x8644ae81510b92) (w 0x29ac6fb40e98436 0x7b663f85cb0b92 0x2eb44b189b11bf1 0xd40a880e906da)))))) (q (q (q (q (q (w 0x29ac66640e981a6 0x31fc2e585c9065e 0x75c648896a8453 0x17240a8821d0603) (w 0x3a401a84f10b96 0x243445b88bc865f 0x194c4b184970d7e 0xeb64ac8bad0b92)) (q (w 0x17c427188791761 0x2d5c53e861d059e 0x1dfc3a0894d18a2 0x25641d688191082) (w 0x5442e5848d11b2 0x355c39f43ad975a 0x138e419877d106e 0xcbc0de81b90759))) (q (q (w 0xd6069803501d2 0x237c5ac85d316c1 0x8045d686430be6 0xaa44f840e9975a) (w 0x1fd44a688450efe 0x6145d6896301d2 0x3bc638826b043e 0xd40a880d3091a)) (q (w 0x8cc18081ec81d3 0x172c2e4848d18e2 0xd427880e902a2 0x7b60dc826a81d3) (w 0xd4074848d01de 0xe547018738806b 0x37f46ff40e98e3a 0x200c681874e8603)))) (q (q (q (w 0x258c18085d310ce 0xcbe245828702a2 0x1dfc154899b0519 0x724072812502a2) (w 0x20fc3ef87f5108a 0x122c14380d3065e 0x3a4203428d806a 0x6fc6a28e3481d3)) (q (w 0x25d468086191302 0x21643f6878d0e9e 0xc042e9836d1006 0x122c14385cb0b92) (w 0xd414680d312c6 0x34a4422428d82a2 0xa1c14687df01ca 0x3a2146c0350916))) (q (q (w 0x258c24582871322 0x17441548d5a81d3 0x2104422894d0efe 0x54407487df0fea) (w 0x3a60698035051a 0x201c41585d31ba9 0x1df441b87dd0f3e 0x34c07485cb0502)) (q (w 0xa360a880350916 0x1df439f80711585 0xe5403886d88603 0xa0439f877d1066) (w 0x20a2197c9910b96 0x172c074828d0502 0xfaa074c0350916 0x341c39742819bfa))))) (q (q (q (q (w 0xa042f98bdb08ce 0x44455d428d9186 0xfae49b8b56875b 0x16b2203ce090e81) (w 0xaa45ca44f1837a 0x20dc39f87f31a0e 0x17ee24582810efa 0x17ec10c8c811b81)) (q (w 0xfaa2fdc15112ba 0x1f3c6eb43eb8232 0x3a40a889630bf6 0xa02074c0350916) (w 0x5444b18dd702a2 0x3a419780350916 0x3a601a848b02a2 0x1f3c140c1791c3d))) (q (q (w 0x122c07481511bae 0xfac3c640e9806a 0x1d3c038815112c6 0x122c07485d3106e) (w 0x24bc70540e9806a 0x2d5c197c61911d6 0x36c40a543eb80e2 0x1dfc3a08071129a)) (q (w 0x3a4414884502a2 0xd601a848b01a6 0x3a620b80d91bb9 0x122c0748db70e7d) (w 0x364704873e8bf7 0x1cb22fdc48b0bf6 0xd42fd85fd9c12 0x2d2a2fdc48f03f2)))) (q (q (q (w 0x214471b46d980e2 0x1d7421388248f9f 0x13d40ad8196917b 0x20020cbc5690402) (w 0x109c3964937824a 0x125c45e83850e9a 0x17ec703496b892a 0x26c61678be08bf7)) (q (w 0x1fc2007c745001d 0x122c3d049f18916 0x27c43f94a6b999e 0x2d86038873893e3) (w 0x2e563b7842710d9 0x5325f0c47b0f15 0x3646584ca580e2 0x12542328c269a07))) (q (q (w 0x11ec3c44d298932 0x27746f74d4590d6 0x2e526abc4951be2 0x20da4b5c96b08ca) (w 0x21b26d8c76f082e 0x25ac6944be197c2 0x34a606c8ca492d7 0x52c4f380710e59)) (q (w 0x355e4508d569b83 0x6ec2f64dd5982a 0x37be6608d749bbb 0x1b2e3c686cb104d) (w 0x1dbc41b8a9d0f19 0x22f41c1887c953b 0x37e62478495092e 0x170a6ffce31104d)))))))))) (q (q (q (q (q (w 0x17022e1c8271c62 0x380e41b883518ca 0x382e0a586a71801 0x1ca26afc4651abd) (w 0x15842cd4e3396fe 0x158639188851452 0x28526afcd5f0fe1 0x99c4c5844b05ce)) (q (w 0x17b42d6824d0b1a 0xb9e2a78d4109f6 0x12641828d7109ed 0x1834359859b13fa) (w 0x53430d8877110a 0x194c6cb49fd80e2 0x25741734d71975a 0x365e2a98ad485cf))) (q (q (w 0x26b271ac2190f41 0x38de135840b005a 0x230603883951181 0x50a721c4651a1d) (w 0x39360ac8e4b83ea 0x25aa727c31913dd 0x357a44ccbad1132 0x253a6afc827117a)) (q (w 0x24944b54e51975a 0x4944014e53975a 0x395e56b84089cab 0x52403881250e71) (w 0x3cc0b44e59829a 0x390c3384e5b81e2 0x16b272ec8f10f3a 0x397e27d8b2115fa)))) (q (q (q (w 0x13ec1b383fd0b59 0x11ec08b8b5e9cc3 0x1fcc6c4873e96bf 0x188472c4e63906e) (w 0x399e5d988169ccb 0x1cfc63289fd13e9 0x201c4158835182a 0x27f607e848f106e)) (q (w 0xbac59385711285 0x3a42fd81f913fa 0x131c01484af019e 0x27f2734c54d0abe) (w 0x27f625784c716ea 0x3992735c5b31375 0x13ec2f64e65819e 0x28543738e369cdb))) (q (q (w 0x15c4206802d1cc6 0x31542d48d4116ee 0x864394824d046a 0x9ac4ae81f90a96) (w 0xf8c2c746e784d2 0x2ec725840b1b56 0x8f426b80b7015a 0x37a40ac85ed1c66)) (q (w 0x9a44ae8d750b22 0x7e43738dab84d6 0x31542f646e7891e 0x39c65d6890a9cdf) (w 0xb42b8856d142a 0x6142fd81f91672 0x35d426a8c4e9673 0x9ac3738e6f1672))))) (q (q (q (q (w 0x1b9e2fd895d04d2 0x398a59cc0fd1ca5 0x2742731c48f182a 0x8d47318a0f05d6) (w 0x2ec5074e7384d2 0x9a4739823d1c6a 0x6044de898a9ce7 0xb411e8a151cc6)) (q (w 0x2ce473981ab000a 0x3f407486e703f2 0x3994135818504d2 0x2ce24dec5fb0a96) (w 0x61407e80e90dce 0x39aa59cce6504d6 0x26f64de8b390bf6 0x285420483d71315))) (q (q (w 0x131c50782eb170a 0x27464e889b49cc7 0xe5403888cb0ffd 0x228424a84991be2) (w 0x39941354e6b8c42 0x20dc60a86949ce7 0x6147294e75891e 0x3a473286e71ca7)) (q (w 0x222c47a4e7781fa 0x102456b83d70a42 0x39dc50782eb170a 0x131c2a985cd1cea) (w 0x399437385fb091e 0x39cc4de80fd01d2 0x20cc69e882e9117 0xb44e88835182a)))) (q (q (w 0x39cc44581ab000a 0x1b9c2fd848f03f2 0x26f407e80e91cca 0x20cc460873e9117) (w 0x274641b87f31062 0x15641758b851cad 0x12bc2fd84c71672 0x1b9c4de888b13a2)) (q (w 0x222e07e80e91cca 0x9a41358de91869 0x219446088689673 0x34f6400886d0e9a) (w 0x7e44de8e651671 0x22543c2488b9116 0x72443349bd9b1a 0xb399006))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,98967590600720),(16,127242025229758921382625287),(18,12282093703),(26,123160269013145),(29,309515236545801054768156917789),(38,71939277558301698439864459),(69,13825851535),(70,117659959230615),(76,563003285104451606),(85,127242468005662085500534803),(100,7969952806079227412616),(105,1425454),(116,70375254450201),(124,136903627759817),(125,14020088512500718198876),(150,12483526811),(151,1026944424327389391),(152,12483518599),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,67133518578305132504567109716080394274),(196,2089335797133173826439968242941962),(202,10847144907794660253702),(203,275397879770156433177810635598755673327022054937018374),(205,9187550532427431927977),(212,69823804979453883109982342),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(217,594278926303777264854887047215),(218,7302553858654636807934968194465862),(231,10994520702001000833034),(232,10994736874783114616842),(240,837765199746654346),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(246,12282306710),(272,21270183481367067735327128900281384994),(276,71032620078056829302931594),(280,11289668611578937106450),(285,100067639189650),(286,102266662445202),(310,1040432131183337622),(318,247605237042488134778759692312),(320,2039977),(322,12282282035),(323,117660227911766),(326,67706708789846570860994607),(337,2271877492634163252127011237855298),(350,13208332681419164295238),(351,14794739153262386675778),(357,1121522216330772632),(362,38690238458675448379015228),(366,14757656497436332810258),(367,12027664488512367419398),(368,12027736546106405347334),(369,12027736550504451858438),(371,41377110001515992783765525134998618264),(372,9187519002281500024982),(375,8781690634858376061063),(384,963856090754891823),(390,589328980125787104889837568134),(393,16711819465),(394,9187491977930661314694),(397,247613398214211335395356065798),(402,190222692925451),(403,12175328513094859710474),(407,1292603470188601373),(416,1292591923102081053),(420,75566719235055623102365866),(433,68917073721254765286482070),(435,9261387053816065310918),(437,936862535504150670),(438,16644833409),(463,1121528814205788361),(465,1085492869623087313),(466,1558304301116940317),(469,131956429430990),(470,10403111040),(473,247614305056154502556540813318),(481,14564352151),(484,16443449524),(487,112443752373287389384572978),(490,124523639479311455545344020),(501,4722929465261813899281),(506,71939498959767378251604110),(507,71939498950755776856178823),(515,1008906930435653679),(524,1288072928096919569),(540,8523422700980246069390),(544,2535581007851665260734022372622370),(545,1121521666105114777),(548,136905372664009),(550,13208413748962376736809),(551,508965587066789905),(570,123314123386407213708361757),(572,100613904261134),(576,190223900885021),(578,14832705692),(594,114860719424489438734409757),(599,1917155),(600,16175194339),(601,1884387),(602,136355079839911),(620,4868365158278864008908126553432206),(623,8781695141208057757735),(624,127558852591782),(625,1080987070233804886),(632,16711876777),(635,13282160193960348811304),(636,891425031574052344718489354278),(638,1085496168560664777),(640,136904701280425),(643,1080992019110232232),(644,252231819058159630),(645,1117024664621220008),(647,4612167947020172214286),(659,619041959436878880846095171756),(662,8707921671312779993227),(663,1126029664986939562),(673,2271899778577775211286597128749090),(675,130307833176236),(676,131957301805228),(680,137455128527023),(688,316950433453554853058953543761),(689,157236001693710),(693,14161469587),(699,13208332673172088709158),(707,14942159963120948363279),(709,28790186006),(711,16443408564),(713,819750800968704143),(714,157234122432526),(719,38690090862204860565749816),(722,16711983320),(725,136904768684149),(727,125909182128248),(730,7626800101776549144912080545464376),(737,940906974040069925068044091452),(738,3473536),(749,14905550244087023403104),(750,14351864145614343323654),(751,37783212016548400826384464),(752,14499438098204019736582),(753,14647012050793696149510),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,16712007860),(759,3449143),(760,3481969),(761,3514655),(762,3547451),(763,16711917781),(764,14499591230488700059682),(765,1004403330808291375),(766,824242303282831384),(769,3481873),(770,10134487054),(774,3449113),(775,3514649),(776,3547417),(777,3416349),(778,68917073752787110309036239),(779,3121439),(783,8590147598),(784,2351232),(785,14794739135668052885538),(786,14499591248083033849922),(787,3539072),(788,3187043),(789,3187015),(790,229255959691314),(791,3186983),(793,2028384577127457100133599765872650),(796,2711851),(797,3383599),(799,16624574905800796888285198),(800,20334166030),(802,38689795660247136815333390),(803,3186995),(804,8523373161384344993938),(805,131951596937240),(808,3547447),(809,131955220553809),(811,1558298802887548957),(812,3947873480190233624590),(813,13577380161132188934161),(814,13872496542762679066649),(817,3350845),(818,1035908187906162790),(819,14647165200672710262850),(820,2028448957264014187361744988487686),(821,3318087),(822,3318097),(823,14942313105852063088706),(824,1080944184179867760),(825,15052993570294320398402),(826,1116972981198831736),(828,1053922586415644778),(830,262473514573395310948597170203),(832,132503366434870),(833,3383631),(834,2068998919981883390543564107759622),(835,2810191),(836,576527280542384216),(837,3514703),(841,9187505493132019638479),(842,8389402712),(843,3383639),(844,2842967),(845,4722803382616941322262),(846,563008782595235854),(847,3514711),(850,3383643),(851,2842911),(852,122608097271962),(853,7342218517587398574094),(854,3514715),(856,8389402704),(861,1589839395522699344),(862,8302034751047790600395),(864,8781650092566124257351),(865,123709420912663),(866,23287013390),(867,3449191),(868,2941056),(869,1288142753595621423),(874,3416427),(875,3481963),(876,396364599118733329),(877,508966138031046673),(878,34714588992009229101001902299807328680456275689538),(879,4722758341122505392198),(881,71939277558301695017074823),(883,41375994350128620626188652705445756975),(884,1558296054108479517),(887,8781650092015765012561),(888,3039591),(889,3449203),(896,1040450275608486035),(898,8670987641421523443850),(899,4722929499349358960669),(900,5030634340744270197681624243069128),(902,5030634340744270197681624243077320),(903,1414199006430904349),(905,576529479565672508),(906,8590417942),(907,137454725898447),(910,70375254491216),(911,24763654166),(912,68727597662268),(913,3440768),(914,616566986126441793166385987784),(915,576517383058546767),(916,1026919683100868776),(917,157236001726489),(921,2454431560583041301546289728946210),(967,481935742965358609),(968,783706608773414958),(970,819735405792378934),(972,837749804301860922),(974,927821796849270862),(976,963869287847886934),(978,1008886590141939808),(981,1053937981860438171),(983,9224214307852099141770),(985,70374918905882),(987,576529479364337744),(989,98967590600828),(990,100067235512335),(991,1914157943327957072),(993,116009685147786),(995,9039913525041905909856),(996,1126002722925133963),(998,166037731794958),(999,1080962878159519856),(1046,14315123807345938333762),(1079,196819561537603),(1080,196819561537571),(1081,1026940026280878283),(1082,8781650092016033931406),(1083,3383583),(1084,9150621011627119288416),(1085,9150621011629736509529),(1086,9150666047626010296409),(1087,19193618454),(1088,95668988403846),(1089,75264524651118264183087283),(1090,3449209),(1091,3088753),(1092,123157785346075),(1093,56221802877086346972094489),(1094,1026940026482163865),(1095,48384350273550),(1096,71939609680763667063554182),(1097,38690090862204860297248824),(1098,13872496542763753201752),(1099,23689641998),(1100,74961001559282895781486614),(1101,3383424),(1102,999917328065019987),(1103,576527280542253112),(1104,2891904),(1105,70375254458448),(1106,1080990361252012113),(1107,3481959),(1108,576519583088295974),(1109,126450682683407),(1110,576527280542384184),(1111,614090803816416130059610947782),(1112,8781623074816718921863),(1113,589328375662890811123247399054),(1114,3022976),(1115,3547423),(1116,1058448728514674830),(1117,1360143716006092842),(1118,9150512885652569923662),(1119,100617059246215),(1120,37783101309056310470631441),(1121,3506304),(1122,211692274780913678),(1123,157236001726519),(1124,824229104579993626),(1125,19193618446),(1126,1360145915297783822),(1127,9224430485583491883162),(1128,20334198798),(1129,157233853964302),(1130,8892402629997261234383),(1131,4726370957172189611122971573862534),(1132,136904768675993),(1133,188022327394326),(1134,963850593868234838),(1135,3514721),(1136,3481935),(1137,2744448),(1138,1292603468309823568),(1139,38689205310393581171818510),(1140,194069976989770),(1141,3416379),(1142,2580767),(1143,70374582886425),(1144,80273610948732),(1145,594245071879327059109264850984),(1146,1040449725382910154),(1147,3481903),(1148,2810167),(1149,3449175),(1150,2810143),(1151,396364600662245398),(1152,252231819058167830),(1153,3122240455364105195389349438561857214248787978),(1154,1292565532339650582),(1155,999917878961684563),(1156,2482304),(1157,70371898605582),(1158,3547439),(1159,238047421841422),(1160,9150593984536427307062),(1161,316943783475977141976411267094),(1162,3416445),(1163,136905573982361),(1164,12080611374),(1165,1004405532986228875),(1166,137454927225047),(1167,137451504287917),(1168,137451504287883),(1169,194066956763150),(1170,194066956730382),(1171,1414163272303042586),(1172,137454725947614),(1173,137454054662319),(1174,2892111),(1175,3416411),(1176,8264843954948099588122),(1177,1121524408642306150),(1178,71939609662749818444439694),(1179,136351925075995),(1180,8322416686),(1181,2744607),(1182,1292577078822617102),(1183,1117024664621293736),(1184,136354475286641),(1185,71939277558301698171453574),(1186,396364600662237198),(1187,1044962120432017583),(1188,1040432130981970062),(1189,1053965465020031072),(1190,123155772080155),(1191,25841073569806),(1192,999917329071677587),(1193,134702658117778),(1194,1035930179346415643),(1195,8590114830),(1196,136355549806721),(1197,1126002723462226090),(1198,2040037),(1199,9150512872459973550102),(1200,594283158208390865837534789774),(1201,15033663581),(1202,131957301846188),(1203,131956429463761),(1204,94905289007684416478355482),(1205,12987624833859011477601),(1206,589330189051575192122328989834),(1207,3383667),(1208,136905372369065),(1209,137451504222259),(1210,157236001693725),(1211,14564352146),(1212,16616688715103144019930474951534026758),(1213,2170465435547780508135207559380998),(1214,13872528070708245995576),(1215,13208332681418425950255),(1216,3416435),(1217,1666400589724663858),(1218,71939720181062681064751242),(1219,1396148323836420118),(1220,9150639005139001606187),(1221,1085492868750647503),(1222,3121467),(1223,114852675792886373586575389),(1224,16107184225),(1225,75566645434563577821487243),(1226,9224444022773874122891),(1227,13577380161131920498705),(1228,1666385743700254775),(1229,123151745146895),(1230,8855491099955487432747),(1231,118761685901513),(1232,113257818792014),(1233,1085491220020134095),(1234,14020088508102268911676),(1235,1076474122610204806),(1236,508950193568432145),(1237,69521425950599287017750671),(1238,69521425950599287017750662),(1239,1657393389933256784),(1240,1058473471284396103),(1241,1040449725315760270),(1242,999917328870465671),(1243,614091106047893552814687387848),(1244,1026944424662982860),(1245,137455128527055),(1246,113647513248677118723424284),(1247,1121521666642092236),(1248,1026940026280837319),(1249,1026942225236975816),(1250,16711876713),(1251,14832787602),(1252,1058442130840731787),(1253,233649375363086),(1254,1085491219147604166),(1255,8781713157805590528187),(1256,72544183216976827901460527),(1257,1130521717258764434),(1258,8191322725120096723079),(1259,131404190269594),(1260,963872585308356635),(1261,977398780709625990),(1262,1585329197751664657),(1263,71939277553793147855814795),(1264,4722803380417380696086),(1265,100059182391311),(1266,1292603468309823576),(1267,157236001456153),(1268,874052771088428882229130289166),(1269,15235342503),(1270,100617461874835),(1271,50582501416982),(1272,1004404977257005114),(1273,68727597629496),(1274,70375254491224),(1275,70374918864922),(1276,576519582350196815),(1277,68725986967626),(1278,2765610947298892516064415311797627265447305238),(1279,9187491980683735875734),(1280,252231819058135054),(1281,13356005721448725102666),(1282,589330491504476600754578792618),(1283,1126034609567867050),(1284,13577312604388730871887),(1285,4722803380417313587217),(1286,157234122432534),(1287,1040449725517127830),(1288,1558314197057093658),(1289,932341341543014542),(1290,71939277558301698171453607),(1291,4827763195731746396989169853317206),(1292,4722803382616941281306),(1293,70374046162970),(1294,262466865186225991416331452422),(1295,12987084355170791448649),(1296,126455515504774),(1297,576509136654090262),(1298,3408000),(1299,355825057190330382),(1300,576529479565672540),(1301,576509136654090295),(1302,576493741612089370),(1303,576493191252230170),(1304,999917878962176135),(1305,8781650092016033906769),(1306,8781650092566125297799),(1307,1582191371073917348503010435743750),(1308,576490992228941846),(1309,1666395639640449079),(1310,69521425955105635693084872),(1311,589328980125787105439929417928),(1312,1121520017039089872),(1313,544999334170386520),(1314,1035928531555958952),(1315,157236001693722),(1316,71032878404550149388493005),(1317,2535600816102142132265419658395682),(1318,136903694917843),(1319,13208413754460270772294),(1320,203426094669906),(1321,810743601982406702),(1322,136904701575337),(1323,71939646596776410427867342),(1324,1121530463808970968),(1325,12766200854581727166518),(1326,972895731106103367),(1327,1080992019110232231),(1328,190221686227003),(1329,1116992771535577142),(1330,38689205310393584729014289),(1331,15089733922307694616582),(1332,614091105974102072920221810888),(1333,8228058599376661692494),(1334,157786093273114),(1335,188567989174286),(1336,247614002861602096447494873094),(1337,1040450275608510671),(1338,1121528814205984976),(1339,157235464585233),(1340,1823994135250690054),(1341,12282380423),(1342,360331405596770321),(1343,508960090381549647),(1344,137454457438415),(1345,137455128600798),(1346,71939720343210412343918790),(1347,8855364996965891448886),(1348,8892402628897749467340),(1349,1666400589724794962),(1350,871584749912737490003192111121),(1351,123623216985055448723996682),(1352,2842752),(1353,1558314197728223261),(1354,1053937981860438159),(1355,7627077366491404415415201427030088),(1356,360331405865205777),(1357,190225914150986),(1358,1288147151642361980),(1359,12215181455),(1360,1040449725315375251),(1361,1126029112009679002),(1362,72543851211628798608564430),(1363,8590147606),(1364,576529479565582396),(1365,12322888955985366491143),(1366,856684733725530249477381898246),(1367,129205167055002),(1368,4612231001813001912345),(1369,1666468765820928050),(1370,136905372786904),(1371,4722929496602325114972),(1372,70374582853646),(1373,10134487066),(1374,563012083009781840),(1375,9187482970184066965658),(1376,999917878962077719),(1377,8590172174),(1378,3947963563176487993358),(1379,13577925168706454691948),(1380,70374045990929),(1381,576529479901216860),(1382,1657391190909780009),(1383,114852675792886373922201692),(1384,999917878962192582),(1385,837768498281513018),(1386,130857656107195),(1387,614090803816416130059611087046),(1388,222108463186019),(1389,8892402628897749467339),(1390,74962256325246109491724454),(1391,29059375130),(1392,8523395679932774531207),(1393,4722803382616403951638),(1394,1071984270166999111),(1395,12618036865563303231567),(1396,129205167038618),(1397,1040453574210543817),(1398,999917878961135639),(1399,203423812575348),(1400,13652184952591946137682),(1401,137455128633566),(1402,1103503417291497651),(1403,71939646596776408078729384),(1404,16712106073),(1405,1121530456224571484),(1406,1121521666105204940),(1407,8523395679932774801543),(1408,72846451646456524242059469),(1409,136903694909620),(1410,576522881220673615),(1411,1126002723395109034),(1412,70376529608786),(1413,1612416766616059942),(1414,10402922518),(1415,441401147832811542),(1416,136905372663977),(1417,1121520016703463627),(1418,9187559539076260069576),(1419,190229135376410),(1420,1013428677844304070),(1421,71939277553795349765021835),(1422,13208990271837423026246),(1423,1540287703315832911),(1424,9187564043225576104141),(1425,3039360),(1426,157233853972505),(1427,1044962122311327951),(1428,8781650092015765012555),(1429,5071191731404532654955720512716942),(1430,1126002721515823251),(1431,203426093482034),(1432,69520872399639044158505094),(1433,190221686292539),(1434,136903694917813),(1435,262466865186225991416331493382),(1436,1053944575707963435),(1437,75264524660127665212891353),(1438,112443752373287389384835154),(1439,846849518089030855946956030024),(1440,1288072928097067030),(1441,1589841044790116432),(1442,188022394642454),(1443,188022394642502),(1444,8781695141208057569449),(1445,48384350298126),(1446,235851150450710),(1447,128106460790951),(1448,137451504222355),(1449,227055057428502),(1450,194069708595222),(1451,19193372686),(1452,157242646036494),(1453,1071985369678397606),(1454,589326561757607513619570966662),(1455,37783101309056310470631453),(1456,102258474082319),(1457,4280113056093288677446),(1458,134702389682322),(1459,8191327264457341853834),(1460,109416051325434550532440138),(1461,98416425255046),(1462,127005875363990),(1463,8781438389294415822982),(1464,1396148323836420134),(1465,963832449174519889),(1466,1040455773166624934),(1467,69520097640890996886749318),(1468,931005871208085898440947269720),(1469,16711065689),(1470,129207516127419),(1471,1876088),(1472,8781713157805858963626),(1473,70371898638374),(1474,125908511481958),(1475,124808462950539),(1476,29922832695026112912244742),(1477,1049460773398061206),(1478,69520097640890996886749327),(1479,1071983720074961031),(1480,8781713157805590528043),(1481,136904768651444),(1482,1116976278793887833),(1483,1360187696202768398),(1484,8486511180284925698087),(1485,8892384607900492439694),(1486,9187564047074940698790),(1487,166037463359530),(1488,128657693171850),(1489,1711436585998188573),(1490,1035947225669755014),(1491,1666395640982986802),(1492,1130531065322496166),(1493,508950193299996689),(1494,13824811023),(1495,12322888959833724805134),(1496,13577380161131920351249),(1497,70374046162966),(1498,927843788289327131),(1499,1080966175620202523),(1500,12987084357369814777885),(1501,131951865233435),(1502,12322934001327489499150),(1503,163425616307353245215308726278),(1504,125356406595719),(1505,1026919683100893330),(1506,1002761658176755697778466242579),(1507,4722911471757045719066),(1508,6899902037667010003090),(1509,842269349062525062),(1510,1071983720075149383),(1511,569519521387313862849040892038),(1512,1080977166776803345),(1513,10469777501),(1514,136123913954110099019494177768791812939782),(1515,134704335896755),(1516,1585329197751697487),(1517,1008908581582118970),(1518,1504261104783188038),(1519,1504261104783187982),(1520,1116978477548707933),(1521,8121131024),(1522,6899884019970099855498),(1523,6899902037667010003095),(1524,1035927977034801206),(1525,8412557566959477219471),(1526,75566645434563579969233071),(1527,67103352950441142543122578),(1528,1121530463741853863),(1529,9187559539077065113767),(1530,1657393389933265000),(1531,1121518367436062921),(1532,13577380165530571079783),(1533,576519581544865806),(1534,231453774987314),(1535,72846193360510996046348500),(1536,1558304301116940314),(1537,569519521424225368697598492872),(1538,13355929156955920621615),(1539,563012083009732650),(1540,70376328364136),(1541,1008923974476701785),(1542,1117015863091470423),(1543,1612347497450889254),(1544,71939720343209862184943754),(1545,190221350682650),(1546,1117015867252736089),(1547,128651182596171),(1548,7896134288640320413774),(1549,134702456807590),(1550,75263823598275122662138006),(1551,8634085116382599127127),(1552,16443400338),(1553,102266863780006),(1554,1085491219280551951),(1555,113258019954769),(1556,1044958273214808153),(1557,927841582420713487),(1558,38689316013368326393970717),(1559,927827291655512092),(1560,13208337187767973437478),(1561,1126030764498788558),(1562,69520097627382948394500263),(1563,1035941172315086919),(1564,9187577558970112794791),(1565,4827783005190447963240506927964294),(1566,9187577558970112794774),(1567,16846184619),(1568,1044962119425318983),(1569,827013768461013287109669806094),(1570,1117019159747502185),(1571,1040433780786364585),(1572,10035389107500035932167),(1573,102266863780009),(1574,12483748009),(1575,130857588998330),(1576,1008919573812740177),(1577,8191291231260732743815),(1578,1121523862846480534),(1579,14020088512499308519453),(1580,1071982067720773774),(1581,1035953270701809766),(1582,1116991675178483832),(1583,4612194984015663136785),(1584,563012083009576977),(1585,1558304300445851674),(1586,117655865303126),(1587,1630361895557521450),(1588,10470252679),(1589,1085482423054205080),(1590,6899884019970099830931),(1591,75566497644414567269679278),(1592,118209782366361),(1593,1071985919031697595),(1594,203417436569687),(1595,563016479713501209),(1596,1000293334364073782189368819741),(1597,16644874357),(1598,1116991675178483829),(1599,124806650757288),(1600,8412557571359201657000),(1601,68915413320611904489603206),(1602,8412526040113757872262),(1603,16443400372),(1604,131949516464240),(1605,594279229125663119300871438534),(1606,1116978477884440669),(1607,2028392006581302911773276692037642),(1608,1126011519823593628),(1609,75264672256597153044693192),(1610,113643749955257346237980728),(1611,1292591920887226382),(1612,71939277558301696090816647),(1613,137454457438383),(1614,15089733908563463725062),(1615,123615100178949695544115210),(1616,1010189298486272970121208676377),(1617,12987084350772745043985),(1618,157233317068817),(1619,75566645434563580304777355),(1620,6899906541816393212043),(1621,8412557571358731862166),(1622,8412557571358731853959),(1623,8006783227888810475654),(1624,1540297598852866070),(1625,1103498469489172659),(1626,8781474434036232470663),(1627,102816619511955),(1628,9224430507025579237546),(1629,9224453031623000866986),(1630,118209782366355),(1631,127005875388591),(1632,8523422685585472848022),(1633,576504187979350030),(1634,1053941280395296874),(1635,100617059377302),(1636,8590417934),(1637,70374046261265),(1638,1026919682631098536),(1639,927840490828922958),(1640,8486430115490425069607),(1641,100617462005907),(1642,157233317101585),(1643,1008919573410086987),(1644,72846340961487379959759016),(1645,75264524642109965081100456),(1646,117657945169943),(1647,8633913996085943459883),(1648,66526963794000),(1649,1008905284121591904),(1650,102265050841115),(1651,12483526683),(1652,963872585039691799),(1653,117659959230487),(1654,32438747480078),(1655,1035926881885814886),(1656,1630361895893065770),(1657,123707540848664),(1658,463901001343221774),(1659,463901001343221777),(1660,128649974374415),(1661,1053874751552184335),(1662,589329584920792354224552337559),(1663,1035928531287474227),(1664,32438747480081),(1665,188024609234969),(1666,1360145915297783825),(1667,157234122579985),(1668,235849203965969),(1669,70372703985681),(1670,1085495069049110694),(1671,4169401060405050466326),(1672,28455182449),(1673,1504245711217672239),(1674,1396163716999208998),(1675,1288061932712206361),(1676,166037731794982),(1677,122408351372412926619615298),(1678,43433863725078),(1679,131956428775520),(1680,114852675792889122701271100),(1681,563016481458937944),(1682,157235464757270),(1683,157788307865629),(1684,1288077325338091537),(1685,123315045737123898500644930),(1686,1010195646232350740450671951938),(1687,1126002723327787155),(1688,10847144907794660253719),(1689,9150666055327894225062),(1690,123617129618052973334986786),(1691,7896048723000072126550),(1692,1914089222441812010),(1693,1585335795895246865),(1694,74962256307206964856496175),(1695,14351864159359312551942),(1696,136905574195431),(1697,136905574064281),(1698,1080949679992873053),(1699,11143121550622465540110),(1700,14351864157160289263626),(1701,1013431976446263389),(1702,576514084792033297),(1703,1396207697397170198),(1704,117659489140822),(1705,14020102025498824810556),(1706,576529478290374685),(1707,131949986062424),(1708,123709420126236),(1709,576493741612130330),(1710,13872496542763753201720),(1711,614080526028132182691030876182),(1712,576522881220706321),(1713,157233853874183),(1714,11143121481353769902094),(1715,11437526291494759424041),(1716,767614100285683728870908674075),(1717,117653515919375),(1718,1288147146943881242),(1719,503638508511075218679651362702857299361826),(1720,72543149811950203340972054),(1721,563012083009773610),(1722,9187559539077065105575),(1723,11585379470010715684887),(1724,1666390692912054322),(1725,11142671190668654010382),(1726,576519582752784426),(1727,576519583088328746),(1728,837770148085883049),(1729,157235464855599),(1730,10035389104202037993486),(1731,9187564045425673273569),(1732,4612122915973714272273),(1733,9187564044322940010664),(1734,85770028097564),(1735,1666400589724704818),(1736,136347495702621),(1737,1585337445967994968),(1738,70376529518642),(1739,129208120230075),(1740,9597616150),(1741,25841073569809),(1742,188022327369750),(1743,70374583099418),(1744,188031051685910),(1745,74959156776772091003985936),(1746,932341341543014539),(1747,74055119171099181291208843),(1748,86446460932894532718518289),(1749,41377089701774622790884766986087366806),(1750,70374045958161),(1751,190223900925981),(1752,963853891463290969),(1753,68725315657757),(1754,8781582520427289559175),(1755,70371898474513),(1756,522465388886466574),(1757,10469203984),(1758,85765061312527),(1759,4722929494952654938129),(1760,1288113062150529050),(1761,12987084355170791555159),(1762,122608097312907),(1763,9187564043223696859315),(1764,157785824878614),(1765,4722803380417850695709),(1766,8412526040113757782171),(1767,131948911910927),(1768,1004405533523198098),(1769,576517380843626510),(1770,74962256262186363893317729),(1771,7895909095464812331055),(1772,9150287692478605434927),(1773,8633778858413798465583),(1774,136901278638247),(1775,1026921332435419304),(1776,824256598142697606),(1777,157242646298638),(1778,83021718478895),(1779,1004405533456105642),(1781,4722875446808653037647),(1782,100067572031634),(1783,5050914271443794542669397123981462),(1784,6510321680),(1785,29058351118),(1786,85772310036623),(1787,68916999808162835327156380),(1788,871584749913088801013112774748),(1789,702631918936268847),(1790,576514084792098875),(1791,1080992567254687822),(1792,70372703838230),(1793,114857103412291026710872124),(1794,4722848400468722704410),(1795,113261979631663),(1796,100613904261137),(1797,481935742965334030),(1798,1693423836756484184),(1799,927843781712404495),(1800,619041959436878883045118427308),(1801,70374046261295),(1802,1504317179809054734),(1803,2028448957264014187361745592467462),(1804,70375254368282),(1805,1004405532851912843),(1806,69521647185412536411717800),(1807,16711581865),(1808,100062068408374),(1809,102266795638811),(1810,9187564041576375812300),(1811,100615112966278),(1812,262473514573408822846990909467),(1813,576486593645559822),(1814,166029410197518),(1815,16107610286),(1816,8855491110951476633678),(1817,810746350761476216),(1818,1085485170021433430),(1819,69521425950599287018021014),(1820,128649974784093),(1821,7018496130287487845545319216676890),(1822,576529479901134930),(1823,93700975234437208313479190),(1824,1071983720074371111),(1825,4612194978516896702486),(1826,128653128974364),(1827,125356406562984),(1828,13208350699117684908079),(1829,990887036314665108),(1830,8265132232057992446100),(1831,111606604718102),(1832,113252852088854),(1833,74961001626850086412361775),(1834,12483264539),(1836,157242645405718),(1837,1022435325195247754),(1838,594273483923763525299632201750),(1839,9187564043226448584911),(1840,75869282744861207027179671),(1841,4888650043762409818683432439701654),(1843,7896134275445442338838),(1844,2765620475704113680118931359521687010502107161),(1845,8855274895286530146351),(1846,136905372786868),(1847,136904768413846),(1848,113258287980582),(1850,1117010365533397078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2485004,get4 s2485004 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2485004 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e1456b8aeb115d 0x2dda56bc4c705d6 0x2e361358b8d1932 0x222a623c179188d) (w 0x101264cce6b0436 0x255c0678b770ad6 0x30a42d6874d00e2 0x7e4611819d0376)) (q (w 0x109c2068c4702f2 0x17ec247888b1932 0x3984225419d81fa 0x9a42d683df061e) (w 0x371c27d8d4106ce 0x222c06788989117 0x2a0c24780fd095e 0x22662fd819d1b2e))) (q (q (w 0x12bc4458e5304d5 0x123c2fd8a831b2e 0x2286450896a9933 0x3f40ce88991931) (w 0x3a473489fc9133 0x365c257888b0abe 0x3f40ce85fb1506 0x38d24fec0cf091e)) (q (w 0x9a413582331cc6 0x7e444c89fd0a9a 0x22660ce85fb01d2 0x32664ae82191c39) (w 0x86411986950f75 0x6740fc8899148a 0x31be1198c6e9133 0x173463784d50bd9)))) (q (q (q (w 0x2b5c73a4dc79b2e 0x37a62ac8d97095e 0x2ba40eb899302e5 0xb0c18b8b029327) (w 0x2c0e11985ed0a0e 0x2f8c44a4e1d948a 0x38d63a688a50e96 0x320463e8a431091)) (q (w 0x394e11987cf18ba 0x25c244cc8991aad 0x2dd473a4e5782f2 0x365c06784af1ae2) (w 0x17ec0cf85011982 0x35c60bd817702f2 0x33c4ab80711c69 0x7b444d87031146))) (q (q (w 0x86c0748d710502 0x7b607e819d1132 0x102244cc0fd1141 0x305444c82eb13fa) (w 0x2a0c6cb84af1116 0x10340ce80fd091e 0x19a2445c5fb03da 0xd841af8337008a)) (q (w 0x3540a58409059e 0x257c03f80cf01a2 0x109420f840d117a 0x204c07e848f182a) (w 0x226621388530f6a 0x21c4408ca918b9 0x1c241b788b10432 0x267c6ec86b106ea))))) (q (q (q (q (w 0x1a2c44c854f16fa 0x305442a88c30be6 0x7e44458c99172a 0x67407e85fb091e) (w 0x22060f68427081a 0x20dc60c8e431065 0x163426b8ad09117 0x2574640800b04ce)) (q (w 0x50a450c5a90b5a 0xf8c1f281590252 0x22840be858f03ea 0x222c57f80f11cba) (w 0x16a42fd848f019e 0xf9472641f5881a 0x371c1498af51966 0x7d413582691982))) (q (q (w 0x123c0fc895d0b52 0x2e520fac40d0bf6 0x11946fc488b9c86 0xb3c1af86830d66) (w 0xe0c44580cf0812 0x305443488bd00fe 0x17ec24781f5172a 0x109c206819d01fa)) (q (w 0x7d644080e903da 0x47c091807b0bd1 0x22dc3398149029a 0x16f42ef871b0712) (w 0x20c4419853508ca 0x20dc3cf88071056 0x29cc1ed8ad08e37 0x135c4a148a185d6)))) (q (q (q (w 0x177c1358375034e 0x1c6c29a8465019e 0x228441b88311066 0x16a46cb84e70b02) (w 0x15642fd81f90b5a 0x257e17584088e37 0x17ec0fa871b1bd1 0x107c206819d01fa)) (q (w 0x220407481ed084a 0x159c1c48a7083eb 0x14d428a81fb09a2 0x77c1a4471b895a) (w 0x21942d885551326 0x255c33a807b0e36 0x214c06780f301e2 0x1b5444d86e110d2))) (q (q (w 0xd4c39186c7144a 0x16c42aa89928e37 0x32042bf84ad10ca 0x15ac1768269043e) (w 0x1c6c20284090762 0x17cc34589811132 0x21ec42a88c3144a 0x12cc70e8b95182a)) (q (w 0x123c0fc888103ea 0x10340ce80fd0bf6 0x7b42138425083e 0x220610d81f581d2) (w 0x23d44c9c9650a5d 0x12bc2d8832d03be 0x2dac445882516ea 0x305443480cf01e6)))))) (q (q (q (q (q (w 0x67c52a8cc104ce 0x5ec0bb840d091e 0x16c42aa8ca69117 0x61433a88a910ca) (w 0x9ac2b582cf05da 0x226438d84050812 0x21ec46185f30d16 0x12cc1408b95182a)) (q (w 0x109c0fa88811116 0x7b4206841f084a 0x3f42fd848f033a 0x1c64140fd81d2) (w 0x398c5ba419d8016 0x49455d41ed8a9a 0x99c0dc8a4483eb 0xbac2ac88b28ad7))) (q (q (w 0x22063108de28e37 0x124a173ce5f05cd 0x124e46188df0ac2 0x19622b0ce571931) (w 0x1e243a582a900e2 0x21ac3ff8863176e 0x1c444b89dc8cb3 0x1ff43c38749022e)) (q (w 0x1ce45af872e9117 0x277236dc5350db6 0x1d3c0e480711246 0x196444586db1006) (w 0x346f0465982a2 0xac1fe89da8db7 0x1c449289dc9117 0x213c01d8788912f)))) (q (q (q (w 0x21ac3ff88110f62 0x1d646c4876e9133 0x39bc08589238e5a 0x1afa492c4fb0b5a) (w 0x37f424a86e715be 0x1d643b78465024a 0x27646b646e781fa 0x1cc401d872e93b7)) (q (w 0x1d3c39c873b0e86 0x87c0c28899112e 0x3964067826904d6 0x258c24a86bf116e) (w 0x1b9c01dc48f02a2 0x1b9e62380fd124a 0x378a39dcbad1bc5 0x398c4ed8da300e2))) (q (q (w 0x3964067826b0e76 0x258c24a86bf116e 0x1b9c24781f902a2 0x3f42fd85531246) (w 0x160c2328492912f 0xec3b7876d0ed6 0xee373889701fa 0xb9c2d68cfd1cdd)) (q (w 0x1534541836709f6 0x139c5cf8d0c85cf 0x189c381890d0b36 0xb9c3b685831136) (w 0x1d643b787690392 0x1b9e25781f90eca 0x13ec2d6810b1cdd 0x1e1c6828776912f))))) (q (q (q (q (w 0x27d4486847b0e5e 0x1c430f48998c4e 0x200c3c6874f022e 0x54444cc8990c3f) (w 0x3f42fd848f0dce 0x230439646e78076 0x1d643b7876b0ed2 0xec37386591183)) (q (w 0x39c4f6403b81fa 0xa36247828c81cf 0x21dc48a86b30db9 0x19662328d070c32) (w 0x160c20e84230e5a 0x1d6c3ac876f0eda 0x9aa36ec55f0ec6 0x17cc077873b1cc6))) (q (q (w 0x7e414688c31bae 0xa362fd81510a9a 0x20043a683eb0f15 0x319432c43eb90da) (w 0x20dc403882b0fe6 0xa3436e46598e7e 0x103455a80fd0a1a 0x1c46a3428d8076)) (q (w 0x2a0c14685b28dbb 0xe54473428d8bf6 0x36ac39680cf00e2 0x4943b5848f03f2) (w 0x311c3b7875908ca 0x27c00d81968dcf 0x52c4ab8201038e 0x94c03883950dba)))) (q (q (q (w 0x17cc44d86e1098e 0x1cb4313890d1186 0x1d6c2fd86e70eda 0x3f4146876b0eb2) (w 0x259c50a81b28037 0x38bc611858f09ae 0x16a42d6855303f2 0x54424785fb081a)) (q (w 0x27e01d828d0036 0xf1401b80c90479 0x2bfc2028aeb0176 0x375c064c0ef18e2) (w 0x10342fd83eb082a 0x1d320cbcc4702a2 0x6ce4348be11ac2 0x27c01d81970035))) (q (q (w 0x43c5d686048037 0xf944b38037142a 0x163c0d384d509ae 0x17ec2478e2f1846) (w 0x16b427f85a903f2 0xec2068a551182 0x27e07e801b051a 0x230420a80c913a1)) (q (w 0x27c623840d1a7a 0x17ec01d828d0036 0x342c396401b81fa 0x2bea01dc0fd0eb2) (w 0x258c10c8e33049a 0x123c72b8151148a 0x2fcc611409f8b22 0x27c71780c992ba))))))) (q (q (q (q (q (q (w 0x27e00d81f90076 0x9ac01680bb16ed 0x3bc6388409080a 0x108c20a8659032f) (w 0xfac4fa840d083a 0x7e42af815112c6 0xec28685fb091e 0x6aa11ec01b013e)) (q (w 0x8f4735428d805a 0x276c20a81b287d7 0xfac206819702a2 0x7e411e88c30be6) (w 0x6c04f803b0bf6 0xfae0388594847b 0x1054400874d0f16 0x30d4611465993b6))) (q (q (w 0x14d45fc46dd948a 0x1b9e3a787490e96 0x1cee4318c89174d 0x21744308d2110b5) (w 0x239e0a8803a9183 0x226420681970cb1 0x7e404f88c30be6 0xec00d823d0bf6)) (q (w 0x36fc396401b91ce 0x1d9425782e70ed6 0x365c3b481f9091e 0x3f43b785fb0036) (w 0x27e1408e1c8077 0x1db401d81978ac2 0xee00d80fd03f2 0x1d3411ec0cf1b6d)))) (q (q (q (w 0x2dfc10c88971982 0x213c616878885cf 0x37ea32cc8110f62 0x16a42c08659156e) (w 0x258c6ed89f5081a 0x6c6cb848f02a2 0x5440d946598bf6 0x6c01d82e70cb2)) (q (w 0x6c0fc81968367 0x6cc01d81511bb2 0xee07e85fc8037 0xbac0c28bad0401) (w 0x375c077840904d6 0x27d4486840d082a 0x258c2fd801b0c4e 0x3f601d8151091e))) (q (q (w 0x65e0cf81bd09b9 0x1024135802d1441 0x103420a8dd701de 0x123c0fc896313ea) (w 0x3f401d81510bf6 0x23440ff401b8036 0x38d41ca8d448077 0x226c38189f51146)) (q (w 0x3f420a84e281fb 0x26ba07ec591091e 0x196c434419f914a 0xcb471341b38e9a) (w 0xf7c1fe844a85cf 0x1dac20b883289c7 0x1cbc1ca87888bfb 0x196e60f88308cb3))))) (q (q (q (q (w 0x225e3ac84170fe5 0x1e2a44cce2f0bd9 0x2346400886d094a 0x386a473c54b15a9) (w 0x212462d49238252 0x27462628da6924b 0x2c024edc55d1b69 0x2cc63649ed8592)) (q (w 0x14060bc850093fb 0x362a4c7c5d3131d 0x17545fc4abb8a0a 0x220e260888295bf) (w 0x2a9238dc48b0e35 0x57431943d787ae 0x2a960ae8c8e8c67 0x22822a1c4bb0a85))) (q (q (w 0x16c414e48a18916 0x224e2eb889295d7 0x2fca554c5d31551 0x25746ba4afb92ba) (w 0x2b5e2458ad695ff 0x354a50fc5d7143d 0x17646f54b018ba6 0x1ede2e887b696bf)) (q (w 0xd725bbc1571b51 0x130c3944b9f870a 0x2fce4ad85290532 0x21725fcc1f313ad) (w 0x38d239dc8690e76 0x14d43a44c19872a 0x307e2b48565072a 0x20fa616c4670e5d)))) (q (q (q (w 0x14e40b74c358a6a 0x1d440388ab898b7 0x22dc6e081190e5e 0x2ac43b34c6d8c4e) (w 0x2ac64aa88610f0a 0x2532638c41b0edd 0x6c2034c8382a2 0x329e06c8a0c991f)) (q (w 0x323c0ab815518d9 0xc0664781550602 0x1c8245ac8b515bd 0x17c456f4c6d88e2) (w 0x33062388776991f 0x210c42289630e41 0x34160388b5699fb 0x1dfa685c74f0f1a))) (q (q (w 0x2c36d4d21894a 0x2b7a36dce33000e 0xe1c5d74d3d8a6a 0x351e6ce88069a8b) (w 0x354e418841b0ed1 0x34a6b0c21301a5 0xc046b04d718ab6 0x2b7c44388949aeb)) (q (w 0x29be08c8a6e910f 0x1aea6c4c23902cd 0x21943a68a8d072a 0x210c41a886d10d2) (w 0x20fc38880fa8d77 0x3f444d88451082 0x221a35dc9630d76 0x20f4443c5350b06)))))) (q (q (q (q (q (w 0x355c4228841107e 0x317c3a64a8d982a 0x210c436886910ca 0x1aec0a88c15151a) (w 0x68c2ad8adc8d77 0x35d425786bb151b 0x2fca35dc30101a6 0x2fce2ab85b103b6)) (q (w 0x21144208d231079 0x348e60a8dd518bf 0x355e3f984150fe9 0x20a43fa87070efd) (w 0x348c0a880fd108a 0x30340a88be081fb 0x1d341ca88a30e3a 0x3f4421883510d2))) (q (q (w 0x35d4259820f17e6 0x3f635d830101a6 0x1a4383c60516d9 0x2b745f0c5231292) (w 0x155c07e81a30b9a 0x35d418080d30d76 0x81465b80f681fb 0x1aee13382690342)) (q (w 0x1daa000c00105b9 0x1aea16ec8330836 0x34f44244c0d9ca6 0x2a7410f8c810e76) (w 0x83c6068d530d76 0x28944c0889b0dc2 0x1d9a606c8c30be6 0x2a72691c82f0836)))) (q (q (q (w 0x160c3b74a9d8b06 0x5546ba8c0c9b17 0xc0407e815701a6 0x83c64086ba981b) (w 0xc040698c0d10aa 0x1aee07e81571aea 0x1ffc3fd841b110d 0x1ff43ac87f31006)) (q (w 0x3194653876e910f 0x303656f8a430a6a 0x230643082a91181 0x290c606858310cd) (w 0x20da606c9bd1182 0x348c56f853518e2 0x279a606cc0d1aa6 0x31c6419876b176e))) (q (q (w 0x1c0c38885f3181a 0x221c44d88c30dc2 0x1e2c06c8e00910f 0x20d43b68801181b) (w 0x55c0aa86bb110e 0x83c5f946bb81fa 0x2d4c381488781a6 0x33a420d8583112a)) (q (w 0x1fcc40187ff0ff6 0x2a725a9c8010eb2 0x2a7652188c30be6 0x2a7654e8ab1105d) (w 0x2edc3c4832f13cd 0x2a7443588330ed6 0x1d4462b876e865f 0x1df41548e02953b))))) (q (q (q (q (w 0x117c54e841b106e 0x1c442b483750952 0x1034274889b0dc2 0x2d4c1978d2305ba) (w 0x20d4606876c85bb 0x1aec4438b5305ba 0x5546ba83010966 0x1dca16ec0fd02ae)) (q (w 0x1d543e987d518ee 0xcbe2578a8d0f8a 0x99c01280b301ed 0x2a34291894916da) (w 0x154c06985cd0346 0x5540ab82dd065e 0x3f66ba830101fa 0x34a16ec4290881))) (q (q (w 0xc0407e832f842e 0x30dc039894481fb 0x20dc3a7876f104e 0x1aee2ab85cc8603) (w 0x19ba3b9c8a51145 0x1dcc41e48878726 0x229667c84788ee7 0x1d1a54ece090e99)) (q (w 0x38243734ab19c12 0x226c3708a9d1562 0x21e44564b5381a6 0x29c243cc8450b06) (w 0x381a00fc4cd003e 0xf12456cb5316fa 0x21e442143d787ae 0x22b406948799082)))) (q (q (q (w 0x1c666478718915b 0x1f3a562c1191589 0x84c4928cc51a7a 0x8145868296924b) (w 0x9a45f9c267019e 0x226c37089250466 0x8cc5e14925841e 0x323e1338c0d8472)) (q (w 0x311425684cd030a 0x2164435886710c2 0xa5a653c7230d8e 0x84c6408269075a) (w 0x14d428a81bf10aa 0x21a442f8865095a 0x22b41078ca7124a 0x2b021d6ca250daa))) (q (q (w 0x155c56a4925859e 0xeb645683ad1583 0x22b661181b90db9 0x30d23b9c87b0ee5) (w 0x1dcc2748adf183e 0x1e1243dc89b0dc2 0x1e1a460c7fb1182 0x2b7c29a87fd141a)) (q (w 0x22dc43d81551182 0x226c38886e10c4e 0x5c2c28a7090f7 0x293c26685370726) (w 0x2ec42b489570af6 0x31143a784ad15be 0x21ec42b886710c2 0x226c37083e7019e)))))))) (q (q (q (q (q (q (q (w 0x260439d87230d8e 0x31146074393944a 0x313a29bc86710c2 0xe4c460c26b0416) (w 0x307e1d680fd043e 0x133417f867b05bd 0x22a46d6806d14ce 0x21743a587ff095a)) (q (w 0x1c8c363881110c6 0x14da533caa712ae 0x6140af8a6710f6 0x9a413380cf0726) (w 0x1b1c5a983e7183e 0xe4e1d680fd0e46 0x209442185b31255 0x14d463086e10366))) (q (q (w 0x21a4432874d1136 0xeb45a9839310da 0x6cc07788c08367 0x6ce1d680fd16a6) (w 0x28321c9c3951be1 0x1e143fd89551aee 0x21ee1c688868a6f 0x221e21383950e59)) (q (w 0x34ea3b9c1550ee5 0x1ce41ca88c19686 0x3824069492b89d2 0x81c1b74a678e72) (w 0xb9a5a1c5571702 0x26e41b188b101e2 0xdd43f88b430652 0x155c3fc85691762)))) (q (q (q (w 0xedc13d82dc85cf 0x221424085b5112a 0xb9c37086e50d4a 0x160c3cb87ef0a66) (w 0xb763ff87fb09d2 0x8fc16e87190b79 0x1ffc107821315a6 0x299c66085830ff6)) (q (w 0x1fd40ab87590e72 0x1ddc0d980fd1256 0xb761d687fb0ffe 0x2aa2173c2a919f9) (w 0x19641ca82a917c6 0x17d44b18d21092e 0x226c38886b30c4e 0xd8e16e8a25125e))) (q (q (w 0x12922dace2f1159 0x3fc43f4659925e 0x26f46c687510b3a 0x17d445b84e90cb2) (w 0x226c38887030c4e 0xaa429b40ff944a 0xd8c0ab80ff0f0a 0xeb431388b70bea)) (q (w 0x31b43c440ff85ba 0xb7407f87890552 0x21144b18ca281ff 0xa3c15281d085bb) (w 0x9a431b821f145a 0x1b406780d10bce 0x2d643b78a0d00d6 0x20543dc82dd02ae))))) (q (q (q (q (w 0x46c31385f5116e 0x7e43a788030f1a 0x226c359850d0b6a 0x6cc1d680ff10d6) (w 0x46e0bc8d8081ff 0x13a42b488871831 0x2fd20d9c89b0e06 0x9e421484210882)) (q (w 0x21e43b08c5f04f6 0x13a443788710366 0x34443b985f1114e 0x9e607f815502a2) (w 0x544420887d0d29 0x9e607f827902aa 0x5540a881b31089 0x2184435889b0dc2))) (q (q (w 0x234207fc0ff04f2 0x226c38886270bea 0x3fc1d68a25125e 0x210c69d874c8367) (w 0x226c35981b302aa 0x3fe07f886d10d2 0x381c0d9c55915ad 0x3fc6cb8279895e)) (q (w 0x29da13dc0d301fa 0x156c0cb42dd9776 0x365c257827b151a 0xb9c3fa427b81fe) (w 0x1022173c8450efe 0xda403484a70c0a 0xbac0d985211366 0x332453343638aa6)))) (q (q (q (w 0xb9c1b180d3175a 0x3f413c85530b9a 0x9ec069801b01fe 0x2a345f084ae84f3) (w 0x9ec62382791936 0x113c3a7427981fe 0x9ee433878d104e 0x6c13c8155080d)) (q (w 0x1a0c621436381a6 0x194c6af86b316be 0x332c40c43ad92d6 0xeb61d687f50e82) (w 0x21f4329812513c1 0x117c1d687ff1082 0x20c02580490286 0x308c0678e5b0496))) (q (q (w 0x5540a88b6d04ce 0x148c6cb894900d2 0x2a3464d8279095e 0x3fc07e81a30426) (w 0x6c42240ff86c6 0x2bbc71b42798faa 0x2eb44ab80cf04d2 0x1d121b1ca251302)) (q (w 0x86c5228c811c12 0xeb607f821901a6 0x5321b1c58306c5 0x87c13480cf1336) (w 0x12b42f989810af6 0x20fc4618a250b06 0x9e4069801b107a 0x15ec25688a484f3)))))) (q (q (q (q (q (w 0x2ac451289810b06 0x34c10d8a45043e 0x1e341f5874e880f 0x9e40aa84071006) (w 0x9e606988c30be6 0x189c45b8d070e81 0x8d45c643eb8fea 0x29141b186dd18d6)) (q (w 0x3964067854b0436 0x9e406988c30be6 0x3fc1f5815702aa 0xeb4069801b01fa) (w 0x6c1f581550c3e 0x1f4a13cc3ad01a6 0x206213cc279153a 0x1ab406783a503da))) (q (q (w 0x258c3bf88c3154e 0xd8e257883f129a 0x1a461289351759 0x11e41d6c54d074b) (w 0x9e400d88e706c6 0xb8a1b1c0fd01fe 0x2fec661867b0702 0x48c40c8cd70bd2)) (q (w 0x34406a814b03da 0x1c44ab88b7019e 0x20fc3a087610c4e 0x5540a888090f46) (w 0x12bc069801b06c6 0x131c07e83e711ce 0xb9a0f6c0ff04f2 0x1e32173c0d30036)))) (q (q (q (w 0x22021b1c8030b2a 0x11c462b43ad875a 0x3f41d682e6880f 0x7b406980ff04f2) (w 0x3f40aa83ea81fb 0x3f60f680d30036 0x7b63bb8d050e71 0x3f607f821701f9)) (q (w 0x1e8462e841519c5 0x9e65378cb081ff 0x1e12173cd571001 0x384c40c43ad941a) (w 0x108611c8cbc87d7 0x10a613382050531 0x323a23cc2131902 0x265c37345378346))) (q (q (w 0x67c42d45b589d2 0x25920cfc5b510c2 0x20c5c0836f03ee 0x7762ab81dd065a) (w 0x12b416783b116c5 0x196612384408c3f 0xa7414d823902c9 0x1b9638a87f08d07)) (q (w 0x304a373c55d06e5 0x28c22e47198082 0x1f4e1f281428ee7 0x1f560af81610afd) (w 0x35e2026c0550099 0x2f3c4d6486f8772 0x21e618c8a3290e3 0xda2341c7c90d05))))) (q (q (q (q (w 0x12c186487d9316 0x26845d3430d80a6 0x221e00289d49103 0x267a2a4c5491701) (w 0xc4c1d448958866 0x1c242608ada8753 0x2a24260870c8e13 0x130426185728e1b)) (q (w 0x2d9c0b48b74914b 0x1fc2380c2eb0e02 0x14ba456c77b0e1e 0x2c45f748d1837e) (w 0x24d619489b89257 0x23d44db85451371 0x15544d18433126a 0x23d41968700926b))) (q (q (w 0xb324b2c5551162 0x265e21a843310aa 0x7824cfcc930b51 0xd3c4e7852b009a) (w 0x163c166817d068e 0x1d72026c55507c6 0x5c456e49bd8836 0x11340b7417182c6)) (q (w 0x27562068d4a939f 0x3432519c4fb14ad 0x295e66d84fb0372 0x21aa533c1d91661) (w 0x209a537c5d50b9e 0x102254ec8671802 0x2fba554c0270046 0x17444344ab18762)))) (q (q (q (w 0x1cc3a74ad38b9e 0x21fc3538b3295af 0x2d0e03988d295df 0x120e16082c30905) (w 0x29da5a9c18f1c55 0x29a25b1c38511ca 0x21b21a5c34b069e 0x30d4420434f94de)) (q (w 0x29be1908a0294d3 0x208a5d3c8ed051d 0xa2a5e7c8250baa 0xd043654be1824a) (w 0xd06413878d10ce 0xd3a362c6c50901 0x464592434f95a6 0x1ddc69381ec8d97))) (q (q (w 0x141464c41ed9006 0x12043bd4ad38b5a 0xc842408786964b 0x143a5fac457164a) (w 0x16f2287c8631776 0x306671888230ba2 0x1cda287c0730a1d 0x299260fc747031e)) (q (w 0x3b45704a65870a 0x29761d88a5c986b 0x101420483b10d55 0x20642e988268d57) (w 0x311e49d88d29887 0x209c4108e310a29 0xbc40d284e4989f 0x156c0cd42f18ab6))))))) (q (q (q (q (q (q (w 0x315e53488448337 0x317e09481270f39 0x3492635c9230015 0xf7451e4c6d81ae) (w 0x2eb40ff43dd87b2 0x21740c787e89927 0x33064c88d1e994f 0x343c5ec80cf13d1)) (q (w 0xf7460149e98706 0x268441243dd947a 0x101c4c6870e9343 0x26366638caa880f) (w 0x23fa51ec0231969 0x63c31f4c0381b2 0x23f647e83f28c7f 0x301265accd1129d))) (q (q (w 0x23ac36a82890b6e 0x12b40e488cd0c7a 0x291412686dc8513 0x16a22dbcab50b52) (w 0xee4592463d893e 0x20c2602c817104e 0x2fd41dc877d1526 0x23f40a643418682)) (q (w 0x333c3d082d70772 0x326410c8ceb19de 0x11c45774bf59cae 0x16da64cc3b901b2) (w 0xfcc1f68ceb081a 0x33146f986a0998b 0x395c1dc81ed024a 0x32643c241ed83f2)))) (q (q (q (w 0x30dc16b87670ff6 0x1fc20f6cbad03da 0x209c3bd875d1932 0x1b7414341ed83da) (w 0x7e45d68bf503da 0x55c0aa832f1cae 0x1c3c4768b5683db 0x2fd641b877d0fe6)) (q (w 0x326610d82170b6d 0x127c5418b3b0b65 0x331627d8c9912ba 0x331e0a4887f19c9) (w 0xb3c52c8a5109b5 0x23ec5a283f3081a 0x331c30c861b1302 0x153427d8cc519d6))) (q (q (w 0xee40aa815707ce 0xb5c240878494a3 0xee41f38c05186e 0x117c18c845694b3) (w 0xb3c52c89a3139a 0x23ec5a283f3081a 0x331c30c861b125e 0x27360aa83b914a2)) (q (w 0x87c35785f50e1d 0x1d443b782690902 0x33c6758ce901b2 0x5541f383b9139a) (w 0x1c419746af82ae 0xa1c134821f17ea 0x273635781550e7e 0x270c10b854f16b9))))) (q (q (q (q (w 0x2ffc002800907ba 0x13ec1ed83c50746 0x169424385ad0b52 0x1014528c4350892) (w 0x27364e68487086a 0x2d41e2ca4d0789 0xbd21e1c9cd0786 0x28c42018449156a)) (q (w 0x326414342f5890e 0xbd635782f5149b 0x2fd410d8cc519fd 0x2eb417a8435050e) (w 0xcbc357815503f2 0x1342d442f58786 0x21c1b78b130662 0x85c2db80f50012))) (q (q (w 0x27340ab8a311cae 0x55424284890786 0x22944d18ab50966 0x293417a854f0742) (w 0x11c4727404d8d5e 0xa1c3f98cc5147e 0x10d422288370efa 0x12242a783a1009a)) (q (w 0x5544e680cf05ea 0x10d455a404d8d5e 0x10144fe8bee85eb 0x121c0ab8a510432) (w 0xf0e0268217086a 0xf0c2d688831575 0x27f21e1c04d086a 0x99c65680f7042e)))) (q (q (q (w 0x395c4ae8c8104d2 0x24bc1a046af8432 0x117c441c14d0c32 0x2736069833306a2) (w 0x16c414c81bf0075 0x34c5d68cb5139a 0x12241b849cd80ce 0xb3405e8111139a)) (q (w 0x15c42b7824f0782 0x16a459a82f70ada 0x33ac0aa84490b5a 0xf0c0ab86af011a) (w 0x13410c8e57001a 0x93e004808712ba 0x17341a885b10665 0xcce2b6856f06e2))) (q (q (w 0x2d143be84710681 0x186430d892f11f6 0x2eb465a8301029a 0x281c2e383710683) (w 0xccc2d38b3b03ca 0x127c25189bf174a 0x33ac127840d094e 0x34c1e181570d5e)) (q (w 0x19c4ae8e57001a 0x21c0aa804d0432 0x2cec25740678012 0x93e27d8cdb0b5a) (w 0x1341e186af00ce 0x19e4ae8e5702ae 0xd02127c95d049d 0xcce0698ceb1286)))))) (q (q (q (q (q (w 0x5d419985c71241 0xf245d2840d1676 0x7b2199c95d0b4e 0x168c2b682511286) (w 0x127c5d280cb0666 0x19c0aa843f094e 0xf0c3578e57049e 0x32d2065c157009a)) (q (w 0x117c2d88bad1106 0x34c25485cd1286 0x17244e887ae83db 0xbdc2b6857103da) (w 0x32c22485ad0b52 0x33ac0aa8067049e 0x8641e181570d5e 0x2f92033c04d1cae))) (q (q (w 0x554033800318d2 0x20ba033c04d0432 0x223c065c7dd19ea 0x1c46dd88fe83db) (w 0x35ac5d68371059e 0x129c2b681ed00d2 0x18f42d485a7081a 0x19c719824d1a82)) (q (w 0x1abc67581550b22 0x86406983c302ae 0x7fa033ce57009a 0x85c03341ed8c82) (w 0x1f3c2e887ba80cf 0xcce1dc86c4849f 0xd062e887891066 0x1e243f48db31065)))) (q (q (q (w 0xb5c46d43c38ba2 0x1906039814c8adb 0x1e243a5850f1045 0x1744478450f8ba2) (w 0x2f043e7800b001a 0x4ba362c213041e 0x117c20684a9166a 0x24bc47d8459168a)) (q (w 0x113c30c861b104e 0x20dc43389e70772 0x24e43c6876f0e9e 0x1ebe4ae815702aa) (w 0xa6408885b10786 0x33ac0fc8155052e 0x19c4ae86c502ae 0x1e3408c87ae9107))) (q (q (w 0x17342d887af8786 0x169c22285070ab6 0x33ac0fc81550b52 0x2574362821302ae) (w 0x76c3d7488f80ce 0x1b14447824d1106 0x7e4033815512ba 0x32e2362c15719d6)) (q (w 0x24e23d7c1db1922 0xf0c50381db04f6 0x127c2d2863d1bee 0x84c36285c90912) (w 0x7e40338155041e 0xf0e011888684f7 0x1b162458aa90e01 0x19ca441c92506bd))))) (q (q (q (q (w 0x2ea2443c41f084a 0x26c2447c4fb0372 0x23fe100835f030a 0x24865888ad30b6d) (w 0x16a2492c0cf0c81 0x249413549b19836 0x19143768185116e 0x32f2376c07f1762)) (q (w 0xd0c2b34925846a 0xe2435986e1092e 0xddc2318496939b 0x10141268c869463) (w 0x2e2c2834a4d84d2 0x296606885e894a3 0x35020f6c07103d9 0x29c3344aa99836))) (q (q (w 0x26c33440a7879a 0x122c4af409b87a2 0x257e2d680fc87a3 0xd7a1a6c34d0a5d) (w 0x24b61c18499125a 0x3512569c5d901d1 0x20c0b3493b9276 0xa7a59dc9db1627)) (q (w 0x3da5aec2390162 0x25b43734b8b947a 0x233e2d888ce92db 0x1a1e5d78687163d) (w 0xfca58fc8fd029d 0x17bc47d82631c82 0x12b44324baf8b96 0x1a9e353845c9783)))) (q (q (q (w 0x2f9606c8dc913cd 0x2aca5fac20101a5 0x24f43204bff9302 0x20c61d493d80e6) (w 0x78e0f181e70006 0x29220f3c3b9163d 0xe7c4c582cd14ea 0x4643538974873f)) (q (w 0x83406949758772 0x306e3568c009493 0x34a49ec0d91279 0xb5c49e4c3780fe) (w 0x49435388ca9877 0x238470a84a898d3 0x52c705861d08be 0x23ec46d4c998642))) (q (q (w 0x2cfe1dc8b3e996b 0x32e624481570eb9 0x364461869f1961 0x121c41288171972) (w 0x7425e7c489179e 0x11c19c83270c72 0xa2c599845d03d6 0x1bdc2fa86ad051e)) (q (w 0xce6092857f0df2 0x16b231cc5810c79 0x17444134cb9893e 0x28ec2c586f6998b) (w 0x122424388170fe2 0x1bde24486e48b17 0x122451dccc51045 0x87c5978d42998b))))))))) (q (q (q (q (q (q (q (q (w 0x33c06c82690eba 0x2f3c39186f70de6 0x122424388170772 0x18e42c546f7998a) (w 0x205c37b87db01ca 0x162e2448bcf090e 0x1d7231cc9e70eb9 0x10342238b4501b2)) (q (w 0x2cbe34f83f28def 0xa6c0a981110c71 0x16a42c0857d043e 0x17cc34f8c050dee) (w 0x2894461892f1302 0x208c2e488270ba2 0x205c1dc858b179e 0xa6a0a9c489090e))) (q (q (w 0x18b4512458b8b92 0x11741928e168c5b 0xb44497846d08d2 0x1b7c51289f905b2) (w 0x172423c46398642 0x1bde0c08479841e 0x2f3e25e84b71611 0x14660ae81610a31)) (q (w 0x1b7c5e782b50c71 0x289436a85190772 0x36432045198642 0x18e60ab872f0ea2) (w 0x11740a7835907e5 0x1d7c3658d58829f 0x23440ff4bcf82ae 0x29961908a6491a3)))) (q (q (q (w 0x1c4a662c0350895 0xd2389c5350ba2 0x2d5c3be4ccf82ae 0x255c45b8ceb02a2) (w 0x1f146b585d10c4e 0x2ec11d4cd1906e 0x33960a984a88477 0x26ba67cc1a513b5)) (q (w 0x2dce418883716e6 0x2dcc4148bcf0fb9 0x171446185f10be6 0x20a413d883496e7) (w 0xa1c66885d90baa 0x37ca5b9cb73179f 0x13642964cfd80d2 0x237464880831236))) (q (q (w 0x2b2440b8cf91a6e 0x2a8c0888b510d76 0x76c2af83490e7e 0x12cc2d88557041e) (w 0x2f3c2ab820f0692 0x33445b981db0b62 0x145a26cc2870abe 0x145e2e286d70642)) (q (w 0x399a296c4d91aa1 0x16c40ab871719d6 0x9dc44f48dd850e 0xd43af8c151547) (w 0x31942e785cd11ba 0x1f143ee8a75106a 0x136441984b10a5a 0x20dc25785b10966))))) (q (q (q (q (w 0x22dc6b644b1850e 0x20d4632857b0df2 0x281c6a08111043e 0x20cc28e829d0532) (w 0x12ac29687c509b2 0xa1c25785b10966 0x305413b88928a3b 0x11ec3be81510ebe)) (q (w 0x234223dc5911052 0x2434345835d0632 0x1cfc03a86271186 0x224e1ba83a1102e) (w 0x87c14d81111ad9 0x1acc45b896f0af6 0x20a423d84970d7e 0x16c463285cf1126))) (q (q (w 0x331223dc375106e 0x169c65c8ab50b1a 0x20d427d89290626 0x1f7428e84b108f6) (w 0x20cc255852d0f8a 0x12cc25785b109b2 0x86c3d04313850e 0x20cc1898b0703ae)) (q (w 0xa1c25785b109b2 0x16c43e6853083af 0x189c48683211062 0x1cfc03a835d0632) (w 0x205c1ba88c30d16 0x11ee26f882e8627 0x14b43e28313050d 0x119441b431383ae)))) (q (q (q (w 0xdd438e83a11052 0x20cc18983a11052 0x1d439f431389b2 0x243426fc1ff0963) (w 0x14b43e281bf0c4e 0x374c23d451d902e 0x12c41b082cf0402 0x14c429483190ade)) (q (w 0x230c486868b0a3a 0x1f7414385b10c4e 0x205c0eb84d91066 0x260a23dc52d0f8a) (w 0x336c1168835077a 0x61c0c6882f12f6 0x1d411f82011ba6 0x86c26f873f0f42))) (q (q (w 0x1f74403882b0432 0x24340eb84d91066 0x1f1439186f30c4e 0x11ec41888370a5a) (w 0xd4675447b902e 0x122466c8d6b0196 0x14b43e284d91066 0x2d4450b40cb83ae)) (q (w 0x2a5454f8ba9053a 0x32c1b78a35147e 0x2a2456d82c10436 0x7dc23d852d050e) (w 0xc4c26c88330ae6 0x2a7c1b841f78a1a 0x86c0658af28627 0xa1c0fb88310b62)))))) (q (q (q (q (q (w 0x32e26c883308f6 0x22dc2ce8d6b1ac9 0x226c3138703121a 0x1f143ee8c65106a) (w 0x13ec41a84e70a5a 0x7de26c88330196 0x11ee41886c91c91 0x24342b78d190a51)) (q (w 0x63c23d85b10c4e 0x32c27381f7105e 0x136441987dd050e 0x32e0eb852d0f8a) (w 0x153c40b84b11ba5 0x1f743e2854d105e 0x32c29684d91066 0x20d403388288197))) (q (q (w 0x20cc41b85cf0ba6 0x3272065c0cb09b2 0x75e0a5814d01c2 0x7de14d87ab0531) (w 0x1f6c3f383b918c5 0x1cdc20c8774850f 0x104334447b82aa 0x1ba453080a30796)) (q (w 0x52c00a86ad1c32 0x45c55388c30be6 0x12c638e89f50606 0x136620784130ce5) (w 0xde61bf83790ce5 0xdfe20b8b550931 0x288a26fc5d31aa9 0x2eec601451d85ae)))) (q (q (q (w 0x20cc2d688690836 0x1dac0aa831105ca 0xb9625182cf02ae 0xb341f185a9069d) (w 0x2144251834705ca 0x20cc21a834e85cb 0x12a42068bbb1806 0xdbc1b882cf05ca)) (q (w 0x1dac039882302a6 0xdd40aa81570e96 0x157441142e580d2 0x1d2c03880730fa2) (w 0x2eec22d42e585ca 0x36413c434788be 0x30c1e6813c8a53 0x23cc01880908a5b))) (q (q (w 0x4f415582ad0186 0x117c22d41418282 0x454238845a8a63 0x2902364c1550f12) (w 0x1b2443545318a62 0x4540a58619125e 0x21040aa878905ca 0xc0c17d8944822b)) (q (w 0xdec4df8ce48d93 0xdee1ba8851066a 0x4141f7808f0a59 0xdec33780c30822) (w 0x290441980d90d92 0x213c40885db068e 0x5543c4874b06ea 0xd3c2c881570ed6))))) (q (q (q (q (w 0x183430c892f0c26 0xb940a5861b11f6 0x104408243479082 0x11f422d437b81b2) (w 0x186449781550f12 0x20ca3d5c2e50296 0x24bc1ba85318a62 0xb941a7814b0c32)) (q (w 0xfa424047c59082 0x4ea1f4c0d9020a 0xfa4047813d0b72 0x1f1416c85dd017e) (w 0x20b43478397144e 0x213c3d888110c4a 0x1dac0aa87890e96 0x24bc309811502ae))) (q (q (w 0x52c30d860d0c32 0x21041a387ab05ca 0xdd43648530811f 0x4560a58619125e) (w 0x454047833d08b5 0xb940a58619125e 0xd3c42081570ed6 0xbc061837a811f)) (q (w 0x1a3434885dd0cce 0x5545dd808e822b 0x5545dd408f9082 0x36458f43479082) (w 0x12a40aa848487d3 0x21041a7844506ea 0x79e06c81e68a63 0x121c0a9883306aa)))) (q (q (q (w 0x23c0ab876b0a62 0x14c642082e5068e 0x121c520843507b9 0x79e0f3883287bb) (w 0xdd41a9835507ba 0x23c1a781570ed6 0x14c442082e5068e 0x176c1dd848087bb)) (q (w 0x1b241cb866d022a 0x290421a899e822b 0x20441ee81151066 0x1d2c1ba884f0f62) (w 0x55c3b581550f12 0x23c19b834f0b22 0x186c3068619125e 0x210417283470296))) (q (q (w 0x23d441943978a62 0xdd41c086c91046 0x23d408a883287bb 0x213c3d888111046) (w 0x5543c4874b06ea 0xd3c2c881570ed6 0x24bc04783370632 0x52c30d860d0c32)) (q (w 0xe5c42082e5068e 0x6c406088f2822b 0x504481810500ba 0x8415f86a30856) (w 0x2ab41db80d5005e 0x290422f886b08b2 0x4541aa81e707ce 0x1ec4408839707ba))))))) (q (q (q (q (q (q (w 0x1e243a58375109e 0x16440ab876b02aa 0x23c19b8319069e 0x183430c892f0c26) (w 0x52c30e86030c36 0x8642082e5068e 0x30c15182f9133d 0x290421a845f027a)) (q (w 0x55c3b5884f1022 0x18643098337069e 0x16c17283470296 0x843a581550f12) (w 0x30e047884106ea 0xa8c296841107dd 0x30c41980d90d92 0x55c3b5884f1022))) (q (q (w 0x1864309808f066e 0xd1c0a5861b11f6 0x1e24010805b05ca 0xc8c420874b02aa) (w 0xfa2061c021011e 0x14b41b48833059e 0x54c151855911ea 0x30c1ee83231046)) (q (w 0x1864309802100b6 0xc6419b83470296 0x1d2c3c4876b011e 0x2044172815502ae) (w 0x864208375109e 0x32aa047c90708b1 0xd3c59140c390a2 0xa5c10f8aff0e76)))) (q (q (q (w 0x1a0c2d880c303a6 0x30e0d181a10332 0x27dc167889d1065 0xd3a082c8a90f66) (w 0x218c238810515fe 0x19c409487af0f12 0x21740c280b70526 0x684061811110d6)) (q (w 0x214423c81a30966 0x81465b40c384d2 0x30e061826a820b 0x2f0a08ac6ad1825) (w 0xa64119829910a2 0x3f209ec0c316ba 0x4f42e48141869e 0x79e4288c8e827b))) (q (q (w 0x79c0d081050ce1 0x4f609e81d9020b 0x1474363840d1639 0xa4e16b84ad0e46) (w 0xa8e07880f30ce1 0x134441182cf1635 0x186c49786c71526 0xff458a42e58c32)) (q (w 0x208c1868b1b10ea 0x12b4172814700e6 0x218c08880530e96 0xa5c2e387890412) (w 0x16345038ca91582 0x30e443587cf13a2 0x68c0cc885d041e 0x7640f3818504ca))))) (q (q (q (q (w 0x33c09e81050006 0x4162d980c38186 0x98a0a3ca6915bd 0x84406941e781ca) (w 0xbe61158a2e85cb 0x1c3a1a3cd270d95 0x8ac68b835591da 0xc5e18b850686d3)) (q (w 0xe5e06485a702f2 0x4944f7887915c5 0xfa60588b2c87bb 0xea215c0d70e29) (w 0x6e445c452d80e2 0x16ce05b8df48a63 0x158a2dcc4890069 0x209a2edc0e511fa))) (q (q (w 0x3da312c845177a 0x255a336c4351a86 0x36e441446839982 0x3304069801b0efe) (w 0x29cc72580f702ae 0x32cc6438e1d07ca 0x21c045804b15ea 0x13c4394820f0432)) (q (w 0x8e410f85a90b02 0x257401180690466 0xff45ad8e1c87cb 0x12c07b8ae913ae) (w 0x8640f980870216 0x8cc11c8729041e 0xf944ae802304ca 0xf24336868289e3)))) (q (q (q (w 0x395c03480cf0466 0x8e401183e509e2 0x854108872887cb 0x155c5f642118466) (w 0x13c64cd8956842b 0x1cb43a08ad30e95 0xa72341c0711ad6 0x252c41e468d961a)) (q (w 0x1a4658788288d1f 0xa4e4148293107d 0x2d2c30c840d17fd 0x1d041dc8071029a) (w 0x1d2a351c8290ec2 0x1dac41985fd0db2 0x34c351801b0bb2 0x3cc35780cf043e))) (q (q (w 0x36244ae8bc301d6 0x209a364c2390466 0x1b66435874f1352 0x2c0c5fc8ae916b5) (w 0x5540958281000e 0x99411982390d5e 0x362401580f301d6 0xd32003c6c912ba)) (q (w 0x15345ce40eb868a 0x2bf422180f68257 0x2bd43e98cb2869b 0x8cc73685608d5f) (w 0x25822b0c95d0422 0x1a42364c371094e 0x17f442046918d1e 0x34c4ae8c0c8bfb)))))) (q (q (q (q (q (w 0x1ebe70588628f57 0x1ebc5af8e0b107d 0x176400d47af80fe 0x1f366608bb28f8b) (w 0x10343e689f51031 0x33c22f8af50b52 0x1f362b08cc10f56 0x16a408683e10199)) (q (w 0x8cc11c86af0286 0x4361198e1e819b 0x172c448840109c9 0x2eec4f4894c8d5f) (w 0x5223e8c07f0f5e 0x209c08c8c190c2e 0x16044b187d10ef6 0x139c067888b0b52))) (q (q (w 0x330400d88188c2f 0xa7408889630f5e 0x139c30b84e50b8e 0x185e00186af03aa) (w 0x185c44885c70d19 0x75466085ed019e 0x33230bc003095e 0x2c0c30b812900c2)) (q (w 0x8cc3e6810d0e52 0x25742b0800704ca 0x77c34640618f56 0x33c66080610b62) (w 0x19b2030c561000e 0xea452040cd8792 0x2bd42b0815701ee 0x3342d48cb3058e)))) (q (q (q (w 0x8cc003800300c2 0x25dc1e240618472 0x43633685a8819b 0xea63298c511081) (w 0xf165ba8b871365 0x315c4b18a291089 0x16a45be801b0b02 0x42c6678cc101a6)) (q (w 0xf1407b815102ae 0xc2f681bd1606 0xf945e180610ac2 0x8cc132800712ba) (w 0x265457540078472 0x1862e585c903be 0x9ac0ac81bb18d5 0x122401a848b0596))) (q (q (w 0x8cc2f680070466 0x36944a48b028597 0xb2e16581d90106 0x8cc041895d18b1) (w 0x9ac73681aa878b 0x25c400180070466 0x8cc16583c507cb 0x8cc1f242cb8b96)) (q (w 0x229424e83a6878b 0x172c16282c90b4a 0xb1410c898c858b 0xb161658007078a) (w 0x8cc48d81a315f5 0xf16003826a874f 0x1c1e2895d1bdd 0x342c287862687cb))))) (q (q (q (q (w 0x8046f986430be6 0xa7408880d3175a 0x6ac2f684d300c2 0xc2e48233030a) (w 0x248c0ea81770596 0x9ac16283a707ca 0x37bc1354061800e 0x1c119872912e2)) (q (w 0x69c00d87a48357 0x18413580d31982 0x8e400382191c3a 0x2d2a030c20f02ee) (w 0x6c3b088290d06 0xd460a821901a6 0x186030836d041e 0x1d042458ac91031))) (q (q (w 0x34c088801b00c2 0x83c10c86a91982 0x1d0411e826a80c3 0x8cc00d8ce30372) (w 0x34ea0eac36d00c2 0x230211ec6eb11be 0x2a341ca884909d2 0x12fc42a883b001e)) (q (w 0x246423c8213027a 0x18411981d501a6 0x6c529413d86da 0x4f410d821719c6) (w 0x4f61b680610466 0x4f42c88b7f0355 0x6646ef406180c2 0x27f40ba413d8dee)))) (q (q (q (w 0x377c4ad8c6f03be 0x16445bf813d0b92 0x7540bc8ddc83ab 0x172448f826914f6) (w 0x6a0efc06104ce 0x1e943c886750bae 0x247c0ef8dc513fa 0x18453d82690b92)) (q (w 0x99c2e4891f027a 0x10a43e5413d80c2 0x215441d85d70036 0x77c03085c9027a) (w 0x194c472814c80c3 0x4f64e4808300d2 0x20d460a89e50e55 0x4945b188250916))) (q (q (w 0x11940a8874d0eda 0x21b41b680611002 0x214c1b684b083bf 0x21b423287b51026) (w 0x77c03088010f16 0xe0c20a8a6a83bf 0x85c4288ce113ea 0x46c3dd84651bbe)) (q (w 0x20ac258877c858b 0x3382165c8070f3e 0xe9e24582170ca6 0xe9c0928bc70595) (w 0xb2e0ef836d02a2 0x49445e8b630e59 0x27d42138c0b0916 0x34c16581df06da)))))))) (q (q (q (q (q (q (w 0xf9606c88368597 0xe4c41389e10916 0x1d3c49c81251416 0x258c0a8876f172a) (w 0xb2e1b682cb08ca 0x13a44968c410ff5 0x10a65d8807309ce 0x1ffc2148d0313e1)) (q (w 0x54410b87590e72 0x1ae42f886b30d2e 0xb2c4018465092a 0x18406981df06da) (w 0x292c60085428853 0xab44f881b70676 0xedc2cf859b0b7a 0x116c2c182d50772))) (q (q (w 0x10a43bb84810232 0x1e5c3f782c5047e 0x1ad448a86b30d4a 0x119424a86b7110a) (w 0x77c1b682cb1006 0xb9a162c06101a6 0x200c23282c5074e 0x18406981df0596)) (q (w 0xb2e10780d2858b 0xb16069820f0589 0x210a16ac48b1051 0x81457f8349028e) (w 0x17c40fa826b04d2 0x12cc4228cc11a22 0x21042e585c9107a 0x1abc29784ae828f)))) (q (q (q (w 0x2e2c5b5848b009e 0xa3c0df820d147a 0x1c3c3bf8151024a 0x211443f861911d6) (w 0x2db4669821f019e 0x85c0a381a3197e 0x172c2e4821319c6 0x51e03087f5041e)) (q (w 0x26c44e484af1519 0x33040fa42e78346 0x7d610b80610fea 0x30f442189411169) (w 0x85c126883d1082 0x338c0fa826916da 0x83c0a385330426 0x1bcc0cf873a828f))) (q (q (w 0xd242e287230be2 0x12cc0ef8959040a 0x87c10b824d187a 0x1724135826916da) (w 0x67e0a3820f0b96 0x77e0a381f90589 0x17f461487bf1a21 0x1dda0faccc11b62)) (q (w 0x1d6435281510902 0xe5469d837f0d66 0x200c39c87f30772 0x5440fa433b8ffe) (w 0x330438e88a317a6 0xe4c6fe873e83eb 0x7d666081f5072a 0x20cc1dc846515dd))))) (q (q (q (q (w 0x330419d81f51272 0x33c0a381f900c2 0x1c520fac19f042e 0x1194532433b9982) (w 0x200c39c87f10ffa 0x12cc10283490676 0x7d424583fb1362 0x1842e585c91982)) (q (w 0x77c10b8147041e 0x12320efc19f019e 0x42c0ba82e70106 0x67c0bc88bf01de) (w 0x77c0d1821719a6 0x120c024814281df 0x5d428582e70096 0xfec07989471362))) (q (q (w 0x3bc0ac81f50802 0x32fc66982170496 0x5e40cf81df0346 0x2dfc1098dde81df) (w 0x83c0fc82c50b22 0x377a077c0ef028e 0x16445bf80611896 0x206406c82d4828f)) (q (w 0x35ea0cfcd8310fe 0x67c0efc61d11ee 0x1fd403880350ec2 0x1d0403080ef01a6) (w 0x51e10c814683eb 0x6141008d090c85 0x1ffc3a58c2300e2 0x34c0fa87c5028e)))) (q (q (q (w 0x1fd20a3c06101de 0x1c52162c0d307d6 0xb14245882901b2 0x18840cf42c58fea) (w 0x7d41b6801a85ab 0x51e07780d3028e 0x1a420fac36d05a9 0x16a4522840d043e)) (q (w 0x20a406c81f51a82 0x34c3fa87610f8e 0x51c2458179006a 0x1d3a0fac06101de) (w 0x279c64b82d580e2 0x200c3b788371caa 0x7d400d85d310ce 0x3bc01a80d30916))) (q (q (w 0x325c5ac41f580c2 0x310c433880300fe 0x184069801b0ba6 0x325c0cf42e781de) (w 0x1d8441f881900fe 0x18406982e70fea 0x67e0fa80ef006a 0x31542a284fb1c21)) (q (w 0x172c2db83fb15fa 0x17240c0817d02f2 0x10345f2883683eb 0x1dbc72a85b703ea) (w 0x34c00d85d306da 0x67c0a38179006a 0x149a0fac06101de 0x35042d384b30ade)))))) (q (q (q (q (w 0xb9e0be85cb0b92 0xd43b080610589 0x1f1c173836d01de 0x184077814703ea) (w 0x3bc717419f833e 0x7d60cf8147828e 0xc32162c38706bd 0x1462ae80511292)) (q (w 0xb9e0858caf0d91 0x257c58a80f911ad 0xa40d1820905ce 0x1a4c629430d81fa) (w 0x664640433b862a 0xd261358269041e 0xd7e0bb8a811c39 0x285470e84d70bd9))) (q (q (w 0x5de0bb835f0b8e 0x664126820f1c65 0x16441358269187a 0x33c372435f81fa) (w 0x2e9445943a786be 0x3f44ae88d712be 0x32f418643eb8aba 0x824064858d07d6)) (q (w 0x9940d18c39040a 0xc362ae80fd0052 0x1574364802b05cd 0xb9c0118b1285cf) (w 0x99c61180b31362 0xd7c1d380fd061a 0xdcc1a2837085cf 0x169c26b86c8861b)))) (q (q (q (w 0x253a1a2c0fd0b52 0x1c6c1678a231ad6 0x34c20683df0d92 0x15a4638435f819e) (w 0x226c46186e10be6 0x5540ab8a73074f 0xdd416683af07b6 0x13fc26b8371061a)) (q (w 0xd141af895f09ce 0x61407e895d0ad6 0x1564510434584ca 0x33c4a7435f8052) (w 0x34c1d7c069030a 0x28321a2c35f068a 0x7b43a7435586aa 0xac459435f9672))) (w 0x16a4086843f004a 0x308a086c5c712a6 0xd161a283db9c5e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1121499123834839191),(5,1026919682631073931),(6,1026919682631073939),(7,98967590600720),(13,100613904670767),(15,487301631484064890391735115939970007236679),(16,1080934836585889873),(18,12282093703),(26,123160269013145),(29,25841342038030),(38,136905372737722),(40,4503224832916148438477140569186438),(48,123160269119671),(51,16712081633),(69,13825851535),(70,117659959230615),(71,104580274723929877732098074),(76,563003285104451606),(77,16617236399593237087901235419493253126),(79,9187559539074313674926),(83,16617236416925606785221221818539524102),(85,127242468005662085500534803),(97,1080966727188471920),(100,9187559539074246566068),(101,14362787926),(102,16711835794),(105,1425454),(115,100617461899411),(116,70375254450201),(117,1126029113486319786),(119,123160269086895),(124,136903627759817),(125,14020088512500718198876),(126,136354341511296),(127,74961665921321318558793817),(130,9261346517567906635888),(134,341684873234937552577052293068507378278546),(138,235851083235354),(141,102266863739049),(149,1121528813870399654),(150,12483526811),(151,1026944424327389391),(152,12483518599),(158,4868360189591494583719764320550934),(160,136355549790391),(163,131956429545655),(167,856757880894989669439354650646),(169,131956496654414),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(183,14905419600110310195234),(184,614090803816416128954730102918),(185,95117554827398),(186,99515601338502),(187,338961118796338234721532847122824067129511),(193,67133518578305132504567109716080394274),(196,2089335797133173826439968242941962),(202,10847144907794660253702),(203,1071983720075288745),(205,1121523315976298665),(206,1026919682631073959),(207,132506185359543),(212,69823804979453883109982342),(213,9187505472239016763564),(214,1035927981128999046),(215,1035927981531652230),(217,9150666051479267893455),(218,7302553858654636807934968194465862),(231,10994520702001000833034),(232,10994736874783114616842),(234,5050872169090821565191868285902982),(235,123623216890473809235386382),(238,72544220182542367950495883),(239,10589268868457367461902),(240,837765199746654346),(241,4827792911128909064962135377150123),(242,1053937981860438154),(243,1396163716932059174),(246,25841342005265),(250,15034212535),(251,9224425981983864504492),(264,8892357567059663937711),(266,9224430507025579335855),(272,21270183481367067735327128900281384994),(276,71032620078056829302931594),(280,11289668611578937106450),(285,116010692018355),(286,1661896989560545297),(295,1080962878159519873),(310,1040432131183337622),(316,4464503894949889228814),(317,75263934269716972233416833),(318,247605237042488134778759692312),(320,2039977),(322,12282282035),(323,104580717400733504317603866),(324,319426313015558203060095672334),(326,1035937327380496551),(329,5050899414955393174931683427344406),(337,8855405529915917942896),(350,13208332681419164295238),(351,14794739153262386675778),(354,12322933991431280402446),(357,1417262),(362,8321884175),(366,10552618559841856249873),(367,12027664488512367419398),(368,12027736546106405347334),(369,12027736550504451858438),(370,16174653486),(371,72543740369016625273241678),(372,9187519002281500024982),(375,8781690634858376061063),(376,1040455773166362759),(378,1121528813870391511),(380,576493191587774490),(384,8486466157486550253656),(390,8781650092016235233422),(393,71939277558301698171519143),(394,9187491977930661314694),(395,1080992019110371496),(397,247613398214211335395356065798),(402,190222692925451),(403,12175328513094859710474),(407,1974318),(409,68725315444750),(412,32040150150964174559526958),(413,5050884559977448754054768027164818),(416,8855401011471407095822),(418,594278321877760960534213222528),(419,562995037089275929),(420,1026923531660026006),(421,614091105937186065674684440776),(422,75264044963701557141061766),(423,16644964481),(426,562982392370012182),(431,1053944575707963414),(433,1288131758479343630),(435,9261387053816065310918),(436,562982392705556505),(437,936862535504150670),(438,16644833409),(444,123314603015258981840576578),(445,10330568541175852204040),(447,4722803379867624874006),(457,62128917291089),(459,75264635363109005356908727),(463,5050916749743495842775906939207887),(465,1085492869623087313),(466,596759038545229556967463575567),(467,594275903251223355145723904080),(468,131956429406289),(469,131956429430990),(470,10552573523844911292438),(471,91819355529263),(473,247614305056154502556540813318),(481,122060220260487),(482,1121499123834839206),(484,16443449524),(487,112443752373287389384572978),(488,1040450275608486038),(490,124523639479311455545344020),(491,8855450587356695478418),(493,1080966177432649894),(494,4827763193615756921965834582581270),(498,117656065875991),(500,137451504066707),(506,71939498959767378251604110),(507,71939498950755776856178823),(515,563016477834625053),(524,1288072928096919569),(528,118210050842771),(533,70372704051225),(540,8523422700980246069390),(544,2535581007851665260734022372622370),(545,1121521666105114777),(548,136905372664009),(550,13208413748962376736809),(551,508965587066789905),(570,123314123386407213708361757),(572,1026943323137826991),(573,10552551020138882097206),(576,190223900885021),(577,15034196169),(578,14832705692),(585,316950433453554853059289120856),(594,114860719424489438734409757),(599,1917155),(600,316942876781630433856757973021),(601,1884387),(602,136355079839911),(620,123314123386405015691821122),(623,68725986951197),(624,127558852591782),(625,74054971570132142487961751),(632,1008876691718004758),(635,13282160193960348811304),(636,891425031574052344718489354278),(638,1085496168560664777),(640,16711999657),(643,1080992019110232232),(644,252231819058159630),(651,576520133112619050),(652,576529478961520719),(654,4722830402015615115286),(659,619041959436878880846095171756),(660,544983385614000142),(662,25841342038033),(664,1058448728514699406),(667,1040456870799007919),(675,130307833176236),(676,594283158614255257109002551466),(680,137455128527023),(689,157236001693710),(693,126456119574702),(694,1540287703248658454),(699,13208332673172088709158),(707,14942159963120948363279),(709,122608097312922),(711,16443408564),(713,819750800968704143),(714,157234122432526),(722,16711983320),(725,136904768684149),(727,125909182128248),(729,98416760938639),(730,911196413096869513852649005153),(732,122609439457433),(737,940906974040069925068044091452),(738,3473536),(749,391858252256043022),(750,14351864145614343323654),(751,37783212016548400826384464),(752,14499438098204019736582),(753,14647012050793696149510),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,16712007860),(759,3449143),(761,3514655),(762,3547451),(763,16711917781),(764,14499591230488700059682),(765,1004403330808291375),(769,3481873),(770,10134487054),(774,3449113),(775,3514649),(776,3547417),(777,3416349),(778,68917073752787110309036239),(783,7785422279210133422183),(784,2351232),(785,14794739135668052885538),(786,100953571006976258510241806),(787,3539072),(788,3187043),(789,3187015),(790,70376529477682),(791,3186983),(793,247605539200129040543652315146),(796,10552551005845767970844),(797,3383599),(798,136905574064351),(799,31131869222130632009891854),(800,157235464552465),(802,38689795660247136815333390),(803,3186995),(804,8523373161384344993938),(805,131951596937240),(808,3547447),(809,131955220553809),(811,1558298802887548957),(812,20771479616320841815933116225465679906),(813,8634085150470546735193),(814,13872496542762679066649),(817,3350845),(818,1035908187906162790),(819,14647165200672710262850),(820,2028448957264014187361744988487686),(821,3318087),(823,14942313105852063088706),(824,1080944184179867760),(825,15052993570294320398402),(826,1116972981198831736),(828,1053922586415644778),(830,262473514573395310948597170203),(832,132503366434870),(834,2068998919981883390543564107759622),(835,3800425643785501401102),(836,576527280542384216),(837,3514703),(839,1053968771675086944),(842,8389402712),(844,2842967),(845,4722803382616941322262),(846,563008782595235854),(847,3514711),(849,616561847305908859604509777942),(850,3383643),(851,157785422118938),(853,549710667369743574252695142414),(854,3514715),(856,8389402704),(861,137454725873839),(862,8302034751047790600395),(864,8781650092566124257351),(865,123709420912663),(866,8523368657784717566090),(867,3449191),(868,72544330826975264409960590),(869,157233853997081),(874,3416427),(875,3481963),(876,1080977168588685338),(877,8412539555310954938488),(878,8486340044054479618216),(879,4722758341122505392198),(881,71939277558301695017074823),(883,8191286724913870004366),(884,1558296054108479517),(886,453124744174109427752042356753),(887,8781650092015765012561),(888,3039591),(889,3449203),(896,69823657410009292784877702),(898,8670987641421523443850),(899,1040432130981625870),(900,614091106047884545614090428616),(902,614091106047884545614090436808),(903,1414199006430904349),(905,563013732679901244),(906,8590417942),(907,137454725898447),(908,1558293301570953227),(909,69823878775441777262977166),(910,70375254491216),(911,24763654166),(912,68727597662268),(913,3440768),(914,616566986126441793166385987784),(915,576517383058546767),(916,1026919683100868776),(917,157236001726489),(921,2454431560583041301546289728946210),(925,111834788980406327463247922),(953,1558286154745438227),(967,481935742965358609),(970,819735405792378934),(972,837749804301860922),(974,927821796849270862),(976,963869287847886934),(978,1008886590141939808),(985,70374918905882),(987,68727060914256),(989,98967590600828),(990,100067235512335),(993,116009685147786),(996,1126002722925133963),(999,1080962878159519856),(1002,24830951459),(1046,14315123807345938333762),(1079,1666390692912095282),(1080,69521425950597084236365958),(1081,1026940026280878283),(1083,3383583),(1085,122407908650548009959440401),(1086,596759038434535576228230414534),(1087,19193618454),(1088,111833238917905952692355122),(1089,827011049595584393299989028878),(1091,123314123386405014953541657),(1092,123157785346075),(1093,119310837670039),(1094,1026940026482163865),(1095,9261387053816064991401),(1096,71939609680763667063554182),(1098,123709488226505),(1099,7896044216647773003834),(1100,136905305686190),(1101,3383424),(1103,576527280542253112),(1104,1103508916796055759),(1105,70375254458448),(1106,132507124932816),(1107,3481959),(1108,576519583088295974),(1109,126450682683407),(1110,94908277736062059536826418),(1111,614090803816416130059610947782),(1112,8781623074816718921863),(1113,589328375662890811123247399054),(1115,3547423),(1116,1058448728514674830),(1117,1360143716006092842),(1121,3506304),(1122,211692274780913678),(1123,157236001726519),(1124,824229104579993626),(1125,19193618446),(1126,1360145915297783822),(1127,1058448728716075162),(1129,157233853964302),(1130,8892402629997261234383),(1131,4726370957172189611122971573862534),(1132,136904768675993),(1133,188022327394326),(1135,3514721),(1136,3481935),(1137,2744448),(1139,132506923548859),(1140,194069976989770),(1141,3416379),(1143,70374582886425),(1144,80273610948732),(1145,594245071879327059109264850984),(1146,1040449725382910154),(1147,3481903),(1148,2810167),(1149,3449175),(1151,6775072594436338523269585936179214),(1152,252231819058167830),(1154,1292565532339650582),(1156,2482304),(1157,70371898605582),(1158,3547439),(1159,238047421841422),(1160,9150593984536427307062),(1161,316943783475977141976411267094),(1162,3416445),(1163,136905573982361),(1164,12080611374),(1166,137454927225047),(1167,137451504287917),(1168,9187564042675887202478),(1170,118209782390931),(1171,1414163272303042586),(1172,137454725947614),(1173,549710667370013839713461534871),(1175,3416411),(1176,8264843954948099588122),(1177,1121524408642306150),(1178,5030634339837354449519372133859535),(1179,136351925075995),(1180,8322416686),(1181,86744596985428897320542222),(1182,3210093800231058743313),(1183,1117024664621293736),(1185,71939277558301698171453574),(1190,123155772080155),(1191,25841073569806),(1192,999917329071677587),(1193,134702658117778),(1194,1035930179346415643),(1195,8590114830),(1196,136355549806721),(1197,1126002723462226090),(1198,2040037),(1201,15033663581),(1202,71032915298039396788994255),(1203,131956429463761),(1204,94905289007684416478355482),(1205,12987624833859011477601),(1206,589330189051575189372006416522),(1209,137451504222259),(1210,47833722314781),(1212,16616688715103144019930474951534026758),(1213,2170465435547780508135207559380998),(1214,13872528070708245995576),(1215,13208332681418425950255),(1216,3416435),(1218,71939720181062681064751242),(1219,1396148323836420118),(1220,9150639005139001606187),(1221,1085492868750647503),(1223,14020088509751603503133),(1224,16107184225),(1225,75566719221530528958480554),(1226,9224444022773874122891),(1227,8302012232500166361208),(1228,1666385743700254775),(1230,8855491099955487432747),(1231,9187559539076595646664),(1232,136353267228750),(1233,1085491220020134095),(1234,14020088508102268911676),(1235,1076474122610204806),(1237,69521425950599287017750671),(1238,69521425950599287017750662),(1239,1657393389933256784),(1240,1121515066753458342),(1242,999917328870465671),(1243,614091106047893552814687387848),(1244,1026944424662982860),(1245,137455128527055),(1246,7600743172038122463310),(1247,1121521666642092236),(1248,1026940026280837319),(1249,1026942225236975816),(1250,16711876713),(1251,14832787602),(1252,1058442130840731787),(1253,233649375363086),(1254,1855553422804918349),(1255,67133275189388981916361330632406958114),(1257,1130521717258764434),(1258,1013431975908450393),(1259,131404190269594),(1260,963872585308356635),(1261,932341341542989959),(1262,1585329197751664657),(1263,71939277553793147855814795),(1265,100059182391311),(1267,157236001456153),(1269,15235342503),(1270,8892389116998885998797),(1273,68727597629496),(1274,70375254491224),(1275,70374918864922),(1276,576519582350196815),(1277,68725986967626),(1278,842268799373861011),(1279,9187491980683735875734),(1280,252231819058135054),(1281,13356005721448725102666),(1282,589330491504476600754578792618),(1283,1126034609567867050),(1284,13577312604388730871887),(1286,157234122432534),(1287,1040449725517127830),(1288,1558314197057093658),(1289,932341341543014542),(1290,71939277558301698171453607),(1292,4722803382616941281306),(1293,70374046162970),(1294,262466865186225991416331452422),(1295,1585333595798102089),(1297,576509136654090262),(1298,3408000),(1299,355825057190330382),(1300,576529479565672540),(1301,576509136654090295),(1302,576493741612089370),(1304,1585337444088799309),(1305,616566986126441793166587379918),(1307,1582191371073917348503010435743750),(1308,576490992228941846),(1309,131955220815950),(1310,8781474434036232544391),(1313,544999334170386520),(1314,1035928531555958952),(1315,157236001693722),(1316,1071950180943773742),(1317,2535600816102142132265419658395682),(1318,9039904513996642246806),(1319,13208413754460270772294),(1320,72544146395566073649102998),(1322,136904701575337),(1323,9187564043226314096814),(1324,123615100178949695544049670),(1325,12766200854581727166518),(1326,972895727079022663),(1327,1080992019110232231),(1328,190221686227003),(1329,1116992771535577142),(1331,569514986882342018429739950214),(1332,8855491120847081283680),(1334,157786093273114),(1335,13356005721448725102671),(1336,247614002861602096447494873094),(1337,1040450275608510671),(1338,1121528814205984976),(1339,157235464585233),(1340,1823994135250690054),(1342,360331405596770321),(1343,508960090381549647),(1344,137454457438415),(1345,137455128600798),(1346,71939720343210412343918790),(1347,8855364996965891448886),(1349,1666400589724794962),(1350,74962256293718160435437736),(1351,123623216985055448723996682),(1352,2842752),(1355,7627077366491404415415201427030088),(1356,360331405865205777),(1357,190225914150986),(1358,12766200854577834328090),(1359,12215181455),(1360,1040449725315375251),(1361,4722911482202137485337),(1362,247606446115881703097323814922),(1363,8590147606),(1364,9187564043223428407462),(1365,12322888955985366491143),(1366,856684733725530249477381898246),(1367,129205167055002),(1368,67103352950425747367018579),(1369,1666468765820928050),(1370,136905372786904),(1371,4722929496602325114972),(1372,70374582853646),(1373,1121528814004265138),(1374,563012083009781840),(1375,9187482970184066965658),(1376,129207515963567),(1377,8590172174),(1378,3947963563176689319950),(1379,13577925168706454691948),(1380,70374045990929),(1381,576529479901216860),(1382,1657391190909780009),(1383,114852675792886373922201692),(1384,999917878962192582),(1386,130857656107195),(1387,8322146319),(1388,222108463186019),(1389,8892402628897749467339),(1390,74962256325246109491724454),(1391,1657391190910009447),(1392,8523395679932774531207),(1394,1071984270166999111),(1395,12618036865563303231567),(1397,129205167014042),(1398,999917878961135639),(1400,13652184952591946137682),(1403,71939646596776408078729384),(1404,16712106073),(1405,1121528264047100071),(1406,1121521666105204940),(1407,1121528264047091879),(1408,1711436585662947388),(1410,576522881220673615),(1412,70376529608786),(1413,1612416766616059942),(1416,136905372663977),(1418,9187559539076260069576),(1419,190229135376410),(1420,1013428677844304070),(1421,71939277553795349765021835),(1424,9187564043225576104141),(1425,3039360),(1426,12766074726300544286798),(1427,1044962122311327951),(1428,8781650092015765012555),(1429,5071191731404532654955720512716942),(1431,1932092074401251350),(1432,69520872399639044158505094),(1433,190221686292539),(1434,136903694917813),(1435,262466865186225991416331493382),(1436,1053944575707963435),(1437,62568515887658852229988495),(1438,112443752373287389384835154),(1439,103375185313602399407554632),(1440,1288072928097067030),(1441,1288072927828451345),(1442,188022394642454),(1443,188022394642502),(1444,8781695141208057569449),(1445,48384350298126),(1446,235851150450710),(1447,128106460790951),(1449,4722830383870988599310),(1451,19193372686),(1452,157242646036494),(1455,508963939007823951),(1456,102258474082319),(1458,134702389682322),(1459,8191327264457341853834),(1460,109416051325434550532440138),(1461,98416425255046),(1462,127005875363990),(1463,8781438389294415822982),(1464,1396148323836420134),(1466,1040455773166624934),(1467,10552226713686711427089),(1468,931005871208085898440947269720),(1469,16711065689),(1470,129207516127419),(1471,1876088),(1472,8781713157805858963626),(1473,70371898638374),(1474,125908511481958),(1476,29922832695026112912244742),(1478,39549198378518336326204387346869305490),(1479,1071983720074961031),(1480,8781713157805590528043),(1481,136904768651444),(1483,1360187696202768398),(1484,8486511180284925698087),(1485,8892384607900492439694),(1487,12322861933837510909966),(1488,128657693171850),(1489,1711436585998188573),(1491,1292565532004139034),(1492,1130531065322496166),(1493,508950193299996689),(1494,13824811023),(1495,8539466439748039542110470267093014),(1496,13577380161131920351249),(1497,70374046162966),(1498,927843788289327131),(1499,1080966175620202523),(1500,12987084357369814777885),(1501,131951865233435),(1502,12322934001327489499150),(1503,163425616307353245215308726278),(1504,1117021358502240355),(1505,1026919683100893330),(1506,1002761658176755697778466242579),(1508,6899902037667010003090),(1509,842269349062525062),(1510,1071983720075149383),(1512,1080977166776803345),(1513,10469777501),(1514,136123913954110099019494177768791812939782),(1515,134704335896755),(1516,1585329197751697487),(1517,1008908581582118970),(1518,1504261104783188038),(1519,1504261104783187982),(1520,172627352576050),(1521,8121131024),(1523,6899902037667010003095),(1524,1035927977034801206),(1525,8412557566959477219471),(1527,67103352950441142543122578),(1528,1121530463741853863),(1529,6899906540167461265536),(1530,166037933047822),(1531,1121518367436062921),(1533,576519581544865806),(1534,231453774987314),(1536,1558304301116940314),(1538,1558363132640067662),(1539,563012083009732650),(1540,70376328364136),(1543,1612347497450889254),(1544,71939720343209862184943754),(1545,190221350682650),(1546,1117015867252736089),(1547,128651182596171),(1549,1932103070188691482),(1550,75263823598275122662138006),(1551,1035927973007777808),(1552,16443400338),(1553,102266863780006),(1554,1085491219280551951),(1555,113258019954769),(1557,927841582420713487),(1558,85768417288208),(1559,927827291655512092),(1560,13208337187767973437478),(1561,1126030764498788558),(1562,8523395679932774555783),(1563,11677589519),(1564,9187577558970112794791),(1565,3800421136337515782161),(1566,9187577558970112794774),(1567,16846184619),(1569,123159127793742),(1570,1117019159747502185),(1571,184171888844814),(1572,10035389107500035932167),(1574,12483748009),(1575,109416642166234889975349290),(1576,1008919573812740177),(1578,1121523862846480534),(1579,1080992568462647392),(1580,1071982067720773774),(1581,1000289707918863523600560095266),(1582,1116991675178483832),(1583,7600900817820719300686),(1584,563012083009576977),(1587,1630361895557521450),(1588,45084943278094),(1590,1288072927828631577),(1591,9224425981984200106158),(1593,1071985919031697595),(1594,203417436569687),(1595,563016479713501209),(1596,1000293334364073782189368819741),(1597,16644874357),(1598,1116991675178483829),(1599,124806650757288),(1600,8412557571359201657000),(1601,123155570753563),(1602,8412526040113757872262),(1603,16443400372),(1604,131949516464240),(1605,594279229125663119300871438534),(1606,1116978477884440669),(1608,1126011519823593628),(1609,166040080605226),(1610,113643749955257346237980728),(1612,68010268680527966804066318),(1613,137454457438383),(1614,15089733908563463725062),(1615,123615100178949695544115210),(1616,1010189298486272970121208676377),(1617,12987084350772745043985),(1618,157233317068817),(1619,8855473083357954695207),(1620,6899906541816393212043),(1622,8412557571358731853959),(1624,1540297598852866070),(1626,231453036691478),(1627,102816619511955),(1628,136904768757983),(1629,9224453031623000866986),(1630,118209782366355),(1631,127005875388591),(1632,16107962497),(1633,576504187979350030),(1634,67708074123674889355853998),(1635,157242646298646),(1636,8590417934),(1637,70374046261265),(1638,1026919682631098536),(1639,14966702233),(1642,157233317101585),(1643,1008919573410086987),(1644,72846340961487379959759016),(1645,75264524642109965081100456),(1646,117657945169943),(1647,8633913996085943459883),(1649,1008905284121591904),(1651,12483526683),(1652,963872585039691799),(1653,117659959230487),(1654,32438747480078),(1655,1035926881885814886),(1656,1630361895893065770),(1657,123707540848664),(1658,463901001343221774),(1659,463901001343221777),(1660,1040445325121503367),(1661,1053874751552184335),(1662,29059309594),(1664,32438747480081),(1669,157240632770607),(1673,1504245711217672239),(1674,1396163716999208998),(1677,122408351372412926619615298),(1678,43433863725078),(1681,8486466127797655748697),(1682,157235464757270),(1684,1288077325338091537),(1685,123315045737123898500644930),(1686,1010195646232350740450671951938),(1687,1126002723327787155),(1688,10847144907794660253719),(1689,9150666055327894225062),(1690,123617129618052973334986786),(1692,1914089222441812010),(1693,1585335795895246865),(1694,13577366654731688960103),(1695,14351864159359312551942),(1696,136905574195431),(1697,136905574064281),(1698,100949475365900790123339790),(1699,188030850195478),(1700,14351864157160289263626),(1702,576514084792033297),(1703,1396207697397170198),(1709,576493741612130330),(1710,13872496542763753201720),(1712,1384494),(1713,157233853874183),(1715,11437526291494759424041),(1716,767614100285683728870908674075),(1719,503638508511075218679651362702857299361826),(1720,16040910894),(1721,563012083009773610),(1726,576519582752784426),(1727,576519583088328746),(1729,157235464855599),(1730,10035389104202037993486),(1731,9187564045425673273569),(1733,83571004842008),(1735,1666400589724704818),(1736,136347495702621),(1737,1585337445967994968),(1738,70376529518642),(1739,129208120230075),(1740,9597616150),(1741,25841073569809),(1742,188022327369750),(1743,70374583099418),(1744,188031051685910),(1746,932341341543014539),(1750,70374045958161),(1751,190223900925981),(1752,963853891463290969),(1756,522465388886466574),(1758,85765061312527),(1761,12987084355170791555159),(1765,4722803380417850695709),(1766,8412526040113757782171),(1767,131948911910927),(1768,1004405533523198098),(1769,576517380843626510),(1775,1026921332435419304),(1777,157242646298638),(1778,83021718478895),(1779,1004405533456105642),(1782,100067572031634),(1784,6510321680),(1787,68916999808162835327156380),(1790,576514084792098875),(1791,1080992567254687822),(1794,4722848400468722704410),(1797,481935742965334030),(1798,1693423836756484184),(1799,927843781712404495),(1804,70375254368282),(1807,16711581865),(1808,100062068408374),(1809,102266795638811),(1810,9187564041576375812300),(1812,262473514573408822846990909467),(1814,166029410197518),(1815,16107610286),(1820,128649974784093),(1821,7018496130287487845545319216676890),(1822,576529479901134930),(1823,93700975234437208313479190),(1826,128653128974364),(1827,125356406562984),(1828,13208350699117684908079),(1829,990887036314665108),(1832,113252852088854),(1834,12483264539),(1835,16712081577),(1836,157242645405718),(1847,136904768413846),(1848,113258287980582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2485004 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc07e895d0219 0x7f467d8200821b 0x3f421a8c1c83fb 0x1ce46748d9a87d7) (w 0x1d44694877c87f7 0x24240fe44018e5e 0xd14135818501a6 0x9ac0c280d307f6)) (q (w 0x7f61a283eb02ae 0x135c4a18375074d 0xfac0ab815509ce 0x2bfc73781a70aaa) (w 0xd1413581fd04d2 0x1c448541fd81fa 0x9ac0c281fd0e82 0x7f6069801b068a))) (q (q (w 0x1dec5d681df0b29 0x6c40c87f102aa 0x38bc17380d303fa 0x7f61a781df85ce) (w 0x11c453084d71651 0x291413483af0bda 0x24bc387821f04ce 0x1c40a5861911d6)) (q (w 0x83c435874b01a6 0x5f40aa8789176e 0x16b2173ccc10ffe 0xa8c46b82f7061e) (w 0x774102820906e2 0x16341348105025e 0x30e40d181a1049a 0xd520eec5cd12ba)))) (q (q (q (w 0x99c135821f019e 0xa8c0ee8e2e8547 0x1f3c0aa878910d6 0x7763ff8cc105ce) (w 0x15742ac8e2f0db9 0x31340ef882303ba 0xca44df41dd83fa 0x12b427388670b5a)) (q (w 0x186c36384d1099e 0xdc41b782cf141a 0x9a409780cf0412 0x6145f88aff0b1a) (w 0x1e34430855d12ba 0x9341cb42e782aa 0x32417382671362 0x26c2173ccc11006))) (q (q (w 0x99c48c80b30676 0x7e417381a316da 0xf6a173ccc112ba 0x187447b8201030a) (w 0x34c0aa807106c6 0x330451d874f05ce 0x77c0fe81dd0ba2 0x24bc1de8b1683bb)) (q (w 0x395430c81891702 0x253c0df81c1038e 0xd7c03881ed16b2 0x215c401874f10c2) (w 0xca457e41df902a 0x6fc41f8b810d46 0x20f403881ed0512 0x77c2e987410fea))))) (q (q (q (q (w 0x8fc2b7804d0216 0x33c10f895d0a9e 0x254c2d385a91a82 0x774133826b0166) (w 0xa14387404d9846 0x1c42ca861911d6 0x173c400874d0f16 0x21820efc36d02aa)) (q (w 0x2ccc4b283bd0312 0x20dc49a845f0946 0x71c067823f04f2 0x8041358c230382) (w 0x153c1d088a519da 0x200c42b881510da 0x24bc3c681570ede 0xd8c30e88f70c32))) (q (q (w 0x7f60aa874f00e2 0x23dc0fe88cd10cd 0x1d3c03883630c3a 0xdb40aa81df1006) (w 0x31742e787ba83fb 0x77402681fc84f3 0x33c08684f0809b 0x13400d826704d6)) (q (w 0x2e32026c1dd1376 0x93462a8d410ae2 0x4362a78265046a 0x153c07b83fd1285) (w 0x7f64ae898b0216 0x8d61b7851f15b5 0x29d40fe8009010e 0x2ad46a0858d1316)))) (q (q (q (w 0x9a42b58abb0052 0x25744dd854f021a 0x257410c819c821b 0x1654200410d821a) (w 0x7f610086430be6 0xfec0fe80690469 0x12d41468b270ae6 0x55c0aa8a1513d6)) (q (w 0x6144dd854f01a6 0x43407e836d0742 0x1360ee80d3009a 0x132086c36d01f9) (w 0x14b2026c1dd0436 0x173c41241fd822e 0x2912132c0fd046b 0x25a410f88211b0e))) (q (q (w 0x165430c88eb115a 0x1dec10d8bb5175a 0x774413826502aa 0x1343f8881d01a6) (w 0x2064621801a850b 0x85c069804d050a 0x24bc602404d83ba 0x5543bd85950c32)) (q (w 0x1fc410b80d3175a 0x1340cf8489090e 0x7740a981f483bb 0x2a0404f404d809a) (w 0x58a0eec061021a 0x32dc14b84d713be 0x5f40f985ed075e 0x99c13481a7043a)))))) (q (q (q (q (q (w 0x30220d3c281013e 0x69c0038e6f09ce 0x2df453481dd0b8e 0x6c4208819108a) (w 0x1840868cc101a6 0x6ac5f941dd809a 0x25740ee820f0692 0x134030810d1982)) (q (w 0x3dc5fb8b1483bb 0x81465b8315019a 0x6840d18c850b1a 0x1c13381991872) (w 0x25740ab820f0692 0x54c026814103e7 0x54c0a041f583ba 0xf943b7414183ba))) (q (q (w 0x1d22140c341129e 0x1c43a5874f157a 0x6141ba8281050b 0x39bc135817709ce) (w 0x69c00382330356 0x5540ab895d01a6 0x29cc04f417795aa 0x5dc2108435019a)) (q (w 0x1340a081f51476 0x297a0bbc1dd02a6 0x1c13381a789ae 0x16a4526840317ee) (w 0x108421a80cd0b5a 0x1dac06c88328503 0xdd41428645129e 0xf241f184e70952)))) (q (q (q (w 0x34c717858f0bda 0x205a142c18502ae 0x2854728875d01b2 0x16a42d384d7094e) (w 0x34c0c2828517e2 0x5dc0fa8ad502ae 0x7740a981410502 0xf141334177809a)) (q (w 0x2bfc26a8e6e8503 0x5041408177000e 0x2df40fb4007809a 0x247c13480cf1ca2) (w 0x54c0bb85c7000e 0x6140ee81f501a6 0x1e02681410502 0x13f418a810b09c5))) (q (q (w 0x27f455a8d4106ce 0x85c2b58c6f095e 0x395c64281d511ce 0x8640d58cad04d2) (w 0x1c026895d0502 0x2d2a0bbc10d0283 0x1dbc41b80710836 0x9920eac86d0e9e)) (q (w 0x77600381411376 0x1c0ee89bb104d 0x253c1d280f683bb 0x61465680cf13fa) (w 0x8cc13382690ad6 0x3f410c82790302 0x7742e3821b01ef 0x5dc0ab814101a6))))) (q (q (q (q (w 0x1c10b8007009a 0x9a41f48dd082ef 0x122440e85c91902 0x1d720eec04d00c2) (w 0x554667877b18ee 0x172c48e8817041e 0x209c0a088250b92 0x5dc02680610912)) (q (w 0x13410d81dc809b 0x792003c00702ee 0x153c43e404d9bda 0x5de16389ec8283) (w 0x8520eec42d132d 0x174c5dc41e58b62 0x7de2ae8b1a83eb 0x364a10ac5d91945))) (q (q (w 0x156c5a442338ba6 0xa162ec89cc84cb 0x1c02146c8a5136d 0xe8449a42e78916) (w 0xc56160834a861f 0x248219dc55d12d9 0x12c0284341956a 0x14651d85c28097)) (q (w 0x29a1a2c5d1156d 0x175c2da40a78572 0xc5616483148697 0x12a1aac5cf1595) (w 0x1764582404b8006 0x216c32d8912872f 0x1c6c5b343a59042 0x2dd45c782eb0006)))) (q (q (q (w 0x67c08643a78352 0x25640a380fc821b 0x5541b1410d821a 0x55431c877c833f) (w 0x23bc3974363890e 0xd8a1d7c72d0e7e 0x1cc310836396ae 0x5540ab8007075e)) (q (w 0xebe08680fd090e 0xebc1e2c217069d 0x6144ad81de8793 0x3640f68d1d037e) (w 0x173c3b6874d106a 0x121c2e48157000e 0xebc1e480d3021a 0x55c10d8ddf03aa))) (q (q (w 0x43425088a5090e 0xf2406985cb069e 0xebc1a78219075e 0x32343c7886483ab) (w 0x77e436878b0e9a 0x1dbc3c68529106d 0x8641a743c990da 0x11ac33743db875e)) (q (w 0xe04018816f08de 0x4e609c80930122 0x2441c080131559 0xc6402b80590126) (w 0x2f84478813908b6 0x99c135821f01e6 0x180c47b8201030a 0x6fc0e088eb125e))))))) (q (q (q (q (q (q (w 0x67c01d86190c3a 0x1e343a78e551006 0x20543dc88570ede 0x249411f812d02ae) (w 0xf6c0aa821b04f2 0xd3c10b808b01a6 0x4340038353075e 0x23dc5cb870e8077)) (q (w 0x2d5c30c861d11d6 0xec2e7878b1002 0x5541a7821701a6 0x34a01dc3af021a) (w 0x153410d853701ee 0xe42ee82db10c2 0x102c07980f111e2 0x117441683b1077a))) (q (q (w 0x11ac4978381059e 0x186454c8a2708de 0x4645ab83211c16 0x21643c6874f10ce) (w 0x173c40a87b910ae 0x1c01d88e703be 0xd3c086815502ae 0x1d3201dc3af03aa)) (q (w 0x20d202bc74f0b9e 0x5542e7878b0666 0xebc02b80730076 0xec1e48007021a) (w 0x1c1d7805700e6 0xee086815502ae 0x166067894f01a5 0x200a007c073001d)))) (q (q (q (w 0x2a045c8010b9e 0x17242e582291866 0x3c61408c228017 0x1dbc3a783871875) (w 0x1764003884502ae 0x104408340f78ba2 0x2fc32a866f04fe 0x17c4bc85f902de)) (q (w 0x2dfc36d405d80ba 0x41a086c03b0b22 0x89412085e91942 0x36408b82a10516) (w 0x6145fa40c18182 0x200c1408537025b 0x17c02d805d0182 0x23dc04a80930062))) (q (q (w 0xb44475860d0c06 0x186430d861d05b2 0x3641c3814d127a 0x21840ab876f0e9e) (w 0x211440a87b910ae 0x2dfc003825301ee 0x17442ec803b0b22 0x7cc02c84088063)) (q (w 0xa040c28487086a 0xc440d340598076 0x20dc21a85ad00b2 0xec14085d102b2) (w 0x1640ab8cc080b3 0xb3c645840280b3 0x10d408b838714fa 0x20dc3a78803090e))))) (q (q (q (q (w 0x1c1a980591982 0xc42e881330076 0x174456b80068063 0xb743a540318062) (w 0x30c0964059800e 0x2f5202dc03b0502 0x217404a80931556 0x8fc71781a3045e)) (q (w 0x1ec44278811021a 0x6e430181570ed6 0x16c3ff870f0546 0x21ac30c88eb11ee) (w 0x4cc02c861d11c2 0x84003874b00e6 0x1760188cc11322 0x61402e820f17e9))) (q (q (w 0x23dc02d87ff0546 0x1d2c03980590c3a 0xc4099800710d6 0x1e342e887888063) (w 0xc40aa878c80b7 0x330202eccc10ba2 0x1743c480c182aa 0x3c401d40318062)) (q (w 0x36b439f405d9c5e 0x255456440f1800e 0xc4078851d0e8e 0x10d4206800702aa) (w 0x2bfc13540f18076 0xec07880cf04d2 0x33c61883ac81e3 0x9a40c285f3114e)))) (q (q (q (w 0x9344d888c30b8a 0x16a400380310192 0x55401d85ad09ce 0x18141f540f181e2) (w 0x5544ec80f7890e 0x4b600380731592 0x45c099c2a91191 0x4b439781398e9e)) (q (w 0x3c6018815501e2 0x190207bc03101ed 0x3dc67487f31276 0x3c439c87fb00e6) (w 0x4ca078c157000e 0x1e243ff886b176e 0x55401880f101ef 0x55401880f681e3))) (q (q (w 0x4b6273889881ef 0xe1c01880d30dda 0x1c1c003803b01ee 0x1c078803100e6) (w 0x1394291898481e3 0x4e439c40f7947a 0x55401880f10e5e 0x121c55c873e81e3)) (q (w 0x55c39680311b2e 0xa040d18735175a 0x1c1a9803b01e2 0x1c34e87488267) (w 0x1cd45d681330e9e 0x55400383530e5e 0xec07882810346 0xa040d188988267)))))) (q (q (q (q (q (w 0x2ec402c41398076 0x190c31d85f30dc2 0x6140aa80310402 0x2eb409c84e70266) (w 0x3c414081a301a6 0x16600383530076 0x2dfc04f847903e5 0x164078803b0b22)) (q (w 0xc41a98e7080b3 0x27e0c2800701a6 0x3c601d8aff1489 0xec078817915f5) (w 0x3c46f2826a81e3 0x3c601880d3000e 0x3da04fc09f00b9 0x17345b580250056))) (q (q (w 0x156c65f8b6d0502 0x169a012c03b0346 0x46c12689b1062e 0x16407780250192) (w 0xec1408267013e 0x46e1d2883081ef 0x1732099cdad0e9d 0x164077820b020a)) (q (w 0x4ca082c0f7013e 0xd4c329811b0f6e 0x46c149883c8237 0x58c65e80e7020a) (w 0x2bec57f8269019e 0x3bc01280070062 0x3dc0d0803b00b2 0x332c3fa4105813e)))) (q (q (q (w 0xdfc3f9411b8e82 0x32f407387150eb2 0x9a408d8653019e 0x2b04064803115fe) (w 0x3bc01280f7020a 0xd4c04f803b00b2 0x1c543cc40e7800e 0x33c0d0803101ce)) (q (w 0x4145608aff04d2 0x164077802501ee 0x3512012c09f0076 0x294462a409f91c6) (w 0x3240bc8957019e 0x20a4064c0310076 0x1d0441e8073013e 0x1c02c80311082))) (q (q (w 0x3de0188cc881cf 0x9a44d68bd71879 0xc01d800706a6 0x1cc07b4105804a) (w 0x41439f40f7800e 0x37c404c8dfd019e 0xd4c32980f70e9e 0x39c00d80d3000e)) (q (w 0x3243f940998062 0x1fec3ff8031013e 0x264003873900e6 0x177a04cc059028e) (w 0x2d7c4228c5114d2 0x258c08585ad09ce 0x6640868ca902b2 0x30c1a4820f1582))))) (q (q (q (q (w 0x16445bf80f103b2 0x1840038353004a 0xa045f8858100b2 0x2ec2030c03b0132) (w 0x21043fa87410e3e 0x1241a8845f027a 0x146c29089c9069a 0x222c27384e5095e)) (q (w 0x254c1d589b10b4e 0x3bc2ad85cd1786 0xa0413580cf00ba 0x2dfc003835304ce) (w 0x164018803b0b22 0x18401280090006 0x1d40968644804b 0xec1a9874118a2))) (q (q (w 0x6c4208007030a 0x18401281a301a6 0x1a012c0590062 0x33c14081851a3a) (w 0x9410c81ab04d2 0xc601d859116fe 0x34a024c2170049 0x6a018c0490062)) (q (w 0x360c003401b8ba6 0x17cc024c0310fea 0x1d0403a82010c86 0x2d6202cc185000e) (w 0x1fc10086430be6 0xc40c280590036 0x2e446804059800e 0x3cc57e8b6b0656)))) (q (q (q (w 0x15bc03f8687106e 0x1d3c61388610966 0xd046a085a7081a 0x2dfc1a9854b12a6) (w 0x2cc00381f90b22 0x200c02c826704d6 0xec01280310036 0x9ac067835e80bb)) (q (w 0x164018805d0036 0x233414489088037 0x87c6118aa9107a 0x1d401887f504ce) (w 0xec01288450e82 0x176003801b00b2 0x12600d861d0091 0x62418c83bd18d1))) (q (q (w 0x6fc0e081c70a56 0x12447b820103fe 0x8fc41e84b30ade 0x254c6118d410b4e) (w 0x1d402e883f0a96 0x20e440487f50e82 0x99c13580b30036 0x9401d800700b2)) (q (w 0x1e012832f0062 0x9400380670075 0x6e01b810e800f 0x1fd2012c1bd04c9) (w 0xc63ef87610856 0xde00280090111 0x206441f8c570a2d 0x305c312403b9982)))))))) (q (q (q (q (q (q (q (w 0xd12024c82710d6 0x119c258405988ca 0x1d046288a9880bb 0x20fc19088191082) (w 0x2ef462840619032 0x19043a0408986ba 0x27e59d820c8133 0x15a42b283831bfd)) (q (w 0x3261238c788187 0x107421186591601 0xa3421984a881cf 0x98c47c83f281df) (w 0x11743608b4681e3 0x186430d892f11f6 0x3943f240f38772 0x41600380ca81ef))) (q (q (w 0x34aa085c3830ffd 0x43624a849906fa 0xf02087c5830e25 0xf644e1812f11ea) (w 0x4b611584068237 0x1dd439b844f0fcd 0x30845f741338fd2 0x83401382f3006e)) (q (w 0x2a44600402789ca 0xa742d98298806f 0x4f653681488273 0xf1a0a3c9051419) (w 0x1cc5624179816a 0x67e033805a8333 0x23d41b8804f05cd 0x7c265404f9162)))) (q (q (q (w 0x6860038774803f 0x1a6437441a784ee 0x30ba0d5c3b9168a 0x6e64fa88a308ce) (w 0x3ca0d3c1a70ea1 0x3ce06c887f024a 0x6f619b833f0a25 0x7560db81b10999)) (q (w 0x1fea0efc5d31451 0x1f9a0f9c7fd095a 0x1054451420b97d2 0x8a6183809a844b) (w 0x19a20a0c3290281 0xedc633804305b6 0xd840de82fb077a 0x2f7c4fc84ad1802))) (q (q (w 0x171436b88e10642 0x7da0dec8c30d5a 0x160463a422f865a 0x228c5bc883c84cb) (w 0x2da2133c89b0e06 0x9a6420883f0d1e 0x12f425b8c751055 0x1d346c7874e84d7)) (q (w 0x9fe01186e284f3 0x219a144c95d15f9 0x20c53342938ba6 0x107453f42a38006) (w 0x69469942d188e6 0xb44525856685bb 0x166c37082710706 0x60a173c89b0e06))))) (q (q (q (q (w 0x34d43ba42f38482 0x1e043bb82a7000e 0x2f4c3bf42a78ee2 0x292c1218182862f) (w 0x17542ce8c9509ea 0xaba195c5410b06 0xcac12382a70506 0x14fc339866f0cc6)) (q (w 0x1c841aa86f30a82 0x1de43b887810e46 0x1c0c2c183450baa 0x175420e84231136) (w 0x124c18b877f0f16 0x160c2ea877f062e 0x1382153c1570f16 0x19040c2877b05d6))) (q (q (w 0x17cc39780d704c2 0x1e1431386511186 0x1c0c2ce84e7192a 0x1df42c185d51136) (w 0x69c4f987510836 0x6860d0878b054e 0x6760ce8c7f0255 0x2c9c5ba85710625)) (q (w 0xfda0d3c54d05d6 0x6a42c982a78052 0xc3416642af96ea 0x3122189c2eb170a) (w 0x319c3d6402f805e 0x206218bc15d02c2 0x34fa01bc83f006e 0xcae0a6814900da)))) (q (q (q (w 0x1452196c0830ce9 0x32ea199c15d02c2 0xcde2d881db0aae 0x19ca19fc0d703d9) (w 0x27d4451846106fa 0x230c46f8a31110e 0x47c3b98aa68683 0x137a1a4c8c30d5a)) (q (w 0x37c0a7434d8706 0x15419d414f8776 0x296444340558dce 0xd7e6c58a4286a3) (w 0xca447a87670eda 0x10d43b289b9081a 0x10341af43618eba 0xdfe21a835f8eda))) (q (q (w 0x145412381eb0e65 0x1c4436b859b0b7e 0x226c2e283cd0e06 0x173c4f983551612) (w 0xa343b785330b06 0xcd43ad87530a9e 0xe063b384ad0eda 0xe041bfc37f0ed5)) (q (w 0x10d4219840d0ece 0x1d943ae812f1372 0x2a7a1c0c769085a 0x1c6c2578b75000e) (w 0x1d943ae842d0702 0xc3e18a830e8703 0x23d418783610ed5 0x1d7409783810652)))))) (q (q (q (q (q (w 0x10b43b289b9086a 0x10d41af8766861f 0xc542a280ee86bf 0xd7c3b5854b0746) (w 0x1d944dc8435090e 0x173c3444315885a 0x1db4206876f0b06 0x26e40bb84e7086a)) (q (w 0x18a457841778eca 0x7c452585e5076e 0x5543a841f18b06 0x7c41aa847106bf) (w 0x1d8c3ad8753048e 0x6dc2ea87230de6 0x292c33782f283e3 0x17042df84690a82))) (q (q (w 0x1d8c3ad875303e2 0x1bcc44d87110b06 0x13cc0db85d50e46 0x27cc44d87030b36) (w 0x26e419a840d0b06 0xc54263850d0eca 0x1dac21a876d0baa 0x34b20bbc76f02ee)) (q (w 0x227c2cd84691a6a 0x145c0e18583068a 0x175444d85350e06 0xcd43b1875b0ea6) (w 0x1da43b780070eae 0x15343b6876b0eaa 0x103424385cd1936 0xc3c3b289b9086a)))) (q (q (q (w 0x1cc39641f182ee 0x139c26d82cf1986 0xc8444d87030b36 0x12bc3b785830b9e) (w 0x1db420681f10b8e 0xc3c0bb8769086a 0x7c6238835482ef 0xbce0bb837f0ecd)) (q (w 0x71629c81c50a29 0x85c3aa80751ba5 0xc5639680070eae 0xbcc0bb8767061e) (w 0x10d43b6876f0b9e 0x554242828c82ef 0x268c1d0854f0a8e 0x173c0bb83150eba))) (q (q (w 0x8643b687670ede 0xbcc2a58c7285e7 0x1704154835e85e7 0x1064396430f88be) (w 0x268c0aa875d0ea2 0x226c45b8711061e 0x1dbc2e781770c4e 0x160c17987590eda)) (q (w 0xbce033876d0ede 0x121c1d082eb009d 0x239c3b4404f8a9a 0x46403987591932) (w 0x121c0038757025a 0x5dc179804f0eba 0x13e3b6876f0e5a 0xd7a096c5b11935))))) (q (q (q (q (w 0x238c5ee404f809e 0xbcc55a804e861f 0x46c539404f82ee 0xbce2568a6e8237) (w 0x13a42d889290ecd 0x17543db85690ed2 0x7c629a81f0862b 0xdd444d86e10629)) (q (w 0x13c3b585d50952 0xc563b7848702ee 0xd7e22f853506a9 0x13a403983870c89) (w 0x1d9c3ae8755031e 0x16c449487171582 0x17540038757090e 0xc521b0c04f0ed6))) (q (q (w 0xd843b4876f06be 0x1cb43b6804f0ed6 0x2b2408d875c862b 0x1d942428119133e) (w 0x1dbc2e8831502ee 0x5543a8804f0ed6 0x220c320411b8e5a 0x271455e435f80e6)) (q (w 0xd7c3ae8b7d0ed2 0x189c46188b70d16 0x13c3b5876f0ba2 0x1cb42548375062a) (w 0x46e24381770236 0x5de2e882a91459 0x13c3b5822b0ede 0x1d4408b80070eae)))) (q (q (q (w 0x13e08d875902aa 0xaa623084631059 0x1dba110c1c90441 0x1cc3ed43158ba6) (w 0x1cc41243618e6e 0xc543b0437f8e9a 0xe062f78e3e862b 0x534462861b037e)) (q (w 0x36c3f443a3831e 0x30b424a43a58ed6 0x45c5b043ab93ba 0x255c6de8aa712ae) (w 0x23dc0c38200875b 0x19c43243af8c3a 0x20fc43188670b9e 0x174443343c78526))) (q (q (w 0x174c59c43c7878e 0xf661e381c90fea 0x23cc23e83b507a9 0x2544bd81010066) (w 0x213c0e18601005e 0x209a017c0751022 0x17443a54101846a 0x88c4bd42358e9e)) (q (w 0x97c0c3818d045a 0x17443f443b584c2 0x1eea1eac0070fda 0x2f9a1edcce30ba6) (w 0xd1c04783b11256 0x121c3b58bbb08e2 0x186c2f783b4811f 0xbc1704347829a))))))) (q (q (q (q (q (q (w 0xcc081805f07e2 0x254049818d031e 0x5bc2c0866b129e 0xebc1a3826f0b52) (w 0x23ec301808f0196 0x186c30e8877125e 0x373c06b814d0c32 0x213c408876b0042)) (q (w 0x70c0ae80070ba2 0x6fc0fc8e2f091e 0x44c1dd80aa805f 0x9bc12a897b017e) (w 0x6340c3861b068e 0x23e03880d7029a 0x2fc0898ab10155 0x9bc12a897b012e))) (q (q (w 0xed40c6818701ae 0x17bc04780cb090e 0x1c40a6894f0c36 0x215c40a876f01ae) (w 0x8d41ea8007005e 0x213c2e88856805f 0x25ec0198bc48127 0x84137809502de)) (q (w 0xce0e1815d0ed6 0xcc2e8808f0edd 0x26fc4a78335031a 0x351c1f7834716fe) (w 0x18741d788fb0c06 0x123c038814d0c36 0x103404983d50b22 0x33ac00384350196)))) (q (q (q (w 0x8d4003802f086a 0x33ac06b811a805f 0xf1c017819e8067 0xd3c660815502ae) (w 0x21ec6c2866e805f 0x4ec09f805f079a 0x2fc08980ab0562 0x5bc311897b0cc2)) (q (w 0x7240ae850904de 0x61c30d85d10386 0x1864309894f031a 0x35c0a6861d0c06) (w 0x9541da405f80e2 0x253c30d85ef00be 0x1ce406b8071029a 0x55c0aa87590eee))) (q (q (w 0x1fdc3f783d9133a 0x724003802f19be 0x9dc1a3402f878e 0x1d6439c898900e2) (w 0x1fbc1ec815700ce 0xf1c0e481f90fee 0xed41e3405f805e 0x1c40a6861b0bde)) (q (w 0x44c1de80aa811f 0x63412a897b017e 0xdb40aa878b129e 0x9dc038814d0c36) (w 0x23c13983c704de 0x20f42e98860811f 0x35045d48a06812f 0x6140c7809709f6))))) (q (q (q (q (w 0x19c10d894f07b6 0xbc0df8219011e 0x202202fc07100be 0x23e03388150ba6) (w 0x23c40985cf1029 0x173c42b408f805e 0x215c2e988388157 0x2ac4298067017f)) (q (w 0x17e047802f00be 0x2ae36782410bf1 0x2e640ea84f904c6 0x12bc52b883d0d1e) (w 0x5740fc8007076a 0x17bc2af83c70386 0x19c05f85910d8e 0x2ac27c4103805e))) (q (q (w 0x39242568263036e 0xed452b8861031e 0x5740fc8007095e 0x16442af83c70386) (w 0x174c0178067017e 0x2ae36385ef0206 0x2fe3b785cf0ed9 0x46a081c36d02ae)) (q (w 0x2ac081411382ae 0x53430d808f00be 0x12bc52b405f80e2 0x2ae1b6808f800e) (w 0x46e3a785d30e81 0x19c02b413b80be 0x17e017805f0276 0x4ee3f585cf0fd9)))) (q (q (q (w 0x1fb209fc00700ce 0x4fc0c6c7df0ba6 0x160430f413f800e 0x139c49984050812) (w 0xd446c843d122e 0x9561b6855f0ede 0x10242c0861f012d 0x245c05584e7080a)) (q (w 0x1d8401a88d9087a 0x2ae1b682550ba6 0x32c06b80cf0226 0xbc09f805f01ca) (w 0x95600381f9078e 0x35c12a8cf307b1 0x724017813f00be 0xa4c41f402f878e))) (q (q (w 0x4fe003818c80bf 0x35c09d418d81ca 0x19c081805703da 0x17443b74255800e) (w 0xac606b804e8527 0x7f406b80330eb1 0x55402d823503da 0x1c66083d502ae)) (q (w 0x174442e4033805e 0x1c411a41ed90c2 0x4ee003813a83fb 0xb863fa85d31005) (w 0x33c06b80ab0195 0x7e4003894f0ac6 0x46c038813f00be 0x1e342e9877e80bf)))))) (q (q (q (q (q (w 0xc5406b894e8157 0x190c2f9805e866b 0x4fc017818f1176 0x7e41b6808f012e) (w 0x153c1d0836e80bf 0xbc12a805e811f 0x219c2e88862805f 0xe9406d829280bf)) (q (w 0x2e9a149c3d5000e 0x5543ba4347822e 0xbe0178032874b 0x6040bd817f049d) (w 0x1ffc2e888028067 0x61c1398260876b 0x3c61dc80f08777 0x192a010c3870041))) (q (q (w 0xa946b7438780ce 0x261c49387b904de 0xed408c822b06d2 0x131c2c8850d1b2e) (w 0xeec06b805b0126 0x186c47589810bde 0x7f406b814d0c32 0xe1c0338155005e)) (q (w 0x7b406b8cf48777 0x45432743c783fa 0xeec1e38386879b 0x89c14543bb80ce) (w 0xeec1ea42278542 0xb645c442a180ce 0x15e41918223045a 0xee46098db90bb6)))) (q (q (q (w 0xb3459a800b03d2 0x18f42d6858109fe 0x295401983d50912 0x55402d8119093e) (w 0xd8c30c8981125e 0x121c065806702a6 0x5f42c7400b800e 0x2c10e817d858e)) (q (w 0xd8c52a83af0c7a 0x127c1ea81fd078e 0x19c1c382a102a6 0x1e2a005c02f03f2) (w 0xee41e48cb10902 0x186430d892f11f6 0x32c081815506c6 0x1fc003848719d6))) (q (q (w 0x19e00584890202 0x4060c7890f0d41 0x4ec02b80d71b35 0x22a02bc00b017e) (w 0x1424115808b91ce 0x4ec13b802f00ce 0x952081c00b017e 0x15e02b810303f6)) (q (w 0x5543c583690115 0x4ec05f802f00ce 0xd3c005805710da 0x3892005c1570016) (w 0x27042704057966a 0x6140c78097156a 0xf6a033c00b027e 0x2bf458880570432))))) (q (q (q (q (w 0x46a02bc4c50016 0x32c0c6800b1b36 0x25c0c7800700ae 0x22e005813f156a) (w 0x36c08d80671b35 0xf7c2d18443062a 0x1c02b80cb0116 0x15e262800b027e)) (q (w 0x2ac4b181ab05c1 0x112c662815111ce 0xb0400581f9081a 0x32c0178057058e) (w 0x33dc04b4067800e 0x46c09f8ab50117 0x2c00380cb031a 0x1c065818d00ce))) (q (q (w 0x6fc19f40678016 0x2c09f802f01d6 0x243447088fe8157 0x12ac2bd86f90dea) (w 0xdd40178a051702 0x336c04b40bf90e6 0x2fc0df8c3f0c7e 0x2ac2d882e10456)) (q (w 0xe6c18a8c4300ea 0x1c2b985ad11b2 0x160409f854b03f2 0x15c2a282c7098a) (w 0x2c033811b005e 0x3ac27d808a81d7 0x22e005811b027e 0xec426786f10af9)))) (q (q (q (w 0x3ae5688405059e 0xd42458bad0669 0x40e005813f03f2 0x239c075822b05c1) (w 0x13ec04b818f0206 0x4fc01784e70b46 0x15c16385810016 0xc004887081d7)) (q (w 0x2fc61f81e119b6 0x17242d882e10456 0xc5462180ab00ea 0x15cc2d688d90736) (w 0x19c04580cf01d6 0x152c0fc80070236 0x13142c0800b027e 0xbc02b8545058e))) (q (q (w 0x15e02b817d0436 0xf8466240678b4e 0x8ac17088e704a2 0x1a843288263043e) (w 0x63c01781f9168a 0x4fc02b8d41012e 0x2c28283db0a06 0x22e1f38067081a)) (q (w 0x149c621807f0745 0x152c0fc85c90916 0x2ae005813f005e 0x98c32785f31681) (w 0x2c09f818f0456 0x2fc0a08c42817f 0x193445384cf059e 0x239c170822b04c6))))))))) (q (q (q (q (q (q (q (q (w 0x25c0c784b30156 0x1304273813f1a82 0x151402b800b00ce 0x32c57e842f005e) (w 0x19c26080070116 0x46c03a81008117 0xe7c1dc8c4315ce 0x4fc00380cb198a)) (q (w 0x151420684c1012e 0x7e40338503058e 0x2c01780571a82 0x245c06b8314805f) (w 0x2c02b813f005e 0x36c18a402f8116 0xbc57e84430196 0x2c09f80070116))) (q (q (w 0x15c2d480670982 0xdb40058cc10432 0xac466e400b8016 0x10d45a280ca805f) (w 0xf140694057881a 0x264401040678016 0x2c0698217046a 0x1d6005832e8043)) (q (w 0x9ec0cf81470769 0x10d4017808b82aa 0x19c00385ad02ae 0x34c03a83d51982) (w 0x22c06940978016 0x10d467583d50016 0x19c6608447000e 0xf52045c18500ea)))) (q (q (q (w 0x9ea055c075028e 0x2ac05fc3b51632 0x55c0178155033e 0x25c5a7808b166a) (w 0xf546608007030a 0x84c03a820f049e 0x22e033800b01a6 0x12bc27f88a1004d)) (q (w 0x121c09685a90b5a 0x1c0ab827b086a 0x34c2ad80751982 0x9e04580670016) (w 0x4dc5ba837b0195 0x25404886d910f6 0xf3c25780130a22 0x18bc37f850d032a))) (q (q (w 0x17940b785eb1ade 0xa3c49c8815054a 0x1c08b8369124e 0x8fc04980670b22) (w 0x131c109820f049e 0x156c045820d00d2 0xf5401383b50456 0x2c06982350c96)) (q (w 0x302048c15b00ea 0x6c4048409580ea 0x26041158a0104c6 0x180c30d85ef0c1a) (w 0x186447581570c3a 0x22c10680690b2a 0x25402d83d50ab6 0x1d46608027076a))))) (q (q (q (q (w 0x55c017800b01a6 0x9e03a83d51982 0xda4180855d01e5 0x32e413d84a7076a) (w 0x111c06585070c96 0x1c2068435088a 0x84c1ea8cc100ce 0x2c069809500b6)) (q (w 0x19a045c02700ea 0x1852048c08b0b5a 0x2eac51d8153090a 0x17ac37f83cf0992) (w 0x23ac4c08927054a 0x18640ad818b1272 0x283408b80ab06d2 0x24c03385910456))) (q (q (w 0x93c11f82350066 0x22c0f6809500b6 0x84c04885070586 0x2c069820f004e) (w 0xf54660802f0c96 0x1c0ab80bf00ea 0xb0c0458cc100ce 0x34c10985070622)) (q (w 0x24403a80270016 0x8ac1a38a0c804f 0x662045c027037e 0x141c1758a3b0042) (w 0x2cd42d6848515a2 0x17c003827b046a 0x391c04583b503b6 0x5540cf802f0426)))) (q (q (q (w 0x330424d83d502ae 0x34c01380670066 0x66451d40218016 0x84254812f06ea) (w 0x9ec02f8487166a 0x391c04583b503b6 0x5540cf8213000e 0x9c019802f046a)) (q (w 0x34c0338cc102ae 0x8603a83d50016 0xf540aa808b00b5 0x10d406584470526) (w 0x1c03380211982 0xed400580d3042e 0x9ec00580d3042e 0x8410b8cc1086a))) (q (q (w 0x1c00580d300ce 0x7da010c6210017 0x122c175867500a6 0x35fc43240279542) (w 0xc6442f81bf03b6 0x122c17680850dce 0xa9c4ed40338016 0x157404288550066)) (q (w 0x1a459840338262 0x230c2f9814b000e 0x44400584c7000a 0x860108a4680b7) (w 0x20d402fcd9f0fd5 0x16c42f8aa104da 0x2c08880b1016e 0x291c65a861a80b7)))))) (q (q (q (q (q (w 0x1b9c3f582cf01ca 0x20c029804b106a 0x44467c8675004e 0x444003805e804f) (w 0x794432404b8016 0x61416784b31152 0x20c029820d03ee 0x14e005885f0aba)) (q (w 0x19d4019804b1069 0x186a025c02700a6 0x2c6cc40538702 0xb3c078883480bf) (w 0x2cc419d8185141e 0x2ec059805f041a 0x1c3f5855d0012 0xa5c10f8aaf0b92))) (q (q (w 0x61451c4009853a 0x1fac2ae8009013e 0x2c14b821f000e 0x276c016833a8013) (w 0x240018067810a 0x2614e8aaf0b92 0xa6410f83cd04c5 0xcec37385b10632)) (q (w 0x61408880070fd6 0x20d401680030412 0xce67c80090066 0x14e2e480530291) (w 0x14c01380331661 0x1c3f581850412 0x9e004805b0222 0x9c4ed832d0419)))) (q (q (q (w 0x262ae800900b6 0x19d442a805b17d5 0x9e5098da5010a 0xa5c11b820f18b9) (w 0x20d2019c05b004e 0x2402580e50916 0x215464087eb0066 0x83c14e8299004e)) (q (w 0x12e03386748013 0x14e00580fd0545 0x136c1b88571127d 0x1edc10b886880b7) (w 0x21b42d8886506ea 0x275442140678012 0x1ab44fd83ed08ae 0xdbc18c88c30d3e))) (q (q (w 0xbac41a83b900ce 0x20c029805b059e 0x16c443684af0096 0x9c01980090b92) (w 0x2192004c00b0aba 0x832013c00b17f6 0x20d41d883c3136a 0x1c8c379886f0afe)) (q (w 0x17242e38865095a 0x87c42f829d155e 0x2c8c43740338016 0x379c43289ad106a) (w 0x87c004885f155e 0x8dc05d823916d6 0xce00580330cea 0x2efc0de806f0e99))))) (q (q (q (q (w 0x144c1de81ef0b76 0x12b42bf857b18ce 0x219437986d70642 0x16c439185c510da) (w 0xa0c3da88531026 0xe4004882503f2 0x217c10f87c90016 0x16ec58440338066)) (q (w 0x171436b851313f2 0xc3a025c00b0642 0x18d416d8667057a 0xc846be81cf177e) (w 0x14e00587230d8e 0x117c421837501dd 0xfc6008a11004e 0xedc41a80530086))) (q (q (w 0x14f402583bd0772 0x144c43485330a76 0x35f435686d705e6 0x21b419088c30b8a) (w 0x21942e485c7095a 0x217c01988cf053e 0x7e414188531026 0x9e0058009104a)) (q (w 0x2eca019c00b1435 0x2c461404b8016 0x218c28c886a80a7 0x2c4ab405b8016) (w 0x1be523828680cf 0x1e2203ac00b1591 0xee471e408b8342 0x14fc51440918016)))) (q (q (q (w 0x53a049c00b08da 0x2c2c2d64095823e 0x27e0058498812f 0x1682055c00b0929) (w 0x2c2cd40b18016 0x2de005859c8167 0x16fa05dc00b0ac9 0x2c24b40bf8016)) (q (w 0x3ae00585688183 0x27d2077c00b12f9 0x2c50c40f18016 0x3f60058a2a81e7) (w 0x226a080c00b0dbd 0x2c54b41038016 0x4c600586268237 0x289209bc00b0e45))) (q (q (w 0x2c2e2413b8016 0x5060058aa6827f 0x1c9a0a3c00b0949 0x2c451414f8016) (w 0x5be00588a882a7 0x1c720bec00b1761 0x2c514418d8016 0x67e0058d7e8333)) (q (w 0x372a0d0c00b1705 0x2c70641ab8016 0x73e0058dd28363 0x1a6a0f0c00b1c31) (w 0x2c6d641e58016 0x3a600580e883d3 0x356a0f6c00b0bf5 0x2c66441f78016))))))) (q (q (q (q (q (q (w 0x826005896a83fb 0x2d4a10cc00b0e29 0x2c4fb421d8016 0x8e60058a30846b) (w 0xbe2127c00b0f65 0x2c1ee42558016 0x9ee005851884db 0x35f2143c00b1585)) (q (w 0x2c02e428f8016 0xa4e0058ac680bb 0x288a14cc00b1b85 0x2c316429f8016) (w 0x6e600581b88543 0x2b3a153c00b1c09 0x2c55142b18016 0x436005810c857b))) (q (q (w 0x30a018c00b0061 0x2c01b40c38016 0x6f600581bc806f 0x3652160c00b1a99) (w 0x2c1a042c38016 0x99e0058266859b 0xd2216cc00b05cd 0x2c11242e18016)) (q (w 0xb9e005830e844b 0xeaa110c00b0441 0x2c1d642f98016 0xc062f781368017) (w 0x14a187c4671085 0x98a188c4711836 0x156c69943018602 0x4fc2568d38862b)))) (q (q (q (w 0xcb640f88210647 0x79a095c2050255 0x5bc3fd43358456 0x55c017433f8ffa) (w 0xd1e2748c0e8683 0x1bba1a4c69f00a5 0x39243eb434f80d2 0xa9a1b1c7fd0ff6)) (q (w 0x19bc06442a78456 0x43c279847f08fa 0x1fa2064c1b70562 0x1f843f380c9042e) (w 0x3263f687d90f26 0xcdc25589730af5 0x3242d881db042e 0x1c0c38886f30166))) (q (q (w 0x298c4f98103026e 0x1fac3ba840d0fda 0x43e23380f08193 0x10d43ef8775081a) (w 0x1ef414340c98192 0xa3a064c0c90eea 0x2cc43f3820b037e 0xdbc17683190652)) (q (w 0x1ef421c855d061a 0x28342ca80cf00d2 0x17cc253847b0fb6 0x1f8c24389b900a6) (w 0x32606487d70eea 0x1034064810f0fbd 0x1a7c6d040c98eea 0xc3606480cb00a6))))) (q (q (q (q (w 0x1fb420686950fbd 0xca42238cea8653 0x9f2186c0c9061a 0x3645d182ab055a) (w 0x1c443ba87930fc2 0x40c38180b3036e 0x27cc06480cb14c6 0x10343f6830d0fd6)) (q (w 0x1034029869f168a 0x3260aa80c90196 0x4fa06ccb4d00a5 0xf44675427d91c2) (w 0x105406c42ab819e 0xc3603881ce855b 0x1e2a194c1250041 0xca4065430f861e))) (q (q (w 0xda60c781a08653 0xdb612f8d3104b9 0x46a1bdc1fd0fad 0xdd40a9411b8da2) (w 0x346c531811a8703 0x46e3f587d90fc2 0x3241c3ce210fbd 0x1bcc09b439f881a)) (q (w 0xeae5e9824e8747 0xbba1d6cd911085 0x2cbc02942ef8ab6 0x1c945198448875f) (w 0x269448a813a876b 0x21540ee85ac876f 0x23520eec4c10592 0xb2626184c10a9e)))) (q (q (q (w 0x31f21ddc30d19dd 0x21321a2c34512ba 0x3fc2458b7d01f6 0x103440e85a510aa) (w 0x1eec24780f117b2 0x1acc0c0817f02f6 0x1eec23281030e22 0x21440c0817f02f6)) (q (w 0x1eec232834481ff 0x5ec0c0817f10a2 0x2dc13a80e6868b 0x290c1aa87030e22) (w 0x1e9c5c2810309d2 0x215442887e31016 0x1194003895d18f6 0x6040bf817b0f76))) (q (q (w 0x39c16187a081cf 0x8ac0bd818102fe 0x257463d87f90fc6 0x27ca073c00701fe) (w 0x1f8c40587a705b2 0x5ec0c0817f0f76 0x1c4ae8c7b10aa 0xb6642880e7103a)) (q (w 0x9c42cc84411411 0xb443f1880b0f4e 0x5ec0c0817f0f76 0x1c08186e1159a) (w 0x2144073881d0706 0x257442a82d90846 0x6142a984dc81cf 0x39c6ae8b711092)))))) (q (q (q (q (q (w 0x40c09887030ca2 0x21344ae885518f6 0x214407f87f9068a 0x1c3f184c1097e) (w 0x34c66c83ba81cf 0x6040738745042e 0x13040bf817b097e 0x1e0a073c0070fc6)) (q (w 0xd5423880ff82aa 0x15a168c0e71076 0x7742d785a519d6 0x4dc47d82d110aa) (w 0xb244288535000e 0x3fa02bc0e71076 0x12245be87f9028e 0x39c41d81030e22))) (q (q (w 0x4c409d85f5125e 0x15e42c8057109a 0x1f8c0ab802f00cd 0x39e073883b000e) (w 0x5fc0bd8181001d 0x3e0738057103a 0x1a9a02bc8e90181 0x1ce472c80e7824a)) (q (w 0x1fd4073887e81ff 0xa74026829a81cf 0x5ee6528748809b 0x1c46e787b70e9d) (w 0x33dc42d417f829a 0x3020c0c7e70e92 0x15a0eec7411be2 0x9fc1b983750632)))) (q (q (q (w 0x200c23280230056 0x39c07f807118d2 0x8c1b98319019e 0x2d400380f507fe) (w 0x239c1d881790916 0x22c44b3821701a6 0x2d42aa800701ea 0x122c1fc83ff15a2)) (q (w 0x122c5be402b82f2 0x258c673845880af 0x396430c892f02a2 0x119413640e78762) (w 0x8bc3d288f10f32 0x155402b80e701a6 0x33c01580ed0916 0xae0bc83ff016a))) (q (q (w 0x15e257848b034d 0x6bc04180551661 0x259c2458b6700ae 0x1c01489a7150a) (w 0xffc56882c70056 0x15e0bc848b07f2 0x157404180550419 0x14c2f98e5881cf)) (q (w 0xffc06780e701a6 0xac0bc80570916 0x4dc1158bfc81cf 0x19e43328799095a) (w 0xc43588e5481ff 0x3b41b583750282 0x1e52018c0cf0046 0x39c198803101fe))))) (q (q (q (q (w 0x2b4416380b50762 0x2dd424583f907fe 0xac257817900ae 0x275c1b94031800e) (w 0x504033811100d2 0x444026405782ca 0xcec1b985c70282 0x2d406780570046)) (q (w 0xb1c1988031000e 0x122c1fc83ff15a2 0x115a015c02b02f2 0xc6402986ad12c6) (w 0xdd44b180c08063 0x1acc4a6803106d6 0x19c03481410206 0xac00180f502a2))) (q (q (w 0x1c05a83b1019e 0x17a015c17907fe 0xffc245833b019e 0x1af4198403182f2) (w 0x5fc0bd404d86d6 0xe8406980530be6 0x136245804d06ea 0xc40268023010d)) (q (w 0x5e41ff83f9019e 0x271c25440318056 0xac0bc83f90916 0xd942a4404d816a) (w 0x5cc02683a10732 0x2d401186c502ca 0x1554015817907f2 0x155410640238062)))) (q (q (q (w 0x13429286ba809b 0x155424583730916 0x5545be800a809b 0xc4011804d01a6) (w 0xffc24580cf0f86 0x3d2005c02b02f2 0x1c005800302ae 0x26ba001c02b016a)) (q (w 0x2232005c395047a 0x3c0974023801e 0xc600788ae8057 0x32026c00f1165) (w 0x3c1fb400d801e 0x21e007843880af 0xfd205ac00f0e51 0x3c4c540e7801e))) (q (q (w 0x3fe00789c281db 0x3162097c00f17d5 0x3c6fb4165801e 0x5e60078dcc82e7) (w 0x8420bdc00f1999 0x3c1d3417f801e 0x6be00782ae834f 0x18520cec00f0339)) (q (w 0x1604149400f801e 0x11c55287130423 0x210c27682691ae6 0x211462b8adf0176) (w 0x8fc41e82831072 0x4ec36a81030dc2 0x84c671883f1082 0x11e10b81f9041e)))))))) (q (q (q (q (q (w 0xeba117c0d700cd 0xf403683b315ca 0x32c0728a470ac6 0xc141c684af164e) (w 0x1edc3a083a909ce 0x40c2f986e10176 0x1f7c41c87a300a6 0x11c41f8841000e)) (q (w 0x11e10b8c57108a 0x20643a080730111 0x122c09280608113 0x1fd400387df0652) (w 0x83426381e280c3 0x9cc0c28195041e 0x7e4115898704c6 0x1a409b85ef00c2))) (q (q (w 0x5443b080991032 0x178431880530be6 0x45c3bf874100da 0x47440487a300ce) (w 0x32c07281410242 0x1fd410b80070fbe 0x12b40e24061808e 0x9cc13781950bca)) (q (w 0x18c4115898704c6 0x1d04195806d0bc2 0x4743bf81510ec2 0x5040338a0d0242) (w 0x1f7c41c88090f46 0x14c2f987f5000e 0x4ec36a81370bde 0xf3a036c83f1082)))) (q (q (q (w 0x1a3c0bb82a5139e 0x1e8c115822703ee 0x1bec41e87f51072 0x1ac0438d490bce) (w 0x1d0408b859500d2 0x35c3b081510efe 0x1b406780e101ba 0x17cc36386f30bea)) (q (w 0x1e8c02981370262 0x210400387df1012 0x85c02381f90fea 0x2ddc3a0406180c2) (w 0x1b42f980d70ec2 0x1fd400387df00a6 0x7e402380611032 0x8bc3b04047842e))) (q (q (w 0x1d0403980070fbe 0x186023855d1032 0x19cc13385851085 0xc74169840d087a) (w 0x327404482c506be 0x1d42f9868b01c2 0x5443bf805303d2 0x1d041d4807300c2)) (q (w 0x1f7c41c88090f46 0x172c41f82171082 0x156c41e855d1032 0x1d02030c007008e) (w 0x18406580e503d2 0x1f7c023855d1032 0x8a40844047800e 0x2a2a030c33d020e))))) (q (q (q (q (w 0x4dc37982b90576 0x85c66d406d902a 0x143410d8253095e 0xf42036c06d1026) (w 0xa24039ca730006 0x3a43ad40899642 0x44455785b901d3 0x203c4638a470fde)) (q (w 0x367435088b700da 0x45e245880701ca 0x1fc6898c470eb5 0x201410b87c1006a) (w 0xadc15a8809022e 0x20140808806822f 0xad408b8489090e 0x266208bc2b9056e))) (q (q (w 0x344a08ec2b90576 0xe8c08e412184fa 0xadc15a8120823b 0x5de07283ae8243) (w 0x45c03688e7101d 0x2012036c11d0fde 0x4743f741178242 0x1344453813e823b)) (q (w 0xad410b87c1031e 0x1b6036880d0576 0x48615d82b512fd 0x280c4068d97101d) (w 0x4fc36386d70242 0x204415d82b7026e 0x2022090c81500da 0x12242dc880701d2)))) (q (q (q (w 0x45c3e081210916 0x233a074c11d0f82 0x45e15c82b71536 0x4fc36b8a031029) (w 0xaec15b8117101e 0x14c356806d1022 0xe8c2bf406d81d2 0xae415d806d043e)) (q (w 0x1c3ec406d823a 0x10b4026406d80da 0x12242ac82eb00e6 0x1e4091814a809b) (w 0x1b40688c9e81d3 0xa845bd80d8822f 0x4862d884ae823b 0x6563b080d70281))) (q (q (w 0x15fa08ac11500a5 0x30da0e2c4cb14ba 0x78e034879d16de 0x7a645c85310359) (w 0x1a54078839310d5 0x89e08186b3013e 0x21a02cc58300b1 0x643424229819e)) (q (w 0xebc209803d023e 0xee406c80670282 0x75412f40d980da 0x7bc5df863301c2) (w 0x15d422a828f0a26 0x17bc09d86d5095a 0x47c09181370d8e 0x22f80da))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,14161666199),(3,183),(4,9150517408498885935224),(5,563012083009724433),(6,98967590600851),(7,8302034753247350784207),(13,65289373713508319360090246),(15,59485062437019639940397353020015870024),(16,5838921754),(17,119311441690777),(18,127008761045161),(19,74961887160650264221007992),(21,123709286916303),(23,123705259122711),(24,74962256325246109491986630),(25,5301985306),(26,123160269013145),(27,8634085146068742012954),(29,8855491120852516995114),(35,128657894269024),(36,100954161428942388605190158),(37,5301985302),(38,1040455223410811022),(39,123709487775768),(40,114856808354500720858873916),(41,428),(42,70730351734178520023523470),(43,8781618566815152193671),(44,563016481458970721),(45,1080992560946274383),(46,3689785700193608679453),(47,1171478),(48,25577393817150391245302906748612830453105021763590),(51,180238),(54,67),(55,104582635988231160192491546),(57,127008090284239),(58,5301813265),(67,1040449725315334286),(68,1121528813870309583),(69,1117024659453222940),(70,117659959230615),(71,8892344075503846113422),(72,68727597711447),(73,68727262289997),(74,12766687287315572318227),(75,13208990271837422796838),(76,1288152645173370902),(77,16617236399593237087901235419493253126),(79,193520556769360),(83,2028471242300489109506482273075206),(85,193520556802136),(88,1693419987324829752),(89,1693419988130267224),(90,98968060395688),(91,1693419988130267192),(93,202317723697256),(95,1711436585663037500),(96,193520556802128),(97,111230030895656834744254561),(100,123709622239286),(101,14362787926),(102,16711835794),(105,1425454),(108,3763572688034594045974),(115,8781627578416547618958),(116,19193782283),(117,202317723664464),(118,132505379938511),(119,1693419986251063352),(120,6510313560),(121,436899747296067610),(123,1035927976699158551),(124,136903627759817),(125,14020088512500718198876),(126,48384350666807),(127,121510196502728),(128,391858252860178502),(129,413),(130,1753174),(133,8855274878243026100282),(134,1010265462141132823407404638274),(135,6510280733),(137,123709488062488),(138,5839077402),(139,1841990940970115082),(141,511825889608668848169087311724323287924790),(142,1121444141474398230),(144,16846184635),(149,9187564043226314039467),(150,1058472920924774575),(151,842269347921682575),(152,432),(153,8855491097759417229366),(155,420),(156,1126002722589606031),(157,416),(158,50583038017558),(159,424),(160,213014),(163,14021083914122044071965),(167,56630755123279),(169,6510280784),(177,91819019944070),(178,130853964734606),(179,98416089710726),(180,124804368777350),(183,58830784872486),(184,614090803816416128954730102918),(185,8228090128972368904348),(186,99515601338502),(187,47834259308599),(188,810742502202245275),(189,98967590625448),(190,1657386792259280913),(191,1085470326815875247),(192,8634112154473037422614),(193,67133518578305132504567109716080394274),(196,2089335797133173826439968242941962),(198,6510313552),(202,1008889885857603610),(203,1071983720075288745),(204,68727262249052),(205,1121523315976298665),(206,9187564043223227007144),(207,58830784905258),(208,3154460710),(211,4827785482279747537572206623506606),(212,69823804979453883109982342),(213,436897548205482013),(214,1035927981128999046),(215,589329282504820464735093113000),(216,206716307021912),(217,9150666051479267893455),(218,7302553858654636807934968194465862),(220,113260167438424),(222,264950301936689644872428437518),(226,7505377983709173423876106913333298),(231,56628540203022),(232,10994736874783114616842),(234,1612345298024603689),(235,123623216890473809235386382),(238,193529079529488),(239,563013732344275036),(240,6510190618),(241,8781578000882595840015),(242,436899747296108566),(243,1396163716932059174),(244,71032878246906568029356166),(246,122607828213807),(248,563016481458970653),(249,1053968769124950074),(250,1585335794821431325),(251,32989308706842),(254,483342),(260,1585403422101930081),(261,1053968768856514614),(264,1657461559922663532),(266,1585329197751697425),(268,483350),(270,463901001343385614),(272,2535566149850446600698311792255010),(274,66526963753040),(275,16106922072),(276,1040449725315268631),(279,19442129911227859670652998225307746331),(280,11289668611578937106450),(281,193522435891288),(282,6174687258),(284,193520556695629),(285,116010692018355),(295,6174728218),(298,32439284351002),(306,203426093613143),(309,24832032869),(316,1666468207407808528),(317,68726658097231),(318,335),(320,136901748514982),(322,226506979418189),(323,237582),(324,136903762043084),(326,74962293218737005958660296),(327,58830449360938),(332,1585333595798208599),(335,48384350666774),(336,7785300018),(337,8486434621845811880075),(339,481917599413035034),(340,14315123814493904764994),(341,8523368653384993406999),(342,66526963752982),(344,14020088509751939129436),(350,544999332492271641),(351,14794739153262386675778),(352,53332488609809),(353,7785340978),(357,1417262),(358,15052993577441347256345),(362,8321884175),(366,74962256325246109491781767),(367,12027664488512367419398),(368,606227),(369,12027736550504451858438),(370,16174653486),(371,58829241442374),(372,9187519002281500024982),(375,1040455772629491847),(376,1040455773166362759),(377,13356005721448725143631),(378,1121528813870391511),(380,1585352838325477464),(384,30239925518358),(390,56628540203025),(391,1117015863360159837),(392,563008782595235866),(393,4827785481070563450026997383807078),(394,9150666051479267565734),(395,199027308748835),(397,247613398214211335395356065798),(401,59380809392170),(402,190222692925451),(403,12175328513094859710474),(406,8634112167667311427626),(407,1974318),(409,199018853261347),(410,1396163717200535590),(411,1080993118353318063),(412,32040150150964174559526958),(413,70730351734178520023285898),(415,8634112156669644849190),(416,15099944983),(419,13208413754460539248678),(420,343),(421,111230030895610105500065889),(422,563012082338488349),(423,8781650092015764512783),(424,16617317561419301641822431885672923142),(426,68727597793372),(432,113261911916559),(433,886435798775119776134115835951),(435,9261387053816065310918),(436,56628540203050),(437,936862535504150670),(438,767611684168065468537604784168),(444,123314603015258981840576578),(445,102266795638798),(447,136353267253263),(448,14026547288),(451,123157516845110),(459,62128917250127),(463,14564114486),(466,123707272380444),(468,131956429406289),(469,85768417239066),(470,136354475212893),(471,47834259308566),(474,75264524673637914204881102),(475,563012083009683516),(481,122060220260487),(491,8855450587356695478418),(550,13208413748962376736809),(570,123314123386407213708361757),(573,10552551020138882097206),(577,15034196169),(599,1917155),(601,1884387),(620,123314123386405015691821122),(623,68725986951197),(635,13282160193960348811304),(636,891425031574052344718489354278),(640,16711999657),(643,1080992019110232232),(644,252231819058159630),(680,137455128527023),(689,157236001693710),(694,1540287703248658454),(699,13208332673172088709158),(707,14942159963120948363279),(709,122608097312922),(725,136904768684149),(750,14351864145614343323654),(752,14499438098204019736582),(753,14647012050793696149510),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(759,3449143),(761,3514655),(762,3547451),(763,16711917781),(775,3514649),(776,3547417),(789,3187015),(793,247605539200129040543652315146),(800,157235464552465),(803,3186995),(804,8523373161384344993938),(808,3547447),(809,131955220553809),(811,1558298802887548957),(813,8634085150470546735193),(814,13872496542762679066649),(818,1035908187906162790),(824,1080944184179867760),(825,15052993570294320398402),(828,1053922586415644778),(830,262473514573395310948597170203),(832,132503366434870),(837,3514703),(839,1053968771675086944),(842,8389402712),(847,3514711),(850,3383643),(853,549710667369743574252695142414),(854,3514715),(856,8389402704),(861,137454725873839),(865,123709420912663),(867,3449191),(868,72544330826975264409960590),(869,157233853997081),(874,3416427),(875,3481963),(889,3449203),(898,8670987641421523443850),(900,614091106047884545614090428616),(902,614091106047884545614090436808),(908,1558293301570953227),(912,68727597662268),(917,157236001726489),(925,111834788980406327463247922),(970,819735405792378934),(990,100067235512335),(996,1126002722925133963),(1002,24830951459),(1046,14315123807345938333762),(1079,1666390692912095282),(1083,3383583),(1088,111833238917905952692355122),(1092,123157785346075),(1095,9261387053816064991401),(1096,71939609680763667063554182),(1098,123709488226505),(1099,7896044216647773003834),(1107,3481959),(1109,126450682683407),(1115,3547423),(1123,157236001726519),(1125,19193618446),(1127,1058448728716075162),(1129,157233853964302),(1132,136904768675993),(1133,188022327394326),(1135,3514721),(1139,132506923548859),(1144,80273610948732),(1145,594245071879327059109264850984),(1147,3481903),(1152,252231819058167830),(1158,3547439),(1160,9150593984536427307062),(1163,136905573982361),(1176,8264843954948099588122),(1179,136351925075995),(1190,123155772080155),(1192,999917329071677587),(1201,15033663581),(1210,47833722314781),(1213,2170465435547780508135207559380998),(1215,13208332681418425950255),(1216,3416435),(1218,71939720181062681064751242),(1223,14020088509751603503133),(1225,75566719221530528958480554),(1226,9224444022773874122891),(1232,136353267228750),(1237,69521425950599287017750671),(1246,7600743172038122463310),(1253,233649375363086),(1257,1130521717258764434),(1261,932341341542989959),(1262,1585329197751664657),(1265,100059182391311),(1267,157236001456153),(1273,68727597629496),(1277,68725986967626),(1279,9187491980683735875734),(1281,13356005721448725102666),(1284,13577312604388730871887),(1286,157234122432534),(1287,1040449725517127830),(1288,1558314197057093658),(1294,262466865186225991416331452422),(1295,1585333595798102089),(1299,355825057190330382),(1307,1582191371073917348503010435743750),(1315,157236001693722),(1316,1071950180943773742),(1319,13208413754460270772294),(1322,136904701575337),(1323,9187564043226314096814),(1325,12766200854581727166518),(1329,1116992771535577142),(1336,247614002861602096447494873094),(1339,157235464585233),(1340,1823994135250690054),(1345,137455128600798),(1347,8855364996965891448886),(1350,74962256293718160435437736),(1351,123623216985055448723996682),(1358,12766200854577834328090),(1359,12215181455),(1360,1040449725315375251),(1367,129205167055002),(1369,1666468765820928050),(1370,136905372786904),(1375,9187482970184066965658),(1387,8322146319),(1388,222108463186019),(1389,8892402628897749467339),(1390,74962256325246109491724454),(1392,8523395679932774531207),(1397,129205167014042),(1398,999917878961135639),(1403,71939646596776408078729384),(1404,16712106073),(1407,1121528264047091879),(1413,1612416766616059942),(1418,9187559539076260069576),(1426,12766074726300544286798),(1427,1044962122311327951),(1429,5071191731404532654955720512716942),(1432,69520872399639044158505094),(1435,262466865186225991416331493382),(1438,112443752373287389384835154),(1439,103375185313602399407554632),(1441,1288072927828451345),(1442,188022394642454),(1443,188022394642502),(1456,102258474082319),(1458,134702389682322),(1463,8781438389294415822982),(1464,1396148323836420134),(1466,1040455773166624934),(1469,16711065689),(1470,129207516127419),(1476,29922832695026112912244742),(1479,1071983720074961031),(1481,136904768651444),(1484,8486511180284925698087),(1485,8892384607900492439694),(1487,12322861933837510909966),(1488,128657693171850),(1492,1130531065322496166),(1494,13824811023),(1495,8539466439748039542110470267093014),(1501,131951865233435),(1502,12322934001327489499150),(1503,163425616307353245215308726278),(1504,1117021358502240355),(1508,6899902037667010003090),(1509,842269349062525062),(1510,1071983720075149383),(1512,1080977166776803345),(1516,1585329197751697487),(1517,1008908581582118970),(1518,1504261104783188038),(1519,1504261104783187982),(1521,8121131024),(1523,6899902037667010003095),(1527,67103352950441142543122578),(1538,1558363132640067662),(1539,563012083009732650),(1543,1612347497450889254),(1544,71939720343209862184943754),(1545,190221350682650),(1546,1117015867252736089),(1547,128651182596171),(1551,1035927973007777808),(1552,16443400338),(1554,1085491219280551951),(1557,927841582420713487),(1562,8523395679932774555783),(1570,1117019159747502185),(1575,109416642166234889975349290),(1579,1080992568462647392),(1581,1000289707918863523600560095266),(1582,1116991675178483832),(1583,7600900817820719300686),(1584,563012083009576977),(1587,1630361895557521450),(1590,1288072927828631577),(1601,123155570753563),(1603,16443400372),(1604,131949516464240),(1608,1126011519823593628),(1609,166040080605226),(1613,137454457438383),(1619,8855473083357954695207),(1631,127005875388591),(1635,157242646298646),(1639,14966702233),(1642,157233317101585),(1643,1008919573410086987),(1644,72846340961487379959759016),(1647,8633913996085943459883),(1651,12483526683),(1653,117659959230487),(1656,1630361895893065770),(1660,1040445325121503367),(1662,29059309594),(1669,157240632770607),(1673,1504245711217672239),(1674,1396163716999208998),(1681,8486466127797655748697),(1682,157235464757270),(1685,123315045737123898500644930),(1687,1126002723327787155),(1693,1585335795895246865),(1694,13577366654731688960103),(1696,136905574195431),(1697,136905574064281),(1700,14351864157160289263626),(1703,1396207697397170198),(1712,1384494),(1713,157233853874183),(1715,11437526291494759424041),(1716,767614100285683728870908674075),(1720,16040910894),(1721,563012083009773610),(1729,157235464855599),(1736,136347495702621),(1739,129208120230075),(1751,190223900925981),(1752,963853891463290969),(1767,131948911910927),(1777,157242646298638),(1784,6510321680),(1791,1080992567254687822),(1799,927843781712404495),(1807,16711581865),(1809,102266795638811),(1812,262473514573408822846990909467),(1814,166029410197518),(1815,16107610286),(1820,128649974784093),(1821,7018496130287487845545319216676890),(1826,128653128974364),(1828,13208350699117684908079),(1829,990887036314665108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2485004 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc26582fd0165 0x94e20b809e847b 0xdf40748d490551 0x14c0a980f10be6) (w 0xbf4173426780da 0x9a603684910552 0x1a2c1608453173d 0x10f40d9426d80a6)) (q (w 0x12b4431426f80e6 0x5545dd814084e7 0x1c3f4427f8682 0x1b44bd427f84fe) (w 0xa9603685e28527 0x17a2157c06d0bcd 0x1b454742b580da 0xae603682be856f))) (q (q (w 0x19ca15dc06d1059 0x1b42ee42bf80da 0xb1603685e08583 0x2efa164c06d14f1) (w 0x1b40c442d180da 0xb4e0368d2a8313 0x352216cc06d0b0d 0x1b423a431d80da)) (q (w 0x26e036809a8653 0x13620ebc06d03ad 0x1b41bc432b80da 0x176036805c8663) (w 0x4321a2c06d146d 0x1b40de410d80da 0xb3603682cc837b 0xaa2000c06d0001)))) (q (q (q (w 0x1b41a842a980da 0x886036822086a3 0x27fa030c06d00c1 0x1c340406d890e) (w 0xd9600386c286bf 0x11ea1b9c0070e6d 0x12240074379800e 0xb762ad82dc801f)) (q (w 0xd2a0d3c48b034d 0x1564189434b8abe 0xdf632480728627 0x1fa43ef82150e6d) (w 0xe4e0728066871b 0x1ef43a482a70e71 0x14c2f9814b19aa 0x8b4131439981a6))) (q (q (w 0xe9e16082ba8747 0x3be12f80ef045a 0x15a024c27d0091 0xb4202bc0850aba) (w 0xc84633851303de 0xbec19e80a683df 0x94c078803d0032 0x40c35988d3148e)) (q (w 0x1a7c06d83ef0be6 0xee41d7425380a6 0xebe18e85e484fb 0xc1c00884630135) (w 0x42408380ab013e 0xf4327860f11be 0x35c284825f1202 0x440918060807b))))) (q (q (q (q (w 0x52446980ab013e 0x183c2f988df0212 0x15d4079401181ae 0xb0415c812308c6) (w 0xf4c06286070c12 0x41c1858013013a 0x3ba009c2450212 0x48c00b8463060a)) (q (w 0x52446980ab013e 0x182c30888770d7e 0x197405882610026 0xf4008870b0c9e) (w 0x1792008c42701ae 0x103c18d40138582 0xee404a81010826 0x1a7c2f982d7029e))) (q (q (w 0xaa201ec0530d5a 0x237c0748a1f063a 0x11943dc88570be6 0x256088858a80c3) (w 0x209a04dc1510ef5 0x121c40c86530d62 0x206204ec48b042e 0x121c04e80d303da)) (q (w 0x2eb4033409f8916 0x1d7404f87db01ae 0x122c04e80d3006a 0xad4166409d890e) (w 0x3443c987e1013f 0x3a40258c6d01aa 0xad2058c0530be6 0x19c0a0807d023e)))) (q (q (q (w 0x1e4c3f082cd022e 0x31602985f301d2 0x47c3a18731013d 0x2d0c469814100fa) (w 0x17cc07480c501ae 0x27e04e800700a6 0xaa2062c3850e59 0xd7400c82fd0582)) (q (w 0x34608f845306b6 0x31606286b10edd 0x274068c0e901a1 0x1a2c2f98153031a) (w 0x29dc6f840d580a6 0x14c2f9809d01aa 0x1ac43f640d5831a 0x160448b87b481df))) (q (q (w 0x1e4c12e857b0b2e 0x3ce0af815b02c2 0x3cc06a86b110ad 0x4dc0a986510de6) (w 0x27c00380c50262 0x107407840d5813a 0x107415d40f38576 0x17cc074831d04ce)) (q (w 0x85c01a410180a6 0x27404f80c5020f 0x38e40ef409f890e 0x35404f83a8818b) (w 0x1d0204fc4870916 0x14c2f9809d14ee 0x27c6418487013e 0x35c04c40d5890e)))))) (q (q (q (q (q (w 0x14c2f980d50ec2 0x27404f80070fbe 0x13c3b04099890e 0x27e04c83c2813b) (w 0x15ec16084bd0bc9 0x57411581c1038e 0x2e6418040d59712 0x45e16286768213)) (q (w 0x102a045c08b0f19 0x53e04c840901ce 0x2640a08aed0469 0x1e1c08c846703bf) (w 0x97e21e81ed82a2 0x69c41082670095 0x1eb42a6821701a6 0x12bc00387e71096))) (q (q (w 0x12e0f68431081a 0x218c13783971041 0x7b4206804b095e 0x54c1c287488097) (w 0x160c06242b99042 0xe6c14688670a66 0x97c43282b90a9e 0x7b421d8023081a)) (q (w 0xe543a440238096 0x1034011886302a6 0x464722402383da 0x1f9c0728e39027a) (w 0x8c41883b9000e 0x12e12980fc8047 0x1acc3a48d3b10cd 0x31610b88630206)))) (q (q (q (w 0x1cc21784af034d 0x25a07ec0c5000e 0x2640018403059e 0x8d471489fa8007) (w 0x109400184050762 0x1a54358840d083e 0x4dc36388671c72 0xd4c01187691096)) (q (w 0x3f442d818f0132 0x1c3f380c501a6 0x212c3d6804a8007 0x1c41887690fce) (w 0x123c01180030cb6 0x1f9c06b81808007 0x34c0118769000e 0xe0018559018a))) (q (q (w 0x1c00180b11041 0x31406980230ed2 0x212c3d680108007 0x219400387e704ee) (w 0x4601187690006 0xc4328427021d 0x4601187690022 0x5ba025c11f0281)) (q (w 0xa3a00bc0170032 0x36c2021c043008a 0xa6a04bc7610132 0x49408e8897043e) (w 0x93c088800719d6 0x1d842328c150b92 0x2643af83b9012e 0x2c60e980d2812f))))) (q (q (q (q (w 0x25c20b80990209 0x17cc3958096818b 0x264062882900a6 0x87c04a819481fb) (w 0x3f41dc811d0fea 0x1c3ef80db182a 0x2640628829012e 0x15b413d8ad8812b)) (q (w 0x1dbc3ae82c90122 0x641bf841b0ea6 0x33ac033814111b6 0x14c34f80070196) (w 0x24604c80950912 0x17cc04bc155198d 0x1c04a8ceb00a6 0x17cc4f340c58132))) (q (q (w 0x36e04c80cb00a6 0xee408e821f0b15 0x36c08880990196 0x1c6758091018a) (w 0x2abc3b440918132 0x9ec3ac811101a6 0x1d5c46381411a4a 0x17cc048876f0eba)) (q (w 0x1c0658ceb00a6 0x2d1404a84890132 0x34a048c0530d3e 0x1a543b7409585ba) (w 0x6600c8344818b 0xbec59f862b0551 0x3c40a9869f168e 0x24406540db80a6)))) (q (q (q (w 0xc41f409199d6 0x26400380908007 0x172c55f81648123 0x304c59b814a81fb) (w 0x14c35685f303c2 0x49c187813c821f 0x2f2c62e8d2f0222 0x3941dc800903a6)) (q (w 0xd42e48911082a 0x47604c80cb0122 0xce430d84ab175d 0x8ac07283b9118e) (w 0x37c07182b48303 0x36c06c81e10656 0x44403480fc81b7 0x14c2f9814900ce))) (q (q (w 0x1ea407b80d881fb 0x67c18f82ba81ef 0x6fc00b804b0582 0x3942b183b9064a) (w 0x244400488650f6a 0x14c35685f30196 0x65609d898104d6 0x3f20cfc38f02a5)) (q (w 0x99457c40fd81ca 0xd40ca80fd0416 0x32c09d89810122 0x1f9a07ec40d0132) (w 0x36bc3ba419584f6 0x2f6c09e41a782aa 0x36c38c81fc83a7 0x1ab43ef87d71c46))))))) (q (q (q (q (q (q (w 0x4ec4c087d500a6 0x36444440db8772 0x1f5406d80e5148e 0x4ec2f9898104d6) (w 0x36e06583b900a6 0x195c35286b30719 0x26406583b908ce 0x1dd20f6c0070fbe)) (q (w 0x2443eb81ed02a2 0x339c0e941ed800e 0x7b4072818102a2 0x12341a981f90122) (w 0x26400380cb0772 0x2cac4c9836a8303 0x83c0a881391922 0x2442e585c903b6))) (q (q (w 0x143404c848d0302 0x55c0484139842e 0x2440ab81388303 0x131c00380da8273) (w 0x74e04c848d06a6 0x22c08e81ab070d 0x47604c80070196 0x1fa43f6800b0e6d)) (q (w 0x103455f41ab800e 0x39409e81e50222 0x32c1dc811d0356 0x2440118099000e) (w 0x5cc04c8963091a 0x83c109809102a2 0x1234177821703a6 0x4e402384af0132)))) (q (q (q (w 0x8e0488ccf0302 0x50407283ab0fbd 0x264003811d8196 0x4e6048815119ce) (w 0x3f2083c1070121 0x3c414c8303081e 0x11c1a980f7031a 0x12cc19b81030d66)) (q (w 0x12340838091006a 0x1c06580230272 0x5444b140238132 0x2440ab80910046) (w 0xd615a83308047 0x1dd2048c1b110a5 0x1f843c987d700ba 0x6341ab845a8133))) (q (q (w 0x26604c87de81fb 0x20043eb8a1f0201 0x14c46f82390fee 0x119403087ec8203) (w 0x52c0a080fd075a 0x1fd2030c0530be6 0x1a411440fd8202 0x11dc060410183fa)) (q (w 0xabc31b410786ee 0x8c2e6413983a2 0x12e425d8a08827b 0xafc20e810c82e7) (w 0x2ca086c107143e 0x182059c11b060a 0x18602986ad024a 0x46e01180ed06e1))))) (q (q (q (q (w 0x23a02bc05701a5 0x2e6c011854f0e12 0x77a0c0c0230742 0x6ae2328695081a) (w 0x358a085c10b0fe1 0x3a4160407d80fa 0x17cc13482db05c2 0x54c173818d0642)) (q (w 0x1fc408587fd00a6 0x42e3fb87970ff6 0x63606980231935 0x1ee20d8c0230aa1) (w 0x5740b087ad180e 0x5541a08cc682c3 0x1f5a0e9c0530be6 0x17cc0e987db06f2))) (q (q (w 0x1d820e9c00700a6 0x316206843d018a 0x2aca0efc04701a5 0x1bcc06284050762) (w 0x35c01180cf026e 0x39408281e58456 0x1ce20f6c1d30432 0x83e02985f30c82)) (q (w 0x6e00d80af0199 0xba452a840515c2 0x99c0828759081a 0x83c06780e501ae) (w 0x1fdc3cb87f50fe2 0x2be01181d303da 0x744030850d008d 0x17cc0038d8301a6)))) (q (q (q (w 0x18d40fb81eb00a6 0x3840fe803f054a 0x49412a815d01ba 0x60c153836c80c3) (w 0x6ac159816b04e2 0x209440d881900ba 0xabc32f863100c2 0x7ac01f831d058a)) (q (w 0x7f412a81f702ba 0x1bcc2f784c7024a 0x38406e822b026e 0x74c10c80e5020a) (w 0xaa40794061815e 0x3a407e804b0582 0x1fc450f823900fa 0x1fdc3cb88010fea))) (q (q (w 0x1acc2f980af00c2 0x74c003810300a6 0x1f5c1b081fc80c3 0xe9a030c061000e) (w 0x1ce409184610722 0x1f5407080dd0202 0x283c1d881370de6 0x22240a980f1067a)) (q (w 0x17cc0a58de302aa 0x33c043806900a6 0x3940828073081a 0x40c381809100c2) (w 0x3940828073081a 0xe04444409180c2 0xbac026840d06e2 0x136011855900e6)))))) (q (q (q (q (q (w 0x2222057c15519cd 0x2bc0828141055a 0x5040348937009a 0x246048806100ce) (w 0x8c033834f02a5 0x1a44658758815f 0x4140398087087a 0x21e06780e501ae)) (q (w 0x1a4026815501b5 0x21c0338141198e 0x1841a984c7000e 0x13604880530be6) (w 0x131c039842f0625 0x55c06d40878046 0xd4c26382ab000e 0x1c030839f00e6))) (q (q (w 0xb3c0574091809a 0x5443ab8417053e 0x28343ba81550fbe 0x41402985f30122) (w 0x1343eb839f00e6 0x1360308559000e 0x9f2030c9bd1049 0x301c3f64091859e)) (q (w 0x82c3f387e919be 0x46008883e815f 0x63c423822110c1 0x8ac1538d6902b6) (w 0x4dc2f781c9015e 0x1340038131121a 0x4a057c0d30022 0x714051824909da)))) (q (q (q (w 0x1b1c145857f0af6 0x4c42fa81370de6 0x5443ab40cd819e 0x1cdc4ee806b06a2) (w 0x8640f086b3002a 0x11c081809906f6 0x1fa43c987e1015e 0x2182035c0071c46)) (q (w 0xeb407840998356 0x179420680c5089a 0xc7425e8249019a 0x12b40f581cd0af6) (w 0x1b1c0fb822b04aa 0x35c07081370de6 0x85404040c58282 0xad42ff82d317b2))) (q (q (w 0x5840624081854a 0x21aa062c0470022 0x41404c80c50356 0x2bc0238125148e) (w 0x13403580530be6 0xfc0f58138808f 0x7dc12a80dd02ba 0x6ac3f6406b802a)) (q (w 0x52c03587df020a 0x7e40a080530be6 0x43a04cc0070a1a 0x1f7c04c80df007a) (w 0x1ac3f287e10f26 0x5042f9814b002a 0x1434026800700a6 0x5609281f9008e))))) (q (q (q (q (w 0x38ea01ecd670bc9 0x214c142805d064e 0x359c06a405d90d2 0x19fc12381e500ba) (w 0xb041528b710cbe 0x4140ae81c103f6 0x95406e80e100ee 0x5040a58a4703ee)) (q (w 0x143411581250066 0x17cc08180d3008e 0x1bcc2f780530d5a 0x210a023c015026e) (w 0xc740f285e51ace 0x95403b82470382 0x414092814b03ee 0x8ac19a8b710212))) (q (q (w 0x4dc2f780530be6 0x11c5cc87a31072 0x1c026801501a6 0x17664385a8808f) (w 0x1cda035c423033d 0x17cc711809999aa 0x1c057c0d300a6 0x5610b8015008e)) (q (w 0x91c3a687430079 0x52c18e81fb16e2 0x5740e381c119aa 0x9540fb85f30bde) (w 0x7941158053026e 0x49406980e5020a 0x2bc0928141002a 0x1fd200ac007002a)))) (q (q (q (w 0xbfc16f403d8216 0x1ff43fd833f181e 0x5b4168828e808f 0x15ec2bf822f08aa) (w 0xf41a9804704b6 0x38406e82c50cee 0x1fec3cb87f701ca 0x4dc37986c70fae)) (q (w 0x11e3fe81f30086 0xf602680150079 0x118415484231679 0x277410a8d3b08a2) (w 0x12c37e83450582 0x5c01e83530592 0x7cc021804700ce 0x1fd43fd87970fee))) (q (q (w 0x1bcc08186b30ffa 0x1ffc0268007026e 0x1ce201ec1f9002a 0x5401e87f100ea) (w 0xcfc167814e808f 0xc8c1578c5a8097 0x5940df8039047e 0x6140c5820d130a)) (q (w 0x1fdc023855d0096 0x1ffc3fe87fb0f2e 0x50406e80e1019e 0x1a43eb8a47020a) (w 0x14c2f9803d0296 0xe60268007002a 0x38406e811705bd 0x88c149403d81ca)))))))) (q (q (q (q (q (q (q (w 0x19c131807b045a 0x1d62023c1370bde 0x39406b810511b2 0x13b440081a1008e) (w 0x1fdc1b1834709ce 0x63c09b86c70ffa 0x1343fd80070fae 0x543ff803901a6)) (q (w 0xf409183988073 0x1c3eb879706a6 0x6f42488bde808f 0x11c3f88e0f04ce) (w 0x1ff43fa87970fee 0xbfc0fc80530d16 0x1fec3eb818f067e 0x1c09b86c706c6))) (q (q (w 0xe41978015009a 0x19c5b0832e808f 0xe601c8015008e 0x2ef2023c145039d) (w 0x11603c814b008a 0x1fd44018d3b0e71 0x5408186b30ffe 0x1dc50e404b842e)) (q (w 0x200c0a581e11422 0xd4c02580d3008e 0x14343fa87fb0f2e 0x14c35685f30072) (w 0x1f5c06e80e1009a 0xca01cc007002a 0x1fc402580d3008e 0x1f5c02687fb0072)))) (q (q (q (w 0x34a01cc007002a 0xe4033804b16c2 0xe61a08015802a 0x5404b80070fae) (w 0x1fb2023c0530be6 0x1c4435685f5028e 0x1dd408180530262 0x11c00a803902aa)) (q (w 0x8640234015800e 0xd040a04015802a 0x329c69d88608073 0x30d2023c18f183e) (w 0x2204412404b8046 0x3e4043404d903e 0x1e6011840880eb 0xdc2043c0230951))) (q (q (w 0x8c1b740978046 0x3160118404815f 0x2a0a066c02312a1 0x8c4d540d58046) (w 0x3ce0118b7c81b7 0x2e6a07ec02317dd 0x8c60841018046 0x42601188e6820b)) (q (w 0x1aea085c0231b2d 0x8c355410f8046 0x4e6011833a824b 0x4b20a3c0230d91) (w 0x8c02a412d8046 0x23e011808e80ab 0xba20a7c02307ad 0x5a40b840238046))))) (q (q (q (q (w 0x56e2ab80d282a7 0x34a0b0c1db01a5 0x6940694085810a 0x5a60ec80d282cb) (w 0x34a0b5c1a301a5 0x81c06940838106 0x5c62ae80d282db 0x2bda0c1c20501a5)) (q (w 0x2cc4069419f83f2 0x6965b780d28347 0x6a20dec7c901a5 0x1c1406941a983f2) (w 0x4be09780d28383 0x34a0e2c1f919b1 0x7e471741c793b6 0x73654680d28393))) (q (q (w 0x34a0e8c1f914ad 0x43c06941b18362 0x66e0cd80d2821f 0x34a0e9c2f101a5) (w 0x4e406941d9919e 0x76e67c80d28273 0x34a0f2ccbf01a5 0x94069417f82fe)) (q (w 0x6be0fc81ae804b 0x34a0f6c2a301a5 0x4b406941f3866e 0x15602a80d2825b) (w 0x34a013c02701a5 0x2f2c06940098012 0x7e618a80d283ef 0x34a0fec2ef01a5)))) (q (q (q (w 0x7a4069412b8256 0x12f425b857a81a7 0xa8427385aa83d3 0x31416783b1099e) (w 0x194413180cf00f2 0x1e609b86c70262 0x2b6a102c27310b9 0x46c05782cf1616)) (q (w 0x2ba076c54f01da 0x13ec2a68adb153e 0x12bc17a83b48237 0x41417b42078a9a) (w 0x25a082c1710272 0xc62ac8031073a 0x23ca106c4af03a1 0x1845a2420f8a7a))) (q (q (w 0x84e320874880c3 0x236c5a282d71a45 0xa0c00a406180c2 0xd640eb8328842f) (w 0x35cc436421997b2 0x1ee410c422190be 0xa3c52784bb0fda 0x12b41918d73189e)) (q (w 0x4c445b81030d66 0x1ac09f86d7114e 0x21841a6881e80d7 0x75a035c06b0433) (w 0x43426f828f06ae 0x213c411886b040a 0x1acc03587e90f62 0x1ae09888b70206)))))) (q (q (q (q (q (w 0xc8a086c22110d1 0x30a0ebc83d18ae 0x86408186e109d2 0x83e20e820e8433) (w 0x7d42268223131e 0x1cec6448107143e 0x208c42e886b040a 0x1c4435982190fd2)) (q (w 0x1bcc09f88a70206 0x75c41f4107826e 0x7d611b801483af 0x5210cc5b10029) (w 0x4a400a416182c2 0x88614a80148253 0x52093c1270029 0xa6c00a4229853a))) (q (q (w 0x8be14b80148457 0x52118c2170461 0x5a400a40b18162 0x8d6148801482d3) (w 0x52079c0f30029 0x6f400a423795d6 0x8e610b82d0837b 0x52123cbe70029)) (q (w 0x70400a42539792 0x9565d480148383 0x18ca097c12f0029 0x42400a425f842e) (w 0x42e08580148213 0x52132cc5f0029 0x223c00a41d983b2 0x9a6140801484cf)))) (q (q (q (w 0x520bfc17f0029 0x85c00041ed83da 0x7ce0f980148003 0x52096c12d0029) (w 0x9c00a41138226 0x260048014804f 0x520fbc1f70029 0x34c00a41218242)) (q (w 0x34e10b81ee802b 0x284051820b0afd 0x33f409840a181ba 0x1fb453185788147) (w 0x2f0442f41ef8416 0x9ce0168138842f 0x9de6f880fb0e9d 0xd2c13b800b10c1))) (q (q (w 0x8f41c5820e8017 0x5bc11386b10316 0x1d2c102886b0646 0x2c42e87e91912) (w 0x5ec09c823f059e 0x440868d6102da 0x40c38887030dc2 0x5a4058813f114e)) (q (w 0x12cc0f981bf03ae 0x16602c88608017 0x62e3f28d730fd9 0x22c104c1510411) (w 0x40c359806b041f 0x4408684b303e6 0x2c25981f303ae 0xd2c02c406b837e))))) (q (q (q (q (w 0x1cec10f822e80b3 0x7cc00881df00b2 0x40c37080270966 0x83a086c1370de6) (w 0x41e08186b3020e 0x206a035c06b0219 0x2a1c077410d82e6 0x6fc0b0803a81df)) (q (w 0x75e25981f282e7 0x1a5407083cb14e1 0x8f42bc825b09a2 0x21ac0a081e1148e) (w 0x1fa4644873b040a 0x4402c884f10ba 0x4c445b83530222 0x40c38186e10012))) (q (q (w 0x4dc379813f114e 0x2e035800b03ae 0x16642e8cf11045 0x8640ad89950381) (w 0x20946c88bd882b7 0x1acc008810710d2 0x2c259815b0206 0x15c00a400b80d6)) (q (w 0x52c065806903be 0x50445b80cf01ca 0x1f7c03581110262 0x12cc0ad40158016) (w 0x1ac005801503be 0x5608a80ca8017 0x158c03480910271 0x1ae09888b701ca)))) (q (q (q (w 0xad40f0832b13b9 0x38c3c987e9068a 0x291c0a5804101be 0x22dc06580150292) (w 0x9ac08186b30262 0x70200ac1370de6 0x342048c15b037a 0xe0c1cb8bd9062e)) (q (w 0x40c3598131116e 0x4fc36b80530d16 0x34608186e1021a 0x23c421e80cd1629) (w 0x7ac11c40cd8ede 0x1f5450e8d73076e 0x103406283b113f6 0x1ac434a84650712))) (q (q (w 0x33c0708057019a 0x22dc1a9806711a6 0x47c09b86f30262 0x114c10a40df8246) (w 0x12b400b828f068a 0x40c35987b910ce 0x27ec2bb826281c7 0x2bc04083190326)) (q (w 0xdd41c787ad1096 0x6fc07186b11ae6 0x4e416782ed0346 0xd4c06f8069028a) (w 0x4c432881ed02e2 0x4fc45381030d66 0x47c07c84b303e6 0x2dec0cc40818246))))))) (q (q (q (q (q (q (w 0x218429a869508ca 0x34ec39b40df90b6 0x1acc06f80810fda 0x20625981f30206) (w 0xf406fc6cd0369 0xb3c06f40e3863a 0x1a400b81390582 0x1a5418180e300ce)) (q (w 0x81443588630d62 0x1ec4427885d0fd2 0x164408f81230102 0x4fc45381ed06a6) (w 0x332040c4b303e6 0x33c3f6805701ae 0x3e404081490356 0x15e09888b703da))) (q (q (w 0x8c418f86470575 0x15e4209840f048a 0x1fb41c3886f1406 0x47c3f487e70416) (w 0x5407b83b900d6 0xd4c02b80cb04d6 0x1bcc09f86d703da 0x2c25981f3026e)) (q (w 0x5617080d28017 0x305c256804500fa 0x21ac4308867104e 0x4c445b84b303e6) (w 0x4fc36b80530d16 0x15e6ff832c808b 0x15c1c1805910c5 0x97c276801e80b3)))) (q (q (q (w 0x12b40f582490b12 0x37fc41080510332 0x4340688389103e 0x1c4437084b303e6) (w 0x1ac409f88a70206 0x34a00fc12308ca 0x814411886300fa 0x6ac08f8123003e)) (q (w 0x22dc25981f307ce 0x7e09f86d70262 0x115c1f983570031 0x3942b1811f0246) (w 0x7c065806f0772 0x2f44181805902ba 0x11411986b108ca 0x1acc34f86ad0dae))) (q (q (w 0x14c09f80ef116e 0x12cc0f981310206 0x75c0ef400b8016 0x12cc048400b8016) (w 0xcbc00540198432 0x305c25680148017 0x4fc36b886110ce 0x5609888b701d2)) (q (w 0x7e094812702e9 0xcac1928145056d 0x1c0054045849e 0x8640b082288017) (w 0x3c07f80ae80a3 0x3e1df80e70056 0x33c1a080c90189 0x4640348141001e))))) (q (q (q (q (w 0x55444a808b050e 0x1a42b181ee801f 0x17cc06581050772 0xae09b86f300a6) (w 0xac0058171001d 0x3e028816903ee 0xae0658ceb11b5 0xaa02cc1a70fd9)) (q (w 0x15416782ed02ae 0x14c34f800f010a 0x602007c00b00a2 0x2c028800f02da) (w 0x541798746801f 0xd0403e82130c82 0x4fc36b80530be6 0x540aa8132802b))) (q (q (w 0x6fc13f800f00ae 0x1dd2007c00b00a2 0xcbc0074015805e 0x5341438014801f) (w 0x23c200ac0530be6 0x199433c86711a7a 0x40c37081a3025e 0x9cc0e3405583da)) (q (w 0x1560f68055010a 0x6b452485c70451 0x36c361406b9ac2 0x534067812f029e) (w 0x14c2f9806b00d2 0x32c675806080d7 0xa4016815713a6 0x162e380051492)))) (q (q (q (w 0x27c014c6c30299 0x1ac114800500d2 0x17cc007802700aa 0x2c02880530d3e) (w 0x17cc0144005865e 0x55452d400f80a6 0x1f9c0c587e8804f 0x14110813c8053)) (q (w 0x35cc3a3405182e2 0x2b5c3a580558e92 0x1ae05c8c2080c3 0x52c02b8a7700c1) (w 0xcbc08880530be6 0x140df816100a2 0x8640d881d680a3 0x4e40168a4880af))) (q (q (w 0x28c0f681710346 0x14016c11100ae 0xe4013405180a2 0x14088800b0073) (w 0x14400c80530d5a 0x1e146b98786800b 0x5045dd81190f1a 0x55419780290682)) (q (w 0x8ba00cc00b037e 0x8a42e38a4915fe 0x5540ab801500d2 0x1402b8019065e) (w 0xbc0a040058016 0x5840ab832f0052 0x14088800b037e 0xe200ac005005a)))))) (q (q (q (q (q (w 0x2c00a80530d5a 0x1600280570222 0x2eec3c682b10f0d 0x5613c873e8017) (w 0x7e2002c0070009 0x5da00cc4af0306 0x2d1c488802d8772 0xbe029869f0196)) (q (w 0x6600281d90031 0x8ba01cc18d0009 0x8d40c640198032 0x32028c0050032) (w 0x105411340578596 0xb3c1a4802a80c3 0x1840ef81570062 0x2404a81530106))) (q (q (w 0x8dc25781b30196 0xae02880051ae2 0xac018c1f500ad 0x258a015c0191ac2) (w 0x77c1d480c10412 0x3f4365839e80c3 0x98c3f6406f8226 0xd9402d821318c2)) (q (w 0x1bc0658c05002a 0x55c0aa814f0116 0x1ab42f9821f00c2 0x4c4328805311be) (w 0xac01881370de6 0x12bc56e81850032 0x146b88d61046e 0x4b4002401980a2)))) (q (q (q (w 0x6619780188057 0xc63f681950fb5 0x1f6c3ba81190621 0xe2028c7e70fda) (w 0x32a01cc0190442 0x76c0d987950042 0x4440938129095e 0x1f9c0f887ec80b7)) (q (w 0x16c04580210fd2 0x1400481b30196 0x12bc01c80190222 0xd0403040098056) (w 0x52c02988df06c2 0x17cc00c81110282 0xcbc015800900a6 0x35c40cb81cc8013))) (q (q (w 0x64090818c8033 0x79200cc0050012 0x14004801902fe 0x2f42c683c08013) (w 0x23200cc1f504a2 0x66063801902a2 0x16a42c081190015 0x1a7c3888b47081a)) (q (w 0x32c0298103023a 0x21a005c16112c6 0x10341ba80af1742 0x1a7c3708b4701d6) (w 0x2c13f80530206 0x5ec0fb81690032 0x137427380b10336 0x35c40c184e5059e))))) (q (q (q (q (w 0x1d40658161095e 0x2e002816d0012 0x218c41183a917b9 0x5cc34586e10186) (w 0x660b080530206 0x5f408986cb0e5d 0x17cc37080bb1bfe 0x554029810300a2)) (q (w 0x2c448801904fe 0x137427284e7059e 0x5842578d710306 0xb4018400b800a) (w 0x74c27280cb059e 0x146b8816503fa 0x2e0058161095e 0x1400582210319))) (q (q (w 0xdf413780f48017 0x8600582528033 0x169c2d484d7028d 0x35c4524822f16ca) (w 0x2401081750106 0x15a010c00b000a 0x1407984af004a 0x7d4117402d8042)) (q (w 0x860058021005a 0x50c22f80f103bd 0x10d42068065005b 0xe600480c50512) (w 0x1944018c1e70061 0x32c44881850262 0x87c11d80ad0072 0x94c006822f048e)))) (q (q (q (w 0x35c411b84af004a 0x36010800b000a 0x2ac01cc94d006d 0x91c11d80c5081a) (w 0x2c0068963045e 0x84015805311be 0x91c11d806c801b 0x2c004800d045e)) (q (w 0x15e005822e801b 0x61402b821f0061 0x3432880cb1122 0x35c401584af0262) (w 0xb2006c021000a 0x864144843500c6 0x16a4206822f02ce 0x614018402d8012))) (q (q (w 0x194401680cb1122 0x7d4125824d0262 0x146b8822f043e 0x3411482190242) (w 0xe2016c0210016 0x353a018c96301e2 0x10d46a1889119d6 0x9342d4840d0062)) (q (w 0x4c4328822f043e 0x8640908d7100a2 0x84006802d0452 0x3600580050012) (w 0x69406580e500bd 0x49c09480190f2a 0x3cc25780051ae2 0x2a8400c4021801a))))))))) (q (q (q (q (q (q (q (w 0x47452380588033 0x32c02985f30d5a 0x3cc25780210032 0x660068111000a) (w 0x78c1908bcd144d 0x4a413281630cf2 0x4440028d71024e 0x8416581788043)) (q (w 0x1401584af004a 0xda010c00d0032 0x1ab44b18a9d0356 0x1ac48b402580a6) (w 0x35c012806d009e 0x32c0888141019e 0x14402985f3148e 0x8400f810b0222))) (q (q (w 0x14004800d0032 0x48408784ae801b 0x35c40b28a49171e 0x2e002800b001a) (w 0x6c413382e50339 0x9346a0400d800a 0xe8449880ca8033 0xda010c0890236)) (q (w 0x8410389630372 0x641178111003e 0x5940068ab5081a 0xd9c12a812b059e) (w 0x13ec08581b1095e 0x2e00280090016 0x24005816b04d1 0x23dc6494005800a)))) (q (q (q (w 0x11c5cc4009827e 0x3cc004400b8342 0xa2004c1bf000a 0x1402988df0016) (w 0x373c03880548017 0x55468581ff001b 0x14c2f981bf0016 0x14004813f11ee)) (q (w 0x1d32005c2370013 0x7e42f8019861a 0x21844338c451c91 0x103411340218fda) (w 0x32c0aa80c50d1e 0x4dc379857b0586 0x160c00f8a62804b 0x1a3c21b809c803f))) (q (q (w 0x31420682f9057a 0x9410582170196 0x8400f857b0586 0x91c10f823b0e76) (w 0x14c46f8009045e 0x4dc379813f114e 0x32005c0050016 0x69c007826303f6)) (q (w 0x2e4a006cceb0196 0x55424185f70a0e 0x844158400f9c96 0x55c00189630a6a) (w 0x564036800c8007 0x342c09b85ef0d5a 0x2172006c0530be6 0xc6e787e9039e))))) (q (q (q (q (w 0x2d40078d0b001a 0x87c11d80ad1c3e 0x1c441178253048e 0x14c08185f30dc2) (w 0x14004800b046e 0x972005c1090013 0x772006c22304e2 0x604163870d06ea)) (q (w 0x237c2a780ed0202 0x3e09f88a700a6 0x8b422682930341 0x2084026881b095a) (w 0x1ec03f8071001e 0x229c00681cf00d2 0x4dc37985ef027e 0x1400c8005031e))) (q (q (w 0x13dc16486d0801f 0x9644f980b70612 0x160c0818703030e 0x7e100801981c2) (w 0x14c2f980670296 0x22ac3d4813f11ee 0x14007885f10c2 0x104009400f8abe)) (q (w 0xc8c14780170a7a 0xd0c0534013843a 0x41218721017e 0x740b740178152) (w 0x52c02180170322 0x1c4402985f300ce 0x8f409b86f30af6 0x40c381813f114e)))) (q (q (q (w 0x90c1698720802f 0x60400082b50fbe 0x1a403d80771856 0x15ec11e80a9002e) (w 0x82c3f58a630fce 0x1f843f281ef0fda 0x229c379800f0f26 0x40c09f81370e06)) (q (w 0x600480050016 0x394065828900f1 0x4dc2f7818f04c6 0x6dc68a4017800a) (w 0x133427c82ff05be 0x77200ec18f12fe 0x8604b8375184a 0x7600e84ad0e91))) (q (q (w 0xb6415a86d10cf6 0xb1c00b815f045a 0x229c2c8855f01da 0x63c09b85ef027e) (w 0x1dc03f807b00d2 0x4a00bc00500e2 0x29412081d50526 0x38c0a0826104c6)) (q (w 0x12b4724816f05fe 0x2084413881b0f36 0x1ec03f8077002e 0x16442af818f039e) (w 0x4dc2f7813f114e 0x1740624013800a 0x35c0658767087a 0x17cc0338563019e)))))) (q (q (q (q (q (w 0x4c455801300a6 0x24000800b000a 0x724000c00906be 0xbfc01e4009800a) (w 0x5e4e5813e8017 0xe8a012c1090011 0x61c1d7402981ba 0x80403381c30396)) (q (w 0x22ac09f88f7002e 0x211c3d4823f000a 0xae012885b0002 0xad433d86d30039) (w 0xa403d807f00e2 0x5742c8818f0abe 0x229c1b481cf007e 0xac09b85ef027e))) (q (q (w 0x24012800f000a 0x70c05081888013 0x5c10080670396 0x4dc379813f11ee) (w 0x1f943f0823f13c6 0x1401280090fce 0x3cc39e40018002 0x14c2f98cd50066)) (q (w 0x2600280010222 0x14c2f98cd50e8d 0xf2007c111000a 0x5bc398874d09de) (w 0x63c0c080111c92 0x1409f88a70026 0x5bc275803c8027 0x63c3a487311c92)))) (q (q (q (w 0x25fc00584cc802f 0x4fc45387b1040a 0x229c0098017031e 0x50466a8033027e) (w 0x17cc0a5807700d2 0x24007811100a6 0x5ba009c0050002 0x20843cd8e490016)) (q (w 0x229c007818f0026 0x1dc0a08033027e 0x2402985f30296 0x26400280010222) (w 0x40888131116e 0x1d40d94001800a 0x245c781a88013 0x32a004c0050ab2))) (q (q (w 0x87c115400b8726 0x4e0858000801f 0x2954025801b0189 0x5e011876f087a) (w 0xa00dc0d10139 0x1c44370801b02a2 0x5443b540038206 0x5c0a580031776)) (q (w 0x14c2f985630196 0x4c03380cf01ae 0xec459240038002 0x1d7421e80c502a2) (w 0x35c06580170006 0x17cc0338563019e 0x2eb400080530d5a 0xd040244003800a))))) (q (q (q (q (w 0xd742348034802f 0x335c41c80fb0396 0xd0400888430076 0x40c388868b01a2) (w 0x374098890d1c5a 0x17cc0a5806701c2 0x21a200dc00500a6 0x131c00b801b003e)) (q (w 0x19c098890d1c5a 0x1402985f30296 0x2fc09a809a802f 0x2684412875d06aa) (w 0x35c00b88271bfe 0x14c2f980670296 0xc5d681030e22 0xe00280130002))) (q (q (w 0x3a417d811705c5 0x131c60b8d1306ba 0x1471685630d16 0x38406e8131121a) (w 0x5e02985f300ce 0xc84078840d0249 0xa4a00dc3ad1086 0x3413a825703d2)) (q (w 0x160c00c80b70406 0x139c1a080110036 0x131c00b821b038a 0x1bcc08187030ca2) (w 0x52c0e8855f026e 0x4c448680051c5a 0x19c07080dd019e 0x14c2f985630196)))) (q (q (q (w 0x7c412400d895e 0x52c716800d104e 0x14c2f984c700ce 0x7442af8131121a) (w 0xc5d68005095e 0xe00980050002 0xec4255800f0afd 0x32c0888a0f0012)) (q (w 0x19c2b1814b019e 0x4dc37980530be6 0x3600282d50432 0x2406582d50ac5) (w 0x14c2f9800d095e 0x24005400d800a 0x2ea005c10b095e 0x3e08186e10a6a))) (q (q (w 0x14040cf84e71b9e 0x11a415d40118ab2 0x3ec27980930582 0x543a68be3045a) (w 0x3c29a84b90666 0x40c388807b00ee 0x4ec36a81370de6 0x2403887490022)) (q (w 0x340058013095e 0x373c00280010006 0x400180050016 0x2c9c0dd81ae8013) (w 0x82005c55916ea 0x1acc0348071059e 0x15640818067005e 0x2c06580e503a2))))))) (q (q (q (q (w 0xc644ba400d895e 0x1a4038808f0e5e 0x32c00681550726 0x2400984af0016) (w 0xe0008003000a 0x3bc3ef82870749 0x9b41b940098212 0x2e3ed80331856)) (q (w 0x1ab400580270fbd 0x14615800900a6 0x19f422b40098006 0xc0c1c4824f081e) (w 0x1ac423286950772 0x14c35683530fc2 0x400480730196 0x143400187ed073e))) (q (q (w 0x2c0d387de8017 0x1cc06580530d5a 0x1fb41cf80010012 0xe24022400b8006) (w 0xe1c23283b901b2 0x1e4c26387df0d62 0x1ab42f983530fc2 0x1cc06587e900a6)) (q (w 0x69c3f387ed073e 0x1fa402986ad0016 0x2403980cb0fda 0x2e001839f0002) (w 0xa62006c21901a9 0x1f7c48882250166 0x69c53187eb0196 0x14c35987030d5a)))) (q (w 0x157c006820d0206 0x2403980cb0016 0x131c001839f0fda 0x380050002) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h72 h79 h92 h94 h95 h96 h97 h109 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1606 96)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1182 88)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2485004 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4063,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2214,Z3392⟩,⟨Z323,(R Z1420 u32 32),Z2368,Z3670⟩,⟨Z579,(R u34 Z1803 34),Z2682,Z3854⟩,⟨(R u82 Z914 82),Z2018,Z2965,Z3953⟩⟩,⟨⟨⟨Z113,Z4109,Z113,Z113⟩,Z1236,Z2239,Z3467⟩,⟨(R u1 Z420 1),Z1506,(R u80 Z2470 80),Z3724⟩,⟨(R u15 Z632 15),(R u45 Z1866 45),Z2743,Z3882⟩,⟨Z960,Z2045,(R Z3096 u59 59),Z3996⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4137,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1290 18),Z2262,Z3540⟩,⟨Z471,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R Z695 u16 16),(R u34 Z1918 34),Z2768,(R Z3909 u72 72)⟩,⟨Z1025,(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3200 u61 61),Z4020⟩⟩,⟨⟨⟨Z281,(R Z4157 u126 126),Z281,Z281⟩,(R (R Z1366 u31 31) u59 59),(R u45 Z2330 45),Z3602⟩,⟨(R u15 Z529 15),Z1769,(R Z2644 u123 123),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u47 47) u55 55),Z2871,Z3931⟩,⟨Z1070,(R u98 Z2158 98),Z3319,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4085,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1161 88),(R Z2221 u123 123),Z3417⟩,⟨(R (R Z348 u72 72) u79 79),(R (R Z1469 u31 31) u61 61),(R u127 Z2416 127),Z3684⟩,⟨(R Z590 u16 16),(R u34 Z1813 34),Z2697,Z3861⟩,⟨Z924,Z2025,(R u57 Z2971 57),Z3957⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,Z2243,Z3493⟩,⟨(R u1 Z426 1),Z1510,(R Z2482 u128 128),Z3737⟩,⟨Z652,Z1881,Z2748,Z3886⟩,⟨Z964,(R Z2060 u72 72),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1306 18),Z2269,Z3559⟩,⟨Z501,(R u98 Z1740 98),Z2610,Z3789⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1937 98),(R Z2805 u126 126),(R Z3913 u72 72)⟩,⟨Z1038,Z2117,(R u127 Z3255 127),Z4026⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u45 Z2335 45),Z3632⟩,⟨Z542,Z1780,Z2652,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),Z2005,(R (R Z2884 u24 24) u55 55),Z3935⟩,⟨Z1076,Z2172,Z3327,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4095,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u88 Z1212 88),Z2227,Z3439⟩,⟨(R (R Z374 u16 16) u24 24),Z1491,Z2446,Z3691⟩,⟨Z618,(R u98 Z1828 98),Z2719,Z3873⟩,⟨Z936,Z2029,Z3071,Z3982⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,Z1256,Z2253,Z3500⟩,⟨(R u65 Z443 65),(R Z1522 u32 32),(R Z2537 u97 97),Z3756⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1903 u97 97) u109 109),Z2752,(R Z3898 u72 72)⟩,⟨(R u18 Z972 18),Z2064,(R u127 Z3165 127),Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4146,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1337 u92 92) u94 94),(R u45 Z2283 45),Z3579⟩,⟨(R u15 Z513 15),Z1751,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R u96 (R u80 Z815 80) 96),Z1955,(R u127 Z2841 127),Z3918⟩,⟨Z1046,(R u34 Z2135 34),(R u63 Z3266 63),Z4030⟩⟩,⟨⟨(R u15 Z308 15),Z1398,(R u45 Z2339 45),Z3639⟩,⟨Z554,Z1792,Z2656,Z3835⟩,⟨(R u82 Z901 82),Z2009,(R u88 Z2904 88),Z3941⟩,⟨(R u18 Z1094 18),(R (R Z2195 u47 47) u59 59),Z3335,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4105,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 (R u88 Z1223 88) 96),Z2231,Z3462⟩,⟨(R u1 Z408 1),(R (R Z1495 u94 94) u95 95),(R (R Z2460 u16 16) u47 47),Z3718⟩,⟨(R u45 (R u15 Z622 15) 45),Z1852,(R (R Z2726 u55 55) u61 61),Z3877⟩,⟨Z948,Z2039,Z3091,Z3986⟩⟩,⟨⟨⟨Z194,Z4133,Z194,Z194⟩,Z1273,Z2257,Z3525⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨Z691,(R u34 Z1910 34),Z2757,(R Z3902 u72 72)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u57 (R u45 Z2076 45) 57),Z3193,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z247,(R Z4152 u126 126),Z247,Z247⟩,Z1349,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3591⟩,⟨(R u15 Z519 15),Z1764,Z2636,Z3809⟩,⟨(R u80 (R (R Z825 u72 72) u79 79) 80),Z1971,(R u127 Z2849 127),Z3924⟩,⟨Z1063,(R u98 Z2148 98),(R u63 Z3272 63),Z4036⟩⟩,⟨⟨(R u15 Z315 15),Z1410,Z2344,Z3649⟩,⟨(R Z561 u79 79),Z1799,Z2673,Z3841⟩,⟨(R u82 Z907 82),Z2014,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3947⟩,⟨Z1129,Z2200,Z3343,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4064 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2217 u123 123),Z3395⟩,⟨Z342,Z1447,(R (R Z2376 u109 109) u126 126),Z3680⟩,⟨Z585,(R u34 Z1810 34),Z2690,Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),Z2019,(R u57 Z2966 57),Z3954⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1239 57),Z2240,Z3488⟩,⟨(R u1 Z421 1),Z1507,(R u80 Z2474 80),Z3729⟩,⟨(R u45 (R u15 Z633 15) 45),(R u45 Z1867 45),Z2744,Z3883⟩,⟨Z961,Z2051,Z3111,Z3999⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4139,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1293 18),Z2265,Z3542⟩,⟨Z472,(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R Z722 u94 94),(R u34 Z1922 34),Z2776,(R Z3910 u72 72)⟩,⟨Z1027,(R (R Z2112 u97 97) u109 109),(R Z3201 u61 61),Z4022⟩⟩,⟨⟨⟨Z282,Z4158,Z282,Z282⟩,(R (R Z1367 u31 31) u59 59),(R u45 Z2331 45),Z3604⟩,⟨(R u15 Z530 15),Z1770,(R Z2645 u123 123),Z3827⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,(R Z2880 u55 55),Z3932⟩,⟨Z1071,(R u98 Z2160 98),Z3321,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 Z1162 88),(R Z2222 u123 123),Z3432⟩,⟨(R (R Z350 u72 72) u79 79),(R (R Z1470 u31 31) u61 61),(R u127 Z2425 127),Z3686⟩,⟨(R u80 Z598 80),(R u34 Z1815 34),Z2699,Z3863⟩,⟨Z926,Z2026,Z2991,Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),Z2244,Z3495⟩,⟨Z429,Z1519,Z2488,Z3738⟩,⟨(R (R Z666 u79 79) u109 109),Z1888,Z2749,Z3891⟩,⟨Z966,(R Z2061 u72 72),(R (R Z3121 u92 92) u123 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4143,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1322 82),Z2271,Z3575⟩,⟨(R Z507 u66 66),(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1942 98),(R u127 Z2834 127),(R Z3914 u72 72)⟩,⟨Z1039,(R u34 Z2119 34),(R u127 Z3260 127),Z4027⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4164 u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u45 Z2336 45),Z3633⟩,⟨Z546,Z1789,Z2653,Z3831⟩,⟨(R u18 Z891 18),Z2006,Z2891,Z3936⟩,⟨(R u18 Z1081 18),Z2174,Z3328,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4099,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 (R u88 Z1213 88) 96),Z2228,Z3452⟩,⟨(R (R Z377 u16 16) u24 24),Z1492,(R Z2456 u47 47),Z3694⟩,⟨(R u15 Z619 15),(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z937,Z2030,Z3085,Z3983⟩⟩,⟨⟨⟨Z159,Z4120,Z159,Z159⟩,Z1262,Z2254,Z3517⟩,⟨(R u65 Z446 65),(R Z1526 u32 32),(R (R Z2538 u97 97) u121 121),Z3758⟩,⟨Z671,(R (R Z1904 u97 97) u109 109),Z2753,(R Z3899 u72 72)⟩,⟨(R u18 Z973 18),(R u45 Z2065 45),(R (R (R Z3175 u109 109) u121 121) u126 126),Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4149,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1341,(R u45 Z2285 45),Z3581⟩,⟨Z516,Z1752,Z2624,Z3800⟩,⟨(R u80 Z816 80),Z1958,(R u127 Z2843 127),Z3920⟩,⟨Z1051,(R u34 Z2137 34),(R u63 Z3267 63),Z4032⟩⟩,⟨⟨(R u15 Z309 15),Z1402,Z2341,Z3641⟩,⟨Z558,(R Z1794 u97 97),Z2664,Z3837⟩,⟨(R u82 Z902 82),Z2010,(R Z2906 u128 128),Z3943⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z2196 u47 47) u59 59),Z3337,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4106,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 (R u88 Z1226 88) 96),Z2233,Z3463⟩,⟨(R u1 Z411 1),(R (R Z1496 u94 94) u95 95),(R u80 Z2465 80),Z3719⟩,⟨(R u45 Z628 45),(R u45 Z1854 45),Z2731,Z3879⟩,⟨Z950,Z2040,(R Z3092 u59 59),Z3993⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4134,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1285 u121 121),Z2258,Z3536⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R Z692 u16 16),(R u34 Z1911 34),Z2761,(R Z3904 u72 72)⟩,⟨(R u82 Z1000 82),(R u45 Z2077 45),Z3194,(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z249,Z4153,Z249,Z249⟩,Z1355,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3595⟩,⟨Z522,Z1765,(R Z2641 u123 123),Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1979 u47 47) u55 55),(R u127 Z2850 127),Z3926⟩,⟨Z1064,(R u98 Z2151 98),(R Z3290 u32 32),Z4038⟩⟩,⟨⟨(R u15 Z317 15),Z1414,Z2345,Z3651⟩,⟨(R Z563 u79 79),(R u34 Z1800 34),Z2678,Z3842⟩,⟨(R u82 Z909 82),Z2015,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3949⟩,⟨Z1141,Z2203,Z3352,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1156 88),(R Z2219 u123 123),Z3405⟩,⟨Z345,Z1453,(R (R Z2380 u109 109) u126 126),Z3682⟩,⟨(R Z587 u16 16),(R u34 Z1811 34),Z2691,Z3859⟩,⟨Z917,Z2020,(R u57 Z2968 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1241,Z2241,Z3489⟩,⟨(R u1 Z423 1),Z1508,(R u80 Z2476 80),Z3733⟩,⟨(R u45 (R u15 Z634 15) 45),(R u45 Z1872 45),Z2746,Z3884⟩,⟨Z962,Z2054,(R (R Z3118 u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4140 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1297 18),Z2266,Z3543⟩,⟨(R Z484 u2 2),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨(R u15 Z735 15),(R u98 Z1932 98),Z2782,(R Z3911 u72 72)⟩,⟨Z1032,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4023⟩⟩,⟨⟨⟨Z293,Z4160,Z293,Z293⟩,Z1381,(R u45 Z2332 45),Z3613⟩,⟨(R u15 Z531 15),Z1777,(R Z2646 u123 123),Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,(R (R Z2881 u24 24) u55 55),Z3933⟩,⟨Z1072,(R u98 Z2163 98),Z3323,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1181 u95 95),Z2223,Z3434⟩,⟨(R (R Z351 u72 72) u79 79),(R (R Z1471 u31 31) u61 61),(R (R Z2430 u79 79) u109 109),Z3689⟩,⟨(R u80 Z604 80),(R u98 Z1826 98),Z2700,Z3866⟩,⟨Z934,Z2027,Z3007,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),Z2250,Z3496⟩,⟨(R u65 Z440 65),Z1520,(R u57 Z2499 57),Z3739⟩,⟨(R (R Z667 u79 79) u109 109),Z1894,Z2750,(R Z3895 u72 72)⟩,⟨Z967,(R Z2062 u72 72),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4144,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1323 82),Z2275,Z3577⟩,⟨(R Z509 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1943 98),(R u127 Z2837 127),(R Z3916 u72 72)⟩,⟨Z1043,(R u34 Z2122 34),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4028⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4167 u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1393 u95 95) u123 123),(R u45 Z2337 45),Z3635⟩,⟨Z547,Z1790,Z2654,Z3832⟩,⟨(R u18 Z894 18),Z2007,(R u88 Z2892 88),Z3938⟩,⟨(R u18 Z1082 18),(R (R Z2191 u47 47) u59 59),Z3331,(R Z4049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4101 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 Z1215 88),Z2229,Z3456⟩,⟨(R (R Z378 u16 16) u24 24),Z1493,(R (R Z2458 u16 16) u47 47),Z3707⟩,⟨(R u15 Z620 15),(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z940,Z2031,Z3086,Z3984⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4122,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1264,Z2255,Z3521⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2539 u97 97) u121 121),Z3759⟩,⟨Z681,Z1905,Z2755,(R Z3900 u72 72)⟩,⟨(R u18 Z974 18),Z2068,Z3188,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1343,(R u45 Z2294 45),Z3582⟩,⟨(R u15 Z517 15),Z1754,Z2627,Z3803⟩,⟨(R u96 (R u80 Z819 80) 96),Z1959,(R u127 Z2846 127),Z3922⟩,⟨Z1057,Z2140,(R u63 Z3269 63),(R Z4033 u126 126)⟩⟩,⟨⟨Z310,Z1403,Z2342,Z3642⟩,⟨(R Z559 u79 79),(R Z1795 u97 97),Z2665,Z3839⟩,⟨(R u82 Z903 82),Z2011,(R u57 Z2922 57),Z3944⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2197,Z3339,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4107,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 (R Z1231 u72 72) 88),Z2235,Z3464⟩,⟨(R u1 Z414 1),(R (R Z1497 u94 94) u95 95),Z2466,Z3721⟩,⟨(R u15 Z630 15),Z1855,Z2733,Z3880⟩,⟨Z951,Z2042,(R Z3093 u59 59),Z3994⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4135,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1286 u121 121),Z2259,Z3538⟩,⟨Z455,(R u34 Z1719 34),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R Z693 u16 16),(R u34 Z1916 34),Z2762,(R Z3906 u72 72)⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u57 (R u45 Z2083 45) 57),(R Z3198 u61 61),Z4017⟩⟩,⟨⟨⟨Z261,Z4154,Z261,Z261⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3596⟩,⟨(R u15 Z524 15),Z1766,(R Z2642 u123 123),Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1982 u47 47) u55 55),(R u127 Z2852 127),Z3928⟩,⟨Z1065,(R u98 Z2154 98),Z3317,Z4039⟩⟩,⟨⟨(R u15 Z318 15),(R Z1415 u32 32),Z2348,Z3661⟩,⟨Z565,(R u34 Z1801 34),Z2679,Z3848⟩,⟨(R u82 Z910 82),Z2016,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3950⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2205,Z3357,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1158 88),(R Z2220 u123 123),Z3412⟩,⟨(R (R Z347 u72 72) u79 79),Z1455,(R u127 Z2414 127),Z3683⟩,⟨(R Z588 u16 16),(R u34 Z1812 34),Z2696,Z3860⟩,⟨Z922,Z2021,(R u57 Z2969 57),Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4113 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),Z2242,Z3491⟩,⟨(R u1 Z424 1),Z1509,(R u80 Z2479 80),Z3735⟩,⟨Z650,Z1875,Z2747,Z3885⟩,⟨Z963,(R Z2059 u72 72),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4002⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4141,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1299 18),Z2268,Z3553⟩,⟨Z491,(R u98 Z1739 98),Z2594,Z3787⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1936 98),(R Z2804 u126 126),(R Z3912 u72 72)⟩,⟨Z1037,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u127 Z3254 127),Z4025⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4161 u126 126),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u45 Z2333 45),Z3620⟩,⟨Z541,Z1778,Z2647,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z1990,(R (R Z2883 u24 24) u55 55),Z3934⟩,⟨Z1074,Z2170,Z3325,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4093,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 (R u88 Z1210 88) 96),Z2224,Z3437⟩,⟨Z366,(R (R Z1473 u31 31) u61 61),Z2435,Z3690⟩,⟨(R Z615 u92 92),(R u98 Z1827 98),Z2706,Z3868⟩,⟨Z935,Z2028,(R (R Z3016 u121 121) u126 126),Z3981⟩⟩,⟨⟨⟨Z146,Z4118,Z146,Z146⟩,(R u57 Z1254 57),Z2252,Z3498⟩,⟨(R u65 Z441 65),(R Z1521 u32 32),Z2511,Z3741⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1900 u97 97) u109 109),Z2751,(R Z3896 u72 72)⟩,⟨Z969,(R Z2063 u72 72),(R (R Z3123 u92 92) u128 128),Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4145,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1334 82),(R u45 Z2281 45),Z3578⟩,⟨Z512,Z1746,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1948 98),(R u127 Z2840 127),(R (R Z3917 u72 72) u126 126)⟩,⟨Z1044,(R u34 Z2125 34),(R u63 Z3265 63),Z4029⟩⟩,⟨⟨Z307,Z1397,(R u45 Z2338 45),Z3637⟩,⟨Z548,Z1791,Z2655,Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),Z2008,(R u88 Z2898 88),(R Z3939 u126 126)⟩,⟨(R u18 Z1083 18),(R (R Z2193 u47 47) u59 59),Z3333,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 (R u88 Z1217 88) 96),Z2230,Z3460⟩,⟨Z406,(R (R Z1494 u94 94) u95 95),(R (R Z2459 u16 16) u47 47),Z3716⟩,⟨(R u15 Z621 15),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨Z941,Z2032,Z3087,Z3985⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z4123 u126 126),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1267,Z2256,Z3524⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨Z688,(R u34 Z1906 34),Z2756,(R Z3901 u72 72)⟩,⟨(R u18 Z985 18),(R u57 (R u45 Z2070 45) 57),Z3192,Z4014⟩⟩,⟨⟨⟨Z244,(R Z4151 u126 126),Z244,Z244⟩,Z1344,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3589⟩,⟨(R u15 Z518 15),Z1763,Z2630,Z3806⟩,⟨(R u96 (R u80 Z822 80) 96),Z1962,(R u127 Z2847 127),Z3923⟩,⟨Z1058,(R u98 Z2145 98),(R u63 Z3270 63),Z4034⟩⟩,⟨⟨(R u15 Z314 15),Z1404,Z2343,Z3644⟩,⟨(R Z560 u79 79),(R Z1796 u97 97),Z2670,Z3840⟩,⟨(R u82 Z906 82),Z2013,(R u57 Z2932 57),Z3945⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2198,Z3341,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,Z2236,Z3465⟩,⟨(R u1 Z417 1),(R Z1499 u95 95),(R u80 Z2468 80),Z3722⟩,⟨(R u45 (R u15 Z631 15) 45),(R u45 Z1860 45),Z2734,Z3881⟩,⟨Z952,Z2043,(R Z3094 u59 59),Z3995⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4136,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1288,Z2261,Z3539⟩,⟨Z460,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨(R Z694 u16 16),(R u34 Z1917 34),Z2767,(R Z3907 u72 72)⟩,⟨Z1023,Z2094,(R Z3199 u61 61),Z4018⟩⟩,⟨⟨⟨Z262,Z4156,Z262,Z262⟩,(R (R Z1364 u31 31) u59 59),Z2329,Z3598⟩,⟨(R u15 Z525 15),Z1768,Z2643,Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1983 u47 47) u55 55),Z2859,Z3929⟩,⟨Z1069,(R u98 Z2157 98),Z3318,Z4041⟩⟩,⟨⟨(R u15 Z320 15),(R Z1416 u32 32),Z2349,Z3665⟩,⟨Z575,(R u34 Z1802 34),Z2681,Z3849⟩,⟨(R u82 Z912 82),Z2017,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3952⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2211,Z3385,Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
