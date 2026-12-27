import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103916399599773) (lf 1666395090623021106) (lf 141838208024582)) (node (lf 188423) (lf 15906480331) (lf 3522847) (lf 188423)) (node (lf 7046897705) (lf 188022394601542) (lf 3375485) (lf 7046897705)) (node (lf 7852236853) (lf 16242262243) (lf 131955220676686) (lf 7852236853))) (node (node (lf 13356032135) (lf 12953559201) (lf 134706483601589) (lf 13356032135)) (node (lf 10537361547) (lf 1712209) (lf 3375425) (lf 10537361547)) (node (lf 4094009387) (lf 14967005339) (lf 123154966773776) (lf 4094009387)) (node (lf 1107986675685179542) (lf 62129454243881) (lf 2064508) (lf 1107986675685179542))) (node (node (lf 1171471) (lf 113263121064070) (lf 139104597409980) (lf 1171471)) (node (lf 19193315342) (lf 132506252353741) (lf 3359063) (lf 19193315342)) (node (lf 1581225) (lf 15101304989) (lf 123155772080156) (lf 1581225)) (node (lf 1531963) (lf 129207784521898) (lf 1531963) (lf 1531963))) (node (node (lf 5570256915) (lf 1486246156249423882) (lf 3227907) (lf 5570256915)) (node (lf 1482925) (lf 6241820755) (lf 3391851) (lf 1482925)) (node (lf 102816619602099) (lf 1585337444088905816) (lf 126456320278586) (lf 102816619602099)) (node (lf 103366643761306) (lf 1135039063399170220) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 9799024774) (lf 139101174472885) (lf 134706483585203) (lf 9799024774)) (node (lf 83573018345606) (lf 15906611405) (lf 3326245) (lf 83573018345606)) (node (lf 1908905) (lf 1777753) (lf 3383707) (lf 1908905)) (node (lf 16443154611) (lf 1612345848116297798) (lf 128657893703776) (lf 16443154611))) (node (node (lf 2885787659) (lf 178126521466952) (lf 138554908508340) (lf 2885787659)) (node (lf 837755303000948874) (lf 53331750412305) (lf 3178821) (lf 837755303000948874)) (node (lf 15906218155) (lf 122060556288154) (lf 138548129792016) (lf 15906218155)) (node (lf 35737953558569) (lf 132506789404841) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 5301723147) (lf 7047094345) (lf 3129472) (lf 5301723147)) (node (lf 123705863938193) (lf 132506252353681) (lf 3244381) (lf 123705863938193)) (node (lf 1974465) (lf 14832738461) (lf 1277980) (lf 1974465)) (node (lf 32439015923739) (lf 62129722712109) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 14161207443) (lf 13893197963) (lf 3449251) (lf 14161207443)) (node (lf 1324114368224616454) (lf 7852499029) (lf 3375473) (lf 1324114368224616454)) (node (lf 133603213615283) (lf 123709890896033) (lf 138550948364346) (lf 133603213615283)) (node (lf 35738222026797) (lf 1657395039200706640) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 4764852231) (lf 139100905906333) (lf 1108019665061036210) (lf 4764852231)) (node (lf 7969822186296669536392) (lf 1504246261309063182) (lf 3309875) (lf 7969822186296669536392)) (node (lf 1342130966025822218) (lf 12691792317210304249880) (lf 3506559) (lf 1342130966025822218)) (node (lf 16443220149) (lf 135805189808295) (lf 131956831289446) (lf 16443220149))) (node (node (lf 13624254603) (lf 14228750536) (lf 135805928259766) (lf 13624254603)) (node (lf 8117288054694580748428) (lf 62127843385361) (lf 3162443) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 53332555767837) (lf 126454038577176) (lf 15906349229)) (node (lf 11511056563710483300376) (lf 1630362445917470794) (lf 11511056563710483300376) (lf 11511056563710483300376))) (node (node (lf 13892722831) (lf 14564335817) (lf 8658067553) (lf 13892722831)) (node (lf 123708011454617) (lf 7718199315) (lf 3490145) (lf 123708011454617)) (node (lf 16174817449) (lf 139103322218701) (lf 113261912113206) (lf 16174817449)) (node (lf 1414162721943142426) (lf 132507057873101) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 46731190542357) (lf 5436448843) (lf 3383707) (lf 46731190542357)) (node (lf 127005875314855) (lf 14295916693) (lf 3391859) (lf 127005875314855)) (node (lf 133603213598867) (lf 1013431976714698912) (lf 128655746220096) (lf 133603213598867)) (node (lf 68723570860061) (lf 16175177937) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 11208351879) (lf 1441222253865304120) (lf 2007157) (lf 11208351879)) (node (lf 3959660571) (lf 999913480378728646) (lf 3391803) (lf 3959660571)) (node (lf 12550758539) (lf 14967087315) (lf 100065222246416) (lf 12550758539)) (node (lf 135802102669491) (lf 1108013067185733798) (lf 138554169589866) (lf 135802102669491))) (node (node (lf 11476885643) (lf 5302181895) (lf 14020102025498287898684) (lf 11476885643)) (node (lf 1812127759) (lf 123709085573321) (lf 3457359) (lf 1812127759)) (node (lf 11409866894) (lf 12839492372788570325020) (lf 100066027552796) (lf 11409866894)) (node (lf 106115288719513) (lf 130307900137643) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1187857) (lf 15638012041) (lf 8657838145) (lf 1187857)) (node (lf 1008911880453062800) (lf 16309182611) (lf 3457383) (lf 1008911880453062800)) (node (lf 32439284424723) (lf 15101321423) (lf 1490998) (lf 32439284424723)) (node (lf 102816351084699) (lf 139104396091565) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 204823) (lf 7315529805) (lf 3408159) (lf 204823)) (node (lf 127005875298439) (lf 16443482325) (lf 3252619) (lf 127005875298439)) (node (lf 1482805) (lf 194620672491619) (lf 138551351017536) (lf 1482805)) (node (lf 106115557187757) (lf 64329148555315) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 1138823) (lf 139100906021037) (lf 135806129692883) (lf 1138823)) (node (lf 450583) (lf 13758980237) (lf 3178789) (lf 450583)) (node (lf 1384615) (lf 188022394601494) (lf 3391869) (lf 1384615)) (node (lf 12416622771) (lf 1892455) (lf 1687630) (lf 12416622771))) (node (node (lf 7305658333200028598407) (lf 12953526433) (lf 139104664330421) (lf 7305658333200028598407)) (node (lf 12550643867) (lf 53331750412365) (lf 3473729) (lf 12550643867)) (node (lf 7315365933) (lf 14966939803) (lf 126453501706256) (lf 7315365933)) (node (lf 1107986125593821334) (lf 1621353597059530792) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1140973579) (lf 126457260597382) (lf 139104597278908) (lf 1140973579)) (node (lf 106113677893785) (lf 123709085556881) (lf 3424599) (lf 106113677893785)) (node (lf 1384593) (lf 16980353237) (lf 126454307012636) (lf 1384593)) (node (lf 33539064487979) (lf 1941613) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 14161191059) (lf 13893214411) (lf 3293443) (lf 14161191059)) (node (lf 12081004712) (lf 7852433491) (lf 3457387) (lf 12081004712)) (node (lf 100617462112403) (lf 1585337444088905808) (lf 128655343566906) (lf 100617462112403)) (node (lf 102816283967642) (lf 1974385) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1105927) (lf 139101174472877) (lf 135805995212979) (lf 1105927)) (node (lf 1253401) (lf 1695823) (lf 3309863) (lf 1253401)) (node (lf 1400875) (lf 6510288981) (lf 3408255) (lf 1400875)) (node (lf 12685090997) (lf 1612345848116297766) (lf 131956428636256) (lf 12685090997))) (node (node (lf 1812062219) (lf 1679561) (lf 16577880295) (lf 1812062219)) (node (lf 10478164980977407000588) (lf 62127843434513) (lf 3227973) (lf 10478164980977407000588)) (node (lf 1548461) (lf 122059885199514) (lf 100065759117336) (lf 1548461)) (node (lf 35737953558553) (lf 128108541313192) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 5301723143) (lf 14027399367) (lf 2023647) (lf 5301723143)) (node (lf 123708011454621) (lf 8855378520966094717072) (lf 3342685) (lf 123708011454621)) (node (lf 1974417) (lf 16980353181) (lf 138548935098396) (lf 1974417)) (node (lf 1414163272303001642) (lf 68726792478765) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 12013756563) (lf 129206509461643) (lf 3482023) (lf 12013756563)) (node (lf 12282306727) (lf 14564368595) (lf 3457393) (lf 12282306727)) (node (lf 102816619585683) (lf 123709622460577) (lf 113262583201856) (lf 102816619585683)) (node (lf 35738222026781) (lf 1657395039200673872) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 9597689991) (lf 7084401006900703232156) (lf 1108019665060905138) (lf 9597689991)) (node (lf 1269787) (lf 1504246261309030414) (lf 3424567) (lf 1269787)) (node (lf 12550774955) (lf 123709622493337) (lf 3539327) (lf 12550774955)) (node (lf 1396146674501828630) (lf 1108013067185963206) (lf 1884262) (lf 1396146674501828630))) (node (node (lf 10403045515) (lf 1630279) (lf 2072701) (lf 10403045515)) (node (lf 8117414157133615939732) (lf 62128917192721) (lf 3244363) (lf 8117414157133615939732)) (node (lf 15906218125) (lf 68725987057741) (lf 131951596797976) (lf 15906218125)) (node (lf 106115288719541) (lf 1630362445917470762) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 13892706443) (lf 15638077641) (lf 8658067521) (lf 13892706443)) (node (lf 123708011454609) (lf 1522279351851835410) (lf 3514795) (lf 123708011454609)) (node (lf 1080969475229286544) (lf 123709890863261) (lf 123157516910646) (lf 1080969475229286544)) (node (lf 103916399648939) (lf 132507057873069) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 99516339658901) (lf 6241755211) (lf 3244303) (lf 99516339658901)) (node (lf 12282290311) (lf 14832836821) (lf 3424627) (lf 12282290311)) (node (lf 837769598330101906) (lf 1013431976446263456) (lf 131954281152576) (lf 837769598330101906)) (node (lf 35738221977629) (lf 16175145169) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 13355835527) (lf 1441222253865304120) (lf 1675403390463148084) (lf 13355835527)) (node (lf 3959644179) (lf 999913480378728590) (lf 3440955) (lf 3959644179)) (node (lf 15772115115) (lf 14967087307) (lf 102264245534736) (lf 15772115115)) (node (lf 828762948696850582) (lf 1108012517094375590) (lf 1966192) (lf 828762948696850582))) (node (node (lf 13624369291) (lf 127007486189767) (lf 139104664395965) (lf 13624369291)) (node (lf 157231907782670) (lf 132505178595529) (lf 3490127) (lf 157231907782670)) (node (lf 1581229) (lf 15101305045) (lf 102265050841116) (lf 1581229)) (node (lf 101717107875993) (lf 129758144512202) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 14026940557) (lf 1663051) (lf 3162371) (lf 14026940557)) (node (lf 160532187676712) (lf 133055135768722) (lf 3178857) (lf 160532187676712)) (node (lf 63225878470707) (lf 1827023) (lf 138550679928886) (lf 63225878470707)) (node (lf 846779546229620890) (lf 139104127393965) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 3691175955) (lf 7315628109) (lf 3440927) (lf 3691175955)) (node (lf 1035927981128999046) (lf 16443416725) (lf 3449251) (lf 1035927981128999046)) (node (lf 3825639475) (lf 133606435250403) (lf 123159127523406) (lf 3825639475)) (node (lf 139101174472891) (lf 1666395641519816786) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1204359) (lf 139100906021021) (lf 135806129692851) (lf 1204359)) (node (lf 100615582834835) (lf 14832771277) (lf 3227941) (lf 100615582834835)) (node (lf 12416524455) (lf 188022394503190) (lf 3416479) (lf 12416524455)) (node (lf 12685058227) (lf 57731273482311) (lf 138552290541646) (lf 12685058227))) (node (node (lf 900812294115631238) (lf 106115490054304) (lf 138554908754100) (lf 900812294115631238)) (node (lf 12550627475) (lf 53331750412361) (lf 3522881) (lf 12550627475)) (node (lf 1417387) (lf 122060556353738) (lf 131951059927056) (lf 1417387)) (node (lf 1515577) (lf 1621357445551554600) (lf 1515577) (lf 1515577))) (node (node (lf 1140973575) (lf 5436416071) (lf 139104060407996) (lf 1140973575)) (node (lf 123705863938201) (lf 132506252353737) (lf 3490135) (lf 123705863938201)) (node (lf 1974441) (lf 14832803997) (lf 128653330300956) (lf 1974441)) (node (lf 33539064487963) (lf 68727060930667) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 10403111059) (lf 15772262603) (lf 3326211) (lf 10403111059)) (node (lf 1368103) (lf 6241853525) (lf 3539307) (lf 1368103)) (node (lf 133602945179827) (lf 1585337444088873040) (lf 131953878499386) (lf 133602945179827)) (node (lf 1548349) (lf 1657395039200706664) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1543626759) (lf 139101174472861) (lf 133605898215603) (lf 1543626759)) (node (lf 6789122479188201341064) (lf 44535523106831) (lf 3162411) (lf 6789122479188201341064)) (node (lf 58827831877675) (lf 6510288969) (lf 3441023) (lf 58827831877675)) (node (lf 16443187381) (lf 1612345298024710182) (lf 1835104) (lf 16443187381))) (node (node (lf 5033287691) (lf 1745097) (lf 16577880247) (lf 5033287691)) (node (lf 103914654638235) (lf 62128917192781) (lf 3293509) (lf 103914654638235)) (node (lf 1941677) (lf 1810525) (lf 105563317338136) (lf 1941677)) (node (lf 35737953542169) (lf 131957033337000) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 9961593089371192508422) (lf 14564270279) (lf 2015454) (lf 9961593089371192508422)) (node (lf 106113677861009) (lf 1728595) (lf 3318163) (lf 106113677861009)) (node (lf 12953428113) (lf 139103322218709) (lf 102266795671606) (lf 12953428113)) (node (lf 1414163272303001626) (lf 13429788193594314162220) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 14161240211) (lf 15772246155) (lf 3514795) (lf 14161240211)) (node (lf 15503532199) (lf 14832804051) (lf 3482023) (lf 15503532199)) (node (lf 133603213631667) (lf 1013431976714764496) (lf 123158187999296) (lf 133603213631667)) (node (lf 68723839311931) (lf 13577380161132188991568) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 11208302727) (lf 9298023808193998979228) (lf 1099011914909499570) (lf 11208302727)) (node (lf 1946378259) (lf 1504245711217672206) (lf 3522871) (lf 1946378259)) (node (lf 15772000427) (lf 123709622395033) (lf 83572547584016) (lf 15772000427)) (node (lf 1396146674501730326) (lf 1108013067185963174) (lf 138553901154406) (lf 1396146674501730326))) (node (node (lf 11476787339) (lf 5302198343) (lf 14020102025498824900700) (lf 11476787339)) (node (lf 8117414155484147122316) (lf 123709085573325) (lf 3342667) (lf 8117414155484147122316)) (node (lf 1400999) (lf 53332555702301) (lf 1245208) (lf 1400999)) (node (lf 101717107974297) (lf 1630362445917274154) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13892706439) (lf 15638143177) (lf 8657969249) (lf 13892706439)) (node (lf 864779649611399312) (lf 16309199059) (lf 3162467) (lf 864779649611399312)) (node (lf 1466419) (lf 139103322218653) (lf 126456051843126) (lf 1466419)) (node (lf 103916399648923) (lf 139104127639725) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1237015) (lf 7315497035) (lf 3391773) (lf 1237015)) (node (lf 15503646887) (lf 16443449557) (lf 3309941) (lf 15503646887)) (node (lf 1089971177462849682) (lf 1859683) (lf 133053792796736) (lf 1089971177462849682)) (node (lf 68723839311901) (lf 132506990739664) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 11208417415) (lf 175930450911292) (lf 1675407238955171892) (lf 11208417415)) (node (lf 3959644171) (lf 999913480378695822) (lf 3522875) (lf 3959644171)) (node (lf 15771984011) (lf 14832787611) (lf 105562780467216) (lf 15771984011)) (node (lf 1107986675685277862) (lf 1908841) (lf 138554572243056) (lf 1107986675685277862))) (node (node (lf 13624500363) (lf 113812943986823) (lf 139104127525053) (lf 13624500363)) (node (lf 19193348118) (lf 132506252353743) (lf 3539279) (lf 19193348118)) (node (lf 1417361) (lf 15101305037) (lf 105563585773596) (lf 1417361)) (node (lf 106115288703129) (lf 129758144512170) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 14027071633) (lf 58829174300683) (lf 3187075) (lf 14027071633)) (node (lf 1417385) (lf 1744981) (lf 3342697) (lf 1417385)) (node (lf 63225610002451) (lf 1843297) (lf 105565599039546) (lf 63225610002451)) (node (lf 103366643826858) (lf 1080994218401956012) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 188435) (lf 14027432139) (lf 3473695) (lf 188435)) (node (lf 3825541159) (lf 5973368855) (lf 3187075) (lf 3825541159)) (node (lf 4094107701) (lf 15705358563) (lf 126457662455886) (lf 4094107701)) (node (lf 103916399665309) (lf 1666395641519816754) (lf 103916399665309) (lf 103916399665309))))) (node (node (node (node (lf 1204363) (lf 106115557138589) (lf 134706483716275) (lf 1204363)) (node (lf 100615582834823) (lf 15906513101) (lf 3309861) (lf 100615582834823)) (node (lf 1515689) (lf 188021991850006) (lf 3359103) (lf 1515689)) (node (lf 12148170901) (lf 57731273482279) (lf 126458870415456) (lf 12148170901))) (node (node (lf 1138699) (lf 630857) (lf 134706416484532) (lf 1138699)) (node (lf 12550627467) (lf 62128917192783) (lf 3547567) (lf 12550627467)) (node (lf 12684992683) (lf 122060556353690) (lf 1179664) (lf 12684992683)) (node (lf 35737953558581) (lf 132506789404873) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 5301739535) (lf 5973286983) (lf 1139544861982818492) (lf 5301739535)) (node (lf 106113677893777) (lf 123709085524113) (lf 3211609) (lf 106113677893777)) (node (lf 1581201) (lf 16980353229) (lf 131951865233436) (lf 1581201)) (node (lf 33539064422427) (lf 62129722712141) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 12013723795) (lf 15772278987) (lf 3350935) (lf 12013723795)) (node (lf 56628540137479) (lf 7852466261) (lf 3342701) (lf 56628540137479)) (node (lf 102816485367955) (lf 123709890961617) (lf 1523770) (lf 102816485367955)) (node (lf 35738222026805) (lf 1657386792527921232) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 2617368583) (lf 139100905971869) (lf 1108019665061036242) (lf 2617368583)) (node (lf 7969822190145161576596) (lf 1504246261309063238) (lf 3244331) (lf 7969822190145161576596)) (node (lf 1342104577746755594) (lf 6510288921) (lf 3473791) (lf 1342104577746755594)) (node (lf 12685058197) (lf 135805324288199) (lf 138553498501216) (lf 12685058197))) (node (node (lf 5033385995) (lf 1745101) (lf 16577781943) (lf 5033385995)) (node (lf 121506840682651) (lf 62127843418129) (lf 3342661) (lf 121506840682651)) (node (lf 12684992653) (lf 68725987057749) (lf 113259898847256) (lf 12684992653)) (node (lf 35737953443865) (lf 1925227) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 9731956871) (lf 15638012103) (lf 8658067569) (lf 9731956871)) (node (lf 123705863905425) (lf 7718215763) (lf 3375457) (lf 123705863905425)) (node (lf 12953395345) (lf 123709890928797) (lf 105565330604086) (lf 12953395345)) (node (lf 1414163272302936090) (lf 139104396091627) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 14161436819) (lf 1053955576194228362) (lf 3547567) (lf 14161436819)) (node (lf 100616656707719) (lf 16443416787) (lf 3506545) (lf 100616656707719)) (node (lf 133602945163411) (lf 1013431976714764448) (lf 126456722931776) (lf 133602945163411)) (node (lf 68723570860085) (lf 132507057856721) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 10134610055) (lf 1581121) (lf 1108019114164240562) (lf 10134610055)) (node (lf 1946378251) (lf 114912858300615) (lf 3178809) (lf 1946378251)) (node (lf 129205167038635) (lf 119311240331416) (lf 85771570872336) (lf 129205167038635)) (node (lf 1396146124410372118) (lf 1044962122311188646) (lf 1917034) (lf 1396146124410372118))) (node (node (lf 13624270987) (lf 6912860231) (lf 14020102025498824900668) (lf 13624270987)) (node (lf 8117414157133615890572) (lf 132505178595533) (lf 3408207) (lf 8117414157133615890572)) (node (lf 1400975) (lf 68725987057693) (lf 138548666662936) (lf 1400975)) (node (lf 106115288719529) (lf 1630361895557480490) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 927820697673220230) (lf 14564270217) (lf 8657969217) (lf 927820697673220230)) (node (lf 1008894837687255184) (lf 14295916691) (lf 3424615) (lf 1008894837687255184)) (node (lf 32439284441139) (lf 1843423) (lf 131953610063926) (lf 32439284441139)) (node (lf 103916399583387) (lf 139104396091597) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 3691192343) (lf 6241787981) (lf 3359007) (lf 3691192343)) (node (lf 15503515783) (lf 14564368533) (lf 3342709) (lf 15503515783)) (node (lf 1089973376486105234) (lf 63229100089443) (lf 1572928) (lf 1089973376486105234)) (node (lf 106115557187765) (lf 1990771) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13355901063) (lf 175930450911288) (lf 139104664576181) (lf 13355901063)) (node (lf 10537361555) (lf 999912930287337614) (lf 3350935) (lf 10537361555)) (node (lf 1053944578930204810) (lf 14832722075) (lf 113259361976336) (lf 1053944578930204810)) (node (lf 1107986675685277846) (lf 62129454243913) (lf 1982578) (lf 1107986675685277846))) (node (node (lf 918828891648401546) (lf 127007486173319) (lf 139104597410012) (lf 918828891648401546)) (node (lf 19193348110) (lf 123709085573265) (lf 3342675) (lf 19193348110)) (node (lf 1974445) (lf 16980386013) (lf 113260167282716) (lf 1974445)) (node (lf 864792845495992488) (lf 129758144315562) (lf 864792845495992488) (lf 864792845495992488))) (node (node (lf 3422773267) (lf 1486230763086635018) (lf 3195139) (lf 3422773267)) (node (lf 1482921) (lf 5973385299) (lf 3359083) (lf 1482921)) (node (lf 11289920815357093109778) (lf 53332555800657) (lf 113262180548666) (lf 11289920815357093109778)) (node (lf 103366643826842) (lf 1135037413930401964) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 3691175943) (lf 14832738507) (lf 3490079) (lf 3691175943)) (node (lf 7046766631) (lf 5973270551) (lf 3219847) (lf 7046766631)) (node (lf 7852204085) (lf 16242229475) (lf 128656685744206) (lf 7852204085)) (node (lf 139100906021045) (lf 1666395641519685682) (lf 139100906021045) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8c22d1c2a7051d 0x92c14d45a584a2 0x142423b45a7853e 0x12822d4c4a108ef) (w 0x11bc25245ab8a12 0x16b623b84ce894b 0x11c623885070891 0x16be26785090a0d)) (q (w 0x16ce1b285b18892 0x16d62c882b30a45 0x36c25684cd090d 0x11ac26c45b78452) (w 0xc922dcc38d09b3 0x9f42d245bb84ce 0x12022dfc29d0b7b 0x46c09c45c188de))) (q (q (w 0x21c07981a08b87 0x171e0b681dc8b8b 0x144a2e4c5110891 0x12042e5c44908de) (w 0x1736119829c8903 0xa7a2e7c075033d 0x5c400445bf8b7e 0x8660f682188ba3)) (q (w 0x15e22e9c18d0851 0xfd22eac56d067e 0xbac2de45d7879e 0xca4193836f06e2) (w 0xf3c1dd45bd86ae 0x8742d480c08bb3 0x176e26984d08b53 0x143c2eec4ed0971)))) (q (q (q (w 0xdca2efc4490526 0x134c25d45e1858a 0x11a623484928977 0x1262249c5ad06c5) (w 0x178e23c84998a0a 0xd342f2c2b90461 0x179e1b7837306a2 0x11222f2c33d0bc9)) (q (w 0xad41b8450d8a1a 0xc54189823106a2 0x12522f3c3590bce 0xd3411845cb8b96) (w 0x4b4222434d86a2 0xca22f5c20b0bd3 0x8c22f6c34704c6 0x13ec26145ef856a))) (q (q (w 0x13022f8c47b0987 0x3d40d144c18a12 0x17d61a382308be7 0x11fa260c4c1099d) (w 0x4ec071446d88da 0x8a22fbc14108ff 0x119c24445f98952 0x10b4226446781b6)) (q (w 0x7e409281dc8913 0x17f61ac844c8bf7 0x15da2ffc4530aed 0x11442c6460188ae) (w 0x181622a858c8c07 0x181e2bb84590b19 0x152a304c0f50271 0x141a2a5c1ed03d6))))) (q (q (q (q (w 0x141e224821d0b56 0x2642a145ab83ea 0x134c288460b8ac2 0x183624080c08a23) (w 0x772302c6050b35 0x13aa307c1f702c2 0x142426f461188d6 0x142611f829c89bf)) (q (w 0x13ca14bc29707e9 0x126e24d84f389f6 0xc9c195827f04dd 0x60c0c581de8c27) (w 0x185e27e845a8c2b 0x186606d80010906 0x92278c50509e1 0x96c1d8402584ae))) (q (q (w 0x117422d800084af 0x1176125824288b7 0xa6a30dc01f0539 0x47a22ec29f08ba) (w 0xa5c1cb461d824a 0x187630e8138852f 0x8c20d5c1ab0a69 0x11bc24e461f8576)) (q (w 0xe401d83c088df 0x1886133829e893b 0xd601a80370781 0x128a311c3cf0779) (w 0x106421f446b88d6 0x11ae23584ea8947 0xdfa312c3cf087d 0x17d2313c42d085e)))) (q (q (q (w 0x17d619283438686 0x128a314c2f5084d 0x138a1fdc3fb0786 0x64421f44a389da) (w 0xe409c44e3888a 0x18b60ad81cc8c57 0xb6a270c50509c1 0xaec14e462f85de)) (q (w 0xfc61f883dc8577 0x1112318c46f0395 0x13f4258463385f2 0x179619d85e48963) (w 0x112c31ac36f06e6 0x18e615e836c8c6f 0x10e231dc1fb0885 0xf141f4463d878a))) (q (q (w 0x135e27d84d68c7f 0x14f227dc33d0461 0xbcc11841f183e2 0x54e07081528c83) (w 0xeae1fa81090755 0x13ea321c24d0461 0xddc2b844fb8676 0xfec1d846458ade)) (q (w 0xae615c85ee87f7 0x8a400086170951 0x55c0ac86188953 0x10ec0c8842882b3) (w 0x17be16282308877 0xdba30bc16d03c5 0x10fa30cc37104a2 0xacc1b2464785ea)))))) (q (q (q (q (q (w 0x13be26984ee8c93 0x192e0b6842d0345 0x110a326c2670531 0x1e405e464f867e) (w 0x58e0b1819e8ca3 0x9ba329c5b106c1 0x195619383250076 0x195e0c48409084d)) (q (w 0xd9232cc28907bd 0x892260c3050982 0x143c224465b8186 0x8c232ec4ed0a1f) (w 0x17ba32fc3150626 0x6440ee45ef8582 0x16b41b246618312 0x26405e4663817e))) (q (q (w 0x199e08181388ccb 0x19a601d80330535 0xf02268c4ef09a1 0x172c0c9426d84da) (w 0xa5432e84b889df 0x19ae24080bc8b97 0x302336c0470c19 0x1122337c3030be2)) (q (w 0x140c28286718a16 0x1043064437886e 0x112428884c48ce7 0x19d611b8511860a) (w 0x3bc33bc1bb0341 0x140c282850a8cf3 0x12be25782288a07 0x13aa285c0d10bcd)))) (q (q (q (w 0x134c26244eb8cba 0x11242818438898b 0x140e067837289a7 0x12522f3c46f0a25) (w 0x6c14c4495894e 0x197615e84a78536 0x90a33dc0d10449 0x10a233ec299094e)) (q (w 0x10ac20784170312 0x20c05e467f86f6 0xa24143836c8d03 0x1a161ad844c8d07) (w 0x64a255c4ab0451 0x8412046878106 0xe6a1c9c393072a 0x20c1814689847e))) (q (q (w 0x8a625682288d17 0xe241c680ff0749 0x13b423e80be81ff 0x11c14983898972) (w 0xe96053832a871b 0x12b60e685e70891 0x12e622485af06c5 0x13b61b882f306e5)) (q (w 0x11322d7c2370b45 0xd6431c45e786ae 0x1a36215844c8c73 0x17b2347c047017d) (w 0xbe421d45ed86b6 0x1a4622c83648877 0x19e232ec3590cb9 0xd6c2dd4679810e))))) (q (q (q (q (w 0x192622a86488b77 0x22d5c4530b55 0x1194000446388c6 0x117e22f800088cb) (w 0x36a000c4610001 0x121406d44618906 0x36e24380da8907 0x11d2224c5130891)) (q (w 0x13f426a44758a0a 0x121e27e848c890b 0x222fc4ff08bd 0x13e4241400189f2) (w 0x123627c84aa8907 0x8a2231c4cd08c5 0x127c2324229899a 0x127e177865688cb))) (q (q (w 0x8621f8c28707e1 0x4b41ef421988a6 0xeae1eb83aa8957 0xfa2266c4710941) (w 0x118c24844d589d6 0x13ae131867c8923 0x13e620882ef082d 0xf72255c4ab07e9)) (q (w 0xfa227ec4430262 0x3e40d044ff8c22 0x144e266821e8a0b 0x12fa32bc4a10439) (w 0xe24148469388ca 0x1a5602080be8713 0x11122dbc10d0b6d 0xf1426a469783f6)))) (q (q (q (w 0x1a66166832689ab 0xfa2266c4cd0435 0x4a41f0469b8786 0x1a7e1dd83c10d3b) (w 0x11322e7c1550b9d 0x11c06046a1885e 0xc1402085cc8d47 0x1a960f6821c8b9b)) (q (w 0x10fa2efc2370bbd 0x99c34f44fd89fa 0x1a9e0f685068d3f 0x109a354c1910889) (w 0x1aae21f84450322 0x19da356c3770761 0xbcc323467781e2 0xfd2357c6ab0c8f))) (q (q (w 0xa3a358c24f0496 0x1192359c27704e6 0xa4c147802d001a 0x1ad6140826e801b) (w 0xce235bc27b07d1 0x16ca246c48d0992 0x9941dd44c9854e 0xb4130426587a2)) (q (w 0xec2130c293051e 0x13721e8c27b04e6 0x93c1ca44dd88ce 0x28c0ef424f8736) (w 0x7840c281748d73 0x9542eb46bb83c6 0x1b416d45d784a2 0x17bc1b846bd8652))))))) (q (q (q (q (q (q (w 0x1b0616d83248d7f 0x12aa361c2370601 0xc921d3c22b074e 0xf5c35546bd8d7a) (w 0x1b1613783288d57 0x195416d800700da 0x10b40b6819c8d8f 0xd241a282308d93)) (q (w 0xf04144869c868b 0x123c08843498776 0x12c42fc41118906 0x96c1fd448f84c2) (w 0xfee1938329059a 0x68c0d0818302ed 0xb4403e83068963 0xbcc14285a48bf3))) (q (q (w 0x1a7604f83268b4b 0x111234dc69b0889 0x80c22246cb841a 0x1ac0ba46cd87aa) (w 0x12d2367c1dd03c2 0x984024804b08ca 0x98611b85f90526 0x43e2308487021d)) (q (w 0x105a108c2110889 0x21c282448785b2 0xa161428230896b 0x1102282c16d03bd) (w 0x8bc35e45f987b2 0x19f234fc69f0692 0x110233ec299049a 0xbbc2dd46bd87aa)))) (q (q (q (w 0x99c34f46d185f2 0x1a5604986948d3f 0xa62369c4d107d1 0x7ec0ee423b8476) (w 0x1b5e04180c08dab 0x106a36cc0c70449 0x190220dc22909ea 0xb9c20d44f584fe)) (q (w 0x60621c84350302 0xb9e16c80a50655 0x8c215bc2b70c3d 0x10d61e785d70c8e) (w 0xa7a21cc17103c5 0x3e434445d7847e 0x190616c869c8c3f 0x1aaa081c1030731))) (q (q (w 0xa1c1184647845e 0x1a7611783dc850f 0x19520e7c46f039d 0xcfc31c46ab85d6) (w 0x1b7609684408db7 0x1b4e15986d30c91 0xfa36fc25b0b5d 0x4640f042838506)) (q (w 0x1b8e08d81e28dc3 0x1192235c46b0c7d 0x8c2372c09b013a 0x86a1a7c353069e) (w 0x78a0d6c1e7035a 0x195a1a9c1e1030a 0x193232bc47103d6 0x46c0f0464d86b6))))) (q (q (q (q (w 0x1ba6029829e8dcf 0x3ee33380fb0271 0xc92010c0210271 0x110a375c32900da) (w 0x105421846ed841e 0x5a40ee46ef86fa 0x1bce15f83708de3 0x81c37ac1bd0449)) (q (w 0xa7413f86428def 0x89213fc44b0536 0x4ac2f44643840e 0x78403581dc8bd3) (w 0x2cc097803e8df3 0xd0c19340b18162 0x4be24184b28167 0xa12241c1850429))) (q (q (w 0xa16195832905da 0x1a9237dc1190d75 0x3d40d0446b88d6 0xa6c12582848dfb) (w 0x126c1ff424b853e 0x126e27883fe850b 0x1bfe00c801b0735 0xe9416d82ed0651)) (q (w 0x1c0617682da874b 0x2ca15dc23d0575 0x72a381c23105aa 0x11120abc15703de) (w 0x6140bb41ef87b6 0xef414083c087b7 0x157c04c853e8e0b 0x159404c85468e0f)))) (q (q (q (w 0xf4e1e983bc8e13 0x1122385c2a70521 0x22318c1ed0c62 0xbe4213470d8232) (w 0x1c3e22282f98882 0x68a388c11301c5 0x174a389c0f3010e 0xcaa27cc41109f2)) (q (w 0x93c12045d380de 0xef409881dc8e2b 0x66608b86270332 0x77238bc2370add) (w 0xbe436647198316 0x1b3a17cc20307aa 0x18cc21346cd8406 0x4e408a861c8c67))) (q (q (w 0x4541ea83bc8e37 0x44c09581e08e3b 0x1c660c187188e3f 0x1602212c6330849) (w 0x4e2319c2a90566 0x60c0d1472181e6 0x4f609e80e28e47 0x892392c2370aa1)) (q (w 0xa241ee472783ee 0x110c220811b0513 0x1cae0c687190e53 0x76a396c1ff03b9) (w 0x50407181f702ce 0xf020edc1370276 0x10ac377472f8236 0x10ac1c083968ddf)))))) (q (q (q (q (q (w 0x110414484428e63 0x892399c18d0513 0x8c2395c1f70e56 0x1112161c2c3058e) (w 0x4541e947358686 0x1cde153836287a7 0xe9e11685ef074d 0x1aa61e786a90c49)) (q (w 0xc9a39cc5ef06d9 0x99c14d473b8146 0x180e30185a08e7b 0x16e61bb85b90a1d) (w 0x1632129c2530759 0xb2a39fc535061e 0x5da3a0c22d045e 0x1d0e0d0819d00ce))) (q (q (w 0x1d16115865f0bc1 0x16f23a3c11b0cc1 0x4b41f847498682 0xc6018828287e3) (w 0x1a92141c0c30ded 0x113c31f46a588a6 0x18f6227863c8c7f 0xbe237bc4550e6d)) (q (w 0x115c23542f981c2 0x9fe179827e88d7 0x13aa395c0e10e55 0x115436944eb8456) (w 0x92e1ad824a8da7 0x1bea13fc5a504fd 0xd6c27545a5800e 0x1a7e1ad869e89d7)))) (q (q (q (w 0x18c2353c4530d4d 0x4a41ee463188a6 0x4239804c8df7 0x1d2e07984b08e6f) (w 0x2a600180050151 0x92a3a6c32d064d 0x4a408f474f84ce 0xf6a08fc3b9007a)) (q (w 0x5c0d0819b085a 0x93c1d643db800a 0xb2c1b6424f872a 0xb2e116822f05da) (w 0xe8a1d6c35b0539 0xaac2bd43a389ba 0x15430d44dd8a42 0x1bf621786fc8c37))) (q (q (w 0xf823a8c2670b4d 0x38a1f0c3bd0e0a 0x6cc07147058282 0x1d56083813b0ea7) (w 0x11721cdc7150735 0xca2135c00304d6 0x1940ef471586ae 0x1d5e19f869680cb)) (q (w 0x17e227cc16d09f1 0x11122fcc3d9084a 0x6642264759867e 0x10bc07a824e8333) (w 0x1d760b080e28eb7 0x43a3afc1350c1d 0x174c0ef410f8242 0x1542eb45d3814a))))) (q (q (q (q (w 0x1d861ad832a8baf 0x25604b809508c9 0x78c0f082010eb9 0x1d8e02781388403) (w 0x5b4364801d033d 0x1346268863e8d93 0xbe2399c0e10e65 0x45e0fc81170b8e)) (q (w 0xa24387869d084d 0x1a760b581dc85f3 0x1c3e17c812d0e1d 0xf861f0812d0779) (w 0x1d323b2c0f50339 0x3c41cd474d859a 0x1d9e0ad819281e3 0x1c643b4c10701c5))) (q (q (w 0x1db60ff81de8ed7 0x742120c35b0481 0xc9404982cd050a 0x3ac0d042858652) (w 0x11023b7c44b0376 0x1e4295444183f6 0x824112452b8106 0xf0c12d83b48ee3)) (q (w 0x1dd6041854c8ee7 0x6523bbc44f0a1d 0x5fc06d47798106 0x112c3b2417f81fa) (w 0x1dee22b859a8ecb 0x1cf23bec2370525 0xcbc257473d86b6 0xfdc3a1432f8666)))) (q (q (q (w 0x1a2607b86888eff 0x93a3c0c16703bd 0xeca127c3950212 0x99c37543958946) (w 0x1e1602a861c8f07 0x11223c3c09d08b5 0xad427541cf839e 0x34432f86368f13)) (q (w 0x1e3603f845a8f17 0x23c04680150049 0xdb200ac18b031e 0xb8c20e478f86ae) (w 0x107604c81cc85c7 0x1e460c281890885 0xb0a3c9c357064d 0x1e561b783710626))) (q (q (w 0x1e1a0dec1bd0cf5 0x1e1e230867b8136 0x100203dc07b0f19 0xde4171c3fd05c6) (w 0x1184233848509ee 0x5ce037817286f3 0xdba242c0d30de5 0x116426646f3869a)) (q (w 0x1e361bd839a899b 0xeda1e6c2750799 0xddc3cbc67109c2 0x1d0e07587428f33) (w 0x66a067c0cf0f29 0x560c280df002a 0x1b5a0afc49102bd 0x112c2e24491808e)))))))) (q (q (q (q (q (q (q (w 0xd8c15485828b8b 0x57e02f815e8f2b 0x199a3cdc1a9043d 0x69c230479d80a6) (w 0x78424181e28f3f 0xa9426044838236 0x4e2260c235061a 0x1e5429347a180aa)) (q (w 0x152419b85a08f2b 0x14923cac7950f47 0x147e319851f054e 0x14961b182b30b35) (w 0x38a0d5c1ab0ab1 0x112c0cf81bb036a 0x13fe27f847c8c67 0xf601e83b90d69))) (q (q (w 0xee62a381f50b39 0xcc619a8331095d 0x38a19ac75d0c65 0xf7422246338312) (w 0x1e960f585168d6b 0x77a20dc2490835 0x69c23347a782d2 0xc3415285b28f53)) (q (w 0x116622c86568f57 0x112c20781730821 0x1eb609883bc82e7 0x19da167c2cf0951) (w 0x49407146778896 0x1ebe04c80be824b 0x1ec6105820901c5 0x1ece07082090511)))) (q (q (q (w 0x112c0c281910821 0x10460fb86f48323 0x1bd6070841f0511 0x17323dac35d0e7d) (w 0x1736286860d0986 0xa842e647b780f2 0x83436c45cd8b66 0x9ae01a826a8db3)) (q (w 0x149a325c0170c95 0x160c2d982a9029a 0x1b7636e8288829b 0x5da35ec20b0d79) (w 0x109435e47b98312 0x58a105c20b07aa 0x129c0044163810a 0xd6c31043d58542))) (q (q (w 0x129e0c58732884b 0x82a242c3590909 0x641ed420b81c2 0x196033806487b7) (w 0xb2a033c0e10bf1 0x10bc07842cb85d6 0x560c5801481e3 0x103a2fcc31f03c1)) (q (w 0x1b22310c37b0856 0x10b427c46bd885a 0x135622784d489f3 0x38a364c2a90ef9) (w 0x8bc36247338c1e 0xbb630982db05da 0x1dc2094c12901c5 0x1b443a046c58366))))) (q (q (q (q (w 0x193c314842706da 0x1e43324427867e 0x1d062ee877c8da3 0xc5a393c1b30e4d) (w 0x38a276c37309da 0x1afa0fcc1f903ee 0x110a189c36f0626 0x1df2314c36f0c52)) (q (w 0x5ac00447718556 0x149415984d08f77 0x16842cd85970a4e 0x30c39f44d18b1a) (w 0x13441e287a30da6 0x16842cd85970a4e 0x1cca268c1470b1a 0x196c3d147338236))) (q (q (w 0xacc2d984b90e7e 0x51c2c6859b0a4e 0x38c34f814c8cb7 0x6cc0dc873f0b1a) (w 0x13440a0837f0cb6 0xa742c1414d8d42 0x2ec31f80470542 0x137c00f85c109d2)) (q (w 0x2941d9808909ca 0x42c09b819b0126 0x1d740ee875f03be 0x1e41e2813b01c6) (w 0x149c1bb82230a6a 0x16842cd85970b26 0x34c06881410b3e 0x2643354089829a)))) (q (q (q (w 0x159c2a480790177 0x32c04484d18a6a 0x1cca044c14d01a2 0x50404484d10276) (w 0x1a840a680d10196 0x7e405d85668113 0x5362a4853500f2 0x2260a482210111)) (q (w 0x4ec0a087530449 0x886044814103f2 0x53226fc1410ea5 0x2243aa82250282) (w 0x53410385f6829b 0x5360448755044a 0x542a480750175 0x8942b380e3040e))) (q (q (w 0x51c09d814d0372 0x122411080890282 0x14c43688542802b 0x1b442a440898ac2) (w 0x8a205dc5350ace 0x1edc28a414d8562 0x536157814c8373 0x190a103c0df0e85)) (q (w 0x24c33542218366 0x88c3af819b00ea 0x4ec3ae870f0eda 0x8a600a81fb0282) (w 0xabe10581410e65 0x7ec11487270e1d 0x5242448015055e 0xa840dc851e8453)))))) (q (q (q (q (q (w 0x17242ed85b30c92 0x147a0dcc73f0b1a 0x14cc2d980790b9a 0x6e639f81b90b16) (w 0x13ac35a42af828e 0xd84150851f065a 0x16342e485db0b66 0x4ec0a080e30412)) (q (w 0x10c23242b1802a 0x2fc040807d0662 0xc3404c86650a4a 0x10e2b385490a4e) (w 0x33406182b10b1a 0x17242ed846d055e 0x34405d42af8452 0x172423682af0196))) (q (q (w 0x51c06b40bb8452 0xabc36c81b8855f 0x2ec10584df002a 0x1bac1ea41b9802a) (w 0x147c196826704d6 0x16341bf85b30ca6 0x2ee0dc80cd0176 0x17242ed846d0085)) (q (w 0x33406180bb0b1a 0x1342021c2290372 0x10c11480d10196 0x1b142fb40438912) (w 0x187200ac0150086 0x19942a1404381ca 0x1a840a480148177 0xd541068628802b)))) (q (q (q (w 0x67409a81dc8373 0x5842fb420b8eba 0x9ae3dd81de8453 0x141a136c11d04d9) (w 0xac613582af83ca 0xf5608d816b03c5 0x232268c34b064d 0x782012c08f004a)) (q (w 0x46400a8577055e 0x541588576811b 0x9a4125408d811a 0x1b7c194408f80a6) (w 0x1a9c24642b1865a 0x12ec3d582370d66 0x133c37b82e50b92 0x1232172c4c908e2))) (q (q (w 0xfa41f5827b073e 0xac437b427b8d4e 0x133c25d808f0b06 0x166c2c984710b92) (w 0xac61a58548811f 0x167c216816f090d 0x187411980e50b72 0x1cf414e837d0b2e)) (q (w 0x1494150852700a2 0x164c23884cf0972 0x8cc34c830082df 0xd7c2938051053a) (w 0xd7e19682a10566 0x16cc185845904f5 0x542bb816f06be 0x11c4274808f0012))))) (q (q (q (q (w 0x2342b385c9098a 0xb92047c59b0b26 0x15dc047858308b2 0x159c2cd8593002a) (w 0x23e053808d811a 0x2840b7c4590a91 0x542bb808f0ace 0x294004408f811a)) (q (w 0x9ee046808f0143 0x9ec04f816f0acd 0x542bb808f0012 0xf54004408d811a) (w 0x5be1d58230811f 0x15aa135c6e104d5 0xadc14c427b8e2e 0x15e419b853c8533))) (q (q (w 0xec019845c85cb 0x1ac03684168077 0x1b609f80e280d7 0x66a167c2d1059d) (w 0x13e435e42d18316 0xe7e079878486bf 0xeae09c81070e21 0xe9600380a70749)) (q (w 0xf5613486690651 0xed21d2c2690749 0x46407d4459878a 0x123613e826e890f) (w 0x166a26fc6ef0825 0x11c29444e5889e 0x1456352856a89f3 0x124e15484930d1d)))) (q (q (q (w 0x140a292c2830bed 0x1dec2b942c7858e 0xaac29345038c02 0x14ce2ff85a08557) (w 0x1c4229ec4e50b41 0x150e0f081df02d2 0x1ce22e6c0170e41 0x17c418345db86ae)) (q (w 0x17fe11b83068be3 0xe8a300c11b07c1 0xe8e1f583e90246 0xd8a1f5c0470b51) (w 0xab426784e90d6e 0x18e03180b48b53 0x802099c1330169 0x41c10342018146))) (q (q (w 0xb8403084a8840f 0x16e02d80b68953 0x170a05bc11b0ccd 0x14c004462981e6) (w 0x1a4309463f8f42 0xc5c3414069814a 0x112c0da819e8c87 0x196e1ab86068c93)) (q (w 0x1a02334c14b0a39 0x24c1c4468388da 0x1ab42c9438984b6 0x140a34cc5970b3e) (w 0x1a7e29986070db6 0x94432d80d506e1 0x1a7c18a8533067e 0x27c03183268d4b))))))) (q (q (q (q (q (q (w 0x154071820f0012 0x16fc19f86a5028a 0x9a4126865b045a 0x9541fa83d90062) (w 0x1a7c281853304a2 0x93428182990c0e 0xc634f865b045a 0xdc432f80ad01a9)) (q (w 0xbd42218607057a 0x8c417580b30686 0x196c018869f04c6 0x22018c5030a66) (w 0xcfc32e83d50dd6 0xc42818607057a 0x352018c5330cb6 0x138c0714063841e))) (q (q (w 0xc40a5850284a3 0xa6621a86548063 0x181c1b382510a65 0x1afa128c13f028a) (w 0x196c12883cf0d56 0xb041b380310a66 0x137a128c60706d6 0xaf620a84130c4e)) (q (w 0x8bc17982eb0531 0x8be01885330cb6 0x14cc32d833f0d8d 0x191a14cc0310c0e) (w 0x10d414c42c186a2 0x181c11785330582 0x14cc1c1816e8533 0x5be12a8251045e)))) (q (q (q (w 0x164c1d4812b01c5 0x14cc22284e302de 0x110a0b7c25107ea 0x514071841f00c6) (w 0xf641eb865f0296 0xdc414c853302de 0xcfc30382510cb6 0x18e28186070a66)) (q (w 0x5be1aa80c906dd 0x1952117c5e10de5 0x2ca128c3d7079e 0x131a059c3250712) (w 0x65c188815d08be 0x3942ac80830d16 0xe4c1cb825d085e 0x130c2ee85930522))) (q (q (w 0x8e411a808b08d2 0x11ec23e8233046e 0x2b405f838d01aa 0x149c1ae80310126) (w 0x110c16682dd0592 0x165c16a83810b3e 0xbbc21f83ef0c4a 0x17bc15082c50166)) (q (w 0x18c303822f06d2 0x22e281865b0a66 0xddc2c9842f0725 0x13c436b83fb0ab2) (w 0x12f425b85c109c2 0x22c194825b0522 0x167c1c0859707de 0xbbc16a8625087e))))) (q (q (q (q (w 0xb1415080310166 0x14cc031822f06d2 0x181c28185ef0cb6 0x2b619f836c8117) (w 0x14cc03186070116 0xb24056408b8cb6 0x181c04580470a4e 0x140c03185330cb6)) (q (w 0x22e12d829480c7 0x160a056c2a10521 0x144a018c0630062 0x112c1274063834a) (w 0x35626283068167 0x19c20aec20303dd 0x4543d641ef8936 0x112c0a0820a845f))) (q (q (w 0x145a105c1f70276 0xc410f42358d46 0x99c3b04239842e 0x1d141a7831284ab) (w 0xf14227843684bb 0xb1615983628533 0xd34163c315058d 0x3dc3d042c9819e)) (q (w 0x976062825c85bb 0xbce0ef831d082d 0xbd6185830d095d 0xc4622883370971) (w 0x13d2189c1ed09a5 0xc5614d829d049a 0x18ec193849f03bd 0x2aa18ec33f03f6)))) (q (q (q (w 0x17ca038c07105c2 0x80c07140ab885e 0x6ec07142e183fe 0xd3625382f88687) (w 0xc9a1a7c0310ce1 0x101420181df0876 0x10f432c43278896 0x6cc10543678262)) (q (w 0xc9c37182bc8417 0xb4a15ec0a505b2 0xda6182830705be 0x6a40f48787017d) (w 0x141c2e0807f034e 0xc4224860d0a26 0x79c230407f842e 0x1ee05c807b039a))) (q (q (w 0x19ac277867b0f3d 0x1124237815900f6 0x12c03dc2170062 0x1fc0f481a90092) (w 0x11c4250821d043e 0x4e203fc2170062 0x3141b841598082 0xf0c36941cd86aa)) (q (w 0x16e02e805a843f 0x17604185f10dad 0x1b21b5c45707d5 0x5860b08389828a) (w 0xc0a1c9c2a709a9 0x143426186530e9a 0x5761a8815c8753 0xd462b983b90439)))))) (q (q (q (q (q (w 0xee628f84dd0b15 0x17ec10580eb01c5 0x82e114844b033a 0x8a608c80a703c5) (w 0x103a105c7550415 0x2f21eac44b0632 0x16c416243d780ea 0x51c302859b0a4e)) (q (w 0x5043d843eb8292 0x67c24083d687df 0x112c1f5832d0f22 0x38c0d981490c0a) (w 0x11120d9c13b0282 0xa0c1a587b5043e 0x152404c81b2843f 0x51c2cd8527043e))) (q (q (w 0xfbc0a080e30292 0x6ce10585670276 0x26424981470a4d 0x87e1ad8583066e) (w 0x30219bc2210bed 0x11c03c83650b5a 0x149c29a87b50552 0x152419b80c70186)) (q (w 0x16841ad8583043e 0x6cc301820b0ace 0x31e0b286488187 0x38a061c0c30b19) (w 0x1c6a082c1050c2a 0x3d41cd80030dfe 0x87e001803a8367 0xe601c86090075)))) (q (q (q (w 0xee2fe80c30899 0x1a5a19bc44b0029 0x186c14f83f1063e 0x62400481df003e) (w 0x170c09c87b30232 0x1962fb81fb00ca 0x7ec36a85f90f21 0xa6c1f8873487af)) (q (w 0xa0437d43eb8b4e 0x77c1f5831f0d2e 0x46c14485f70312 0x6e218fc1fb0276) (w 0x18120dcc0cb0442 0x14f42f4853d067e 0x93432686988443 0xdb433e831704b6))) (q (q (w 0x111421183c30572 0xcfc29e86050886 0x38c368847909c2 0x152428585350442) (w 0x6e421785670f62 0x181429e803b085a 0xee0a080150b06 0x6e633585cf0959)) (q (w 0x30a01dc1490075 0xcda01dc03b06ae 0x82c22642218c0a 0x66a105c03b0442) (w 0x1b543af813700ca 0x4ec0a0875d01c6 0x160c3aa80150a7a 0x52410583570076))))) (q (q (q (q (w 0xf6417984448077 0x1960b6842d0406 0x41200cc0190c95 0x68c2828617024e) (w 0x4160b6842d033e 0xb22093c0e10d99 0x6ec0cd419f86ae 0x52077c08701de)) (q (w 0x81435c41a38186 0x82e0a480308407 0x191a0b1c1b502c5 0x11541624221868e) (w 0xb161ad83a4849b 0x1a2164c4550b51 0xd5c18e4069800e 0x6ce21781b285e7))) (q (q (w 0xd42019c0330071 0xd5c21340398062 0x85c018821c863b 0xc4e2298312866f) (w 0xca0b8c1710579 0x115426440338006 0x4c609883de857b 0xc9e20b83270829)) (q (w 0x57a1a3c0830bfd 0x1a1c0f9802b001e 0x86c36b86810ef2 0x7ce25285c1092a) (w 0x86e2d382870535 0x30e061820b0029 0x19c08b837d00c9 0x18140d1406583f6)))) (q (q (q (w 0x52429e40678186 0xd5c00a833f0187 0x30c00a41a380ce 0x38a00ac06706ae) (w 0x544128862f083e 0xec14586a100ca 0x68c34b863b06ae 0x5403382f3014a)) (q (w 0x1b5424f865480cb 0x38c094811702ba 0x19c1ab803b0516 0x540d186970c76) (w 0x107c01e86c08187 0xec14584230c1e 0x1c3a08bc6970c76 0x6dc00486bd063a))) (q (q (w 0x29403281170186 0x540fd82f3014e 0x1960d1806706ae 0x159a061c2ab0b35) (w 0x164a08bc5490132 0x149c1c686a1046e 0xd5c01d80c3022e 0x19c06980650196)) (q (w 0x1b14382403b8292 0xec0d180150bd6 0xee11b808a802b 0x1e002800700ad) (w 0x166a032c2a90971 0x19e2c1858d057a 0x22e148870b09b9 0x152c29d81f50ad1))))))))) (q (q (q (q (q (q (q (q (w 0x34e20f86ec8187 0xcaa0a8c63f0271 0xf020aec3290e02 0x2aa094c3bb0252) (w 0xdd41bf840102aa 0x171400441a387ee 0x58e22581b502c6 0x123a0dbc0830aa9)) (q (w 0x19920fac28f04e6 0x1c940db42518106 0x6de18183010d16 0xd841b282a5065d) (w 0x6f610481bc84e7 0x15aa104c0470f49 0x6e2143c53f03d6 0x1a3c28c41b9834a))) (q (q (w 0x1724041846d0aa2 0x3b4059428f8cd6 0xa6e04185588167 0x1332155c42f0969) (w 0x15dc018844b0372 0x7ac1ab858d002a 0x159c04c80150aee 0x1a042ac41b98a92)) (q (w 0x159c04c81b905e7 0xc3419841b98a92 0xcd2180c3630d22 0x9e41d843358ede) (w 0x3f41c5427184e2 0xdec03541018202 0x158c1bb856080d7 0x11c3a0847c84f3)))) (q (q (q (w 0x13ea1a8c6a30552 0x7dc3d342c7858e 0xd960fb86f086c3 0x16ea1c5c0930e9d) (w 0x1d3c16a80a9068a 0xe7c004422d845a 0x66c0da8124871b 0x14b40aa808701de)) (q (w 0x1704237865103a2 0xc4224810b002a 0x2407987a10aba 0x2402a838b002a) (w 0x15431440ef871a 0xe960778009071b 0xeaa1ecc42f0c3d 0x19440cd852d036a))) (q (q (w 0xa7c04981d9003e 0x172412d846d02ba 0xe041ec856f0f32 0x42c1ad84890aea) (w 0x15c402a80f30f42 0xc400480ef074a 0xc403140ef802a 0x1e642cb4063802a)) (q (w 0x7c0cd43a58b26 0x12240ae829f03b2 0x3cc3d0805506b6 0x5401883a4803f) (w 0xe041ec87a10216 0x167c0798489071a 0x1224031801f04b6 0x4bc12f401f86b6))))) (q (q (q (q (w 0x3ba031c2750246 0x7e0018005003e 0x5da077c0050e95 0x48e0d0819b085a) (w 0x121a097c003073d 0x54a0bbc00300a6 0x10402e415381be 0x3dc127405d8466)) (q (w 0x3be04380ee84eb 0x112425281a70431 0xfe420d83e4871b 0x18440ab83b30c62) (w 0x112423787770946 0x9dc0f6829905d2 0x16da0abc3c50626 0x6a413b81570492))) (q (q (w 0x184410c84d507ca 0xba422484a50eee 0xf1418981ed0532 0x159c2cb83e309ca) (w 0x159c1f184e5071a 0x2f4022867a82af 0x6b43c342198182 0x1cbc1eb86ce835b)) (q (w 0x170a124c0150236 0xc4200ec01d002e 0xc541b942e9854e 0x1acc17a431386b2) (w 0x2ae0c180aa862b 0x40a099c2fb0265 0x7ec12441038212 0x60e00a85768213)))) (q (q (q (w 0x9261ee822b0c85 0x11c2a842fb8eae 0x11c2c143738a32 0x107c394438d8a4e) (w 0x50409d80e306ca 0x221b2c1fb0292 0xdfc08d82dd058a 0x7ec05386e6858b)) (q (w 0xe961848662873f 0x154c2c584ff0d01 0xee40488605074a 0x104009833f01ae) (w 0x2400e80f70b86 0x4241bf82c5073e 0x2bc0ee86f9030e 0xf0c373811b0126))) (q (q (w 0x54220863b0512 0x88c0a3836503f6 0x5240a080e30e56 0x54302828e815f) (w 0x6240ef8093028e 0x38c057814903f6 0x34417d40d78282 0x52439580d706ae)) (q (w 0x38c05784230e8e 0x1a0c2ac40d78282 0xd5c30281098b92 0x4dc04980d7063e) (w 0x2bc0c4866103be 0x7ec0a4814101c6 0x44c09340af802a 0x2be00a8365015e)))))) (q (q (q (q (q (w 0xc406bc0150ab1 0x626346859e824f 0x167a0fdc33f0f25 0x2bc0184223882e) (w 0xa3e3d880308513 0xb1601881490c09 0x1b7421182490eb1 0x4ec0a080e3037a)) (q (w 0xb141ab80310292 0xf9c038814c8493 0x4441e183870052 0x3f406d83bd06f2) (w 0x64c085812106ea 0x18b41fe83ff032e 0x13c4234861103a2 0x11f42cd84750932))) (q (q (w 0x45c332847908f6 0x32c0ad854900ee 0x63420f82250b3e 0x149c09384330832) (w 0x6f429a8179028e 0xb1409d814101c6 0xc40a482890ace 0xb143278249075e)) (q (w 0x1c602387708053 0xc40148141051d 0xa4105853c8053 0x1a04018c4810053) (w 0x2401980778ab2 0x422019c09305ba 0x24c10f8009003e 0x15da019c0290066)))) (q (q (q (w 0x7740f281f9043a 0x11a4250819702aa 0x426014847b08ee 0x15da088c0290ce5) (w 0x7940fc81178a0e 0x127437341218052 0xedc03183b2824f 0x165c1bb8101021e)) (q (w 0x1a740048027024e 0x143c0be84d90946 0x164c1bf85130a0e 0x70409c860901e6) (w 0x167c00a85770516 0x9e01481210b8e 0x14c02a869d0011 0x782013c121004e))) (q (q (w 0x42405e40638242 0x24c013855901ca 0x18c052815100c6 0x15dc15786f8804f) (w 0x15400480a503b6 0x42601486670f3a 0x5ac2ac8083004d 0x9e08480a503c6)) (q (w 0xca031c10900c5 0x9e013806306b6 0x7840f285f7022d 0x141a019c02906a6) (w 0x4260f280638052 0xd4c05b871f01c5 0x10e42cf40b78236 0x2542608330821f))))) (q (q (q (q (w 0x256014804b0172 0x158c2af83930ac9 0xa42e440b98ad2 0x486014860c822f) (w 0x177a093c0290cd9 0x1084310414d8052 0x10b42cf41518cfe 0x5960b2859e82ab)) (q (w 0x167a0b4c1690b3d 0x107c2cf417d8842 0x64e207859e831b 0x167a0dec4150b3d) (w 0x17442cf41d186f6 0x7e61fb838083b7 0x167a105c4070b3d 0xfdc0ba421d881a))) (q (q (w 0x87e16a859e82eb 0x167a124c3f705b5 0x102c2cf428985b2 0xabe204859e851f) (w 0xfb2162c02907d1 0xa41f242d58052 0xb6e014836285b3 0x10c216ec42b0b3d)) (q (w 0x100c2cf42fb87ee 0x5b60b6859e863f 0xdfa198c3f70c5d 0xa4329436387ee) (w 0xdd6244859e86cb 0x11c21bcc02909dd 0xa4224437b8052 0xe06014850c86ff)))) (q (q (q (w 0x143a1c3c0290ce1 0xa4335439f8052 0x6060148180874b 0x167a1d5c3f70d8d) (w 0xfdc35742e785ce 0xf66320859e87af 0x16ca1efc3f70961 0x1c0c2cf43e58052)) (q (w 0xfa61fb85a487cf 0x195a1f5c0290b71 0xa425c43ed8052 0xbe61fb82f887df) (w 0x73a1f8c0290b95 0xa43cd41cf8052 0xfe601484c087eb 0x167a1fdc0290f29))) (q (q (w 0x6442cf417382e6 0xffe37a859e8323 0x167a18ec3f70639 0xa404644038c42) (w 0x8861fb8220811b 0x167a1afc35f0b3d 0xfdc16044058a86 0xe8e01483a28583)) (q (w 0x81a203c6170b3d 0xfdc176420787ee 0x1026014851285db 0x1e5a205c0290ce9) (w 0x5c42cf440d8052 0xea601483a882e3 0x167a207c0290a21 0xa40f943d587aa))))))) (q (q (q (q (q (q (w 0x416082859e83e7 0x7ba209c3f70d75 0xc9c2cf41ef8052 0x6600c859e864f) (w 0x198a0aec3f702b9 0x34c2cf44158052 0x9ce014827281a7 0x1a6a180c0290601)) (q (w 0xd842cf44178052 0x1ae035859e86c3 0x3ba032c02900c9 0xa40d640ef87ee) (w 0x6b61fb87b88053 0x167a116c22d0b3d 0xfdc1a6441b8f1a 0x31e063859e869b))) (q (q (w 0x33a0a8c1510b3d 0xdec28040cf858e 0x196032856a858f 0xe561cf83770729) (w 0xfde2b183eb0ac1 0x133a20fc2bd0aad 0x197c295442186f6 0x109e26183808847)) (q (w 0xf520c5c18b037d 0x14ac08841bf83a2 0xf5626782da8223 0x154a215c14b0a31) (w 0x7e220fc551083e 0x476004839b023a 0x15e206ac0d5022d 0x18f20f8c0c303e2)))) (q (q (q (w 0xf141ca42c7858e 0xd5c1a0873a8737 0x10c615982c4885b 0x79421bc0630aed) (w 0x7c4061855c8873 0x7c60aa85fc8187 0x15ec29080470115 0x18434982d2808f)) (q (w 0x8dc20580d505be 0x4841d2802b0096 0x1e4c147844c80c3 0x179a045c357067e) (w 0x51407142d382aa 0x10760f5841c85bf 0x23a21dc4a50471 0x23e079826d0142))) (q (q (w 0x10fc165811f0ec5 0x7ec19483310492 0x2860028357067e 0x103221ec1fd0f01) (w 0x772220c3af0c8a 0x3dc1b142d185a2 0x11262e180090e5e 0x5460a8818d0805)) (q (w 0x18cc08a871d07c1 0x2414481930446 0x112c0e8827504da 0x88e3be85928327) (w 0x88a103c44b040d 0xc40dc4223871a 0x10404980b68063 0x1cb20dcc6d70d02))))) (q (q (q (q (w 0x1aa1f0c0e30eba 0xd5c067406b85ba 0x103c14683e4819f 0x5fc0738462851b) (w 0x100e0418687032e 0x1763a7805d0c99 0x113e33285e30839 0x5ba228c0750749)) (q (w 0xd5c0e6416f86ae 0x114e1ab8618839b 0x106a22ac35b0ea1 0x3e41ef441b85ba) (w 0x2640e740f9885e 0xe44315824a87bf 0xc029845d0dd2 0x14e342835b04d2))) (q (q (w 0x155c2a9824d0a31 0xa8423b83d484d3 0x2202ec05d0dae 0xe46029835b0f06) (w 0xd421eac0830815 0x13e40a643518106 0x16f202cc2a900b2 0x18d20a6c63704fe)) (q (w 0x9dc254427f86b2 0xa340904245848a 0x15cc038851c851b 0x69420443598ade) (w 0x9261658248885f 0x18a165c6950f25 0x193c16583410186 0x10bc1ed819b035a)))) (q (q (q (w 0x9241bf85c1002a 0x154169801701e6 0x30e0028357009e 0x12ec06183590ad5) (w 0x1540278015022e 0x1400b82d301f2 0x14bc01d815c8187 0x2fc03c80930a62)) (q (w 0x12ec1bf85c10242 0xee002825d022e 0xa5411b860b017d 0x157c3d7853e84bb) (w 0x57412d825d84ba 0x170425d803b0152 0x30c002837f022e 0xb4c002801701f2))) (q (q (w 0xee1ab804100aa 0x5140b082d101c5 0x38a061c0f3027e 0x54c1ab81070332) (w 0x13c00a80170186 0x1e4a07cc03b0236 0x92419f831d03aa 0x1bf40cd83630c02)) (q (w 0x64061815301f2 0x13c02a803b0236 0xd5c0028015002e 0x1da4091401781e6) (w 0x69420485768033 0x1a9c2bb403b802a 0x61432785a10ace 0x6840cd8155035a)))))) (q (q (q (q (q (w 0xc38d80190076 0x5c00a80050b86 0x6bc014401981e6 0x1a9c0f48537017a) (w 0x60c03184090ace 0xdec1bf84a10b82 0x6404380750016 0xa607980170b86)) (q (w 0x106408f81c50509 0x159c2218445074a 0xd540c1806303ca 0x1e4a01dc10b06ae) (w 0x28205ec4430662 0x5405e82130d52 0x1c6c01d80a9000a 0x4e403a80290006))) (q (q (w 0x3cc00b85c30032 0x2a43a78029067e 0xa403a81390076 0x5c07985c30032) (w 0xfc200bc35706ea 0x2ac37e4019846e 0x112c39181a08053 0x10402181968077)) (q (w 0x10e1bf8121092a 0x65a050c22704bd 0xbfc00640a982b6 0x1a9c2d0400d80fa) (w 0x2f61ab873e8157 0x1e42c1828d0b19 0x150205ec0bd06b6 0xd5c05e40c38696)))) (q (q (q (w 0x9141f240bd8a6a 0x484015801106ca 0x45c2628303074a 0xc1207cc40f0023) (w 0x102c262857b0022 0xa342c34011822e 0x62008c0110afa 0xb3c02480bf005e)) (q (w 0x177435982a50d86 0xf9404085c10986 0xdfc1c0839f06ca 0x47200cc2370816) (w 0x182415586fd010a 0x30421d8041034a 0xbe07a80bd0896 0xa40d183890eb5))) (q (q (w 0xbc03a82fd0cee 0xe32014c0bd0306 0x10f42a440c18296 0x3b40718009012a) (w 0x166c12782750dee 0x1c7c1f481f90182 0x15dc03f85670372 0x1b5c1bd84cf0896)) (q (w 0xa42ac86810126 0x11b41bf838709e2 0x16342c1835b022e 0x10bc37e402986b6) (w 0xdfc0c1802f00ea 0x10aa017c11708da 0x20c20f85510552 0x163401780f907ca))))) (q (q (q (q (w 0x122a014c35b0052 0x3c017c0e908c6 0x112c1a1877e812b 0x3a607180eb017a) (w 0xcd42e680570b85 0x58c074811b011e 0x146a02bc26d017a 0x23e2b0854d06a2)) (q (w 0xc8c05b80070825 0x157a003c11b0e5e 0x15c1b18007011e 0x2143b7400786c6) (w 0x2f40b1800900da 0x9b405e844b01de 0x11b436b855880af 0x15c047c38d022e))) (q (q (w 0xd8c09f80070382 0x12ec11140078052 0x1c1dc8583022e 0x2a2003c58d0052) (w 0x52c00340578106 0x8dc3598260800f 0x164c054c6f7054e 0x45c26284bb0b36)) (q (w 0xdec267858d0b06 0xd6c1d78029000e 0xe343648526800f 0x160c08b84bb0296) (w 0x1482074c0290b26 0xec0a58075024e 0xfac072813f01c6 0x15ec2c48587046e)))) (q (q (q (w 0x81c003802901d2 0x29c019400786b6 0x21404380090232 0x1c09f80bd066a) (w 0x1c0a5808e800f 0x642a8400786b6 0x1acc16740338106 0x1bdc11b804b01aa)) (q (w 0xdec267859b0b06 0xac18681170976 0x1bda01dc121074a 0xa9c17f800d062a) (w 0x133c2cd803b0b06 0x3608b84bb06f6 0x19c01480070b26 0x1e2c6835b000e))) (q (q (w 0x1a008c0330021 0xa60a4800786ae 0x162a019c5250179 0xc24308841505aa) (w 0x2fc048839d08fa 0x104009801b0732 0x112407b801d0786 0xee40048187077e)) (q (w 0x7740498323014e 0x7dc1a981470df2 0x4ec0a080e30ed6 0xd6c01980310236) (w 0x1c05e844b0052 0x4ec003401386ae 0x135418885468037 0x2f420880cd0772)))))))) (q (q (q (q (q (q (q (w 0x2cc071403b800e 0x2bc00d85a10076 0xd6c01980290062 0x1c2c6859703f2) (w 0xc2009c3570026 0x21e05e80070a4a 0x1c05e82830075 0xec00d80e28077)) (q (w 0xd8c300858d0b2e 0xd6c05785a10052 0x4e0038013010e 0xd6c009814f011d) (w 0x1e1ab8007002a 0x3d40da81650339 0x4e00380bd0896 0xffa00dc12d0421))) (q (q (w 0x34c107818d037e 0x3640124029800e 0x240a58274804b 0x7440a8826d0512) (w 0x152201dc0070896 0x99401f408787da 0xc8418c8193016a 0x54401d819104da)) (q (w 0x1cc070800703a2 0xd6c047403b817a 0x1452009c14b0026 0xdfc25280b90726) (w 0xd6c2d0859b0b2e 0xc401d80130052 0x4cc21440138b1a 0x1c741de83230636)))) (q (q (q (w 0x4540d98173045e 0x38c00381d10252 0xd2c00d402986b6 0x166c23585968037) (w 0xee400d85a10ace 0x38c0c1813d027e 0xc4009802906b6 0x166c0ab85768077)) (q (w 0x6c2d0813f0ab2 0x4c01480e30076 0xd2c21f40138062 0x166c0f6836a8037) (w 0x16842c185670a4e 0x90411583dd0036 0x1d9420d820b0206 0x19e40a280f100ea))) (q (q (w 0x112c0c186770376 0x3b406e835b000e 0xd6c0478143017a 0x4e00981430062) (w 0x11b42c186a30a4d 0xe34149401b822e 0xf9425d82ff0b06 0xee4014c1170036)) (q (w 0xa403683b88077 0x1d43b780c706b6 0xd6c05e80070036 0x164c03085828037) (w 0xfe1ad80070053 0x31c3b7813d0035 0x2f4009803f00ea 0xa200dc58d000e))))) (q (q (q (q (w 0xd6c003806d8536 0x412009c01b0026 0x1c4c0048085014a 0x1c225816d0452) (w 0xa9c1d14007817a 0xcdc0d481a70b36 0x149c2bb843b0296 0x12941fc81270ab2)) (q (w 0x1c1bd84e906fe 0x1c1c1829b0026 0x16341ad85830026 0x4c00385588037) (w 0x20c00d803e800f 0x4e0a38007800e 0x4c00dc42107f5 0xd6c0198031015e))) (q (q (w 0x1e1ab858d000e 0x1c350401386ea 0xce00381888063 0xb6a01fc0070899) (w 0x1562039c2a30666 0x160c2b3803100fe 0x1b9403982f480ff 0xdec1d2804b099e)) (q (w 0x175a042c121051a 0xb3402e408f800e 0x27c22a832b0082 0x20c2278549068a) (w 0x23c0048391065a 0x159c2ac858d02b6 0x176003805304ce 0x172047c08f0721)))) (q (q (q (w 0x95202ec07f0062 0x1a24004828900d6 0x14c02e82dd03a2 0xb7a02ec57700fe) (w 0x179411d406b8d52 0x99c047800709f6 0x1762bb805d00fe 0x9ca03fc2510a91)) (q (w 0x56c20e408f85ea 0x2462b385590a92 0xeac17781090885 0x4340e5409f8caa) (w 0x3c0d4807b03d2 0x1a0436b8687013a 0x11b4234846f00ae 0x45c1c0837f02b6))) (q (q (w 0x159c2cb80310ab2 0x1c0c4857700ba 0x1ee04c854880bb 0x52c0318209050d) (w 0x45c23684bb04ba 0xf3c1dd825b00ba 0x1aa059c05d06c6 0xd8c1e980b30696)) (q (w 0x7ac1ef406b80ba 0x1ae03585668167 0xc041bb827105e9 0x133c2c985490032) (w 0x124232859706f6 0xe9405f808100fa 0x160c08b846d00f6 0x6602e834f09c2)))))) (q (q (q (q (q (w 0x159c00c83ed0a81 0xd2c04f401980d6 0x8840358019000e 0xd8c13385d88033) (w 0x21a024c01900ba 0x4fc07184e30696 0x165c1d883c3028a 0x264158832880d7)) (q (w 0x3fa03dc0070126 0x136c25982330142 0xb422d8001053e 0x2fc040807d0082) (w 0xf8c12d807b074a 0x135c08b846d0516 0x138403580070702 0x164c2cb8377069e))) (q (q (w 0x64024856700ba 0x164c05485828033 0x12ec1bd84cf0b36 0x16a016c117098a) (w 0x86c1a585f505e2 0x15240f284550e7a 0x2cc0e780410a4e 0xf0c08580bf0862)) (q (w 0x99c1dd83c100f6 0x45c274846d005a 0x159c2c6859b06f6 0x17400383af06c6) (w 0x4bc046402d8032 0x164c00680668093 0x122006c01900ba 0x13f2024c00700ba)))) (q (q (q (w 0x1064166832504c6 0x56c1a583fd0802 0x165c2ac809106ee 0x11bc1c084f30b26) (w 0x1242b3800706fe 0x17400c802d001a 0x164294400d8b1a 0x3405585668033)) (q (w 0x4341e583b2801b 0xe340568582805b 0xd540b7863906da 0x45c05984bb0a92) (w 0x42c21a825b000e 0xf3c31182c10776 0xf34206404986c6 0x13dc17181c30766))) (q (q (w 0x79c0f4846709ce 0x404031838109e6 0x164c2cb837707c6 0x1684024838109ae) (w 0xd3c27084090ace 0x862024c05d001a 0x32429a852700f2 0xe841b881cd08c2)) (q (w 0xf0c16282d90542 0x7a42a48355088a 0x159c0f281eb03ce 0xdec2748063000e) (w 0x1242cd811708da 0x3402e85930b42 0x1263538566801b 0x1a3c334400d801a))))) (q (q (q (q (w 0x342bb40598ad6 0xb0c22984ec801b 0x1c1aa819f0192 0x1c15b829c80b7) (w 0x35402082330b06 0x156404186d700c2 0x45c23685930026 0x1a2c16482f480cf)) (q (w 0x2c372812f0ab2 0x160c13380530012 0x12ec1bd825b0b5e 0x160a005c117098a) (w 0x102403881ab03e2 0x1d2402d80c50a4e 0x19c2cd800b0b1a 0xb3410f81170976))) (q (q (w 0x15241a584d107b2 0x24c2c985a100f6 0x1502005c0070132 0x16e00381fb09a2) (w 0x159a033c33f0185 0x2e006805d0016 0x2c03b800d0025 0x154004400b8092)) (q (w 0x9543a78289001b 0xdd414d404980a6 0x15da02ec00700c2 0x9dc16a400b8016) (w 0xd24194406b878e 0x204372808e80e3 0x1ce2ce808500e6 0xba03cc0fd0129)))) (q (q (q (w 0x1e402b402f81fa 0xe94234802b0136 0x56c1bc83810242 0x15641c185670106) (w 0x32c3a4402b802a 0x1ee0a3851a80f3 0x1d9c04d802f032d 0x51c1b9402f82b6)) (q (w 0x1c015818880fb 0x121415f83128057 0x10640f7408180a2 0x1c60038070810b) (w 0xca2043c34b0d95 0x1c1a580870ee6 0xa7c01080fa811f 0x4341ca4021800e))) (q (q (w 0xddc1fe817f0792 0x65c0078463005e 0x11a404181210ece 0x26c04e838109e6) (w 0x100c1fe402f82b6 0x16442ce8377005a 0x13cc234815b005e 0xac1c384e10702)) (q (w 0x164a016c09b013a 0xab40c0402f8056 0x96c194832d07de 0x13841bd8501076a) (w 0x24600383c5070e 0x71c08684030531 0xe0423480910392 0xea4186809b013a))))))) (q (q (q (q (q (q (w 0x168400380930106 0xbc2cd858d0b2e 0xb606b8597005a 0xcbc37b824d0099) (w 0x6000846508e6 0x45c236802d0d01 0x16d420b402d81ae 0x182c106834b028e)) (q (w 0xac1bd84e90b22 0xedc0868402809b 0xff4166832b04b6 0x11a40ad83770802) (w 0xe1c270838109e6 0xe140354091800e 0x9341b4833907a2 0x1b9439b84bf0996))) (q (q (w 0x13141bd84e9099e 0x2641c384e1022e 0x1ae030809b013a 0x65c0e4808f0a91) (w 0x13841c0846901ce 0x1aa047c093070e 0x1b5c1d4808f0616 0x45c23680910106)) (q (w 0x26404d809d0866 0xf72035c0070126 0x21c19482810276 0x13403587090696) (w 0xb434080070126 0x165c06b811708da 0xb34042402d8b1a 0xc34000404d8886)))) (q (q (q (w 0x16bc008800f0b0a 0x26c04e86d700ae 0x11b41bd84cf005e 0xe0423481170976) (w 0x1c4133825b002a 0xb401583630126 0x4403985808023 0x24c016807104ce)) (q (w 0xac1bd84cf06c6 0x168c12380008023 0x154420f870b0096 0x156c038825b04ce) (w 0x133c25d80110aae 0x541b1837b022e 0x274049802d0056 0x12401440018136))) (q (q (w 0x24c008c02b0106 0x542ac802d0002 0x125c0bc81b08003 0x3f4187867b0bee) (w 0x15c34380f9001e 0x85c0ad80830dae 0xe04234811708da 0x15441b98290801f)) (q (w 0x146412d82670566 0x14e41a581470652 0x24c00a800f0aae 0x408b84bb0132) (w 0x1562000c007005a 0xb400a80010022 0x51c02340018126 0x24c038825b04ce))))) (q (q (q (q (w 0x834026400f8b16 0x56c007806700b6 0x15042a9809306c6 0x5408b84bb0132) (w 0x1043a7857a801f 0x3c04186d700c2 0x42a9811708da 0x24c016802b002a)) (q (w 0x5403b4001805e 0x8b412140018002 0x3e22a84250462 0x15f2000c1490001) (w 0x1dd2008c5230922 0x42b34029802a 0x1041c583a48003 0x1ea016c0290242))) (q (q (w 0x157c014802f8d46 0xa608b846d005a 0x400a82fb0bcd 0x444007402d8056) (w 0xac00a87890f16 0x1c000802d089a 0xb600a829a801f 0x89406582350a7d)) (q (w 0x4e408581cb03ca 0x65c0a381a501ca 0x45c236815b0ece 0xdfc237838108d2) (w 0x48402083a50132 0x400a8559008f 0x12e030853e8093 0x34406787490022)))) (q (q (q (w 0x24c08b846d0002 0x222008c02b074a 0x26400880790096 0x45c1d2846d0126) (w 0x4602480010056 0x442aa805d0aa1 0xb401580150092 0x2c2007c029001e)) (q (w 0xad417b83a50126 0xae402980810106 0x32c1a0837106de 0x157a008c0070002) (w 0xdbc184801107aa 0x158400080cb0682 0x1c00a854d0056 0xa7c1e482568023))) (q (q (w 0xfdc080823301b6 0x114231815f04f2 0x6540bd81470a36 0x25c020861d01ca) (w 0x10c1d2812100be 0xdfc24a80530106 0xe1c270838109ae 0x542a6802b0ac2)) (q (w 0x3e003800f0ac6 0x3c2af8083005d 0x15342b280110a76 0x3e00a811708da) (w 0x20c1d2809300f1 0x4600a80010ab2 0x24c020814d0899 0x404183a50242)))))) (q (q (q (q (q (w 0x108c3324029800e 0x9fc01485390f12 0x54015811708da 0x11b403f40298002) (w 0x14ac332402d822e 0xa4068802d0a72 0x400a811708da 0x1c1a014c011001e)) (q (w 0xe9402380bb00c2 0xac08b846d0106 0xa4008800f0002 0x14e403e87ae8003) (w 0x3c00880290002 0x52400a811708da 0x1bdc11b81f48003 0x3e186830b054e))) (q (q (w 0xcaa008c0070651 0x1c1734029800e 0xb600382ba8057 0xf9a017c0070b4d) (w 0x1c2844043800e 0x11e0038612808b 0x232024c0070ba5 0x1c268404b800e)) (q (w 0x15e00382ec809b 0x57202dc00700d1 0x40054007800e 0xb94032851c8003) (w 0x6600c85948017 0x202ec1c10001 0x46c013405f815e 0x3c15e40618002)))) (q (q (q (w 0x166c2c680610b06 0x17741bd84cf075e 0x32007c593073e 0x5dc13380210056) (w 0xd8c00980010236 0x3600082670e5e 0x1682010c2fb007d 0x9a2015c5930736)) (q (w 0xcb402080510dae 0x2008c011005e 0x5a4000402f82ce 0x1860fb800080a3) (w 0x2032c1ff0001 0x46c000406783fa 0x1ae0ed800080d3 0x2038c0a70001))) (q (q (w 0x28c0004073814a 0x1e60ec800080ef 0x203dc1dd0001 0x77c000407d83c2) (w 0x206102800080ff 0x2042c1e30001 0x46400040878226 0x2360b580008113)) (q (w 0x2047c1d30001 0x43c000409183ae 0x25e38f8000812b 0x204cc7190001) (w 0x124000409b8eba 0x2763b680008093 0x204fc35f0001 0x101400040a184d6))))) (q (q (q (q (w 0x29620380008147 0x2053c6e70001 0x16c00040a98dc6 0x2ae100800080b7) (w 0x2056c1710001 0xb8400040af8406 0x17602e81f28163 0x2059c1610001)) (q (w 0xd8400040b5864e 0x2ee30080008173 0x205ec4830001 0x74000401f803e) (w 0x30e1a98000803b 0x2013c0270001 0x10b400040c58e1a 0x3263dd8000818f))) (q (q (w 0x205bc0b70001 0x199c071400187c2 0x336031854e8197 0x30c04bc0970195) (w 0x1b5c04980410197 0xba42bf40cf8d02 0x111a068c5990a8a 0x17b402686fb055e)) (q (w 0x1dc04080af0696 0xfd43d4805c809b 0x3e42bb854905ea 0xdec250837f0106) (w 0xed41e383c90ab2 0x17b4021801104b6 0x17041bd84cf00be 0x461cf84a306fe)))) (q (q (q (w 0x44021c09305e5 0x1704026810b0b2e 0x842c6859b06fe 0x2e42fb4011801e) (w 0x1ac14480b4809b 0x11642d0405d818a 0x17e1cf84a30b2e 0x17c12d80430495)) (q (w 0x2b400480550b36 0x3c1bf85c1007e 0x44044810b0042 0x33a008c02100da) (w 0x441bf85590b82 0x7c025858c8023 0x1b6044805680d7 0x66a040c04b000a))) (q (q (w 0x1e40488451069a 0x3cc04380810126 0xac06840918096 0x166c048808100ee) (w 0x1ac2c680130216 0xea007c011001e 0x12c0798139009e 0x4400780270b1a)) (q (w 0x164c1a38582801f 0x19416f40118ab2 0x52c031800a8057 0x45c26280108017) (w 0xb427582308077 0xec016c055056e 0xb34144821f0012 0x84044800f016a)))))))))) (q (q (q (w 0x6f201dc06906fa 0xb4071821f02fa 0x63416f402d828a 0x12c0a583fa8097) (w 0x1dc00882cd037a 0x45c262837b099e 0xec0398009005a 0x4fc1be80210112)) (q (w 0x154a008c069001e 0xdfc2e080110d02 0x28a008c03b0126 0x1e40478021028a) (w 0x15b2008c00f0022 0xe22005c0630016 0x1a042a7402d8186 0xdfc25285c1066e))) (q (q (w 0x2140f280930292 0xa3c01f403b80f6 0xec02883888097 0x4600780110042) (w 0x662c780190b09 0xee03184410ae1 0x66a027c0b30151 0x264004801d01e6)) (w 0x26c03d80b1042a 0x13c0388073027e 0x5403481450156 0x3b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139511322582794408),(3,111061010366579),(5,76171218975284745125199932),(6,15772467407),(7,16108011744),(8,15436873910),(9,1499250),(10,1581239),(11,129207717257351),(12,9298194964223037145212),(13,1135020366265188449),(14,16175161527),(15,13893034119),(16,15436529779),(18,37222278560234260659545035361985101958),(19,1695914),(20,14094516378),(21,139104395698348),(22,16174629018),(23,12148170899),(24,1892535),(25,1892466),(26,129207784038539),(28,11807051246234491912304),(29,70730646814484068454334506),(30,130305953980587),(31,246),(33,19194626203),(34,1040445877024571527),(35,1053957775351300234),(36,13557530771),(37,14161436786),(38,12953272434),(41,1695883),(43,8634004052691502841971),(44,10552623090934642901018),(45,128656686112915),(46,8338698521524655145074),(47,1135035756541722666),(48,12953559221),(49,532540),(51,12685058205),(52,1925291),(54,8634004062037888614515),(56,1269899),(57,1269907),(59,1286299),(60,12013887643),(61,12617924778),(62,12617859226),(63,12617924762),(66,11946770586),(67,1417387),(68,1400971),(69,1139534412796608626),(70,12282388627),(71,12685041835),(74,93468824330354),(75,98967456268430),(77,100617327837352),(78,139100369076378),(79,1135031363193331826),(80,103366375194758),(82,100616723710066),(83,15772123290),(84,15772041370),(91,15771844750),(93,138554573152482),(94,9298217464626706350234),(96,16174923791),(97,12148097178),(98,11476811910),(99,15101214877),(100,100617327558790),(101,11409768590),(102,105565330571318),(139,428),(144,180238),(146,12080996520),(152,1135037413930401981),(172,11409866767),(186,819754100241612915),(197,864795044720591016),(219,12618608887593540714578),(252,15705333875),(270,124808731189362),(271,14295916658),(284,21475369016),(293,113813010727054),(297,131957033410728),(317,1035941176878358592),(331,596758434119240261596547211430),(348,123709286916303),(355,563012083009683516),(380,76473413581726354863652979),(399,135806129430642),(411,21475369020),(433,15436898419),(435,130307833176253),(445,413),(447,432),(452,1974452),(466,213014),(467,9298244509318174744777),(470,114363102445710),(491,1139540462862540915),(516,532536),(531,343),(539,1572924),(540,1573053),(552,1237018),(566,3514655),(575,12953485480),(582,1053957225595887754),(594,3547457),(597,9298244509318241714380),(610,3514711),(637,15101305032),(725,8389140509),(736,3547423),(746,995401079087431744),(749,1085491220020134100),(759,132506252378321),(763,1581236),(823,48384014729230),(836,1108012517094449287),(837,188022394601527),(856,132506990485703),(898,12953485484),(905,1107986125593714823),(906,123709823729818),(920,9113745542284175786150),(927,15033630809),(964,126458938384589),(967,123709823844560),(969,123709823795354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4dc125825b0075 0x4c050810b03ca 0x7400a801f004e 0x2a009c00f0022) (w 0x4940f2802b00ce 0x51404d808500fe 0x3c0098015027e 0x7c004400b8022)) (q (w 0x694228819a8027 0x24c09a80590812 0x4c1bf85c1002a 0x26c005807100e6) (w 0x440078145027e 0x440a2813f0002 0x16ac2a04001801e 0x400c801b0ada))) (q (q (w 0x4c00a80770296 0x3c005807100e6 0x15404b40018022 0x2e04a80c30012) (w 0x10409080830199 0x8f41d6400f83ca 0x1e4a008c2b90462 0x42009c33b043e)) (q (w 0xdf402e878900aa 0x4c029800d0016 0x874063400b8002 0x4ac1c480bd0176) (w 0x29c061808b0bee 0x3600080690152 0x212008c08900b9 0xdf400880198096)))) (q (q (q (w 0x32a00dc021001a 0x6c014801d806e 0xdf400880950012 0x6da00dc021001a) (w 0x1e3c08b8309098a 0xcfc38a826f04fa 0x1e3a013c047059a 0x1752014c715091a)) (q (w 0x165c0318039058e 0xde196837b0942 0x18c03a827b060d 0x1ac409a82590046) (w 0xdc1b385ef0956 0xa41a0833d09f6 0x45c26281b70612 0x4c1ae807f03ca))) (q (q (w 0xc0138047059a 0x134000800b001a 0x11c02580210036 0x2c006801b0006) (w 0x11c00c81370042 0x2c006801b0006 0x23c17c40038042 0x45c23680428017)) (q (w 0xd2001c003001b 0x2a405280c906c6 0xc0008017016e 0x1c4004401380d2) (w 0xc000801700e6 0x5421b40098026 0x7c009c0a103ca 0x1c4c18b40178006))))) (q (q (q (q (w 0x8ac047831f0022 0xbac222843f07ae 0x1c54014803d04de 0xdf40018001067e) (w 0xa000c089008e 0x15c04f40118026 0x2240008011000a 0x2400b837d0006)) (q (w 0x1c00e80568003 0x40528085011a 0x60018009002e 0x66c0d282390aed) (w 0x31407983a500ea 0x1e4049801500e6 0xc1bf84a50002 0x5421c807a800f))) (q (q (w 0x2fa004c003000e 0x3cc08b846d02b2 0x4403880c88023 0x2400080070126) (w 0x18438240018006 0xcdc2bb4003810e 0x7941bf84a50006 0x1cc2001c08500fe)) (q (w 0x15402280df04a6 0x3140ba80f7047e 0x31434480690002 0x1e03481f90002) (w 0x1c01780690015 0x17a004c0870006 0x42c024859b04b6 0x23c003800900d2)))) (q (q (q (w 0x22402b80078006 0x1bc023400980d2 0xc04480070012 0x1a4036400380d2) (w 0x40018032800f 0x504061847e8007 0x3c06540098006 0xe004800300fa)) (q (w 0xfcc1d640098292 0x3dc11f8055072e 0xfc1c783ac8017 0x98c098829707e6) (w 0x409b81350496 0xc03481f900d2 0x514071809d00fe 0x31401780870006))) (q (q (w 0x40a280e30016 0x1a40fc80870006 0x1cfc060866e8017 0x1564041814b004a) (w 0x38c0c780670316 0x1a2a007c087028a 0x176c1848559084e 0xb5c00783a709f6)) (q (w 0xb34003800500b6 0xc00080470056 0x240058089010e 0x1a002c07f00d2) (w 0x140a280e3005e 0x1604380030016 0xcc002802d0005 0x4018800d0002)))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h23 h31 h43 h55 h59 h60 h61 h79 h88 h95 h97 h107 h109 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u87 := (R (R (R Z4032 u23 23) u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1534,(R (R Z2938 u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u98 Z1937 98),Z3467,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u18 Z985 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3873,(R u18 Z985 18)⟩,⟨(R u18 Z1306 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4110,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1646 88),Z3001,(R u65 Z130 65)⟩,⟨(R u109 Z653 109),Z2011,Z3614,(R u109 Z653 109)⟩,⟨(R u18 Z1081 18),(R u109 Z2315 109),Z3909,(R u18 Z1081 18)⟩,⟨(R Z1392 u95 95),Z2654,(R (R Z4167 u60 60) u124 124),(R Z1392 u95 95)⟩⟩,⟨⟨Z300,(R (R Z1794 u97 97) u107 107),(R (R Z3225 u125 125) u128 128),Z300⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2051,Z3716,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u88 (R u87 Z1213 87) 88),(R u109 Z2359 109),Z3952,(R u88 (R u87 Z1213 87) 88)⟩,⟨Z1447,(R (R Z2752 u119 119) u125 125),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1877 u33 33) u45 45),Z3321,(R u1 Z424 1)⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3803,(R u82 Z910 82)⟩,⟨Z1262,(R (R Z2458 u16 16) u47 47),Z4059,Z1262⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2805 u114 114),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1539,Z2948,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1948 98),Z3496,(R (R Z560 u79 79) u107 107)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2223,Z3881,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z4136,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z200 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3017 u114 114) u124 124),(R u1 Z200 1)⟩,⟨(R Z665 u79 79),Z2020,Z3632,(R Z665 u79 79)⟩,⟨(R u82 Z1109 82),(R (R u109 Z2326 109) u125 125),Z3917,(R u82 Z1109 82)⟩,⟨Z1399,Z2680,Z1399,Z1399⟩⟩,⟨⟨(R u15 Z315 15),(R u34 Z1811 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u15 Z315 15)⟩,⟨Z818,Z2057,Z3745,Z818⟩,⟨(R u88 (R u87 Z1217 87) 88),(R u109 Z2364 109),(R (R Z3959 u60 60) u124 124),(R u88 (R u87 Z1217 87) 88)⟩,⟨Z1464,Z2757,Z1464,Z1464⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z1893 109),Z3333,(R u65 Z447 65)⟩,⟨(R (R Z940 u17 17) u23 23),(R u34 Z2134 34),Z3826,(R (R Z940 u17 17) u23 23)⟩,⟨Z1268,Z2476,Z4064,Z1268⟩,⟨Z1502,(R (R Z2883 u24 24) u55 55),Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1546,(R Z2960 u125 125),(R u1 Z101 1)⟩,⟨Z615,(R (R Z1982 u47 47) u55 55),Z3560,Z615⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z2249 u60 60),Z3885,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u82 Z1332 82),Z2640,Z4154,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3068 u107 107) u124 124),(R u65 Z227 65)⟩,⟨Z719,Z2030,Z3661,Z719⟩,⟨(R u82 Z1120 82),Z2342,Z3934,(R u82 Z1120 82)⟩,⟨(R Z1420 u60 60),(R (R Z2721 u55 55) u61 61),(R Z1420 u60 60),(R Z1420 u60 60)⟩⟩,⟨⟨(R u87 Z336 87),(R u98 Z1836 98),(R u63 Z3267 63),(R u87 Z336 87)⟩,⟨Z822,(R u43 Z2080 43),Z3762,Z822⟩,⟨(R u88 Z1226 88),Z2369,Z4038,(R u88 Z1226 88)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2782,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z472,(R u34 Z1906 34),Z3341,Z472⟩,⟨Z952,(R u98 Z2152 98),Z3835,Z952⟩,⟨Z1280,(R Z2485 u128 128),Z4074,Z1280⟩,⟨Z1510,(R u88 Z2901 88),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1628 u24 24) u31 31),Z2965,(R u65 Z126 65)⟩,⟨(R u15 Z621 15),(R Z2005 u119 119),Z3591,(R u15 Z621 15)⟩,⟨(R u87 Z1063 87),(R u109 Z2303 109),Z3901,(R u87 Z1063 87)⟩,⟨Z1371,(R Z2645 u119 119),Z4161,Z1371⟩⟩,⟨⟨(R u65 Z237 65),(R u43 Z1764 43),(R Z3201 u61 61),(R u65 Z237 65)⟩,⟨(R u15 Z735 15),Z2042,Z3684,(R u15 Z735 15)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2354 u45 45),Z3944,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1426,Z2736,Z1426,Z1426⟩⟩,⟨⟨Z353,(R u98 Z1841 98),(R u63 Z3274 63),Z353⟩,⟨(R Z827 u79 79),(R u109 Z2109 109),Z3789,(R Z827 u79 79)⟩,⟨Z1247,(R u127 Z2416 127),(R (R Z4048 u60 60) u124 124),Z1247⟩,⟨Z1490,Z2794,Z1490,Z1490⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R u34 Z1917 34),Z3462,(R u43 (R u15 Z519 15) 43)⟩,⟨Z963,(R u98 Z2160 98),Z3854,Z963⟩,⟨Z1288,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4078,Z1288⟩,⟨Z1528,Z2921,Z1528,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1535,Z2941,(R u65 Z24 65)⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1938 98),Z3488,(R u43 (R u15 Z531 15) 43)⟩,⟨(R u88 (R u82 Z997 82) 88),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3874,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u82 Z1316 82),Z2594,(R (R Z4112 u60 60) u124 124),(R u82 Z1316 82)⟩⟩,⟨⟨Z139,(R u88 Z1649 88),Z3010,Z139⟩,⟨(R u109 Z654 109),Z2013,Z3617,(R u109 Z654 109)⟩,⟨(R u18 Z1094 18),(R u109 Z2317 109),Z3912,(R u18 Z1094 18)⟩,⟨(R Z1393 u95 95),(R (R Z2671 u50 50) u60 60),(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1796 u97 97) u107 107),(R (R Z3226 u125 125) u128 128),(R u15 Z302 15)⟩,⟨Z815,Z2052,Z3719,Z815⟩,⟨(R u88 (R u87 Z1214 87) 88),(R u109 Z2361 109),Z3955,(R u88 (R u87 Z1214 87) 88)⟩,⟨Z1452,Z2753,Z1452,Z1452⟩⟩,⟨⟨(R u65 Z441 65),(R u109 Z1880 109),Z3325,(R u65 Z441 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2125 34),Z3806,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1264,(R (R Z2459 u16 16) u47 47),Z4060,Z1264⟩,⟨(R (R Z1499 u95 95) u125 125),Z2859,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z1541,Z2954,Z88⟩,⟨Z565,Z1958,Z3505,Z565⟩,⟨Z1023,(R u43 Z2224 43),Z3882,Z1023⟩,⟨(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),Z4137,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1735 98),(R u127 Z3055 127),(R u1 Z205 1)⟩,⟨(R Z693 u16 16),Z2021,Z3635,(R Z693 u16 16)⟩,⟨(R u88 (R u82 Z1113 82) 88),(R (R u109 Z2328 109) u125 125),Z3923,(R u88 (R u82 Z1113 82) 88)⟩,⟨Z1400,(R (R Z2697 u114 114) u124 124),Z1400,Z1400⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1826 98),(R u127 Z3258 127),(R u15 Z318 15)⟩,⟨Z819,Z2060,Z3749,Z819⟩,⟨(R u88 (R u87 Z1218 87) 88),(R u109 Z2365 109),Z3960,(R u88 (R u87 Z1218 87) 88)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2762,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z449 65),Z1894,Z3335,(R u65 Z449 65)⟩,⟨(R u87 Z948 87),(R u98 Z2145 98),Z3829,(R u87 Z948 87)⟩,⟨Z1273,Z2479,Z4067,Z1273⟩,⟨Z1503,(R (R Z2884 u24 24) u55 55),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1547,(R Z2961 u125 125),(R u65 Z115 65)⟩,⟨Z618,(R (R Z1983 u47 47) u55 55),Z3575,Z618⟩,⟨(R u87 Z1051 87),Z2262,Z3886,(R u87 Z1051 87)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2641 u119 119),(R (R Z4156 u60 60) u124 124),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1746,Z3177,(R u65 Z231 65)⟩,⟨Z720,Z2031,Z3665,Z720⟩,⟨(R u82 Z1121 82),Z2343,Z3936,(R u82 Z1121 82)⟩,⟨Z1421,(R (R Z2722 u55 55) u61 61),Z1421,Z1421⟩⟩,⟨⟨(R u87 Z342 87),(R u98 Z1837 98),(R u63 Z3268 63),(R u87 Z342 87)⟩,⟨Z823,(R (R Z2089 u33 33) u45 45),Z3763,Z823⟩,⟨(R u88 Z1234 88),Z2370,Z4041,(R u88 Z1234 88)⟩,⟨Z1478,Z2783,Z1478,Z1478⟩⟩,⟨⟨Z497,(R u34 Z1910 34),Z3385,Z497⟩,⟨(R u87 Z960 87),(R u98 Z2154 98),Z3837,(R u87 Z960 87)⟩,⟨(R Z1282 u81 81),(R Z2486 u128 128),Z4075,(R Z1282 u81 81)⟩,⟨Z1512,(R u88 Z2904 88),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1629 u16 16) u31 31),(R (R Z2989 u50 50) u60 60),(R u65 Z127 65)⟩,⟨(R u15 Z630 15),(R Z2008 u119 119),Z3593,(R u15 Z630 15)⟩,⟨(R u87 Z1064 87),(R u109 Z2304 109),Z3902,(R u87 Z1064 87)⟩,⟨(R Z1388 u95 95),(R Z2646 u119 119),(R (R Z4163 u60 60) u124 124),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1778,Z3222,(R u65 Z238 65)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2043,Z3686,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R u88 (R u87 Z1210 87) 88),(R u109 Z2356 109),Z3945,(R u88 (R u87 Z1210 87) 88)⟩,⟨Z1428,(R (R Z2747 u119 119) u125 125),Z1428,Z1428⟩⟩,⟨⟨(R u88 Z395 88),Z1852,Z3317,(R u88 Z395 88)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2114 u97 97) u107 107),Z3793,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1248,(R u127 (R u109 Z2422 109) 127),Z4049,Z1248⟩,⟨(R Z1494 u95 95),Z2799,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u15 Z524 15),(R u34 Z1922 34),Z3463,(R u15 Z524 15)⟩,⟨(R Z967 u81 81),(R u98 Z2163 98),Z3861,(R Z967 u81 81)⟩,⟨(R u18 Z1290 18),Z2525,Z4105,(R u18 Z1290 18)⟩,⟨Z1530,(R (R Z2933 u59 59) u61 61),Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1536,Z2942,(R u65 Z25 65)⟩,⟨Z541,(R u98 Z1942 98),Z3491,Z541⟩,⟨(R u82 Z998 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3875,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2597,Z4113,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1655 u95 95) u128 128),(R (R Z3013 u114 114) u124 124),(R Z190 u66 66)⟩,⟨(R u109 Z663 109),Z2016,Z3619,(R u109 Z663 109)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R u109 Z2323 109) u125 125),Z3914,(R u88 (R u82 Z1103 82) 88)⟩,⟨Z1394,(R (R Z2673 u50 50) u60 60),Z1394,Z1394⟩⟩,⟨⟨(R u15 Z305 15),(R u34 Z1800 34),(R (R Z3227 u125 125) u128 128),(R u15 Z305 15)⟩,⟨Z816,Z2054,Z3722,Z816⟩,⟨(R u88 (R u87 Z1215 87) 88),(R u109 Z2362 109),Z3956,(R u88 (R u87 Z1215 87) 88)⟩,⟨Z1453,Z2755,Z1453,Z1453⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z1886 109),Z3327,(R u65 Z443 65)⟩,⟨Z917,(R u34 Z2128 34),Z3809,Z917⟩,⟨Z1265,(R (R Z2460 u16 16) u47 47),Z4061,Z1265⟩,⟨Z1500,(R (R Z2881 u24 24) u55 55),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1542,Z2958,(R u1 Z99 1)⟩,⟨Z612,Z1965,Z3517,Z612⟩,⟨Z1032,(R u43 Z2228 43),Z3883,Z1032⟩,⟨(R u82 Z1329 82),(R (R Z2620 u55 55) u59 59),(R (R Z4139 u60 60) u124 124),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1736 98),(R u127 Z3057 127),(R u1 Z207 1)⟩,⟨Z700,Z2025,Z3639,Z700⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2329,Z3925,(R u88 (R u82 Z1115 82) 88)⟩,⟨Z1406,(R (R Z2699 u114 114) u124 124),Z1406,Z1406⟩⟩,⟨⟨(R Z323 u23 23),(R u98 Z1827 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z323 u23 23)⟩,⟨Z820,Z2064,Z3756,Z820⟩,⟨(R u88 Z1222 88),Z2367,Z4034,(R u88 Z1222 88)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2779 u50 50),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z450 65),(R u109 Z1898 109),Z3337,(R u65 Z450 65)⟩,⟨(R u87 Z950 87),(R u98 Z2148 98),Z3830,(R u87 Z950 87)⟩,⟨Z1274,(R Z2482 u128 128),Z4070,Z1274⟩,⟨Z1504,(R Z2885 u24 24),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1552,(R Z2963 u125 125),(R u65 Z117 65)⟩,⟨(R u15 Z619 15),(R (R Z1984 u47 47) u55 55),Z3579,(R u15 Z619 15)⟩,⟨(R u87 Z1053 87),Z2267,Z3895,(R u87 Z1053 87)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2642 u119 119),Z4157,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R u43 Z1751 43),(R Z3198 u61 61),(R u65 Z232 65)⟩,⟨Z722,Z2039,Z3670,Z722⟩,⟨(R u88 (R u87 Z1156 87) 88),Z2344,(R (R Z3938 u60 60) u124 124),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z1423,(R (R Z2724 u55 55) u61 61),Z1423,Z1423⟩⟩,⟨⟨(R u87 Z345 87),(R u98 Z1839 98),(R u63 Z3272 63),(R u87 Z345 87)⟩,⟨(R Z824 u79 79),(R u109 Z2096 109),Z3765,(R Z824 u79 79)⟩,⟨Z1235,Z2371,Z4044,Z1235⟩,⟨Z1479,Z2788,Z1479,Z1479⟩⟩,⟨⟨Z512,(R u34 Z1911 34),Z3452,Z512⟩,⟨(R u87 Z961 87),(R u98 Z2157 98),Z3848,(R u87 Z961 87)⟩,⟨(R Z1285 u81 81),Z2488,Z4076,(R Z1285 u81 81)⟩,⟨Z1516,(R (R Z2906 u119 119) u128 128),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1630 u16 16) u24 24) u31 31),(R (R Z2991 u50 50) u60 60),(R u65 Z128 65)⟩,⟨(R u15 Z632 15),(R Z2009 u119 119),Z3596,(R u15 Z632 15)⟩,⟨(R u87 Z1065 87),(R u109 Z2309 109),Z3903,(R u87 Z1065 87)⟩,⟨(R Z1389 u95 95),Z2647,Z4164,(R Z1389 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1779,Z3223,(R u65 Z239 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2045,Z3688,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u88 (R u87 Z1211 87) 88),(R u109 Z2357 109),Z3946,(R u88 (R u87 Z1211 87) 88)⟩,⟨Z1432,(R (R Z2748 u119 119) u125 125),Z1432,Z1432⟩⟩,⟨⟨(R u88 Z399 88),Z1868,Z3318,(R u88 Z399 88)⟩,⟨(R u82 Z906 82),Z2117,Z3800,(R u82 Z906 82)⟩,⟨Z1251,Z2435,Z4050,Z1251⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2802 u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R u98 Z1932 98),Z3464,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u18 Z972 18),(R u43 Z2174 43),Z3866,(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4108,(R u18 Z1299 18)⟩,⟨Z1532,(R (R Z2934 u59 59) u61 61),Z1532,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1538,Z2947,(R u65 Z28 65)⟩,⟨Z546,(R u98 Z1943 98),Z3495,Z546⟩,⟨(R u88 (R u82 Z1007 82) 88),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3880,(R u88 (R u82 Z1007 82) 88)⟩,⟨(R u82 Z1322 82),Z2598,Z4135,(R u82 Z1322 82)⟩⟩,⟨⟨Z194,(R u34 Z1719 34),(R (R Z3015 u114 114) u124 124),Z194⟩,⟨(R u109 Z664 109),Z2019,Z3620,(R u109 Z664 109)⟩,⟨(R u82 Z1107 82),(R (R u109 Z2325 109) u125 125),(R (R Z3916 u60 60) u124 124),(R u82 Z1107 82)⟩,⟨Z1395,Z2679,Z1395,Z1395⟩⟩,⟨⟨(R u15 Z309 15),(R u34 Z1801 34),(R Z3229 u128 128),(R u15 Z309 15)⟩,⟨Z817,Z2055,Z3726,Z817⟩,⟨(R u88 (R u87 Z1216 87) 88),(R u109 Z2363 109),Z3957,(R u88 (R u87 Z1216 87) 88)⟩,⟨Z1455,Z2756,Z1455,Z1455⟩⟩,⟨⟨(R u65 Z446 65),(R u109 Z1892 109),Z3328,(R u65 Z446 65)⟩,⟨Z937,(R u34 Z2131 34),Z3817,Z937⟩,⟨Z1267,Z2472,(R (R Z4063 u60 60) u124 124),Z1267⟩,⟨Z1501,(R (R Z2882 u24 24) u55 55),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1545,(R Z2959 u125 125),(R u1 Z100 1)⟩,⟨Z614,(R (R Z1979 u47 47) u55 55),Z3521,Z614⟩,⟨(R (R Z1044 u17 17) u23 23),(R u43 Z2230 43),Z3884,(R (R Z1044 u17 17) u23 23)⟩,⟨(R u82 Z1331 82),Z2628,Z4140,(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1739 98),(R u127 Z3062 127),(R u1 Z212 1)⟩,⟨Z701,Z2027,Z3641,Z701⟩,⟨(R u82 Z1119 82),Z2341,Z3928,(R u82 Z1119 82)⟩,⟨Z1411,Z2700,Z1411,Z1411⟩⟩,⟨⟨(R u87 Z332 87),(R u98 Z1828 98),(R u63 Z3266 63),(R u87 Z332 87)⟩,⟨Z821,(R u43 Z2067 43),Z3758,Z821⟩,⟨(R u88 Z1225 88),Z2368,Z4035,(R u88 Z1225 88)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2781,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1901 u97 97),Z3339,(R u65 Z452 65)⟩,⟨Z951,(R u98 Z2151 98),Z3831,Z951⟩,⟨Z1277,(R Z2484 u128 128),Z4073,Z1277⟩,⟨Z1507,Z2897,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1606,(R Z2964 u125 125),(R u65 Z125 65)⟩,⟨(R u15 Z620 15),Z1985,Z3581,(R u15 Z620 15)⟩,⟨Z1058,(R (R Z2273 u107 107) u124 124),Z3896,Z1058⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2643 u119 119),(R (R Z4160 u60 60) u124 124),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R u43 Z1763 43),(R Z3199 u61 61),(R u65 Z233 65)⟩,⟨Z723,Z2040,Z3682,Z723⟩,⟨(R u88 (R u87 Z1158 87) 88),Z2345,Z3939,(R u88 (R u87 Z1158 87) 88)⟩,⟨Z1425,(R (R Z2726 u55 55) u61 61),Z1425,Z1425⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1840 98),(R u63 Z3273 63),(R Z348 u79 79)⟩,⟨(R Z825 u79 79),(R u109 Z2097 109),Z3787,(R Z825 u79 79)⟩,⟨Z1236,(R u127 (R u109 Z2411 109) 127),Z4046,Z1236⟩,⟨Z1481,Z2793,Z1481,Z1481⟩⟩,⟨⟨(R u15 Z518 15),(R u34 Z1916 34),Z3460,(R u15 Z518 15)⟩,⟨(R u87 Z962 87),(R u98 Z2158 98),Z3849,(R u87 Z962 87)⟩,⟨(R Z1286 u81 81),Z2499,(R (R Z4077 u60 60) u124 124),(R Z1286 u81 81)⟩,⟨Z1527,Z2912,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2998,(R u65 Z129 65)⟩,⟨(R u109 Z651 109),(R Z2010 u119 119),Z3613,(R u109 Z651 109)⟩,⟨(R Z1074 u81 81),(R u109 Z2311 109),Z3906,(R Z1074 u81 81)⟩,⟨(R Z1390 u95 95),Z2653,(R (R Z4165 u60 60) u124 124),(R Z1390 u95 95)⟩⟩,⟨⟨(R Z296 u66 66),Z1791,(R (R Z3224 u125 125) u128 128),(R Z296 u66 66)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2046,Z3706,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u88 (R u87 Z1212 87) 88),(R u109 Z2358 109),Z3949,(R u88 (R u87 Z1212 87) 88)⟩,⟨(R Z1442 u124 124),(R (R Z2750 u119 119) u125 125),(R Z1442 u124 124),(R Z1442 u124 124)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1874 u33 33) u45 45),Z3319,(R u1 Z423 1)⟩,⟨(R u82 Z907 82),(R u34 Z2119 34),Z3801,(R u82 Z907 82)⟩,⟨(R Z1260 u17 17),Z2446,Z4053,(R Z1260 u17 17)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2804 u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z529 15),(R u98 Z1936 98),Z3465,(R u15 Z529 15)⟩,⟨(R u18 Z974 18),(R u43 Z2179 43),Z3868,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4109,(R u18 Z1303 18)⟩,⟨Z1533,(R (R Z2935 u59 59) u61 61),Z1533,Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
