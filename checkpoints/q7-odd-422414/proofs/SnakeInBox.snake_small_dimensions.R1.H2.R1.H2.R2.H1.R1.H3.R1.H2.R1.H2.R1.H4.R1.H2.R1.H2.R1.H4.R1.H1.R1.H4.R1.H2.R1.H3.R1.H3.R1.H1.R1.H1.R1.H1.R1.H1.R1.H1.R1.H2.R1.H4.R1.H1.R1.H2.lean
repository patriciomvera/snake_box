import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2087246 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138552827412566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 66526426882121) (lf 3326245)) (node (lf 95667109314694) (lf 1531963) (lf 123709823844560) (lf 3490139)) (node (lf 119309428007061) (lf 126457260597382) (lf 62129722712141) (lf 85771570872336)) (node (lf 319523) (lf 7583965201) (lf 2039929) (lf 102266258800686))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 136904298930389) (lf 3359031)) (node (lf 5570256915) (lf 102816283967642) (lf 57731273482279) (lf 3457383)) (node (lf 6107389979) (lf 15638143177) (lf 62129454063665) (lf 138548129792016)) (node (lf 100617059360903) (lf 63228026216531) (lf 2072701) (lf 117659958689846))) (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 7852171315) (lf 1558296054712582170) (lf 3522881)) (node (lf 116558702747794) (lf 16912982202) (lf 13282160193960349040712) (lf 3441009)) (node (lf 121506572230797) (lf 5436448843) (lf 64329148424243) (lf 136349643374616)) (node (lf 32438747504683) (lf 7852499029) (lf 8658067577) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 139103322218653) (lf 3490127)) (node (lf 118209782145171) (lf 1745097) (lf 59930564976683) (lf 3449251)) (node (lf 237593) (lf 15906480269) (lf 66528306159669) (lf 136349911810076)) (node (lf 3288703019) (lf 1540279456911474710) (lf 3449251) (lf 14362001475)))) (node (node (node (node (lf 9799024774) (lf 15704342618) (lf 9799024774) (lf 9799024774)) (lf 62126769446959) (lf 66526963769417) (lf 3309867)) (node (lf 114908697059465) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3342685)) (node (lf 972878684850667668) (lf 5973286983) (lf 68727060930605) (lf 102264245534736)) (node (lf 1315106070263595042) (lf 123709085556881) (lf 66527500640313) (lf 11677679662))) (node (node (node (lf 7305658333200028598407) (lf 16643981413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878470707) (lf 123709622395033) (lf 3506487)) (node (lf 12013707411) (lf 35738222026781) (lf 1612345298024710182) (lf 3260777)) (node (lf 102814874558611) (lf 1663051) (lf 13577380161131920359472) (lf 100065759117336)) (node (lf 1450151) (lf 102157552558725185994768402) (lf 14020102025498824900700) (lf 126456051843126))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 1499191) (lf 53332555817037) (lf 3227973)) (node (lf 47830433718279) (lf 4362575921) (lf 132506789404873) (lf 3391859)) (node (lf 121508719730829) (lf 7315529805) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 58827026554891) (lf 14295916693) (lf 8658034801) (lf 138550948364346))) (node (node (lf 139279) (lf 1515577) (lf 1008927826794610844) (lf 3342675)) (node (lf 963870386017198226) (lf 5839069255) (lf 1630362445917274154) (lf 3391869)) (node (lf 204817) (lf 5033746447) (lf 68727597867061) (lf 12482723875)) (node (lf 7315267629) (lf 119311441748167) (lf 3383707) (lf 16107044931)))) (node (node (node (node (lf 4764852231) (lf 16912449626) (lf 4764852231) (lf 4764852231)) (lf 11215908654132681342992) (lf 136903762043093) (lf 3440943)) (node (lf 936845489248256140) (lf 1414162721943142426) (lf 16242229475) (lf 3514795)) (node (lf 1269787) (lf 7047159881) (lf 132507057873101) (lf 9664413712)) (node (lf 56628003266567) (lf 132505178546321) (lf 13872528070709319761976) (lf 128654538260526))) (node (node (node (lf 10268844169) (lf 133056342933606) (lf 10268844169) (lf 10268844169)) (lf 102816619585683) (lf 8265118743802991411352) (lf 3440955)) (node (lf 14161207443) (lf 68723570860061) (lf 1044962122311188646) (lf 3391851)) (node (lf 102265051635850) (lf 6107521035) (lf 132506990739664) (lf 117657945423896)) (node (lf 1515697) (lf 117661972979858) (lf 139104664527069) (lf 136351656640566))) (node (node (lf 13624270987) (lf 30239992635415) (lf 68725718605901) (lf 3293511)) (node (lf 3691175943) (lf 11806492703664571351088) (lf 15638257865) (lf 3178869)) (node (lf 990895282651873420) (lf 14832738507) (lf 133605898215603) (lf 117658213859356)) (node (lf 90068884532266470469812234) (lf 14832803989) (lf 8657969217) (lf 15033172032))) (node (node (lf 3154239495) (lf 66524279136281) (lf 1843415) (lf 3473751)) (node (lf 3825410071) (lf 5839052807) (lf 130307900137643) (lf 3359103)) (node (lf 794641) (lf 183623408467982) (lf 139104933028083) (lf 15033172003)) (node (lf 1360113478899417126) (lf 14430134471) (lf 3473695) (lf 14362034262)))) (node (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 123709622509721) (lf 3178801)) (node (lf 1812127763) (lf 102816351084699) (lf 893029) (lf 3342691)) (node (lf 3959644179) (lf 13490512009) (lf 138554371817676) (lf 128652524994576)) (node (lf 15503581351) (lf 1728595) (lf 136905574121688) (lf 138550143057966))) (node (node (node (lf 900803498022609030) (lf 133056611369066) (lf 900803498022609030) (lf 900803498022609030)) (lf 102266796662930) (lf 51133398212635) (lf 3277117)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 66528037642343) (lf 3244397)) (node (lf 86322065875085) (lf 129206375243915) (lf 1085497268139327664) (lf 126454038577176)) (node (lf 1908921) (lf 6241820755) (lf 139104597409980) (lf 12482986042))) (node (node (lf 7453250302387237781643) (lf 1396146124410372118) (lf 139103322218709) (lf 3490125)) (node (lf 118207768879251) (lf 811075) (lf 16712016073) (lf 3252619)) (node (lf 221199) (lf 15906513101) (lf 133605831098546) (lf 126454307012636)) (node (lf 129205167022219) (lf 48934106587207) (lf 3227907) (lf 16107044928))) (node (node (lf 96216999387271) (lf 16711622839) (lf 12987084341976316444752) (lf 3359067)) (node (lf 119307280507029) (lf 118210990497927) (lf 1062978719843958954) (lf 3473791)) (node (lf 6509764625) (lf 6510223433) (lf 138555110105330) (lf 16241279011)) (node (lf 792729753094504590) (lf 1777753) (lf 3178789) (lf 128657222615126))))) (node (node (node (node (node (lf 1138823) (lf 15033172058) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 48934106505241) (lf 3309863)) (node (lf 1187857) (lf 33539064487979) (lf 1859683) (lf 3539291)) (node (lf 119309428007049) (lf 126458200121478) (lf 62129722712109) (lf 9663963152)) (node (lf 352291) (lf 62128917192777) (lf 66528306077785) (lf 11677466670))) (node (node (node (lf 11208417415) (lf 15704342629) (lf 11208417415) (lf 11208417415)) (lf 63225610018867) (lf 123709622493337) (lf 3408183)) (node (lf 5570453523) (lf 1548349) (lf 1612345848116297798) (lf 3506535)) (node (lf 50031738707987) (lf 14564270217) (lf 13577380161132188991568) (lf 85772107743256)) (node (lf 127005875364007) (lf 50033618214931) (lf 68727329366109) (lf 12214550582))) (node (node (node (lf 5033385995) (lf 138554572243056) (lf 5033385995) (lf 5033385995)) (lf 4094107701) (lf 1558295504352788506) (lf 3547567)) (node (lf 1237015) (lf 16912982172) (lf 13282196222757368004680) (lf 3457393)) (node (lf 121508719730843) (lf 6241755211) (lf 1666395641519816786) (lf 138548666662936)) (node (lf 58827831877675) (lf 14564368595) (lf 8658067569) (lf 131953878499386))) (node (node (lf 112159850864778) (lf 828762948696850582) (lf 139103053717661) (lf 3539279)) (node (lf 118209782145159) (lf 1745101) (lf 58830516477995) (lf 3187075)) (node (lf 237585) (lf 8707854109071898132620) (lf 68727329415253) (lf 138548935098396)) (node (lf 4094009387) (lf 1540279456911376406) (lf 3482023) (lf 737347)))) (node (node (node (node (lf 1105927) (lf 16107044954) (lf 1105927) (lf 1105927)) (lf 62125695688721) (lf 66526963769369) (lf 3326251)) (node (lf 114908697043081) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 3318163)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 110016824868412175078228012) (lf 9664200720)) (node (lf 1368103) (lf 132505178579089) (lf 13872528070710125199448) (lf 123156980039726))) (node (node (node (lf 84122371432583) (lf 16912449637) (lf 84122371432583) (lf 84122371432583)) (lf 63225878437907) (lf 136904298930329) (lf 3522871)) (node (lf 14161191059) (lf 68723839311931) (lf 128108608643239) (lf 3309929)) (node (lf 102814874558603) (lf 6107537483) (lf 132507057856721) (lf 102264782405656)) (node (lf 1515687) (lf 102158438002440724053245970) (lf 14020102025498824900668) (lf 128655075131446))) (node (node (lf 13624254603) (lf 31339772796967) (lf 68725987057755) (lf 3260741)) (node (lf 47832447000599) (lf 8657575997) (lf 16175145191) (lf 3424627)) (node (lf 846763051944411276) (lf 7315628109) (lf 134706483716307) (lf 102265050841116)) (node (lf 58827831861259) (lf 14832836821) (lf 8658034785) (lf 548928))) (node (node (lf 3154255887) (lf 35737953558581) (lf 1135030266232471708) (lf 3359063)) (node (lf 963870386017198214) (lf 6912811079) (lf 1630361895557480490) (lf 3416479)) (node (lf 532505) (lf 183623811153990) (lf 112434528969722038816768052) (lf 524323)) (node (lf 1433647) (lf 119311441748119) (lf 3244301) (lf 16241279043)))) (node (node (node (node (lf 2617434119) (lf 15033213024) (lf 2617434119) (lf 2617434119)) (lf 11216124835161333661712) (lf 119311441764505) (lf 3457327)) (node (lf 936845489248256136) (lf 103916399648939) (lf 16242262243) (lf 3162467)) (node (lf 3959660571) (lf 14027399367) (lf 139104127639757) (lf 123154966773776)) (node (lf 10846928735012479320070) (lf 132506252353681) (lf 136905641238745) (lf 131953073193006))) (node (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 133603213631667) (lf 9150562459341049888920) (lf 3473723)) (node (lf 12013756563) (lf 68723839311925) (lf 127558852591782) (lf 3441003)) (node (lf 102264984453258) (lf 7181262859) (lf 132506990739632) (lf 10201284632)) (node (lf 1450121) (lf 133055269986450) (lf 139104664527037) (lf 138550679928886))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 68725718605853) (lf 3342663)) (node (lf 5838659591) (lf 581699) (lf 136905372803273) (lf 3277173)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 134156727894226) (lf 10469720092)) (node (lf 102816082649227) (lf 16443416725) (lf 8657838145) (lf 827456))) (node (node (lf 122887) (lf 66524816023605) (lf 1835222) (lf 3490135)) (node (lf 5972893719) (lf 6912794631) (lf 129758144512202) (lf 3383707)) (node (lf 794689) (lf 1712209) (lf 136905641320661) (lf 15435874339)) (node (lf 1360113478899417102) (lf 14430134423) (lf 3490079) (lf 123159664394326)))) (node (node (node (node (lf 13355786375) (lf 133055940280416) (lf 13355786375) (lf 13355786375)) (lf 16174686353) (lf 136903762043081) (lf 3211569)) (node (lf 3422740499) (lf 103366643826858) (lf 958565) (lf 3359079)) (node (lf 6107127827) (lf 14564335817) (lf 138554573168844) (lf 131951059927056)) (node (lf 12282290311) (lf 50033618231379) (lf 136905574121656) (lf 102266795671606))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 133053122240658) (lf 50033349713947) (lf 3350935)) (node (lf 86321931657363) (lf 95509714816837451367415836) (lf 62129454243913) (lf 3285391)) (node (lf 103914386186389) (lf 13691871370) (lf 1990771) (lf 128653061865496)) (node (lf 1908873) (lf 7852433491) (lf 139104597278908) (lf 123157785346106))) (node (node (lf 9887652997286160605194) (lf 101717107957911) (lf 123709890928797) (lf 3359055)) (node (lf 100615582834823) (lf 630857) (lf 1117024664621465800) (lf 3375481)) (node (lf 188431) (lf 14027432077) (lf 2007157) (lf 128653330300956)) (node (lf 102266259726474) (lf 48934106587159) (lf 3293443) (lf 16241279040))) (node (node (lf 79174434898054) (lf 136901614297241) (lf 15101305049) (lf 3391835)) (node (lf 119307280507017) (lf 127008023044231) (lf 129207784521898) (lf 3506559)) (node (lf 6510092313) (lf 7583965257) (lf 136355885498580) (lf 16643981347)) (node (lf 96768768688294) (lf 66526426882133) (lf 3227941) (lf 131955757547606))))) (node (node (node (node (node (lf 1204359) (lf 827482) (lf 1204359) (lf 1204359)) (lf 35737416622125) (lf 66526426882073) (lf 3326247)) (node (lf 79724190736521) (lf 33539064487963) (lf 63229100089443) (lf 3178845)) (node (lf 828746454143238280) (lf 1646665) (lf 68726792478797) (lf 95667175669776)) (node (lf 417827) (lf 101553901350691461164236816) (lf 66528306077753) (lf 11677491246))) (node (node (node (lf 13355901063) (lf 16107044965) (lf 13355901063) (lf 13355901063)) (lf 63225878454323) (lf 136903762026649) (lf 3424567)) (node (lf 10134659219) (lf 35738222026805) (lf 1612345848116297766) (lf 3178857)) (node (lf 50031738707979) (lf 15638012041) (lf 13577380161132188991536) (lf 10200834072)) (node (lf 127005338427527) (lf 63227757748243) (lf 68727329366077) (lf 123157516910646))) (node (node (node (lf 9597722763) (lf 136355683172466) (lf 9597722763) (lf 9597722763)) (lf 7852204085) (lf 1810525) (lf 3178821)) (node (lf 3691192343) (lf 35738222010417) (lf 13282196226605860028488) (lf 3482023)) (node (lf 121506572181645) (lf 7315497035) (lf 1666395641519816754) (lf 10469269532)) (node (lf 32438747488267) (lf 14832804051) (lf 8658067553) (lf 133053390143546))) (node (node (lf 112160656171146) (lf 101167352037526) (lf 139103053652125) (lf 3178833)) (node (lf 819738705199775878) (lf 14228750536) (lf 1630362445917470794) (lf 3219847)) (node (lf 532509) (lf 5436432455) (lf 68727329415221) (lf 11677319203)) (node (lf 7315234859) (lf 1540278906820018198) (lf 3514795) (lf 15033172035)))) (node (node (node (node (lf 1543626759) (lf 16241279066) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 103972048137830297449857048) (lf 3359023)) (node (lf 792713258540826760) (lf 1414163272303001626) (lf 133606435250403) (lf 3375457)) (node (lf 972878684850667656) (lf 5973352521) (lf 110016824881924623227781164) (lf 9664225296)) (node (lf 30239724199943) (lf 132506252353737) (lf 13872528070710125199416) (lf 11677769774))) (node (node (node (lf 9731907719) (lf 128658296356966) (lf 9731907719) (lf 9731907719)) (lf 92484965266054652776169490) (lf 136903761928345) (lf 3359035)) (node (lf 10403111059) (lf 68723570860085) (lf 127558852821190) (lf 3342697)) (node (lf 85772310036618) (lf 7181279307) (lf 132507057660081) (lf 10201071640)) (node (lf 1368201) (lf 133605092925651) (lf 14020102025498824769596) (lf 131953610063926))) (node (node (lf 10403045515) (lf 31339772796951) (lf 53332555816989) (lf 3293509)) (node (lf 3691175955) (lf 4362543153) (lf 136904835915977) (lf 3473779)) (node (lf 990878240020267148) (lf 100344827939109294114947084) (lf 134706483716275) (lf 10469507100)) (node (lf 90067113590792198824411146) (lf 16443449557) (lf 8658034753) (lf 14362001472))) (node (node (lf 3154239499) (lf 35737953558553) (lf 1135030266232406172) (lf 3408215)) (node (lf 963870385950048390) (lf 56630687899719) (lf 130307900334283) (lf 3473789)) (node (lf 794649) (lf 183623811153934) (lf 112434676543674628493180980) (lf 14362001443)) (node (lf 26941189349415) (lf 14564384967) (lf 3244315) (lf 16643981379)))) (node (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 123709622509769) (lf 3506479)) (node (lf 936845489248239752) (lf 103916399648923) (lf 827491) (lf 3260771)) (node (lf 6107144219) (lf 14564270279) (lf 139104396091597) (lf 9664503824)) (node (lf 12282355879) (lf 1008921229187940496) (lf 136905641238713) (lf 133052584837166))) (node (node (node (lf 13490069641) (lf 138553901154406) (lf 13490069641) (lf 13490069641)) (lf 133602945163411) (lf 9150593986187708924056) (lf 3506491)) (node (lf 14161240211) (lf 68723839311917) (lf 127008761233574) (lf 3457387)) (node (lf 1286173) (lf 58829979607051) (lf 132506990543024) (lf 123155503644696)) (node (lf 1908913) (lf 1744981) (lf 139104664395965) (lf 12482773050))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 105180088500219139439820828) (lf 3293515)) (node (lf 5838921751) (lf 614467) (lf 16712081641) (lf 3309941)) (node (lf 990895282651824268) (lf 13758980237) (lf 134156727894194) (lf 123155772080156)) (node (lf 129205167055019) (lf 9003002018649834406036) (lf 3162371) (lf 15435874368))) (node (node (lf 385039) (lf 66524816023577) (lf 1843297) (lf 3539287)) (node (lf 5973155865) (lf 98531217821732469624815622) (lf 129758144512170) (lf 3408255)) (node (lf 4362313753) (lf 6510223437) (lf 139104664576213) (lf 15704342563)) (node (lf 1360113478899384334) (lf 14430036119) (lf 3522847) (lf 14362124374)))) (node (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 131953275027600) (lf 119311441666201) (lf 3277107)) (node (lf 5570224147) (lf 103366643826842) (lf 1892455) (lf 3408231)) (node (lf 3959644171) (lf 15638077641) (lf 1974385) (lf 133050571571216)) (node (lf 15503646887) (lf 63227757764691) (lf 136905573990584) (lf 12214337590))) (node (node (node (lf 2885804043) (lf 138554169589866) (lf 2885804043) (lf 2885804043)) (lf 133053390676114) (lf 1558296054712647754) (lf 3375425)) (node (lf 117108525703317) (lf 139100906021021) (lf 66527500755017) (lf 3375473)) (node (lf 121506572230805) (lf 15705137290) (lf 64329148555347) (lf 131951596797976)) (node (lf 1044936280432230536) (lf 6241853525) (lf 139104060407996) (lf 12483076154))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 139103322218701) (lf 3408207)) (node (lf 118207768879239) (lf 11953940565911115726914) (lf 1925227) (lf 3408249)) (node (lf 1812127759) (lf 15906611405) (lf 68727597867123) (lf 131951865233436)) (node (lf 128654538793098) (lf 47834326425623) (lf 3326211) (lf 16643981376))) (node (node (lf 95667176464522) (lf 16711622809) (lf 15101305041) (lf 3440987)) (node (lf 119309428007063) (lf 126458200129735) (lf 1941613) (lf 3539327)) (node (lf 6510092305) (lf 7584096337) (lf 138554908754132) (lf 16912449571)) (node (lf 96768768688270) (lf 48934106603545) (lf 3260709) (lf 133055269191766))))) (node (node (node (node (node (lf 1204363) (lf 15435874394) (lf 1204363) (lf 1204363)) (lf 35737416622097) (lf 66526963769429) (lf 3244331)) (node (lf 97316511015053) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 972861642219094152) (lf 5436416071) (lf 68727060930637) (lf 100065222246416)) (node (lf 811043) (lf 132506252353741) (lf 70926621024345) (lf 117659421818926))) (node (node (node (lf 13356032135) (lf 16241279077) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 136904298930377) (lf 3473719)) (node (lf 10403094675) (lf 35738222026797) (lf 1612345848116068390) (lf 3228009)) (node (lf 85232590957988797898440714) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 95667712540696)) (node (lf 127005875298439) (lf 63228026183699) (lf 68726792364093) (lf 12214640694))) (node (node (node (lf 10403029131) (lf 138554706460786) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 53332555817045) (lf 3195205)) (node (lf 5838675991) (lf 4362575929) (lf 136905372803303) (lf 3359091)) (node (lf 121508719730837) (lf 6241787981) (lf 1666395641519685682) (lf 95667980976156)) (node (lf 58827831894059) (lf 16443416787) (lf 8658067521) (lf 136351925076026))) (node (node (lf 1171471) (lf 100617260679318) (lf 1135030266232471756) (lf 3162451)) (node (lf 963853893275631750) (lf 1630279) (lf 1630362445917470762) (lf 3375485)) (node (lf 794653) (lf 5436432399) (lf 68727597867093) (lf 12214255651)) (node (lf 4094042157) (lf 14564384979) (lf 3547567) (lf 15704342595)))) (node (node (node (node (lf 2617368583) (lf 16643981402) (lf 2617368583) (lf 2617368583)) (lf 62126769446929) (lf 123709622509781) (lf 3408175)) (node (lf 936828446616682632) (lf 1414163272302936090) (lf 15705358563) (lf 3490145)) (node (lf 972878684850651272) (lf 7047094345) (lf 139104396091627) (lf 117657408552976)) (node (lf 56628540203047) (lf 123709085524113) (lf 13872528070710125068344) (lf 126455514972206))) (node (node (node (lf 10268778631) (lf 131956831289446) (lf 10268778631) (lf 10268778631)) (lf 92487031319405306755432466) (lf 9150593986187843240136) (lf 3391803)) (node (lf 12013723795) (lf 68723570860077) (lf 127558852821158) (lf 3359083)) (node (lf 102265051635858) (lf 7181393995) (lf 132506789224625) (lf 10201096216)) (node (lf 1908903) (lf 133605092909203) (lf 14020102025498287898684) (lf 133053121708086))) (node (node (lf 11476787339) (lf 31339772698647) (lf 68725718605909) (lf 3342661)) (node (lf 5838659603) (lf 8657575993) (lf 16712016103) (lf 3506547)) (node (lf 990895282651873428) (lf 14027432139) (lf 134706483585203) (lf 10469531676)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 8657969249) (lf 737344))) (node (node (lf 122891) (lf 66524816023607) (lf 1135028616360984732) (lf 3424599)) (node (lf 1253401) (lf 6912925767) (lf 130307900334251) (lf 3539325)) (node (lf 532497) (lf 183623811121166) (lf 112434676557187076642734132) (lf 737315)) (node (lf 26941189316623) (lf 14564384919) (lf 3440927) (lf 16912449603)))) (node (node (node (node (lf 9597689991) (lf 128657893703776) (lf 9597689991) (lf 9597689991)) (lf 16174686383) (lf 136904298930391) (lf 3522863)) (node (lf 1204243) (lf 103916399583387) (lf 860261) (lf 3309923)) (node (lf 50031738724379) (lf 15638012103) (lf 131957302051020) (lf 126453501706256)) (node (lf 11745419399) (lf 1080978823225868432) (lf 136905641107641) (lf 136351119769646))) (node (node (node (lf 13490135177) (lf 131957099724906) (lf 13490135177) (lf 13490135177)) (lf 133603213598867) (lf 51133398278219) (lf 3522875)) (node (lf 14161436819) (lf 68723839311901) (lf 1908841) (lf 3506539)) (node (lf 6241624093) (lf 99740291233316286277107722) (lf 132506722107568) (lf 10201374744)) (node (lf 1515657) (lf 5973385299) (lf 139104597410012) (lf 117660227125306))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 105181121531399715324264476) (lf 3342667)) (node (lf 100615582834835) (lf 680003) (lf 16175145161) (lf 3342709)) (node (lf 221207) (lf 14832771277) (lf 134156727763122) (lf 10469810204)) (node (lf 129204361715851) (lf 1761367) (lf 3187075) (lf 15704342592))) (node (node (lf 96216999387275) (lf 12416639129) (lf 6510321753) (lf 3178841)) (node (lf 84122774184073) (lf 127008023060679) (lf 129758144315562) (lf 3441023)) (node (lf 4362280977) (lf 7583965261) (lf 139104933028053) (lf 16107044899)) (node (lf 1360112928808026126) (lf 972895731106496662) (lf 3326241) (lf 126458199326806)))) (node (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 136903762043033) (lf 3309875)) (node (lf 3422773267) (lf 103366643761306) (lf 57731273482311) (lf 3424615)) (node (lf 6107127819) (lf 14027399305) (lf 62129722695761) (lf 136349106503696)) (node (lf 15503515783) (lf 63228026200147) (lf 136904768684216) (lf 12214362166))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 3825639475) (lf 1558296054712647706) (lf 3473729)) (node (lf 116558434312338) (lf 12685099164) (lf 66528037642313) (lf 3408241)) (node (lf 103914386186381) (lf 1679437) (lf 64329148555315) (lf 133051108442136)) (node (lf 1400875) (lf 7852466261) (lf 3129472) (lf 126456320278586))) (node (node (lf 112710479093899) (lf 101167352135846) (lf 123709890863261) (lf 3457359)) (node (lf 118209782161559) (lf 1679561) (lf 59930565173291) (lf 3424633)) (node (lf 157231907782670) (lf 14832738445) (lf 66528306159701) (lf 133051376877596)) (node (lf 128655344099466) (lf 1540279456911474758) (lf 3350935) (lf 16912449600))) (node (node (lf 95667176464518) (lf 136351858475160) (lf 15101272273) (lf 3473755)) (node (lf 119307280490633) (lf 117661167575174) (lf 68727060930667) (lf 83572547584016)) (node (lf 10625756967207180632080) (lf 6510223377) (lf 138555110105300) (lf 100067235512366)) (node (lf 96768768655502) (lf 66526963769431) (lf 3309861) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212e105820f0f05 0x212c38282090e15 0x21361be836a9097 0x14a2427c31b05c9) (w 0x1bcc34d48519096 0x2156370861090a7 0x215e40a84b91039 0xa7242cc6f30c79)) (q (w 0x179c320485b815a 0x2176088829c8c83 0x1b0242fc6e10dbd 0x12b2360c6df0dc2) (w 0x107417246df891a 0x2186379860c883b 0x16fa431c4b90b15 0x219e2f288658df6))) (q (q (w 0x1bc42df48698be6 0x21b636d886b8bd2 0x1bc2437c2750b1d 0x21c62df868d0de6) (w 0x218c25188530db5 0x1bcc31648738972 0x193434585fe8c5b 0x163a43ac2dd0312)) (q (w 0x178c350487790da 0x98243dc4a910f3 0x21fe133887d8356 0x1832440c86d10c5) (w 0x21b42c6460d90b2 0x220e37986bc90b3 0x22162df85290de2 0x179c2fa48878972)))) (q (q (q (w 0x192436c86b89113 0x802285c2dd0a16 0x684132488b83aa 0x8cc14d488d81b6) (w 0x16fc2f386fc911f 0x184c36285f09123 0x224e06182608be3 0x16fa44ac86d0b15)) (q (w 0x1a7c2f088978dee 0x214625c88509133 0x1c4a44dc1c703e5 0x2244ec17302de) (w 0x9bc129489f846e 0x228e15582d09143 0x17042b482ad0b55 0x1a6e441869a914b))) (q (q (w 0x2172441c3130601 0x143c298485d8546 0x1a1c36c8648914f 0x12ba454c45505ba) (w 0x107c2cf48ab8346 0x22be215859e915b 0x22c63ef82bd0f69 0x1a3a2f4c5e90dcd)) (q (w 0x1b1432f48b38d22 0x22de3488660916b 0x178431248b98c2a 0x4a409580088bc3) (w 0x22f637986789177 0x18ba31ac5e50c69 0x18d434048bf8dd6 0x1eec15e881e8c6b))))) (q (q (q (q (w 0x230e2e3881e9183 0xb92448c8910c55 0x1072462c45d08b2 0x178c309441d8826) (w 0x232631f81f5118f 0x4be0988007025d 0xa32098c6f30c41 0x1b843374621843e)) (q (w 0x1b6c379866a9197 0x17be2f085ee919b 0x1be2467c0ad01d9 0x184e2df86130d8a) (w 0x179c30b48d183ea 0x1e8413787fe8c2f 0x68c13348d38f9a 0x235e37586e891ab))) (q (q (w 0x20722f2c5e50be5 0x23663d287d104de 0x180246dc64505b9 0x8022efc1890bbe) (w 0x15c42ce4601809a 0x167a46fc42b11bb 0x14c14d48e1835e 0x7540fd48e3853a)) (q (w 0x239e0ea84f691cb 0xa34311c8bf0c45 0x15c42aa48e984b2 0x23b624684f491d7) (w 0x19ea477c6f30cb5 0x23ce33688f18dd6 0x1f7247ac48d0ab1 0x166247bc5c70b82)))) (q (q (q (w 0x17443ee48f98ae2 0x131c3fb48fb8b92 0x170440e48fd8ff6 0x173c40e48ff8b8a) (w 0x172c3ee49018b92 0x173440e49038fa2 0x12ca481c9030ba6 0x19c2482c1990996)) (q (w 0x17343c1490790f2 0x189642a86249213 0x68c259485583ea 0x24360d182009217) (w 0x243e41883a1100d 0x244615582a90ec5 0x244e3ee84b90fb1 0x24563e783a10fb5))) (q (q (w 0x245e3a382b70f31 0xa7a48cc4b9094d 0x205a300c1d30c02 0x74c0fe491b890a) (w 0x220e4418536923b 0x1bea48fc1af0a6d 0x172c42046fb8d22 0x982480c9011032)) (q (w 0x14da490c0d70462 0x1b0a491c31b0642 0x13dc24949258bc6 0xd6428d492780aa) (w 0x1abe37986ae9253 0x18c4495c6e10d95 0x124027808c925b 0x24c627e8532925f)))))) (q (q (q (q (q (w 0x14dc29983590a31 0xa6a49ac1b91267 0x1b1a49bc1bf043e 0x1b6c2c845e98bd2) (w 0x1b7646b86dc8d8f 0x175249cc62503ed 0x42fc893b8dc6 0x102c2c7493d8312)) (q (w 0x250637586c8927f 0x1a724a1c1c703ed 0x1f5a34ec6c90dd6 0x251641d86c984de) (w 0x17562eb85d50001 0x151a2ebc8d70d7d 0x1bac30746bf8aba 0x1d024a4c62f128f))) (q (q (w 0x1e5a4a5c26d04de 0x1e0a4a6c7c7038e 0x1f424a7c77f04de 0x63c0fb49518556) (w 0x179e2f3863692a7 0x13ca31bc55d0b59 0x9c449f49558906 0x255e0c784a8927f)) (q (w 0x2566029805509f5 0x256e027805109f5 0x13d2363c4b90d8d 0x156c2a2495d8a1e) (w 0x1b0c2f1863e92bf 0x156c15185ba8bc7 0x258631182528c7f 0x15ea4b1c50f0b6d)))) (q (q (q (w 0x188c1454965879a 0x259e36286b48c47 0x8a414646338c66 0x25ae0e384e892d3) (w 0x71c2748633051d 0x25b627e85b68c67 0x145a4b7c6eb0d61 0x13f42de452d8a5a)) (q (w 0x1b8435949718546 0x1ace2a184e50d96 0xa2a365c3230379 0x132429849738bce) (w 0x1ac64a386b092eb 0x14c24a3c18f04a5 0x1b8c333497789fa 0x12dc25146678c8a))) (q (q (w 0xc6418b81bc92f3 0x1e4c103871a92f7 0x25fe0f5820912fb 0x16ba4bec84b12f9) (w 0x9c43ee498189fe 0x261627f85269307 0x14d24c3c6e10d3d 0xb924c4c531036a)) (q (w 0xb924c5c3cd0646 0x7c24c6c40f082a 0x109c17246258c4a 0x26462be8598931f) (w 0x16724c9c4050b1d 0x167a4cac5990372 0x13a24cbc1b1036a 0x24ec322499992ce))))) (q (q (q (q (w 0x24f2322c2dd0002 0x15fa49dc221044e 0xe34172499b8b6a 0x267e1198266933b) (w 0x16da4d0c2330541 0x63c3fb49a3879a 0x269e01a82e4934b 0x26a62e285d30fbd)) (q (w 0x11b24d5c31505fd 0x154a235c46b05c6 0x38c004446d879e 0x8cc2ac49ad81c2) (w 0x26c62ae8876935f 0x10f44d9c8f10de9 0x171422589b58b7e 0xcac1988644936f))) (q (q (w 0xc7418984b29373 0x26f624685529377 0x15224dfc35d0a31 0x162a4e0c4eb0512) (w 0x13fc27249c38ab6 0xe8c1cd8644938b 0x27260c984a8938f 0x1b144e5c6f90b7d)) (q (w 0x180c44c89c8939b 0x34c00085db0d16 0xf94067833105de 0xdbc00784bb138e) (w 0x1a7c32f84a90946 0x1be437086c50cde 0xcac19882ef0dee 0x10a421182e4801f)))) (q (q (q (w 0x80c25b85369393 0x263e210898e939f 0x11024cec3871339 0x1a024e8c32f022a) (w 0x1b1433f486790ce 0x58c39146b58d6a 0x112c22049d38dfe 0x275e134858e93ab)) (q (w 0x16424ecc6f50b7d 0x17fc0c4486d90da 0x91c15a88748bff 0x1b9c2d485af077e) (w 0x2776119855493b7 0x277e25d83830a45 0xa7c29b85b30a35 0x15640ce82390352))) (q (q (w 0xc4c1d884af0aa6 0x13d417f82e1062e 0x6bc25a49e1891a 0x12344f2c4ad13c7) (w 0x4540a6874693cf 0x1b9c379867913aa 0x1e642e5844b0b52 0x15d41e983cf0f2e)) (q (w 0x1e2c172855b0ae6 0xfc423882f70aa6 0x13f43c489e713c2 0xca419c804b00aa) (w 0x1c24684fb09ea 0x15640ec823893c3 0x2786003848d13c2 0x9524f4c21f0aad))))))) (q (q (q (q (q (q (w 0x5cc3c149eb9122 0x197a4f7c78b13db 0x27ce1b889f1939a 0x27d6238816d0f15) (w 0x163c12a855b13d1 0x1bcc34886db0c52 0x10141f1866b0ce6 0x3144fa878705de)) (q (w 0x1c9c13889e10f1e 0x11c44f749e98efe 0x27de0b8870493eb 0x27e6382816f0f05) (w 0x17bc12a49fb8062 0x1e0c0b2874693fb 0x1e624ffc107017a 0x27ec4ff4a018a1e))) (q (q (w 0x1c23980ed0846 0x9524f4c9f513d2 0x128c25b859b04d2 0x19cc34886290d46) (w 0x18a610f877f07c6 0x18a421280cb0e4d 0xfe4208878705de 0x154c2ab8483132a)) (q (w 0x18a63c7877f0ae6 0x17044fdca010f25 0x1e5c4f489ff8b92 0x27ea314c9e10c52) (w 0x26524f0c5cf0b8a 0x148a4f4c5730822 0x11d423949fb86fa 0xdac1a384409403)))) (q (q (q (w 0xe8c501c9c71372 0xf8c1f280730802 0x7644d04a0582be 0x37c20983f6940f) (w 0x18a4180816d0e4e 0x12ba504c4710f16 0x28360ce8a0b8996 0x12342a985750a36)) (q (w 0x18a45048a0f85c6 0x26544c784729413 0x284650482e30ae6 0x122c4dc84bd0945) (w 0x284e2ed868b0d2e 0x285634b848b0945 0x56c0008a1306e1 0x284e17780d3019e))) (q (q (w 0x19bc34f865f140a 0x1b8436285f50cf6 0x1bdc37c86430dd6 0x16fc09086fd0dea) (w 0xbbc50887970f12 0x1d943c28a070f02 0xed426e853b0f1a 0x1e3c50487870076)) (q (w 0x1c9a502c629141e 0x10943c58a1182da 0xb8c2b98995131e 0xa6c2ba82c2942f) (w 0xb0e45d82330aae 0x1a424083930e09 0xf8c0af879307f2 0x1a7c2518a130972))))) (q (q (q (q (w 0x17cc33086730dc2 0x16fc22d86910dee 0xb0c3c4812f10ca 0x285c3cb8a010f16) (w 0x14c27d848305de 0x28243c38a050222 0x14ec3c687650f0a 0x1e3c01d83b509ba)) (q (w 0x1e2a01dc629141e 0x15cc4ca898f13c2 0xec161c9ff0f2e 0x1bac4ec403b85c6) (w 0x16ac4f0c6e90c53 0xa8c0a987469403 0x54e2d485ab08a6 0x16fc37886f30dce))) (q (q (w 0xf3c3cb879913fe 0x156c2b9857507a6 0x15427687890aa6 0xee27e803b0096) (w 0x13b62df86fb0ce5 0x281617786fb87c6 0xfe421287270196 0x1e1c24689950f1e)) (q (w 0x27a62b989e90aa6 0x227c2ac84ef0541 0x104c06c83f69413 0x11c4180878b1422) (w 0x280a209c03b0012 0xf9403780730802 0x19bc32f815f07c6 0x1b8436285f50cf6)))) (q (q (q (w 0x1bdc37c86430dd6 0x35409086fd0dea 0x1e0417787890b7e 0x1e343b287851412) (w 0x1e5c0048097076a 0x271a04bc7870f1e 0x1cc20085a908a2 0xf8c1f286e700de)) (q (w 0x17cc33986f302be 0x21942df86910de2 0x1e64177878901aa 0x2cc2ab855b0aea) (w 0x104c3c380970222 0x1e343b287850f1e 0x1e5c01d800909fa 0x227c0ed409793d2))) (q (q (w 0xb0a209c55909f6 0xc041fb42c385c6 0xf8a2fac9ad0be7 0x1c9c34884050ce6) (w 0x2e406180d710ca 0x21fa4f4c009046a 0x1e1c17789e9015a 0x15cc1e987970bea)) (q (w 0x1dfc11a8557079a 0x12343c782c3012e 0xcec01d80090826 0x1d1a01dc2e30076) (w 0x11343cc8097857a 0x27842d444138896 0x9924f4c44b0beb 0x28260cd8a0384ee)))))) (q (q (q (q (q (w 0x1ba637486eb0de9 0x1c9a327c64f05b9 0xf8c06180c71412 0x16fc37b86e10cde) (w 0x282606d8a08941f 0x283e50784050e4e 0x23c240845b00c9 0x19c03487050056)) (q (w 0x26e41b5837106e6 0x100420283a30e4e 0x19cc1f183e507f2 0x35443286910cc2) (w 0x1e2c3c48a0f0efe 0x27d43c382ef13da 0x1d943c28a170f2e 0xc1da82e30f1a))) (q (q (w 0x19863c7803b0016 0x282e28d819f1415 0xb8c24685530aea 0x283c1618660941f) (w 0x120c27d403b8076 0x198644c84a28587 0x284e3c98a0f8972 0x1b0a50bc52b0b31)) (q (w 0x273629186c3939a 0x1bea339c6910ce5 0x1cc0af4a1981aa 0x16ba50ec0d31437) (w 0xaac374c5bf0dd2 0x28860ec889e943f 0x1982509ca130f1d 0x276c3c14a238906)))) (q (q (q (w 0x8e400381da93b7 0x289e1b9836a944b 0x16fc14885e70df9 0x28ae44087929453) (w 0x18aa360c6c10a45 0x9c44f5462b8c86 0xdcc29146438196 0x284e1778a12945b)) (q (w 0xa32438c87108f1 0x35412a4a2f8562 0xf8c36286709463 0x11e44ef89da9467) (w 0x1bc4379868d0d7a 0x1e343b287850b7e 0xdf43c787930b86 0xcfc27e844b0f26))) (q (q (w 0xb9428987990a22 0x31c1f149db8076 0x16fc37b86e10cde 0xfe424049df8e4e) (w 0x28a251bca19146b 0x1dfc11987810242 0x87c27d81bf146e 0xfe421589de9473)) (q (w 0x283c3cb49df932a 0x28e4241854d13be 0x277e3c787930b86 0x12a41fc8a330d41) (w 0x9840c588e10186 0x1dfc2bf827904be 0x155c2ac8483146e 0x11c43c382ef13be))))) (q (q (q (q (w 0xd741a989db0f16 0x1e643c985c306b2 0xb94288878f0a26 0x2892350c7890076) (w 0x12bc013819d1442 0x13ec2bf84cf095a 0x1a8424685530ab2 0xec17283530a26)) (q (w 0x263c1e389948077 0x13b41ef46a185ca 0x276e25c84a291c3 0x15543cb89df8906) (w 0xf7c2ad83f9132a 0x1b9c337869f02a6 0x1bc437b86f30dc2 0x2d405b80ab0b7e))) (q (q (w 0xd741b083b10f32 0xe6427e82e30a26 0xbbc3c487930076 0x27b43c584710f0e) (w 0xdcc24041538f1e 0x992510c523141f 0x283c1b54a258362 0x288435e86f30cb6)) (q (w 0x100406980cf1372 0x12e427683df07ca 0xed41e183c50f2e 0x1e140a982e50d42) (w 0xe6427e878d0eca 0xbbc3c487930076 0x27b43c584710f0e 0x144c35041538f1e)))) (q (q (q (w 0x27fc2e187970f32 0x1e4c4f6878b02a6 0x57422141538076 0x34c06789b906e2) (w 0x19ec337865f07ca 0x1be437586e10d8a 0x16fc350c6f50dee 0x26543cb88e10802)) (q (w 0x1e343b2878505de 0xf1c1e183b50732 0xb941d687870f12 0x1e3c01d81530a22) (w 0x28862e3878291c3 0x54c287879911c2 0x12bc0d5859e82a7 0x67425748e1899e))) (q (q (w 0xb941e189949467 0xb7251cc5130ae2 0x175c2d446498c92 0x9c17f4a3b8a46) (w 0x28fe2568a3d895e 0x4841474a41896e 0x18a6314862e9487 0x2916090862f851e)) (q (w 0x7643c087830556 0x144c27d8799037e 0xbec172800906a6 0x123401d83ad075e) (w 0x29261498238948f 0x282c2aa84fb0b76 0xb8c1e383c50676 0x1401282650762)))))))) (q (q (q (q (q (q (q (w 0xbfc0d781b90006 0x279401d8a47147e 0x291e3c48153091a 0x28fa525c4c70b31) (w 0xf1c2cc4a4d8996 0x1444263898f05ca 0x170c2e287930f16 0x27fc3cb8a390f32)) (q (w 0xee01d8153148e 0x9920a9c5710b6d 0x23140a949ff84f6 0x170c2e787990f16) (w 0x16b448b87829473 0x12ec3458a14922f 0x3400089c70bb6 0xf7c1f183310746))) (q (q (w 0x196c335884d06de 0x1a3434886f30d46 0xdf417784790d1e 0x19ae03487048cb7) (w 0x1e2a347c0bf0299 0x11741fc87890cb6 0x15c40a98995088a 0x156c2d4465b8f32)) (q (w 0x128c1fc851f132a 0x1bc437986e71432 0x16fc37b86e10d3e 0x285624184a2909b) (w 0xca44dc84f30622 0x291e1b7836b00e6 0x122c4268445146d 0xb74326868b0d2e)))) (q (q (q (w 0xe6c523837306f6 0x1a7c32f83e50746 0x1be437086c50cde 0x35450c85bf0dee) (w 0x1c9a426c2ef09ba 0x291e1f18a37818e 0x1102527c3f90856 0xca43c08a518242)) (q (w 0xdaa529c4f3135e 0x120c251851f001e 0x1d943c285a914a6 0x1b9c3bf82ef0f1a) (w 0x1bac33d86f10de6 0x1bdc370869f0dea 0x294e37c86c50cbe 0xdac1948955001d))) (q (q (w 0x156c5298445141e 0x19bc32f8a4f132a 0x1bdc37c86e10d8a 0xbbc239884d0b7e) (w 0x14ec3c687650f0a 0x27d43c382e5067e 0x1e3c01d87931472 0x27d43c3865b0f12)) (q (w 0x1e343b287851472 0x1e3c01d84dd0a76 0x3e3c982e5067e 0x1c9a32dc64d05b9) (w 0x120c2a9465f84ea 0x218c251855b0d8b 0x1bcc37086db0d3e 0x12e42e486f10dee))))) (q (q (q (q (w 0x1be62bf85528de3 0x16fa426c2ef0cc1 0x1982378c5c90de2 0x193434586970916) (w 0x1bc420083fb05ba 0x1e343b2878505de 0x172419f84dd0a76 0x1e3c3c987970972)) (q (w 0xb9400789f50f0e 0x19361c58534801f 0x2622330c4c50945 0x135429846f1870e) (w 0x45404b878092ab 0x27dc3c540978242 0xec4c4899d0716 0xb72007c00f05ca))) (q (q (w 0x1a4434046678cce 0x166425b884c8d03 0xb8c4f6878b131e 0x3c2b985530906) (w 0x21363c789f50f0e 0x27de3c585d30f05 0x28843cc815308b2 0x2136007803b109a)) (q (w 0xa32515ca2b0f1d 0x15c19d46298c52 0x294e27a84f3149f 0x29563c789db0f25) (w 0x15d452bc4590b6d 0x172c3cc878b14b3 0x16dc3cc4a5b8b82 0x284e509878e94bb)))) (q (q (q (w 0x1a452fc9f106dd 0x26241c983730e0a 0x294c17784831426 0x1e1c4f7878f0f2e) (w 0x3c171879714b6 0xfda007c84d0076 0x3a426c2e70186 0x26cc21f400f93ea)) (q (w 0x23142db49b38b7e 0x2986177836a94b7 0x293a531c29303b5 0x164c2404a4f85c6) (w 0x16f437c8471147e 0x293c1728351069e 0x13cc02b8a630aa6 0x3c476848d0ab2))) (q (q (w 0x12dc2c5400f8076 0x3e00789ee949f 0x10fa532c4c70a61 0x1bd4375867b022a) (w 0x23341ef467b8b7e 0x1bcc37389168dd7 0x97a33cc43f0cf2 0x1e5a379c2610046)) (q (w 0x294a37aca390b92 0x245e007803b0aa2 0x1a7c1ef83110945 0x1a8437b86e10cde) (w 0x155424182ef0b7e 0xb941da83c7122e 0xe643c687650f0a 0x1e243c78787001e)))))) (q (q (q (q (q (w 0x1a7e05480c08cdf 0x73a350c3cf1335 0x172443141cf8306 0x130624b84c08dc3) (w 0xbd22b6c49b0ad9 0xb5419b42f585a6 0x7460c181d0866f 0x1312261c4970985)) (q (w 0x126c2b744c5892e 0x15ae24d856a8adf 0x8b2117c185045d 0x6040c9422d830a) (w 0x143624c850c8327 0xeaa1d4c2d70751 0x60c0e643ab85ae 0x12260c38488839b))) (q (q (w 0x122a243c187090d 0x172c49f448b830e 0x218e2e488728def 0x271a439c2d51371) (w 0x176c000491785ae 0x17762ee80008bb7 0x622000c5d90001 0x17ec0c445d98bf2)) (q (w 0x6262fe81888bf3 0xb722fdc64705b9 0x19641a642dd8c96 0x16fe37e85be869b) (w 0x1a4a1a6c6910699 0x1b942fd45fd8dc6 0x191e36c86a68bf7 0x17e2000c6d90001)))) (q (q (q (w 0x1b6432445f98db2 0x192e35d86948c93 0x62232cc6bb0d51 0x1aec16e41898d76) (w 0x1946345865085bb 0x176a32ac68b0ca9 0x1a2c32d45db8d16 0x17de31d85f68cb7)) (q (w 0x182a302c63b0c09 0x18ec2ee460b8c76 0x122616c84888bbb 0x122a243c2d9090d) (w 0x1254244448b85b2 0x121e24a84868913 0x14b2245c4950915 0x171c451452d86b2))) (q (q (w 0x1a2e2e488508c77 0x128a348c053124d 0x28843374693920e 0xf1c52d8799075a) (w 0x19be01d800f05ca 0x16643cb86f114a9 0xf7c25183f9096e 0x120c44b88cb130e)) (q (w 0x19bc1cc803b0aaa 0x196a34ac78f001e 0xf7c353c40107f6 0x1aee51087988d53) (w 0xdc2131c2630efd 0x1b6622183e502ba 0x272c47888cb116a 0x1b82371c9d9112e))))) (q (q (q (q (w 0xca437146e18dd6 0xec34a854b09e6 0xec405b87890732 0xbbc007866f05c6) (w 0x1a563c784710f0e 0x1a5437a86f10f25 0xec2337c66f0076 0x1a5605b800905f6)) (q (w 0x278a372c9090f2d 0xb8c1d8800505fe 0x15c2388a3f0676 0x19bc24688ed09e6) (w 0x2982337c03b001e 0x272c45a86eb865e 0x1bf608b8a2e8de3 0x27aa428c25b0471))) (q (q (w 0x241e13888a3818a 0x484493c32f0885 0xec405b8554927f 0x12f625e88749337) (w 0xa824dcc0b110fd 0x1c05a89c783ba 0x28be435863c93c7 0x23c42d6885d087d)) (q (w 0x217643589d90dce 0x13a251cc6c30a4d 0x23c449f4287850e 0x299e2b886ba94ab) (w 0xf82534c5db0c3d 0xa32466c58f119a 0xbbc1ef4a6b8226 0x29be06383e094db)))) (q (q (q (w 0x29ce3938a7189da 0x1e4a53ac3f90856 0x1bd61ac83870dea 0x1e4c53bc5151311) (w 0x11b61e2846c94f3 0xf1e2aa83c70ab1 0x154c37583cd141d 0x1b8c4e58399116a)) (q (w 0x29ee177832f08da 0x111422f89d10e8d 0x278c1d84a7d8f12 0x1e5c4ff872694ff) (w 0x1dfc06180c70316 0x28641f184a70b16 0x1cc48b830d061e 0x1bac1b8855b00de))) (q (q (w 0x22d443c86730aa6 0x272c43283990db6 0xb9419f86e310d6 0x123c3b2878d14f6) (w 0x11c43c382ef065e 0x19bc3c887890f1e 0x1e642e087968dd7 0x1e5a53dc5750ae6)) (q (w 0x154c1e18909132a 0x19bc24782e514f6 0x29e437c4a818dd6 0x29e617185810b92) (w 0x154c53c8a670f2d 0x2a0437a866f091e 0x23cc22146eb8dd6 0x1e0406a812107ca))))))) (q (q (q (q (q (q (w 0x2dc4dc89e30efe 0xb8c37583990762 0x1e2419782ef1502 0x1e443c784710f0e) (w 0x1a044e846eb8cde 0x48c0e648f390ca 0x26e628c85308247 0x2714533c9671395)) (q (w 0x175253cc7910f26 0x196c46d86090246 0xbc417481e50696 0x13ac21e8443007a) (w 0x1a041b6836b09ca 0x272c43288b512ce 0xcbc3b287850f1a 0x48e28b8a56807b))) (q (q (w 0x149a540c0490299 0xad42ef4a839096 0x2a1e17389e4950b 0x29e445b848306d6) (w 0x15cc5254a8990ca 0xbc417486449517 0x274435a89c4951b 0x116c23687470906)) (q (w 0x2a2235ac32f088a 0x1bac3c986b5141e 0x1e443c4832f05ca 0x23cc3a346b58cde) (w 0xdb2479c44508b6 0xdcc1c9866b8cd6 0x2a3e22989d09513 0x219445b8a890901)))) (q (q (q (w 0xcbc17286b511e6 0x1ad633787910f12 0x1394362c3990d89 0x2764478896f0886) (w 0x16ec52b809709fa 0x1ad43cc88c50aea 0x1e443c4832f05ca 0x169c22046b58cde)) (q (w 0x295c090828d0f32 0x139411984fd0f02 0x22fc478896f0efe 0x120c10f89d90c86) (w 0x154c2ab87270f2e 0xf0c211898f079a 0x1e1c3c4832f0d6a 0x19bc3c882e508e2))) (q (q (w 0x1ad64338a7c8c87 0x148c479c4831481 0x23bc4b786bd138a 0x120232ec4ff0cba) (w 0xdb403487050712 0x1bac35a8a0f0cba 0x1e4419784710c86 0x2c41d8465d8cde)) (q (w 0x120435a879094af 0x190c32e8793070e 0x238c0ee465d8cde 0x29f62ee86988d6b) (w 0x772548c9f106d9 0x175c2d54a93809e 0x1c9c0b587828baf 0xe642ab4a958856))))) (q (q (q (q (w 0x12dc0c584b2952f 0x28642c8825705ce 0x253e3bf894f01aa 0x155a54cc2e9122d) (w 0x8cc53f8a9b8afe 0x87c1cc8a9a94ff 0x484155828d0886 0x17844a78a7f0f02)) (q (w 0x225c45f88f10db6 0x16843cb89d910d6 0x1c9a53fc7830f0e 0x29fc2158a9d82d6) (w 0xfe4238832f0f06 0x190c17186eb0cba 0xdb232ec66f0f22 0xe243354a7f80d2))) (q (q (w 0x70c43a466b86e6 0x17fc28184e4953f 0xee451f865b0906 0x110c13984b7097e) (w 0x25c43b858b0882 0x1e3452d85bd0ab6 0xcfc37587650f0a 0x23c43cb832f08ba)) (q (w 0x21ac36d89d912de 0x190c32e879908e2 0x140e3c1866f0f22 0x120c4f28a091355) (w 0x253c28184fd09ca 0xb8c37583f90866 0x25bc3cb832f0f0e 0x178443586db13b2)))) (q (q (q (w 0x190c3c88471112e 0x117424087930cde 0x1e6443288b70cd6 0x19bc3c8832f0cba) (w 0x22dc3358a770c86 0x1e643c8832f10ca 0x140e33786430cba 0x54c1ac8a950901)) (q (w 0x1e64321845d0a06 0x13fc37445038cba 0x97a321c7910f26 0x13fc51c44ab8956) (w 0x140e28187888cbb 0x1e5c335c4211515 0x253e2e185c10f26 0x19bc091866b0dc9))) (q (q (w 0xb944a7879914f6 0x1e0a337c6eb0a06 0x29ee281894f8ba2 0x131c29885150d75) (w 0x24243cb8a7b0f26 0x140c33786f50dd6 0x19be1d388728a07 0x16a237ac9e10b59)) (q (w 0x13f4529490989fa 0x1b9c2a185a90906 0x10fc33e88bd1256 0x233606588cc8cfb) (w 0x11c43c383a10cf5 0x1e2422d8747088a 0x19ee281879505ca 0x14d253dc4710f0d)))))) (q (q (q (q (q (w 0x150421f4a8b89fa 0x151a37ec5ad0dfa 0x276442e8941043e 0x19f4090878110bb) (w 0x140c3ca855d0742 0x2a8628d8a52952b 0xb9c3544aa38922 0x120c24389e50d2e)) (q (w 0x21944a086730a86 0x1144551849d13b2 0x1e343cc855d152a 0xe8426e87970f0a) (w 0x26ca354c5030f2a 0xf4c0a74a958742 0x25c08a85bb0e8e 0x5943c140978222))) (q (q (w 0x100417483de9547 0xcac22b86870c92 0x23c433984431546 0x25c54a89d910ca) (w 0xed423a87850f1a 0xb9435485a10742 0x140c3ca87970cf6 0x1a1e27e84f28c93)) (q (w 0x2a82324c64914f5 0x2a8e2a186a98906 0xb9c552c9e50f1d 0xcbc01e86e3090a) (w 0x11c41b987870742 0x19ec17283b50902 0x140c24987910f2a 0x4543a346498c92)))) (q (q (q (w 0x2aa600f8008954f 0xf82449c21f1125 0xfe45384aab8ce6 0xe84211872714e3) (w 0x1e54172840f0f0e 0x2332324c6490a06 0xba443948cd84e2 0x1aaa557c2f1155b)) (q (w 0x177435646ab8cb6 0x12041c989f89563 0x162a324c6490cf6 0x29c2479c54311e6) (w 0x140c3ca87870742 0x192420784230e4e 0x143c529440f85ca 0x27e653e84868c93))) (q (q (w 0xf7c27289670ce1 0xe8419782ef090a 0xb9c1778aa494e3 0x103e207878894fb) (w 0x2a2643288b71511 0x21d2552c48314f9 0xf92559c5090a0e 0x10fc327815705d2)) (q (w 0x7a428385a30bbe 0x166425b85290a46 0x1a04551855b0aca 0x219435e88cb1256) (w 0x1e343c9886b112e 0x16841d087650f0a 0x2ade088814e956b 0x2ad41c9816f0e09))))) (q (q (q (q (w 0x12041b983b50f06 0x1e5423887870f12 0x103c210867b0a06 0x13f44e64ab585ca) (w 0x16642db8793096e 0x2ad43cc857712c6 0x108433d848106e6 0x148a55ac2e5081e)) (q (w 0x12dc3cc8ab989fe 0x1e3c22184ad012e 0x1af4340879305ce 0x219454486e3090a) (w 0x124c197803d10d6 0x1e241d08ab50f22 0x120423883730f0e 0x19ec1da85030f2a))) (q (q (w 0xf6172840f0842 0x15dc04bc5170b6d 0x19ee2638a3e881f 0x1bf622981170df9) (w 0x19e2544c2ef0945 0x1d1c3cc81150aba 0xf4222845f118a 0x19e628187950742)) (q (w 0x2ad608a8453087d 0x29762ad855d14b9 0x22dc2a18aa506dd 0x297444b88651256) (w 0xe241ac870500d2 0xe8433c848106e6 0x1e5c01e84710f0e 0x19e63c485030f2a)))) (q (q (q (w 0x44452ec21f0539 0x54405380be954b 0x217c4794abb82aa 0x28ae51588971256) (w 0x144429884b71129 0x23cc3c748958aba 0x1b8c495885f05de 0x22543c8832f112e)) (q (w 0x11fc3c383a11456 0x15741fc803d08e2 0x22563cb85030f2a 0xf7a479c32f1369) (w 0x124c44b88cb14fa 0x26d601e85030a26 0x26d2515c57b0b6d 0x1e5423887870742))) (q (q (w 0x140c1718a2b0a06 0x22543cc803d08ba 0x19e633c83f90f12 0x2256529835109e5) (w 0x16f21d5c6670755 0x1912209c4450826 0xdf4438466780e6 0x1306260858a90e3)) (q (w 0x26d6231846505c9 0xe644794a7d8b7a 0x2afe0ac836c957b 0x10f2560c3990879) (w 0xe64561c4f30652 0x268a562c00f091a 0x110a4d1ca2b0796 0x13fc2d449c19382))))))))) (q (q (q (q (q (q (q (q (w 0xbdc26484ac958f 0x2b2e17b84ac9593 0x14ca566c2df14a5 0x2b12567c535063a) (w 0x1be2562c48d159a 0x341b84acd891a 0x13ca568c2f107c6 0x9142b64ad3891a)) (q (w 0xeb42a942458b22 0x9142c54ad58aea 0x2b5e0ce8264848b 0x2b661a3834306d5) (w 0xdac01f800d0bb9 0x12dc1224adb86de 0x12242fe84ad0da2 0xcda368c4830f1e))) (q (q (w 0xcde1b7836b007e 0x139256ec355011d 0x1ae256fc34b0686 0x177c35646478c8e) (w 0x1ae6026808e8d5b 0x3e56682e1001d 0x146a570c0310379 0xee569803b05be)) (q (w 0x2b8e25a8317095d 0x294a572c06f0c89 0x2b9e2468ad306a2 0x229a574c23b0541) (w 0x952575c31b0642 0x4ac14f4aed843e 0x29ca578c1d915df 0xf92539c3f90852)))) (q (q (q (w 0x8ac43982ef01a6 0x150c2a38443090e 0x2764465892b11e2 0x113c32d8697112e) (w 0xc14090867d08a2 0x1e143c6867905be 0x1e642ae84dd0eca 0x1e2c3c387890742)) (q (w 0x8ae3ca879713da 0x23c43c483a1127d 0x1e1c115879113b2 0x14da115c7810f2a) (w 0x12342648ae30352 0xfe42148a468cfb 0x27b4240878a948f 0xcc450e891695e7))) (q (q (w 0x2876220843f0656 0x23c45238af3088a 0x225c4ec88891196 0x19f43c782ef0b7e) (w 0x1e1c3b2878d0242 0x26743c483050f02 0x1e2c115850305c2 0xe6437c4af393da)) (q (w 0x484247844315eb 0x276447889b90992 0x26745798791065e 0x140c17082df0f02) (w 0x1e244f6878b0456 0x3c1948ac095e7 0xcac3534ac18076 0x1be41cc83df087a))))) (q (q (q (q (w 0xbbc241848b0d2e 0x1374560878f1426 0x1e1c3cb87850f1a 0x8ac28182e10a76) (w 0x232c3c489ed0f16 0x2bcc4ec88f1112e 0x13fc14384408d4f 0x1a9c3c88643065e)) (q (w 0x23c43c487810f32 0x2bcc3c989d912de 0xcec00383b0850f 0x122c509803b001e) (w 0x14ec3c3879709ba 0x1a5c57982e105be 0x1e143c6844f0cb6 0x1e243cc828708a2))) (q (q (w 0x1e2c1158503060a 0x70c2ff400f93da 0xcbc27f88a509d2 0x1e5c3b2800f0f22) (w 0x276446b896f0f02 0x113c32d8af30f26 0xa1c22887850f1a 0x140c18287890f32)) (q (w 0x3e4f6878b0456 0x217201dc48315e9 0x34c43941c3888a 0x29cc0e184808457) (w 0x1e241d08679071a 0x1e643cb87950aba 0x27b43c5800f0f0e 0xe641198a9a8387)))) (q (q (q (w 0x1e1c50c83df0efe 0x10f408d822a850f 0x14c2115c43f07ca 0x128c25b85831212) (w 0x8ac1cc86f90906 0x1204222828707f6 0x261c47888d7148e 0xbbc44b89d91196)) (q (w 0x1e5c3b2878d0f1e 0xb8400787870f32 0x70c281838d060a 0xa1e4f6878b0f12) (w 0xa1c264867d1371 0x70c28182df071a 0x278a0e1c9ed0f16 0x197c4d84287816e))) (q (q (w 0x2a0a321c3f90852 0x19f627f865f871e 0x1e3a353c4ff0f21 0x1b7c35348a58dbe) (w 0x1a2c425878f0a4e 0xdcc1c7831d0626 0x159c559468b8a06 0x16bc2d686a78ad2)) (q (w 0x23cc01d89c49213 0xee4ec896f065e 0x1e4456086a91425 0xdcc33e403b8076) (w 0x190c55184810f22 0x1e4c3cc855d0742 0x272c49288971256 0x2a72321c78305be)))))) (q (q (q (q (q (w 0x1e5434584810852 0x1e1c3cc87970c86 0x70c3c989cb124a 0x27b43c587890cf2) (w 0xe8442e46438f06 0xec3ca467d8aba 0x1e5c32184450cfa 0x23c400787870f32)) (q (w 0x1e240e1879313b2 0x1e2c33c82e105be 0x22943c8400f93da 0xdb41b7832f05de) (w 0xc74189870500d2 0x148a01dc373071e 0x3a0e1c3770a0e 0x3e4f6878b08e2))) (q (q (w 0x190e16f84c91371 0x124233ec55b10ed 0x143c4538a530992 0x1e3c19084ac8d17) (w 0x111417382ef0902 0x124c19788f30dc6 0xb7c1c6868b0f22 0x1e1c1d0800f0cf2)) (q (w 0x27b43c5878908e2 0xdcc32f468b8f2a 0x10a451b83e08cbf 0x13f432f46a987f2) (w 0x197e1708a2b0902 0x11142308aa7087d 0x1a0449286a90cbe 0x1e4c43289cb0ce6)))) (q (q (q (w 0xe8400786790d16 0x1e2c3c484710f0e 0x64a32fc79513da 0x1a6413880c90c0a) (w 0x122c2c884a707c6 0x1e3c50984b905de 0x14ec3cb84dd0dbe 0x217c4c388cb0cbe)) (q (w 0x97a064c793112e 0xbc450a42718466 0x21cc27984b70f1e 0xca428788a7158a) (w 0x11043c8839b0746 0x1d1c08a89d1087e 0x1d943c6844508c2 0x1e242388787060a))) (q (q (w 0x1392302c503071a 0xbbc27e832f0da2 0x291c29887910736 0xc541908aeb0d52) (w 0x25bc302848107f2 0x232c4c3885f11e2 0x16843cb889713b2 0x1e2423887870a76)) (q (w 0x1e2c32f8503071a 0x140a302c00f13da 0x1bc0af403b8076 0x13942808917023e) (w 0x32436888730f22 0xe8c1ee82ef05e2 0x1aa452387270736 0xfe421483150642))))) (q (q (q (q (w 0x16843cb87650f1a 0x140c182853b001e 0x232c3c487870cbe 0x27644b7889710be) (w 0x18143c988650bca 0x3264f6878b08e2 0x11843a381151439 0xec0648481088a)) (q (w 0x219447888b50bca 0x1d943c689d91396 0x197c2818305001e 0x1e2c3c484710f0e) (w 0x294060400f93da 0x146a052c10d021e 0x73a064c4f306ba 0x8f413346058c0e))) (q (q (w 0x19e60d885328cbf 0x1a2e1d280cf07c9 0x104620d841105c9 0x28fa354c4cd1595) (w 0xb92368c4ad062a 0x199a212c42d084a 0xf3c4c8442d80de 0x1c162638a4b0ccf)) (q (w 0x1d1e1e58357109d 0x1e5e17084d31321 0x2642427c5110a61 0x176c301485d899a) (w 0x2cc11d41938326 0x2642301c29b053e 0x150a4dcc2e1063a 0x25e24f1c8971256)))) (q (q (q (w 0x12b24f6c2ef090a 0x46c4394a13896e 0x28761948686942b 0x238251bc23104cd) (w 0x291e2ad85430906 0x167a539c2790b3d 0x13542998a838362 0xc40864a9b8a1e)) (q (w 0x2a8e2228480953b 0x124443286811586 0x14441c38991098e 0x27bc3cb803d05c6) (w 0x1e243ca83a1001e 0xb84171803c954f 0xf9404d8ada9583 0x1a5c34c865b05d2))) (q (q (w 0x94419881929587 0x129c1b5809b0026 0x2b0c24382ef07ca 0x148c2d185430a8e) (w 0x1e34222844f141e 0x70c1d087650f0a 0xd741ac84808137 0xdec1b2822a8327)) (q (w 0xe8421e87650f1a 0xf94006836e8457 0x176455985d505d2 0x8ac2948523041a) (w 0x158c2b2809f0f06 0x13cc24185430a92 0x10c3b287850f1a 0xe8421e8329087e))))))) (q (q (q (q (q (q (w 0x1a0442e803d0326 0x225c4c3892b0136 0x1af443288b70ce6 0x2b044c884b710d6) (w 0x3c3cc8aa70f26 0x1e543c484dd13de 0x8ae1bd88728327 0x1a1c2d485230ac6)) (q (w 0xf9425380990026 0x64c3c7849105de 0x26c21f843d0652 0x19cc34089871256) (w 0x225c35e86e7116e 0x1e4c25b886b10ca 0x1d943c68aa71322 0x27bc560800f09ba))) (q (q (w 0x1e243ca83a10f32 0x16da009c9ef14f6 0xf44628513148e 0x26e2418a52807b) (w 0xf42668a470b31 0x3c4f788971256 0x1e243ca83a10026 0x1c9c065877e8027)) (q (w 0x87c1288262807b 0x30c2ad85950a8e 0x129c1d089950316 0x9f401e4193896e) (w 0xf940c9859f04f2 0x225c33989871256 0x4c3c782ef10ca 0x3c3ca87890742)))) (q (q (q (w 0xf64ce88a68027 0x4e4f7801314f5 0xdf427f853d1475 0x23cc197879314f2) (w 0x1e443ca87890896 0x10428286448327 0x13ac27282f305d6 0x131c3c784850946)) (q (w 0x261c4b789d50326 0x27641cf83a70d02 0x1e344798865112e 0x1e5400787650f0a) (w 0x1e242258791065e 0x19e43c94193896e 0x156c2d484fd09fe 0x21ac37385990b3e))) (q (q (w 0x1e242258791001e 0x4c3c587990326 0x98e267800e8327 0x27040e583a70bb9) (w 0x111c209864f0f02 0x1d943c2878d0892 0x111e27284fd09d6 0x176c30481210399)) (q (w 0x23cc22083a70082 0xbcc17581e5088e 0x121425184eb09ca 0x24ac4b782630f1e) (w 0x225c4ec8681130e 0x1e543b2878510ca 0x1e240098791065e 0x98e25b81930f16))))) (q (q (q (q (w 0x8a43bf827b1421 0x16642cf855b0a8a 0x139427e84130f02 0x25bc470878f090a) (w 0x1e5444b89d91256 0x4c3c8832f0926 0x3c0c9878b0f12 0x124c470419384c6)) (q (w 0x1e021d3c00f0026 0x151410f82890542 0x4440df85990ab6 0x24ac4b7844109d6) (w 0x219444b89d90d02 0x64c1d3878f090a 0xcbc3ca800f04c6 0x64e3c480130f22))) (q (q (w 0x16a2131c445141d 0x148c13188f30a7a 0x21ac53c86bd0dce 0x64c3c4832f0f2a) (w 0x4c3c8879309fe 0x3c4c884b7098e 0xa263cc81931582 0x2642209c2ef14f5)) (q (w 0x261c20984a3096e 0xa243c78485112e 0x3c00987910f2a 0x1432144c1931582) (w 0x147c0f286610c8e 0x1394275830f0692 0x261c4b7836b0946 0x219444b89d9116e)))) (q (q (q (w 0xe9c3c784850826 0xcbc0c982890b42 0x16043c680130f22 0x4e3ca8789001e) (w 0x27620c9c39f0cdd 0x944d541e59282 0xd261d08a6c8513 0x29d21cfc99d109d)) (q (w 0x27bc20b87870742 0x1e243ca8013001e 0xd2627683488027 0x2ae21d3c2330539) (w 0xbbc452441386fa 0x6c429b444785ce 0xb9428a81528893 0x14364cd855289db))) (q (q (w 0x1e1c17784a30906 0x2b0444b898708e2 0x14f6266878f096e 0x3c00989ef0a06) (w 0x120c52987908c8f 0x16a425184fd09fe 0x21ac44b86e7130e 0xb7c238878705de)) (q (w 0x13343c784b70f32 0x3c00989ef0a06 0x1aa2323c6470ab6 0x57421f4661891a) (w 0xcc4039891707ca 0x1e1c223836b06de 0x141c27f879113ea 0x22dc33986810b52)))))) (q (q (q (q (q (w 0x1e2443588650dce 0x1e6418287650f1a 0x109c32385990ab6 0x3c00989ef0a06) (w 0x1e3c04d84a282bb 0x147c3c88447158a 0x261c2d484fd09fe 0x219444b86e70d02)) (q (w 0x1e24238878710d6 0x16642ad879905be 0x27bc28184270c8e 0x26e0ae800f0026) (w 0x134c0aec4490b3d 0x2b0404d8793133a 0x27bc0098503084e 0xec240409b801e))) (q (q (w 0x219445b84710f0e 0x109c04d84450f12 0x3c00989ef0a06 0x15c429e85988077) (w 0x27bc28184270076 0x1bf2007c00f0026 0x144417240138562 0x26e2bb89948077)) (q (w 0x57a207c40f05c9 0x144c51544478242 0x8342ef451f85ca 0x196c36a856a8a7b) (w 0x19be2ad850c8c8f 0x19e612383bf0c8d 0x1a1e1d685730aa5 0x19e62d786790b51)))) (q (q (q (w 0x10ba354c4490b35 0xa82217c2df05c6 0x430246fd846e 0x1b5632d86d48c0b) (w 0x1c9e17185151455 0x133c3b2c27d0b3d 0x1e0617185168eff 0xf7a3c2c3a107c1)) (q (w 0x12e4294478d8742 0x217644f829c909f 0x229643586e71211 0xa3a363c86b0d8d) (w 0x231428f46358c6a 0x266e10f825e8a3f 0x3a4e0ca21001d 0x253c00746bb8d76))) (q (q (w 0x27d628985b693df 0x145429885930b6d 0x1e4c4e08799141f 0x11fc23d898f129e) (w 0x3c372800f13ee 0x19cc34086d88f33 0x121425186a3116e 0x2a6c1d08791065e)) (q (w 0x1e3c37582ef0f2a 0x1e1c25b84c709a6 0x174c3c5878908e2 0x27bc3c986bb0f06) (w 0x1122351c00f0f32 0x16642cf8577133a 0x174c3c586a30db3 0x27bc3c986bb0f06))))) (q (q (q (q (w 0x3c3728799001e 0x1a8e1e6857c801f 0xd5403146bb8b36 0x1bae46c858c8dcb) (w 0x1e2601180b10011 0x1ec23c5c1bf03e5 0x754150478f84ea 0x1e4e24684fa8f23)) (q (w 0x2aca3ccca2f0c75 0x8142ec494f897e 0x46c08f85da9383 0x27de0b9879c93df) (w 0x284622f845b05c9 0x284a510c2050bfd 0xf0c2a94a138906 0x1e40ff4a3b879a))) (q (q (w 0x29d60ea829e948f 0x80253cc48d1475 0xe7c4c74a7b83be 0x6642574aa78842) (w 0xf0e1e18a569573 0x13ec27a83530675 0x91636a824494af 0x55236ac2370539)) (q (w 0x2b4a560c151014e 0xc841724ac38a36 0x2b162468a790da2 0x2712565c5830b51) (w 0x6640fd46c58d8a 0xa7c059829a95b7 0x2bd6031814c95e7 0x9b446c841f0e69)))) (q (q (q (w 0x2be6151828e95ef 0x2652333c6670b31 0x1a742a14afb8afa 0x2bf630b81f28d3b) (w 0x2257fc9c5103d 0x8e42ac4b01815e 0x2c160d182649607 0x1e924a4c949051d)) (q (w 0x25841464af795ee 0x1ac635884e892c3 0x1c2257ccaf90b79 0x8a42a34b078416) (w 0x156c2eb85249613 0x175e2cf859d096e 0x7c2585c22904a5 0x4c4129460d8c1a))) (q (q (w 0x16d42be4b0d8c7a 0x7c01084b48b6b 0x21be202886e961f 0x16aa4cdc18b1335) (w 0x63c40a46dd8dba 0x884156828a9623 0x2c5613687ce9627 0x277201dc9230075)) (q (w 0x292427c4b178ae2 0x144c2db85b906a2 0x13e4208850c89f3 0x15c42aa8553016e) (w 0x13e62b889951476 0xd4e27a835309f5 0xdba524c3e70a19 0xbf40144b1985de)))))))) (q (q (q (q (q (q (q (w 0x2c761c085289637 0x1e9258fc61303ed 0x3541f04b119622 0x1f440b8870a9643) (w 0x2c9604a8b23913a 0x1d0a593c07506d9 0x5ec3ce4b2982da 0x5ec3ea4b2b8e52)) (q (w 0x154a596c8150e72 0x29264ca8a3b1492 0xdb2597c5d11085 0xbbc1b84b3186fa) (w 0x173c4fd4b33905e 0xd4c28d84f493f7 0x25ce4b985be966b 0x1345544b378556))) (q (q (w 0x2bcc554c1fd03f6 0xf3c2bd4b39853e 0x163259dc5bd0b72 0x36c13346dd8dba) (w 0xf1c2bf4b3d8342 0xcbc3e74b3f8aaa 0x2d0e57182fe9683 0x2d163ea82ef0f99)) (q (w 0x7ea5a3c48d095d 0x12d25a4c1b10356 0xf141d84b4b85ce 0x2d3e4ce8536969b) (w 0xdaa5a8c50f0a65 0xcbc1b64b53865e 0x2d5e173837096ab 0x16e25acc1a104cd)))) (q (q (q (w 0xd6c0324b5b8ae2 0x245a5aec08d0126 0x145a5afc3310656 0x75452b4b6186ba) (w 0x2a5e2ad8a9696c7 0x11ba365c3210d95 0x16ea5b2c2df05c2 0x24ca5b0c5b916c2)) (q (w 0xec25b3c1fb03aa 0x1dc0044b6988e2 0x65c03c81f896d7 0x2c3416841f9842a) (w 0xe241c782e4961b 0x7401181fe96db 0x97c5b8cb0116df 0x23142344b7384ca))) (q (q (w 0x11a61e789b506ae 0x77a5bac2e30729 0x2d245bbc1ff009e 0x14925bcc1b10356) (w 0x2df61048b7b8972 0x2dfe170899d0c85 0x11a62dc84690b79 0x2a422dcc4c70a65)) (q (w 0xcbc2204b81865e 0x2e161c882e49707 0x273234ec69d0945 0x139a4e6c5c309fe) (w 0xc5436f4b87838e 0x133c2574b898642 0x12bc0da81fe9717 0xbfc00283b0971b))))) (q (q (q (q (w 0x22e645c81f4971f 0xb92466c4051199 0x21225c8c5110992 0x23fe47f881f0b96) (w 0x230e4d488c30fa1 0x21ee242887b1395 0x26a63e384050e55 0x2e4e3d884050e51)) (q (w 0x2e5617082e3072d 0x16aa5cbc32f1079 0x13c0fd45e98bd2 0x97c057823c9733) (w 0x3740864b9b84ca 0x2e640ff4b9d805e 0x11c1b080629733 0x2e7e0a781550b7a))) (q (q (w 0x24cc2cd83cd0075 0x6bc0ff403b8b3e 0x13544994ba1836a 0x2e960cc848e9747) (w 0xa7414f81d31601 0xf0e1f583c2974f 0x1b921f5c3cf0b69 0x170c4c245b58096)) (q (w 0x18de2e086368dcb 0x2d624c0c5c31301 0x17245be498581c6 0xeae16b83aa96b3) (w 0x104a323c49b0c8d 0x172444044138b9e 0x26c62e089b09103 0x2aca438c5cf10e1)))) (q (q (q (w 0x125c4a74ab38932 0x1a9e24c86a6929f 0x175a25ec4970979 0xc03f45d78b86) (w 0x14075407d80fa 0x170c0e1407f81d2 0x3ae2e38b3681d3 0xbbc1bf806b06dd)) (q (w 0x1b7c2468a3c80d7 0x28f65bb81fa8387 0x122a59bc2ef094d 0xd3c19d4b7d8d32) (w 0x2eae17788349753 0x2aa25d6c0b50ab1 0x12e44244baf80a6 0x15c0ed4bb1906a))) (q (q (w 0x130a5d9c4f509e6 0x12e441d44c38d5a 0x2d0c25a46ad905a 0x1ff42ae88009687) (w 0x2ede19784ea976b 0x1925dcc0ad0259 0x37c1304bbb86c2 0x2efe2778532977b)) (q (w 0x123a5e0c233167d 0x8cc1388b3f033a 0x2f161d085429787 0x2632360c6c10b19) (w 0x6a4138498d88be 0x2f261c0871c978f 0x18e2280c5010c89 0x15743d846398312)))))) (q (q (q (q (q (w 0x31c3c24bcb8f5e 0x2e4e5c987a0979b 0x2ce25e7c4b90b19 0x6742484bd183aa) (w 0x2f5633983e497a7 0x8cc138802304c1 0x2cec3c0857a97af 0xbec259478196c2)) (q (w 0x741324b3b891e 0xc6c2cf4b61803e 0x10ac0734bd9863a 0x2f76119857c97b7) (w 0xa825efc1a10401 0x2f861188261015a 0x9825f1c95b1115 0x68c12f4be581c2))) (q (q (w 0x2fa60ce8b4297cf 0x2fae2e089e10c6d 0x2a5e21f8a970b59 0x219443586810dce) (w 0x2a2e54585aa97db 0x2acc4a784010b15 0x8a412a4bef8b82 0x8a42f4854497e3)) (q (w 0x22922f4c5c70556 0x23241684bf38b82 0xa1e14385569193 0x9925fac1e50a8d) (w 0x2fe613b8bf7832a 0x226a089c1130ea5 0x166a358c1c70d62 0x1aac2624bfb8ae2)))) (q (q (q (w 0x2ff624288068d57 0x44a5ffc32f1005 0x6fc0fd41138242 0x3143984c018316) (w 0x11c0314c0381aa 0x7f2602c155029e 0x301e001801f03be 0x300c39480c70f41)) (q (w 0x63c06287389807 0x302e5aa87aa9813 0x30360b4816d0e25 0x272a607c2291089) (w 0x1d41b84c118b86 0x95a60ac2ef1827 0x6a41004c1781aa 0x183630682d09833))) (q (q (w 0x73a60dc16b0fa1 0x3076145828d0082 0x2260fc3610a35 0x111a610c0d901ba) (w 0x5ac39a444780ea 0x1b603685da9847 0x20b2584c3a11611 0xdbc1b682ef065e)) (q (w 0x25fc42587d8984b 0x1e662e387989097 0x25fe2e885cd1081 0x10643a8845f1391) (w 0x2440d9808e984f 0x30ae0b587389853 0x1102616c2330aad 0x65c0ff46358c6a))))) (q (q (q (q (w 0x30c62e387cc985f 0x1fca619c32f0fe1 0xacc5424c3582e6 0x69c06d8264950b) (w 0x30e629d8b9a986f 0x22565cacb08f1 0x16142d54c3b8252 0x169429245858a4a)) (q (w 0x2b8c1724c3d8b1a 0x226644c84a4987f 0x148a620c1210fe1 0x1a9c484864f068e) (w 0x15a42b383090a7a 0x217c4ed858d0b22 0x225c492887911ae 0x12e41558c1113b2))) (q (q (w 0x31160eb81fc9887 0x2d0a48ec0771239 0x6840ff4b0f961e 0x291652287f0988f) (w 0x291208ec11d0ba9 0x6fc3e682ab0b8e 0x312e263859a9893 0x1672624cc490f6d)) (q (w 0x309c0844c4d8856 0x2e2a627c135029a 0x31462468b8b8332 0x18ea629c3930a69) (w 0xc4c32085370406 0x2e442d586df0dde 0x15541e3855b05ca 0x23b424684fd0a22)))) (q (q (q (w 0x12925c8c2ab0b8e 0x884228844f097a 0x7ec3148bed0316 0x21e410181e10242) (w 0x272c3cc8a450fe2 0x1db43f085550906 0xaac5c887f70ffe 0x12dc4984a458b8e)) (q (w 0x80c498c58d0b56 0x21ac3cc86db0dce 0xaac2e38a450ab6 0x310c3cc4a458ffe) (w 0x120c24687f70b8e 0x234c52287fb166a 0x1db43fa87e10ffe 0x29163e685a10f42))) (q (q (w 0x5ac398842b1329 0x2a2a5c8c1730fe6 0x21ac3cc86e70406 0x2e442ad8573133a) (w 0xaac2e381730fe6 0x310e2158c349517 0x310c62ac4d50b3d 0x2a2c134826d0e62)) (q (w 0x2db421584809517 0x16b43878731088a 0x1e64373820f02d6 0x2e442ad857310d6) (w 0xaac2e381730fe6 0x92c60e4b918ff6 0x17e42418607094a 0x16ac27e850909ea))))))) (q (q (q (q (q (q (w 0x272c37385e710f2 0xaac2e3886b0b7e 0x167c2ad84b704d6 0x9b43988c430b3a) (w 0x2a2c3fd8b9104d2 0x7ac3b687f50fee 0x156c5004a8b8ff2 0x23b424684fd1492)) (q (w 0x171c3d08a451516 0x29163fc87cd0556 0x1284377862b1615 0x2ed436e85ab0bd2) (w 0x171c2d087ff11a6 0x1e843fe87cd0556 0x17a62e3886a8943 0x1b9c2d5855b1329))) (q (q (w 0x5cc3f9898f0bd2 0x128427e82ab0b8e 0x12441a984f509fa 0x27aa250c7cd0fee) (w 0x171c2f4c62902ae 0x1ff411487cd0556 0x24b460e46dd8f42 0x17e424186070a8a)) (q (w 0x16ac27e850909ea 0x23f42ad886b0dce 0x30d4215859f0b3a 0x234c135826d0e62) (w 0x128424e86dd04d2 0xaac2e3876d0fea 0x1ff411487f90f9a 0x12860f58a450f42)))) (q (q (q (w 0x24fa2fcc3f91545 0x23c42ac87f10732 0x137424785c713b2 0xc1c1d546078f9a) (w 0xdc41b680cd0dbb 0x114422782570886 0x19c090832f14a2 0x7ec0fe87f10316)) (q (w 0x18ac45a88f10406 0x16fc4e589d90f32 0x1e8429d85c70fea 0x122461989c48ddf) (w 0x14f437386990d5e 0x23f427f85d70b56 0x10ac2ce859f0ab6 0x9ac1368731186a))) (q (q (w 0x1274377826911a6 0x1db43fa853b0c0e 0x1f3415585c70f42 0x310431444a18942) (w 0x8a415585c70baf 0x12843d087cd0ffa 0x18a2250c7b71892 0x83c58e46078242)) (q (w 0x291602980088ddf 0x2a2e2ac83c70761 0x2b40fe8b6f1489 0x16bc2708440948b) (w 0x235c4788a9689c3 0x2a8e5bb8ada952f 0x1cc25bbc18b03f5 0x3442ea4b9182d6))))) (q (q (q (q (w 0x128410f85d6976b 0x1edc3e682ab0b8e 0x30762658b508943 0x43408780bb01d9) (w 0x248c01b8c071867 0x143c1728a3d16f2 0x16ec2de85750a2a 0x2162621c4a11002)) (q (w 0x123457148598972 0x2164624c7f70332 0x43262bc51305ca 0x301c0d68151119e) (w 0x2de451e8361085e 0x1ffc2ba8c570a2e 0x1fec2de855b0ae2 0x10be25088010b76))) (q (q (w 0x120425c83730d81 0x144c17289c91892 0x28d443b46c189fa 0x10bc360851706b2) (w 0x156c2b887ff0aea 0x20042dd87fb0b7a 0x16ec2b888d30942 0x1fec2e884a11002)) (q (w 0x72c147442f8f9a 0x15be1dd856e8d83 0x145426a84250b3d 0xe4c24048cf84fa) (w 0x14544c78994980f 0x31263ff857102a6 0x181262bc4d3169d 0x1b72302c32f0662)))) (q (q (q (w 0xdb41b883b9068e 0x7843028a510886 0x22dc34085e7051e 0x3440ad88650b7e) (w 0xee611382290242 0x19c0fe81bf0c5d 0x18f416883b902be 0x1db43fa87e110d6)) (q (w 0x8543f8812103d6 0xee60b7870f0f42 0x181613488df11a5 0xee643285e50771) (w 0x17342e88c490ff5 0x8a43fe86050772 0x5ac39887a10f6e 0x20040b2875108c2))) (q (q (w 0x1f340b987f30942 0xee42f487a08773 0x2db424043b98f6e 0x237e21585770dbb) (w 0x312613488d3189a 0x1ffc3fd842b180d 0x10ba603c5cd0ba2 0xee415182151886)) (q (w 0x1d442308c49180e 0x1cc40b7870f02ca 0x1f340b987f302d6 0x1c3a1dcc4a11002) (w 0x2c2a217c16f042a 0x2dde31581bf16ee 0x8a421785bf1452 0x312460383b90ffa)))))) (q (w 0x1d4423087f10242 0x5943f987310e1e 0x1edc0b9816b02de 0x1f3425088010f42) (w 0x10be2b885ba8773 0x250c2290c51 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(7,1425454),(9,7708172398800220013494626989596701),(29,76171514199768163258138800),(30,9335137998015416770772),(53,12322888965331752443921),(54,122406174417886808991981574),(62,11678122127),(63,117659959230615),(75,9335151511563212128460),(77,139104932790485),(82,7969948304129068834952),(100,9298240006267967611082),(116,1657393389933232205),(117,562985691509047338),(137,10469466139),(142,117570471193471488425607174),(145,76473561182725834091962572),(151,12483526811),(152,3383607),(169,1139547611231781084),(174,1121528813937426640),(196,1805998429646979106),(201,284756435538809090376894529542),(225,8966176093294126874824),(230,10994520702001000833034),(231,10994736874783114616842),(232,10994736881380184383498),(242,3039360),(252,96218677125255),(277,2292159900726657648031019934302214),(278,11289668611578937106450),(279,11289920815357093109778),(290,4192714342501109059612010883309064809450373186),(305,123709554401361),(312,1094477526137757862),(323,73753441168057331587858579),(324,119311374540951),(353,129206173646947),(366,14794739153262386675778),(378,12027736550504451858438),(411,100957481266341228285886534),(420,4722884453457749278807),(422,129661279064764051601571852),(425,129207784546474),(463,8892389116998885998797),(467,1094478076094898330),(468,12470404365078758055954),(469,282280555275775397087943393298),(476,963872587053916246),(481,14564352151),(483,133605831123122),(501,134706416558269),(519,76473745650166570851860680),(520,136903762043084),(521,13577366650333239771233),(526,119311441690777),(530,136903761952921),(534,247613398103517356855681761295),(535,1139547611231649980),(547,1288079525166833686),(548,132506722107577),(564,1139540462124204220),(565,138553499295900),(566,133605831188693),(579,194620672491619),(580,194621209362531),(581,194621209395299),(592,4722884429816101527578),(597,8597223194669492920498),(606,2454431560583041301546289728946210),(608,7627077366491404415415201427030088),(609,297137347494842340577020051490),(610,1621361844068098120),(624,63145347830456800377835441619514777626),(630,76473745663681218024734920),(636,9335174031210683580598),(640,153825742750172195952898288657786420150278),(641,1094498417932353582),(645,2515288693821595292415957181939756),(646,1099011914909532372),(655,76473708765686172778922184),(662,130307833077937),(670,123616834470152191827386402),(693,13724918087124272185396),(694,13724936101522781667380),(695,13724936103172250427444),(706,63145794043468081231188187460934246448),(730,13624279181),(732,1121528814205984944),(735,3539072),(746,14351864145614343323654),(747,7895782971583018524722),(748,1747451634491162658),(749,14942159955973048975366),(750,15089733908562725388294),(751,1842027226665943074),(752,3449143),(753,3023169),(754,3514655),(755,3547451),(756,4722636731286639009842),(759,2547999),(760,2482463),(761,69521204589670402100478086),(762,576529479565672540),(763,3350817),(764,123709017530457),(765,14499591248083033849922),(766,3187043),(767,1819509228529090594),(768,846779546028261515),(769,1089974476467519658),(770,626471110423942711376702259257),(771,576510784109502514),(773,3350827),(774,316932297315487604913977245734),(777,2482304),(779,3547439),(784,1414228693312036890),(785,1400652473420890154),(786,1400645875545751590),(788,576493741612089370),(789,3547447),(790,3383611),(791,576493741612023834),(793,32644945066126123295170586),(794,27808651491857247890653210),(795,14020088512500852293692),(796,1427696060947857442),(797,11806479192865622130736),(799,139102985822269),(800,3547457),(801,9298244509318174605513),(802,2028448957264014187361744988487686),(803,297140974714950986839901093940),(804,1139543212648317132),(805,3285347),(806,1085497266327126161),(807,15052993570294320398402),(808,3318087),(810,3318091),(812,3285353),(813,14942313105852063088706),(814,4722929494952654798896),(815,8929061901822569136274),(816,9187573052624927908041),(819,9298280542513307295960),(821,9187573055923462873301),(823,1094498968628002933),(825,3514711),(828,4237315833064303522959802078134545244209348674),(829,9187564043226314358984),(830,1103452285570842680),(832,3514715),(835,1121529913046393045),(837,1540294300318351379),(839,66498742205441671552974988),(840,1090000867430719627),(841,1544791853705740358),(842,8523350641186648252554),(845,3023207),(846,35063091988392191936053318),(847,116560246309013),(848,136355885326525),(849,138554908754137),(851,309521584144435491191459954722),(852,1121530463808979152),(853,297139463225707137219013705794),(854,9150639029324163661929),(855,3383659),(856,32644945066125572801159182),(857,35063092006408789468790858),(858,8633923006042299809963),(860,7674543672329405292680),(861,9298280542513307263160),(863,13651153631026661179442),(864,11585037196439035527179),(865,3022976),(866,896342341883292443312474710090),(867,4722911480553876947000),(868,1053908840372183095),(869,977391632407462054),(872,1044962122311344342),(874,1094478076094660755),(876,9335174030110970618072),(878,1013430876934668433),(879,1094503917638443206),(880,299616552525258930575983132742),(881,4722776358269995270214),(882,13577366650333239574576),(884,576529479028670524),(885,7626800096939074717809861051875424),(887,13577380161131920236561),(888,4722848424660730306640),(889,101167352135815),(890,576529479565541436),(891,13872496542762679066649),(892,9298276039463033012434),(893,576509136654090262),(894,1094477525197996179),(898,76171514204273961841959128),(915,9335169527061703000269),(931,14832836817),(946,136904768684185),(959,136904701575321),(960,9335169527061636006076),(962,12618090910408166268950),(964,116009685147786),(965,1360181098931675150),(966,12618090910408166268998),(967,9150404751430072582169),(968,1058448728716075162),(969,1094503917571096746),(971,9298280542513911234761),(972,562985691509096496),(1061,1080959577744613423),(1062,972895731105456151),(1063,111225898316026437949849648),(1064,837771247530205330),(1065,3383655),(1066,1400645875545718798),(1067,9150621011627119288416),(1068,4722911482203815600184),(1069,846779546229465235),(1070,8965964399367460831366),(1071,3449209),(1072,3383599),(1073,36574286196931022469922886),(1074,3506304),(1075,2842752),(1076,2351232),(1077,3383424),(1078,576527279736946744),(1079,113643749955257344492838937),(1080,62128917282904),(1081,247615514018863101733507317766),(1082,247613398103517356856889933858),(1083,576527280542253112),(1084,3481959),(1085,4722884455657577693222),(1086,100617260687510),(1087,12282380438),(1088,544999334170386520),(1089,8892375605098747134086),(1090,576522881690370096),(1091,4722911480553876881456),(1092,3547423),(1093,1058448728514674830),(1094,828762948495417479),(1095,1094478076094898346),(1096,2547840),(1097,101167351095319),(1098,129758144512221),(1099,3440768),(1100,576517933821083686),(1101,11142315338119512449038),(1102,15033565249),(1103,1094477525801844870),(1104,11437526296992653131814),(1105,576491542320398361),(1106,21270183533374755776493231665146462242),(1107,1139543212648366288),(1108,2028478672963555933725056765018140),(1109,1044962122311065775),(1110,1121523864993988761),(1111,1121523865665077401),(1112,851266649557827642),(1113,3514721),(1114,3481935),(1115,3514703),(1116,1508732266602610702),(1117,102814874558598),(1118,3383643),(1119,3416379),(1120,8264992611671437213754),(1121,16913268865),(1122,139103322218696),(1123,3481903),(1124,316932297315487604913977212942),(1125,3449175),(1126,38690090862199362336251929),(1127,1139547611097571481),(1128,576487143736918030),(1129,1117010367546572857),(1130,1040432131183337622),(1131,3416445),(1132,1117015865104793657),(1133,14315123807345938333762),(1134,1139547611231617208),(1135,76473745672679621185970321),(1136,136904701657304),(1137,103366643826827),(1138,1058448728581857446),(1139,1062978718233223343),(1140,18136064257745605194104854),(1141,1139547611231699122),(1142,1094504467595583658),(1143,3383631),(1144,3416411),(1145,576519582350270546),(1146,1094503917571162290),(1147,16644055165),(1148,1139547611231748312),(1149,16644055153),(1150,9187528005075795230806),(1151,138555109933185),(1152,136355549806721),(1153,16644833409),(1154,132506654916783),(1155,576527276448301081),(1156,517250467903359839220105896527952827875362),(1157,1044962120432017583),(1158,1040432130981970062),(1159,1089997560506671187),(1160,1134992872366907451),(1161,1117024656030490688),(1162,133046746112064),(1163,2028466291749516060052333485178886),(1164,13208413754460270542886),(1165,8634085096041432768608),(1166,842269899086766219),(1167,132505111232679),(1168,842274297670213779),(1169,132505715417264),(1170,3481969),(1171,1558304301049856026),(1172,138554573168849),(1173,3449203),(1174,3039547),(1175,792727552393306248),(1176,63145956582534773385556075066169983032),(1177,1135039612953886896),(1178,1135039612953501872),(1179,103366642786347),(1180,1400645325454360590),(1181,2028404386284037923462672724082694),(1182,247607957051759257103510880262),(1183,1558304301049856059),(1184,3416435),(1185,11142315338119445266446),(1186,1117021357562339383),(1187,11437445227251558137903),(1188,1364623676401860634),(1189,1116976274834137143),(1190,9150422825756194070571),(1191,2535600816102142132265419658395682),(1192,1008875042450677819),(1193,11142297321521912561678),(1194,136905372827856),(1195,13208332681418425950255),(1196,129207784136843),(1197,129207784038539),(1198,1139543212648317098),(1199,1666466560019808306),(1200,18136064262251954405949466),(1201,1139544862318485724),(1202,136355885498585),(1203,3481963),(1204,11585073225236054728730),(1205,13355929156954310008879),(1206,139104597278829),(1207,3416427),(1208,139102985756733),(1209,576493741612089386),(1210,1085497268072218825),(1211,132506722107501),(1212,1612416766616289350),(1213,905332938857906342),(1214,1080959577744744497),(1215,136355549028417),(1216,14020088508102268911676),(1217,1116927895785627673),(1218,968374537145409671),(1219,3449191),(1220,16175169744),(1221,134704738697353),(1222,1013431426757615773),(1223,136904298930380),(1224,9298280542513307254996),(1225,113643749955257344492765209),(1226,16712106200),(1227,16711876785),(1228,1914089222441615402),(1229,101167351095335),(1230,132506252378321),(1231,1094477526070509718),(1232,1094477526070542490),(1233,9335169527061367455961),(1234,8486466091509342396455),(1235,116561923940489),(1236,9150422813659485626426),(1237,119311374540934),(1238,118209782145162),(1239,1094498968359362743),(1240,563016481593032760),(1241,576511335945879578),(1242,139103053611165),(1243,563003285842837578),(1244,9298280542512233455817),(1245,127007620407462),(1246,1099011915513651410),(1247,138554371817693),(1248,117269494144196338226946082),(1249,13873054995715153789016),(1250,13356005721448725102666),(1251,8633918497494601515146),(1252,123709622419609),(1253,3473536),(1254,563012083009781840),(1255,132505110650929),(1256,1558304301117038621),(1257,85772108693528),(1258,12765709902292852490266),(1259,13872784779737511657560),(1260,3408000),(1261,13208413754460270772294),(1262,1099011914909311159),(1263,13208891140419489685574),(1264,3121280),(1265,576524531696156754),(1266,15503999174),(1267,133606435250374),(1268,4722929496601989488731),(1269,576491542320398358),(1270,13208918158718316372055),(1271,14942272563556993163270),(1272,2744448),(1273,70373710807054),(1274,1139544861915709645),(1275,12214607926),(1276,262474119589653374185372729350),(1277,1657386792527921249),(1278,1292563883072307222),(1279,1121496923670519958),(1280,576529479565672508),(1281,100616455266454),(1282,576517383058546710),(1283,8966176068551893532811),(1284,12282175623),(1285,9298226493270062104711),(1286,132506655146167),(1287,76473745654662473696542925),(1288,123709890822301),(1289,127006881423459),(1290,247615514018863101733507391494),(1291,9187577559523492823249),(1292,576509136654090295),(1293,157231907782663),(1294,129207783759947),(1295,4722929492202868973627),(1296,122105197422654854925770786),(1297,1022387491137445958),(1298,100617193570454),(1299,183632468197446),(1300,576493191252230170),(1301,9335169527061367455956),(1302,13577744960948678787176),(1303,2629760),(1304,1396163716999209010),(1305,127558852821175),(1306,123709823778905),(1307,842273746773524627),(1308,576522881958805552),(1309,133605831155925),(1310,1053944579198673062),(1311,1044962122311319752),(1312,1040455773099458665),(1313,1414180314800414762),(1314,792729752087748750),(1315,792729752825897095),(1316,136905574211810),(1317,1121530463808970968),(1318,1085494518957654216),(1319,13873000952519625441368),(1320,1558296054712582203),(1321,129758144512204),(1322,1878059874593161275),(1323,129207784259722),(1324,1139544312227045589),(1325,1139544861982859464),(1326,103366643630131),(1327,70374113460238),(1328,1504258906229702730),(1329,851278747542053002),(1330,1121528814205984976),(1331,2973824),(1332,11326598117525976858630),(1333,1414163272303001629),(1334,1540287703315832914),(1335,1540279456911474713),(1336,34760602292582301121052759),(1337,136904768684215),(1338,1058449279075868826),(1339,139104395854029),(1340,1094503917571219669),(1341,8633913992245169733770),(1342,1139540461520126109),(1343,183623811153937),(1344,8117337594290481823883),(1345,136904768684209),(1346,15089999657227778498594),(1347,15503999047),(1348,1612345848116297815),(1349,1094498968627724434),(1350,2028456387322249135360833805762570),(1351,1558314197728321565),(1352,70374113493006),(1353,128654538793103),(1354,4722884447410435317786),(1355,8458366497383761163934009743867930),(1356,2028466291749516060051783729364998),(1357,1139547611097555160),(1358,972878684850667665),(1359,17780452892580513814275794922415415330),(1360,1135039063265132748),(1361,8634116660276386717862),(1362,103366642786331),(1363,9187564045425740357849),(1364,792729753094414482),(1365,1932092624492707862),(1366,2028466291749552949036331521163270),(1367,247615514129584100224161562642),(1368,13318846477486608433158),(1369,309519165997517732023196090402),(1370,1558314196654506013),(1371,990895282651824155),(1372,127558852821167),(1373,8117522258917835604108),(1374,950329897300754523),(1375,183623811153947),(1376,990895282651816076),(1377,76171292834334579537576138),(1378,8966176092743431536844),(1379,114852675792886373922201692),(1380,1085494518957662409),(1381,63145469524914422804438884659992690768),(1382,76171477315286115515269330),(1383,132506990485680),(1384,12619077197077225750535),(1385,1094504467595583690),(1386,1139544311555875029),(1387,127005942538390),(1388,183624683593798),(1389,127005405601962),(1390,7674768884196946591880),(1391,1630361895557636173),(1392,8560118009300832690321),(1393,127008761258150),(1394,2028448957264014187361744988528646),(1395,1094504467595583709),(1396,8929066404872709161106),(1397,1139543212648243401),(1398,1396214294534086678),(1399,846779545692643467),(1400,1058449279075721355),(1401,103366643761299),(1402,66498447057536491931697290),(1403,67707852753721205614714937),(1404,94910011955220149545811994),(1405,1135044011537137876),(1406,1950085030084952078),(1407,896344759033901351275193958474),(1408,98416425255046),(1409,8966135548799832473746),(1410,1040432681274695830),(1411,6862837375892594237487),(1412,111829918476942290041921591),(1413,11437499272096421175334),(1414,316932297315487608762469318694),(1415,1040455773099180175),(1416,8486511180284925698087),(1417,11585118260682304167978),(1418,49481848905753),(1419,9335174031210079281335),(1420,1504258906229702670),(1421,569517102982069618609310728327),(1422,13577380161131920097297),(1423,576486593645559822),(1424,1540279456911474743),(1425,1835152),(1426,1008920677552586888),(1427,183623811153967),(1428,138548666663009),(1429,100065759469622),(1430,126458870825062),(1431,1135039056150757441),(1432,1504264404458881038),(1433,100954161410866409458188302),(1434,1135039063265132714),(1435,1612345848116207654),(1436,846779546095444138),(1437,8634121186418619629703),(1438,824256600088977543),(1439,1135043461848514738),(1440,7181262912),(1441,1040455773099180166),(1442,126458199072832),(1443,1094503917638443174),(1444,12416573610),(1445,127008760971335),(1446,121510397894802),(1447,1085495068646342832),(1448,1139543212648366256),(1449,1504261105521393734),(1450,1504261105521393678),(1451,183631797108750),(1452,111225640025577860217970735),(1453,1139547611231781052),(1454,6493956555211755569288),(1455,247615514129579596624601300998),(1456,101167351849095),(1457,1058470169796796554),(1458,138553297805468),(1459,76171219011303095710113958),(1460,123709286932626),(1461,788210208870621318),(1462,123709286916241),(1463,96768768532615),(1464,806241102067851402),(1465,6789226074625692450954),(1466,1008923428546740368),(1467,1072109273214080733941170888747),(1468,128655344214191),(1469,111225898316026438285582384),(1470,224308023345251),(1471,9298244509318174744777),(1472,576519582283071502),(1473,1558304301117038618),(1474,1085484072456257681),(1475,13355929156955920621615),(1476,1094503917571219657),(1477,136904701657263),(1478,1040455770481934478),(1479,963886882651439303),(1480,117657945423937),(1481,9150548930945954291766),(1482,131955691233424),(1483,1135035757280059467),(1484,96768768655499),(1485,1089973376754573478),(1486,972895729361297543),(1487,9335043396579684941968),(1488,15637799054),(1489,1135044011470176432),(1490,128658095595687),(1491,6936818041062713122950),(1492,14027415690),(1493,1135033558256771143),(1494,1094498966211616915),(1495,792729752087707787),(1496,9298276032309361516649),(1497,1062978719843827886),(1498,117570471175457089647689738),(1499,1630361895557619754),(1500,85772310077578),(1501,130302598029450),(1502,968375087236792473),(1503,8892389116999019921579),(1504,9298276039463032807607),(1505,76171477315285562806436023),(1506,13651113095330339184727),(1507,1094477526137757873),(1508,1089950282312196177),(1509,9150675031733708955702),(1510,12618090910408166268953),(1511,113643749955257346237980728),(1512,1058449279075877039),(1513,133056142172327),(1514,1932092074401251350),(1515,1094477526137757831),(1516,136903225057464),(1517,75263934283242612441890950),(1518,9298262511619103187123),(1519,824254950485901447),(1520,842274297670353043),(1521,8670987630975357599883),(1522,968375087236792467),(1523,1040432681274720431),(1524,1040455773099319430),(1525,563016481593065532),(1526,601692661014597148005957599258),(1527,511805451490984386646572047264784639754274),(1528,11437499272096421175318),(1529,2535600816101810032318700660949026),(1530,576524531696025650),(1531,101167352111254),(1532,100617059246230),(1533,1139547611231748280),(1534,1035891143395270746),(1535,123152483745867),(1536,96768767647783),(1537,117659959230487),(1538,8117486230120816607376),(1540,8486186851289478258711),(1541,100953939833753197487767566),(1542,15033565209),(1543,9150674997644418801715),(1544,28455182449),(1545,183623408468015),(1546,1504258906229653551),(1547,1396163716999208998),(1548,97318524502158),(1549,15033171993),(1550,1139543212648358064),(1551,138554573168781),(1552,118207768879242),(1553,123155503644737),(1554,100953940049925980071526414),(1555,8302030247994227081244),(1556,114358941237388),(1557,126454038577217),(1558,1099011913835569335),(1559,96768768458887),(1560,117656402239574),(1561,534854781291855221996496420998),(1562,123159664312385),(1563,1040432681274515591),(1564,837770698042949747),(1565,842259452384067718),(1566,62481180045575623294736281731837919280),(1567,1040455772965273766),(1568,117653516017691),(1570,1058442681200525451),(1571,824255500577259655),(1573,1121530463808970936),(1574,1121530462734844057),(1575,4563997770212103571511408359211094),(1576,1121529913650503855),(1577,1085497267669303441),(1578,136905372663992),(1579,9187564039926839845040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087246,get4 s2087246 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087246 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16423f9cc350f99 0x13f425b85af0bf2 0x1c3c1c985350a6e 0x80c10482070ff6) (w 0x21ac3cc86db0dce 0x17522fcc2ab0b8e 0x9340af4c07838a 0x1e6443285d70bca)) (q (w 0x1fc409082ab0b8e 0x310e1978632849b 0xa3c4e080d1180d 0x179c110822702be) (w 0x16fc2eb824d0bca 0x1db43fa87e110ca 0x1fc409082ab0b8e 0x20043e687a100ea))) (q (q (w 0x9361dc87b70f0e 0x1fe22ebc62304a5 0x46408e4623838e 0x4760668bb48233) (w 0x7040e2818d1275 0x301e2048478976b 0x87c4b9c1c712e5 0x312627c88eb0ff2)) (q (w 0x1fea62ccb510ff5 0x13f410182090b72 0x1fe40e384e703e2 0x185c6248483091a) (w 0x1fdc4ec85bf12de 0x15142b785489893 0x177c2fe86d7090e 0x123427c456f8bb2)))) (q (q (q (w 0x189631288a098b7 0x3162092c1250fe1 0x129c10184b70972 0x56006801503ea) (w 0x24ea62cc20303e9 0x1c40364c5d801a 0x1c605b823880db 0x24ec3f8803f0885)) (q (w 0x1f8424685590732 0x2194340876d0fea 0x18ac12b800d043e 0xee43c381f70f42) (w 0x317e3db85bf0c2e 0xe4c630c50f0a69 0x82410387fb0e1e 0x5412b4c638406))) (q (q (w 0x218409888531276 0x183431e81c50382 0x1f843fc8c6305a2 0x63c2e6876d0fea) (w 0x1db43f0806c802b 0xa3c0ab82568263 0x183c30888bf0bc2 0x1834510813112a6)) (q (w 0x8841138015038e 0x63c2e6876d0fea 0x175c6318622802b 0x63c2e68015161a) (w 0x218435e8b58802b 0x318c28781f10ff6 0xfc62e413189fa 0x18ac27481f704ae))))) (q (q (q (q (w 0x27642df896f0c2e 0x16f427e81310ff2 0x1db43fa87e10506 0xa9c151818f0b9a) (w 0x54154875108c2 0x4c644888a0802b 0x562e6818f002a 0x14da0f8ca2f05a1)) (q (w 0x1c3c1c985d78996 0x80c10482070ff6 0x543fb85cd03e2 0x1fcc3ff87cd11a6) (w 0x1e841dc8787049a 0x62c62f460d8f6e 0x123428982e515c6 0xa0c14282a70b9a))) (q (q (w 0x1ffc46980150fee 0x15d42de83b90f0e 0xaa43a884610b76 0x183415187f30f9a) (w 0x1edc3d082290ffa 0x299c5c34283849a 0x1fe42ec85fd0912 0x8a42de84fd0506)) (q (w 0x542e6876d0fea 0xee43c387ff11a6 0xa9415382a30f42 0x1834154875108c2) (w 0x1fcc12687cd0f6e 0x12342ba8c3e8507 0x1ff40f28544850b 0x17642fe8487050a)))) (q (q (q (w 0x1db43fa86250316 0x156c3fc87f70b9a 0x184608e85d883cb 0x7940e2889104aa) (w 0x318c2de85bb0a26 0x1db43fa87e10ff2 0x5623080150b9a 0x176a098c5cd0261)) (q (w 0x27ac5148099024a 0x6342ff876d0fc2 0xa0c00a81c70262 0xa9c15482a50ea2) (w 0x234c2e6860d0546 0x1edc3b687f50f9a 0x9341dc87870f42 0x57a00ac7ff0fe6))) (q (q (w 0x120c4af409990d2 0x4c60e08610824b 0x1f845148099038a 0x79603a876d0fea) (w 0x166425b88991891 0xa0e5c885710856 0xaa421784610ea1 0x2ed431742a98546)) (q (w 0x1db43fa87e10506 0x120c1548c410f42 0x296a141c21f11d6 0x10ac2cc88cf09a6) (w 0x1fec5c8860d8ae2 0x1cc2141c2830ba2 0x1f343d0826d0c0a 0x1cc430687fa8c0b)))))) (q (q (q (q (q (w 0x1846168816b0412 0x9543fd860d1805 0x178431e86110ba2 0xa0c14686310c5a) (w 0x1e8462082a90c0a 0x8a42f442838f9a 0x1fc409081e48553 0x1e8415482a50452)) (q (w 0x12bc0928a4a8553 0x63c49587f711fa 0x25a44b086310316 0x1fec114842b1882) (w 0xaa42e88b910596 0x8a40f241258f42 0xb3c62087a10ffa 0xa0c3fe812504d6))) (q (q (w 0xee43c387a10f6e 0x1f3400a87f3049a 0x49642a8b0a802b 0x18842258121152d) (w 0xcbc52841e58242 0xa0e1c58b84849b 0x2dc2154c1c70515 0x68c582825f1732)) (q (w 0xee65cc8b728597 0x28ca2f4c4850a91 0xe444ba46058372 0xa1628982848c1b) (w 0x132626483910a6d 0x13aa306c60d14f9 0x1214308c9d912de 0x188e17584a28c43)))) (q (q (q (w 0x2942312c4d705c9 0xcbc4b5462d888a 0x214e0ca8b9a8c63 0x86429b81bb0129) (w 0x2186288898890ab 0x22660e389491135 0x1e1c03a88610ff2 0xaac4e4806110aa)) (q (w 0x1d443db8c411002 0xe4c0b5873102ca 0x1fcc3e6816f0e1e 0x2b3c27e86e891d7) (w 0x117c172821b0dd3 0x23ac240844508b6 0x5bc3a8870f0726 0xaac2e387f302ca))) (q (q (w 0x23ae3e687b71002 0x21543fc8c430f0d 0x1edc4e480610a22 0xe4c29a84fd0fe2) (w 0x1ba417248558fe6 0x1204222845b08be 0x1c3c398839310aa 0x5940b7816b0ea2)) (q (w 0xaac47582031882 0x1fcc3db88010b8e 0x29dc4e446e98f9a 0x11841c988558902) (w 0x5ac3a8870f0e62 0x1f34374816502de 0x2cc00446e98fe6 0x3fc03b8261189e))))) (q (q (q (q (w 0x244081802b01f6 0x27240308215012a 0x9a43cc48eb8902 0x29140a648fd8f6e) (w 0x42408780890116 0x2f410a88fd1293 0x54475847f16da 0x1c3c0b287511002)) (q (w 0x1fcc0b5873102de 0xb040a848fd8f9a 0x2d84040804d12bf 0x313a4b0c1b11852) (w 0x3ec07f8081009a 0x25404881030056 0x12044e4806112c2 0x1ffc13485f88207))) (q (q (w 0x1fcc3e687b71002 0x42406180988bf3 0x11fc5b680bd0bf2 0x23f43c380750206) (w 0x1edc62085d1002a 0x5943a886e90ff6 0x5ac398816f0e1e 0x2e6a081c7cd0fe6)) (q (w 0x2db42b985f9835e 0x9ec2408c4d0b3e 0x1c3c00a81030856 0x1fcc0b5873102de) (w 0x9dc4a441038f9a 0x23ac23f8b6d017a 0x40c10182090f0e 0x1d4437487fb002a)))) (q (q (q (w 0x1cc40b7870f02ca 0x40e3e687f302d6 0x1fd43f08bf30ffd 0x1db640082ab0eda) (w 0x9ec47ec4d90b3d 0x1ba43fd87b70eda 0x116c1728305088a 0x1cc4081847b08be)) (q (w 0x1fcc0b2875102d6 0x202081c0150f9a 0x30a41b18a090672 0x2be219cc0610a26) (w 0x183c35888bf09fa 0x1fe40e3889b065e 0x27243c380750672 0x1fcc00a848111d6))) (q (q (w 0x1c3c0b287510f6e 0x1f340b5873102de 0x183e018810e8673 0x2db405e876d84ee) (w 0x82419c494988fe 0x1cc44a488eb0f0e 0x5bc0b587510e1e 0x1edc62087f102ca)) (q (w 0x1fec3f987cd002a 0x1d4200ac1030dd2 0x54230833982ca 0x563f987cd0206) (w 0x1d2201dc03b0a65 0x29a4117410384de 0x1ba60d083b8845f 0x12ca475c1d315dd))))))) (q (q (q (q (q (q (w 0x17b4093494985ce 0x68c5a141278002 0xb4c16b83e48bdb 0x25ae0ff800e92c3) (w 0x80c033818b03de 0x25d657e85be83df 0x255a15dc6390575 0x135401d463985de)) (q (w 0x854617403b8436 0xdfc1be871a92af 0x28ce0d78264945f 0x12a419481bf0585) (w 0x63c1778c1503ee 0x291626784b28587 0x206235dc6bb0b3d 0x112c37a4a4b8b86))) (q (q (w 0x299e03a81f68deb 0x1ca2534c07503e5 0x1cb23c7c94b0f1e 0x49a4a5c94b1306) (w 0xf5c60141278ede 0x8540ca81fe9307 0x65451281fe94fb 0x2bbe2b8850c952f)) (q (w 0x2be6018827d0215 0x20ea468c18f11a1 0x1c6257ec8410a1e 0x982586c71b0a1e) (w 0x1ad414d4b5984ee 0x135410d85328d6b 0x1c1a5b9c8cf16e3 0x14da5c2c71f04de)))) (q (q (q (w 0x1d41b74b8789ae 0x1c8422587109723 0x30fe1e9869e97e7 0x9ec45680df1465) (w 0x86c48f82649883 0x22e458c491f84ee 0x24b458448b9831e 0x71449d492d92d2)) (q (w 0x310e10f86289277 0x162a624c19d1735 0x14ca627c49b092e 0x2f4c5cd4c5d8352) (w 0x317e197871897a7 0x316c152856f1035 0x63c5da8815051a 0x1f943b888130f4a))) (q (q (w 0x160440f81c1102e 0x15bc06f89fe8adf 0x3543d1456f8316 0x46c32249ff8fe2) (w 0x1e2e3c5829e976b 0x318e00180050259 0x319614e8af1113d 0x4ca633cc3f021d)) (q (w 0x1e6a634c003000a 0x1840a64c6b8242 0x31be019809498db 0x17e62cf88dd0bf1) (w 0x20ea46ec1ad04c9 0xc1c17a494d929a 0x94c49b81f698e3 0x31ce13b8ad6926f))))) (q (q (q (q (w 0xbd254ec2771539 0x182432981d112a6 0x46c08f89ef0bba 0x6040fb41d185a6) (w 0xc3c32346098306 0xa8c164878a8c8f 0x254e28788168f17 0x17fa49cc93904b1)) (q (w 0x89c110815f00da 0x18bc31485e50382 0x1b615585c710ca 0x1794314889302bd) (w 0x266c0fb41c190ca 0x16fc30b81c712e6 0x224e088815e844f 0xdc24cdc48d17d1))) (q (q (w 0x474198836d18e2 0x444329811d82be 0xad43c58a850bb2 0x17fa5f4c0750566) (w 0x20644f785ab0a12 0x1674263815f0ab6 0x2bdc135824f115a 0x2fa4168826911b2)) (q (w 0x185c37381f5031a 0x21ac2f288b70c82 0x1dc440988650b7e 0x207c40183d70fca) (w 0x230c03a88d1102a 0x5cc00784730f4a 0xa8409d8af895ef 0x24dc061821f037e)))) (q (q (q (w 0x63c12b825303ee 0x185c20f877f102a 0x2be600785bf0c56 0x2c945f4c38b0839) (w 0x4fc09d8031020e 0x87c06181bf0542 0x228412b81f7126e 0x4ee0b2875500ea)) (q (w 0x13ac1b884831695 0x27bc08e413f97fe 0x1d451089c10ca2 0x4742b48930823b) (w 0x207409d818d031e 0xb24166875515f2 0x18ac36d86e702ca 0x21ac2f288b70c2e))) (q (q (w 0x206438988650b7e 0x2bdc1018209040e 0x1dc440988c3103e 0x1d440183d70fca) (w 0x5cc3d2800f08e6 0x11a64dd8468823b 0x154440e841f07ed 0xaec123823b0b1a)) (q (w 0x12d416884b703c6 0x37417d824f0966 0xa6c08888bb02be 0x6fc0c5829f15e6) (w 0x185c36d81f303ea 0x21ac40a85e50c82 0x204c46888650b7e 0x1e943dd80750ee2)))))) (q (q (q (q (q (w 0x20620f1c7551182 0x78c48185d116e6 0x78e2d08165113a 0x2054306813f12a5) (w 0x62c0c781ed1182 0x259c0b2813b0eaa 0x272c45b86170c56 0x207446c88650b7e)) (q (w 0x20643898b731206 0x78c1018209040e 0x1d43d2811d0b42 0x5cc3dd800f08e6) (w 0x22b426a8818823b 0x4ee48185d104f6 0x7d409fc18b1405 0x3c0f1c61300ea))) (q (q (w 0x11cc08e813b01be 0x135445641ed82e6 0x2fa448f424784f6 0x1c4c127c0df153a) (w 0x7b41048819040e 0x5cc08e8473001e 0x6e40d584ae823b 0xaee20f877e83db)) (q (w 0x1d522a8c8d90f31 0xaec2a8460d82ca 0x230c3d288d1102a 0x11cc08e8075103e) (w 0x7022a8c173001e 0x207c155879904d2 0x3c401812100ea 0x4740b988c30aa2)))) (q (q (q (w 0x18a4068893a8383 0x204c03685518c5e 0x81415587e50ee2 0x184e12787a480db) (w 0x81c40c871300da 0x230c40f81c10412 0x200c08e8121001e 0x1ac2036c17308e6)) (q (w 0x2d6c40b84fd17fe 0x71449e41c198b6 0x33406882a7054a 0x185c0af82d103e6) (w 0x21942df85e50c82 0x1f943b8881311b2 0x15bc0fa42a58f4a 0x185c2f3892b038e))) (q (q (w 0x8a42df88971452 0x205415281c11036 0x200c090807511a2 0x4920e0c7a50b42) (w 0x11a45324125859e 0x4940c5818f102a 0x20644678b5b1036 0x1d40e089030ba2)) (q (w 0x316c40d41258f4a 0x234415284a1102a 0x70644c88170f4a 0x174420f8a9b1031) (w 0x226440b81c11206 0x48403a81250546 0x37c0f141259006 0x47400781250276))))) (q (q (q (q (w 0x496036817308e6 0x17940af82c90aa1 0x814090807510ca 0x184c3f287711026) (w 0x20644018b731206 0x49410387130412 0x5cc239811d00da 0xd7c047406d801e)) (q (w 0x49617789da823b 0x10fa09dc379180d 0x31520c9c4410326 0x144432641c184fa) (w 0xf2c1e8810683c7 0x81e17784a8840b 0x1522081c1030ec1 0xa9e11482a58742))) (q (q (w 0x20143b787e310e9 0x154c0388554859f 0xd7e504899a80e3 0x9dc234c8dd0219) (w 0x15be458874c8aa3 0x1684222844d0b76 0x63c0e38a668c27 0x7da326c5bf0c2e)) (q (w 0x1d460a863909c6 0x185c43288b7031e 0x19464e588790b7e 0x12143ed8ad50c49) (w 0x14dc27e851509ca 0x80c3ec83730a6a 0xcbc4688b3106da 0x19443e680750f9e)))) (q (q (q (w 0x272c4b38865116e 0xa8c1dd86f48ca3 0xdd42ea829f11b6 0x6fc0e480a10222) (w 0x27541b6830705e6 0xcbc1b881f7136e 0x19443ef80750f9e 0x1a0430b864d0f6a)) (q (w 0x1f4c43285bf116e 0x1e0c0c787cb0ed6 0xdd63ea848f0fae 0x219445b80750585) (w 0x272c43c85bf0c2e 0x1f62161c7d50f3a 0x13ec4ae83291662 0x193620f88f88777))) (q (q (w 0x12dc3268b511225 0xeec2418491094a 0xbcc0e8464d8faa 0xdb41b88a5106f2) (w 0x19e20e8c44b13aa 0xc2c1b284791596 0x13f425284a90a76 0x13ec27b84830922)) (q (w 0x112c0e883290656 0x6fc0f0864d0fbe 0x1f3c46881f70406 0x21e416187cd00ea) (w 0x1a0445986170dce 0x16fc43589cb116e 0x1f2c3b587d310ca 0x1e743ea818f0fa2)))))))) (q (q (q (q (q (q (q (w 0x1e0c3e8837509ba 0x7020e8c06d0f3a 0x1f644818473083e 0x7443e882c38b9e) (w 0x316404941d180da 0xdd6543837085e7 0x74443288b71682 0x1946036878300ea)) (q (w 0xdcc27e84cb0a61 0x2cc41b684e50fb2 0x21944e588b712ce 0x120c03a87d1065e) (w 0x1f5c0e886510f9e 0x27ea328c06d0f06 0x22dc35e8375143a 0x11ca358c86510d6))) (q (q (w 0x1f6215dc1d10576 0x12bc25b86b10996 0x13ec0df81f70316 0x22dc3c183750652) (w 0xdd62df861710ca 0x3074358c21b1645 0x57c2b081308ee3 0x8a409085450522)) (q (w 0x15244588a5c8263 0x59c088843b0e9a 0x17943c1807502be 0x1ed444b892b10ca) (w 0xc2c4e186128523 0x194c17a84090276 0xa4406680d10bba 0xcc423983d70262)))) (q (q (q (w 0x1f443e5876b0fa6 0x22cc2f2878300ea 0x1b6c2df85e710ca 0x168444b892b10d6) (w 0xdf4598836f0f9e 0x12743e887710fb2 0x22dc3ee878300ea 0x64a066c7db10ca)) (q (w 0xa74088815f01a2 0x112c37a813b0546 0x219445986810bca 0x8a43da87cf0aba) (w 0x1f7c2ae8545043e 0x120c24687db019a 0x1f4c44b892b06ea 0x1d43ce87d10ed6))) (q (q (w 0x1b415d87dd0f06 0x1f44161865103a2 0x2ac426240cd80da 0x128c19983790322) (w 0x305458c868b10f6 0x21e445a848505de 0x34644b88cb1396 0x344098cc410f99)) (q (w 0x1f443e5876b0a3a 0x1e0c06680750b02 0x2d0459840d180da 0x272c45a80d10fb2) (w 0x1b43c187d100ea 0x64e03a878281a3 0x1864061811902bd 0x62c0c8821304ca))))) (q (q (q (q (w 0x89c44d81f703ce 0x17944e588c7038e 0x2c5c5d141d190ca 0x1f640e887b5178e) (w 0x1dac58c806b06fa 0x22d424787d70f96 0x1f343c187d51396 0x3443ed81931882)) (q (w 0x1f5406687d104f6 0x1912068c06d0fae 0xcb41bc8191073a 0x1a2c43d83df0666) (w 0xbbc1ff8c151632 0x225c46589cb116a 0x1f64127870a8427 0x2e04113cb3106fe))) (q (q (w 0x84c3e687cf065e 0x1f4c03a89cb116a 0x84e3c187cb0ed6 0x1ed42ad89d703a1) (w 0xdf41cc89af0aa6 0x232c1b7806b07be 0x272c44b86db116a 0xbbc3e5876b10d6)) (q (w 0x84c3ed819307fe 0x1f74066848f0fa2 0x1f543c187d701a2 0x89c1b640d180da) (w 0x1f3c19789cb116a 0x1f440c980d10f9a 0x34603680cd0fae 0x13cc3ec850f0075)))) (q (q (q (w 0xdbc194870b06fa 0xee1778c1500d6 0x1e0c13d87d113e2 0x64c098806d019a) (w 0x1b406887d5019a 0x247c3ec41938922 0x1c2c1b9837d0186 0x232c035836f07c6)) (q (w 0x1e0c4e58897116a 0xffc03a806b85de 0x7463ee87d50f06 0x1f7c27e855d13d1) (w 0x219445b83bb09ea 0x6fc09f81f68427 0x1f3c2df86170426 0x7443e680df00ea))) (q (q (w 0x1f6c24881930fba 0x3443c180cd0fa2 0x15342cd413f80da 0x128c0c584b704be) (w 0x21e401d84830952 0x272c177827b116a 0x1e0c03a81310fa2 0x1f5201dc0cd00da)) (q (w 0x1f743e883ff00d6 0x34409f803b00ea 0x1b43c180cd0faa 0x13f42b385f480d7) (w 0xcac04e84f70756 0x275409d843f0652 0x57c32687df0896 0x7dc0908203037e)))))) (q (q (q (q (q (w 0x8cc0c587b503ea 0x14ec3e98bbd04ca 0x1a343e687cf01be 0x21e445a88c710d6) (w 0x17944ec88f11396 0x1ac3c1827710ca 0x4fc01d87dd00ea 0x1f5406687830fa2)) (q (w 0x1d3201dc0d100da 0x91c239406b82ce 0x1b43e885cf0fb2 0x2b5c066803b1206) (w 0x274201dc0cd01be 0x9dc01d406d889a 0x10fa01dc0cd08e6 0x2761d0878502ae))) (q (q (w 0x33608f83350885 0x1522068c0df18e5 0x171442141318876 0x71c41b413f8b9e) (w 0x2c1c3e141678f86 0x2cd42a682a08327 0x1bcc06b800883a3 0x354576421384c2)) (q (w 0xa74471812c844f 0x1cf40bd87d8848f 0xa460b6872c849f 0xbbc41742bb82e6) (w 0xbd601d82ba8587 0x2fa199c47503d6 0x5b437f43358152 0xf4405f437582e2)))) (q (q (q (w 0x267a1bcc14b02a2 0x48440843bb803a 0xd5c23343d18f92 0x1f240e3883c87ff) (w 0x11360ec84fa8813 0x1ee2262c4cb1265 0x2c722b0c74b022a 0x186610586138d86)) (q (w 0x12ba322c4ff0be9 0x22326c19d036a 0x2604405465183b2 0x1d4c318875a8ca7) (w 0x1dc60f5884a8d87 0x1bba3ccc2491305 0x2bc42d46ef8ba2 0x212e2e48b7a9027))) (q (q (w 0x130a09dc5cb0275 0x8dc1434497892e 0x130e1708c56850f 0x49a2fcc2790bf1) (w 0x171437a41278fc6 0x91662782448deb 0x48a42dc5d11211 0xc6c4dc41238aea)) (q (w 0x19762e1865c8637 0xdb20f2c5c503c9 0xb845ba487586fe 0x226627f881690f7) (w 0x1c62450c8b51631 0x59e0e381670416 0x1c023dbc9a90f6d 0x23064e9816102d2))))) (q (q (q (q (w 0x1e14467c2ef100d 0xe0458c48db87c6 0x1fe4202873a91bb 0x23e6118800891c7) (w 0x24263fb84050e71 0xa3a489c0b101cd 0xac45354931837e 0x15962b2822c926f)) (q (w 0x2e6249dc23117c9 0x1dc622493d832a 0x8cc43e899e92a7 0x260e1e7855692bb) (w 0x28da4cdc1730fb1 0x41243ec23110fa 0xeb42ab49a98176 0x1ae0b9806a9373))) (q (q (w 0x1f3a4e0c1730fa9 0x15224e1c7d7124e 0x17a24e8c185030e 0xcbc60945e98742) (w 0x29dc17249d385de 0x24f610b893c93af 0x27a610b819503f5 0xc5618a83190215)) (q (w 0xc6626b89a7064d 0x1bfa50ec0b31759 0x1be20bec17d02f6 0x11b42334a21891e) (w 0x27541a084bc946f 0x23c42b4856708f2 0x276443b886d0d1a 0x7921a0c44b10d6)))) (q (q (q (w 0x7fa0f2c8bf0556 0x144c52d44bd8362 0x15d44dc468d85be 0x275661e82d09373) (w 0x8d452dc3af0ab1 0x29ae18d839694bb 0x1a7253bc6051891 0x1940474a9b890a)) (q (w 0x1c1c37787ac9563 0x2bb626386d09597 0x23222f1c5e305a1 0x3040834af78546) (w 0x27e616c89f895f3 0x210a583c94b0f39 0x204258bc5c90b82 0x2e0a58ec83d1706))) (q (q (w 0x194c4044b2590ce 0x17042e188408ca7 0x5bc0b287009683 0x2d2e090843e8e03) (w 0x2d2a592c1211649 0x21ec1ff4b5190ce 0xdd4606873487ff 0x205c0b987d686eb)) (q (w 0x2d6e0b987ce90f7 0x2e0a5b9cc230fa1 0x5943a94b75917a 0x1d340b0872c96f7) (w 0x2f1e0b58722975b 0x194e3e782ab0ca5 0x2fb2126c24d1015 0x11b42374be59886))))))) (q (q (q (q (q (q (w 0x2fa6573848d06ba 0x2f9208bc11717c9 0x30361558c078242 0x119a5bdcb7b0f9d) (w 0x1c4a620c2df05c2 0x5f60be873502ee 0x2c8a389c39916a1 0x11146034b5188e2)) (q (w 0x310e23882ab1186 0x1f5a58fc18f163d 0x8d40044b25964a 0xf142334c4580f2) (w 0x13f429a855706ae 0x16bc10c821f0ab6 0x1b9c007828d0b5a 0x1a0c45e81c70bce))) (q (q (w 0x4841978b830c6a 0x2d44461844510f6 0x111459282ab08e2 0x200a31ac4711186) (w 0x11c431a868396b6 0x12341ae8a368c6b 0xf3c4ca48bd95ce 0x8640f18467146f)) (q (w 0x182c0e78a28964b 0xed41d5864f0146 0x7ac10c81e308ce 0x4ec198832b0076) (w 0x22cc1578a511696 0x27644328be511e2 0x137429d844507ae 0xea0e7c12108e2)))) (q (q (q (w 0x73c3ee8471164a 0x1f2c3e88b230576 0x18d44618c430fa6 0x73e238868308e2) (w 0xd5c31ac35d1311 0x1405785f2964b 0x2d4626a8a728be7 0x310e40f81730fbd)) (q (w 0x73e0e78c5788e2 0x2f945c182ab0fad 0x2f9609089d911e2 0x73c5a08c59888a) (w 0x316c4f0865298b7 0x27860e78b41088a 0x273208bc2b1022d 0xdf443886450b06))) (q (q (w 0x27ec2038ab28563 0x1f4425c88710276 0x1dac3e587d90faa 0x1af460382ab055a) (w 0x2d04432886b1166 0x1f740f289d8855b 0x11c445e82ad103a 0x27840e78b41088a)) (q (w 0x1954175833683cb 0x15a457385ff100e 0xb6c1bd84fd0a12 0x22dc42d85af0b5a) (w 0x11144ec886511ae 0x1dbc40287e309ba 0x203c4058b410556 0x73c4f081e50f9e))))) (q (q (q (q (w 0x2fa450888bc83cb 0xab60f28c590cc2 0x28c1d583110c45 0x2d2c4388a29076e) (w 0x1f4424181bf0242 0x13cc27b87d90faa 0x1264155833f06a2 0x17d42d6846709fa)) (q (w 0x11c44ca855b079e 0x23c446b898718b2 0xf5c15689d9112e 0x7940e7853b088a) (w 0x104c1738a1283cb 0x1abc4928b5309ca 0xdf437386ed11de 0xab6197898109fe))) (q (q (w 0x1f62175c0af10a1 0x7941d5c5c30b8e 0x11c434141cf839e 0x1c820e7c1cf03cb) (w 0x73c62b43b782de 0x104e58b8848839f 0x1ccc3e781750ea5 0x23dc08b874c8c47)) (q (w 0x19860b28bc68cab 0x105c47b8c0d0ca9 0x73c20c84450c46 0x2072311c1cf131a) (w 0x1bb63ee865582e6 0x1114428c8c317c9 0x188c3418623117a 0x226644c881891df)))) (q (q (q (w 0x301a428c8510d05 0x92c25449e19186 0x11e45de83650f3a 0x22cc4c3821f14a2) (w 0x225c514826911e2 0x4841a089d910ca 0x1dac3e587d10faa 0x230c4f082ab055e)) (q (w 0x13cc27b8483037e 0xd741fc84450dda 0x1a0c1e5843506a2 0x119c620844510a2) (w 0x23bc31181cf0796 0x1f3c0bd88028497 0x107c5b942af8e66 0x188c125841f0576))) (q (q (w 0x93441b424b839e 0xd0619789c4849b 0x1d0c3ef81750ec5 0x92c0e78419131a) (w 0x73e55e86f882eb 0x5d60ba824b1885 0x92e40785cd0f9d 0x11e647d897f0fb1)) (q (w 0x12a6035860d0fa1 0x183640b8bff14a1 0x188e58180af0ab1 0x2fe2428c21903fd) (w 0x11c401d88ef81be 0x1836433860c91f7 0x232264c2190991 0x2402e8077042a)))))) (q (q (q (q (q (w 0xe641fb80d901ba 0xbdc4ec88f11696 0xaec019803b0952 0x11c459189030c1a) (w 0x263610c8ace92ff 0x278605d80d9020d 0x278458180df1539 0x27644788b4b0732)) (q (w 0x26d4019897f091e 0x5d4222860d0576 0x12a459189030502 0x25fe238868308e2) (w 0x2b9c2d887131379 0x142a389c175088a 0x14a452881e90656 0x1af4340840713f6))) (q (q (w 0x21941be88710972 0x1f2c3ee87d910d6 0x7a64e081730fa6 0xa2203c50f1319) (w 0x308417c80790316 0x120c0eb8009094a 0xbe60198a5309ee 0x148c2a9836513bd)) (q (w 0x215c17c84fd0b62 0xe6419484071032 0x1a044c38b4b14a2 0xec01989e10d7a) (w 0x1cd44358865112e 0x1f44389816b102a 0x240c2228803103a 0x118c4bf82e51646)))) (q (q (q (w 0x5d423884a908ca 0x23ec2d8807085f3 0x101c0f48ae7091a 0xbe45ad82bb0076) (w 0x119423182e5060a 0x11c44818b230952 0xa04222897f09ba 0x1f620f4c1750b42)) (q (w 0x12a217cc5cf0ba6 0x15c44ca436588e2 0x7a60ba81e9080f 0x7a425484151189) (w 0x1b1c40a441582ea 0x18345758b891032 0x20743e8873504ea 0x107415d890307f2))) (q (q (w 0x11ec20a89b508ca 0xabc222817503d2 0x11ec20a8465083a 0x1052157c1e902ea) (w 0xabc20d8175136a 0x17343ef417583d2 0x11aa0f4c8f71092 0x19845d642af88e2)) (q (w 0x25bc2ad86c4882b 0xcbc4ec864511e6 0x1d8c0b287de8837 0x104e5a0841288c7) (w 0x119640885c70f9d 0x10f41978ab50eb5 0x58e0b1870a88d7 0x1e72252c075163d))))) (q (q (q (q (w 0x142e03a87d5163e 0x260a2d8c8eb10b9 0x5cc3dd45cf878a 0x5d4238860d8f6a) (w 0x1b160d28a468cc3 0xa4c00483af0aad 0x1a840cc8adb1732 0x22ec2d889bf0b72)) (q (w 0x198459182190d8a 0x271a2dcc2af08e2 0x1740ee4713913e 0xe9c0298c3a90bb) (w 0xec39a497f911e 0xbd423887d102d6 0x16e62dc898388e2 0xe6423888f310f5))) (q (q (w 0x11b422281e90df2 0x2c8a4c6c5b9091e 0x11c4233835d16e2 0x16e4247846d131a) (w 0x30ec2d845b983ca 0x1e459145b191d6 0x205c20d8818931b 0x106c3ec49b5903e)) (q (w 0x5cc0f487df0fae 0x11c40f48445136a 0xb2437249b58b72 0x1abe1be86af0d7a) (w 0x1b940208b750d79 0x1a64305853d039a 0x1abc4e284e90912 0x13fc1be82b50566)))) (q (q (q (w 0x1f0c3dd832f055a 0x1f043de87c90f6a 0x7360f5849d0ed2 0xab617d81a51489) (w 0xfd40e980b90011 0x167c259854d1692 0x51c0cc84cf132a 0x2e615685b10286)) (q (w 0x2e605c854b1329 0xfb40a1c1991489 0x14ec23881cd0172 0x69425a40b9888a) (w 0x2e45c541a585f6 0xabc4da85b902ea 0x73644c881e8173 0xec156c2bb16e5))) (q (q (w 0x2e623880b90a97 0x1cca305c1ab0965 0xac440746af82d6 0x792372c4711006) (w 0x1b9440540b98172 0x104c4da88111012 0x1f7a0f2c5b9088a 0x2062209c3ab165e)) (q (w 0x266c40c424f849e 0x310c43d841b0dcb 0x11142dc84710826 0x235c25d86788837) (w 0x1f8c4ec8871139a 0xdf427f85c3100a 0x11c42338803067e 0x1604236853b088a))))))))) (q (q (q (q (q (q (q (q (w 0x16e440588091022 0x123c0f2841b100e 0x186c10840b98172 0x1ed20f2c5fb0a12) (w 0xd44473421182e6 0xffc29b441b86ba 0x65c00481af00ee 0xffe10b81fb03fa)) (q (w 0x23644ed884d04a9 0x14a225dc8150f4a 0x5c407489fb03ca 0x1f5409d837d0972) (w 0x5cc3ef87d30f96 0x219445981eb0976 0x261c2f0886b0d7a 0x1b9437681e9112e))) (q (q (w 0x120c10f823707fe 0x11b41e58c2d0aae 0x119c1da83c5079e 0x75423888bd0836) (w 0x4ee33080b9088a 0x94a0f2c16f0e2d 0x225c2f089eb1812 0x1e940bd872886fb)) (q (w 0x251a1bec78f06fa 0xdf43ea879d160e 0x87c1bec8970bc2 0x119c1e283cf0aae) (w 0x4ec007803b164a 0x2e423888bd11fe 0x28c198822e87ff 0x10fc220800b05ae)))) (q (q (q (w 0xacc14e81111176 0x87c0c2853b0546 0xb44104824e8147 0x1f42051c78f0146) (w 0x18f462180a30522 0x2764435837d11e2 0x1114007803b11fe 0x4ec33082af02ea)) (q (w 0xffc05c8471117a 0xf141e78c2c8147 0x8be1f9895c8277 0x28c09d857f185a) (w 0x5bc38440a38cc2 0x20bc25287ac849f 0x4fc525881e8523 0x119c2088a36827f))) (q (q (w 0xdf60b98b72855f 0x6fc46183c58a16 0x106c27b803b001e 0x1834157835d06a2) (w 0x2e445e80a302ea 0x824534417588e2 0x2f5c49d8650855f 0xd741a884f704f2)) (q (w 0x28c330813b08ce 0x1a0c0ba80b908e2 0x5bc38840a388e2 0x5d60b2875a8173) (w 0xffe3a481650f39 0x255a20dc07503e9 0xaf42d8846780f2 0x129401d837c894b))))) (q (q (q (q (w 0xd9433084611646 0x854591437d8146 0x1c2c25282f48977 0x11841be87d102e2) (w 0x28e051866106ca 0xdf61d38053111d 0xe9e3a581650f69 0x22252c08d1645)) (q (w 0x386133898501c2 0x65453981b51731 0x2400e82008b73 0x2f7a2fdc23104ba) (w 0x283c4c7460d803a 0x211c2e387da8c37 0x130c2698a828ca3 0xb92269c4270987))) (q (q (w 0x186c4aa85150136 0x134e32884d3118a 0x3a330c4bd001d 0x285c2db467983fa) (w 0x10841c688c50aee 0x134e32884d3133a 0x123c26384491895 0x19cc1f144498a22)) (q (w 0x5de0bb8720898f 0x26744c7844912a9 0x30c440044498aa6 0x1a0e34983de8ca3) (w 0x1f52349cbab106a 0x1a4c2e38b450d06 0x123c55384b70ca2 0x1a0e241841707f2)))) (q (q (q (w 0x259c272832f08c9 0x32e06583e10ce2 0x119639687d70f3a 0x20f43a180cb0f65) (w 0x9e432884650b8e 0x2994625848d09fa 0xfe4241899d0d06 0x109c276842b082e)) (q (w 0x1e72065c4490732 0x1d0a224c7b30b8e 0x1f52232c72d0b8e 0x1432341c8350b8e) (w 0x5da065c4170196 0x5de2e387430436 0x1cb4349c1690e15 0x2d3c0bb821b109b))) (q (q (w 0x164c21384ed0856 0x267424040cb8196 0x1192065c0cb02ef 0x354063844904f6) (w 0x32c210848089db 0x11940b5869290e3 0x155c054823904f6 0x11962b9859d07aa)) (q (w 0x19c03a818b12d5 0x22d443c8b19094e 0x112244cc2ef06e6 0x119410f8c2d1462) (w 0x19c41f283990aae 0xbbc27688990c4e 0x14bc0a986510d06 0x11c44388393142e)))))) (q (q (q (q (q (w 0x16642ce84b704d2 0x32c2b9866b0842 0x15cc4ca40cb89a6 0x2552232c46f0893) (w 0x130c508846506ba 0x32c269847d08f6 0x8400b832688cb 0x23144c784c2802f)) (q (w 0x32e065846508ba 0x130e1c3852b14a5 0x1fe2269c1af03f5 0x532276c32f184a) (w 0x9417f452f80ba 0x19460b987da8c4f 0x39a335c1b110a5 0x2b82338c003000e))) (q (q (w 0x1a0e0ce84cb04ee 0x1d1e08387470129 0x252438c2e707c5 0xd6427b48998292) (w 0x171c15588a49167 0x3ec35c814c914b 0x13f451c46b981f2 0x24ee0038bae917b)) (q (w 0x1840a680ff0129 0x5ec01d873e928f 0x255e4e4848092ab 0x206a2efc1e70bbd) (w 0x1e143e7495592aa 0x26d647884429337 0x1f424dfc1a30969 0x11742de43338666)))) (q (q (q (w 0x22ec63249df94a6 0xec0bc872c93f7 0x2dc4299870b042e 0x1f4417c890309aa) (w 0x85c01d817c82f3 0x206426a8b710a66 0x240c0bc85d30ba2 0x19c03a866082f3)) (q (w 0x19c03a896a82fb 0x1aa626a86a892d7 0x308c507c4250381 0x1f442e888190a2a) (w 0x284e48188c302f2 0x285e17384ad1689 0x1cb450980ef0575 0xbe42e98515141e))) (q (q (w 0x240c46181791426 0xbe626a86d882f3 0xbe423d847f0c35 0x11fc35186a885f3) (w 0x14dc1c986928ba7 0xbe42e9859f0362 0x5e406584d50a76 0x12045b6870a8ba7)) (q (w 0x5843a6846102d2 0x104c0bc89950aee 0x2de43c1461b8ba6 0x133c197863317f6) (w 0xaf424787d70242 0x13f428982a31162 0x54c2b8842f0a1a 0x4844e146938f9e))))) (q (q (q (q (w 0x16dc2dd85131162 0x290c45846d98f9e 0xd4c4ef81bf0546 0x1f5424287d70a26) (w 0x164c2a184830da2 0x23c44a086d90ab6 0x1e1433a866d0bce 0x1d3434987db0742)) (q (w 0x11ec4c7842102c2 0x104c1d5861b07f2 0x11c43e680c70ba6 0x12020b0c1790f9e) (w 0x1f5c28984f3069e 0xb941d0869d090a 0x13643ed8491118a 0x26c2ad8571096e))) (q (q (w 0x167c20987d5168a 0x9f40e0877f132a 0x1f340b0872d0856 0x26e0bc87cf08e2) (w 0xb7c171838713ad 0xf6312803c82c3 0x22d41d5c2e71721 0x1b34259800f06e6)) (q (w 0x150c0d48217114e 0x12441d08c1d0996 0x120c01e8a590fb6 0x1f34287816114a6) (w 0x7a40bc87cf08e2 0x1e32209c09b08f2 0x1a7436785870ce6 0x285c3ea84850a86)))) (q (q (q (w 0x11c43e683a1147e 0x2a6a2c3c1790f9e 0x12dc26587d5168a 0x1f6c24983a10b0e) (w 0x11c43e682e10aea 0x7a43ee81790f9e 0x104c3eb809b08f2 0x26c23c81770ab6)) (q (w 0x12040bc417782f2 0x48408a856e8827 0x104c50b8a268adf 0x139424188b508e2) (w 0xcbc2db84fd12ce 0x11e40bb89630fae 0x5e43e7809b03d2 0x7ec60a800e8b0f))) (q (q (w 0x132c0da81af0faa 0x259c27481bf0b0e 0x13f423887cd116a 0x258c3eb832f0b6e) (w 0x26c0f4847902ee 0x1c2a2c3c1790f9e 0x22dc1b9839314fe 0x120c27286b70826)) (q (w 0xe641d087db0aa6 0x15bc2c3867f0886 0x16ec27e87d7065e 0x1f340bb85b712c6) (w 0x7a40bc87cf08e2 0x5de04d847911ee 0x6cc0d880a50829 0x231423e84d70a6e))))))) (q (q (q (q (q (q (w 0x5e40bb846108b2 0x5de04d847903d2 0x145410d89c91099 0x11e40f485310a6e) (w 0x5e40bb847f0136 0x29c451d87da8827 0x318427e87d7091e 0x6d43ea898913ae)) (q (w 0x11fc20984cb09ae 0x7a423c817707f2 0x1f3c23887cd0136 0xe84221409b82f2) (w 0x58e0b1874c82ef 0xb842428a4d1065 0xe84249857b0d66 0xcbc3ff855b0a76))) (q (q (w 0x161e0b7871e8827 0xb9426b8b4f0436 0x203c20988450aea 0x145428782f915fa) (w 0x13f42e885cd08e2 0x28fa209c5bb0b7a 0x1acc242882f099e 0x20dc24982df065e)) (q (w 0x20fc1d084fd0a2e 0x5ac39e45d38ff6 0x13642cf827d0c37 0x174c289898f05ca) (w 0x11e4405842f0aee 0x16f42dd855b0826 0x118404d85d108e2 0x10ac30d441382f2)))) (q (q (q (w 0x24b43d685f90ba7 0x4842ad8571107e 0x2652336c80b0f86 0x174423c866d0ba6) (w 0x5e423880150136 0x174e23f899488f3 0x303c474466d8d52 0x2e943d8807101aa)) (q (w 0x85c51e818b032a 0x2bf41978633001e 0x18ce27e81210cda 0x92a336c2f90f8d) (w 0x16dc336863305f2 0x11c400a85d112c6 0x5e404d85cd08f2 0x18ce21581c08497))) (q (q (w 0x14c4299847f1505 0xe4c2c3466d89aa 0x161e2e681b50a6a 0x21145cd892d0f61) (w 0x26740d481b10aea 0x4842c385310a66 0x16cc17c880f0f8e 0x5423c824b0ab6)) (q (w 0x11c420982a3057a 0x5e4230809b0b9a 0x104e0b287608497 0x26c0bc82f90b9a) (w 0x5943ae44798496 0x174412584790b0f 0x5943b1424b8136 0x11e6125809b0b8e))))) (q (q (q (q (w 0x17444218393076d 0x1e5c50884810b8e 0x174442184650a76 0x171c0bc824b03d2) (w 0x1d0a232c4790136 0x1194215847982d6 0x26c2e3824b03d2 0x804007409b82f2)) (q (w 0x7a615e84a882f3 0x1f62125c78f160d 0x15c574446582d6 0xaec60d45cd800e) (w 0x19fe1d0843e8ba3 0x21aa349c3a107c9 0xd3c529469d8136 0x6541dc46a989e6))) (q (q (w 0xc4c25646b384f2 0xbb425146b7947e 0x1b3606b8c7285db 0x29ba367ca110901) (w 0x83c29346d1880a 0x45e2298116841f 0x28a236ccb0f1719 0x26c4ec478f8136)) (q (w 0x229a461c8f1114f 0x26c43248e99282 0x240e04d89ea91ef 0x23da496c09b13c5) (w 0x27d44c749638ce6 0x299a4efc59d08f6 0xf741b849f58316 0x110a509c8b702be)))) (q (q (q (w 0xcbc1d088c39186 0x13b6276836c944f 0x2ed251bc3a117e9 0x11442278443019a) (w 0x23cc17882e911e2 0x33619786e313b2 0x28e624d849513c5 0x13ae0c1818709d5)) (q (w 0x1b8c51c82d30199 0x27644b784eb0742 0x1d40af40cd865e 0x57c1b483e489d7) (w 0x1242523c4431473 0x245b188bb0dfa 0x85456d895303f2 0x167a0fcc01503aa))) (q (q (w 0x24a144c2650512 0x26a2525c0790056 0x2e9c00480310372 0x292c45d853711d6) (w 0xce63e683390432 0x7ec1b081d50a31 0xaf401881af012a 0xce43e681650ea2)) (q (w 0xce610c85370a6a 0x5419c83930fe5 0x1fce0b587cc8673 0x14da19cc3390e62) (w 0xce401d83930372 0x1f32526c7f30e62 0xc404a4a6582ca 0x28444ab4a6f80ba)))))) (q (q (q (q (q (w 0x24404983610066 0x29c4537808094e3 0xd844e44a7f8076 0xac00e8095021a) (w 0xe4c29a8a7114fe 0x293453287510076 0x86c19c87f30e62 0x17c62f8815e8673)) (q (w 0x2e9c0a58085020d 0x1fce4cc89ca810b 0x13fc0878b49037e 0x21415e88010062) (w 0x5404d83390ff6 0x2722042ca650ea2 0x2124ccc47b18da 0x2040fc87f9065e))) (q (q (w 0x1cc400480bb0fe2 0x1f34532875102d6 0x7e622f8c6c810b 0x284423e821518dd) (w 0x2e9c0834a4d829a 0x29c650881490066 0x22c0ff81ab021d 0x29345388957042a)) (q (w 0x7e44cc8085002a 0x5ac39880090176 0x293653287510f9a 0x232425989a50f41) (w 0x9a40dc81ab04ee 0xe3c04582ff021e 0x7e40a789570546 0x204c08348c98176)))) (q (q (q (w 0x232450881490066 0x2ec4cc80150136 0x1d440b587310012 0x1d43fd820914ca) (w 0xce43e68a4d0f0e 0x53423e8c289193 0x2ec4cc80851192 0x1cc453287510012)) (q (w 0x43a042c7cd02d6 0x11f40198a6f0362 0x1cc44cc814d1422 0x29943a8805d02d6) (w 0x1b1c3fb48c98f9a 0x9943ff88d30966 0xfe435c842b1356 0x13c14f81470902))) (q (q (w 0x6d40d981b1011e 0x2f45b68a6f0352 0x1fec042805d1192 0x1d4400a809b0672) (w 0x1f340b5873114ca 0x1e8446887f6809f 0x2160da8b610966 0x19c04d84810202)) (q (w 0x254101801f0042 0xac04780790f0e 0x5ac39880bd16da 0x13c53287510f9a) (w 0x309c0d8810c828f 0x23c04a801d028e 0x2f45b6804f0056 0x1d443e6816b0e62))))) (q (q (q (q (w 0x5144ab414794ca 0x2f45b6814700c2 0x5ac3988a650ea2 0x63c57b41478f9a) (w 0x82423e87f7029e 0x6e43c380930966 0x12f40be87a10362 0x8c012801d01b6)) (q (w 0x2664087810704d2 0x1cc4027802b028e 0x26c19c87fb02d6 0x13e53287510f9a) (w 0x7433080750131 0x43c08380c30046 0xac088809b08fe 0x22ec3e6816b0e62))) (q (q (w 0x545328751009e 0x740d88104828f 0x255c030808f012a 0x5ac398802b028e) (w 0x1d4402788bb0f9a 0x23a0a3c01514ca 0x11f40a08107003a 0x1cc40158147184e)) (q (w 0x13c45d87cd02d6 0x51e00a8a650ea2 0x80c08080850f0d 0x19c03c8021003e) (w 0x2db404780950902 0x51c05e8139027a 0x22ec0b587310056 0x1f3400a809b009e)))) (q (q (q (w 0x1f3461a8a650ea2 0x1c3c0b787cc809f 0x179447b404f809e 0x1841c58094810b) (w 0x4f601082fe8273 0x28020a3c03b0861 0x234219cc4ff0b86 0x12e44e646618136)) (q (w 0x12c4189813c8d73 0x132c0cc85d703fe 0x1d4619787f28963 0x94a3c3c2830a6d) (w 0x26c2df42539122 0x1fce565879c8f43 0x57a3ffc9151385 0xe84493489193fe))) (q (q (w 0x23263d787a30f56 0x7d40fb81670325 0x64e4ed87d482cf 0x17d2469c09b112d) (w 0x128c41749158aba 0x26662468a56924f 0x1f624d2c40510ed 0x1f62500c75d02ca)) (q (w 0x1dc526c71b02de 0x6540e9820114cb 0x1e40b7871a94df 0x29bc1188009097a) (w 0x29be0ca8bf70fb2 0x99a232c4650e79 0x1192537c19514de 0x29fe12f8a7184ee)))))))) (q (q (q (q (q (q (w 0x29fc0d088bb1401 0x29942fd4a7f8542 0x29bc53f825d0402 0x80402685fa94cb) (w 0x123c4d745fb84ba 0x75413881a30f12 0x36c2324a7f83a6 0x29c40e9825f1602)) (q (w 0x1192538ca6514de 0x29c40d0800901ae 0x29965328a6f03a6 0x1f5a537c0cd1015) (w 0xf8a538c75b02ca 0x245a541c78d13fe 0x2864590818d0616 0x9c4081874910da))) (q (q (w 0x219433981650e96 0x217c62781810316 0x3543ce418d912e 0x1ed408a827102be) (w 0x6343b04a9b8e9a 0x62c0e48a9b02ca 0x22240fa81f31136 0x63604d85bf0c2e)) (q (w 0x29c20e4c4130fb9 0x2dec027818d831a 0x202c09087c28827 0x184604d86109137) (w 0x25ca54dc55d0a89 0x8a451449738136 0x2b2e10b8ada957b 0x1c642a4848317c5)))) (q (q (q (w 0x1c841d080cd11d2 0x11c415e87110e1e 0x26c300889d0e02 0x9c438e821f0e16) (w 0x1bfa474c19504be 0x244468acf82d6 0x1c2c12f823111d2 0x9dc56748e9832a)) (q (w 0x15aa474c8e90e16 0xaac50f85ab0782 0x21122b5c86b0dce 0x170c2e0883f0196) (w 0x2b860d6808c8197 0x222a56ec34f15b9 0x2bae0ea81fd0352 0x1dc56d849116c5))) (q (q (w 0x2bde57581d5042a 0x52a57ec0511751 0x10a428f4b018252 0x11844014b078846) (w 0x1c4258bcb7b16b6 0x2c5e0b78b1711be 0x1f7a58fcb31103d 0x2cbe3908b2582de)) (q (w 0x2dc620b8c4d01cd 0x8cc35d81b50d65 0x2f6c0a34b7584b6 0xe0445e414787de) (w 0x10c621888c50b7a 0xf34218842706e9 0x167c2cd86bb14ca 0x29f40da821711d2))))) (q (q (q (q (w 0x1834101809b0526 0x36c5b082330dd2 0x10c612d88f901c6 0x23e4306c0e308e5) (w 0x1ba44c788fc8dd3 0x2ada374c25b05be 0x1d420a815f057a 0x26c432800f0bca)) (q (w 0x103e20782e3017e 0xa4c27a8a450921 0x15dc17285130b7a 0x231417c840f13be) (w 0x36c12e80c30462 0x103e119825b004a 0x1aa245ec77114d1 0x22f404988fd9252))) (q (q (w 0x295c2df81bf0c2e 0x6d426784d50922 0x3c04d82330d76 0x1ba42078b610032) (w 0x103e47c825b0862 0xdcc2a38b19121d 0xfe42ce84810ab6 0x274c406454791b6)) (q (w 0x28442a388311072 0x22dc03a8415009e 0x219400789411196 0x12d404d88a7112e) (w 0x8cc10f840f0926 0x38c06d825d0186 0x10c412d88f9004a 0x26c50240e38dd2)))) (q (q (q (w 0x23e4071860c881f 0x10c648d881481c7 0x1a4a2a3c16b0e75 0x5ac3ef460d85de) (w 0x1ba64cd87cc8d27 0xaf420a48158fb6 0x22ca48dc5bd11f3 0xbe459148b3869e)) (q (w 0xe2c29c42f98436 0x3ec4c580390a2a 0x166c17c81bd0646 0xc12e84d516a2) (w 0x39a01cc25b01c6 0x1aea07dc411084a 0x96c119803909aa 0x281448783e08073))) (q (q (w 0x232c191c04f05f3 0x23da1c5c09b112e 0x11c41564425898e 0x38c00180e7098f) (w 0x23ac25445398462 0x7a400780e3121f 0x38a4c5c00f16ea 0x262c215800f0b72)) (q (w 0x6ec05245398a72 0x313421585770b3e 0xd8428b45b9882a 0x118409585bd02a2) (w 0xe407185b915e2 0x29ac240498b84b6 0x54402f805d01f6 0x17e001812b1422)))))) (q (q (q (q (q (w 0x1054626842b18cd 0x1aec26c81bb00be 0x38c11882331316 0x7ac2a5825b0072) (w 0xfd425a405f8a72 0x1a8e3518b7081f7 0x1aee42182090fbd 0x166c1e58321028d)) (q (w 0x51e00183eb0b3a 0x14e4190c1eb0a95 0x22dc1948b268797 0x22404588f700b2) (w 0x29ac23880e7021e 0xa540a3848106e6 0x14e40f5805f0526 0x2f741e982e30072))) (q (q (w 0xc1e586a30b3a 0x96c119823101c6 0xe415e85b88073 0xe612d805f0796) (w 0x12a4591812b0a5d 0x17e0f287d480b3 0x1432044c1d91669 0xe041b740e388da)) (q (w 0xa5613d88ae828f 0xc1e183830b0a45 0x5321e5c1951479 0x32c423452f8222) (w 0x14e601c82648197 0x166e0138025133d 0xeea0f8c09b03e1 0x101443643bb803e)))) (q (q (q (w 0x18963128b4e8b73 0x14da29cc53904bd 0x9e429c46a389aa 0x22240af48af8336) (w 0x58a33ac6751317 0xb8c1cf41638e02 0x1c062b88552873f 0x38a2e8c0ef0ba1)) (q (w 0xb8c09140e38146 0x1a0e10d86828247 0x17ca2e6c0550b99 0xa642fd45f3816e) (w 0x266e2158b068bf7 0x221a2e1c5c30c89 0xb8418c46458b92 0xf5e1eb8a828633))) (q (q (w 0x30f2258c2170961 0x172c15848878b92 0x274e58b87ce8563 0x1b1a522c1d503f9) (w 0x170448a45c98b92 0x171e2e38a1e8b83 0x142a18cc3910631 0xb7c26d43918136)) (q (w 0x182e3058bfa8a17 0x13b41b788cf0fe1 0x1b1e4f888dc89db 0x1fec450c8a11395) (w 0x22dc27648cf905e 0x22dc58c491590ca 0x2baa534c8f7143f 0x2ae2535cb6312b6))))) (q (q (q (q (w 0x26e41724a838996 0x28f45cc8515113e 0x14cc26282f705f6 0x132c10b89050332) (w 0x26e60448b62898b 0x2ade28886a91311 0x266457e804b0119 0x185c0fb81bf0f26)) (q (w 0xe5403a836f0cc6 0x6a417385d706e6 0x2d1c36f818b035a 0xb84541800f0996) (w 0x2b5428d82e308e2 0x146a2ebc2e314a6 0x26661718a5315aa 0xfda190c4710641))) (q (q (w 0xee4004825b0042 0x85c0ca893d03fe 0x17cc1d68321001e 0x28ec17083c70bae) (w 0x53c20a43219332 0xa7a541c2991333 0x2a0c578ca5712b2 0x2bf6535803b1507)) (q (w 0xc18080e507ed 0xec57e829314ae 0x17cc1908b0314d6 0xb8405184710bae) (w 0x154c1e983c71476 0x241c40e4321875a 0x241e3d285d78e6a 0x8401384bd0215)))) (w 0x2bf606e83f70036 0x74c30081a91671 0x2bf402c8008960f 0x2c5e23885f30076))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(7,1425454),(9,7708172398800220013494626989596701),(10,14362820694),(11,8560262142083443318919),(28,1121499123834839191),(29,15033811097),(30,9335137998014946902220),(39,1753174),(44,1008927275360616587),(47,15436218470),(53,1278049),(54,1558304301452582941),(56,1099011914909302966),(62,11678122127),(63,117659959230615),(66,287),(68,9298240006267967332491),(75,9335151511563212128460),(76,70370489188366),(77,129),(78,104584701487576381735501911),(81,16309264599),(82,7969948304129068834952),(92,9664413761),(100,9298240006267967611082),(101,1135040162104877170),(102,4722929496052166516823),(104,127008022913177),(112,7932924208295196278922),(113,134156727894237),(116,1657393389933232205),(117,562985691509047338),(125,1040455773166289047),(129,9150404801458388541468),(137,10469466139),(139,8965694149300729634845),(140,14351864159359312551942),(142,8154397742011788673160),(145,9335147007963584798933),(146,13208413754460270772311),(147,27202970889757340920266758),(151,12483526811),(152,111829881506892948152139803),(156,8892253978219175354504),(157,1094496219781619895),(158,117661167575183),(159,138554573062273),(161,136904701427887),(163,1504264402646474766),(169,1139547611231781084),(174,1121528813937426640),(176,139104395993293),(177,1278096),(179,747788327911460538984306098190),(186,128653330300993),(187,12765664862997775466522),(188,93469629595694),(190,12416499727),(196,1805998429646979106),(198,2765623197962095648077575222174873820256919566),(201,108207346902780901425987648),(210,1040455773166362759),(224,136905372663961),(225,8966176093294126874824),(228,16644276344),(230,9298240005718076661856),(231,5111781311830288920194593298546779),(232,623995835472481667524687380634),(241,1085496716571312273),(242,126453501706305),(244,139103254847675),(246,15503999161),(247,3288653839),(248,35738154893360),(252,8301958157414907936913),(258,995412625906122888),(259,1612345298024849446),(263,111225898279994890608189457),(264,12483043386),(265,828762948696744074),(275,1396214296614469687),(277,2292159900726657648031019934302214),(278,11289668611578937106450),(279,1094492921112518839),(290,511805950012342414503419243233543486767170),(291,846779546229506194),(293,136351656902713),(294,12766227891567956033595),(295,102264245592122),(297,576491542320398374),(305,123709554401361),(312,1094477526137757862),(321,132505379938449),(322,76473598089726430331855014),(323,9003105611335123452051),(324,75264192524140601371189414),(328,72544035498877165318299690),(330,1121523865665069209),(338,13651108582384393183282),(339,111829881506892948957519927),(340,11585037196439035723823),(342,1835160),(343,1360149214235320362),(344,4612231016111888146524),(349,1245281),(353,1080990361923018823),(357,1040432681274704047),(359,3320792277422692532268),(366,14794739153262386675778),(373,102266997989527),(374,13208337187768711700553),(377,747778653221185014048957448206),(378,15033811041),(380,103372086837080758806044694),(387,13577380161132188737607),(394,7416487435122425118868),(396,8892303533211192443025),(397,1135044011537080521),(400,1094503917235658965),(401,103372086837128040490401814),(409,15032909871),(410,116560246276245),(411,100957481266341228285886534),(412,563013732679901244),(416,13356005721448725102683),(420,4722884453457749278807),(422,129661279064764051601571852),(425,129207784546474),(431,8966176092743229956249),(434,1761436),(442,15033630864),(444,6936682921528885657740),(446,1094478076094898315),(453,1089997568022872086),(456,1035927974148694058),(463,1085496718383653069),(467,12483526714),(468,12470404365078758055954),(469,183631797157935),(475,138548129792065),(476,828762948562706598),(477,1094477526070321287),(481,14564352151),(482,69521499588924903080189994),(483,133605831123122),(485,1053944579668443311),(488,138550948364315),(491,12618392664777339625542),(501,134706416558269),(511,12215091254),(515,139104933011672),(516,9298212957725321977899),(519,56630755123222),(520,136903762043084),(521,337600488032556663782955568455574995984398),(522,1278104),(525,166029477404710),(526,119311441690777),(530,48384350666774),(534,247613398103517356855681761295),(535,1139547611231649980),(536,8634112177563386011744),(547,1288079525166833686),(548,136905506881749),(550,1058470170803527819),(561,16912711804),(562,16107372656),(563,11745239175),(564,972878686863958166),(565,104580717175522187203534930),(566,133605831188693),(572,138548666662977),(579,194620672491619),(580,194621209362531),(581,194621209395299),(587,36271648864101102147436578),(592,4722884429816101527578),(594,1008903083084841096),(596,1835164),(597,8597223194669492920498),(600,1085494518957654191),(605,15033835695),(606,101716570980494),(608,7627077366491404415415201427030088),(609,8892389117548709028049),(610,8966203115991402733743),(611,1761432),(612,1085494517279613073),(617,128104917229738),(624,63145347830456800377835441619514777626),(629,157233317101590),(630,12323479010008984322062),(636,9335174031210683580598),(640,153825742750172195952898288657786420150278),(641,1094498417932353582),(645,1117024664621465805),(646,1099011914909532372),(655,76473708765686172778922184),(662,130307833077937),(663,990878239617548315),(668,1121499123901980838),(670,123616834470152191827386402),(675,128653061865537),(677,1835182),(680,118759537975446),(688,102265050841115),(690,757657087291571744494617780242),(693,7545373322991838050063339166851124),(694,13724936101522781667380),(695,851248505401376795),(706,63145794043468081231188187460934246448),(707,131951865233473),(717,1094484123408851079),(728,8965964399368870273158),(730,13624279181),(732,4722911475605000618009),(735,3539072),(736,563016481593196636),(737,563013732679901276),(739,563009333223759931),(740,544997684231733304),(742,1089982722804727947),(743,133605495578802),(744,1835033),(745,136905574064337),(746,14351864145614343323654),(747,74961665642069549258301490),(748,1747451634491162658),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887045795744981026),(752,3449143),(753,13614273622888107409456),(754,3514655),(755,3547451),(756,111829881547431942942285874),(758,8523413693229625106566),(759,2547999),(760,166577756618766),(761,8486475169636828995731),(762,576529479565672540),(763,3350817),(764,1139547609419432119),(765,6899906540717217112215),(766,3187043),(767,1819509228529090594),(768,846779546028261515),(769,1089974476467519658),(770,127008761127095),(771,576510784109502514),(772,166029410197518),(773,9335174031210482294982),(774,12618090917005437362198),(775,972878684850651281),(776,58830449360938),(777,576522881690107921),(779,3547439),(780,576522881690099729),(781,131951596798017),(784,4722884455657577725994),(785,8966135548799832473751),(786,1085491219483164848),(787,117661167575191),(788,576493741612089370),(789,3547447),(790,1558366973212573755),(791,576493741612023834),(792,13355929156955450859567),(793,136905372737689),(794,132505983910093),(795,14020088512500852293692),(796,13208332681419566800943),(797,11806479192865622130736),(799,139102985822269),(800,3547457),(801,9298244509318174605513),(802,544997684231667760),(803,2434178864865653283477311055216692),(804,1139543212648317132),(805,3285347),(806,127008761110705),(807,15052993570294320398402),(808,16241279073),(809,114856808354456190638047291),(810,136354475212865),(812,3285353),(813,14942313105852063088706),(814,563012083009585200),(815,8929061901822569136274),(816,463901001410535438),(819,9298280542513307295960),(821,1089973376687415471),(822,136905372827873),(823,1094498968628002933),(824,117657945956491),(825,3514711),(826,188567989174286),(828,96768432914478),(829,9187564043226314358984),(830,1103452285570842680),(831,12765664863547799822362),(832,3514715),(833,1085494516071473297),(835,1121529913046393045),(837,1540294300318351379),(838,1139544861915750605),(839,66498742205441671552974988),(840,1090000867430719627),(841,16912449561),(842,8523350641186648252554),(845,3023207),(846,413),(847,116560246309013),(848,136355885326525),(849,136905372598448),(851,309521584144435491191459954722),(852,129758144512209),(853,297139463225707137219013705794),(854,9150639029324163661929),(855,10201284673),(856,16175071409),(857,136901480022191),(858,1053945679448522926),(859,1044962122311319761),(860,4612231016111888195664),(861,1135039055814598703),(863,13651153631026661179442),(864,11585037196439035527179),(865,109416420453971355838570524),(866,1040428282691068039),(867,4722875446258225520654),(868,1053908840372183095),(869,977391632407462054),(870,127005875183763),(871,1013428677374443677),(872,1540297598853333017),(874,1094478076094660755),(876,1040455773099253926),(878,1013430876934668433),(879,1094503917638443206),(880,299616552525258930575983132742),(881,4722776358269995270214),(882,16107962480),(884,12618536779965415292950),(885,7626800096939074717809861051875424),(886,16644833400),(887,1657386792259166225),(888,4722848424660730306640),(889,101167352135815),(890,563013731606028348),(891,13872496542762679066649),(892,9298276039463033012434),(893,576509136654090262),(894,1094477525197996179),(896,1139547611231699154),(898,76171514204273961841959128),(905,73450877460084016599351430),(915,9335169527061703000269),(931,547222695745580433061920735368),(936,576520133112717354),(946,136904768684185),(950,972878135094837393),(952,131951059410991),(959,136904701575321),(960,9335169527061636006076),(962,12618090910408166268950),(963,1085495067773632657),(964,116009685147786),(965,91280799156778150899605518),(966,12618090910408166268998),(967,32438948806682),(968,1058448728716075162),(969,1094503917571096746),(971,9298280542513911234761),(972,83568722632727),(976,432),(987,9150548933144977547322),(1017,13577884602226021564470),(1023,12766236898765532823578),(1033,103366643605651),(1034,12618662935180807241750),(1061,13577348635934797389872),(1062,10201727040),(1063,111225898316026437949849648),(1064,1085463728604979342),(1065,1089973376754573487),(1066,9335137992517053186201),(1067,9150621011627119288416),(1068,4722911482203815600184),(1069,517249969361711970492114158092102511591458),(1070,8633859946850014077069),(1071,3449209),(1072,132506923434189),(1073,36574286196931022469922886),(1074,3506304),(1075,2842752),(1076,2351232),(1077,3383424),(1078,576527279736946744),(1079,113643749955257344492838937),(1080,1540340479873966102),(1081,247615514018863101733507317766),(1082,1504255606821888014),(1083,576527280542253112),(1084,3481959),(1085,15705309290),(1086,102816619348115),(1087,12282380438),(1088,544999334170386520),(1089,8892375605098747134086),(1090,576522881690370096),(1091,7627097172625338603273428251639856),(1092,3547423),(1093,1058448728514674830),(1094,828762948495417479),(1095,1094478076094898346),(1096,10552501480543718948878),(1097,157240564826126),(1098,129758144512221),(1099,3440768),(1100,66800826230520022209536136),(1101,131953878499355),(1102,15033565249),(1103,1094477525801844870),(1104,576517382991380494),(1105,576491542320398361),(1106,20771641885506027784754795814830170146),(1107,416),(1108,2028478672963555933725056765018140),(1109,1044962122311065775),(1110,1121523864993988761),(1111,136901748514951),(1112,851266649557827642),(1113,129206643695786),(1114,3481935),(1115,3514703),(1116,31133049948863736691679246),(1117,102814874558598),(1118,1360219038525284394),(1119,3416379),(1120,10470228112),(1121,50033282596890),(1122,139103322218696),(1123,3481903),(1124,104581012674739473236803610),(1125,3449175),(1126,38690090862199362336251929),(1127,72544035642992353394425870),(1128,4722830383871055749134),(1129,420),(1130,1040432131183337622),(1131,3416445),(1132,1117015865104793657),(1133,12618608837559453409302),(1134,12322934004626560786446),(1135,76473745672679621185970321),(1136,136904701657304),(1137,8634040080387332194393),(1138,1058448728581857446),(1139,1062978718233223343),(1140,842273747377455120),(1141,846779546028187787),(1142,1094504467595583658),(1143,118209782341785),(1144,3416411),(1145,576519582350270546),(1146,1094503917571162290),(1147,428),(1148,139100906021016),(1149,14429905049),(1150,1135039063265132753),(1151,138555109933185),(1152,136355549806721),(1153,30790016974870),(1154,132506654916783),(1155,74961665777190734366769202),(1156,8486466127797655748697),(1157,1044962120432017583),(1158,1040432130981970062),(1159,1008909683174793355),(1160,1134992872366907451),(1161,963886328935800966),(1162,8634112172066700132366),(1163,2028466291749516060052333485178886),(1164,13208413754460270542886),(1165,1139540462862295192),(1166,842269899086766219),(1167,8892267492866079768721),(1168,842274297670213779),(1169,132505715417264),(1170,3481969),(1171,108207716328554185647472710),(1172,138554573168849),(1173,3449203),(1174,63779392733266),(1175,792727552393306248),(1176,1414224295265525786),(1177,1135039612953886896),(1178,1135039612953501872),(1179,1414199006430904349),(1180,16624574905800796888285198),(1181,96768768565387),(1182,132503433502859),(1183,1558304301049856059),(1184,3416435),(1185,11142315338119445266446),(1186,1117021357562339383),(1187,4462667441652123926058495919726737),(1188,127558852329543),(1189,136349642858551),(1190,9150639005139001606187),(1191,2535600816102142132265419658395682),(1192,1008875042450677819),(1193,1058442681200550027),(1194,1089994266803847233),(1195,1013430876397731993),(1196,129207784136843),(1197,129207784038539),(1198,133603213631638),(1199,9298149907332754260108),(1200,188022327369750),(1201,343),(1202,136355885498585),(1203,3481963),(1204,11585073225236054728730),(1205,11812519951),(1206,139104597278829),(1207,3416427),(1208,139102985756733),(1209,481918149437308975),(1210,576487143736950798),(1211,132506722107501),(1212,1612416766616289350),(1213,905332938857906342),(1214,1080959577744744497),(1215,8965964399369407144070),(1216,14020088508102268911676),(1217,1761454),(1218,968374537145409671),(1219,3449191),(1220,16175169744),(1221,238046012424206),(1222,123157047533703),(1223,136904298930380),(1224,9298280542513307254996),(1225,113643749955257344492765209),(1226,16712106200),(1227,16711876785),(1228,990895282450530452),(1229,9335142501614574313625),(1230,132506252378321),(1231,1094477526070509718),(1232,1094477526070542490),(1233,9335169527061367455961),(1234,4722911482202070384665),(1235,116561923940489),(1236,6789108968389319221384),(1237,119311374540934),(1238,118209782145162),(1239,1094498968359362743),(1240,563016481593032760),(1241,576511335945879578),(1242,1878051077896093722),(1243,563003285842837578),(1244,9298240006267967332527),(1245,127007620407462),(1246,1099011915513651410),(1247,1040455772025577647),(1248,15435874401),(1249,1558374119434092570),(1250,13356005721448725102666),(1251,8633918497494601515146),(1252,123709622419609),(1253,3473536),(1254,563012083009781840),(1255,132505110650929),(1256,203417369329699),(1257,9335174032309523521626),(1258,511845830827585578781057061702583154311216),(1259,1139543211104665800),(1260,3408000),(1261,13208413754460270772294),(1262,1099011914909311159),(1263,9335174031760439386296),(1264,7969961800084342595720),(1265,576524531696156754),(1266,15503999174),(1267,133606435250374),(1268,132503433502890),(1269,576491542320398358),(1270,13208918158718316372055),(1271,14942272563556993163270),(1272,2744448),(1273,70373710807054),(1274,166037463359530),(1275,12214607926),(1276,32040297801453765893636102),(1277,8966176069101917806726),(1278,1292563883072307222),(1279,117659958722583),(1280,16107405424),(1281,100616455266454),(1282,576517383058546710),(1283,8966176068551893532811),(1284,12282175623),(1285,9298226493270062104711),(1286,132506655146167),(1287,136905372565657),(1288,123709890822301),(1289,129667846083137943130816526),(1290,247615514018863101733507391494),(1291,1044959372725772352),(1292,576509136654090295),(1293,157231907782663),(1294,133605830647955),(1295,1932100870829899790),(1296,76171477315285565692346578),(1297,1022387491137445958),(1298,100617193570454),(1299,517972787127312410),(1300,576493191252230170),(1301,9335169527061367455956),(1302,13577744960948678787176),(1303,131951059804241),(1304,1396163716999209010),(1305,128105454166166),(1306,123709823778905),(1307,4722888963654446407730),(1308,103373709506519208892252182),(1309,133605831155925),(1310,1053944579198673062),(1311,1044962122311319752),(1312,1040455773099458665),(1313,1414180314800414762),(1314,1058448728581857422),(1315,856757880895007686586844528662),(1316,136905574211810),(1317,7674638264415126954119),(1318,16107307120),(1319,13873000952519625441368),(1320,1558296054712582203),(1321,129758144512204),(1322,1878059874593161275),(1323,129207784259722),(1324,1139544312227045589),(1325,1094498968694833299),(1326,1094498968694874259),(1327,70374113460238),(1328,1504258906229702730),(1329,851278747542053002),(1330,1080966727188471920),(1331,166029410254886),(1332,56630687957006),(1333,129207784399023),(1334,1540287703315832914),(1335,72540272106373802984562775),(1336,15704752234),(1337,136904768684215),(1338,1058449279075868826),(1339,1089998118584795319),(1340,1094503917571219669),(1341,8633913992245169733770),(1342,100617059180686),(1343,73449143452635238231269527),(1344,8117337594290481823883),(1345,581900130890351127729458577556),(1346,15089999657227778498594),(1347,15503999047),(1348,1612345848116297815),(1349,1094498968627724434),(1350,2028456387322249135360833805762570),(1351,1558314197728321565),(1352,70374113493006),(1353,128654538793103),(1354,4722884447410435317786),(1355,100617059221646),(1356,2028466291749516060051783729364998),(1357,13651153631026661310514),(1358,972878135094853777),(1359,17780452892580513814275794922415415330),(1360,1135039063265132748),(1361,8634116660276386717862),(1362,103366642786331),(1363,9187564045425740357849),(1364,792729753094414482),(1365,1932092624492707862),(1366,2028466291749552949036331521163270),(1367,247615514129584100224161562642),(1368,62871669594184056575180936),(1369,309519165997517732023196090402),(1370,1558314196654506013),(1371,132506923581645),(1372,127558852821167),(1373,8117522258917835604108),(1374,4722884429266077171738),(1375,183623811153947),(1376,990895282651816076),(1377,76171292834334579537576138),(1378,8966176092743431536844),(1379,114852675792886373922201692),(1380,1085494518957662409),(1381,132506654728362),(1382,76171477315286115515269330),(1383,83572547919888),(1384,12619077197077225750535),(1385,1094504467595583690),(1386,1139544311555875029),(1387,127005942538390),(1388,183624683593798),(1389,127005405601962),(1390,923349533773119624),(1391,1630361895557636173),(1392,792725353370075276),(1393,127008761258150),(1394,2028448957264014187361744988528646),(1395,1094504467595583709),(1396,8929066404872709161106),(1397,129205167054990),(1398,9187564043226314383574),(1399,9335174031210079502548),(1400,1058470169864003754),(1401,103366643761299),(1402,66498447057536491931697290),(1403,1090000314990715025),(1404,65289816381322892860866696),(1405,1135044011537137876),(1406,65289927304993809825431687),(1407,896344759033901351275193958474),(1408,6936818031166705787020),(1409,8966135548799832473746),(1410,1040432681274695830),(1411,103366643802251),(1412,111829918476942290041921591),(1413,11437499272096421175334),(1414,9335119933581074186256),(1415,1040455773099180175),(1416,8486511180284925698087),(1417,11585118260682304167978),(1418,49481848905753),(1419,38219767543784219196099620152741666964),(1420,1504258906229702670),(1421,569517102982069618609310728327),(1422,12766281934764289785882),(1423,100954604105709179537801230),(1424,1540279456911474743),(1425,1835152),(1426,16912449553),(1428,138548666663009),(1429,100065759469622),(1430,126458870825062),(1431,16912613500),(1432,1504264404458881038),(1433,100954161410866409458188302),(1434,1135039063265132714),(1435,1612345848116207654),(1436,846779546095444138),(1437,8634121186418619629703),(1438,824256600088977543),(1439,1135043461848514738),(1440,136355549028477),(1441,1040455773099180166),(1442,126458199072832),(1443,1094503917638443174),(1444,12416573610),(1445,1558296054712647739),(1446,121510397894802),(1447,1085495068646342832),(1449,1504261105521393734),(1450,1504261105521393678),(1451,183631797108750),(1452,100617260572822),(1453,794714),(1454,6493956555211755569288),(1455,247615514129579596624601300998),(1456,101167351849095),(1457,1058470169796796554),(1458,138553297805468),(1459,76171219011303095710113958),(1460,123709286932626),(1461,788210208870621318),(1462,123709286916241),(1463,96768768532615),(1465,15033630816),(1467,1072109273214080733941170888747),(1468,128655344214191),(1469,1278042),(1470,224308023345251),(1471,9298244509318174744777),(1472,576519582283071502),(1473,1558304301117038618),(1474,9150404794861318774800),(1475,132505111437488),(1476,1094503917571219657),(1477,136904701657263),(1479,963886882651439303),(1480,183623811121199),(1481,9150548930945954291766),(1482,131955691233424),(1483,1135035757280059467),(1484,96768768655499),(1485,1089973376754573478),(1486,972895729361297543),(1487,9335043396579684941968),(1488,15637799054),(1489,1135044011470176432),(1490,128658095595687),(1491,6936818041062713122950),(1492,14027415690),(1493,1135033558256771143),(1496,9298276032309361516649),(1497,1062978719843827886),(1499,1630361895557619754),(1500,85772310077578),(1501,130302598029450),(1503,8892389116999019921579),(1504,9298276039463032807607),(1505,76171477315285562806436023),(1506,13651113095330339184727),(1508,1089950282312196177),(1509,9150675031733708955702),(1510,12618090910408166268953),(1511,113643749955257346237980728),(1512,1058449279075877039),(1513,1089995916877168823),(1514,1932092074401251350),(1515,1094477526137757831),(1516,136903225057464),(1520,842274297670353043),(1523,1040432681274720431),(1525,563016481593065532),(1526,601692661014597148005957599258),(1527,511805451490984386646572047264784639754274),(1528,11437499272096421175318),(1529,1134986277444886544),(1530,576524531696025650),(1532,100617059246230),(1533,1139547611231748280),(1534,1035891143395270746),(1536,96768767647783),(1537,117659959230487),(1538,8117486230120816607376),(1541,100953939833753197487767566),(1544,28455182449),(1545,183623408468015),(1546,1504258906229653551),(1547,1396163716999208998),(1548,97318524502158),(1551,138554573168781),(1552,118207768879242),(1556,114358941237388),(1557,126454038577217),(1558,1099011913835569335),(1559,96768768458887),(1561,534854781291855221996496420998),(1563,1040432681274515591),(1564,837770698042949747),(1567,134702188167317),(1570,73448995856160250357997706),(1571,824255500577259655),(1572,1089998115900424375),(1574,1121530462734844057),(1575,1693423836756484184),(1576,1121529913650503855),(1577,1085497267669303441),(1578,136905372663992),(1579,16913195132),(1582,132506990739623),(1583,1053921483749416976),(1585,10470252679),(1588,12483518599),(1589,837769592356388891),(1593,127005875183766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087246 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c5c593c2bb120d 0x23fc10f80a31606 0x154c1e984710d0e 0xf1c2f98ad5075a) (w 0x181a2f9ca3b05c2 0x1eec3e886078556 0x23fc58bc81f1006 0x9c0018a7a96a3)) (q (w 0x37c1fb83010042 0x8cc5a882bb0076 0x28ec17084710be6 0xeb41e3821f0d0e) (w 0x344013cad50642 0x12bc0dc810881a3 0x17cc0d581088be7 0x28ec0688b03015e))) (q (q (w 0xeb42a983d3078e 0x2c72068c2bb004e 0x11c0aa45f387a2 0x53a097c133025e) (w 0x9d43e34b1d8582 0x34458b4b718e56 0x1a1c47f83c7043e 0x2062068cad508e2)) (q (w 0x16c415184c50672 0x1a040d28a8f0eaa 0x1e942eb88650076 0x87c40f88171006) (w 0x156c238868711fe 0x9c19083ad0aa6 0x2b541e380d10466 0xa8c2d884a88baf)))) (q (q (q (w 0x5cc45846f58dea 0x20f403687630b62 0x23fc43286810dea 0x1802036c4710502) (w 0x131440546f58332 0x204437a82a30672 0x69444f806d1012 0xeb42a9855b0d0e)) (q (w 0xf1c06880270642 0x175c17a85d715aa 0xaf42d8402788e2 0x2ae40da8ada80db) (w 0x2401d81d301a3 0x1620d2c23708e2 0x69405f80a308e2 0x16611b80270012))) (q (q (w 0x16417d819f0969 0x69619e836280b3 0xbd62ac83f113c9 0x67425a405980b2) (w 0x1641d783f10472 0x3ec13242fb85ea 0x2c9a07dc1ed033a 0x6ec08583219202)) (q (w 0x12bc2b8821f0996 0x12bc25a83ed0372 0x2c0c05780a908e2 0x154c17a805901f6) (w 0x132c62e410b85f6 0xcf656482e50a2a 0xcf40cc803b0641 0x9c23885710216))))) (q (q (q (q (w 0xbec07d8553043e 0x2c74254410b85ea 0x2a408580a308e2 0xbec07d8b03143a) (w 0x30202cc05905ea 0x432060cc3f14b6 0x6ec5cc84c71842 0x16544c181b5035e)) (q (w 0x13ca07dca490b26 0xab2085c36106aa 0xbee23882f5915a 0xbec190c27d0559) (w 0xf1207dc0fb08e2 0x295c01d800f037e 0x15fc03880891372 0x4fc02c802701f6))) (q (q (w 0x22bc2bf42fb88e2 0x22419ec9dd0012 0xb044ac89988113 0xec05f80a303b6) (w 0xbec52e808908e2 0x4ca044cb35004e 0x2fc4cc435592b2 0x29741aa80270146)) (q (w 0xbec04489b90582 0x22617d808911de 0xcf217dc2c11331 0x26c1e2433d94ba) (w 0x3c238803b00b2 0x295c0ed833d037e 0x8dc2ac433d804e 0x281c17d4237875e)))) (q (q (q (w 0x1c05f89590146 0xcf401384710076 0xfc418c837485f7 0x11c401d83ad87ce) (w 0x22455b802705ca 0xfdc0d88882878b 0xf1437c84110b3e 0xb9426b82fb01ca)) (q (w 0xec19e8003000e 0x2adc02c802708e2 0x283c15642fb8112 0x9c23880710afe) (w 0x22455b82fb14d6 0x9dc03c8374867b 0x297423883b90012 0xcf40ca81ff127a))) (q (q (w 0x22604482fb042e 0xab217dc1a91449 0xcf6238826501be 0x2cfc10f82bb16a1) (w 0xf1613b82791782 0xb04208c12f1331 0x1316238803b0146 0x2fc262822f135d)) (q (w 0x297423881950076 0x96c19e422f804e 0x96e11783f30ab2 0x8bc12d83c504c9) (w 0x134099422f88e2 0x201c35c880a84b7 0x1c03d433d8896 0x131605f83c5800a)))))) (q (q (q (q (q (w 0x175e05f80a914b5 0x432343cb971021 0xf9c1f981b10366 0x22b235cc0270df2) (w 0x1ae635c81b50362 0x1bd620f827d1739 0x200c40b81cd0ea1 0x1a1c58f41cd827e)) (q (w 0xcf415847559086 0xdb4197880f1016 0x220e0b88718867b 0x7345178755067a) (w 0x1ec37a8865116e 0x7ec5cc8067037e 0x16409f86b903fe 0x4fe238803b0112))) (q (q (w 0xcf65c1832f157d 0x23c40b88bf30e22 0x171443288b713b2 0x23fc4e541719106) (w 0x85c43a8ba3116a 0x1ae6343872100d2 0x1c4410b86a3039d 0x5c41b9837f17e6)) (q (w 0x5c644186b90b8a 0x23cc42f85a30b19 0x1d441cc889711b2 0x6fc37c88ff103a) (w 0x24cc0fd8ba3096e 0x200c40f8817042e 0x224013813f02e2 0x4fe238803b045e)))) (q (q (q (w 0x7fc5cc80790011 0x11c401d8171842a 0x1be209fc237027e 0x2cc41cc873d1746) (w 0x1ccc39d832f136e 0x5b42e28865116e 0x1d42e288d10406 0x2cac2388b29165a)) (q (w 0x8dc0138171001e 0x164044822f027e 0x2dcc09f847106ea 0x7f209fc471027e) (w 0x1cd401d819716d6 0x6fc0d485d11646 0x6bc0d48933039a 0x6a4499416d88e2))) (q (q (w 0xac43ee4171835e 0x2d6c3ef88ad0896 0x6bc0d582bb10f6 0x5c4372817308e2) (w 0x11c411b813f02da 0x6ac17a413f8112 0x2daa0b6c471035e 0x107c0ff89e1173a)) (q (w 0x12a401d803104fa 0x5c623882ad1646 0x6d40d888ad0575 0xce20b6c16d02e2) (w 0x205c3dd881912a2 0x5b6238816d103e 0x15fc0b686b11745 0x8bc09f80710ab6))))) (q (q (q (q (w 0x22601384710112 0x23c422181210421 0x4fe04d832f13b2 0x7f426987870789) (w 0x25c4318416d842e 0x1bdc3e341718552 0x3c0b8872b0f36 0x25bc42f816d0076)) (q (w 0x26c4ec8897117e 0x2c0c10f800703be 0x4fe09f83990ab2 0x5b600381df02d9) (w 0x43209fc13f10f5 0x77c5cc8171835a 0x7ea0e6c21716f2 0xf9c1f981cd02e2))) (q (q (w 0x2de410b816d1606 0x217c37b87330076 0x1e8c40785cb112e 0x4fe0518471027e) (w 0x5b458183991185 0x3142f881f682db 0x1cd458881c700ea 0xcbc0b6803b001e)) (q (w 0x205c3d287bb0242 0x9c238813f1006 0x16404480710ae2 0xec1418374818b) (w 0xeb4172413f8a6a 0x145401d85b30aa6 0x11c401383cb027e 0xa0c5c3416d8112)))) (q (q (q (w 0x30141b2417185ca 0x14540b681710146 0xf2c01d85d7027e 0x3142388089004e) (w 0x86c06f8374827f 0x31409f847105f6 0xfcc17d816c818b 0x156c2a980710b76)) (q (w 0x31604480a3018a 0x195416882750e69 0x1cf206fc2090576 0x190406f881902f6) (w 0x37e04d83330b7e 0xf2c09fc21506e9 0x104206fc0df001e 0x31405180df0546))) (q (q (w 0x23ec2eb8a5d08e2 0xf9c2fc40df804e 0x22406f870102db 0x5c60a884a881bf) (w 0x1baa0bdc3f30c45 0x240440c881d10ae 0x220423b8a50838f 0x21ec3ec87b5065e)) (q (w 0x27045ad86ed02e6 0x217c0e389d911e2 0x21020e6c901112e 0x73e3d687d904de) (w 0x15c402c855b0399 0x11c404480df00e2 0x9a408640c5818a 0x22040188bcf07f2))))))) (q (q (q (q (q (q (w 0x5cc44b87d910be 0x2c8c15d86ed1382 0x1c42ad805902f6 0x71a06fc4711202) (w 0x240406f889710be 0x1c42ad805908e2 0x5ee55b864881bf 0x71e23888fb0559)) (q (w 0x224062817b01be 0x1c040b684f881bf 0x31604480c501be 0x31405181e90b75) (w 0xd9206fc4710112 0x3064554416d857a 0x736150812d009a 0x74c004802f020d))) (q (q (w 0x8dc01380c1039a 0x37c2a783f3018a 0x22720e6c4710076 0x44401489c300f2) (w 0x16c414e8197005e 0x229c47881cd057a 0xfc41f983990112 0x314238803b14d6)) (q (w 0x301206fc0df0a9e 0x73628a82e50632 0x37e23880df0559 0x145414183130729) (w 0x9fa0efc5330a6e 0xea0fbc4bd0076 0x16f4149827f1692 0x145c0ec8af083fb)))) (q (q (q (w 0x8be001830105be 0x8bc44f802103ed 0x164013847103be 0x3144d7855901f6) (w 0x7de2a980890b66 0x3144d780dd04fd 0x240fb83f701f6 0x392141c0c5046e)) (q (w 0xa0c00186010076 0x7f42d981f707ee 0x11c40d881ab0372 0x3ec11b80890146) (w 0x37c4d785530ab2 0x6cc05241f7818a 0xec3008b99057a 0x156444f80c483fb))) (q (q (w 0x6b415e80a48507 0x37414181fd160e 0x22401384710076 0x3760fb80c501be) (w 0x2ee40e6850b0a2d 0x16f454181dd053e 0x28c0ff81bd02da 0x16407d85590112)) (q (w 0x9c2eb83f503ee 0x6400e80230006 0x37c4d780dd01ca 0x3120e6c0c5046e) (w 0x28c01385d71506 0xd84614821c83fb 0x14b419382e513ae 0x2242de802703fa))))) (q (q (q (q (w 0x6400e83f50146 0x8dc4d780dd01ca 0x15640e681b5018a 0x314044816d01be) (w 0x11c406e81cd027e 0x8409f8c2e81bb 0x3962de822f113e 0x85c17284d703bd)) (q (w 0x16f4072813f8a2a 0x224051847103d2 0xfdc02c80c50ab2 0x39601380df01ba) (w 0x1ce4394818f04a5 0x1ec42058876839b 0x26c12581cd1146 0x736007809b120e))) (q (q (w 0x156410f847101ca 0x3144d785530ab6 0x39606f805901f6 0x4fc1178b9d113d) (w 0xec02c80a30b7a 0x3741fb847101ca 0x31406f855903ee 0xc0209fc0270112)) (q (w 0xaf4060831515fa 0xfdc072803b027e 0x37c2a981f701ba 0x22402c802708e2) (w 0x5b404440c1818a 0xf9c14140dd818a 0x65c4c6802881bf 0xd9447580df005e)))) (q (q (q (w 0x3041f683ef08e2 0x248a017c0c501ba 0x10d416f8517042e 0x9c2388a6b005e) (w 0x16f406080fb018a 0x9e051808901ba 0x156c013803b0399 0x15642a989af043e)) (q (w 0x16423880c107ce 0x299a013c0fb018a 0xf342bf402f8c2e 0x22619784e480b3) (w 0x29f44d68c4504cd 0x25ec18040c1832a 0xfdc3658434818b 0x316238827f018a))) (q (q (w 0xfe404d88770dd9 0xc44d489e104d2 0x8542338471018a 0xab2062c5b70ab6) (w 0xafc2ba80c501b2 0x13bc2de81530b6e 0x28c23881fb03aa 0x241d780c1091a)) (q (w 0x8544a9802708ce 0x31606c89a88183 0x2423882ad0952 0x3040d581ad08ce) (w 0x1bf2060c21512a6 0x107206ec1d51176 0x2b0406fc9e100c2 0x37416084c70062)))))) (q (q (q (q (q (w 0x2405184710952 0x30410a895308ce 0x14dc27784d28147 0x10744f040c18a6a) (w 0x11c40518b2281bb 0x167a051c4710a96 0x396267814307da 0xc45cc80c50011)) (q (w 0x12a415682150d8a 0x123c0cc84711646 0x12a207dc0270146 0x2cec1f6800913c2) (w 0x6dc13f8b990966 0x11c407d81b10372 0x28c2478199038e 0x11c419040fb804e))) (q (q (w 0x28c24780fb01ca 0x9e238854b004e 0x28e2478ba51545 0x24443a582b70f91) (w 0x3ee097814e81cb 0x2af2097c8950901 0x87c46a413f8136 0x14ec24184910a92)) (q (w 0x65e06a87a882db 0x65a0e3c16b0fb5 0x7361f083df05de 0x2d14425869b13b5) (w 0x77e3ee87d50fb2 0x7a604d8a050fa9 0x7de1be81dd111d 0x7f615e8bd712fd)))) (q (q (q (w 0x53c14e83d30669 0x8de0df8750845f 0x692129c34b1151 0x170a0d2c38900c2) (w 0x116c312427f8ab6 0xc41c9813912ae 0xa0e4b187848273 0x13ea154c27b1899)) (q (w 0x1d445c42b1837e 0x2f64240420b8416 0x22e438b42b7884e 0x1a438e42f58e0e) (w 0x1f5442787dc8603 0x2a5218ac09b0fb2 0x26c4e543198136 0xcce238804e8643))) (q (q (w 0x1f6438583810629 0xbbc24289da866b 0xd964e989948697 0x192123c813048d) (w 0x11622e8461008a 0x11f402281b10129 0x1140d88092808b 0x116423080a508fa)) (q (w 0x116230816308f6 0x11840b180331189 0x44c2b04045808a 0x11840228414814b) (w 0x44e13b8852808b 0x1d4c3af8b090e92 0x2c24089879c86eb 0xdd40b287cf0fb6))))) (q (q (q (q (w 0x44e04d88971256 0x1e741bac99b0aa1 0xdd43a4437d8ffe 0x3541be81650d86) (w 0x3c03a815f0186 0x16f427e80a50226 0x259c43286810bca 0x156c1d3809b1396)) (q (w 0x11c400a84150b76 0x1ffa089c2bf008a 0x284a1bac09b10ce 0x494407437d8bca) (w 0x594081437f900e 0x19c03a8678872b 0xeb65b68956874f 0x63400743af82c6))) (q (q (w 0xfe410181b1042a 0x144c1b08481012a 0xebc1c48031067e 0x11c400a8b7b02c6) (w 0x15d421785bd082a 0x44c02282bf0b76 0xd84018808e831b 0x1140b183af0712)) (q (w 0x16ec2ba818d00ce 0x44c02282bf0b7a 0xe4c4ab4113882a 0x189215fc163031b) (w 0x220438b43cd8a2a 0x1b621f3c71b0e3e 0xfb62468bb30332 0x2c221f7c98f080d)))) (q (q (q (w 0x250445f89690c7e 0x4840b587ce87e3 0xfd653e800e87e7 0x19c3ce80750e16) (w 0xfcc0b5815f02d2 0x1bfa1f9c08502d3 0x5bc033807507ea 0x1cb4399812102be)) (q (w 0x1ca404d886907eb 0x121c4f143f387e6 0xf041de834907ef 0x176c342869708ae) (w 0x2d2c19583310baa 0x23dc340893f0886 0x1cfc04d81210742 0x33c39987250e5e))) (q (q (w 0x16841f980d3018e 0x54089813508ea 0x31c0b443f388e2 0x2fa0b4c471002a) (w 0xa8c2dd84110aea 0x21fc10f8235051a 0x1ca409083f50186 0x17942f381690e66)) (q (w 0x1141f988650b7e 0x264c41d41698136 0x2b6448b43f38e76 0xc441ec806f00e6) (w 0x163443b815f1706 0x1cdc3a08121127e 0x219445b85e50e66 0x1f721fac89710be)))))))) (q (q (q (q (q (q (q (w 0xfcc1fa899302d6 0x225c42f88a711e2 0x1e644a589eb030a 0xcfc16e43f38136) (w 0x15b426586d3012e 0xb9c18483bf0966 0x123c1cc83e507c2 0x126c2ad80710aae)) (q (w 0x87c110818b07e6 0x16844a589eb04ae 0x16fc315853b0492 0x26c432867312c2) (w 0xb9c30542dd8f32 0xfe424783e3099e 0xb742b8899500e2 0x1e6412488650ce6))) (q (q (w 0x144c1f742dd8136 0x20ca0a9c04502a6 0x1d021f7ca0510ee 0xfd63ee83f382d6) (w 0x10144848bcf0e79 0x225c42f83ef07ea 0x156c1f6894b0136 0x1e640b0868d0a26)) (q (w 0xfbe2388153002a 0x269439e88590e71 0x26c238801507ea 0x143c52c803c8817) (w 0x1f642e487d4807b 0x276a208c40502d6 0x107644b82ef130e 0x120c208873d0e72)))) (q (q (q (w 0x26c205855b00e2 0xfd41f7803d1296 0x11412482dd02a6 0x54e238801502d2) (w 0xa140d786b70901 0x123456283ed00e2 0x11416e83ef02a6 0x11c400a81690492)) (q (w 0x54e0e3873e80e3 0x71e04d89eb0452 0x540b487991296 0x1202142c07108e2) (w 0x9a40e342dd8a5a 0x1cfa1f7c0150f32 0x2c54399440b84da 0x104458481528823))) (q (q (w 0x1e6445381c71282 0x5a423880150ab6 0x1e14205441f80e2 0x71c3398411102a) (w 0xfbc2ce83f910ca 0x1c4142809b083e 0x11c400a81690f32 0x1cac0b587b480e3)) (q (w 0xc4083407180e2 0x55400380ad00c6 0xb8c05e80fb029e 0xeb20a7c57b12ca) (w 0x1140aa8b9f00c2 0xbd20aac11300e2 0x1dc40ef816982de 0x13bc5a483a7001e))))) (q (q (q (q (w 0x120c17285171376 0x15641b9835916da 0x40411c8b690902 0x6ac5a781550176) (w 0x5413b81b10372 0x13f4089807108e2 0x1142dd85750b7a 0x16ec0898071029e)) (q (w 0x17940af4155808a 0x253452784b2838f 0x217c0fa88bd0316 0xbfc2df88970c2e) (w 0x12040a883f918d2 0x1dc416f835906c2 0x156c04d84710a2e 0x255a0efc07503d6))) (q (q (w 0x16f40ef8515133a 0x11403885bb0aea 0x31a40a841df8226 0x145c21482ff06c2) (w 0x6d410b84810966 0x3c0cc8a3d0a5a 0x44c038847103be 0x2c0a0efc0450b7a)) (q (w 0x11c40ef848d06be 0x1c45cf80bb16d2 0x1142dd85750226 0xf2c07c82dc83bf) (w 0x62c0b3428597f2 0x272407c851504ca 0x24520b3c07500e2 0x59c16ec48106e6)))) (q (q (q (w 0x2c0c142800f00ea 0x2e7c05d8b69091e 0x77c2df86170aea 0x53c23881550136) (w 0x44c03885bd0b76 0x12427d4167808a 0xd540a885b500c6 0xe9c3b881f48093)) (q (w 0x62c0ca81a9001e 0x18c0a8419584be 0x434076800318d2 0x27241728037032a) (w 0x144c024854d09de 0x16fc30b81670a1e 0x2e7c05d85750136 0x16f42dd814f02aa))) (q (q (w 0x11c4022811300e2 0x544560825a8093 0xd641b0808f02ab 0x15d40248031075a) (w 0x1142de85bb029e 0x12ca024c11300e2 0x6d40d4813d827a 0x14340478095091e)) (q (w 0xb7c171835906c2 0x53c0c68516829f 0xc402284710b66 0x1441b1414f80e2) (w 0x2db403081a5011e 0x1140a78a59075a 0x53e03880310226 0x20843b981c5122d)))))) (q (q (q (q (q (w 0x7cc174837f0f7e 0xdc45998c15039a 0x22dc3398617130e 0x282443285bf112e) (w 0x2ecc04084830016 0x8541fc8067001e 0x23c19480510406 0xfb41b180950902)) (q (w 0x58428980610712 0x11c400a8045067e 0x1c4018809b0226 0x57c104856e82cf) (w 0x17944c3837f0a4e 0x1af44328897119e 0x41c27e80c310d6 0x272452c80bd06e6))) (q (q (w 0x1142d083ad12ae 0x44c0388471002a 0x3c01e80750136 0x3b45b781c30906) (w 0x9dc0d881b90aaa 0xf5408782eb0162 0xb842ba80bd020e 0x53c0b383ad1392)) (q (w 0x44c03880450062 0x191438d414f88e2 0xcd40b787170e3e 0x1dc404d886b0d7a) (w 0x1c5c20e871e82cf 0x120c33741958702 0x29341c0819507ce 0xdcc24083f90846)))) (q (q (q (w 0x59e04d801502ce 0x26c363816f0fa9 0xf14545419580d2 0x276c0c584830402) (w 0x261c25381bf043e 0xbbc25c862f0c52 0x1c7c3888121112e 0x540ca87090e2e)) (q (w 0x59c0078a4d0136 0x354639879c82cf 0x5bc2f2815f0186 0x69604d812110ca) (w 0x1f3a0e2c16f0f69 0x7140d281df82de 0x1c1a0e2c01500d2 0xa1606180d518e6))) (q (q (w 0x1d41d38c19001d 0x6fc142815f00ce 0x219409085e50c5e 0x540e287090e22) (w 0x11423881670136 0x11442a416780e2 0x5bc3eb41c580e2 0x1a445b8b55050b)) (q (w 0xdcc04d886503be 0x2c3452a88a683bf 0x14740ef87090e22 0x2f401e83d50732) (w 0x26741c3857514b2 0x53c0b381c508fe 0x1241518071008a 0x5bc383403d8226))))) (q (q (q (q (w 0xc040af414f8f3a 0x59e06a812107e2 0x245205cc0b90f9d 0x31240d4817b074e) (w 0x6fc13b8b9b17a6 0x4840b3862f029e 0x21942f282a30172 0x1ed20b3c0150136)) (q (w 0x1140b381df849e 0xf4453804900e2 0x1c9c038818d08e2 0x7120b3c03d008a) (w 0x12ca0b3c16706e6 0x41c0dc81ab0c4e 0x71617080bd021e 0x6ac0ce819f1865))) (q (q (w 0x11c40e2851f1376 0x1c4022899b0902 0x2e5428f419f8226 0xeca127c31f0062) (w 0x2f408383d50162 0x1c7c25c871685d7 0x2db45268523032a 0x1aa427e85b305d6)) (q (w 0xdcc127819f0922 0x1c4022899b0902 0x24940b380490226 0x5401e809b1396) (w 0x21fc464404988e2 0x5320cfc0c301aa 0x8f611e80b30152 0x19cc17c8a870df5)))) (q (q (q (w 0x31ac3d1424f90ca 0x30c43f80d5033e 0x12041fc823d049e 0x28ac04b835906c2) (w 0x26c08980450af6 0x5445388f102ce 0xf4024849308e2 0x3c03a8914833f)) (q (w 0xc40878b7903da 0x2f42408373072e 0x67c17082e30846 0x11423880490926) (w 0xf404d811300e2 0x9f415b403d82ce 0x12042de835905ca 0x16ec2bb80710856))) (q (q (w 0x2652024c03d008a 0x1dfc24841138b66 0x2e8400741678d52 0x13b40338075033f) (w 0xdcc13e877f0b3e 0x219445b842b0902 0x120404d811302ce 0x1c4022803d0856)) (q (w 0x10ac20384710092 0x1c5a01ec071007a 0xbbc5a282c30dde 0x20fc377871c8093) (w 0x129c0cb40718fb6 0xe845fa83e504a2 0x237c3f9804900e2 0x19cc4c38925009e))))))) (q (q (q (q (q (q (w 0x219444b89cb0a72 0x156c04d84b7035e 0x1dfc0e089950b3e 0xd9401e847104fa) (w 0x28cc2cf4071808a 0xa6c301803904f2 0x265414c822e8073 0xaf40228b9e8227)) (q (w 0x4a405f86dd007a 0xaf401c8113053a 0x26542bb840700e2 0x67a01cc045007a) (w 0x1c420a411380ce 0x16ea01cc039080e 0xf4022859711f2 0x133c24740718856))) (q (q (w 0x15c45778bfb13be 0x19cc17c416788e2 0x14e4432804f1806 0x1ce20cbc4cf035e) (w 0x31c399873f0692 0x21943398323009e 0xfe4215842102ce 0x67e03884710136)) (q (w 0x28fc4c785130925 0x59c0cb8427033e 0xfe421580710842 0x246c238803d0136) (w 0xe4215803d008a 0x29940a388e88073 0x84004804d15d2 0x219425988b705ce)))) (q (q (q (w 0x66456d809b036a 0x2bac2488067078a 0x1c60ea8af714d6 0x59e02688f9053d) (w 0x840cbc1b90965 0x6740b3808116c2 0x13ec289849112ae 0xdc41b9832909ee)) (q (w 0x23dc45b804506de 0x67e01e807100ce 0x295c0dc84b30921 0x7b60018b610336) (w 0x59c25b8a2d12ad 0x13f4289819d0966 0x1444ad84f70922 0x67c17381ed0102))) (q (q (w 0x1af401e8071008a 0x25b20b3c09b10d6 0x43c0e28523187e 0x114238895706e6) (w 0x147c338842305c6 0x13440dd8ad704be 0xe404d84b70372 0x12020cfc19d08e2)) (q (w 0x11417f89ab0626 0x2f8400441ed88e2 0x67425981b9033e 0xd4047419f807a) (w 0x8245a24035871e 0x30a41b9852706d6 0x12c14f82bd02c6 0x13ec27e89590652))))) (q (q (q (q (w 0x67c24884f514ae 0x3c47b88b703da 0x26c43586bd00e2 0x12e01e816708e2) (w 0x148c25b83ab0965 0xa94388419f8136 0x87c0498bc90e1e 0x6c012887f05f6)) (q (w 0x1dc20f6c37308e2 0x6d40dd85250126 0xe040f684b3096e 0x13dc27e819f06e6) (w 0x229c4a0809b0676 0x120c0cd88f7116e 0x7b60018a570922 0x7b416f82e30a3d))) (q (q (w 0x1c400781670096 0x26c43586bd007a 0x318c574404b8072 0x80c5704167800a) (w 0x30a41b98527033e 0x1a4424884fd02c6 0x4b4023804d12b2 0x1af447b88b715d2)) (q (w 0x180c15e809b10d6 0xf4038800f0096 0xf5423f8c28808f 0xcec03284f70b66) (w 0xf415e804505c6 0x147c5dd803480cb 0x58c01ac0651456 0xe402280a7016a)))) (q (q (q (w 0x196003803d057a 0xaf401c80450069 0x2dc0548163007a 0x1c04080650542) (w 0x180c15e8167008e 0xd601e80710096 0x2db446781c50b0d 0x2934018848106e6)) (q (w 0x1d40b5873d1336 0x3c04d80350fb2 0xf4238804500e2 0xa44520858c806b) (w 0x11e04d8841039e 0x6c0da83730125 0x28fc5878b43033e 0x22dc43586bd13ca))) (q (q (w 0x6e238809b10ca 0x62c00d82af0721 0x21ac36d804714ce 0x26c2df8617117a) (w 0x644115404788e2 0x1f543458c1306de 0x1f3c3e98075142e 0xabc0c087cd0fb6)) (q (w 0x299c0c5801b09b6 0x22f44328673116e 0x11c404d85bf0c2e 0x5ac3b6873c8037) (w 0xed4023801b0fb2 0x15ec4b283d305c2 0x16ec27e84ef0ab6 0x1c400788bd0b7a)))))) (q (q (q (q (q (w 0xd40df803d008a 0xe404d85bf0c2e 0x10545ac879c8037 0x15bc0af80c301aa) (w 0x13c15787cf00ea 0x6c15e82931402 0x16fc00785e50c2e 0x1c42d0809b10ca)) (q (w 0xd40df803d08e2 0xd61d6873c8037 0x11e4058751106d 0x20341bf8bfd1011) (w 0x1d44538404b8fe2 0x5f2032c09b16f6 0xdcc0878b550356 0x10540b184810062))) (q (q (w 0x29c404d8865116e 0xf4c04b407196f6 0x1c42408b6d0712 0xf415e8163008a) (w 0xa84026808080e3 0x2d640df821502ce 0x30c032808f012a 0x272412784fd06c2)) (q (w 0x1c41fc847f1346 0x13c20a81630062 0xf43c082bd0926 0xe400d809b008a) (w 0x30c1c5406588e2 0x6c40da8105147e 0x58c2498031012a 0xb8c1b084330d3e)))) (q (q (q (w 0x11fc4d1851705be 0xf43c082bd07f2 0x11c401c801b008a 0x9dc11d407180ca) (w 0xc4083810f015e 0xe2404b83d311f2 0x1c40b1848116da 0xf43c082bd00ca)) (q (w 0x6e02280390036 0x19605c87510e31 0x13c1ba807182de 0xa6c08881bf031a) (w 0x13f4393803d053a 0x6c04d80450b7a 0x20e204bc4710072 0x2e43a887f9146e))) (q (q (w 0x4ac0b140a78136 0x2bcc14f8a090012 0x63405381bf0c06 0x1c9c01e8097043e) (w 0x16ec2ad85bd09fa 0x11c401c801b008a 0x3c03a82dc812f 0x180c4b289e9141a)) (q (w 0x1142dd8493007a 0x11c401c801b0136 0x203c4378732814f 0x2be04d87f10f9e) (w 0x20e44718bcd0e75 0x29a05ac83b0ff2 0x2d42de84fd046e 0x156c43586db015e))))) (q (q (q (q (w 0x19cc04b80450b76 0x11c401c809b10ca 0x29e15f8414812f 0xf404b80b5857a) (w 0xe4022801b0e4e 0x143c05a85bc812f 0x11400d8727012e 0x2d200dc039007a)) (q (w 0x25e0b0803d008a 0x9c205ac59b05fd 0x2b7205bc19d032e 0x2b4c24681af161e) (w 0x104a096c2df0386 0x21dc104816184d2 0x1d40b281c90eba 0xc419f809b025a))) (q (q (w 0x1d620b3c41502c6 0x6463ae87611102 0xb7c281816702ca 0x1b34081416788e2) (w 0x724004819110ee 0x85448e846702ca 0x2db424083f902ce 0x6c01c841502c6)) (q (w 0x25c01e809b057a 0x1142db855b05c6 0x12fc03789168207 0x2b444e1858b06fa) (w 0x22dc339868110be 0x1f5c1978865112e 0x1dac3e987cf0136 0x13d4149855882cf)))) (q (q (q (w 0x1b8443183990906 0x59c0968b450faa 0xc45b6848107f2 0xcfc171841502c6) (w 0x2d12096c4710f9a 0x3a0b3c2e713ce 0x646033807515d6 0x1f743ec856f0259)) (q (w 0x16dc2ad81030f9e 0xaf400d80390b42 0x40e04b803d008a 0xcbc4e5896709c9) (w 0x4b604d87cf0fae 0x272c4b3808902e9 0x120c0968b7b0113 0x13f428985b30a1a))) (q (q (w 0x6c23882e30206 0x40e01e809b057a 0x9dc13881ad021d 0x2da463183c901ce) (w 0x13bc1e180b11342 0x8cc4ee887f185a 0x1e242ab40e788e2 0x2d240fd889f021a)) (q (w 0xc40ea891d08ce 0x5d62f18526825b 0x80c104812d001d 0xdcc2c3839502ea) (w 0x10540b189c912ae 0x13f42d9851701ce 0xaf4151801b0072 0x25c01e809b008a))))))))) (q (q (q (q (q (q (q (q (w 0xebc20a40e78206 0x6c0738a59025b 0x40c01e8045057a 0x2d1426886de81cf) (w 0x114096417585ce 0x1e720cbc03d057a 0x57c06180d50aa2 0xdcc1b786631112)) (q (w 0x64420a842312ae 0x15bc0cb812302ce 0x40c07387cd0f9e 0x11c42d082bd012e) (w 0x25e00d803d008a 0x39e44784ef135d 0xdcc46689570e59 0x27c41b8836f16be))) (q (q (w 0x2c5b480e70f3a 0x11c43e6809b000a 0xc143b587d30f9e 0x27ec09640e785ca) (w 0x644172817501ce 0x15d42ad85bd0a26 0x6c01e80970b76 0xe43ee8471008a)) (q (w 0x19c03a817881cf 0x35412c80990316 0xa7c3ce821f0222 0x6fc315888f0536) (w 0x39c3eb87510b7e 0x11c404d87cd0f9e 0x16f427e801b007a 0x21fa073c045012e)))) (q (q (q (w 0x1c6a081c233048e 0x8244ba4035806a 0x1d40b7816b006a 0x6fc0ea800f0136) (w 0x15d4073850f0a26 0x6c04b85bd0b76 0x2bc201ac045007a 0xf401a829b0a9a)) (q (w 0x6c02280970b76 0x23dc1be89b4806b 0x48e03a832f114e 0x27fc448826f13f9) (w 0x1d4091880f0f46 0x17bc0af412d809e 0x1d413780d51462 0x13c096883b0f56))) (q (q (w 0x53c06a8098825b 0x804033804f0136 0x3c59c82150352 0xa6c10f8471025a) (w 0x25c073829f0222 0xe601e8039006a 0x11c293838100c9 0x83a096c203042e)) (q (w 0xf342de41758702 0x11404b85bb0aea 0x5d403241798036 0x13f40968179008e) (w 0xe40df80e70b7a 0xd44e589250d6a 0x26c022803d012e 0x139c0448808808f))))) (q (q (q (q (w 0x1b40048a1d0906 0x229c4b7804708ce 0x13f414c80530d6a 0x25c073809b0b7a) (w 0xf400d8035008a 0x22023c039037e 0x1b60e9806588ce 0x22628b83611851)) (q (w 0x2a4c044821b02f1 0x15d42de8b6d00da 0xe401a80450b76 0x25c023801b0daa) (w 0x26c0384047807a 0x13f401c81bf008e 0x11404b80e70b7a 0x6c45b74039806a))) (q (q (w 0x7dc08181fd12fe 0xd401c823310fe 0x6e01e801b012e 0x20243f8834b100d) (w 0x2a945fa4035901e 0x1fea01cc3a1152a 0x20fc4058837019a 0xf604d86bb0412)) (q (w 0x1e5a022c27b186d 0x2d144f940478a76 0x227c3c8406d8136 0x216042815e80e3) (w 0x1f3c3eb832f00d9 0x12041b9888480db 0x1c2c04d86188113 0x82a04bc4b70fb2)))) (q (q (q (w 0x1f643ea879d0702 0x234438340e78e16 0x39c081c16f0e2e 0x43402780db00ea) (w 0x26c19284cd08e2 0x222096cb230ee2 0x22621584b71422 0x25c13d80750205)) (q (w 0x10ac04484cd025a 0x1dc459181630136 0x2e241724089949a 0x28643ce409794f2) (w 0x4b600380be8207 0x13a431084ff1069 0x205c2188afe82eb 0x2f143fa41799032))) (q (q (w 0x126c24a8805104e 0x67e0dc8264832f 0x26bc54580b112b9 0x2b443e41c58466) (w 0x73e5f785aa815b 0x2b1c1a08adf1151 0x2d1c257875b0906 0x10041fd84b70eb2)) (q (w 0x1d5c43b858d179e 0x74e44b885f0e9e 0x3a4327853d13a9 0xe6459084010b06) (w 0x156c2b485670aae 0x232c12b818b03a6 0x235c320862b10be 0x26c45385bf112e)))))) (q (q (q (q (q (w 0x1d3c3a287570e9a 0x25bc518821f01aa 0x18ac4e58925114e 0x16a2074c09b0b7e) (w 0x193c2b38877077a 0x1b9c31e82d1150a 0x1af429284bf10d6 0x90c2ef41d390d6)) (q (w 0x193a0f6c5ab0a4e 0x9bc51841f788a2 0x57626a815c83fb 0x21cc34b856307ed) (w 0x82e198832f0bb6 0x60c0c38bb70ee9 0x8ae36b856a841f 0x139c075853d0a7e))) (q (q (w 0x30444b384ff1626 0xaac19c85bf0bce 0x8ae29e822a845f 0x884314815704a9) (w 0xaac2df862b04d6 0x24dc09084548443 0x193c11489690706 0x179c29e822b0d12)) (q (w 0x171c1a382ab0b7e 0x191c29242378442 0x139c075822f0a7e 0x30444b389251626) (w 0xce41e085bf0bce 0x13fc2e383470556 0x3ac1878a9e81d7 0x249432e8525068e)))) (q (q (q (w 0xaac19c83c11822 0xdaa075c4ff0b8e 0xf8a11ec8b709c6 0xea42ed836f001a) (w 0x15244e284370142 0x193c1858311047a 0x22dc41487ed0ef6 0x30444b388650ce6)) (q (w 0x14745a089d91282 0x171c15583390782 0x19a43e381cb09fe 0x2b7c2428496801b) (w 0x259c290800d05b6 0x8ac29e85c71822 0x1f1c28e8b4109fe 0x20a43bd820d0bfe))) (q (q (w 0x3411b89cc801b 0x8bc115822912d2 0x20a43f6877b01d6 0x14745a085bf0bce) (w 0x171c15583390782 0x8843e3883b09fe 0x363e3851d1682 0x19745aa8203074d)) (q (w 0x27bc2278b8281d7 0xbbc24486970cb6 0x209c3f5877905e2 0xe6c1d1842c8397) (w 0xdec0e586e306e2 0xd040df80eb06ee 0x11c43fe832f0ea2 0x13fc41387eb0ef2))))) (q (q (q (q (w 0x259c4328681116e 0x211c41f80cb1396 0x113c1cd88f28197 0x10ac2c888448397) (w 0x16bc222848107f2 0x314c29b84fd096e 0x824164883f0726 0x225c42f87950406)) (q (w 0x211c04d89d911ae 0x54c0b7871d0036 0x28243d7420d8fb6 0x4ac10f80091462) (w 0x6fc3c5829b15e6 0x18ec0f982a30f8a 0x1d43af820d05a2 0x11c442387fd02ca))) (q (q (w 0x54c3ed87950036 0x272c46388970bc2 0x83604d886b0c7a 0x12dc2c488710965) (w 0x2acc227885a8443 0x884442852506f6 0x9940618b350922 0x1de4139826f0f5e)) (q (w 0x19cc3ed88270fd6 0x276446b892510ca 0x7cc0df884704d2 0x1e5403a81f50316) (w 0x20fc04d89cb118e 0x16b413188848443 0x31342cf855b096e 0x20e411088450856)))) (q (q (q (w 0x276446b883f0196 0xb3416382690136 0x54c40687db041a 0x11c43fe801b108e) (w 0x88610d8138841b 0x5bc3af871d041a 0x54e0a987db02ca 0x2552106c145021d)) (q (w 0x1aaa0a9c7db02a6 0x18ba115c3110b12 0xcfc28c422f8136 0xba429a85dd0c9e) (w 0xdc41c9821905e2 0x20e419780cb0396 0x54c41387eb0ef2 0x11c43fe880d108e))) (q (q (w 0x6c04d89cb116a 0x47c0ac87c515ee 0x20340a981210236 0x20c2065c16f0e3a) (w 0x211424584a30efe 0xc441fc84010d32 0x1cc48b86fb0bba 0xe8c01f832b06d2)) (q (w 0x10fc220815f1706 0x1de40b5873f0196 0x1ff440688270fd6 0x23c444b898708e2) (w 0x26c43285e513b2 0xc3421b836a8397 0x193c17486fb07ca 0x1f6c0e5844f08a2))))))) (q (q (q (q (q (q (w 0x56c039806f0bba 0x211c41387eb0ef2 0x232c23887fd101a 0x26c4e588b5112e) (w 0x2fe40a941cb8036 0x31c06a873f0f5e 0x1ff40e5815f0186 0x26c43285e508e2)) (q (w 0xe8c0678a4682a7 0x1ff440681530397 0x23c444b88cb08e2 0x26c43285e513b2) (w 0x54c06587da82a7 0x32c328881a8197 0x2b2c2658bbe8197 0x2db20a9c2170962))) (q (q (w 0x2d245f342378ae6 0x1f745a48538847b 0x27644a085450aba 0x26e4241823d043e) (w 0x2b2c0d1809b0b42 0x6c40fd424383aa 0x58a123c1d50346 0x29d403b87df057a)) (q (w 0x2d842fd80090486 0x8cc0658247160a 0x8f40d1888b0462 0x48433a423183aa) (w 0x1f72121c7cf102a 0x91e3e6840504f2 0x1ed412388f50485 0x3840618be70462)))) (q (q (q (w 0x35c39680b10346 0x235411e81d70012 0x2f9c0d184bd00ce 0x9e42dc87dc847b) (w 0x12cc39687cd096e 0x8f401280db130a 0x26c46a8be704d2 0x27c40a340258346)) (q (w 0x90e118866a847b 0x2d1c0da81b90595 0x90e12182478346 0x28a44f989410261) (w 0x242c17387cf13b2 0x19c30281b90906 0xb2c0fd81ff037e 0x87c12380cb0486))) (q (q (w 0x26c11887b5004a 0x29da012c7830346 0x2dba098c0250926 0xa640cf8ba70c9a) (w 0x22ac0d181310526 0x4c63c180250926 0x124c098860517cd 0x124c0688783004a)) (q (w 0x1ea068c0250f06 0x6e44858021127a 0x85c165407b8f06 0xf2a03dc78300f6) (w 0x68c5cc80090776 0x4c606880250f06 0x1f6404d84b70c25 0xb9c11e42318e16))))) (q (q (q (q (w 0x26c10182311216 0x1c2c03d87d90f06 0x8f203dc3c50262 0x6d448582e70136) (w 0x1ec0ff870b0fb2 0x7fc10b87830346 0x1ee3c181a300f6 0x1ee03d80690e15)) (q (w 0x4c603d82150f05 0x1f7461684050cf9 0x1f34396827916f2 0x235407080b101ae) (w 0x1b141348009046a 0x1ec09882cb1732 0x1e0c0d1802501a2 0x101421240258136))) (q (q (w 0x168451186f880f7 0x3862ae833881a3 0xd02098c9f116a5 0x5cc39a4231890a) (w 0x1c1a121c72d047b 0x1014407424780d2 0xf8c1f283a10e66 0x9461cc8aaa849f)) (q (w 0x1f7212bc06911b9 0x203a12cc71f02de 0x98e04d883b1702 0x1f3a013c0270195) (w 0x12a400d87df022e 0x2dea08bc09b0e9a 0x1b9c45f88f10026 0x1f7c065886b13b2)))) (q (q (q (w 0x26c3a684a90036 0x6bc29c4013822e 0x9ae13d8295022f 0x1e7406a81910131) (w 0x23c454787d704d6 0x118c5bd811513b2 0x1d34009801b0f6a 0x26c02784a9082a)) (q (w 0x111413f80e28323 0x6fc07583730902 0x13fc1a087510906 0x26c4e58967116a) (w 0x12dc544875881d7 0x29242cc8483091a 0x18e43a4427f8856 0x9ac3ac8483001e))) (q (q (w 0x394573812f11ce 0x11bc2d6835d06a2 0x15cc5b68481088a 0x3ac3ad827f0ab6) (w 0x225c43589870dce 0x161c00d846316f6 0x1054215819102ca 0x26c02784a902c6)) (q (w 0x2ac20c8c4a908e2 0xac1718205003a 0x11bc00e811c840b 0xac23e820515f2) (w 0xe540748748823b 0x72403581650b0e 0x12a400d84630322 0xdac2008b5e81d3)))))) (q (q (q (q (q (w 0x1e745a28ab51432 0x3a43a6876b0fa6 0x22d40c881c9009e 0x118c4ec88f11396) (w 0x282404d84a90036 0x81620a800b16f6 0x5942c380eb0eb5 0x1d3454787d684d7)) (q (w 0x118c4ec88f104d6 0x26c2548b7b0036 0x9ac561820484d7 0x12041b983891752) (w 0x6c2388009023a 0x476254841502c6 0x81620a8a9d02c5 0x11041b381ef0a51))) (q (q (w 0x35404c84b91232 0x1f545a2811508a6 0x3a43a687d90f3a 0x261c0c881c9009e) (w 0x23c443586bd112e 0x12a400d846313b2 0x13ac007427f8136 0x7640eb80a50523)) (q (w 0x24a41ae848083af 0x30c0eb84f70a36 0x21942f2826b040a 0x11c45bd827f0036) (w 0x29820ebc09b0952 0x114c240875906e6 0x281c0528441088a 0x9fc0eb832900aa)))) (q (q (q (w 0x272c4ec88b511e2 0x6c2318471009e 0x26c13584a916f6 0xb7c17f89e680ab) (w 0x9ac02a848d1542 0xc254801b08e2 0x6ec0dc810e80ab 0xa74056827e814b)) (q (w 0x2fb42ac82a3091a 0xe644788a8f0fae 0x1ed44d9889f13b2 0x1d34009811508a6) (w 0x2dec00d846308e2 0x15408e80050952 0x4943ac40ad8136 0x261c59f8483091a))) (q (q (w 0x9ac0748897046a 0x47405681650b0e 0x6440e4801b00aa 0x26c2548471009e) (w 0x14a4166886c80ab 0x21ac35e84bf06f6 0x16940e940ad8136 0x26c16482c710ee)) (q (w 0x9cc559858481d3 0x21da08ec09b05a2 0x474166853d0ad2 0x3a442d844f0c9e) (w 0x18f435e86e7015a 0x1d143a7875710d6 0x2b604d81650b0e 0x1f5c61681670205))))) (q (q (q (q (w 0x1f642d689810ab6 0xfc48b40e98136 0x286404c83070022 0x1694616879d01aa) (w 0xe643e9876b0ab6 0x253c2c540118136 0x3a415c80110bea 0x1af437388f10882)) (q (w 0x27641cc839b10be 0x1ed44d9889710d6 0x4c3ec811508a6 0x2b43a6876b0f96) (w 0x2724231833f16f6 0x106402781c90036 0x12a420a805507f2 0x1d22008c09b0322))) (q (q (w 0x173c09d821f1462 0x16bc17280e5058e 0x1d8c4c484fd06ba 0x2d9404d844502ca) (w 0x225c2f0886b0dce 0xe4c00d8471009e 0x26c00884a902c6 0x2b4454c837080ab)) (q (w 0x2e0c1978159023e 0x225c4658a7108d6 0x276447889cb116a 0x123455b40ad8136) (w 0x21b403a816081cb 0x80c10c84b7001e 0x7242388c530a62 0x29c19f84150c66)))) (q (q (q (w 0xe4c02a848107f2 0x26c254801102c6 0xe644f7844281d3 0x120c24486f90d2e) (w 0x2b4407484fd09ca 0x12740728a71065e 0x18cc3a787450a76 0x259c45a88971196)) (q (w 0x2dec4ec88f11396 0x29c17181650036 0xe4c02a848107f2 0x12a40088471009e) (w 0x39604d8163082a 0x29b428883991441 0xfe407287591312 0x154053848105c6))) (q (q (w 0x13c1c988971196 0x594319801b08e2 0x58c20a84a90022 0xe4c31a40558136) (w 0xe7c0da81e2814f 0x114c3e9876b015a 0xfe419f801b08c6 0x13c3a680a70902)) (q (w 0xe4c02a847116f6 0x29e254801102c6 0x2864251822b1461 0x1e743ea8b45043e) (w 0xcac4de85570906 0xf3c236813b0fae 0x6342378a8f0882 0x261c47883990736)))))))) (q (q (q (q (w 0x27644d980a70bc2 0x13c08a8453112e 0x11c43da846316f6 0x1f2c3e980130036) (w 0x4428e80550e9a 0x26c0b184150952 0x126c24c85f48023 0x7045ca40138136)) (q (w 0x305c123405588fe 0x6d423f8764814f 0x3962a684aa815b 0x3942ac825d0969) (w 0xbfc23480d716d2 0xc7423f8471186e 0x4444c5866281cb 0x1d40a886a909da))) (q (q (w 0x3c06182c10a9a 0x1acc2a8827104be 0x15f400880e5035e 0x11f41b9801b08e2) (w 0xaa4056805508fe 0xe5c1ad835904f6 0x1544ce8295063a 0x2dbc044800e81cb)) (q (w 0x43c08680bb01da 0x6c57d80110376 0x11fc2cf899d015a 0x15602a847101ca) (w 0x26c3b888851499 0x225c2f08c168113 0x1d452f40ad8136 0x840ff80e5801e)))) (w 0x3a604d84b305ce 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(6,614088988508747883508341940279),(7,1425454),(8,1990812),(9,8389435484),(10,14362820694),(11,8560262142083443318919),(13,2072801),(18,127005874454574),(19,1761394),(23,238047421874214),(26,886440030163260555902432714842),(28,465521976776258930930501771351),(29,15033811097),(30,623994928667409458959724453935),(34,1121523313090437255),(35,9298280541962477576307),(36,911196412949682883474706063431),(37,886440030458426484283031822426),(39,1753174),(42,9187491973534829453456),(44,138555110105305),(47,15436218470),(50,96217066512522),(53,1278049),(54,1053968771003711502),(56,73450914353572713774268550),(61,544983388365463574),(62,11678122127),(63,117659959230615),(66,1745010702),(68,1080943082386096175),(75,1094503917571219660),(76,70370489188366),(77,129),(78,104584701487576381735501911),(81,1053967119858139311),(82,128107601404052),(83,93698466283542770172084239),(86,47832514355238),(87,13873068553795116367962),(90,8966081500107618345143),(91,1094501716333125815),(92,1179738),(96,8892389114248965783727),(98,7932928700348475007112),(100,9298240006267967611082),(101,1982578),(102,4722929496052166516823),(104,5030639284645523608568302324736070),(110,7933018772341022417032),(111,64985555771057029763932296),(112,4612231017211802509372),(113,134156727894237),(114,95666102206534),(115,72544035498885959733739567),(116,8560329678483318956112),(117,73450545549268138234568795),(125,8117414171427267051666),(133,129207784546445),(137,15636742159),(139,1121524412870754487),(140,14351864159359312551942),(145,481935193746563098),(146,13208413754460270772311),(147,27202970889757340920266758),(150,116558434312331),(151,8707921672963255632080),(152,576519582283071558),(156,8892344050211722829969),(158,8560329699376321839247),(159,517946396431958042),(161,136904701427887),(163,1504264402646474766),(167,12214992950),(169,1085496718316454063),(170,8117414171427267010700),(174,136905372664016),(177,1278096),(180,4665404862538723675847114367557646),(182,111834013960417611940257874),(184,1008927275427774604),(186,7342856267819662037427588050796586),(187,12765664862997775466522),(188,7342856270845887814182767992504394),(189,139104396075234),(190,12416499727),(196,1805998429646979106),(201,108207346902780901425987648),(202,126451421208593),(203,203425893236837),(207,128105386918038),(210,69821111196306788768161806),(225,8966176093294126874824),(226,1094498968627798199),(227,235846989168654),(229,104584702257691367991099411),(230,12618608874393092939858),(231,34714856600951611569901554382139746041323986518050),(232,623995835472481667524687380634),(239,12483428410),(241,1085496716571312273),(242,126453501706305),(244,1035876298645831702),(246,4561019683444316522963989123113773606627647522),(247,3288653839),(248,35738154893360),(251,1010196854678500961020067512386),(252,8301958157414907936913),(254,11437526309087952166962),(259,1612345298024849446),(261,11693407051768969978620065752717767249644155453446),(262,66801121355896757796577416),(263,199027308847139),(264,12483043386),(265,828762948696744074),(272,1085491215791759505),(275,1396214296614469687),(278,11289668611578937106450),(279,32989308600346),(280,109412398879118454434881627),(283,9187582064221826457745),(286,123155503390744),(289,15033630744),(290,511805950012342414503419243233543486767170),(291,100065222246415),(293,136351656902713),(294,12766227891567956033595),(295,103372307846721725492936726),(296,1932160244524965910),(297,2211030263823540322784191168659484),(299,1504264404861640721),(300,16644178040),(301,102264984453263),(305,1117021358502051854),(312,1094477526137757862),(321,517963990832963606),(322,15704342545),(323,9003105611335123452051),(324,75264192524140601371189414),(328,157241839927318),(330,1121523865665069209),(339,111829881506892948957519927),(340,1121530462734835865),(342,1835160),(344,129207784521771),(349,1245281),(359,3320792277422692532268),(374,13208337187768711700553),(377,747778653221185014048957448206),(381,12282372246),(394,111230326070596803785916464),(396,517964540790104090),(397,1135044011537080521),(400,424),(409,1843286),(411,100957481266341228285886534),(412,563013732679901244),(414,12766651160112598310992),(416,13356005721448725102683),(420,4722884453457749278807),(422,129661279064764051601571852),(425,129207784546474),(442,1089999758523105306),(444,6936682921528885657740),(446,15827698274045075341326),(447,108208011476459914353393751),(467,11812552719),(475,138548129792065),(476,828762948562706598),(477,1094477526070321287),(482,9866182799),(483,133605831123122),(488,138550948364315),(491,12618392664777339625542),(501,134706416558269),(505,136349643374657),(506,16644243576),(511,12215091254),(516,9298212957725321977899),(519,56630755123222),(522,1278104),(525,166029477404710),(536,8634112177563386011744),(547,1288079525166833686),(548,136905506881749),(550,1058470170803527819),(561,16912711804),(562,16107372656),(563,11745239175),(564,972878686863958166),(566,133605831188693),(572,138548666662977),(579,194620672491619),(581,194621209395299),(592,4722884429816101527578),(594,1008903083084841096),(596,1835164),(605,15033835695),(606,101716570980494),(608,7627077366491404415415201427030088),(609,8892389117548709028049),(610,954846693886656655),(612,1085494517279613073),(624,63145347830456800377835441619514777626),(629,157233317101590),(630,12323479010008984322062),(640,153825742750172195952898288657786420150278),(646,1099011914909532372),(663,990878239617548315),(668,1121499123901980838),(675,128653061865537),(680,118759537975446),(690,757657087291571744494617780242),(728,8965964399368870273158),(735,3539072),(736,563016481593196636),(737,563013732679901276),(739,563009333223759931),(740,544997684231733304),(742,1089982722804727947),(745,136905574064337),(746,14351864145614343323654),(748,1747451634491162658),(749,14942159955973048975366),(750,15089733908562725388294),(752,3449143),(754,3514655),(755,3547451),(756,111829881547431942942285874),(758,8523413693229625106566),(761,12766281934768450797660),(762,576529479565672540),(763,3350817),(766,3187043),(771,4722929482855208149042),(772,166029410197518),(774,12618090917005437362198),(775,972878684850651281),(776,58830449360938),(779,3547439),(781,131951596798017),(788,576493741612089370),(789,3547447),(790,1558366973212573755),(795,14020088512500852293692),(796,13208332681419566800943),(797,11806479192865622130736),(800,3547457),(801,9298244509318174605513),(805,3285347),(807,15052993570294320398402),(809,114856808354456190638047291),(812,3285353),(814,563012083009585200),(815,8929061901822569136274),(816,463901001410535438),(819,9298280542513307295960),(822,136905372827873),(825,3514711),(829,9187564043226314358984),(831,12765664863547799822362),(832,3514715),(833,1085494516071473297),(835,138554169589835),(839,66498742205441671552974988),(840,1090000867430719627),(841,16912449561),(842,8523350641186648252554),(846,413),(848,136355885326525),(851,309521584144435491191459954722),(852,129758144512209),(854,9150639029324163661929),(855,10201284673),(857,136901480022191),(859,1044962122311319761),(861,1135039055814598703),(863,13651153631026661179442),(864,11585037196439035527179),(866,1040428282691068039),(868,1053908840372183095),(870,127005875183763),(871,1013428677374443677),(872,1540297598853333017),(876,1040455773099253926),(878,1013430876934668433),(881,4722776358269995270214),(884,12618536779965415292950),(886,16644833400),(888,4722848424660730306640),(889,101167352135815),(892,9298276039463033012434),(898,76171514204273961841959128),(905,73450877460084016599351430),(931,547222695745580433061920735368),(936,576520133112717354),(952,131951059410991),(962,12618090910408166268950),(966,12618090910408166268998),(967,32438948806682),(969,1094503917571096746),(976,432),(987,9150548933144977547322),(1061,13577348635934797389872),(1062,10201727040),(1064,1085463728604979342),(1065,1089973376754573487),(1069,517249969361711970492114158092102511591458),(1070,8633859946850014077069),(1071,3449209),(1072,132506923434189),(1074,3506304),(1077,3383424),(1078,576527279736946744),(1081,247615514018863101733507317766),(1083,576527280542253112),(1084,3481959),(1085,15705309290),(1090,576522881690370096),(1091,7627097172625338603273428251639856),(1092,3547423),(1093,1058448728514674830),(1094,828762948495417479),(1097,157240564826126),(1099,3440768),(1100,66800826230520022209536136),(1101,131953878499355),(1104,576517382991380494),(1106,20771641885506027784754795814830170146),(1107,416),(1108,2028478672963555933725056765018140),(1111,136901748514951),(1113,129206643695786),(1114,3481935),(1115,3514703),(1117,102814874558598),(1118,1360219038525284394),(1119,3416379),(1120,10470228112),(1123,3481903),(1125,3449175),(1129,420),(1130,1040432131183337622),(1131,3416445),(1133,12618608837559453409302),(1136,136904701657304),(1137,8634040080387332194393),(1138,1058448728581857446),(1139,1062978718233223343),(1142,1094504467595583658),(1144,3416411),(1147,428),(1149,14429905049),(1150,1135039063265132753),(1153,30790016974870),(1154,132506654916783),(1156,8486466127797655748697),(1157,1044962120432017583),(1158,1040432130981970062),(1159,1008909683174793355),(1161,963886328935800966),(1162,8634112172066700132366),(1163,2028466291749516060052333485178886),(1164,13208413754460270542886),(1166,842269899086766219),(1167,8892267492866079768721),(1168,842274297670213779),(1171,108207716328554185647472710),(1172,138554573168849),(1173,3449203),(1174,63779392733266),(1175,792727552393306248),(1176,1414224295265525786),(1177,1135039612953886896),(1178,1135039612953501872),(1180,16624574905800796888285198),(1181,96768768565387),(1182,132503433502859),(1184,3416435),(1185,11142315338119445266446),(1186,1117021357562339383),(1187,4462667441652123926058495919726737),(1188,127558852329543),(1191,2535600816102142132265419658395682),(1195,1013430876397731993),(1198,133603213631638),(1199,9298149907332754260108),(1203,3481963),(1205,11812519951),(1207,3416427),(1209,481918149437308975),(1211,132506722107501),(1212,1612416766616289350),(1214,1080959577744744497),(1215,8965964399369407144070),(1219,3449191),(1220,16175169744),(1223,136904298930380),(1224,9298280542513307254996),(1225,113643749955257344492765209),(1226,16712106200),(1227,16711876785),(1230,132506252378321),(1231,1094477526070509718),(1232,1094477526070542490),(1235,116561923940489),(1236,6789108968389319221384),(1237,119311374540934),(1240,563016481593032760),(1241,576511335945879578),(1244,9298240006267967332527),(1245,127007620407462),(1247,1040455772025577647),(1251,8633918497494601515146),(1252,123709622419609),(1253,3473536),(1254,563012083009781840),(1255,132505110650929),(1256,203417369329699),(1261,13208413754460270772294),(1265,576524531696156754),(1266,15503999174),(1267,133606435250374),(1270,13208918158718316372055),(1271,14942272563556993163270),(1272,2744448),(1273,70373710807054),(1274,166037463359530),(1275,12214607926),(1276,32040297801453765893636102),(1279,117659958722583),(1281,100616455266454),(1284,12282175623),(1285,9298226493270062104711),(1288,123709890822301),(1290,247615514018863101733507391494),(1291,1044959372725772352),(1292,576509136654090295),(1293,157231907782663),(1295,1932100870829899790),(1299,517972787127312410),(1304,1396163716999209010),(1306,123709823778905),(1308,103373709506519208892252182),(1309,133605831155925),(1311,1044962122311319752),(1313,1414180314800414762),(1314,1058448728581857422),(1317,7674638264415126954119),(1318,16107307120),(1320,1558296054712582203),(1321,129758144512204),(1323,129207784259722),(1327,70374113460238),(1329,851278747542053002),(1330,1080966727188471920),(1332,56630687957006),(1333,129207784399023),(1334,1540287703315832914),(1335,72540272106373802984562775),(1337,136904768684215),(1341,8633913992245169733770),(1342,100617059180686),(1343,73449143452635238231269527),(1344,8117337594290481823883),(1346,15089999657227778498594),(1350,2028456387322249135360833805762570),(1351,1558314197728321565),(1352,70374113493006),(1354,4722884447410435317786),(1355,100617059221646),(1357,13651153631026661310514),(1360,1135039063265132748),(1363,9187564045425740357849),(1366,2028466291749552949036331521163270),(1367,247615514129584100224161562642),(1370,1558314196654506013),(1373,8117522258917835604108),(1376,990895282651816076),(1377,76171292834334579537576138),(1382,76171477315286115515269330),(1383,83572547919888),(1385,1094504467595583690),(1388,183624683593798),(1393,127008761258150),(1394,2028448957264014187361744988528646),(1397,129205167054990),(1398,9187564043226314383574),(1402,66498447057536491931697290),(1403,1090000314990715025),(1405,1135044011537137876),(1408,6936818031166705787020),(1413,11437499272096421175334),(1415,1040455773099180175),(1420,1504258906229702670),(1421,569517102982069618609310728327),(1422,9298149907332754260116),(1424,1540279456911474743),(1425,1835152),(1426,16912449553),(1431,16912613500),(1435,1612345848116207654),(1436,846779546095444138),(1438,824256600088977543),(1439,1135043461848514738),(1441,1040455773099180166),(1442,126458199072832),(1443,1094503917638443174),(1444,12416573610),(1445,1558296054712647739),(1446,121510397894802),(1447,1085495068646342832),(1450,1504261105521393678),(1451,183631797108750),(1453,794714),(1454,6493956555211755569288),(1455,247615514129579596624601300998),(1456,101167351849095),(1457,1058470169796796554),(1459,76171219011303095710113958),(1460,123709286932626),(1461,788210208870621318),(1462,123709286916241),(1464,9150422813657874776121),(1467,1072109273214080733941170888747),(1469,1278042),(1470,224308023345251),(1471,9298244509318174744777),(1473,1558304301117038618),(1474,9150404794861318774800),(1477,136904701657263),(1479,963886882651439303),(1480,183623811121199),(1481,9150548930945954291766),(1482,131955691233424),(1489,1135044011470176432),(1491,6936818041062713122950),(1492,14027415690),(1493,1135033558256771143),(1496,9298276032309361516649),(1499,1630361895557619754),(1505,76171477315285562806436023),(1509,9150675031733708955702),(1512,1058449279075877039),(1514,1932092074401251350),(1515,1094477526137757831),(1523,1040432681274720431),(1525,563016481593065532),(1527,511805451490984386646572047264784639754274),(1528,11437499272096421175318),(1530,576524531696025650),(1536,96768767647783),(1537,117659959230487),(1538,8117486230120816607376),(1541,100953939833753197487767566),(1544,28455182449),(1546,1504258906229653551),(1547,1396163716999208998),(1551,138554573168781),(1556,114358941237388),(1557,126454038577217),(1558,1099011913835569335),(1563,1040432681274515591),(1564,837770698042949747),(1571,824255500577259655),(1574,1121530462734844057),(1575,1693423836756484184),(1576,1121529913650503855),(1578,136905372663992),(1579,16913195132),(1583,1053921483749416976),(1588,12483518599),(1593,127005875183766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087246 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d43b8816901cd 0x9f402a40e7801e 0xf4c13e860e80ab 0x11fc00d8afb132a) (w 0x8dc626410380aa 0x15613e810300aa 0x1122081c09b1109 0x18a087cb6d08fe)) (q (w 0x2aec1ad8c05025a 0x2d3c44580e6823b 0x2d1c0d88373078a 0x39e238804f0356) (w 0xa5c27b899d1251 0x11f400d8ba915ea 0x4ac5a781d08277 0x4ea0b0c01b03b2))) (q (q (w 0x58453980e7017e 0x11f402a811d0582 0x43c0d880110036 0x11fc2e985730b2a) (w 0x17c50f8614817f 0x6fc00788bd00ea 0xe1c1ac84f711ce 0xb040b08ba9017e)) (q (w 0x445a3804f023a 0x15cc2ca81ab0362 0xdcc00d84710ba6 0x2fe087805508fa) (w 0xa5c0ff84c50299 0x39e23e811d03ba 0x3a623880e91635 0x3a400481290e25)))) (q (q (q (w 0xdcc0738b4900fa 0x6e400881b70356 0xb7c238807f0362 0x4ac34740e786b6) (w 0x11f41ad80e7000e 0x5f427640e78022 0xe5c4dd8865116e 0x29cc499857301ce)) (q (w 0x6e40d581b1132a 0x15423f837308e2 0x26c00d80bf021e 0x39e1428718817f) (w 0x4416085730239 0x6c08780bf132a 0x2fe02a847f08fa 0x6c23f81b91321))) (q (q (w 0x301446040e9817e 0xb8c160899507a6 0x15423f847d01d2 0x224c15040e98036) (w 0x26c43285e509de 0x242e6844c821f 0x43c47082fd0052 0x11c4601807f0476)) (q (w 0x14bc20a40298cda 0xa4003806302be 0x3c03a88650bca 0x2e545b38ba300fa) (w 0x26441e98c0305c6 0x6c40db899514e6 0x11f423881b90356 0x2fc18d805508fe))))) (q (q (q (q (w 0xa604d80e90036 0xb9c17f86c501c9 0x26c23884910966 0x22dc4b584ec80c7) (w 0x18c55088e110ca 0xe240dc81ab0362 0x2fc18d80290726 0x11fc1b9801b08e2)) (q (w 0x29bc42140298136 0x3152031c09b106e 0x167a03ec02908fe 0x120c47e407f822e) (w 0xe8406689e30fae 0x156c00d87df0f9e 0x1f423f80290b3a 0x26c238804f0196))) (q (q (w 0x19c58784ec817f 0x1aa40d7847103fe 0x80c10484fd001e 0x12dc1b981030a46) (w 0x2fc23f80290b3e 0x219445b886b0d7a 0x1f402a861b0136 0xe8435740e5817e)) (q (w 0x2fc072848313c6 0x156c02a8471009e 0x32c23f80290b3a 0x28e40bb40558136) (w 0x1f3c06381210742 0x23c4065872d0f6a 0x179444b88cb114e 0x44a05fc09b10ca)))) (q (q (q (w 0x22dc024836f1722 0x11c443588650d7a 0x167c26784b706e6 0x26c03e847f0052) (w 0x152024c471009e 0x11fc014859d046e 0x40c52640298092 0x2434044800e8093)) (q (w 0x14c11c84f7091e 0x2da412d81330aae 0xd3c1ad8ac102a2 0x4423e837305ca) (w 0x6c2bf850d133a 0x122029c4710052 0x8e412e81bd0406 0x43405d8b690aae))) (q (q (w 0xb7c18e8037180a 0x47423f837300a6 0x24a423e80110582 0x6c014857f133a) (w 0x1c8430387088093 0xc52029c09b02de 0x1af405c8053004a 0x80c10e81eb10d6)) (q (w 0x155c10f825d037a 0x35c07d8b6901ee 0x11fc23e83730aa2 0xa425b80110036) (w 0x652029c09b133a 0x1ed43858069034a 0x57a02ac471002a 0x305c31d812103de)))))) (q (q (q (q (q (w 0x5bc5c287210e12 0x11c400a801b01aa 0x53c05c805500fb 0x225c2f0886b0c7a) (w 0x26c01488650bca 0x12452680530113 0x11f400882c1023a 0xa400d857f133a)) (q (w 0x9dc0448a4c8093 0xb0408e899d0092 0x126008847d0036 0x73a029c16f159d) (w 0x1b6c3738225089e 0x4844358bf5152a 0x1c24386855d0556 0x1c2c38d87030e42))) (q (q (w 0x5bc04d83a10e3e 0xa423880150172 0x15405f40898036 0x32c05c80890fb2) (w 0x1244ce8471002a 0x27fc1238c0a8093 0x130c0e1405581aa 0x34c5564089891a)) (q (w 0x57c0e5836f06da 0x232c2f288b70d02 0x1dac3e9889710ca 0x1a405c816f0242) (w 0x3a05fc09b002a 0x35c2238009127a 0x11fc2a880c301b6 0x17940b586ff172a)))) (q (q (q (w 0x2fc385871110ca 0x11c41b98049076a 0x21ca05fc1df0136 0x72c06a87670f4e) (w 0x262072c12102be 0x1ef43b480d5142a 0x5bc3e780e50f36 0xdbc1b682e905e2)) (q (w 0x232c238801500d2 0x1a0445b85e5112e 0xed41b9809b10ca 0x1c2a024c0bf0092) (w 0x124388870700fa 0x219431e85e10bca 0xa405f886b112e 0x169c19e40498136))) (q (q (w 0xb440df87190ea2 0x62c0f782011116 0x11c4027826f014e 0x18f438387110e42) (w 0x22dc44b85e110d6 0x3c03388650d02 0x1f604d801b00ea 0x334053c0eb0195)) (q (w 0x26c238804f08fe 0xdcc03e870a817f 0x1f6014871f0092 0x46c43983fb07c1) (w 0xba4178843b01cb 0x1f41b7836d0132 0x225c43288cb116e 0x1c54014871f06e6))))) (q (q (q (q (w 0x1c1c06a87110e06 0x1f604d8471009e 0x92c45080ad0f51 0x6b400f80ed021a) (w 0x2bac0fd83c50316 0x75410b81531692 0x13c024847f06e6 0x1f4034802908e2)) (q (w 0x2ab41b640ad8136 0x21941da88b706de 0x34c3b387a7133a 0x26c1b980cf01aa) (w 0x2fd404f815e81d3 0x32c5e585e510e6 0x26740448865076a 0x1e9c3d987a9122e))) (q (q (w 0xe341b98a690ece 0x13c17882e901d2 0x22604d832b0662 0x60c0c281811271) (w 0x3de1da899c813f 0x3dc43980131055 0xba404c811b0872 0x22404f809b05e2)) (q (w 0x219445b836d01d2 0xf9404d8373009e 0x22dc0af836d0876 0x225c43288cb0bca) (w 0x1a4056800f01d2 0x11c4027802900fa 0x4e04d801b06e6 0x22f2044c09b14bd)))) (q (q (q (w 0x239c27b800f037e 0x185c024801b1252 0x26c00983290b7e 0xdcc03e80691522) (w 0x279c06540138136 0x208c48b80e48133 0xbc4198832b02be 0x1545aa820f05d2)) (q (w 0x22dc4b3836f06da 0x21944e588cb0bca 0xdcc0098263112e 0x1a40148471009e) (w 0x4e05c809b00fa 0xf542a880d70765 0x11c400d80bd0af2 0x4c014847f08fa))) (q (q (w 0x1c6202ac163133a 0x9744dd407d82de 0x22cc1cb86910542 0x31cc06d800903b2) (w 0x1f447e84910d9a 0x6c06680551252 0x26c06580130092 0x268202ac01b076e)) (q (w 0x35c00488bb1502 0x267405e855101b6 0x124008847f08fa 0x2da461640ad8026) (w 0x6c4ae80d70afe 0x12401480ad172a 0x15405c40138026 0x126238804f0026))))))) (q (q (q (q (q (q (w 0xd6418e852b072d 0x120c1b786a9142e 0xdcc43289e3116e 0x11c43e687cf0742) (w 0x1f7c01487dd0aba 0x3343eb809b0036 0x1c2c3e787df00d2 0x4c06580490f9a)) (q (w 0x4e04d801b08e2 0x4c024c0531099 0x176c4f781ca8027 0x6fc3a8848b0d2e) (w 0x61c0378073074e 0x2452029c09b05b2 0xdcc00d847111fa 0x15604d80130726))) (q (q (w 0x23f441786f1106d 0xdcc02982030a4e 0x225c465886b0d7a 0x219402a86810bca) (w 0x26c00d80130726 0x20d4075882e80a7 0x11fc1b9801b0de2 0x1a604d80130726)) (q (w 0x14a056c6ad106d 0x2b4029c6a909fa 0x11c425b86b700d2 0x14ec00983930052) (w 0x14e29d805281af 0xbbc4c381ef094d 0x20dc41688970206 0x11c40348053122a)))) (q (q (q (w 0x35c009839306e6 0x1d404440538136 0x6bc17386d9001e 0x11c402986b713ca) (w 0x23f4404405386e6 0xdcc25b8069939a 0xe4c405801b1022 0x12e403440898026)) (q (w 0x202c04486b7100e 0x11c4029880f1022 0xe4c01483730036 0x6c47e40538026) (w 0x20b2034c0130726 0x5d206bc0ad166e 0x40a072c09b065e 0x39405680d703de))) (q (q (w 0xdcc23880550096 0x259c44b89870052 0x32c03480631396 0x26c00d80130726) (w 0x2d7436c885c8097 0x840da808d125e 0x27940dd81af05fe 0x11c40df804b0d6e)) (q (w 0x2360348013071e 0xb9c0da83a706dd 0xdcc23886b713ca 0x40c26f86ac815b) (w 0x12c1d382030a4e 0x18c04680ad00aa 0x219435e88b700d2 0x6c02980cb10d6))))) (q (q (q (q (w 0x4c1c9802906e6 0x12e238804f0136 0x25bc1a080690ff1 0x20043f887fb114e) (w 0x4c1c9801b08e2 0x15744f140538096 0xa3202ac09b0742 0x1eaa046c1210556)) (q (w 0x2343e081c503fa 0xf1c10f87d71012 0x20f45b680550196 0xa423888091076) (w 0x1784029804b0026 0x6c2df85e7112e 0x8541d340ad8136 0x2edc03a81bf001e))) (q (q (w 0x12c009837316aa 0x1a405689cb12ce 0x1adc1bf40698136 0x261c034880b0112) (w 0xe4c0148471112e 0x26c029804b0026 0x1fc2025c09b13e2 0xd142fa405386fe)) (q (w 0x177432b833715b2 0xdac1b7803f00e6 0xfe04d8865116e 0x149c2d582c50f9d) (w 0xf644d8823f17de 0x278c2a283a5007e 0x14c24680cb0aba 0x1b6c37389871256)))) (q (q (q (w 0x202c43588970d7a 0x203c3f1876f1022 0x2db41da84830fe2 0xa400983930096) (w 0x137400d847106e6 0xcc4221403f8136 0x46c0e54053823e 0x4540f3805a80d3)) (q (w 0x11042d7834d0a4e 0x193c2f584510a0e 0xdb403785dd0002 0x1dcc410806910e6) (w 0x1a04065848d105e 0x1b9c46585e5116e 0x225c43280550d7a 0xbbc169848310d6))) (q (q (w 0x604d82f105d2 0x21cc2ee81f70879 0x1794340806900a6 0xe8444b88651196) (w 0x1dec419848d0196 0xba417880011052 0x604d82d305de 0x48414782ab0fb9)) (q (w 0x1f6202dc0290f8e 0x276c3df40738326 0xaac03940898f86 0x12c24180130726) (w 0x32c24680891486 0x261c2f3805b00aa 0x239c24188970b7e 0x3c49484f7037e)))))) (q (q (q (q (q (w 0x41b583291722 0x12c5b683b5007e 0xa400980830726 0x604d801b06e6) (w 0x152410f827717cd 0x12c24680cb0906 0x3c5578b9080b7 0xa9c0bb87b300b6)) (q (w 0xed424187c907a2 0x20ac1b9801316da 0x32c1d0801b0efa 0xdb202dc04b091a) (w 0x1ce03a8b91155e 0x1b443a18af700b5 0x24ac24680cb0742 0x1df4039800f1092))) (q (q (w 0x1a0403480011056 0x22dc44b88cb0bca 0xed401f802910ca 0xdcc009804b16da) (w 0x128a01fc09b0036 0xfc5d888351756 0x261c24180011086 0x12c43288b7112e)) (q (w 0x6c01480130726 0x6238804f0136 0xe3c23880b5016d 0x12c24784930026) (w 0x2c2008872807f 0xb9c17f836b1432 0x1004353405b8136 0x12dc291858d10da)))) (q (q (q (w 0x305c0c5805b0966 0x22dc34080690d92 0x1b6c2f088cb0bca 0x1dd441187e70d7a) (w 0x21ac44b88651076 0xed41c780bf0f56 0xdcc014801316da 0x12c000848f08e2)) (q (w 0xbfa02dc09b0666 0x294007890b167a 0x151c03480bd00e6 0x232c2f28681043e) (w 0x225c4328629116a 0x1f0415581211822 0xed43ba88230fae 0xfc00880eb0136))) (q (q (w 0x2db41c7847f00b6 0x124c23883730026 0xccc0258001091e 0x4dc159817e807f) (w 0x7b419c85c31326 0xb3c32785690bee 0x139427381e1065a 0x1b6c3738967097e)) (q (w 0x273427f865d0d7a 0x1dbc404886b1396 0xfc40788050fc6 0xed4241808308ea) (w 0xa4009804b16da 0x26c199800106e6 0x1a42828ae48053 0xba417884e506da))))) (q (q (q (q (w 0x179445b868112ce 0x272c098832f1196 0x209441b889710ca 0xa440587e90eee) (w 0x2db41da84830666 0xdcc00983930096 0x1402014c09b0002 0x2d5403484e500de)) (q (w 0x1a044b382e905e2 0x4c446585e5116e 0x1a1c44b88651396 0x1fbc4088843107a) (w 0xa4400882b0efa 0x2db41da84830002 0xdcc00983930096 0x604d801b08e2))) (q (q (w 0x32a009c8ed0195 0x155c06540298aa6 0x12e24680ca807f 0x163a02dc53b0925) (w 0x26c2c540738136 0x22604d858c8107 0x16aa052c09b0b5d 0x8cc06540ad8136)) (q (w 0x2fe2b980ca816b 0x264206bc53b0921 0x1be406540e58a76 0x3ae4cf80ca81d3) (w 0x32a07bc09b1431 0x26c37140fb959a 0x43e04d88768207 0x32a089c09b0981)))) (q (q (q (w 0x14ec382411588da 0x47656980ca822f 0xd22094c50d0195 0x28ec065412b8136) (w 0x4de29d865e8263 0x91209dcac30195 0x14ec333414d8136 0x58629d83ea82bf)) (q (w 0x32a0b1cb3f0195 0x2f5c06541678386 0x5d613880ca82d3 0x32a0becbc30195) (w 0x26c314417f985a 0x63614380ca8307 0x13820c8c09b13e5 0x1e4c06541938136))) (q (q (w 0x69662880ca832b 0x12820d5c09b189d 0x14ec42941af8136 0x6f62d880ca8377) (w 0x26ca0e0c97f0195 0x268406541c38136 0x72e29d8af68393 0x3320e7ca7f0195)) (q (w 0x38c06540cd8136 0x7464ae80ca81c7 0x32a0e9c09b17e9 0x2dc06541d58776) (w 0x75e29d8374816f 0xe201ec53b0079 0x25c06540398136 0x65e29d8196812f)))))))) (q (q (q (q (q (q (q (w 0x82a038c0710195 0x71406541df8136 0x32c04d80d0838b 0x4600880ca8137) (w 0x542065cb850e15 0x121a068cac10266 0x17f42ea81190d82 0x176428481128233)) (q (w 0xaac05681190d4a 0x44c15a80e08233 0x192c32c8189090e 0x127c08c822d0c3a) (w 0xf7418586bf125a 0x1b9c3cf87670f4e 0x1e842f388d31256 0x157434e86db0106))) (q (q (w 0x34c1fc89b104e6 0xf5c02740e1819e 0x22a45428bea8227 0x1e141f0839d0c9e) (w 0x1e74089830b01c2 0x10644e4804f067e 0x4d43cf87670f4e 0x23dc339847507fe)) (q (w 0x157434e86db0106 0x94c05640e187f2 0x92a089c55d0c6e 0xfe42c089b101c2) (w 0x19cc3c287a281c3 0x10ac0278c0311ee 0xfe407087b1082e 0x1ca40b5879c81c3)))) (q (q (q (w 0x38400d87b28233 0x4ce13489b081c3 0x6c0c4c9f70f49 0x79e000895683c3) (w 0x7b64e4820d0901 0x7843d983b10135 0x2f40a286dc8137 0x1840458956828b)) (q (w 0x7b2045c0331422 0x23c04980610362 0x212c3d441ef8062 0x1ec425984fd0d7a) (w 0x10ac4d583630d3a 0x3b4086847b1392 0x1eb4040800700a2 0x86c0da82150352))) (q (q (w 0x410181b1010e 0x1e6a028c03108e2 0x41c1828ba7114a 0x50450881490f62) (w 0x20413e8145088a 0x7b43d689c903ce 0x25409c806100ba 0x1e7c3b387a700a2)) (q (w 0x1e7401881e10f66 0xffc0c4800103de 0x27240a2810680a3 0x12e404d408780c2) (w 0x10ac3d487b105de 0x1eb425980bd01c2 0x86c0da8105021a 0x1404380950362))))) (q (q (q (q (w 0x14400e8021003e 0x41ff803103de 0x53c0c48471009e 0x26e10f803e80a3) (w 0x74a028c0510231 0x156c04d40e18742 0x41618782ec8137 0x292c048805d0011)) (q (w 0x466556843c820f 0x8a45858c010515 0x5161fc82828283 0x11a0a7cbd511ed) (w 0x3920c4c67b15da 0x20a072c2e1099a 0x89c14e41d387f2 0x1f2a0f0c2a3058e))) (q (q (w 0x1f8a0b9c7e502e6 0x5cc23887e10206 0x40e16b82d505a6 0x3ea098c1310251) (w 0x1c1d8801b11c2 0x65417282f70676 0x2640258353012e 0x282c01382fe812f)) (q (w 0xb8404c83530026 0x4e00d804b012e 0x59a04bc3e9171d 0xa407d84710b26) (w 0x6c04c804b012e 0xa402588e08053 0x3ec34a81628053 0x12c52982df0052)))) (q (q (q (w 0x47402b801b0132 0xb8c52940578026 0x59a02bc04b00ae 0x4ec17080270996) (w 0x15c278801b05c6 0x9c5c740978026 0x6c04c802901f6 0x6a45a74029812e)) (q (w 0xb7c57183170276 0x13c400d80990096 0xa404b801300ae 0x424266824a8027) (w 0x305c1738269095a 0x1e8406a862b029e 0x440ce8a1100a2 0x140558b430316))) (q (q (w 0x4541cc83b10162 0xa6013804f08f6 0x45401488e101d1 0x9c239402988f6) (w 0x23dc03a81c68097 0x3c07580c300af 0x22ec0b48b490336 0x75c3e640978222)) (q (w 0x1cec51387328133 0x26604c804f02d6 0x22055ca650f85 0x572058c1d90336) (w 0x3ee26a8001154e 0x2842084c6af0f9d 0x10ac2cf848109b2 0x456000827d0022)))))) (q (q (q (q (q (w 0x4f43ea411d8076 0x31c030840f011e 0xfe4000804f131e 0x9b40f8413b884e) (w 0xa8c160853900a2 0x4ec4c780611576 0x6c40d482030092 0x108423d81b50366)) (q (w 0x30aa09dc01b132e 0x3dc33082e70966 0x2aec160853900a2 0x1cb44c7807500c2) (w 0xfe423d84210276 0x6a40d88997036a 0x12400d804f0406 0x8402e80808277))) (q (q (w 0x13641938093012a 0x2fc22f8a11134e 0x4f600089950902 0x204026812d03f1) (w 0x18404a8091005a 0x4ec09e8421131e 0x4008800f0092 0x30aa016c2ad004e)) (q (w 0x2394036804d881e 0x2aec0d680670582 0x18460180950122 0x26ac0a1898f0d66) (w 0x1084024821508ce 0x6c000801108f6 0x9c02783f9055a 0x6f40514081805a)))) (q (q (q (w 0xc0c0a481a51716 0x269c26c8327012a 0x12422f8a1108ce 0x40088481132e) (w 0xab44ca80bf004e 0x11ca016c02d0102 0xb60168027022a 0x9e40ce82890965)) (q (w 0x9c0984081899e 0x61c1038772804f 0x33441a40918302 0x201c3fb84730036) (w 0x9e403f40bf905a 0x4560818a8c80ff 0x114408a8a3507bd 0x20843b98445089e))) (q (q (w 0x14c2f2867300d2 0x20ca096c8f70d02 0x13cc27e80fb0b82 0x1a04096843d0652) (w 0x11c43fb83a111ee 0x5ec41a88070002 0xa8c0a840fb81ae 0x32460f84fd014a)) (q (w 0x168406b80fb09e6 0x21e04580868193 0x120408a83f901ed 0x22e222844f08a2) (w 0x4c07b8311124d 0x9341b48b5f0916 0x22c5a584411706 0x286c03785dd0d32))))) (q (q (q (q (w 0x1ddc3e1889b010a 0x222406a880b104a 0x21e447b86810f42 0x176a037c1030642) (w 0x40c2ee408b8206 0x4c608185d4825b 0x253a09dc10310b5 0x40c0a6413d8206)) (q (w 0x52608181de8287 0x722081c1030225 0x26c4814097812e 0x304247409b821e) (w 0x44e0d381368183 0x73c058811d02f9 0x2d40ba82611242 0x443a18277012e))) (q (q (w 0x952058c7df02d6 0x1ce13780730a82 0x179427580c3123d 0x1f7c0b5874311ee) (w 0x1c841c980b107a2 0x4e43a140b1964a 0x3c10c801102d6 0x1f7c59287210162)) (q (w 0xaac44387c68163 0x1a740f886bd0db6 0x1f5c0908122823b 0x1022091c7b50f9e) (w 0x30ac0f984b9023a 0x13dc036820907e6 0xde40308c1f0676 0x124233800f03b6)))) (q (q (q (w 0x14dc19088c708ca 0x6e4504802d0966 0x9a400882c10362 0x8400e8b61026e) (w 0x140018067003e 0x11c4634801b0002 0x1edc0468742803f 0x42461585c9080a)) (q (w 0x22fc232801507e6 0x21c0474021914e 0x12e4443874280db 0x7c41f98c2b02d6) (w 0x21e34e86db0d7a 0x80c1048c47001d 0x10142e44087810e 0x21c3ea872d0fba))) (q (q (w 0x95c385408788ca 0x21a08ec7d50fb2 0x11c400a82691412 0x25f2043c01b003e) (w 0x1d40fa82030126 0x3c132818b035a 0x4e6000888d01b6 0x5ac3a1808d0e65)) (q (w 0x4e40108b71029b 0xc84463801f08e2 0x87c00d88a7117e 0xa42010c0870de6) (w 0x9940df80c30402 0x2464090818b0f1e 0x1f543ec87dd0f9e 0x87c0108b450f6a))))))) (q (q (q (q (q (q (w 0x179443c80870de6 0x7c23888f70642 0x44c06184468043 0x48c47b80130bca) (w 0x1ed401287cf010f 0x842388015000a 0x234204800e8273 0x4c10f8a7b0f1e)) (q (w 0x14001811304ce 0x22fc09081a7003e 0x8020a8c01b114e 0x1d0c00782ab1262) (w 0x54406180db09d6 0x229c2f288bf02d6 0x69c00f801b11ee 0x4e401081518242))) (q (q (w 0x5ac504872a8043 0x8609c802102bb 0x860108a090211 0x5400280870049) (w 0x1ed2043c15108e2 0x2022043c08702ba 0x99c009821f12e6 0x5ac39980db0226)) (q (w 0x1f3c15581a7000a 0x44e3dc801b1022 0x3c09cc8510171 0x7c0d380870226) (w 0x68409c40878042 0x7d44e784a68227 0x1ccc06d8a030316 0x44c007807502d6)))) (q (q (q (w 0xbbc19088c710f2 0x792089c7cf100e 0x14dc04984b7166e 0x4e4101841a8273) (w 0x4e6000818b035a 0x2c4046c21f0119 0x111c061813704ce 0x8408980050272)) (q (w 0x42388015003e 0x21e446388f70bca 0x21c45388bf0642 0x282439640b18036) (w 0x17940588447018e 0x84043811311ee 0x42388015003e 0x68410b81fe810f))) (q (q (w 0x7c043800f0163 0xac03640218042 0x5940b7874b0e12 0x1ed40b5872b01b6) (w 0x8600f80010042 0x9ec06d842b08d1 0x1d4179402b8042 0x419088c70092)) (q (w 0x1b6015818b003e 0x1b2043c16b0e55 0x532036c00f035a 0x21c0368267043e) (w 0xac00d88a7117e 0x30e200fc01f152e 0x8c010802d04f2 0x2d7c316401f803e))))) (q (q (q (q (w 0xfe420186810902 0x1f5420788f7029e 0x1dac2388001168a 0x8606387cf0fa6) (w 0x31c01080570049 0x1ed43e7872d0242 0x2c00a802b003e 0x4c4e3401f88e2)) (q (w 0x114421e4021816a 0x53c1fe8aad022a 0x47c01083a10dd2 0xc06384eb0222) (w 0x1f4c3b5801f0016 0x19cc340806903d6 0x23dc2f284710f9a 0x9400d87df0f9e))) (q (q (w 0x157410f80e08043 0x36c3ee826701d6 0x1f3c010872d008a 0x11c400d87df0f9a) (w 0x27e2010c1a7003e 0x14c2a4877b019a 0x1a04495855d00d2 0x234c07085e50ce6)) (q (w 0x31ca015c3a111ee 0x15942a4405781b6 0x1a6430f84870a86 0x14c392812d0116) (w 0xe840b580cd00d2 0x23dc34086730bca 0x2c12488d31256 0x11e424e801f0502)))) (q (q (q (w 0x13c00d802100ae 0x12dc257400b88e2 0x87c2a280890906 0x203c13382690aba) (w 0x1ccc02280db186e 0x234c36d892b02d6 0x6c00588110d3a 0x12f2005c021034e)) (q (w 0x7c0d3817503aa 0x4c04b81dd0016 0x7c001800b0022 0x13c30681088017) (w 0x2fc47b86730043 0x1f52022c48f038a 0x23dc33980211856 0x122010c0c301b6))) (q (q (w 0x840ba81b10126 0x64011801d01b6 0x2c00f84710002 0x6fc01787a08033) (w 0x3ac00880970316 0x25200ec019003e 0x66c13281b1036e 0x294c0858989117a)) (q (w 0x1e8430b80190002 0x7406b8a57037e 0xde2010c0030016 0x282429b8415183e) (w 0x67c531829905f6 0x6c002800304ce 0x640f5801f0002 0x295c0df802113ea)))))) (q (q (q (q (q (w 0x1e8430b80d70006 0x262002c00b003a 0x14504804502ae 0x740058471003e) (w 0x87c2f480e6800b 0x68430680c304ce 0x200411887f88033 0x6403c8a7c803b)) (q (w 0xa040558035003a 0x19cc05f8005001e 0xc844b3887911ee 0x123c0e288d31256) (w 0x22bc00d800b08e2 0x85c49a4019803e 0x6c00c80b116c2 0x75200cc005001e))) (q (q (w 0x645b1888b01ae 0x2c002800f0342 0x2daa001c003003e 0x41c15d400580f2) (w 0x11d4591800500d6 0x2e22285c0800b 0x43200cc4450631 0xbbc0c8401d81da)) (q (w 0x1f3c09087b4803f 0x18440cc84308043 0x29140df8817065e 0x200c03383a703fe) (w 0x12d41978b568047 0x664472805b102e 0x1e845bb813e805f 0xec09081af058e)))) (q (q (q (w 0x12c40182ad0fa2 0xbc218404588e2 0x23dc0118611116e 0x2f440df887b065e) (w 0x200c156803b1672 0x24d40bc40498096 0xcbc06c89a9005e 0x21ec00488b712ce)) (q (w 0x119c47b83210046 0x12415e81cb0062 0x2c8c02287bb123a 0x200c156803b0952) (w 0x1e92011c4710096 0x11c4156802311f6 0x11c4156803b0976 0x2ec06f8b008047))) (q (q (w 0x11c42548b230062 0xec0328b22805f 0x243c0178471008b 0xea017c4710076) (w 0x372024c4710976 0x2c8c25480610062 0x1d1a02bc471008a 0x2ec02b80d10062)) (q (w 0x2c8c254804501b2 0xbe024802f08e2 0xd5c01980bd05c9 0x14252814b02e2) (w 0x1c02e80771276 0x12a45918049005e 0x16238803b0046 0x17403b80310949))))) (q (q (q (q (w 0x2c8c10a84a91646 0x312003c4710076 0x12a400380450062 0x142003c4711646) (w 0xaf4108814111f6 0x8c25482a30076 0x9a402484710096 0x179c3158005000e)) (q (w 0x315c2258636805f 0x1e8434e86e7005e 0x12c0028b5b0546 0x1bb2002c4710046) (w 0x11c4003800504fa 0x257a002c471055a 0x317c1b8400780ba 0x96c0034023828e))) (q (q (w 0x92a003c05d011e 0x32a017c275004a 0x6d4259403182de 0x10c308403b8352) (w 0x1423940418082 0x1a417881188087 0x203c3bd824f0742 0x11620283fd01e6)) (q (w 0x157415180390f6d 0x1d0c5f583a11696 0x6c02287410e66 0xfe40008481088a) (w 0x23dc34086730bca 0xab44538941032e 0x1f3a01cc005009e 0x13c22280210632)))) (q (q (q (w 0xfe403f4045800a 0x5844ca40498072 0xc64084404b853a 0x240c10f804b0222) (w 0x5ac022804900a2 0x12042228005009e 0xe41fc82ad0002 0x322022c0f501e6)) (q (w 0xca43068a1101ca 0x4440ab87230e76 0x19fc55a80cd087a 0x11439987430742) (w 0x19cc34086e70072 0x13c00d88f70d3a 0x42408445000a 0x1f0201cc3f9055a))) (q (q (w 0x1f243e18045814e 0x10141fa40498036 0xb2025c005009e 0x286a025c04b0072) (w 0x29445a58b5f07b6 0x244c0bf40578242 0x440e086a103a2 0x15c3db80390006)) (q (w 0x100447b85e50d02 0x1cdc39287330e82 0x424084450096 0x1402783f9055a) (w 0x1c8c5bf8a1080bb 0x120c1a08a8f0e7a 0xe4009802911c6 0x1ccc1fc80010902))))))))) (q (q (q (q (q (q (q (w 0x25bc47b86810e86 0x6c0258005114e 0x15fc01f4029855a 0x92c22d8903043e) (w 0x424080390022 0x53c1cc8b9307f2 0x1d04014890905de 0x1402e8c03009e)) (q (w 0xb4156801b0096 0x1e1440740298072 0x23dc128809a8073 0x1b6c2ae80ae8097) (w 0x176141869d1022 0x1a4c02e80f11361 0x14027801b0052 0x7a202ec3f5055a))) (q (q (w 0x4c063804d809a 0xab4002804f00ba 0x1402740658052 0xbc0be812280cf) (w 0xfd413482750496 0x194033804d00ba 0xbe01482ad0036 0x1ec09182e7016d)) (q (w 0x1ae033816b004a 0xbc035804b00a1 0x19c1fa805d009a 0x19c063802900ca) (w 0x1ce41418012805f 0xaa026c733081e 0x4ac0998261043e 0x1439887410052)))) (q (q (q (w 0x412015c02f0e86 0xcc45af812d16fa 0x29b40ad801f1632 0x234c45b8673130e) (w 0xac009873911ee 0x30c60180cf01a6 0x1ccc021801b009a 0x1cc439287370052)) (q (w 0xae01784dd000a 0x1784465807307c1 0x6c11e404d90be 0x176017872d005e) (w 0x1439880cd0e65 0x1d0c017802b0e76 0x1caa032c02f00ba 0x19e0bf803f011a))) (q (q (w 0xce405689770e79 0x43c04182c7096e 0x43a1872d0052 0x90c34e86e70db6) (w 0xbc02e87410e76 0x92c481406b8056 0xfc033821f0e52 0x1cb401483e10732)) (q (w 0x19cc399874300ca 0x1cc445388bf11ee 0x156c017805d000a 0xdf4221405d80d6) (w 0x1a0402e815702b6 0x1cc4399832f11ee 0xbc015873b000a 0xa406382828057))))) (q (q (q (q (w 0xb40848005009e 0x113c556402f8056 0x1a0404e84430f1a 0x33c06981570ce6) (w 0xa41d0828311ee 0x1439887250e6e 0xab400d87430e66 0xa6015802d005e)) (q (w 0xe2015c1e10205 0x232c37488cb009a 0xa413b81ba805f 0x13600d89b90073) (w 0x1f343e780cd0fad 0x1d40fa803d0d76 0x3c3d08617007b 0x1765a1818b0346))) (q (q (w 0x20443d980d50c19 0x55c00c848080cb 0x19cc3c6814f07f2 0x115a00cc3a111ee) (w 0x2d2c2af81770686 0xaa411688490242 0x15242a1855b0482 0x1a1434b861f090e)) (q (w 0xbbc17881310116 0x1a409a80530032 0x2044231877d0742 0x1a0433985e508ea) (w 0x924453894111ee 0x1ae002815280cf 0x10f41b684510709 0x22dc09881490cca)))) (q (q (q (w 0x452036c8f70d02 0x52421e8451089e 0x1ce00780750c12 0x14c17882e900d6) (w 0x41d080690032 0x23dc34086730bca 0x25040cb87a10c2e 0x1274002804f114e)) (q (w 0x1ac34180b880d7 0x1402784dd00ce 0xa402180010036 0xe6535803880d7) (w 0x7cc22282c90149 0x13f428881bf03ce 0x305419484f309f6 0x1f3c01c800f00ea))) (q (q (w 0x35c07d82ef0032 0x22dc34e86e700d6 0x19c3d0861711ee 0x6c002804f09ba) (w 0xe601480430002 0xa0c09886770819 0x150c06181850ac6 0x120c0b680550a92)) (q (w 0x11d401480ef009a 0x1cc1d088a71282 0x6402982f105d2 0x179400083a100d2) (w 0x185c47b86810ce6 0x229c4a081970f42 0xee202ac005009e 0xa40d18277042a)))))) (q (q (q (q (q (w 0x18ec1348c3880d7 0x2a6c40740738f72 0x22ec1508081043e 0x6fc5a1848300e6) (w 0x8240fa81f30316 0x202c035800f00ea 0x1543e78b7b0172 0x250434e863d093a)) (q (w 0xc3d08617114e 0x1402784dd00ce 0xe401480010036 0xbbc02a406b8086) (w 0x1402780010032 0xca415881f280ab 0x201c4058c150412 0x3c03a80550f9e))) (q (q (w 0xe403580d7009a 0x401484dd00ce 0x185c47b88b70036 0x10c002804f0f42) (w 0x55c0a284808073 0xe8421e8177088a 0x23dc34088110d0e 0x5dc0ac806c809b)) (q (w 0xba43eb814902de 0x1a402982ef05e2 0x19cc2f2820f019a 0x229c4b788f70d02) (w 0x65c23a851d0742 0xe402688a71282 0x1402780190036 0x3a02ac0430002)))) (q (q (q (w 0x2d0c4df818b007a 0x15406682ef105a 0x1e8430b801905ce 0xe4026805b0006) (w 0x400d8005009e 0x15740e9403d8086 0x284440784b70902 0x145bf8189147e)) (q (w 0x15602d801b0002 0x128c25b821b0a6d 0x15405f82ef090a 0x261c34e86db0002) (w 0x156404800511a6 0x15402d800300b9 0x13401e8b7b0172 0x13c01c80010036))) (q (q (w 0xa5202dc043000a 0xd4177848512f2 0x154031805b017e 0xf45bd80b91012) (w 0x40148039009a 0x13c46989870036 0x2ab201ac043000a 0x121c21e8543077e)) (q (w 0x22c2408697088a 0x1a402982f107f2 0x1941d080190506 0x19cc2f288110efa) (w 0x229c4a088f70d02 0x52201cc05101aa 0x23dc339860d05e2 0xe844e882830612))))) (q (q (q (q (w 0x10f408d88a71282 0xfe424084450632 0x1a041d080190506 0x14406a801991ee) (w 0x65c01a84dd0072 0x1402788a71282 0xf602180010036 0x13240f18a1103cd)) (q (w 0x1202029c0290432 0xaa02dc42b022e 0xfec5f887b90802 0x16c407802f04de) (w 0x14c00784eb0222 0x1b9c46984750052 0x18ac47b85e50d3a 0xe402880d50f42))) (q (q (w 0x25040cb803509ba 0x6c002804f114e 0x59405c8b7b0002 0xae021803d0f9e) (w 0x13f402385c1101d 0x120409784451422 0xac06b88db07f2 0x14406a88f70ce6)) (q (w 0x65c01a84dd0072 0x1402788a71282 0xf45bd80010036 0x394367402b8086) (w 0x6c00080290856 0x88c09e800a808f 0xfe451880890902 0xbc137855d07f6)))) (q (q (q (w 0x1a7436d88d3101e 0x1f3c06a87a10c56 0x117c550400b8ede 0x10ac023848101ae) (w 0x2dec015880b0016 0xa426e8039007a 0x25040cb801b0002 0x140278043114e)) (q (w 0x62015c03500a2 0x1344538941032e 0x400d8005009e 0x2fc4f6815e8033) (w 0x2c21580470902 0x2e4404805500c6 0xac026801916f6 0xa401a805101aa))) (q (q (w 0x234c4c3801b0002 0x2e0218005009e 0x6600280030bd9 0x28a015c8bb00e1) (w 0x48c00a402f842a 0x9dc0be4015800a 0x4c00d8029005a 0x84a01ac00b0086)) (q (w 0x25c24781d904ee 0xa400281c5016a 0x85c06040398016 0xe201ec0430002) (w 0x4c0174035806a 0x6602180190016 0x2f9c46a80fd0901 0x235c0c9821f088a))))))) (q (q (q (q (q (q (w 0x229c117818311e2 0x1c2403e81210556 0xa400c80b9165e 0x10c009801b0002) (w 0x7ac012816f0016 0x3424c813a8033 0x12403782ab0b8e 0x4005820f00d2)) (q (w 0x13c47b86730bca 0x10c00d85f3000a 0x9632987b8801b 0x3403780a70fad) (w 0xc14321802500d2 0x111423d8a110be6 0x23c400980110002 0x179445388d712de))) (q (q (w 0x2c02888f70ce6 0x10c00d8005009e 0x2a40598b1c801b 0xf841cc803f0472) (w 0x424083f900b2 0x10c00580110036 0x3540068005009e 0x13c02888f70ce6)) (q (w 0x36005802d000a 0x62c384894300f9 0x3fc0048265000e 0x2c7405d810101f2) (w 0xc01484eb0222 0x185c2f2807502de 0x3c00a88f70f42 0x4400680130032)))) (q (q (q (w 0x4240801b0016 0x30c63940078086 0x190c5088007800e 0x3400880010052) (w 0x10c00d800b0026 0x111c022889a8013 0x56021800b09d6 0x11040e1882316bd)) (q (w 0x55c069802f9706 0x17cc1828025002a 0x13c222847b1422 0x2c0098011000a) (w 0x179445388d711e2 0x1e8430b860911ee 0x3c03a80430036 0x24003800d0032))) (q (q (w 0x210a003c00d0052 0x2eac424883513b6 0x1402780430036 0x272400088608013) (w 0xc9a006c0290086 0x4014803709ae 0x49438f40158086 0x474526816f0e2e)) (q (w 0x25200cc005009e 0xc9c0da827703da 0x120c00a80190066 0x117c508857f0252) (w 0x4014847b08b6 0x23dc45b800b0022 0xc0c00d88d3130e 0x1c02180050006))))) (q (q (q (q (w 0xb040aa8c288007 0x9c241801900c2 0x12044e4800d00b2 0x4400080290006) (w 0x261c47b88b70016 0x10c00d800711a6 0x116c2bf80e28007 0x36021801b0016)) (q (w 0x342408059004d 0x6c000800b002b 0xc24740258086 0x1c0058011004a) (w 0xc431d87088007 0x15c0f4402782de 0x2cbc01387d30f6a 0x23c410182190172))) (q (q (w 0x190447b85e5114e 0xc02880d50f42 0x13c46989870122 0xc142228007000a) (w 0x2c008801b1422 0x10c00080c10086 0x6e40f64027800e 0x8541818095064e)) (q (w 0x9c00c803308ce 0x4014800d0906 0x234c4c388f7116e 0x117c23d8007000a) (w 0x10c00580111422 0x201c22387be801b 0x19841668c16804f 0x13ac0108027031e)))) (q (q (q (w 0x1402780d500ea 0x20cc137809a8043 0x7340f4840f0732 0x3c006848107f2) (w 0x19cc2f280010042 0x1c3d0862b11ee 0x2c001805101aa 0xe002804f0086)) (q (w 0xe001800b0059 0xfe407b82e71209 0x43218a110902 0xd4028801b0026) (w 0x10c00580110006 0xba003c005009e 0x13444a4400d9436 0x56401181990043))) (q (q (w 0x2e4526820f001a 0x25bc478801301aa 0x23dc45b85e5114e 0x44001803500a2) (w 0x1402780430016 0x22640de400d860a 0x340198467042a 0x401484451422)) (q (w 0x2c02180030022 0x50c1a08944801b 0x29341cd82590096 0x25bc00980d50172) (w 0x2c8434e86db114e 0x272419f88f70ce6 0xa44f2848305d2 0xb9c0cc84b3096e)))))) (q (q (q (q (q (w 0x3424083f901ee 0xd40288001000e 0x1402780110006 0xa644a3800b0086) (w 0xec02c81fb007e 0x2c8417383990332 0x12041fc89c901ee 0x40148007001a)) (q (w 0x14400d88f70ce6 0x2c0088003006a 0x1e002804f0086 0x245a006c1ab1051) (w 0x1040934027823e 0x120c00680271012 0xbc41cc80a101d2 0x3dc590833f05d2))) (q (q (w 0xa41fc89c90846 0x1b6c47b86730026 0x2c021801b0d3a 0x82006c005009e) (w 0x29340fa80230316 0x23dc45b80b90ee2 0x432187a10c2e 0x2c02180130036)) (q (w 0x5c134801c8043 0x87c26881ef1206 0x15fc0c68b4d007e 0x116c50880210066) (w 0x27c275800d0902 0xa4003800f00ea 0x35414081350002 0x6c47b85e50026)))) (q (q (q (w 0x44001803500a2 0x1402780430016 0x22dc4c38018800f 0x3600388f711a6) (w 0x2bac23380770055 0x29ac241803d001a 0x1c001800b0022 0x342478014801b)) (q (w 0x10c008801b0002 0x7a006c0070016 0xbbc0a780850876 0x14406a80b900be) (w 0x2c0088003006a 0x4e03a8005009e 0x5602182210051 0x1f5441781e10275))) (q (q (w 0x2431c88331042 0x235c31589870222 0x229c3d088d3010a 0x3c03a809f000e) (w 0x1402780d5001a 0x44001803500a2 0x2a8418284830016 0x1204222845f1422)) (q (w 0x4c00a801b0002 0x44003800d001e 0x732000c00b0086 0xbc44108807004e) (w 0x3dc207867305d2 0x13c06a88f7010a 0xfe44e4833f000a 0x1d404f80290002))))) (q (w 0x144002804f01aa 0x2c0088003006a 0x1c006800f0086 0x440038025091e) (w 0x5802d0016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h95 h96 h97 h103 h109 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2087246 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4123,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2231,Z3496⟩,⟨(R (R Z352 u79 79) u103 103),Z1447,(R (R Z2487 u80 80) u128 128),Z3739⟩,⟨Z607,(R (R Z1795 u97 97) u103 103),Z2756,Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2021 39),Z3071,Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,Z2261,Z3572⟩,⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),Z2598,Z3789⟩,⟨(R u15 Z634 15),(R u98 Z1839 98),Z2878,Z3917⟩,⟨Z960,Z2076,Z3177,Z4039⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z2670 u20 20),Z3828⟩,⟨Z706,(R u34 Z1906 34),Z2922,Z3938⟩,⟨Z1025,(R u34 Z2134 34),(R u63 Z3265 63),Z4060⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),Z2371,Z3686⟩,⟨Z554,(R u98 Z1736 98),Z2710,Z3861⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z1950 98),Z2969,Z3959⟩,⟨(R u18 Z1077 18),(R (R Z2193 u47 47) u59 59),Z3333,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4128 u109 109),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1191,Z2240,Z3524⟩,⟨Z386,Z1464,Z2512,Z3749⟩,⟨(R Z614 u80 80),(R u34 Z1801 34),Z2768,Z3902⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2052,Z3091,(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,Z1248,Z2267,Z3578⟩,⟨(R u65 Z440 65),Z1503,(R (R Z2620 u55 55) u59 59),Z3797⟩,⟨Z650,Z1852,(R Z2884 u55 55),Z3923⟩,⟨(R u84 (R u82 Z997 82) 84),Z2086,(R Z3198 u61 61),Z4044⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1341,Z2331,Z3635⟩,⟨Z521,(R u16 Z1620 16),Z2679,Z3835⟩,⟨Z717,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨Z1039,(R u98 Z2152 98),(R u63 Z3269 63),Z4064⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1394,(R Z2377 u109 109),Z3706⟩,⟨(R Z561 u79 79),(R u39 Z1751 39),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u16 (R u15 Z782 15) 16),(R u39 Z1971 39),Z2978,Z3985⟩,⟨(R u18 Z1089 18),Z2198,Z3341,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4132 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1203 u20 20),Z2252,Z3539⟩,⟨(R Z403 u80 80),(R (R Z1473 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨Z618,(R u34 Z1813 34),Z2782,(R Z3908 u109 109)⟩,⟨Z936,Z2056,(R Z3096 u59 59),Z4029⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4155,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1273,Z2271,Z3593⟩,⟨(R u65 Z447 65),Z1510,(R Z2643 u119 119),Z3803⟩,⟨(R (R Z668 u79 79) u109 109),(R u39 Z1867 39),(R (R Z2906 u119 119) u128 128),Z3929⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2112 u97 97) u109 109),Z3220,Z4048⟩⟩,⟨⟨(R u65 Z233 65),Z1355,Z2337,Z3649⟩,⟨(R u15 Z529 15),(R Z1628 u31 31),(R u84 Z2683 84),Z3842⟩,⟨(R Z721 u80 80),(R u98 Z1936 98),Z2958,Z3950⟩,⟨Z1048,(R u98 Z2161 98),(R u63 Z3273 63),(R Z4070 u96 96)⟩⟩,⟨⟨(R u15 Z317 15),Z1404,(R u127 (R u111 Z2414 111) 127),Z3721⟩,⟨(R u16 Z571 16),(R u39 Z1764 39),Z2736,Z3880⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2992,Z3999⟩,⟨(R (R Z1151 u31 31) u55 55),(R u111 Z2207 111),Z3464,(R Z4114 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4137,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,Z2256,Z3545⟩,⟨(R u1 Z417 1),Z1490,(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u15 Z630 15),(R u98 Z1829 98),(R (R Z2804 u86 86) u114 114),Z3913⟩,⟨(R u84 Z950 84),Z2064,(R (R Z3118 u123 123) u128 128),Z4033⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4159,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1282 u81 81) u90 90),Z2285,Z3602⟩,⟨Z455,Z1519,Z2652,Z3813⟩,⟨Z702,Z1888,(R Z2911 u128 128),Z3934⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128),(R Z4055 u109 109)⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u59 59),Z2367,Z3677⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),(R u84 Z2693 84),Z3854⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3955⟩,⟨Z1069,Z2172,Z3321,(R Z4075 u96 96)⟩⟩,⟨⟨Z332,(R u84 Z1429 84),(R Z2456 u47 47),Z3733⟩,⟨Z595,Z1781,(R Z2751 u125 125),Z3884⟩,⟨(R u16 Z795 16),(R u39 Z2016 39),(R (R Z3013 u90 90) u114 114),Z4011⟩,⟨(R Z1176 u95 95),Z2223,Z3488,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4124 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2232,Z3505⟩,⟨Z353,Z1452,Z2488,Z3741⟩,⟨Z611,(R (R Z1798 u97 97) u103 103),Z2757,Z3898⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,Z3085,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1239,Z2262,Z3574⟩,⟨(R u1 Z426 1),Z1500,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z637,(R u98 Z1840 98),(R Z2880 u55 55),Z3918⟩,⟨Z961,Z2077,Z3194,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4164,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1299 18),(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z512,(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z2671 u20 20),Z3829⟩,⟨Z707,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3939⟩,⟨Z1032,(R u98 Z2145 98),(R u63 Z3266 63),Z4061⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1391 u123 123),Z2374,Z3688⟩,⟨Z558,(R u98 Z1739 98),Z2719,Z3866⟩,⟨(R u16 (R u15 Z779 15) 16),Z1955,Z2971,Z3960⟩,⟨(R u18 Z1081 18),(R (R Z2195 u47 47) u59 59),Z3335,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4129 u109 109),Z88,Z88⟩,Z1192,Z2242,Z3525⟩,⟨Z392,(R (R Z1469 u31 31) u61 61),Z2513,Z3756⟩,⟨Z615,(R u34 Z1802 34),Z2778,(R Z3903 u96 96)⟩,⟨Z917,Z2053,(R Z3092 u59 59),Z4025⟩⟩,⟨⟨⟨Z172,Z4151,Z172,Z172⟩,Z1254,Z2268,Z3579⟩,⟨(R u65 Z441 65),Z1504,Z2624,Z3799⟩,⟨Z652,(R u39 Z1854 39),Z2897,Z3924⟩,⟨(R u84 (R u82 Z998 82) 84),Z2088,(R Z3199 u61 61),Z4045⟩⟩,⟨⟨(R u65 Z227 65),Z1343,Z2332,Z3637⟩,⟨Z522,(R u16 Z1622 16),(R u84 Z2680 84),Z3837⟩,⟨(R Z718 u80 80),(R u34 Z1922 34),Z2946,Z3945⟩,⟨Z1043,(R u98 Z2154 98),(R u63 Z3270 63),(R Z4065 u96 96)⟩⟩,⟨⟨(R u39 Z310 39),Z1395,(R Z2378 u109 109),Z3716⟩,⟨(R Z563 u79 79),(R u39 Z1752 39),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u16 (R u15 Z783 15) 16),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2989,(R Z3987 u96 96)⟩,⟨Z1129,Z2200,Z3375,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1208 u20 20),Z2253,Z3540⟩,⟨(R Z404 u80 80),Z1478,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩,⟨(R u15 Z621 15),(R u98 Z1826 98),Z2787,Z3909⟩,⟨(R Z938 u20 20),Z2057,Z3111,Z4030⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,Z1274,Z2273,Z3594⟩,⟨(R u65 Z449 65),Z1513,(R (R Z2645 u119 119) u123 123),Z3805⟩,⟨(R (R Z670 u79 79) u109 109),(R u39 Z1868 39),(R (R Z2907 u119 119) u128 128),(R Z3930 u109 109)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2116 u97 97) u109 109),Z3221,Z4049⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),Z2339,Z3651⟩,⟨(R u15 Z530 15),(R u34 (R u1 Z1663 1) 34),Z2690,Z3847⟩,⟨Z722,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),(R Z3951 u109 109)⟩,⟨Z1063,(R u98 Z2163 98),(R u63 Z3274 63),(R Z4071 u96 96)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1407,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3722⟩,⟨(R u16 Z572 16),(R u39 Z1765 39),(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨(R u16 (R u15 Z787 15) 16),Z2011,Z2994,Z4005⟩,⟨(R (R Z1153 u31 31) u55 55),(R u111 Z2209 111),Z3465,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1227 84),Z2257,Z3546⟩,⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R u15 Z631 15),(R u98 Z1836 98),(R (R Z2805 u86 86) u114 114),Z3914⟩,⟨(R u84 Z951 84),Z2065,(R (R Z3119 u123 123) u128 128),Z4034⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,(R (R Z1285 u81 81) u90 90),Z2294,Z3613⟩,⟨Z486,Z1525,Z2653,Z3823⟩,⟨Z703,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2912,Z3935⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128),Z4056⟩⟩,⟨⟨(R Z268 u2 2),Z1370,Z2368,Z3680⟩,⟨Z546,(R u34 Z1719 34),(R Z2694 u114 114),Z3858⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1944 98),Z2965,Z3956⟩,⟨(R (R Z1070 u81 81) u86 86),Z2174,Z3325,(R Z4076 u96 96)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1430,(R u111 Z2462 111),Z3735⟩,⟨Z600,Z1792,(R (R Z2752 u119 119) u125 125),Z3885⟩,⟨(R u16 Z796 16),(R u39 Z2017 39),(R (R Z3015 u90 90) u114 114),Z4013⟩,⟨(R (R Z1177 u95 95) u119 119),Z2226,Z3491,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4125 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1184,Z2233,Z3506⟩,⟨Z380,Z1453,Z2499,Z3742⟩,⟨(R Z612 u80 80),Z1799,Z2761,Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),Z2037,Z3086,Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1242,Z2265,Z3575⟩,⟨(R u65 Z434 65),Z1501,(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨Z638,(R u98 Z1841 98),(R Z2881 u55 55),Z3920⟩,⟨Z962,Z2080,Z3195,Z4041⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4165,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1303 18),Z2329,Z3632⟩,⟨(R u15 Z518 15),Z1617,(R Z2673 u20 20),Z3830⟩,⟨Z715,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z3941⟩,⟨Z1037,(R u98 Z2148 98),(R u63 Z3267 63),Z4062⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1392 u95 95) u123 123),Z2375,Z3689⟩,⟨(R Z559 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u16 (R u15 Z780 15) 16),(R u39 Z1959 39),Z2972,Z3981⟩,⟨(R u18 Z1083 18),(R (R Z2196 u47 47) u59 59),Z3337,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4130 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,Z2249,Z3536⟩,⟨(R Z400 u80 80),(R (R Z1470 u31 31) u61 61),Z2525,Z3758⟩,⟨(R Z616 u80 80),(R u34 Z1810 34),Z2779,Z3904⟩,⟨Z934,Z2054,(R Z3093 u59 59),Z4026⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4153,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1256,Z2269,Z3589⟩,⟨(R u65 Z443 65),Z1507,(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨(R (R Z666 u79 79) u109 109),(R u39 Z1855 39),Z2901,(R Z3925 u96 96)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2093,(R Z3200 u61 61),Z4046⟩⟩,⟨⟨(R u65 Z231 65),Z1344,Z2333,Z3639⟩,⟨(R u15 Z524 15),(R u16 Z1623 16),Z2681,Z3839⟩,⟨(R Z719 u80 80),Z1929,Z2947,(R Z3946 u96 96)⟩,⟨Z1044,(R u98 Z2157 98),(R u63 Z3271 63),(R Z4068 u96 96)⟩⟩,⟨⟨(R u15 Z314 15),Z1400,(R Z2379 u109 109),Z3718⟩,⟨(R Z564 u79 79),Z1754,Z2732,Z3877⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2990,Z3995⟩,⟨Z1130,(R u111 Z2201 111),Z3445,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1214 84),Z2254,Z3542⟩,⟨(R Z405 u80 80),Z1479,(R u34 (R u18 Z2551 18) 34),Z3771⟩,⟨(R u15 Z622 15),(R u98 Z1827 98),Z2793,Z3910⟩,⟨(R u84 Z948 84),(R Z2059 u103 103),Z3112,Z4031⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4157,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1277,Z2275,Z3595⟩,⟨(R u65 Z450 65),Z1515,(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨Z671,Z1872,(R (R Z2909 u119 119) u128 128),Z3931⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2117,Z3222,(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),Z2351,Z3668⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1666 1) 34),(R u84 Z2691 84),Z3848⟩,⟨(R Z723 u80 80),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z3952⟩,⟨Z1064,Z2166,Z3317,(R Z4073 u96 96)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1413,Z2435,Z3724⟩,⟨(R u16 Z584 16),Z1770,(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨(R u16 Z789 16),(R u39 Z2013 39),Z2997,Z4007⟩,⟨(R (R Z1154 u31 31) u55 55),(R u111 Z2214 111),Z3467,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1232 u86 86) u96 96),Z2258,Z3559⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),Z2594,Z3786⟩,⟨(R u15 Z632 15),(R u98 Z1837 98),Z2859,Z3915⟩,⟨(R u84 Z952 84),Z2067,(R (R Z3120 u123 123) u128 128),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4161,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1286 u81 81) u90 90),(R (R Z2297 u47 47) u61 61),Z3614⟩,⟨Z498,Z1536,Z2655,Z3826⟩,⟨Z704,(R (R (R Z1904 u97 97) u103 103) u109 109),Z2920,Z3936⟩,⟨(R u84 Z1021 84),(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128),Z4057⟩⟩,⟨⟨Z275,Z1381,Z2369,Z3682⟩,⟨Z547,(R u34 (R Z1729 u2 2) 34),Z2700,Z3859⟩,⟨(R u15 Z735 15),(R u98 Z1948 98),Z2966,Z3957⟩,⟨(R (R Z1072 u81 81) u86 86),Z2185,Z3327,(R Z4077 u96 96)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u84 Z1440 84),(R u111 Z2463 111),Z3737⟩,⟨Z601,(R (R Z1793 u97 97) u103 103),Z2753,Z3886⟩,⟨(R u16 Z797 16),(R u39 Z2019 39),(R (R Z3016 u90 90) u114 114),Z4015⟩,⟨(R (R Z1179 u95 95) u119 119),Z2227,Z3493,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4127 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1190,Z2235,Z3521⟩,⟨Z382,Z1455,Z2511,Z3745⟩,⟨(R Z613 u80 80),(R u34 Z1800 34),Z2767,Z3901⟩,⟨(R u18 (R u1 Z840 1) 18),Z2051,Z3088,Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,Z2266,Z3577⟩,⟨(R u65 Z437 65),Z1502,(R (R Z2619 u55 55) u59 59),Z3795⟩,⟨Z643,Z1850,(R Z2883 u55 55),Z3922⟩,⟨Z963,Z2083,Z3197,Z4042⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),Z2330,Z3633⟩,⟨(R u15 Z519 15),(R u16 Z1618 16),Z2678,Z3833⟩,⟨Z716,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z3943⟩,⟨Z1038,(R u98 Z2151 98),(R u63 Z3268 63),Z4063⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R Z2376 u109 109),Z3697⟩,⟨(R Z560 u79 79),Z1746,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u16 (R u15 Z781 15) 16),(R u39 Z1962 39),Z2977,Z3983⟩,⟨(R u18 Z1087 18),(R u111 Z2197 111),Z3339,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4131 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1202,Z2250,Z3538⟩,⟨(R Z401 u80 80),(R (R Z1471 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3762⟩,⟨(R Z617 u80 80),(R u34 Z1811 34),Z2781,Z3907⟩,⟨Z935,Z2055,(R Z3094 u59 59),Z4028⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4154,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1260,Z2270,Z3591⟩,⟨(R u65 Z446 65),Z1509,(R (R Z2642 u119 119) u123 123),Z3801⟩,⟨(R (R Z667 u79 79) u109 109),(R u39 Z1866 39),Z2904,Z3926⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2106,(R Z3201 u61 61),Z4047⟩⟩,⟨⟨(R u65 Z232 65),Z1349,Z2335,Z3641⟩,⟨(R u15 Z525 15),(R u16 Z1625 16),(R u84 Z2682 84),Z3840⟩,⟨(R Z720 u80 80),(R u98 Z1932 98),Z2948,Z3947⟩,⟨Z1046,(R u98 Z2160 98),(R u63 Z3272 63),(R (R Z4069 u96 96) u109 109)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1401,(R Z2380 u109 109),Z3719⟩,⟨Z565,(R u39 Z1763 39),Z2733,Z3879⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2991,(R Z3997 u109 109)⟩,⟨Z1135,(R u111 Z2203 111),Z3463,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u84 Z1215 84),Z2255,Z3543⟩,⟨Z406,Z1481,(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨Z628,(R u98 Z1828 98),(R (R Z2802 u86 86) u114 114),Z3912⟩,⟨(R u84 Z949 84),(R Z2060 u103 103),Z3113,Z4032⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4158,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1280,Z2281,Z3596⟩,⟨(R u65 Z452 65),Z1516,Z2647,Z3808⟩,⟨(R u16 Z687 16),Z1877,(R (R Z2910 u119 119) u128 128),Z3932⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128),Z4054⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2355,Z3670⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),(R u84 Z2692 84),Z3849⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z3953⟩,⟨Z1065,Z2170,Z3318,(R Z4074 u96 96)⟩⟩,⟨⟨Z329,(R u84 Z1428 84),(R u16 Z2448 16),Z3725⟩,⟨Z593,Z1780,(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨(R u16 Z794 16),(R u39 Z2014 39),Z3003,Z4009⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2220 u123 123),Z3475,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2259,Z3560⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),Z2597,Z3787⟩,⟨(R u15 Z633 15),(R u98 Z1838 98),Z2871,Z3916⟩,⟨(R u84 Z953 84),Z2070,(R (R Z3122 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2664,Z3827⟩,⟨Z705,Z1905,Z2921,Z3937⟩,⟨Z1023,(R u34 Z2131 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4059⟩⟩,⟨⟨Z282,(R (R Z1389 u95 95) u123 123),Z2370,Z3684⟩,⟨Z548,(R u98 Z1735 98),Z2707,Z3860⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1949 98),Z2968,Z3958⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2191 u47 47) u59 59),Z3328,(R Z4078 u96 96)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1443 u90 90) u96 96),(R u111 Z2466 111),Z3738⟩,⟨Z606,(R (R Z1794 u97 97) u103 103),Z2755,Z3895⟩,⟨(R u16 Z803 16),(R u39 Z2020 39),(R (R Z3017 u90 90) u114 114),Z4017⟩,⟨(R (R Z1180 u95 95) u119 119),Z2229,Z3495,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
