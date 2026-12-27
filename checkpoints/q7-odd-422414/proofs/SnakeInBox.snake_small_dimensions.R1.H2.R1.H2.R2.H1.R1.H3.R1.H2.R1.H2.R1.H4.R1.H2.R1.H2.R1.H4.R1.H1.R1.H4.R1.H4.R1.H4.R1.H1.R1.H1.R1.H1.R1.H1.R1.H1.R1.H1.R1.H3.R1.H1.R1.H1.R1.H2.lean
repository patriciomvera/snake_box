import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2550710 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1035927981531660455) (lf 14564270279) (lf 59380809351210)) (node (lf 1171471) (lf 26391433494542) (lf 7718199315) (lf 136905641074869)) (node (lf 1237015) (lf 7852236853) (lf 66526426865689) (lf 3178821)) (node (lf 102265051635858) (lf 1531963) (lf 53332555800657) (lf 136349911810076))) (node (node (lf 11208351879) (lf 12416524425) (lf 13691871370) (lf 68726792233005)) (node (lf 95667176464522) (lf 35737416622125) (lf 7852433429) (lf 136905574121688)) (node (lf 100615582834823) (lf 30790016876566) (lf 136904298930377) (lf 3244397)) (node (lf 990879889489084556) (lf 35738222026781) (lf 1013430876934635680) (lf 1490998))) (node (node (lf 900812294652502150) (lf 96218878664843) (lf 14027432077) (lf 63779392733266)) (node (lf 7674638247921714299016) (lf 864788446912512144) (lf 47834326425623) (lf 139104597410012)) (node (lf 119307280507029) (lf 35737953558553) (lf 1810525) (lf 102264245534736)) (node (lf 123705863905425) (lf 106115288670369) (lf 128108608643271) (lf 128655746220096))) (node (node (lf 13624369291) (lf 4094042157) (lf 6510223377) (lf 66528306159669)) (node (lf 10403111059) (lf 133603213615283) (lf 999917878962176150) (lf 3195173)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 105181121531399715324264476) (lf 123155503644696)) (node (lf 56628003282983) (lf 6912794631) (lf 66527500754985) (lf 138553498501216)))) (node (node (node (lf 9799024774) (lf 3288670247) (lf 15638077641) (lf 131407546245291)) (node (lf 139279) (lf 131403519221931) (lf 133604958691475) (lf 1135041812513849524)) (node (lf 5838675991) (lf 16443154611) (lf 123709622509781) (lf 3162451)) (node (lf 414364153013288980) (lf 32989308665882) (lf 6510280784) (lf 117659421818926))) (node (node (lf 13356032135) (lf 1400875) (lf 6241755211) (lf 139104127639725)) (node (lf 26939175854093) (lf 35737416572945) (lf 14295916693) (lf 2072701)) (node (lf 118209782145159) (lf 101717107859607) (lf 9150593986187843240136) (lf 3285391)) (node (lf 1745010702) (lf 68723570860061) (lf 194621209362531) (lf 105565599039546))) (node (node (lf 2885804043) (lf 129204227498123) (lf 8707854109071898132620) (lf 134706483716307)) (node (lf 1204243) (lf 63225610018867) (lf 47834259308566) (lf 3187075)) (node (lf 119307280507017) (lf 66524279136281) (lf 6510321693) (lf 126453501706256)) (node (lf 1008894837687255184) (lf 106115221553312) (lf 128108608413863) (lf 138551351017536))) (node (node (lf 86321394720907) (lf 11879686315) (lf 123709085524113) (lf 68727597867061)) (node (lf 14161240211) (lf 133602945163411) (lf 1777753) (lf 3326245)) (node (lf 1946378251) (lf 136902151184565) (lf 123709890863261) (lf 133051108442136)) (node (lf 56628540137479) (lf 126458200129735) (lf 136904835915945) (lf 136354877866086)))) (node (node (node (lf 1543626759) (lf 7046832169) (lf 15638012041) (lf 1071986469458690250)) (node (lf 3154239499) (lf 131403384971431) (lf 133055269986450) (lf 66528305946681)) (node (lf 47832446984211) (lf 1098979476296319124) (lf 136904298930391) (lf 3318163)) (node (lf 86322065875085) (lf 102816283967642) (lf 123710025179345) (lf 133052584837166))) (node (node (lf 110510650499207) (lf 32438747488267) (lf 7315628109) (lf 130307833036972)) (node (lf 88520417992841) (lf 106114751783081) (lf 16443482325) (lf 68727262249020)) (node (lf 963870386017198214) (lf 101167352135830) (lf 6241804363) (lf 3342709)) (node (lf 1745010702) (lf 95509714816837451367415836) (lf 16242229475) (lf 128655343566906))) (node (node (lf 9597722763) (lf 129205167022219) (lf 5369315398) (lf 134156727894226)) (node (lf 5570224147) (lf 63225878437907) (lf 122610110881991) (lf 3293443)) (node (lf 119307280490633) (lf 66524816023593) (lf 6241755165) (lf 136349106503696)) (node (lf 434221) (lf 1745097) (lf 131407143297191) (lf 133055269191766))) (node (node (lf 112710479093899) (lf 15906250925) (lf 123159329702032) (lf 139104933028083)) (node (lf 86321931657363) (lf 1089973376486105234) (lf 53332287348809) (lf 3162419)) (node (lf 3959644179) (lf 136902151184537) (lf 1135030266232471756) (lf 102265050841116)) (node (lf 100616656707719) (lf 1646665) (lf 136355080093864) (lf 136355146301546)))) (node (node (node (lf 10134560903) (lf 15637749927) (lf 876619) (lf 1071985919098699946)) (node (lf 385039) (lf 1071953480082866318) (lf 7852433491) (lf 66527433523256)) (node (lf 47832446984199) (lf 31339772698647) (lf 136903762043033) (lf 3178857)) (node (lf 121506572181645) (lf 102816283967642) (lf 1013431976714764496) (lf 117659958689846))) (node (node (lf 92919001391241) (lf 10994520702001000833034) (lf 15906480331) (lf 16040911023)) (node (lf 114910844559501) (lf 106114751733905) (lf 1761367) (lf 139104597410012)) (node (lf 396347555212083208) (lf 35737953558581) (lf 6174687306) (lf 83572547584016)) (node (lf 106113677893777) (lf 35738154893360) (lf 57181517660198) (lf 138550948364346))) (node (node (lf 10403045515) (lf 1417261) (lf 1712209) (lf 133605831098546)) (node (lf 10134659219) (lf 102816619602099) (lf 122609976631447) (lf 3227925)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 68725987057741) (lf 100065759117336)) (node (lf 1482925) (lf 5839069255) (lf 1071984270166769830) (lf 128657893703776))) (node (node (lf 112711552868493) (lf 26941189349391) (lf 7718215763) (lf 139104664576181)) (node (lf 99516339658901) (lf 7852171315) (lf 48934106505241) (lf 3178813)) (node (lf 483355) (lf 9150449853405433594008) (lf 1135028616360984732) (lf 126454307012636)) (node (lf 127005875364007) (lf 5973352521) (lf 59930565173323) (lf 2064508))))) (node (node (node (node (lf 1138823) (lf 1035923583082487942) (lf 15638012103) (lf 59380809154602)) (node (lf 1140973579) (lf 25841342136334) (lf 12470512451469814947858) (lf 139104664330421)) (node (lf 1677910035) (lf 7852171285) (lf 66526963769417) (lf 3227973)) (node (lf 102265051635850) (lf 33539064487979) (lf 53332488683600) (lf 138548935098396))) (node (node (lf 13355835527) (lf 15637881001) (lf 15705137290) (lf 1639370194860736556)) (node (lf 95667176464518) (lf 35737416622121) (lf 14564368595) (lf 136905574121656)) (node (lf 118207768879239) (lf 30239925518358) (lf 123709622395033) (lf 3260781)) (node (lf 990878240020267148) (lf 68723839311931) (lf 1859683) (lf 133053121708086))) (node (node (lf 1138699) (lf 129204361732267) (lf 15906611405) (lf 63779392733234)) (node (lf 7674638256168252850316) (lf 864788446778294416) (lf 48384350765126) (lf 1958111)) (node (lf 101715631349911) (lf 66524816023607) (lf 6510321749) (lf 105562780467216)) (node (lf 123708011454617) (lf 12953518256) (lf 128108608643239) (lf 1572928))) (node (node (lf 13624500363) (lf 7315267629) (lf 53331750395921) (lf 68727329415253)) (node (lf 12013723795) (lf 133602810945683) (lf 972895731106496662) (lf 3227941)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 139103322218709) (lf 126454038577176)) (node (lf 56628540153895) (lf 127008023060679) (lf 1621353597059530792) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 3825541159) (lf 14027399305) (lf 130307900334251)) (node (lf 3154255887) (lf 97318524477583) (lf 133605092909203) (lf 1135043461982617780)) (node (lf 47832447000599) (lf 12416622741) (lf 136903762043093) (lf 3277139)) (node (lf 414364153013288972) (lf 32989308600346) (lf 123710025212121) (lf 123156980039726))) (node (node (lf 7305658333200028598407) (lf 32438747504683) (lf 7315497035) (lf 130307900154029)) (node (lf 44533509398543) (lf 11215841098488869093392) (lf 14832836821) (lf 68727329366109)) (node (lf 819738705199775878) (lf 100617327796375) (lf 8265118743802991411352) (lf 3178869)) (node (lf 213014) (lf 68723839311925) (lf 194621209395299) (lf 117660227125306))) (node (node (lf 5033287691) (lf 102816082649227) (lf 5436432399) (lf 134706483716275)) (node (lf 1812111379) (lf 63225878454323) (lf 122610110882003) (lf 3195139)) (node (lf 101715631349909) (lf 35737953542169) (lf 8389369941) (lf 128652524994576)) (node (lf 1008911880453062808) (lf 630857) (lf 131407143526599) (lf 123159664394326))) (node (node (lf 95117487743115) (lf 11611234445) (lf 123159329734856) (lf 13724918087124272185396)) (node (lf 14161436819) (lf 133603213598867) (lf 53332287348821) (lf 3244331)) (node (lf 3959660571) (lf 136901614280857) (lf 139103322218653) (lf 136349643374616)) (node (lf 100617059377319) (lf 117661167575174) (lf 128108608430249) (lf 138553901154406)))) (node (node (node (lf 4764852231) (lf 11879653543) (lf 8560262142083443769480) (lf 1071986469458690218)) (node (lf 3154239495) (lf 131403384971407) (lf 1744981) (lf 66528238960728)) (node (lf 3691175943) (lf 1499191) (lf 123709622509721) (lf 3260771)) (node (lf 121506572230805) (lf 12550815914) (lf 123710025179297) (lf 136351119769646))) (node (node (lf 92919001325703) (lf 58827831894059) (lf 7315496973) (lf 138554371571884)) (node (lf 114908697059465) (lf 97318524493969) (lf 14832803989) (lf 68727262117948)) (node (lf 963870385950048390) (lf 101167352037526) (lf 6241804315) (lf 3252619)) (node (lf 88521223381137) (lf 95509714830349899516968988) (lf 16242262243) (lf 1523770))) (node (node (lf 10403029131) (lf 837765199746654346) (lf 5369315342) (lf 134156727894194)) (node (lf 3422773267) (lf 11289668611578937106450) (lf 122610110881943) (lf 3326211)) (node (lf 119309428007061) (lf 66524816023577) (lf 8389369885) (lf 138548129792016)) (node (lf 160532187676712) (lf 1745101) (lf 1071984270166999238) (lf 136353804124246))) (node (node (lf 112711552835723) (lf 15906218125) (lf 1728595) (lf 136905641320661)) (node (lf 99516071190675) (lf 1482805) (lf 66526963769431) (lf 3277107)) (node (lf 221203) (lf 136901614182553) (lf 1008927826794610844) (lf 105563585773596)) (node (lf 127005875314855) (lf 5436416071) (lf 128108541313192) (lf 138554169589866)))) (node (node (node (lf 11208302727) (lf 12416589993) (lf 614411) (lf 1941613)) (node (lf 96216999387275) (lf 1071953480082833550) (lf 6241853525) (lf 136905641238745)) (node (lf 84023517546404981246148614) (lf 30239992635415) (lf 136904298930389) (lf 3211625)) (node (lf 720662262378037388) (lf 102816283967642) (lf 1013431976714764448) (lf 123157516910646))) (node (node (lf 110511187435657) (lf 10994736874783114616842) (lf 13758980237) (lf 131407344877742)) (node (lf 97317584773257) (lf 864788446912544936) (lf 48934106587207) (lf 16980541676)) (node (lf 88520954929301) (lf 31339772813337) (lf 6174687258) (lf 85771570872336)) (node (lf 123705863938193) (lf 4362567736) (lf 57181517430822) (lf 117660629778496))) (node (node (lf 11476787339) (lf 3288703019) (lf 6510223437) (lf 2007157)) (node (lf 10403094675) (lf 100617462112403) (lf 118211661586583) (lf 3277077)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 53332555702301) (lf 102264782405656)) (node (lf 12081004712) (lf 56630687899719) (lf 1071983720075411622) (lf 1835104))) (node (node (lf 112711552966797) (lf 26941189316623) (lf 7718232147) (lf 134706483601589)) (node (lf 117108525703317) (lf 4094107701) (lf 66526426882073) (lf 3277117)) (node (lf 102814874558611) (lf 9150418326558640242840) (lf 15101321431) (lf 128653330300956)) (node (lf 127005338427527) (lf 7047094345) (lf 59930564976683) (lf 136355683172466))))) (node (node (node (node (lf 1204359) (lf 1035927981128999046) (lf 13490512009) (lf 58830449360938)) (node (lf 1140973575) (lf 97318524510375) (lf 133605092925651) (lf 1135043461982863540)) (node (lf 1677910023) (lf 12416622771) (lf 53332287234073) (lf 3293509)) (node (lf 102264984453258) (lf 33539064487963) (lf 6510313560) (lf 100067235512366))) (node (node (lf 11208417415) (lf 15637749897) (lf 1679437) (lf 1639378441399271468)) (node (lf 95667109314694) (lf 35737416622097) (lf 14832804051) (lf 136905573990584)) (node (lf 118209782161559) (lf 101717107957927) (lf 136904298930329) (lf 3309933)) (node (lf 990879889489035404) (lf 68723570860085) (lf 63229100089443) (lf 136351656640566))) (node (node (lf 1006739467) (lf 102815948431499) (lf 14832738445) (lf 63779392602162)) (node (lf 7674638256168252850312) (lf 1466419) (lf 48384350765078) (lf 1949918)) (node (lf 119307817394327) (lf 31339772715033) (lf 6510321741) (lf 117657408552976)) (node (lf 123708011454609) (lf 12953518240) (lf 131407277777095) (lf 133053792796736))) (node (node (lf 7453250302387237781643) (lf 7315365933) (lf 53331750363153) (lf 68727329415221)) (node (lf 14161207443) (lf 102816619585683) (lf 999917878962077846) (lf 3260709)) (node (lf 1269787) (lf 136901614297241) (lf 123709890928797) (lf 128653061865496)) (node (lf 30239724199943) (lf 118210990497927) (lf 1621361843598065704) (lf 1884262)))) (node (node (node (lf 1006706695) (lf 3825606697) (lf 15638143177) (lf 130307900137643)) (node (lf 3154239499) (lf 131403519221927) (lf 117661972979858) (lf 2039929)) (node (lf 3691175955) (lf 16443187381) (lf 119311441764505) (lf 3342675)) (node (lf 88521223397525) (lf 32438948806682) (lf 123710025212113) (lf 128654538260526))) (node (node (lf 84122371432583) (lf 58827026571307) (lf 6241787981) (lf 139104127393965)) (node (lf 88520417992845) (lf 106114751783085) (lf 16443449557) (lf 68727329235005)) (node (lf 963853893275631750) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3277173)) (node (lf 213006) (lf 68723839311917) (lf 133606435250403) (lf 123157785346106))) (node (node (lf 2885902347) (lf 129205167055019) (lf 5436399631) (lf 134706483585203)) (node (lf 1812127763) (lf 32439284424723) (lf 119311441748167) (lf 3260675)) (node (lf 119307817394325) (lf 66524816023605) (lf 6241820701) (lf 1179664)) (node (lf 1008911880453062800) (lf 178126521466952) (lf 131407143526567) (lf 128657222615126))) (node (node (lf 112709673787531) (lf 15906218155) (lf 114912656949392) (lf 13724936101522781667380)) (node (lf 10182981059645284720658) (lf 837769598330101906) (lf 66526426882133) (lf 3309867)) (node (lf 237595) (lf 106115288604825) (lf 139103053717661) (lf 138548666662936)) (node (lf 96218610196615) (lf 126457260597382) (lf 136904835670185) (lf 1917034)))) (node (node (node (lf 2617434119) (lf 12416524455) (lf 1663051) (lf 1071986469458493610)) (node (lf 122887) (lf 792729753094504590) (lf 5973385299) (lf 66528238960696)) (node (lf 5838659591) (lf 31339772796967) (lf 136903762043081) (lf 3309923)) (node (lf 121506572230797) (lf 12550815898) (lf 123710025113761) (lf 102266795671606))) (node (node (lf 110511187370119) (lf 58827026554891) (lf 14027432139) (lf 16040943847)) (node (lf 114909770817679) (lf 106114751783057) (lf 16443416725) (lf 68726725247036)) (node (lf 1253401) (lf 100617260679318) (lf 6241738779) (lf 3187075)) (node (lf 106113677893785) (lf 1581121) (lf 1892455) (lf 133053390143546))) (node (node (lf 11476770955) (lf 1053937981860438154) (lf 5369282574) (lf 134156727763122)) (node (lf 5570256915) (lf 11289920813158069854226) (lf 119311441649815) (lf 3350935)) (node (lf 119309428072601) (lf 106115288719541) (lf 68725987057749) (lf 85772107743256)) (node (lf 1417385) (lf 14228750536) (lf 1071984270166999206) (lf 138552827412566))) (node (node (lf 95118293082253) (lf 1062946280693907596) (lf 5839167571) (lf 136905641320629)) (node (lf 117108257235091) (lf 3825639475) (lf 53332287348761) (lf 3309875)) (node (lf 3959644171) (lf 7084382990303170461848) (lf 1135030266232471708) (lf 117658213859356)) (node (lf 127004935774343) (lf 5973286983) (lf 136355079848104) (lf 1982578)))) (node (node (node (lf 13355786375) (lf 11879653513) (lf 7181262859) (lf 68726792478797)) (node (lf 96216999387271) (lf 1071952929991475342) (lf 7852466261) (lf 136905641238713)) (node (lf 100615582834835) (lf 30790016974886) (lf 123709622493337) (lf 3309929)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 1013431976714698912) (lf 126456051843126))) (node (node (lf 110512261243017) (lf 10994736881380184383498) (lf 14832771277) (lf 1990771)) (node (lf 6493974569610265067656) (lf 797232803100295312) (lf 48934106587159) (lf 16980541660)) (node (lf 84122774184073) (lf 66524279136309) (lf 6174621722) (lf 95667175669776)) (node (lf 123708011454621) (lf 4362567728) (lf 56631426072614) (lf 123158187999296))) (node (node (lf 13624270987) (lf 4094009387) (lf 5436448785) (lf 68727597867123)) (node (lf 12013707411) (lf 133602945179827) (lf 122609976533143) (lf 3211543)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 68725987057693) (lf 105563317338136)) (node (lf 1368103) (lf 6912925767) (lf 1908841) (lf 133055940280416))) (node (node (lf 918828891648401546) (lf 26391433527334) (lf 5839151123) (lf 139104933028053)) (node (lf 954862087250813074) (lf 7852204085) (lf 66526963769429) (lf 3309885)) (node (lf 102814874558603) (lf 9150449853405433495704) (lf 15034212566) (lf 1277980)) (node (lf 127005875298439) (lf 7047159881) (lf 58830516477995) (lf 138554706460786))))) (node (node (node (node (lf 1204363) (lf 1384489) (lf 14564335817) (lf 131407546245347)) (node (lf 3154255887) (lf 97318524510351) (lf 118211795902611) (lf 1117027414004367540)) (node (lf 3691192343) (lf 12148170901) (lf 66526963769369) (lf 3342661)) (node (lf 1286173) (lf 32989308665898) (lf 6510313552) (lf 102266258800686))) (node (node (lf 13355901063) (lf 8560118009301034123400) (lf 5436448843) (lf 139104127639757)) (node (lf 1187857) (lf 35737416605713) (lf 16443416787) (lf 136904768684216)) (node (lf 118209782145171) (lf 101717107957911) (lf 136903761928345) (lf 3342701)) (node (lf 1812127759) (lf 68723570860077) (lf 194620672491619) (lf 138550679928886))) (node (node (lf 1812062219) (lf 129205167038635) (lf 15906480269) (lf 63228495937586)) (node (lf 7674638256168252833928) (lf 32439284441139) (lf 48384350666774) (lf 3162371)) (node (lf 101715094462601) (lf 66524279136297) (lf 8389402717) (lf 123154966773776)) (node (lf 864779649611399312) (lf 12953452704) (lf 131407277777063) (lf 136352327729216))) (node (node (lf 9887797121270329483274) (lf 7315234829) (lf 123709085556881) (lf 68727597867093)) (node (lf 12013756563) (lf 133603213631667) (lf 999917328870719638) (lf 3309861)) (node (lf 1946378259) (lf 106115288703129) (lf 139103322218701) (lf 1245208)) (node (lf 56628540203047) (lf 127008023044231) (lf 136904835915977) (lf 133056342933606)))) (node (node (node (lf 4764803079) (lf 3288670217) (lf 14564270217) (lf 131407411962027)) (node (lf 122891) (lf 96218744414351) (lf 133055135768722) (lf 66528306077785)) (node (lf 5838659603) (lf 16443154581) (lf 123709622509769) (lf 3178845)) (node (lf 121506840682651) (lf 102816351084699) (lf 123710025212065) (lf 1425454))) (node (node (lf 92918464454791) (lf 58827831877675) (lf 7315529805) (lf 138554371817676)) (node (lf 114908697059469) (lf 97318524526737) (lf 14564368533) (lf 68727262249052)) (node (lf 963870386017198226) (lf 101167352135846) (lf 9150593986187708924056) (lf 3309941)) (node (lf 180238) (lf 68723839311901) (lf 15705358563) (lf 126456320278586))) (node (node (lf 5033385995) (lf 129204361715851) (lf 5033746447) (lf 133605898215603)) (node (lf 3422740499) (lf 63225878470707) (lf 119311441748119) (lf 3285391)) (node (lf 101715094446217) (lf 35737953443865) (lf 8389369933) (lf 133050571571216)) (node (lf 1008911880453030032) (lf 1679561) (lf 127008828350631) (lf 1753174))) (node (node (lf 95118293049483) (lf 11879686285) (lf 123159329734800) (lf 13724936103172250435636)) (node (lf 10182981059645553156114) (lf 1089971177462849682) (lf 48934106603545) (lf 3211569)) (node (lf 3959660571) (lf 136902151184553) (lf 139103053652125) (lf 100066027552796)) (node (lf 127005338443943) (lf 126458200121478) (lf 136355080093896) (lf 133056611369066)))) (node (node (node (lf 9597689991) (lf 11342766217) (lf 630859) (lf 1062978719843958954)) (node (lf 3154239495) (lf 1071953480082866342) (lf 6241820755) (lf 66528238829624)) (node (lf 5838921751) (lf 31339772796951) (lf 119311441666201) (lf 3342691)) (node (lf 121506840682645) (lf 12550750362) (lf 123709890961569) (lf 105565330604086))) (node (node (lf 110512261111943) (lf 58827831861259) (lf 14832738507) (lf 16040943791)) (node (lf 114908697043081) (lf 106114751766673) (lf 9003002018649834406036) (lf 139104664527069)) (node (lf 396347555212083220) (lf 1515577) (lf 5570650139) (lf 3219847)) (node (lf 123705863938201) (lf 35738222010417) (lf 57181517660230) (lf 136351925076026))) (node (node (lf 13624254603) (lf 1053944578930204810) (lf 4966629390) (lf 1099011914909499570)) (node (lf 5570453523) (lf 11289920815357093109778) (lf 122609976631495) (lf 3244301)) (node (lf 119309428007049) (lf 101717107974297) (lf 53332555767837) (lf 95667712540696)) (node (lf 1482921) (lf 1630279) (lf 1044962122311188646) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 1433647) (lf 63227757764691) (lf 139104664576213)) (node (lf 99516339626131) (lf 4094074931) (lf 66526426882121) (lf 3326259)) (node (lf 221195) (lf 9150449853405433594024) (lf 1135030266232406172) (lf 123155772080156)) (node (lf 100617059360903) (lf 7047028807) (lf 1925227) (lf 2031736)))) (node (node (node (lf 10134610055) (lf 15637815465) (lf 129206375243915) (lf 68726792478765)) (node (lf 79174434898054) (lf 1450033) (lf 7852499029) (lf 136905641107641)) (node (lf 118207768879251) (lf 30790016974870) (lf 136903762026649) (lf 3342697)) (node (lf 990879889489084564) (lf 35738222026797) (lf 1013431976446263456) (lf 128655075131446))) (node (node (lf 900812294115631238) (lf 102816082665643) (lf 15906513101) (lf 64329148424243)) (node (lf 7674566190327676371080) (lf 864788446912544912) (lf 48934106488855) (lf 16980476124)) (node (lf 101715094462613) (lf 35737953558569) (lf 5503533082) (lf 100065222246416)) (node (lf 106113677861009) (lf 4362534960) (lf 131407277777123) (lf 126456722931776))) (node (node (lf 11476885643) (lf 7315234859) (lf 6510223433) (lf 66528306159701)) (node (lf 14161191059) (lf 102816485367955) (lf 999917878962176198) (lf 3178789)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 68725718491165) (lf 117657945423896)) (node (lf 30239724216359) (lf 5839052807) (lf 66527500755017) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 26391433527310) (lf 63227757748243) (lf 139104933028021)) (node (lf 954862087519248530) (lf 4094074901) (lf 53332287332377) (lf 3350935)) (node (lf 85772310036618) (lf 9150449853405299277976) (lf 1843297) (lf 133051376877596)) (node (lf 819750800968704134) (lf 14027399367) (lf 59380809351242) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20063ed85070ecd 0x5e40d548038fee 0x201e0b28394900b 0x174a404c1790f59) (w 0x145c1ea480b8b5a 0x203e10a8330901b 0xcdc1984811866a 0x205610c85f49027)) (q (w 0xe5a40bc24d0539 0x6b413f81650452 0x4840fb83329033 0x207617383929037) (w 0x1df240fc5490ef9 0x47419848218742 0x209608083309047 0x6b2413c12309c9))) (q (q (w 0x8cc13f482982f2 0x20b617580089057 0xc72378c7350de1 0xe8c1dc482f8686) (w 0x20ce186868a9063 0x139241ac01b0081 0x139241bc3ff080e 0x6b241cc6c50ba2)) (q (w 0x41c0d7483b900e 0x20fe18282ec907b 0xeea420c26d0d75 0x6dc3de48438746) (w 0x1ccc36c4845836a 0x7e42ea46d78dae 0x211e28c86a68db3 0x1952424c5250d4d)))) (q (q (q (w 0xd9c0ed484b8ce2 0x213e1ae83c4909b 0x1ba41e686d50e0d 0x159c2b183d490a3) (w 0x1afc13883c690a7 0x215e1b6884c90ab 0xa5a406c50d1019 0x1c0c0485983f2)) (q (w 0xb141c441818306 0x216e12082988307 0xcd242ec2ad078d 0x13cc3d2485f83f2) (w 0x1a92430c79b0f32 0x8640ed48638a32 0x1ef41a187de90cb 0xab40ed48678f36))) (q (q (w 0xb5c36786f290d3 0x1c041e646cf8dca 0x21b61b681da90d7 0x1b560e986d50dd1) (w 0x24374c0590539 0xe5c1c980e7064a 0x19c4352486f847e 0x21ce2bd86c490e3)) (q (w 0xe4a434c2b110d1 0x219243ac3c304d2 0x219635286a70cea 0xe5443bc05f0725) (w 0x21ee125800890f3 0x185243ec24d052d 0x19c4329487f849a 0x220e2d686129103))))) (q (q (q (q (w 0x1a82442c1f90535 0x70c1e248878ce2 0xa72445c35d1113 0x11ec3f3488d83f2) (w 0xe8c1d087828fcf 0x22461d783bc911f 0xe5a449c47b0f89 0x1ba6361824b0dd2)) (q (w 0x36c259819301fd 0x225e18380fe912b 0xa6244cc16d0eed 0x121c270489b8496) (w 0x227616c8392890f 0x227e08e82e50661 0x228603086150b65 0x228e3bb85530fc1))) (q (q (w 0xe2a452c43f0c65 0x22a61d488a78466 0xde61be81d706f1 0xdf60ea81d906f5) (w 0x2f2455c2a5077d 0x802456c05500b6 0xc141ca4201842a 0x22c639a86c6915f)) (q (w 0x22ce0e980010dbe 0x1a5a116c22d046a 0x141c34b42358cbe 0x22de25780fe916b) (w 0x1b1e36486c70001 0x95a364c65d0c89 0xd0c3b548b984d2 0x8cc3c948bb8682)))) (q (q (q (w 0x79c14148bd8f6e 0x23061a488b4917f 0x1aba461c1e70b79 0x18430c48c58aba) (w 0x17430c48c780be 0xd0c1df48c980b6 0x233632d86bc9197 0xc7a467c4ad0d0d)) (q (w 0x234e1a488d1820e 0xa6246ac3090d79 0xb3c1c448d78426 0x236e159829a91b3) (w 0x1afa46ec1e70639 0x1cd438448df8962 0x196c34b47098e02 0x23862ee85b68e6b))) (q (q (w 0x1d32471c67d0d79 0x239e3c788e5854a 0x1f1a474c2290735 0xea43b948eb8692) (w 0x9401484e691db 0x23c625583d491df 0xf52479c1d90585 0x143c1ea48f5895a)) (q (w 0x14841ea48f78a12 0x23ee162833491f3 0x1f0247ec1d506fd 0x12941ea48ff8c2a) (w 0x1a9c18686889203 0x13ec34b49038d42 0xb040ea82be920b 0x1efc2d287c0857f)))))) (q (q (q (q (q (w 0x241e18283748583 0x1a8435282230be5 0x242e10f86a69213 0xcc4486c2150405) (w 0xf1a488c335121f 0x244e0eb81d9057a 0xf3400088b10e01 0x18e431b85ae8e03)) (q (w 0xb1c16688b29163 0x245e037819a922b 0x246627084a50b35 0xf1c1e2821b06f5) (w 0x247617383349237 0x247e2cf843d0b35 0x24861e783d30a5a 0xf12491c2e70735))) (q (q (w 0x80c197492586b6 0x74a493c1d706aa 0x101c2cd485190a2 0x12b435c49298b3a) (w 0x24b60b787749257 0x15da497c40107d5 0xe522bac57507a6 0x2034413457785ce)) (q (w 0x24c62588650904f 0x24ce2f685150d41 0x24d635082230d49 0x1e163c280870e7d) (w 0x302367c6cf03a5 0x220a49bc43d088a 0x4a400448838c6a 0x99c4284939824e)))) (q (q (q (w 0xd341a884a10866 0x6240c586b30d6a 0x5940d542678776 0x24ee08481aa8867) (w 0xcc249ec2e70cb1 0xe8c1c4493f85b6 0x250e32e86969283 0x14ea4a2c5470a71)) (q (w 0x106c380494788f6 0x5b41334949882e 0xffc2ec4267875e 0x16b4328494b8812) (w 0x253e28884e0929b 0x1a1a4a8c3af0775 0x11b24a9c3090c9a 0xf442cc859b0376))) (q (q (w 0x1014020495587a6 0x6d41e24957803a 0x256e0bc853c92b3 0x257623e84750e01) (w 0x257e291851d07a9 0x14f247cc51b11f1 0x18124b0c41902da 0x9040ed49638832)) (q (w 0x25960fd81ef0012 0x6b24b3c3090725 0x5ac0d549698112 0x30c00b804092d7) (w 0x151c29e496d818e 0x235e46b829c92df 0x194a4b8c0990359 0xb1418f497385ce))))) (q (q (q (q (w 0xc34182865492eb 0x25e60b681aa92ef 0xc7a4bdc089035d 0x45c263497d866e) (w 0x260608b81aa92ff 0x16224c1c2511245 0x141c2c2498588be 0x26262bf857c930f)) (q (w 0x80a4c5c5410b09 0xf74263498d8426 0x26462ae8584931f 0x138a4c9c26d04a5) (w 0xd84199499587da 0xe4a4ccc1f1132f 0x1c1c1e6499b8c16 0x267604081ae8e0f))) (q (q (w 0x20b24cfc26d0c31 0x7042cf49a184a2 0x269608b81ae9347 0xe224d3c3ed09bd) (w 0x9c27049a98752 0x269e4d389ab89be 0x26b601480270665 0x24224d7c3630d4d)) (q (w 0x14442cc49b18a22 0x26d601282029367 0xe324dbc32f0662 0x75c4da49b982f2) (w 0x20cc345832f0662 0x26ee0bc853a936b 0x16624dec3dd0985 0xcca4dfc443087e)))) (q (q (q (w 0xd6c19749c18436 0x271607283309387 0x271e2ed80270669 0x17a42ea82150d4d) (w 0x19d416e86529393 0x273631a86c49397 0xc7a381c7030799 0xa41f549cf822e)) (q (w 0x274e2e989d18baa 0x20562e988150bb5 0xcca4eac1790715 0x107c30b49d786be) (w 0x276e28889a693b3 0x138a4eec69f0661 0x151c2c349df87ae 0x278e274858493c3))) (q (q (w 0x1a9c4f2c2190be5 0x27a632d86b293cf 0x27ae33a82dd0ca9 0x1a2a382c7050799) (w 0x27b632886590612 0x1aea4f7c3530775 0x151c2c249f18ce2 0x27d6044845293e7)) (q (w 0x164c1e249f788c2 0x27ee044845493f3 0x269a1e6c7090799 0x18c21047098a12) (w 0x269a4fec6130c22 0x15042c349ff895a 0x280e0b7853a9403 0x28162ce84ab0b3d))))))) (q (q (q (q (q (q (w 0x1142503c2230785 0x17743494a0987ba 0x28360b6853a9417 0x25a2507c1011009) (w 0xf5c22a4a1182da 0x2240d7810109ca 0xcc4012832e9427 0x285e0308420942b)) (q (w 0x20d250cc35f0d49 0x37444b4835842e 0x26ce2bd89b2912f 0x25524ccc1211331) (w 0x1b4400049558aca 0x1b4e36980008da3 0x2365c6cb0001 0x1b7c0e940018d9a))) (q (q (w 0x1b7e37081d28d9b 0x74a370c6e303a5 0x1b9c0e946e38dca 0x1b2e39b86ca83a7) (w 0x1b8236fc7370dbd 0x1ccc38146e18e66 0x1b9e39487128dcb 0x2381c7290e45)) (q (w 0x1ca437140018e52 0x1b4638886d08dc7 0x1bda382c7110e09 0x1bfc36946f78dfe) (w 0x1bfe25389528da7 0x2282388c43f0c61 0x69c22b471380be 0x1232391c53f0992)))) (q (q (q (w 0x1ca6075800907ce 0x26a2399c4191411 0xc9c41f473782de 0x254e00d82029143) (w 0x14fa4d4c1791275 0x286e0bc8a098832 0x14e250ec3a10775 0x10644ad4a1f8832)) (q (w 0x123407586529443 0x177c2f088509447 0x289e02f8254944b 0x28a600280e51221) (w 0x1b12515c17f0729 0x201c29d4a2d8c76 0x28c636886f4945f 0x2602519c10912f5))) (q (q (w 0x12944984a3582da 0x194c25386589263 0x137c2e586c4946f 0x45408786d29473) (w 0xeb436a4a3b835e 0x28fe0b7853c947b 0x29061ef83d90e01 0x1232521c55312c1)) (q (w 0x1a2c32a4a4581ca 0x29260fe8332948f 0x1672525c6d30e2d 0x29362b484670376) (w 0x1952527c3370789 0xf644ae4a5188e6 0x13142638095011e 0x10644fa4a53835e))))) (q (q (q (q (w 0x295e33886bc94ab 0x247419881f306fd 0x296e1a4869694b3 0x1afa52ec43f0d7d) (w 0x5b449d4a5f8ace 0x298e2e1832e94c3 0x6a2409c2c51025 0x2244d24a658202)) (q (w 0x29a647383bc94cf 0x139a535c213065d 0xf9c2734a6d8916 0x29c60e185a094df) (w 0x1902539c10914a5 0x12044a44a758b4a 0x283623d8a0c94ef 0x276a53cc1070355))) (q (q (w 0xdbc0ed49db8af6 0x18fc3594a7b86d2 0x29f616286448c7f 0xebc3594a7f945e) (w 0x2a0e13686329503 0x840044a858c32 0x2a260b681ac950f 0x1c9631187050e49)) (q (w 0x1c6c2f14a8b84ca 0x292c2d3471b8dbe 0x2a3e2368598951b 0x13120d4c0890351) (w 0x4840ad4a9188e6 0x2a560b289689527 0x115254bc16b12d1 0x4240d74a9987ba)))) (q (q (q (w 0x2a7623984e09537 0x1acc19b865b0d49 0x5b42a9853a953f 0x28a60758a289543) (w 0x594551c2c50729 0x2a9e1ae8958954b 0x6940d080db01f9 0x17fc12f86249553)) (q (w 0xf361e684829557 0x15b62b6856f07a9 0x14e2556c473143d 0x1b543934aaf88e6) (w 0x265e0f989969563 0x2052495c4ab1255 0x11cc26f4ab389ae 0x137c072848e956b))) (q (q (w 0x1c843114ab789ca 0x1c8604a86d28c47 0x174a55cc3090729 0x18d44054abb87c6) (w 0x2af62d689ec9017 0xf7c263801108ad 0x2b062d68610957f 0x12143284ac38c6a)) (q (w 0x233434b4ac58cee 0x2b2633c8652958f 0x2b2e216842908a1 0x169a566c1b9078d) (w 0x112c0d64acf8e2a 0x29be0948a6e95a3 0x137a569c1010355 0x10542294ad587c6)))))) (q (q (q (q (q (w 0x176c20185d495af 0x1af4326839495b3 0x2b76047870095b7 0x2b0456fc43713f9) (w 0x192c35d4ae18b5a 0x2b961f384e495c7 0xe5a573c3e507a9 0x2bae1288ae982fa)) (q (w 0xef2576c47b1435 0x1a443594aef8746 0x99e2a9826695e3 0x29fa579c541145d) (w 0x91c1cb4a7f88f6 0xf441ff8ab695eb 0xf441f18ab695ef 0x2bee0808a9c95f3))) (q (q (w 0xb1457ec4730c89 0x2c062d3864095ff 0x1384581c101035d 0x2c1e173832e960b) (w 0x5840b180d901fd 0x2c2e1a98ac69613 0x2bee0d58afb0a75 0xeea586c55d0b0d)) (q (w 0x110c5414b0f866e 0x8ea541c6110c32 0x1392588c6e10dd6 0xd7c1e14b1387ca) (w 0x174c01481fe962b 0xc141784b178baa 0x139258cc3350666 0x1a9258dc3e30a2a)))) (q (q (q (w 0xeec2c2833709d2 0x2c7e19b83be963b 0x2c8628a850b07a9 0x2aea591c4e90b11) (w 0x4a45724abb8bce 0x174c20089d2964b 0x149c28f83d4964f 0x2ca61b883c88a3f)) (q (w 0x1a92595c5590b0d 0x18a435f4b2d8d12 0x2cc61b886a6965f 0x7fa599c62d0d7d) (w 0x175c01282150652 0xd643514b3589ca 0x2cd43534b378cfe 0x19fc35e4b3987c6))) (q (q (w 0x2cf631386be9677 0xe4c1cb80e705dd 0x2d0631a85b0967f 0x2d0e1e884091205) (w 0x1a925a2c2e50669 0xb641ca4b4786b2 0x2d2e59e83d49693 0x26ca5a6c5e9135d)) (q (w 0x1a225a7c435086e 0x2ada5a8c5f303ae 0x2cec0ed4b538af6 0x29de23c8a7696ab) (w 0x174a5abc027125d 0x11ec4de4b5989a2 0x27764ee865296b7 0xe4a5a3c675168d))))) (q (q (q (q (w 0xcc25aec2e7048e 0x4042734b5f961e 0x29260908a4896c3 0x2d8e33a82e10ca9) (w 0x2f25b2c3ab0775 0x288c3284b6780ea 0x2da617389b69447 0x2dae2d686351575)) (q (w 0x1bba5b6c21f0be5 0x19ba155c2ab0dbe 0x1b7e320864705f2 0x1aea377c67d07a9) (w 0x238c1ea4b6f8c52 0x2dc620486a091c7 0x2dce0d681691475 0x139a5bac65d0d65))) (q (q (w 0xf442b94b7788e6 0x17840f185b896f3 0x2df60b281ac96f7 0xf125bfc1b90789) (w 0x1cbc3354b8186be 0xadc42b466b8e0a 0x19aa5c1c3c5078e 0x2e16180866b893a)) (q (w 0x2e1e245812709c1 0x12145c4c6730ca1 0x1ad45c286ae9717 0xf3c1e98528970b) (w 0x2e3608b88048a53 0x19525c7c2eb0735 0x10dc48042e385c6 0x1bce37982d29203)))) (q (q (q (w 0x123a1fdc3fb0b6d 0x103440a4b918946 0xdcc3534b938ba6 0x84c0ff4b958bd2) (w 0x2e661e98630972f 0x130a5cdc47b0989 0x20b41ca4b9d88f6 0x2d2e4298b4a973f)) (q (w 0x1a925d0c2c5065d 0x14844294ba38cfe 0x1ae25d2c59f0b3a 0x19e435e4ba78c4e) (w 0x2eae1b786a69753 0x1aea5d6c2710d75 0x12b43444baf861a 0x17d25d9c6a31763))) (q (q (w 0x1f25dac40d043e 0x16b440a4bb78876 0x9407280089773 0x2ef612583969777) (w 0x1e925dfc51309c9 0x17c0044bc186a6 0x2f1628389f29787 0xa625e3c5ad0c31)) (q (w 0x106429e4bc98452 0x2f3628387a49797 0x1b4a5e7c4610b0d 0x2d925e8c17102ea) (w 0xbf43594b65869a 0x1b3217ec3ab0776 0x1b425e9c2a10546 0xf525eac17302ee)))))))) (q (q (q (q (q (q (q (w 0x16645ebc5690aca 0xe741a583ba97b3 0xa8415181d297b7 0x841458b9697bb) (w 0x12b425186508517 0x2f7e04e829a972f 0xe5a5f0c17912d1 0x16b45cb4be3849a)) (q (w 0x2f9e251848c97cb 0x22e614d88b90539 0x29125f4c1ef0ba9 0xb841c94a458946) (w 0x184c21c842097d7 0xf225f7c61917db 0xf125f8c2b906da 0xadc1e34bf386ce))) (q (q (w 0x2fde175839497eb 0x3de07b817b033d 0x36e0d080db0349 0x8125fcc2710d7d) (w 0x16b45424bfb8432 0x19d43294a859582 0x8c2724ac185c2 0x2ffe0f7829697fb)) (q (w 0x30061cb80e70725 0x2422601c1dd0501 0xbba5a8c90316a2 0x2eec2724c058612) (w 0x7c0044c0789be 0x38c0044c0981c6 0x194418482ec9817 0x10041f64c0d8cb2)))) (q (q (q (w 0x304627384e1181f 0xcca609c25d1165 0x8640ff4c1583f2 0x184260bc5d30bb6) (w 0xcc24c9c6191326 0x80c0eb821505e2 0x110c2b94c199632 0x307635e86bb1837)) (q (w 0xc7260fc2cf0c89 0xc2435d4c21859e 0x103420184e49847 0x309e0458280984b) (w 0x139c2708023181d 0x182437f86ba981f 0x176a614c397072a 0x1382615c0210046))) (q (q (w 0x9c43184c2d8a5e 0x2e82617c3c30d76 0x2e8613e838703ba 0xe9616383a5070d) (w 0x76a47dc1dd11f5 0x12c43524c3184ea 0x30d62d286429867 0x1aea61bc67112e5)) (q (w 0x2c845114c398c4e 0x30e65cb86711872 0xc1461dcb6f03b5 0x194c61c86a5126a) (w 0x10e430c4c398ce2 0x22fc3f244398c26 0x22c0d74c3d8f42 0x30f604c8c3c987f))))) (q (q (q (q (w 0x31063fc89f30fb5 0x41c621c099035d 0x311e3cd8761188b 0x3102624c1e70501) (w 0x30e4511851109d2 0x45c2624c4b972e 0x313e04081ac989b 0x114a628c0991349)) (q (w 0x23743c74c538132 0x1df262bc7e518ab 0xe5a62cc7b302d6 0x91c21c8619142e) (w 0x20fc49a830503b6 0x312c32980eb0d4a 0xfac60b4a178ca2 0x1e3a62dc4210006))) (q (q (w 0x317e0b28c5d92e2 0x91c31b883f072e 0x1a9418281db107e 0x194c32880eb126a) (w 0x115a50bca171896 0x31863f28c4b87ba 0x8e4631c6d10dd9 0xa5431c820498cb)) (q (w 0x1645434c678532 0x3004543c299052e 0x31ae11f8c69872e 0x1a1a636c4a5091d) (w 0x1afc637c6bb0962 0x7dc090833498e3 0x194c51b883298e7 0xc14192837698eb)))) (q (q (q (w 0x2b641f54c77842a 0x31ee2d685da98f3 0x31f63df83dd0f75 0x195263fc67105dd) (w 0x85414b4c8181d2 0x31bc5974c838436 0x12942464c6f8c52 0x237e46f8686990b)) (q (w 0x1aec643c4430c61 0x322e4208c898d7a 0x22e2646c26d0c61 0x184a647c29d0486) (w 0x324631b82430c52 0x1b12649c23f072d 0xc141c94c958c6e 0x86c10a8294992f))) (q (q (w 0x1a1646f86849933 0x237e2a385490f05 0x1d5264dc8b10ca5 0x304264ec7810a0e) (w 0x15243b84c9f8c72 0x10642284ca18f5a 0x329620c84529947 0x319a653c48b1821)) (q (w 0xf5c22b4c999932 0x32ae0fb83349953 0x2fba656c4610b11 0x18d42ec4caf8c6e) (w 0xf4c2478c2c9963 0x12ac35e4c2d879e 0x166c48f85789967 0x32de2d2879c996b)))))) (q (q (q (q (q (w 0x56265cc269072d 0x257245bc161116e 0x321a65dc41b082e 0x321e35e86bb049a) (w 0x205a657c24d195d 0x196c52848178c6e 0xf3c1e8857894a3 0x228e46f88a2997b)) (q (w 0x2fda65fc36f0791 0x13a42cd4c819902 0x330e2bd848c9983 0x331627089ab0255) (w 0x331e61581fb0535 0xf52664c1ed17bd 0x11aa665c46708d2 0xa6a666c43f0812))) (q (q (w 0x1b0c667c01f004a 0xccc1978c0b19a3 0x335620689e499a7 0x279a66bc6a30d4a) (w 0x335c34484ad07a2 0x11bc1e7847093cf 0x11c6279869688df 0xe5266cc285065d)) (q (w 0x336e184896700be 0x1b0c1368271052d 0xa6c02d825699bb 0x8540ea8c8319bf) (w 0x192c2d84ce18436 0x339601d815a99c7 0xf0a5dfc57b177d 0x10044054ce786de)))) (q (q (q (w 0x17a42ea4ce9881a 0xfac002848c99d7 0x33be27d8a5a99db 0xf52678c33305d9) (w 0x1840c24cf38bce 0x6e402a807e99eb 0xf3c20280c50182 0x33e61af832e99ef)) (q (w 0x1d6a67dc5a50b79 0x1d6267ec7b709f6 0x280a67fc7a509f6 0x10242fa4d0188f6) (w 0x34161af86a69a07 0x341e27984fb0ec1 0x341c3b584f50fbd 0x1f2c283875e9a0f))) (q (q (w 0x342e1ad83c89a13 0x3ac1784d0d8562 0x16ea687c3090c9a 0xf4c2364d1187ba) (w 0x11cc32c4d1387a2 0x341c68487d29a2b 0x3426184832e9a0f 0x4b2446c6391119)) (q (w 0x100c4d34d1783ee 0x16bc32c4d1989be 0x347615683c29a37 0xbc268fc05b052d) (w 0x3486199832f01c6 0xa52691c4590b31 0x1b02692c2290102 0xf4c2b18d278c62))))) (q (q (q (q (w 0x34ae1f684e49a53 0x34b6019812302c1 0x1f268fcd1f0535 0x1afc0298d2f888e) (w 0xa6a698c19f034a 0x2222699c21f0432 0x100c3534d3586e2 0x1a9c6834d3789be)) (q (w 0x7bc0ed4d3989d2 0x18e43624d3b8b5e 0x34fe1b883c49a7b 0x6c26a0c05700fd) (w 0x23dc2cf4d438132 0x351e00c803e9a8b 0x1b4a6a4cccb0579 0x1c426a5c707011a))) (q (q (w 0x133c522471184e2 0x31b60748c6c948b 0x21fa5dbc057176d 0x6d45f9487f8c6e) (w 0x2fc60df8bf09a9b 0x2ffa6a7c1b51a7d 0x4a46554bff8c72 0x2bde2038af69957)) (q (w 0x31ba64fc6c3193d 0x145469b4d5183b2 0x28400180a29a6f 0x4bc00281308143) (w 0x4be1758c808147 0x2b82098c6351509 0x18d45dc4a858c6a 0x2ee61be83c295c3)))) (q (q (q (w 0x320651b868b0ca5 0x2c623c3c9710f0d 0x16b44e84d5383ee 0x16942dc49d19016) (w 0xa42e48bfa9aab 0x355e1aa83c297f7 0x95a6acc4610ea5 0x356e14b8d1f04da)) (q (w 0x76a6aec4350841 0x35861ad8d5f86aa 0x358e17880050405 0xa6a6b2c3dd0fd5) (w 0x335a6b3cd1f013e 0x3a432c4d6983f2 0x35a66b483329ad7 0x17d26b6c05f150d))) (q (q (w 0xcba6b7c5d515b2 0x12945474c099812 0x3f2547c3d107a6 0x3e40d24d71896a) (w 0x35d616e832e9ae7 0x35de30984390c65 0x76a6bcc5411a01 0x31e42ed4d7b8562)) (q (w 0x105420c88fe98f3 0x35f625384e091ff 0x1026bfc0e102fd 0x63c0e44d818822) (w 0x361607083949b07 0x2274513ca270729 0x4941984d8783b2 0x362e1738c749b13))))))) (q (q (q (q (q (q (w 0x363664081f30b5d 0x1902474c16511d1 0x9b41c94d8f88f6 0x364e2b488f69b23) (w 0x36565b48213160d 0x365e14a83250725 0x1fd26ccc2d903b5 0xf0a6cdc7f90cba)) (q (w 0x367e44e8d9d850a 0xf0a37dc6e30df5 0x368e1b78da18562 0x30041cb806102fd) (w 0x369e67f87989b4b 0x36a6126863718d1 0x59e0b481670da5 0x185a6d5c1050da5))) (q (q (w 0x36625a0c6151682 0xe426d6c2b70572 0x941984daf82f6 0xaf26d8c2e7160e) (w 0x31b435e4db38372 0x100447846ff8dfe 0x2e6a6dac4e109ce 0x15ac0bf4db789f6)) (q (w 0x31c45cc86869b73 0xf9c2ec4b999912 0x2e626ddc5af1162 0x101c3534dbd861a) (w 0xb643444dbf8812 0x7dc14e4dc185ce 0x371607083309b87 0x18626e3c2e50736)))) (q (q (q (w 0x9c46384dc98c6e 0x9c43094dcb9732 0x49c1984dcd9aee 0x37460fc832e9b9f) (w 0xcc419981f31b31 0x37560f98c789ba7 0x294629d8a510d65 0x1a9a5d9cbb31a09)) (q (w 0xf225d8c6a31762 0x37661b68dd78386 0xc7a6edc1f918f1 0x320c0ed4ddd859e) (w 0xd8c0ed4ddf992e 0x9526f1c3591bc3 0x379613686390c12 0x331a6f3c3750d49))) (q (q (w 0x7ac1994cc78d86 0x8fc6004de986c2 0x37b61ad81da9bd7 0x1a8a6f7c08b1055) (w 0x41c3af4df18ce2 0x261c3ad4df3822e 0x14c03e4df58f5a 0x1dc26fbc1a5033e)) (q (w 0x4243d54df982da 0x4243cc4dfb8eb6 0x1d8a3cccdf30eb2 0x1e7a6f9c1e7020e) (w 0x21c6244dfd994a 0x20aa6ffc7410f5e 0x26422b4e018132 0x381608b83209c07))))) (q (q (q (q (w 0xa72703c16b14f1 0xb845644e098426 0x383604c82809c17 0xc8a707c3410775) (w 0x111c3194e11859a 0x47c09180089c27 0x2eae2f48baa9c2b 0x9466d8d850011)) (q (w 0xc24186832f0662 0x385e14f8e0c99b7 0x15c270cc1011885 0x386e0cf819b00ee) (w 0x307a70ec08d0da1 0x5ac1c44c1f88f6 0x16c0288c309c3f 0xf7420c87e280b7))) (q (q (w 0x1f0a618c45508a6 0x86c15d4e2191ca 0x389600382ec9c47 0x30c05f821d0575) (w 0x38a615a83c69c4f 0xc9414b4e2b838a 0x91440e4e2d8726 0x38c617386549c5f)) (q (w 0x23f2719c0e309c1 0x1e640d548fd83b2 0x38de0fc8cdc9c6b 0xa6a71cc5410341) (w 0x21c0d64e3b83da 0x28f61d58a3c9c7b 0x347c14d809d1059 0x39062ac8a249c7f)))) (q (q (q (w 0x1c1a721ca290919 0x26122acc5590aaa 0x18f46904e458a06 0x174c1ff89d29c8f) (w 0x392e16f83949c93 0x39362ea8d331add 0x76a727c0cf05ad 0x9c63c4e5183d6)) (q (w 0x92c1c94e538bb6 0x395e0bd80089cab 0xf5272cc17b0729 0x93c14c4e5b95b2) (w 0xfaa72fc8c91cbb 0x398656c85db1856 0xa6a44dc09b1135 0x2bc42c24e6383ee))) (q (q (w 0x5d43634af18776 0x399e29286a49ccb 0x188a675c1ef19d5 0x159466546238dc2) (w 0x257c370c59f0b36 0x11cc50d4e69949a 0xe8c0bc83889cd7 0xe2418b81aa9cdb)) (q (w 0x196451b848c9cdf 0x1dd42ae8bce9ce3 0x39d610982049ce7 0x14f273bc1dd0645) (w 0x29422fdc6b50bf6 0x2f2273cc1790a8e 0x2f260d6838b0102 0xa6a73dc1b5078d)))))) (q (q (q (q (q (w 0x337c5ff4e7d8102 0x3a066a688689cff 0x25f41e14e839cf6 0x3a1e0de83c49d0b) (w 0x3a2633a83690d49 0x1b1a745cd070d2d 0x3c40994e8d8226 0x20a2747c16102c6)) (q (w 0x3a4e14c8e918102 0x3a560d58385063d 0x280a74bc2110d29 0x12643374e998a92) (w 0x19be32d8afc8933 0x69257ec2290715 0x14746654e9b895e 0xefa74ec59b0b3a))) (q (q (w 0xd9c4444e9f853e 0x37763cc8ddc9d43 0x1792751c113035d 0xfde2dc85bd07ee) (w 0xc8a2dcc319035d 0x22ca2f2c283034e 0x3992752c1e503be 0x3a9e3668e6582e2)) (q (w 0x17941d381e503be 0x7961c68387074a 0x3a321d2c17912e1 0x151c35943a7821a) (w 0x3aa611983869d1b 0x16742cf856911f1 0x190c24c86469d57 0x38760498e1c8933)))) (q (q (q (w 0xa0a756c22b04f9 0x3abe119838d034e 0x14fa758c0eb05d9 0x19dc72d4eb38096) (w 0xa0a72dc6350b5a 0x16cc2eb4eb58132 0x16b463c4eb79962 0x5e40c18e789d73)) (q (w 0x9a413886149cf3 0x27a64f48b1c9d77 0xcbc68f8ccf1815 0x279a58ec1f9182a) (w 0x334a75eccd70612 0x16943234cd39a3e 0x3b0608e80089d7f 0xa5a761c62913e1))) (q (q (w 0x10345b64ec59d3e 0x15b25b6c8711be2 0x21c46f88a57081a 0x280650086be9d8f) (w 0x19fc2f9840d0d49 0x9c1f54b37966e 0x3b2e16e8ac89d93 0x9f272dc6271cb5)) (q (w 0x3b3e0ee8ecd8452 0x1a5434c849d0cd9 0x2ac655886248cdb 0x1eaa312c42b0c49) (w 0x149c353492d925a 0xfda293c3650bce 0xe943d54ed18e3e 0x2f2614f8bc89da7))))) (q (q (q (q (w 0xef276ac09904fd 0x7ac6904bc99792 0x3b6633f8d209daf 0x23e476dc9551995) (w 0x3a7276eca4d1d56 0x2fd40ed4e9d8382 0x3b861a1876e9dbf 0xb5a771c47b0d91)) (q (w 0x151c3ff4a319462 0x3b9e21983949dcb 0x2692697cd2f0345 0x2f540e94ee9810e) (w 0x3bb61258ae89dd7 0x38b2777cd990729 0x9ac0d14e2d847e 0x6b4778c165072e))) (q (q (w 0x2a8e551831e9de7 0x3b9e18f82c51dcd 0xe4a4cec99d0535 0x5944b84ef59b32) (w 0x3be63688bdc9def 0xe5a77dc26d072d 0x2dcc3834efd84a2 0x3bfe23d864496e7)) (q (w 0x1e3a36dc0010db5 0x77413d8f018536 0x28c213dc29f0102 0x3c1604a8f0381a6) (w 0x6b2783cc430f1d 0x1bec1d84f098f0a 0x1c1437a82d68df7 0x3c2e2d6843885af)))) (q (q (q (w 0x302786c62b0c29 0xf744614f0f8076 0xe4c11f8c5c9187 0x3c4e4f186a49e23) (w 0x1e3a78ac3390d99 0x193c50b4f179926 0x35642c34f198c9a 0x3c7645185869e37)) (q (w 0x261638384f11309 0x10ca786c2471e19 0x3c861ca8f1f8202 0x1d32791c4f30b09) (w 0x32e41e14f2588c2 0x3c9e79285869973 0x16240d784bf08a9 0x161427987f69e53))) (q (q (w 0x3cb610983c29e57 0x1e3a797c5e90bb1 0xd0c18f4f318132 0x63c1ca4f33822e) (w 0x32b6656874c9e6b 0x278279bc97b0e8d 0x10342954f3988c2 0x3cee15782988a57)) (q (w 0x1e646214f3d847e 0x3b527a0c78f1e7f 0x273c3ac4f43853e 0x1d627a3ca9b1e8b) (w 0x1d725e0c8bb1782 0x1e6245dc8bb11d6 0x42462148eb8972 0xacc0f5829a9e93))))))))) (q (q (q (q (q (q (q (q (w 0x7ac4e0829a9e97 0x19fc1b586a49e9b 0x3d463388a229e9f 0x3d4e52b8c1b13e1) (w 0x3d5601c837302bd 0x352a25ec4bd0a75 0x120424a84270126 0xfe429d853d1512)) (q (w 0x5b42a485870b0a 0x46c36586dc9a97 0x1b2e46686448237 0x1b761b0835703b5) (w 0x12f62c284bd0355 0xcc2466ccdb0d75 0x14cc2624f578dba 0xe4a7acc5850356))) (q (q (w 0x31443d04a27944e 0x1d441a1873e9eb7 0x3d7e1a183ba9ebb 0x161422d855716e5) (w 0x3bec6384b738b12 0x3d861ca81db05ce 0x27843e44f6383aa 0x3d9e04c84549ecb)) (q (w 0x3694177864b0c31 0x3da636183931802 0x3dae3c78e2104fd 0x3daa7b6c5470ea5) (w 0xe5c3c782290132 0x2645444c5f98be 0x225a7b7c77d1ed7 0x2a243b94f71896a)))) (q (q (q (w 0x1e3a7bac0991ee7 0x317c0d98f779ede 0x1df41d787f898bf 0x3dee02c817e9ef3) (w 0x1df27becf790775 0x2df41cb4f7f82da 0x22ac2dc82809f03 0x97437d45b9854a)) (q (w 0x3e165e787429f07 0x9fc1a8834d1f05 0x3e0e15288ab077a 0x18a41238f690d75) (w 0x3e1e2a489609ed3 0x1fd27c4c7730f82 0x6b26a5c77d1a96 0x155c38348999132))) (q (q (w 0x2a243b745578ab6 0x32a665484e28ab7 0x3e2e1cb8c0102fd 0x3e362e4848f09c5) (w 0x57a7c7cc030665 0x2a243c04f919c32 0x541414f938132 0x36647ab4f958452)) (q (w 0x3e6619b86a69f2f 0x6b27cdc1790979 0x3e7e04c8f9d82d6 0x3e860d781011f1d) (w 0x28ec5b984eb0e0d 0x3ca40b4845f08b6 0x5a63c780990f0e 0x1e1e162882512d5))))) (q (q (q (q (w 0x3482412c0991f41 0xcdc7d04b7383e6 0x3e964b487469f47 0xd341a8839f03a5) (w 0xd947c743518e0a 0xa942dc8795024a 0x1edc4f08f828b73 0x2643a084610b72)) (q (w 0x1e3a2dcc1cd030e 0xcdc1994f83874a 0x3e3e14083bf03ba 0x317c3c783a50b71) (w 0xe943d645b98afa 0x317c3c785b91f4f 0x3ea67b587708b73 0x3eb63c78fab874a))) (q (q (w 0x16e62dc81b318be 0x16e47d7c3a50f51 0x1c022dccc5f0f1e 0x10bc5454c5f82e6) (w 0x1a92545c6af0d66 0x109c29e4ab99572 0x6b27d8c5450b0e 0x232c1d58bdd17aa)) (q (w 0x227d9c54715e2 0x9141cb4fb59b62 0x3ee60be8e569f6f 0x5fa7ddc0750341) (w 0x3c9a7dec003000a 0x3c947944fbf8a82 0x9ac0cd4f298132 0x17a43f24fc1872e)))) (q (q (q (w 0x3f0e0ee81e7044e 0x20b27e2c2291da9 0x76a7e3c39515d6 0x140c24fc98612) (w 0x5e43ca4fcb8006 0x15b428f8ce49f9b 0x1d407880db0ade 0x339603b81a08a3f)) (q (w 0x208a7e7c03f02c5 0x15bc5994fd181ce 0x3f5610b83329fa7 0x1fc27ebcfc90d79) (w 0x3e8c1df48bd917a 0x26440c4fa38132 0x5477c48198f1e 0x5cc1cb82290506))) (q (q (w 0xeac0d6816502ee 0x2642a381af13d2 0x210428f8c7e93d3 0x3dfc7a78b9503b6) (w 0x147e71087f90fca 0x5428f81e70235 0xe5c1ca82290506 0x40428c84b9026a)) (q (w 0x6b40bb817302ca 0x27a43c78099035e 0x1e3c2dc857d1032 0x12d47c682028a3f) (w 0x57410c801b05ce 0x227c42386a502c2 0x4941b283330662 0x15f42dc85190a3e)))))) (q (q (q (q (q (w 0xd846e9451f8fee 0x3ecc37d45b99f2e 0x1bee04c86950602 0x1bec2f183a70e31) (w 0xe5c114828303ce 0x6b4722816502ee 0xe0462181131512 0xa8415183b70132)) (q (w 0x1e8428f878f1032 0x1c662a38af08df7 0x5945ea8f95072d 0xd345ee81ad035e) (w 0x1bec1de83bb0132 0x46a28fc78f0a3e 0xe5c1148283002a 0x6b40b2817702e6))) (q (q (w 0xc4c04c81351886 0x15f428f878f0972 0x1bee1738f568a3f 0x1cea40cc3a50f65) (w 0x147c40c49e98742 0xb746c4451f8f1e 0xb9472c4c7f86ae 0x21e450a80089cb3)) (q (w 0xcc408e8e709df3 0x3e360b281b09eaf 0x375636185ad1ba9 0x1a9228fc51f0fb5) (w 0x108430a4dc19b82 0x1b0c7e982470c52 0x88c10a85d49f2b 0x1b0c7304fb38d86)))) (q (q (q (w 0x2fbe3618bee9cc3 0xdda611cc2318e1 0x2d7437d4fd98436 0x14f453b853a8df7) (w 0xdac33a86a494ef 0x34460f38d109fb7 0x1a9a7eec2e10729 0x12436848e191c2)) (q (w 0x3b8677087809fbf 0x1eba461c8c30fc9 0x2040614fe187ba 0x254e10b89529fc7) (w 0x20fa7f2c5470fe5 0x3f9e328865301d6 0x3fa63288eb10ca5 0xe4a6eac9991ba9))) (q (q (w 0x3f540b04ae395c6 0x147e28f87c29fab 0x10e27f5c6750d45 0xf3c5704fed9342) (w 0x11de23b87009fdf 0x26e27f8c64b0d45 0x15243b94ff38466 0x3fde0808f069feb)) (q (w 0x10760bb841d0a7d 0x1afa7fcc2290719 0x9a40ed4ffb8ae6 0x3fca7ffc21f1ffb) (w 0x3e1c3b85001859e 0xe94802c7b12007 0x3c945915007836a 0xf140df8f28a013))))) (q (q (q (q (w 0x402e04c8c489e53 0x3802806c5a512c5 0x256a807c3c3053e 0x1f52808c4190a8e) (w 0x1dea739c7451ce6 0x138a809c7b11f3e 0x77470650158916 0x215415b8fbea02f)) (q (w 0xf1c1b6836703b6 0x147c3c79007078a 0x406e0ec8c88a033 0x56a80ecbcb0fd9) (w 0x59480e501f804a 0x215413483970a82 0x40861e283c710ae 0x8742c484e91f21))) (q (q (w 0x289c64482bd1ee2 0xf0c792878f036a 0x147c80c9021037e 0x3e441388a009f23) (w 0xf0c81081bf1e4a 0x3bea7c8d0190a3e 0x161c2a086bf16fa 0x3e4442b8f250132)) (q (w 0x40643c79021037e 0x6fc1e34f918a3e 0x1364265815ca033 0x408e1e2851ea043) (w 0x40963d982330fd9 0xf1c14f809904fe 0x1ee2813c78f0a3e 0x401c81350299052)))) (q (q (q (w 0xf0a803c78f0a3e 0xae4793502786da 0x21b44ac88a303b6 0x147c7c883c717e6) (w 0x9a404c8f80a057 0x1e3c28f83c72056 0x3c9478e5007a00e 0x401c0da8f1d837e)) (q (w 0x3e463ed851f1f22 0x5a63b881690f55 0xf12803c35d0785 0x4943e7502b837e) (w 0x6d454b8776a05b 0x1e8462487e4a05f 0x26422a83d71962 0x20a465050319e4a))) (q (q (w 0x2640da8ca18b0e 0x147c0df8f250f1e 0x40bc3a35033a046 0x408c0df90330f5a) (w 0x406428f50238a3e 0x40be7928c52a033 0x1eb43bb8a970e8d 0x3c9404c8ca0952f)) (q (w 0xf1c0da8a971943 0x2a5e28f878f2032 0x1e3a80cc2b703b5 0x3aec20a87db205e) (w 0xdb41b39019057a 0x1b0c54b851f2046 0x369475d4a979f22 0xf0c0df82bd048e))))))) (q (q (q (q (q (q (w 0x3e443618959078a 0x1f6a811ca970a3e 0x220c10085f12062 0x91c13882b7167e) (w 0xd9c73d829f109a 0x1e3c54b902306e2 0x3e92100c51f1f22 0x3aec1e381bf1e4e)) (q (w 0x1b0c7b48da51146 0x91c1b38af502ca 0x3e448118201109a 0x2262100ca970a3e) (w 0xa7c04c89592062 0xf0c10f82130786 0x1e3c100836d17e2 0x3b02100c51f1f22))) (q (q (w 0xcca1b3c331142a 0x1e3c2be8125202e 0x8041ae83c3053e 0x3cb419942018a3e) (w 0x76433c8c888a3f 0xe5443c817e8be3 0x22661d2875a909b 0x2a5e3618b591391)) (q (w 0x2d6627a81091eb1 0xf1415b82b91abd 0x39ee0dc8bf1878e 0xe5443c8d7f0661) (w 0xf0c1e281c91b5a 0x24b649689709ed3 0x3d827c8c3dd0fc9 0xd6c7b0c3551dee)))) (q (q (q (w 0x3da47d550239f56 0x408c2bf82770402 0x1aec2858c1a9ed3 0x76c33f8a190d7a) (w 0xf0c0e482b70572 0x26247b4835f078a 0x26262bf82770402 0x306e42a81b91e49)) (q (w 0x3d861ad835f1ec1 0x16142c485411835 0x3da60dc8bf49837 0x1eda60dcc1b03b5) (w 0x22641d290238a0e 0xd6c7b08c1b1133 0x9dc100835506be 0x1afa4c4c9890afe))) (q (q (w 0x141c39c4c1b831e 0x16142c384610ea2 0xf0c14f88249ec3 0x26263e18989104b) (w 0x3f2817c3591745 0x9b4561503181ba 0x3da40ed5033978e 0x16142308f6d206b)) (q (w 0x141c3ff50378b12 0x39ec7b050398eda 0x80481b90390a8e 0xd7c1aa857f04ee) (w 0x40ee45185849cf7 0x408c3ad503d8afe 0x8ac39286b4a047 0xe2c1fc8419093a))))) (q (q (q (q (w 0x161c51f8fb11d1a 0x40e481181790752 0x228c13b8201193a 0xd7c73d903d0afe) (w 0x12767a4876c8457 0x1e02392cf490ea9 0x151c6ac455d8aba 0x3d8273dc5890b0a)) (q (w 0x39ec81c903f8a8e 0x15fc13b82011cf7 0x8ae1158824a083 0x32b42748d052081) (w 0xd6c1e182b9043e 0x15743ff422b8456 0x161481b88de8abb 0x15fc13b82011006))) (q (q (w 0x237e412835f06aa 0x1d1261fc109187d 0x2ecc82050379c7a 0xae4109821f160e) (w 0x237c0eb835b0786 0x6e465f422b8456 0x6e41e448df8572 0x2eca821c2b92083)) (q (w 0x75c109821f160e 0x3af4199504586b6 0x41267b58782a08f 0x412e2bf88030b09) (w 0x66c0d084b301f9 0x262411587c2a09b 0x4b407085768457 0x413e00f891c9313)))) (q (q (q (w 0x3042828cdad136d 0x414e19984e70052 0x3fc282ac5cd0cb1 0x17442734ff18b7e) (w 0x13542eb50578666 0x415682a832ea0b3 0x27fa82dc5412095 0x2e5c29749ff87a2)) (q (w 0x139c27083e30b96 0x27fc419505d864e 0xf0c15c81c893ff 0x14542f9505f878a) (w 0x41861af8a190d46 0x13a465681b92075 0x343c69b85f31a0a 0xd7c4db83c520c2))) (q (q (w 0x8ac4e6857f04ee 0x9c41e15061876a 0x240ed82490c2e 0xf0c13781a2a0c7) (w 0x419e15b83c2a0cb 0x15c4834d0650391 0xf3c0ed83c520ce 0xccc01484e50a5e)) (q (w 0x412a835cfcb0252 0x76c832906d9146 0x418c20f8cf50ae2 0x193c07e906b0012) (w 0x15fc13b89b705ba 0xed41159061139a 0x41b2831c4850916 0x10cc0cd506f8afe)))))) (q (q (q (q (q (w 0x41bc03782750782 0x9dc48880090202 0x32b40dc8e1aa0e3 0xcd401484e509d2) (w 0x181c8388fcb0252 0x15fc63a8ded0c1e 0xd5407e83b50456 0x41c677b81a29c37)) (q (w 0x41c42b8844313b1 0x27662bf806f0492 0x1ec13984210c2d 0x416c838507384d6) (w 0x76c4ec907320b7 0x3f48378e1b0c9e 0x122c242906306aa 0x1b1483089cd026a))) (q (q (w 0xed41158f491da6 0x32b4402902293b3 0x4041e2906f0372 0x386e1da822b20a6) (w 0xadc060807520d9 0x14bc1e9846b195a 0x13841f2895709d2 0xc9c6088c0f09ce)) (q (w 0xd544ff865503b6 0x273483089d91c36 0x3d2476981350afe 0x34124ecc3b50456) (w 0xcc467c8a450b8e 0x171c19949ff86be 0x343c50c86a3099e 0xd7c362863b13fe)))) (q (q (q (w 0x34142e284de899f 0x171434d90588b8b 0x41541958ff10ca2 0xd7c267863b20ae) (w 0x26ec7d444cf8d8a 0xf122e2c57f1146 0x32040ec8d571b66 0x1924ffc32f0b9a)) (q (w 0x9a42b8818f086e 0x6e41e190710142 0x240ed83c500de 0x27fc16e80fd20d6) (w 0x121424581350afe 0x3b4c26784730b8a 0x1b144ec82771e92 0x416a4ffc3b50456))) (q (q (w 0xcd4094800900de 0x3f463a8ded0b9a 0x30942eb4db386aa 0x1ec03783d50e52) (w 0xadc0dc896c8e53 0x15c421e83cf1cf6 0xc9c0ed872920e2 0x3f46d9864f064a)) (q (w 0x4d42bf89ff06aa 0x1714242848b0d8a 0x3d2476984cf08e6 0x276413b83b50456) (w 0x8ac4ec86c50c76 0x39ea2e2c277076a 0x41bc1e287298372 0x3b4c4ec84cf026a))))) (q (q (q (q (w 0xed411582771e92 0x1a2c25684de92db 0x417463a86550b96 0x4d42bf896d06aa) (w 0x3b4c4ec84cf0d8a 0x9dc1da822b1e92 0x2e5c4d3496d8b8a 0x25b42d789ed07a2)) (q (w 0x9dc4ec84cf0b8a 0xed41158f491da6 0x13a446f8cac899f 0x17162bf8bab20be) (w 0x25b673d904320dd 0x21922e2c35b0b8a 0xd6c0ea89c32012 0x343c5228a1893b3))) (q (q (w 0xfb480484de93ff 0x4a44ec89ff1a6e 0x27661ad83b50456 0x8644ffcd0f0d45) (w 0x2764198833320a6 0x8ac2bf905f11be 0x17162e2835b076a 0x237e15c904120bd)) (q (w 0x133c2e2835b12d9 0x133e7a481351da6 0x270a2e2c1790f71 0xf0a4b6c1d71b1a) (w 0x2d746b089cd1b2a 0x34de1738f2093b3 0x362c6c6c5cd0b5d 0xb9c198891d06be)))) (q (q (q (w 0x27643628d371b67 0xed41158277099e 0x27662bf8802899f 0x385c58a4d37826a) (w 0x386e1af833303ba 0x1edc3ff87370f01 0x3ea683381da9e43 0x3fc63fc89430fe9)) (q (w 0x41061aa8e170785 0x410e2c28ff10ab9 0x32b282accad1ed2 0x34de70c8e1b1a6e) (w 0xccc0ee90411f51 0x141c2ae50419c32 0x76c7b4904b2086 0x386c820833706aa))) (q (q (w 0x34dc26781351c32 0x1ee411987f28abb 0x1b1c22f886a9a6f 0x155621687f90aaa) (w 0x234141804d0359 0x1ed419b89429c37 0x7740ba83330f72 0x15540468e1b035a)) (q (w 0x16242c28103020a 0x2dca70dc7f71886 0x386470d4b7383ae 0x75c6908b7313ce) (w 0x386e2ae835b099e 0x40460c8a2909c1 0x34143a88087035e 0x34840f882191a72)))))))) (q (q (q (q (q (q (q (w 0xd6c5b981d704ee 0x141c1ad88df09d2 0x8ac2bf855d1c36 0x237e2678135076a) (w 0x2c5269cc2d91b0d 0x171c5d94d879b5a 0x27341af86c51a72 0x32b46c38cf91c37)) (q (w 0x41061da822b04ee 0xf0a70dce1b0665 0x21d40ed50439b5a 0x410c6565059a086) (w 0x76a82ec33120b7 0x417419b835520aa 0x133c46f90411c32 0x41567f887f6a083))) (q (q (w 0x26da6c3cd8719f1 0x26da823c35f208e 0x415282dc27720b6 0x133c823905b066e) (w 0x386413b904111be 0xf442068b2c899f 0x26dc16c8bb30be6 0x4142aa4b2d86be)) (q (w 0x310c2c485850206 0x7c417280090086 0xd6c70c83330662 0x1c02267c8df099e) (w 0x115c22a8427009e 0x4140d684e507ae 0x310c04c81010206 0x341c28284ff09d2)))) (q (q (q (w 0x386a2aac1350afe 0x41141e14e1b9c32 0x15742aa835b2083 0xed411588df099e) (w 0x15560c78fbc899f 0x16fc1998a450ca1 0x19c46f888710b8e 0x14bc1e78c2e8abb)) (q (w 0x139482b8ac51a1e 0xccc2e885cd0f9e 0x15fc2ae8e190662 0xed411589cd0d8a) (w 0x172c562852e8abb 0x237e27084e70802 0x76c6568f691edd 0x4d42ae835506b6))) (q (q (w 0x32222aec4cf1e92 0x3cb40ed4bad975a 0x3b4c8298d0f16de 0x1b147a482770c76) (w 0x157426783b50456 0x386419882dd0666 0x139c200852e985f 0x3da47fd4ed389c2)) (q (w 0x14bc1e781db0c52 0xc0148cad180e 0x18ec2bf83351222 0x9dc1da822b0d8a) (w 0x76c6878b6e9ff7 0x386409a84851ff6 0x9dc31d835b06aa 0x133c1da822b0d8a))))) (q (q (q (q (w 0x1574617835f0f9e 0x24ac2974ffb9e92 0x139c0ed84010c52 0x18ec3e78ffb09c2) (w 0x3d2409a857f04ee 0x133c1da822b0d8a 0xd7c1aa8e190aba 0x26da2aecc2f06b6)) (q (w 0x2262495c32f1e5a 0x2262617c4e910e2 0x15746178f2d86be 0x3b622aec4cf026a) (w 0x30be68286a50b8e 0x1b1482b85c713fd 0x3d241da822b0f9e 0x27fe70c83330662))) (q (q (w 0x76431884a50d81 0x343c1788c2d091e 0x76469346c181d6 0x39c83483c4985b) (w 0x30b417881db1f52 0xf4c25684af0956 0x2dcc4e684e11da6 0x2eb46ab4c2d8662)) (q (w 0x30b40758d0f05e2 0x4d42bf833113fe 0x27343e78e190aba 0x3d241da822b099e) (w 0x233c4c586bc93ff 0x15fc36083351072 0x233c65946c1939a 0xd7c36084e11da6)))) (q (q (q (w 0x15fc3e789ff06aa 0x133c2ae8f49026a 0x1b0670c83b50456 0x27fe2748c2f0d89) (w 0x27fc811900f0fe1 0x3cb428389cd026a 0xed411586c1026a 0xbc2360c55d099e)) (q (w 0x414c514898b11aa 0xed41158e190662 0x31bc51649ff84ee 0xd541af835b03b6) (w 0xed411587cf13fe 0x141784c2d84ee 0x348410c8203136e 0xd7c68286a50cfe))) (q (q (w 0x9dc61684e913b2 0x15742678f49026a 0x35f4343455d8d82 0x262c35f46c1919e) (w 0xed411586c51bca 0x2074173839500be 0x28a41ad8fb493b3 0x183c765893d03b6)) (q (w 0xe5402f863b16ba 0x22616c81d05ce 0x13a46838b87164a 0x30b46f289d913e2) (w 0x1b1409a857f04ee 0xe5402f83b50456 0x224ecc81d05ce 0x155635f83c70aaa)))))) (q (q (q (q (q (w 0x276626789d90ab9 0x34e465682b920b1 0x9dc1da822b139a 0x1af2617c35f162a) (w 0x1f3c637c6c11b6a 0xe4c1cb83270dfe 0x31c41e1862d04da 0x34e46178dcb1732)) (q (w 0x9dc1da822b139a 0x9c460d8396985f 0x361c6cc81c904d2 0x2eac68285c719f2) (w 0x138260dcb151702 0xe4c1cb83270dfe 0x31c468383c304da 0x13a460d8dcb1732))) (q (q (w 0x27343628d39185e 0xed4115857f04ee 0xcc46d68cac9837 0x36b44939058985f) (w 0x1f3c65681290572 0x9dc1af8b15185e 0x32b415c9050924f 0x35446b082770786)) (q (w 0x8ac13b86c50c76 0x249e60d8927076a 0x724597818f15e9 0x87c4db8dad1b32) (w 0xd7c58a8b811a0a 0xccc1098d98985f 0x3584659c3c30662 0x18ec6178d511c32)))) (q (q (q (w 0x306c49384e90d8a 0xed4115857f04ee 0x133c2ae8f49026a 0x3a42aa44cf93b2) (w 0x24f41ca826904da 0x15561738e2f103a 0x1fb462c88a90ef9 0x22a63fc855d8f66)) (q (w 0x249e01384d5125d 0x24fa497c2710579 0x133c3b3493f823a 0x306e4f38d2093b3) (w 0xccc01480eb1831 0x4946c484e509c2 0x30be4ac89d89833 0x30be617857f1941))) (q (q (w 0x1cda693c0290405 0x1db45bf87550f0e 0x40ac61784cf0eb6 0x358c6904787985e) (w 0x366c61a4b7f936e 0x1d9a617c7f50fda 0x133c3c38d6386ba 0x133c55387668f0f)) (q (w 0x35f47cf87549afb 0x30726c3c4cf0eb6 0x362482b84851a1e 0x1b141ae857f024a) (w 0xb140ee8eae9a1f 0x40419883332026 0x343c0b48de59886 0xd746be8277139a))))) (q (q (q (q (w 0x1e1c1da822b1b0e 0x35f4794892c82d3 0x80a496cd8706ba 0xf240ac82b9005a) (w 0x121444b8ca1037e 0x4946c4833320a6 0x24b41ae857f04ee 0x361c6be83b50456)) (q (w 0x35f46f2416982d2 0x8ac4e68d8706ba 0x13a44ff4ca1876a 0x32843d949ff9832) (w 0x361c1ae89fe9833 0x1e1c13b81691832 0x5a649683b50456 0x273443a8d3903b5))) (q (q (w 0x1e1e58381f305ce 0x5a413b835d1c35 0x1e1c3fb83b50456 0x8ac0b489d906ba) (w 0x3e4a3c3c277076a 0x8641e481451a0a 0x2c1c5b48d950662 0x25643c3827705ce)) (q (w 0x24b60b489d906ba 0xd7413b90411659 0x276449687f702d2 0x21c7d047878f0e) (w 0x20e48158e72925b 0x13a4279902d0666 0x27641ae8959207a 0x20e61da822b0f0e)))) (q (q (q (w 0x27fe0f9821f0ba9 0x2cb60ed8ef715e9 0x6b4043c0870e99 0x9a41cb816516d3) (w 0xb640ed83c32086 0x27641ae8277136e 0x147a41cc83902d2 0x256481e84f3205a)) (q (w 0x20e43c389d906ba 0x1e1e27987ce8a3f 0x9440044839a07a 0x24bc7928a009833) (w 0x280628f83c304ee 0x1824650c433072d 0x5146828c711b96 0xf143628cb30202))) (q (q (w 0x2c1c10f81d503ae 0xed411589d90426 0x147c0b483c31402 0x36b47e28392828b) (w 0x5a41e1829f028a 0x1f3a0a2c4cf1ac6 0xfa0b4c76709ea 0x1eda267c1611faa)) (q (w 0x102c02044f59bea 0x360228fc0bd0186 0x9cc7094609844a 0x280631a8bc693b3) (w 0x3eda475c31311d5 0x18d48194bc782fa 0x358e15c90189a1f 0x3d3236cc6390db1))))))) (q (q (q (q (q (q (w 0x17a454b4d7d8d86 0x274631a89d0952f 0x22226c0c0e31b09 0x22c46ef488986da) (w 0x2c7631c8b1c9b0f 0x3d8a669c6c319a5 0x2f1c7ca4dad83b2 0x37962b186bc9bbf)) (q (w 0x2a3a67bc3ff19ed 0x6cc7344a8f8946 0x2ece1af8bb29beb 0x2d0a6f2c6771bc9) (w 0xd546cf4407880e 0x1fdc61787e49687 0x1f3c6cd89049b3f 0x76a709c7670fee))) (q (q (w 0x9dc31d4e1b84da 0x39ce30385ae9cd3 0x342a757c26904a9 0xd541e24d0b8572) (w 0x3bde6f68cb29db3 0x1d32794c1450fb5 0x70c3e78767187e 0x2e6261fcf29038a)) (q (w 0x3cb6638839704da 0x3842aa8d8d0669 0xe5402f825502fe 0x14b26c6c2e7103a) (w 0x11b4296c59f140a 0x10845a049219242 0x3d3667e87aa940b 0xe5c600817d0011)))) (q (q (q (w 0x36be1728dae9ec7 0x1da27c9c93b0ed9 0x3a6c2cd4f959276 0xcdc7094e9b8aca) (w 0x3e8661f83c51f3f 0x3e827d4c1091b6d 0x1ee2427cc3f109e 0xf127d0c76d1352)) (q (w 0x257c2cf4fb7987e 0x75c10f8bb29fab 0x30fc5c0884e9767 0x18a470d8ef4909f) (w 0x1af27fdcc711b96 0x2eb2807c59b119e 0x76c6a885630d0e 0xf1c0a287db201e))) (q (q (w 0x30fc76c8fb706b6 0x213e61f8b81109e 0x3582492cc3f1249 0x1fb27dbc81d04d2) (w 0x403e3d9874d1bde 0x199c54c845d10a1 0x1a6434b85e10cd2 0x1d343f284fb0116)) (q (w 0x1fdc3fc87cf0ece 0x403c4e6892107e2 0xa7c6af8259056e 0xcdc1ae8fb70fb6) (w 0x249461f83c7078a 0x1d9222ec145109e 0xf1a490c7cd09f6 0x357e76c881d1ffa))))) (q (q (q (q (w 0x1eac3db89050eb5 0xf1c5d6865b066e 0xd7442789251abe 0x213e61f845d078a) (w 0x38043f889210d2d 0xf141ae8337109e 0xf1c5d6865b053e 0x1d9a427c45d187e)) (q (w 0x196c3e787f7120a 0x406413b82bd16de 0xf141e3833706ba 0x11744278c3f1db2) (w 0xac43c7445d924a 0xd6c22e83c3109f 0x1b1431c878e9243 0x1f745ad87d6924b))) (q (q (w 0x18dc43e4c3f8f96 0xb94004487d83d6 0xcbc68b83309c03 0x33666cc8cd91b8e) (w 0x341c68bccad0fb5 0x1f6a807c2b51f6f 0xf0c80789591072 0x20e63fb845d0f1e)) (q (w 0xd7468383371fe1 0x35ba41cc8390fee 0x3bd27f8c1f90c72 0x43794ef5849a) (w 0xab41e08cd88003 0x1bcc7cf83c28de7 0x20e40e1878f1242 0x316449d46f388ba)))) (q (q (q (w 0x1bcc490c7cf0ece 0x1bce41c81c3037a 0xac441cced903b5 0x18dc3094cd9855a) (w 0x403e22e878e9f3f 0x1bcc22e8cd90f1d 0x2c1a379c6f3078e 0x22c46c58c811686)) (q (w 0x336636282e70f1e 0xcbc809c28d0d89 0x1e3c1e0886905ba 0x161280cc45d0de6) (w 0x19a433382591c82 0x1fe43f281db0fb6 0x1fdc68386990d2e 0x40ae0de89209c83))) (q (q (w 0xcdc1ae835b1c82 0x117466c83c31aae 0x1e3c69e86f32032 0x21740ed46f388ba) (w 0xf141aa835b19b3 0x117480cc78f1c83 0x24b43a646f38de6 0x1e3c0a287db038a)) (q (w 0xf52819c29f0782 0x167c2cd856515ee 0xd6c596503d923e 0x1e3c516882506aa) (w 0x2cb6044874e904b 0x40414284330721 0x21a416c8331065e 0x410e41290418786)))))) (q (q (q (q (q (w 0x410c19b880120a9 0xc9c5fe809e9003 0x8fc1cb839300b2 0xf1c6cb8801038a) (w 0x415427486f310d2 0xd541ad81db047e 0x1fdc4129043066e 0xa4444e8c809003)) (q (w 0x362c36282e7160e 0x209464a85af1002 0xf0c81983c49003 0x2ff6400835d104b) (w 0xb645fe8d1d1ca1 0xd746c481250666 0x367a400c6f31002 0x25ec3a64bfd858a))) (q (q (w 0x2ff419881012067 0x20961e18825056a 0x1aba5fec1bd2079 0x28943be861d0abe) (w 0x1a5428082cb17fa 0x1d9c6cf87b31006 0x1fd43fc8d9b0fda 0x13a40ed82590fca)) (q (w 0xcdc40086f320aa 0x20941ad835d06aa 0x283c19845018fee 0x2e822afc86905ba) (w 0x157c3d948258466 0xf140de877c8abf 0x51441287db0752 0x1fe414f855f0f1e)))) (q (q (q (w 0x20041e187b30fda 0x2243a945018a02 0x17ec1c5455fa052 0x17ee1d4855302de) (w 0x32b2412c7ed0ff2 0x2e860de87db1006 0xa7c1568def0f1d 0x3da43a68ba1078e)) (q (w 0x1ecc0ed88250efa 0xd541ae835b0fda 0x2f2a280c8010a02 0x3ca43c7482582de) (w 0x31644b4874c9743 0x31640d64bfd838a 0x40f612182989e53 0x5bc52882c50e6d))) (q (q (w 0x410e1d485530e6f 0x1a5a76bc1d71dad 0x6f43ed50459006 0x414640c878ea08f) (w 0x14064008501192a 0x1d34400cf7f12d1 0x1e3c0a287db038a 0xd6c4ff8b1ca0af)) (q (w 0x16cc82b8ff10c72 0x2dca4ffc501139a 0x31645b44b7386b6 0x76c7178008a0af) (w 0x25b469c8129024e 0x1b1417386391b66 0x27342ae496d939a 0x14044ff896d0f1e))))) (q (q (q (q (w 0x140469e87f90de6 0x11b24ffc3c50abb 0x40448f859f106e 0x1f6c82a8c4309d2) (w 0x27fc3c78145066e 0x157476f86f30aba 0x15764ff835b06aa 0x119c66588f71231)) (q (w 0x27fe1aa8ede9233 0x27344b688a90f1d 0x34f428086f30aba 0x6f45d0455d8a02) (w 0x123c53780089153 0x41340be87db1d36 0xaf413782691b5e 0xf1c1ad8355154e))) (q (q (w 0x22a41e2878f028a 0xf141aa835b206a 0x1404379896d1152 0x411c2ae46f38aba) (w 0xf52454c78f028a 0xa7c6f7496d95aa 0x1ecc3f6874d078e 0x29be28089cd0f1e)) (q (w 0x29bc6858f691071 0x34f42ae86f31152 0x13a454e45018a02 0x199633282d28abb) (w 0x3b5a379c93113d9 0x1bfc63748a986b6 0x18b470d8393064e 0x31c46e581d50786)))) (q (q (q (w 0x29be69c8f2d1732 0x35441e08ff71965 0x2a76280900f14de 0x2a741e18d571bd9) (w 0x14048078a6f1aa2 0xf141ad8ffa953b 0x140454e83c71db2 0x2a7461686c4953b)) (q (w 0xa2444e4aa78a02 0x3c7c196489d9b96 0x372c1ca83c11686 0x2a9c15882ad1b32) (w 0x32b461f432d8a02 0x37ac6838009013a 0x6f40bf4ad580b2 0x37ac6cb805915aa))) (q (q (w 0x31c40ed8f2d1c36 0xf0c6ab835d06b6 0xcb65538501065a 0x354477a82b110f9) (w 0xc9c37f8c0e95ab 0x3cb470d83931b2e 0xf0c6ab835b18e2 0x1bfe56a86c5113a)) (q (w 0xcb41e38ed91b95 0x14045538ad50dfe 0x8fc4e181da865b 0x20742d78ac90522) (w 0xcb464a86c505ce 0xf12196c501154e 0x29ac4db46ff9bda 0x270e41487b2913b)))))))))) (q (q (q (q (q (q (w 0xa5a535c32d20a1 0xad41e14aa799be 0x1b4a564ca6b1f6e 0x45408785570106) (w 0x5ac4b58f2b035a 0x1edc3c0875109e2 0x345c3ed87870fa6 0xcb456481bf036a)) (q (w 0x6f40e189208aaf 0x155e19685570f0f 0x19842c4846310a1 0x1d342ef85e1046a) (w 0x1a643f287f50fb6 0x6e43fb8d071d16 0x40ac0ed82591242 0xcdc1aa835d06b6))) (q (q (w 0x1f6a11ac32d0aae 0x118e3fb87cf09e6 0x3c940dc81bf1241 0x76a2abc7db0b12) (w 0x2b2668e89219b42 0x3b2c2ab8d0706ba 0x8d464a87870b5e 0x8d6280832d14d6)) (q (w 0x76a2abc2b10791 0x39023c3c85d1a1a 0x368211aca6b046a 0x6e440f4ad586b6) (w 0x1f6c2c285891e4a 0x25ea5a1ca6b1c82 0x23ec2de4c0f8202 0x139423983d70c8e)))) (q (q (q (w 0x34740ed45bd89c2 0x30fe044875091f7 0x33ec0ed8ecb0fe9 0xccc1eb81dd03d6) (w 0x4941ae84e51a3a 0x16bc3f287ed1006 0x8d464a8b4309d2 0x2ff211ac50114d6)) (q (w 0x3b6466c4b43837a 0x1e1a5fec8a91686 0x8d45fe8ecb1686 0x14045358c950b5e) (w 0x19242734235865a 0x403c2aa85cb1272 0xe5402f82551916 0x1b1454e82e7103a))) (q (q (w 0xcb62808235139a 0x15563c781451f4d 0xd6c6af432d865a 0x3b641e383c51b96) (w 0x1e447d487568f0f 0x29bc22e87890f26 0x8d44e686c51b1a 0xcb40e181bd0a02)) (q (w 0xcb40de8fac88bb 0x1e1c828432d88ba 0x140411a89cd065a 0x373a11ac2351a7a) (w 0x8fc0ed432d85ca 0x16f62d285bc88bb 0x39723abc2e91b9d 0x200c82a47898136))))) (q (q (q (q (w 0x19542568ed28f23 0x122c5c382e9024e 0xa64135851e895b 0x30403481ca8f27) (w 0xd4c3b34a6b818a 0x415454ec7c314df 0x2d0e2bf8d07046a 0x3204583829112cd)) (q (w 0xb9c4588c9b1b16 0x16bc5a48c8097fb 0x24724c1c2e71306 0x2624637c2e7121e) (w 0x26265a186c517fa 0x1ecc3b383a313dd 0x26245a1c7c30ff2 0x2a743c84989846a))) (q (q (w 0x49c4884a9d8afe 0x8d454e4c9b85ca 0x242198982953b 0x2ff425689110202) (w 0x15fc54e86c505ce 0x8d45a149899312 0x24345a249899312 0x1fe2486c11d113e)) (q (w 0x2bfc4884a9d93e6 0x1fd4231812509c2 0x13a44c4857f1b36 0x11cc53a4aff953a) (w 0x325409284e10fda 0x1f946cd87f508c6 0x15fc54e84e915fe 0x5f481d4a759312)))) (q (q (q (w 0x13cc00489830afe 0x2ff4637890d205a 0x24364c48a750d8a 0x29d619a80eb1631) (w 0x214257fcc950fd9 0x20c4131842b03c2 0x1a4433486b50b76 0x1e3c4a28e8d0d1e)) (q (w 0xe8c3f2850309fa 0x16da0f0c5470f66 0x3a3434786b50bf2 0x78464a87ed128a) (w 0x1f943d983a30a8e 0x11cc1eb87c30ff2 0x1f3c09284e109ca 0x243454e84e909e6))) (q (q (w 0x2d120f0c2351312 0x20722fcc2e5121e 0x914777468f8496 0x3b341cb4831872e) (w 0x243e16c8b98921b 0xe5c1ca8251048a 0x2d0e70083949313 0x7847fb8c6f1311)) (q (w 0x4044bc41e19686 0x5f43be8d4b18de 0x31bc6a549898f1e 0x262400480e102f6) (w 0x1da20f0c78f03c2 0x20143d7498986a6 0x3c40d9815897fb 0x13cc27087ce995b)))))) (q (q (q (q (w 0x7848284cdf89d2 0x16142398cde83c3 0x352e3be881f1d32 0xe526afc4850ca9) (w 0xd4c34b4d8d85ca 0x36be0d9819a9b43 0x16126d9ca090f81 0x2c0a6e7c57f08c6)) (q (w 0x283c3d94def8102 0x352e6a587b29c5f 0x4408786d31309 0x1a641cf8a24930b) (w 0x27be1a989ef17b6 0x11941de8351077d 0xacc0ed40ab8156 0x3eec06180f906a3))) (q (q (w 0x1d3403481b3033a 0x11644f787670156 0x16142c485410a86 0x17f42db44658102) (w 0xe7c1ce823b144a 0x33c1eb8389071a 0x1bb436984e50a7e 0x337c382870708e6)) (q (w 0x13a427e850308c6 0x446a584650bfb 0x20140bc88291f62 0x1ecc02182770afe) (w 0x38bc11a87c3177a 0x67a232c7e5177a 0x1d9c3a680f10366 0x20a42a189ef0156)))) (q (q (q (w 0x16242168541103e 0x444a4442d8b0a 0x20140bc88290a7e 0x200c7608cdf08e6) (w 0x15fc21684fd0a06 0x2406482350f86 0x7842328b430f66 0x13a42de442d8fca)) (q (w 0x6ac2c287ed0202 0x16c43fa8dcf1b92 0x7840be868f103e 0x17c03081650fca) (w 0x35cc0ed4465885a 0x2fc0618039055e 0x2ac3b3874d0366 0x15042a1845913de))) (q (w 0x442fe85850b12 0x6ac7d881011052 0x8d43e182770afe 0x5940c087b30086) (w 0x784232805900a6 0x55c42d0fca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(45,8707673947492133757067),(67,9664061455),(80,11678122127),(81,117659959230615),(85,614087780911355061411412648033),(109,990879889489027212),(123,8117409665079062012051),(141,25993897478173524536410118),(151,134156727574675),(152,9298253517067185127626),(162,106115153797167),(179,224852074258438),(180,117657945514073),(192,12483526811),(193,98410317701146),(212,1745010705),(233,222104838832168),(242,4611951761045328355370),(256,123160269013145),(277,1004403328727646255),(278,32340684347767820887670790),(282,136354341593271),(307,563016478707163165),(317,130845172359183),(325,100067437764751),(341,1918682085339255078928),(351,105564995960976),(352,8634112159971199967296),(363,282275719203508000156018958354),(369,1099011913835520147),(382,68725651284021),(406,968376736571383955),(424,810745251451207825),(435,828762948696744074),(444,1116998273120780440),(446,1116994424628682904),(466,483375),(467,213858702778378),(486,34457559077345613054541842),(507,13282196221657587449894),(509,463924643125338182),(515,1135044011537080521),(526,7181320203),(534,614087780911355069657749856353),(537,1269782),(540,1071985919098724522),(558,842272098110234792),(561,136354475982937),(567,15034097808),(568,544999333096513592),(571,284752506234715910802440798214),(579,8191327264458348347539),(588,112434676557185976996626482),(590,1134990677303287855),(598,614091709994231467421266542739),(606,53332488675354),(615,4381495706021814894946548746158214),(634,9150593969141251276858),(640,1135043460438958263),(655,435805674616520401644369838214),(659,1121523314298642585),(660,1117015867454570701),(661,8597191663976556691608),(662,614086269754220192650973413528),(682,1008912431886819502),(683,869295894897696928),(684,1837537373954220104),(685,100066027552782),(686,999917324843294803),(687,138550948528252),(694,139103053611165),(698,138553499295900),(699,133603213631642),(732,8523238035800989048982),(738,138550948364315),(754,2029367053930761338907),(760,139104530284725),(764,69520134534379144305860742),(765,68726657867805),(772,128103306305670),(785,4021867631414115401768),(786,1639378441399263276),(799,4612203982967640916019),(818,757657087291571744494617780242),(821,36272091640011414164799540),(822,112434676561689027270869044),(823,134704335314994),(834,1117027414004564148),(864,74962440810696296556298390),(867,213856219643910),(868,563016481592983602),(869,1139531659721982002),(870,213308745809960),(871,34456525915544702910005266),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,2269453),(876,1044962122311065775),(877,152283568488454),(878,101717107900569),(879,112434676557185976996888658),(880,8302034751044568981649),(881,220455571390504),(882,218258695880776),(883,3285347),(884,1004405532986228875),(887,1139547611365736648),(888,3186995),(889,9298276039463033086162),(891,3350835),(893,8966176068551893524630),(895,869295345477451936),(896,3099395317538511470598),(897,3285357),(898,222656742391880),(899,224306009833544),(900,69521536662591675915976904),(904,130307833077937),(905,8929296118144344219787),(908,563016480384884796),(909,3874275662226906251304),(912,224851335962634),(913,47834259341382),(914,702645110592364572),(916,76171477090065447249969249),(921,58830785011792),(922,134698295296056),(923,8965680620357825290269),(939,1094492919300546707),(962,819750799357165583),(963,76473708729634283465400480),(964,8781708621766947119243),(968,9298276038913142489144),(969,39548103012022795903290971965470392454),(972,117659959230487),(1011,1089997560506671187),(1024,1277969),(1025,136354475475033),(1026,483350),(1027,12550815771),(1028,123157785346075),(1029,1094503917638443206),(1030,119311441690777),(1031,824256599686439062),(1032,100617260703894),(1033,100615380738099),(1034,9150657044280013029574),(1035,1058448728514674830),(1036,1523759),(1037,828762948495417479),(1038,133603213631658),(1039,10469777501),(1040,85766269542459),(1041,828762948696744083),(1042,58830046584861),(1043,8191322754810400415879),(1044,483342),(1045,481917598943272974),(1046,1094477525801844870),(1047,544971292731129894),(1048,842273746907775115),(1049,1135043461982617785),(1050,109962371203209),(1051,999917328803635350),(1052,869295344940548256),(1053,12550815758),(1054,3691192334),(1055,837771247731761298),(1056,139104596893867),(1057,68723839295544),(1058,725165861937872960),(1059,1121523864993988761),(1060,1121523865665077401),(1061,1139547611231568050),(1062,102816283852946),(1063,106114751733806),(1064,3099395317540793450536),(1065,139103322218696),(1066,1139531664957218976),(1067,106115288629401),(1068,8781690611216795689130),(1069,8781442908839042203787),(1070,106114617548960),(1071,1040432131183337622),(1072,9150593984536427307062),(1073,1121530462063755417),(1074,9187573042176412975271),(1075,9150593972441799458873),(1076,106114953126063),(1077,213310893555784),(1078,869296444989079705),(1079,71937986182620551390273670),(1080,1139547611231617208),(1081,15973753047),(1082,869297544769192109),(1083,102816283844747),(1084,12550815883),(1085,842269349062525062),(1086,8670811988390934077609),(1087,1062978718233223343),(1088,1139547611231699122),(1089,1094504467595583658),(1090,8781690611216795689102),(1091,1139547611231748312),(1092,123708011520153),(1093,123708011634841),(1094,1040432130981970062),(1095,1134992872366907451),(1096,68723839205405),(1097,1089976668779077696),(1098,121508115734677),(1099,116560246309013),(1100,9150422813660022513711),(1101,8781492448984833335435),(1102,8486331036855090684078),(1103,842274297670213779),(1104,837771247530205330),(1105,138553498763357),(1106,138554371612844),(1107,481918149437284378),(1108,8929093428670369226921),(1109,35737886384145),(1110,6494024117452704669832),(1111,102816753819802),(1112,16040878255),(1113,1918659564040838266886),(1114,544999333096259609),(1115,455616342022563348727372857480),(1116,71939720181062681064751242),(1117,1116998270905163831),(1118,9150639005139001606187),(1119,463901001343385614),(1120,544999333096251417),(1121,1035881796203896879),(1122,563013732344274973),(1123,1071985919098314891),(1124,1071985919098216587),(1125,66524816007216),(1126,1139540460647669941),(1127,1117027414004408500),(1128,30790016974873),(1129,66524144877593),(1130,139102986346675),(1131,1071952929991499918),(1132,517946946456313882),(1133,8781438401940410212494),(1134,463901551636135983),(1135,344406966321076396266860669537587553304726),(1136,9187451427388851503174),(1137,1139547609688015048),(1138,79169199677487),(1139,95667175825457),(1140,102816282927131),(1141,83568722632727),(1142,7084252354570109820987),(1143,999917328870465671),(1144,121510599164104),(1145,864790646137094288),(1146,134704738697416),(1147,123709622509772),(1148,136904298930380),(1149,869295895233290408),(1150,1116998273120706712),(1151,8781713134162331394112),(1152,121510196502728),(1153,9298280542513307254996),(1154,544999332425170969),(1155,7084382990303103352984),(1156,1121530463070650568),(1157,1121515066820534441),(1158,842257795935232038),(1159,626472622208496602912635904172),(1160,8486326530506415587462),(1161,869294245563072656),(1162,17833685210871661313736710),(1163,6383294111765882896523),(1164,68010268676080447706546321),(1165,9150454355355659141272),(1166,1094477526070509718),(1167,1013431976446238880),(1168,869295895233290412),(1169,1094477526070542490),(1170,15503966254),(1171,14564253847),(1172,1013431976714641568),(1173,8486371569801828384942),(1174,828762939971723281),(1175,1067450430144184464),(1176,133605831188693),(1177,1121530462063894697),(1178,136905573990569),(1179,8154384215269987958920),(1180,118209782145162),(1181,5838684185),(1182,1094498968359362743),(1183,828762948898070675),(1184,562985691509047322),(1185,563016481593032760),(1186,68725986967626),(1187,63228093325338),(1188,378343605217148934),(1189,1071983718934585510),(1190,1099011915513651410),(1191,9187491980683735875734),(1192,68723839270941),(1193,126455515504777),(1194,1013431976446304413),(1195,109412682498185),(1196,106115221397657),(1197,6174621755),(1198,3210107309380807507974),(1199,123709622419609),(1200,7181402141),(1201,7181451306),(1202,8523206506205483950226),(1203,134702725243050),(1204,213009),(1205,3959660566),(1206,69823657410009293121011916),(1207,68725986902042),(1208,385050),(1209,1099011914909311159),(1210,98410049232918),(1211,133604757151925),(1212,237590),(1213,180241),(1214,101708516966422),(1215,48384350666807),(1216,5838921754),(1217,623996742166801316111747072139),(1218,29319661237467734633209866),(1219,66526963793945),(1220,8928908745346887721017),(1221,14831853656),(1222,1035925232752582790),(1223,56630755123222),(1224,68725987016733),(1225,71939757254709658328088714),(1226,69521204589670402100478086),(1227,1040432130579177622),(1228,100616656593031),(1229,1067482319538315442),(1230,1071953480082833430),(1231,8781717661405217898669),(1232,8966176068551625236614),(1233,8302034751047790174353),(1234,5838921742),(1235,8486502191785355919560),(1236,5838954521),(1237,999917878962176135),(1238,109413756493959),(1239,1121523865061089449),(1240,9187577553475373555912),(1241,1121520017039089872),(1242,623996742240588306150480822446),(1243,8486331036855090659496),(1244,3959832618),(1245,6174687291),(1246,56630755123282),(1247,1067476821644869837),(1248,824256049930616982),(1249,1523726),(1250,950360688727310483),(1251,71939609680746622754275463),(1252,9187550532427432263849),(1253,1121529913046130869),(1254,15772475614),(1255,47832514355250),(1256,8966176093294126874824),(1257,8781695141208057888968),(1258,4027015210),(1259,1121502422369616022),(1260,16913375373),(1261,9187514500331140169928),(1262,75264598406563314047271062),(1263,972895731106103367),(1264,8389402704),(1265,14563418204),(1266,128108541313191),(1267,76171514204267911373553831),(1268,5756032705081943482384),(1269,1121529911972389045),(1270,9298276039463033012434),(1272,139104933011692),(1273,8389402712),(1274,5369315345),(1275,6510166033),(1276,1013432526269063352),(1277,5369282577),(1278,1071986469458690252),(1279,7121276478999540007057),(1280,1094503917571096746),(1281,50583038287901),(1282,8929287110393790283914),(1283,128106058088617),(1284,7181320218),(1285,128101225758808),(1286,63228093325341),(1287,1237051),(1288,237585),(1289,999917878961111057),(1290,101167352135815),(1291,9187577560622870315190),(1292,1121530462130938039),(1293,7181320251),(1294,35738087784477),(1295,7181402194),(1296,7181402171),(1297,1099011914909532372),(1298,36573880323514957748928556),(1299,1053945129088696492),(1300,1035943925054292115),(1301,842270997323333770),(1302,128658297307310),(1303,102816283328594),(1304,34456525915544701164929030),(1305,5838675985),(1306,5838921757),(1307,133605831123122),(1308,8523418201229513908434),(1309,224855966466058),(1310,1842040971433844776),(1311,50582501416989),(1312,3210111812980367835146),(1313,8389484573),(1314,14564352151),(1315,76171477315273469722001586),(1316,1040432681274515591),(1317,195164521971718),(1318,1013431975707648145),(1319,12953321529),(1320,8965919329282165276698),(1321,48384350715926),(1322,7181303825),(1323,139104933011676),(1324,41210997066852412905024768521708699798),(1325,544999332492271641),(1326,139102986576077),(1327,139104060448973),(1328,5838708761),(1329,8597223194669492920498),(1330,10133651470),(1331,5838921745),(1332,95667175825468),(1333,4543774792309250173201555955736712),(1334,8966117537150907105427),(1335,83571004416057),(1336,8302025743848535761049),(1337,48384350715929),(1338,8929174493463661822102),(1339,517964539514535942),(1340,3691200537),(1341,136902151184556),(1342,98414076256338),(1343,842236909710966871),(1344,563013731270271005),(1345,9298230999068712870090),(1346,1094504467595583709),(1347,8781442908838840983698),(1348,237582),(1349,37783211985014405999501384),(1350,3911169165215450349574),(1351,1013431976244961424),(1352,116004383023126),(1353,65288746488181016082055303),(1354,1269777),(1355,9187519004481060266153),(1356,56630687957006),(1357,5838675982),(1358,16912228440),(1359,9187451394952519974969),(1360,8389279773),(1361,842257796472168470),(1362,12549775387),(1363,71939720181063231424790694),(1364,66498742309027761852973196),(1365,110016824859400576166346795),(1366,14160846940),(1367,14160724042),(1368,4575283464424284061736),(1369,614090199095229384965435842760),(1370,999917878962077779),(1371,8929224049554385174726),(1372,9187451429043555442842),(1373,9187550532427432255689),(1374,76171477315286115515269330),(1375,48384350699527),(1376,1121529913046163637),(1377,1094504467595583690),(1378,1139544311555875029),(1379,1139531660124684344),(1380,106115221586095),(1381,6241755206),(1382,106114684526737),(1383,222108463186019),(1384,5436432410),(1385,1237018),(1386,106115154436265),(1387,13623754766),(1388,1071983720075436198),(1389,9335146996966924705946),(1390,3099395317538511511558),(1391,8781713157805590683851),(1392,9150679564477508681926),(1393,9335147005764091469994),(1394,8523395679932774531207),(1395,968390481809039495),(1396,102815746990219),(1397,129205166907531),(1398,63229099958331),(1399,68723839295536),(1400,4612231007314788229180),(1401,121508585685074),(1402,129205167038618),(1403,1089993170044461257),(1404,8929264585249633525961),(1405,999917878961209370),(1406,94012271190042),(1407,14899601514),(1408,13060817284972170494034),(1409,1237006),(1410,999917878962176014),(1411,1094477526137757862),(1412,534854176828936409132123234440),(1413,9335043359741414219801),(1414,68725986951197),(1415,12415672380),(1416,32038452888361113923944458),(1417,8191327264457543041159),(1418,136902151168176),(1419,71939646596776408078729384),(1420,8929061901822569136274),(1421,9187519002281500024982),(1422,1040432681274704047),(1423,12415672368),(1424,136903762043084),(1425,14563418192),(1426,8523395679932774801543),(1427,8781695141208057913558),(1428,1121502421899804825),(1429,68725986951245),(1430,133050571571215),(1431,139103993299117),(1432,1121523865061171353),(1433,139102986543277),(1434,4706091024657837519533771406647470),(1435,76473745605103084304244904),(1436,5050894465311299362994449282572462),(1437,139104932823221),(1438,139103993299149),(1439,1089973926376145066),(1440,1090000867967975594),(1441,842273745968119942),(1442,842273746773524627),(1443,1121529912375042229),(1444,102816619602074),(1445,1139539913442230472),(1446,1121523315305275561),(1447,1121520016703463627),(1448,76171514204267913521299656),(1449,8929237560353267286214),(1450,1139547609687752872),(1451,119311374540951),(1452,6510272537),(1453,63228831531095),(1454,1094503914618151085),(1455,824256598410534972),(1456,999917328870719511),(1457,1121529911972421813),(1458,68727597441077),(1459,53199119357155448965939336),(1460,9664061466),(1461,9187573052624927908041),(1462,9335174031210347692209),(1463,139104597401773),(1464,1121530462131069129),(1465,8929264569304701395113),(1466,563016481593065532),(1467,999917328065019987),(1468,1008927826257715356),(1469,544992186337779753),(1470,1269774),(1471,599232499111769452597506064552),(1472,136902151168160),(1473,106113610752145),(1474,309521281802277595749064212552),(1475,8966117537701804040339),(1476,1121529913046376658),(1477,1121529913046393045),(1478,5838954551),(1479,1094477525197996179),(1480,133055471313042),(1481,9150657044280013168838),(1482,1121523315305160857),(1483,133605831155925),(1484,9335169527061232910508),(1485,63227824889878),(1486,63227824889926),(1487,1094477524124123270),(1488,123158255820974),(1489,1139547609419415733),(1490,9335174021314206367904),(1491,1139544861915709645),(1492,139104530170037),(1493,1121523315305357481),(1494,139104597393585),(1495,139104060121269),(1496,9298280542513306992820),(1497,76171514204247570341306537),(1498,136355079987377),(1499,111611974123661),(1500,9150454355355390812312),(1501,116009685147786),(1502,102816082509963),(1503,1013428126947156118),(1504,1116992773347090489),(1505,94018647244934),(1506,68727597703193),(1507,102815948316811),(1508,8781438344758691323930),(1509,7181402138),(1510,9150404769024406110233),(1511,6510313489),(1512,224854087524358),(1513,1747432393037717551),(1514,27179311110),(1515,123709890822301),(1516,8302034751047790559389),(1517,35738087759897),(1518,1819489987075645487),(1519,8781442908838572466311),(1520,483345),(1521,129205167055002),(1522,1094503917571219669),(1523,119311374639250),(1524,8781695141208057569449),(1525,133603213615274),(1526,8781708649256617066634),(1527,1058470172212674698),(1528,106115154313361),(1529,106115020095641),(1530,106114483224721),(1531,133603213394067),(1532,139102986313901),(1533,128106460790951),(1534,126456320278550),(1535,1040428282691272873),(1536,12550750355),(1537,91812442529806),(1538,1103514961828012178),(1539,8191327264457341853834),(1540,6789226069126523510922),(1541,98416425255046),(1542,8966135548799832473746),(1543,1237009),(1544,8486502191235264069766),(1545,18438037404183536125165574),(1546,1040432681274695830),(1547,71939609680754869359984774),(1548,1058448728246075526),(1549,623997044361362731071933178036),(1550,1139544861177446556),(1551,522480784532529207),(1552,517946396499173414),(1553,1139547061408858291),(1554,1049460773398061206),(1555,26391433494545),(1556,76473708752175372957081754),(1557,1071983720074961031),(1558,626471110940523609084204081326),(1559,9298249012910419140658),(1560,1053968762481016846),(1561,1121517817747382456),(1562,522480785875066930),(1563,9335174031210079281335),(1564,1139547611231772898),(1565,1139544861915381928),(1566,126456051392554),(1567,136349106503695),(1568,16913268824),(1569,385046),(1570,3691372569),(1571,1008906382290452527),(1572,463901001410535438),(1573,56630687907854),(1574,48384350765111),(1575,1171482),(1576,5838921775),(1577,5369315375),(1578,783682963769843762),(1579,1035923575565377586),(1580,12483526683),(1581,4827785482279452340122483097518254),(1582,1425434),(1583,3099395317539115450374),(1584,126449676271630),(1585,164378196393990),(1586,17531121683048928624328710),(1587,55012618834602977764950150),(1588,1071959527463968938),(1589,1071959527463968941),(1590,133055739748507),(1591,73450729886136376067539078),(1592,1139547061408858292),(1593,824256600088977543),(1594,9298276039463032791218),(1595,1116998273120755879),(1596,8781690634858845749382),(1597,8966189605742276296870),(1598,1035945574924869696),(1599,1094492919233421465),(1600,9298276039463032750258),(1601,1071958427885191337),(1602,121510397894802),(1603,9335151482422194176171),(1604,139104597393580),(1605,139104597393579),(1606,130307833036971),(1607,71937949244090909535092874),(1608,1139539913509036205),(1609,102816082665626),(1610,15772401839),(1611,102816753819818),(1612,55919534564749182701256838),(1613,69521167570066619963170950),(1614,9150287705671201398812),(1615,8818512056613516525702),(1616,12550750230),(1617,7181303878),(1618,7181303822),(1619,73450730043779953600913542),(1620,7969961829221198807054),(1621,968374537145409671),(1622,55616380669045303061651592),(1623,1058470169796796554),(1624,1058473471284658342),(1625,7121285486749557293206),(1626,76170628670472686065156252),(1627,8486321992267675230262),(1628,869297544769151130),(1629,391858802347540486),(1630,138553297805468),(1631,1121502421899878560),(1632,1013431976714305625),(1633,1013432525933666450),(1634,67103352950441142543122578),(1635,8523413698176957669511),(1636,8781442908838773792903),(1637,123709286916241),(1638,130307766091985),(1639,1071953480082710663),(1640,1004399485672153223),(1641,8228076619823022727334),(1642,128108541452455),(1643,1121530463070388391),(1644,869293695874433184),(1645,134702725259445),(1646,1067475718978773158),(1648,8781704123665549222057),(1649,134705611301043),(1650,8117490718327281238161),(1651,136902151110825),(1652,1094503917571219657),(1653,9187550532427431927977),(1654,963886882651439303),(1655,544999332425162777),(1656,56221839824645732097507474),(1657,1121524415823773900),(1658,111612913737874),(1659,497712046973484638866670493838),(1660,1121502422369714342),(1661,517972787932479526),(1662,9150422813659485626426),(1663,9150404799260976144438),(1664,517964540521439261),(1665,136355079921832),(1666,1121523865061171383),(1667,1117015867252736089),(1668,1103483076057931942),(1669,869295344739156113),(1670,869295345141883040),(1671,1094503917571096749),(1672,468430991934283823),(1673,14295900304),(1674,133605830836307),(1675,15033565272),(1676,8597218688323234226386),(1677,1094503367748239538),(1678,106115221545133),(1679,1071953480082833547),(1680,8929061902373466046630),(1681,1013431976714764369),(1682,792729752825061391),(1683,1035937327380496551),(1684,9335151508264073207980),(1685,69521425955105635021537414),(1686,65289927187896921448718471),(1687,586850075887736166076705276042),(1688,76472675432724834878128272),(1689,1071984816164249742),(1690,136904298733721),(1691,9298212957725321977899),(1692,1053945129424298158),(1693,8634098642579275219111),(1694,15503966383),(1695,136902150979737),(1696,918845935957803149),(1697,3154329622),(1698,8302034750498034778272),(1699,900812294585450633),(1700,68009899714159784504950952),(1702,106115020071065),(1703,136902150955161),(1704,1139547061408850093),(1705,73146875099735434166681735),(1706,517972787999858726),(1707,106115154485424),(1708,1134986279256858705),(1709,71939831077705953421156518),(1710,14027415690),(1711,1099011914171326642),(1712,106115288719532),(1713,106114953126033),(1714,1135033558256771143),(1715,8781442908838572458118),(1716,9187577528183787217046),(1717,1094498966211616915),(1718,8781442908837834277003),(1719,9150657044280012767398),(1720,1103480874954039442),(1722,1094475876803190950),(1723,9298230999068712468650),(1724,995358745406431261),(1725,869293696008708268),(1726,8228072111824878878862),(1727,85772310077578),(1728,12550594707),(1729,8265136729060617158800),(1730,102816283811987),(1731,8375664084311025746090),(1732,968375087236792473),(1733,76171477315281164759933111),(1734,102816619380883),(1735,63779392733271),(1736,130304678707373),(1737,1013431426757615773),(1738,73450729886136926427553966),(1739,56524108186546687029100686),(1740,842273747646120104),(1741,138554706436213),(1742,869295894897713319),(1743,9298276038913814216754),(1744,544999332492353561),(1745,136902151102633),(1746,111612980969628),(1747,9150548930945954291766),(1748,129205167063215),(1749,1841985993033531402),(1750,9335169496821240537242),(1751,5792971277609987088524),(1752,1094477526137757831),(1753,1053947871424413722),(1754,8191349782456284315798),(1755,544998782669103126),(1756,9335065932719629418634),(1757,70730720759141332610760839),(1758,76473708779200820555489452),(1759,136903225057464),(1760,623997043402050974995499638963),(1761,8781474434036232470663),(1762,828762948696760467),(1763,842274297670353043),(1764,1058470170803429546),(1765,9335169527061232910513),(1766,9298230999068712509610),(1768,1040432681274720431),(1769,8523238036351483216022),(1770,601709892007997355495731306649),(1771,1013416031379914905),(1772,1013416030842986649),(1773,71939609680763665520124038),(1774,64684246648835860362362935),(1775,9335110969817562456221),(1776,1121498024323219628),(1777,136901614297260),(1778,139104530211029),(1779,616567892008974100318041473176),(1780,824254950418882710),(1781,102816082665619),(1782,869296445190471852),(1783,1237135),(1784,1139547611231748280),(1785,8486186851289478258711),(1786,1013431972486389905),(1787,66498447125093785481150608),(1788,102265050841115),(1789,963872585039691799),(1790,1053942373731975182),(1791,69520097465186833368743983),(1792,842273747645841542),(1793,4966629423),(1794,47832514355238),(1795,32439284244505),(1796,8781447412438468468878),(1797,1139544311555645621),(1798,3221610534),(1799,35738154885145),(1800,265742617134940179),(1801,9298276038912471400504),(1802,118207768879242),(1803,11878653990),(1804,1237039),(1805,130304208887976),(1806,222654258888719),(1807,32989308665885),(1808,105562780344367),(1809,864792845160399020),(1810,837769598330101899),(1811,515041091202301341315915432076),(1812,106114617442449),(1813,123708011569297),(1814,71937986182620551457398957),(1816,1099011913835569335),(1817,8191327264458147258515),(1818,117659959230490),(1819,8744797145060078903469),(1820,720662262377971805),(1821,8781442908838773768327),(1822,3154329617),(1823,601710797078850408706309669009),(1825,8486466160789045043374),(1826,8120967241),(1827,6863017558368784269427),(1828,8781695141208057888977),(1829,102816485163155),(1830,74962182506741865060286606),(1831,11289920815357093109783),(1832,824257699600760999),(1833,8781690634858845749399),(1834,102816284008587),(1835,842259452384067718),(1836,102816619405459),(1837,76473598089726430331855014),(1839,8781708649254805168267),(1840,8523413698179507732623),(1841,8781474434586323828871),(1842,213858971246598),(1843,1121530462734844057),(1844,131407344877615),(1845,14160846907),(1846,68723839295538),(1847,270248417060904986),(1848,1094498968627724434),(1849,131407546204387),(1850,1035927981732978822),(1851,91812912316438),(1852,1094443435437817915),(1853,1135043455740936289),(1854,1071953480082833423),(1855,4827792911429812183138106617438374),(1856,869292046606901401),(1857,106114617417881),(1858,869291488797147158),(1859,123708011643037),(1860,1121529912375124149),(1862,68727262158908),(1863,4381530368342877992108297727049862),(1864,1171515),(1865,1071953480082866235),(1866,274752016621166614),(1867,544999330344738857),(1868,53331817357341),(1869,8302034749395301539980),(1870,1013431976714248337),(1871,11878801464),(1872,123708011618457),(1873,3691102215),(1874,16624648692778191305195530),(1875,2176950012070290743302),(1876,481918149437308975),(1877,9187491980683265704093),(1878,265738769448411174),(1879,1053939631262097546),(1880,950361788171845811),(1881,45081721692171),(1882,3154460710),(1883,1089998668676251814),(1884,73451025250240728497700998),(1885,1071985917487882413),(1886,76171514204267911373545639),(1887,517972787932577842),(1889,1139547611231772845),(1890,8781438402490165370936),(1891,1139547611231355037),(1892,117661167575191),(1895,94019451748399),(1896,15053083652733704405030),(1897,614085967522769794793001386134),(1898,3221610538),(1899,8929061902373466005673),(1900,106115154485408),(1901,8302034751047857315985),(1902,9187491980680044454033),(1904,9150404801458388541468),(1905,563016481593024562),(1906,1135043453593067613),(1907,102808095744022),(1908,47832447180817),(1909,234211372563652614),(1910,102816082534539),(1912,8117409660680814100507),(1913,8117409660680814100494),(1915,7121285486199600152726),(1916,842274297670418578),(1917,130304678666394),(1918,129205166882955),(1919,63779392643122),(1920,1071953479478657070),(1921,34456525915544701768908806),(1922,34456525915544701768949770),(1923,1425430),(1924,819750799357165594),(1925,8966189605742276354218),(1926,8781708637711678005421),(1927,62871559003796005113151628),(1928,102816283992090),(1929,1121530459982667868),(1930,14314966166514163875880),(1931,102815948292142),(1932,9187573052623585460403),(1933,1134986279256858716),(1934,76170591646349909124391009),(1936,9298276008122253246514),(1937,66526963794007),(1938,9664471121),(1939,9664471132),(1940,12483526670),(1941,136345952157783),(1943,9187550532425552830630),(1944,1425423),(1945,544983388030165042),(1946,995398333932773533),(1947,123154966773782),(1948,8389402641),(1949,8781438404139701903502),(1950,8781492448434943303822),(1951,117659959230511),(1952,117659959410840),(1953,11878653994),(1954,6715299437806151417880),(1955,6715299437806151417870),(1956,5838856217),(1957,8781474434036165386382),(1958,9150548933144977547322),(1959,1139547609419391129),(1960,9335174031210079502548),(1961,9335174031209945268380),(1962,75263602025642968384438417),(1963,73450582433781526690152601),(1964,53332220239894),(1965,12214525999),(1966,9150404794861318774800),(1967,66524816048183),(1968,1116976280136065116),(1969,102815746990214),(1970,1135012665723846720),(1971,5369282607),(1972,106114483200145),(1973,385053),(1974,1134986277444886544),(1975,1277999),(1976,134702188167317),(1977,105563585773582),(1978,105563585773615),(1979,1425564),(1980,138548934615101),(1981,85772310036623),(1982,138548934615096),(1983,1277979),(1984,12550750222),(1985,1425467),(1986,864770299802648640),(1987,7181443101),(1988,1053947876390740032),(1989,102815746982026),(1990,10402054158),(1991,6752183906659150979086),(1992,15435751495),(1993,1134990677303287834),(1994,1089954680358494234),(1995,6899906536868456636566),(1996,136904768684089),(1997,53332488675387),(1998,3959660558),(1999,1062978719843737770),(2000,1135009370880311383),(2001,100609676410927),(2002,123154966773786),(2003,123157785346095),(2005,12483526703),(2006,12483674268),(2007,105565599039535),(2008,6510190618),(2009,1040455773703315625),(2010,8965959894120512241802),(2012,102814874558598),(2013,8117346603139205382289),(2014,10470252679),(2015,14832238689),(2016,6899861494274374975636),(2017,616549756645836746895070191655),(2018,11476009007),(2019,8966176068550148702342),(2020,134702188298408),(2021,12483518599),(2022,102266795638811),(2023,4381495706021261492624337325392006),(2024,828762947153240211),(2025,139101979648157),(2026,8302034746649475285145),(2027,1139531664017686696),(2028,9150449853405433594033),(2029,1121529912375025817),(2030,133603213615258),(2031,1823981489793130502),(2032,1035930174715650106),(2033,7674638256168252833807),(2034,1135035756072149085),(2035,9003105606937009922230),(2036,9003105606937009897652),(2037,1121529913448792245),(2038,601710798849949524908637053062),(2039,9150679564477508722886),(2040,9150625516330956480680),(2041,58827831918639),(2042,864776896872423488),(2043,1425559),(2044,94012204007450),(2046,98967926169768),(2047,128105185681579),(2048,517972784979566639),(2049,837755299779321914),(2050,1053944577855856698),(2051,106115154444441),(2052,14563803233),(2053,56628540211247),(2054,63229100089386),(2056,68726658179131),(2057,122057670385831),(2058,8966090515553142882451),(2059,11207573551),(2060,106115154313262),(2061,139104597393589),(2062,15704227866),(2063,65288156192370657376403591),(2064,67405547493827958780666004),(2065,9150422813660022513722),(2066,128655343083563),(2067,106114684625049),(2068,138550948364302),(2071,1139547609419407541),(2072,954862089062776981),(2073,1179670),(2075,963849490866233370),(2076,9298275989428407902297),(2078,8781708621766947348622),(2079,1116976280136294497),(2080,869297544769233071),(2081,133599051866141),(2082,9150593950447473426488),(2084,138548935098415),(2085,136349643186268),(2086,54407565547911714012545164),(2087,8965959893569615552647),(2088,1523886),(2089,69521425950599285541626006),(2090,1135043461780275256),(2091,102265051545647),(2098,66498041350774506225090708),(2102,9298276029012974436449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2550710,get4 s2550710 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2550710 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78627484e108c5 0x6ac3e7808f1309 0x150c60881ad1f62 0x3a40f081650b0a) (w 0x2ac004857f01c2 0x447ef40ab885a 0x157429d41e183a6 0x2544a4442d8b0a)) (q (w 0x2ae05587f688c7 0x204a232c6370f11 0x6ac1dd83890202 0x17f61ce82d48b7b) (w 0x123c1e884a31a55 0x1e260e6815a8d1f 0xa9445583371259 0x24b664d80089157))) (q (q (w 0x1f024c2c47b1d7d 0x27be3df87c519f6 0x304264dc8050f51 0x1064701468f8d1e) (w 0x1a445ee83be99bf 0x161c2138a8b0e0a 0x13f42a38b65128a 0x10dc21046918a06)) (q (w 0x2a2e5de8b428e0b 0x57a4e2c0eb1389 0x22200c401080a 0x11ec75949839306) (w 0x34ae02f881c9687 0x35aa216c5470859 0x12ac4d34d4b81ce 0x35ce49885709ad7)))) (q (q (q (w 0x345223bc47f08ed 0xe8c73c447f858a 0x373e44b815a9a2b 0xa6c14e821b08b9) (w 0x390601484e49c5f 0x357a72ec3af0ee1 0x216c0ed4d5f8cee 0x26c2745c86910b7)) (q (w 0x122c32c4eb38ce6 0xcca760c2e91d7f 0xaec0604ecb91fa 0x3b7e20183ec9d9b) (w 0x16cc004893914d9 0x27b44808a8294db 0x21c465e4eef9262 0x20ba77ac1b70286))) (q (q (w 0x3c7e3d087e503ce 0x194a796c26f00fd 0x241e3528935120e 0x195e25284b10cad) (w 0x285a7d4c3ff09bd 0x29ec1e24fb78c9a 0x58418580fe9fbf 0x22ec3cb4ffb82b6)) (q (w 0x40ae5e587f2a01f 0x1ea43b988250f81 0x8c00f84e4904b 0x40d6083897aa05b) (w 0x1f8a81dca210fb1 0x1f62823c79f2016 0x11cc4dd50599e4e 0x41760838804a0b7))))) (q (q (q (q (w 0x15e2528c18314a1 0x2a142d684431262 0xf3c1e88570a0bf 0x5e41d18a50a0c3) (w 0x3e167c287bca0c7 0x22833c17914a1 0x1b12834c09d05d2 0x110c6b9506b8402)) (q (w 0x256a6b9ca850b5a 0x2784837c8290896 0x41ce16288d0a0e3 0x41d600280e31329) (w 0x195450c86a5107e 0x1f0283bc4a50962 0x5e45288bcb0746 0xea439b4a518a82))) (q (q (w 0xffc82d84de8e6f 0x6f42cf8ccb08da 0x1fb283cc5650ad2 0x41f62a0907b9442) (w 0x418e2a090630f85 0x1f0a83fc4690b3d 0x416c4d350818746 0x150465e905f20b7)) (q (w 0x150483c857b20fa 0xc8283cd0630af6 0x416a841c34703c6 0x41e46b990610a82) (w 0x39ec7d25085a0fa 0x76a843c1b9036a 0xf1475d821b12ee 0x11cc20a9087078e)))) (q (q (q (w 0x15d42a0853b0a7a 0x418c84286c302f2 0x1a824bbd07d20f2 0x418e2b2856919e6) (w 0x2dac82f8bd71ae5 0x326a528c97714a2 0x26ec23984e10202 0x15042bd90670746)) (q (w 0x42043594b6b8702 0x2dac83089090cb6 0x29464bb854114a2 0x22825b5c3a51249) (w 0x15ec5b548a181c6 0x1a842e08650a0cf 0x4206793903aa0fb 0xda4842c1db1ed2))) (q (q (w 0x4202843cbab0d4a 0x19d484250818372 0x419c2ba8d73210e 0x25dc52885411756) (w 0x10240de8eaaa0cf 0x15ec4d886a1197a 0x421e083876ea10b 0x242e1b7890b197d)) (q (w 0x1e3c14f8a21208d 0x34140ed885d078e 0x411e840890b0be6 0x3e92840cebb078d) (w 0x15040dc817920e2 0x242c84081da9f4b 0x416c36190471f4a 0x41dc1ea8675086e)))))) (q (q (q (q (q (w 0x41e42ba90611212 0x29441c0854120ce 0x41f426f497792ee 0x3e9631b878e94a3) (w 0x1a9c59a86391575 0x411e5f08752966b 0x1df24bbc9770ff1 0x25dc2a08d930e6e)) (q (w 0x416e2c287da8e6f 0x1cdc833c4e90a82 0xad43c7473792ee 0x155e1b6855692ef) (w 0x27b239bc7370ff1 0x41c63f985af155a 0x283e2398a0f09c1 0x209a4d1c4691345))) (q (q (w 0x261c3b2507787ca 0x261e50f87d90fe2 0x14f42c3844b1051 0x192c71b86baa0f3) (w 0x7e47f881db066a 0x80463f81251bd2 0x47c0ad50818af6 0x283c29d508981e2)) (q (w 0x15ca507c54102f2 0x2a142d68443158a 0x42362bd87daa117 0xf3c5bc4a0f941e) (w 0x2c4e0948b1296f3 0x283c2a0817920f1 0x194c1938906941f 0x30942d78ba51dea)))) (q (q (q (w 0x21c442985e70812 0x3072847c6710d42 0x212a528ca51094a 0x138a848c4d91142) (w 0x9460b507da0fa 0x16b41f18ad909ca 0x71483f50938c6a 0x425653c8760a0ff)) (q (w 0xd7463f8de911f5 0x6e47145097824a 0x143e2878852a133 0x419a410c8210f85) (w 0x1cde50787370a1e 0x326a507cbc1077d 0x307264dc75d020e 0x41c783509b8956))) (q (q (w 0x421c3aa509d8f2e 0x427684e875ca10f 0x427e4b982e71369 0x1f04850c9610ee5) (w 0x42965e083baa147 0x3de485150a78f86 0xcb2851c541214e 0x17c004825511fa)) (q (w 0xb9c40e83951f7a 0x1cdc3d98d3d2146 0x1dea851c5750af6 0x14ec0b690a7943e) (w 0x428c2d789ed08e6 0x25843f950a38a82 0x15047bf8afaa153 0x15d428985750af6))))) (q (q (q (q (w 0x21cc2ba50a3a146 0x142426f89a70b96 0x32f485184a51262 0x2a82851c5750af6) (w 0x32f42cb89a708e6 0x1ee482f85750af6 0x6b2855c7370ee2 0x25a414f87411fc6)) (q (w 0x1dc41d7816d077a 0x15e421e84450f52 0x1c227f1c7370f72 0x3f8a384c57b094a) (w 0x428c82f87092156 0x31ba7f1ccbd0aea 0x4292720c91d1c82 0x427684e90a59ef2))) (q (q (w 0x8a430b864f0735 0x70404c8e2104fe 0x150429d8165213a 0x110c21b887f08e6) (w 0x42ae0b2853aa13b 0x1b1484f860f1246 0x1e3c2bd8541213a 0x15e4221843710fe)) (q (w 0x165c4d384730aea 0x417c3848fe30af6 0x427665e85752146 0x1f0a856c57b1969) (w 0x427485650a5a14a 0x32f42ba905f0e12 0x3ef4488509da146 0x183c32a8923148a)))) (q (q (q (w 0x1b14173909f136a 0x15ec84e8513214a 0x110c21b8fe310fe 0x428c82f87090af2) (w 0x429a491ccbd0aea 0x172c3794fe39542 0x15ec252850909be 0x1bce85487828a13)) (q (w 0x27b42e58b611885 0x14243798fe308e6 0x1b142a08d3d0f1e 0x41c2284c5750af6) (w 0x1c244f684731fc6 0x32f42a085090b5e 0x144c4d345098aea 0x14ec53c84730eb6))) (q (q (w 0x14043b8879502da 0x199c16b46f38af6 0xc842ef82f9019e 0x79c34c8c550d2e) (w 0x1d9c3f287a10692 0x21fc31e84e90fee 0x6bc544908685af 0x29e217cc1c30132)) (q (w 0x1e043d28b6182da 0x2d843d34c558ed6 0x144c16b87830eda 0x109439b82f9196a) (w 0x10dc221887f0f1e 0x15d42bd85010af2 0x1c2439b85410de6 0x417c4918575197a))))))) (q (q (q (q (q (q (w 0x22443e142d78a12 0x1406695817e85f3 0x3dda284ca430fd9 0x1fe2379c57b1a7a) (w 0x1bcc4ed84731fc6 0x15d416b8cbd0a82 0x248e04c88be8de7 0x1ee27f1c2511455)) (q (w 0x1cdc7f187711542 0x1e847e182829fc7 0x19247f186169f87 0x15e422189090c9a) (w 0x1c24239848b1202 0x1444379905f13b6 0xb5e65e857505ae 0x27da2bac2e108b9))) (q (q (w 0x38cc66246f38832 0x24067768b9e8e13 0x116c1e681731795 0x161c50f84fd0a06) (w 0x40465449db93e6 0x22450f897b08e6 0x32a63ec87470832 0x3ce43a589db0ea1)) (q (w 0x19a47758bca93b7 0x1a5c15382a90226 0x32a4465897b09d2 0x1f643a3879b10ce) (w 0x12e47c289db0fbe 0xe5c2ba839493b7 0x23f41258d868aeb 0x49c0928d8b0012)))) (q (q (q (w 0x7e46558335160e 0x33242ba4ca985ce 0x7ec5ef4cbd9202 0x361e4ed8f1a97bf) (w 0x287c22b847313bd 0x13f41e649df8832 0x277c3f886911b17 0x116c08081ad02e6)) (q (w 0x161c62184e907f2 0x26431e84b90b0a 0x2abe55784e08d23 0x38ce0fe81291239) (w 0x20742bb805f1cad 0x1ec279cce331dd7 0xeac5e94f85943e 0x1f5c805879a9fc7))) (q (q (w 0x277652289dca017 0x417e51382e103b5 0x1e6c3b090350e8d 0x4044ef874aa0e3) (w 0x161c62184e908c2 0x277e04c90710b0a 0x15942b48d9312d9 0x193c51750878af6)) (q (w 0x428e2398541213b 0x421a852c57b1a79 0x38847e25087a146 0x63c0dd83971f8b) (w 0x301c0be890ca14f 0x102471085d703ba 0x1e3c853859f1996 0xf8c8438565214a))))) (q (q (q (q (w 0x24362bd8d9317ae 0x36ec00f8d330be9 0x18e41f381fb09c6 0x3bb472b8900a10f) (w 0x8a44b19058a14b 0x17d46998393013a 0x7ec8438dbb0c9e 0x15042d18639214a)) (q (w 0x361c3f050598f66 0x2ed45ef49db93b6 0x429431c81fb1b76 0x1ecc65489db20b2) (w 0x27b24edc5410c7a 0x34f44ed89311566 0x13a482d49db8c72 0x1f0c34887f89567))) (q (q (w 0x276c2a0878f0fb6 0xb5c3d9890d20c2 0x287c3f646918e6e 0x179c1f18b34921b) (w 0x418c4b6864917ae 0x15ec2b285690a22 0x17a422e829c93b7 0x7ec27185d9003e)) (q (w 0x2d8c852863907ce 0x2cd4239909c966b 0x313c14e4b358a82 0x76c2ba823f02ca) (w 0x42940fd8dbb0bd2 0x7bc7974bb58c72 0x2d8c5da4ca98c72 0x1ecc69e8b350996)))) (q (q (q (w 0xf9c0fd85da966b 0x18e46754bb58c72 0x2cd45da90a499d7 0xb5c34887370f66) (w 0xe5c0be882c966b 0x10643f64d878726 0x276c8334f2f88ae 0x28e616b86911472)) (q (w 0xdd282cc5412155 0x418e49a86a503b2 0x1cdc3d990a31471 0x192c559907c9473) (w 0x2fdc1ca812b0c9e 0x3b52833ceeb1f72 0x2fc7e250879c42 0x3cd41c9843d088a))) (q (q (w 0x1a94258864b0ae2 0x942ec85e906ea 0x2d8c2718019003e 0x1ecc71983e70d86) (w 0x3f16100878f0e6e 0x193c3249063144d 0x1ecc71982011f8a 0x8048338ab30e6e)) (q (w 0x276c59a87b31472 0x150439b82d70d22 0x3f1632689069473 0x9140ed8b95198a) (w 0x2fdc1ca8397105a 0x418e3d98ac11f72 0x48c82c8fc50729 0x418c4d58ae508e6)))))) (q (q (q (q (q (w 0x3f163d98f390f66 0x2e7a831cbc703b5 0x193457950679f72 0x241c01284e308e6) (w 0x1ecc1f38e330bb6 0x80454b906320ce 0x1ecc5608fc50d86 0x31143b34fc593b6)) (q (w 0x1614623509d8f42 0x13a4851c78f188f 0x428a853c5191dd6 0x276c2a090a71c66) (w 0x24f2851c51909d2 0x3f124eec2e713ba 0x2cd451c87b32146 0x1a4616b87370d22))) (q (q (w 0xe5c457824503b5 0xf1410d8fb9173e 0xdf46a44a39878e 0x15ec6c988270b3e) (w 0xf9c10d85690aca 0x1ecc1e383c51472 0x15ec0de82351a7a 0x17d41588a06966b)) (q (w 0x42941f381fb0bb2 0x3cba503c6390f66 0x137c7e2c3d70132 0x3f1427350a38f1e) (w 0x14bc0da819b0282 0xe5432790a30956 0x6d44c34fc58f1e 0x24c44f684731472)))) (q (q (q (w 0xe5c02a85411f8a 0x277a4c3cfb920ce 0x28e651c89df8372 0x3bac4c382010f1e) (w 0x2cd48308a070f66 0xb5c34885410e6e 0x12ac091852e930f 0x41627e2c9ab09ce)) (q (w 0x41841f38fc508e6 0x32e40da837aa0b3 0xb840ea8269078e 0x41641cb839504aa) (w 0x1cdc3d98e330006 0xb5c59a9061140e 0x41664c387370d22 0xf1410d837d20bd))) (q (q (w 0xdf465c505f878e 0x417c0c7839704aa 0xc71990590402 0x418450387b3130e) (w 0x1a4416b8737166a 0x63c42e8fde930f 0x28e2503cda30aea 0x277a51cc78f1a9e)) (q (w 0x3abc1cb49df8a82 0x277c1e3901d02ca 0x353c2a08a390006 0x1ecc5038f390f1e) (w 0x1cdc348898713b6 0x1504486469185ae 0x16bc49889ed08e6 0x193451749878d22))))) (q (q (q (q (w 0x26ac4138473120e 0x15042d790a507ca 0x15ec2888bd70ad2 0x1cdc3d9857b145a) (w 0x209e16b8691130e 0x2f5c4138b131dd5 0x261c3d9857b0a22 0x18ea413c2d70e6e)) (q (w 0x6f436283c710d2 0x1ecc560857b104e 0x16bc4c3873705ae 0x193448448278d22) (w 0x11cc4864987934e 0x418455989a7121b 0x26ae2a08691104e 0x1d342ba82b31979))) (q (q (w 0x1f6c4b789f702ca 0x1b0c3fc87ed0832 0x1cdc3d988271356 0x80484e49ab85ae) (w 0x209c4d5878f145a 0x11cc57948278d22 0x1ecc41382e7127a 0x1a4634885af0e6e)) (q (w 0x3252413c18f078d 0x1eca4d5c6910af6 0x20f43ad49df8e6e 0x27de14f8c68907b) (w 0x10dc43f4a079196 0x281c3d04a2d8886 0x31a251cc7f70f86 0x19541708a3910d2)))) (q (q (q (w 0x15c425284b11c62 0x93431b89ab145a 0x424a51cc9df0d22 0x18d42d68eef1b26) (w 0x37d43b34ab38af6 0xc8462481071c42 0x1e841a181e70132 0x1f0c2bd87f70fca)) (q (w 0x1a4451c8ab30f1e 0x385441b4ab385ae 0x167c489821b06f6 0x41fc1e38aeb078a) (w 0x364c5eb8ab3037a 0x15ec51c89df0d22 0x3ee44c1491385ae 0x364c5eb8b871626))) (q (q (w 0xb5c2bd8913139a 0x35aa489c9df0d22 0x37cc18e4983894a 0x2f342c24ab3863e) (w 0x2acc579c79b0eb2 0x403c46e4ab39782 0x2ace55987bf0f2e 0xe4c239860f13d9)) (q (w 0x15041ca81650a76 0x2f361a187f6966b 0x1b1459a82c518ae 0x277c3e189830f42) (w 0x244c3488d7320c2 0x106c5184b359472 0x14ec29e800b01ae 0xeac1ca81651f72)))))))) (q (q (q (q (q (q (q (w 0x2f041dd82c50c7a 0x80455987f90f86 0x1cdc2a0878f166a 0x35cc51c89df05ae) (w 0x56206bc6911226 0x14bc419801d09aa 0x11cc4d386551f8a 0x63c0c98fb90a76)) (q (w 0x260c2a0839502ca 0xeae84e878e8327 0x79c805842d0fd5 0x2bd40b287a1063a) (w 0xcdc1b6829f03b6 0x6d44ac8123078e 0xb14170882d0756 0x41843c78aeb0326))) (q (q (w 0x35c34889131ae6 0x35e51c82d713be 0x35c0c9c2010755 0x76a06bc9131472) (w 0x247429781f118fe 0x94449689391c82 0x2072216cf0d0c2a 0x10dc21684d58c1e)) (q (w 0x260c2b8909f0886 0x10b63488d7320c2 0x24b625284b11c61 0x24740108e27210d) (w 0x185426c822918de 0x1b0c79a878f1e1a 0x110c21e82d7085a 0x38c42b88437088a)))) (q (q (q (w 0x1a446b9892d136a 0x358477c442d85ce 0x38c4245842d16ba 0x35c173892d136a) (w 0x277c51c89131ae6 0x3edc66240d78d22 0xe5c5fb83950c1e 0x1b14288818f036e)) (q (w 0x23a429d442d8af6 0x137c239864d04fe 0xffc71080990d42 0x10b47558ccb0812) (w 0x2f5c2b2857b0a82 0x277c4d5878f0a22 0x10b616b869101ae 0x9a430b8ce30725))) (q (q (w 0x42146a4842104e2 0x242c57583c71d56 0x277c4d5842d037a 0x15a42b2857b0d22) (w 0x35c28882d713b6 0x6ec4558740885b 0x15ec5818836888b 0x23a42228eaa91d3)) (q (w 0x1e3c04c8bd70f52 0x10b416b8691192a 0x111639b857b01ae 0x6f468284091d55) (w 0x23a4775844491d3 0x14445eb842d1626 0xb5e06b82d70af6 0x269c4c38473145d))))) (q (q (q (q (w 0x1f940f387a0885b 0x13a428c8c46888b 0x10b63c78541085a 0x23a64d386491211) (w 0x277c516842d01ad 0x41846b989830ae2 0x379a216c69105ae 0x12942588b63126a)) (q (w 0x2c8425889089227 0x30f2258d0610ae2 0x18543c789878452 0x12c42218437145a) (w 0x35cc06b87370f66 0x10b436182d70d22 0x4a460c8616885b 0x12c672088e9170e))) (q (q (w 0x1b1425884d513b9 0x28b421b844320c2 0x35cc216892d0ae2 0x12c634880d705ae) (w 0x378c6d8832d1831 0x12c436186151e1a 0x24b42b88443086e 0x1a4416b80d713be)) (q (w 0x2243a040d7885a 0x161422d8d8a85af 0x10b65e580d50b0e 0x424a258d0050f59) (w 0x426c484457199d2 0x23a669e8f068d23 0x36d432c810112e9 0x25d62a08a1f08e6)))) (q (q (q (w 0x25d43f649ab8fe2 0x1c2432c49758686 0x25408686d293b7 0x20b24eec707011e) (w 0x8a44b14a2f9a3e 0x1ddc4b087d89463 0x2cd64b0877c9473 0xf5260cc5410fda)) (q (w 0x15ec2b38d3d0ae2 0x35c2d6908b158a 0x15ec64a8f76987b 0x40b449b4c479832) (w 0x278c27283ed003a 0xa7c71083210202 0x1f6c1a181e71196 0x2de42a087f70fca))) (q (q (w 0x32542b9878f0f42 0x2de460c8c3d1306 0x27dc1df4937988e 0x281e1268a0693ef) (w 0x1d4479e83510531 0x1f7c5448bcf0102 0x357c1708a070f02 0x15041268a2d0ae6)) (q (w 0x1d9a1a8c6c301ae 0xd44100877d16c2 0x30644ef89370f42 0x2ad21a8c7c3188e) (w 0x1f6c3f68a1f13c6 0x15b41f1856b0a82 0x25d249bc0d706a2 0xd442b787f70b5e)))))) (q (q (q (q (q (w 0x287a49bc93701ae 0x1e943cd879f085a 0x18f42a084b9126e 0xd442b683f10ad6) (w 0xb1478f442d81ae 0x24128817d0732 0x36d43b3848b20ee 0x1e846218101020e)) (q (w 0x32543c785710fee 0x277c2b6856f085a 0x10b63e180d706a2 0x76c11f8cdd15c5) (w 0x2ed46dd85eb0be2 0x1f6a2b8d0a503f6 0x15c42f5c2012096 0x48c48684e28ae3))) (q (q (w 0x1f6c1f2904b0a2e 0x35c2b5856d214a 0x24362a089df06a2 0x2aca49bcc450ec9) (w 0x24dc23fca1f08fe 0x11fc3cf49378b5e 0x24343c78201126e 0x15ac2a085710b5e)) (q (w 0xd444ef842d0ada 0x145c507447f81ae 0x87c10e846f0826 0xa7c17081db0566) (w 0x4294634839307ca 0x11fc6ef85eb049a 0x15b4361856b0a82 0x35c1a889df085a)))) (q (q (q (w 0x3ef400443518f86 0x19341c983950496 0x5541e3442d8916 0x269c29788690786) (w 0x260c7058c1d085a 0x214c3628d3d1162 0x11fe06b89df06a2 0x15c66448bad1771)) (q (w 0x1dea2f5d04b1471 0x11fc3c78b351ed6 0x3ef41ca447f8a82 0x24362b8812b0c9a) (w 0x2eb420486490bad 0x22241e3859f03fe 0x122c48681c320ee 0xf8c69e896d09ca))) (q (q (w 0x24361e788f707a2 0x10b62b8842d13b5 0x10b40e1888919b1 0x24342d78e0b0c76) (w 0x11fc1e78b7911ee 0x35c1a889df0d8a 0x183c3038ae2885b 0x276c5be8c2888ff)) (q (w 0x1e3c04c86c508fe 0x369430b4607992a 0xf1c15e892f048e 0x41fc30381c31112) (w 0x11fc64a88530a1e 0x277c1a886c5085a 0x1934426460781ae 0x3d0c1e1460f8916))))) (q (q (q (q (w 0x183c4d3852f10ae 0x10dc30b8229048e 0x2de42b98c1d0886 0x1e3c23f8607158a) (w 0x1b142168c3d192a 0x10b606b835113be 0x4ac20688ef0bad 0x192c32688df0e12)) (q (w 0x246c0c78bf7072a 0x15ac36285710cf2 0x9a46c3460787c6 0x256483b83c710ae) (w 0x15b42b78607036a 0x2bcc34b89aa8c0f 0xf0c384833709d2 0x15c4144865b0c9a))) (q (q (w 0x63c1cb83950c76 0x15bc36285411236 0x181c2d78e0b0ad6 0x277c06b8351085a) (w 0x215c1348f628ae3 0x6d44ac9077078e 0x30a470c8db48c0f 0x1e3c705891b031e)) (q (w 0x181c2b88c9508fe 0x1b14216856f0ada 0x10b606b89df06a2 0x10b42bd85410bd5) (w 0xf0c635885688ff 0x11fc10085f110d2 0x1b0c06b89df06a2 0x41c223fc42d0af6)))) (q (q (q (w 0x17c448d81b91ec2 0x11fc216857b0a82 0x215a2b8c0d706a2 0x6d44ac820110ba) (w 0x15ec1a8847f0ae2 0xb84434447f885a 0x1b0c126839318d2 0x122c6c089948ae3)) (q (w 0xe54426852f1f7a 0x11ac06045eb9abe 0x185402c84430be3 0xe5c6d2817f00a6) (w 0x182c35d460796f2 0x110c30847098c96 0x237e5628573086e 0x358c1e182210c0d))) (q (q (w 0x192c38481c91876 0x17ac17082eb1236 0x1b0c2bd88df16f2 0xd4461e85710402) (w 0x10b42bd80d713be 0xb846bd457188fe 0x17ae126839318d2 0x181e705860b175d)) (q (w 0xe4c79a83c51236 0x104c10c802a91bf 0x1adc32884cb09b2 0x11bc050870913fa) (w 0xdc0c781b9072e 0x20b40ed891b07ca 0x15bc2bd88df05c2 0x377c2f58aeb0ada))))))) (q (q (q (q (q (q (w 0x10b4361847f0ae2 0x80406b89df06a2 0x11fc2b88ddf0bd6 0x35c21686c30af6) (w 0x423a01bc35113be 0x86c5b640a18a22 0x3074255891286a3 0x28433889df085b)) (q (w 0x307223fc0d7006e 0xdc33885719306 0x14645288b7901ae 0xdc33880a108fe) (w 0x19c4216447f81ae 0x9c4634442d8af6 0x24d40ed823f13e2 0x10b428c8f4f0402))) (q (q (w 0x277c23f86c30af6 0x10b606b80370ce2 0x4ac3058fbd0731 0x3c645d28ef513e2) (w 0x34642048c250916 0x277c28888530d42 0x10b461c8c3d0ce2 0x15c223fc0d7006e)) (q (w 0x30f4338847f16f2 0x11fe06b8037085a 0x2422384c57b1ea5 0x15ec5bc87090956) (w 0x19c42168c3d08fe 0x3092216c0d7006e 0x15ec4298fbd0256 0x41f47de812a88ff)))) (q (q (q (w 0x2de460e8909094a 0x386c1cb8c0108fe 0x1a8449a836906e2 0x1aec2218b2110e2) (w 0xdc33889df085a 0x5f40cd442d81ae 0x41dc09f81430012 0x31a4100447f984a)) (q (w 0x241c175847f0d86 0x32342d782731102 0x179c7638c89175a 0x11fe3388b210d42) (w 0x18a43058c9703b5 0x3b1c499847f1872 0x15b4338856f0ad6 0x2eb4413839688ff))) (q (q (w 0x11fc1b48c3b1c36 0x27c42b68ec71266 0x277c01b8671085a 0x25843d8403781ae) (w 0x2c4c5e1442d8ee2 0x214c2878577103a 0x23f4644447f9d82 0x13943248b07024a)) (q (w 0x143c1f1896d0b9a 0x159c23f85af10a6 0xdc362892d01ae 0x14042bb44ab93be) (w 0x34ac2bb45019d82 0x38cc413c0090e13 0x23be01b89df11bf 0x23bc31d8cab104d))))) (q (q (q (q (w 0xdc4ef86c505ce 0x29b42e58c1091df 0x12b4245811d1d82 0x12ac4778005000e) (w 0x2962255c0370d8a 0x49c0bf48ef85ce 0x23343848b9f11de 0x15cc2218e332102)) (q (w 0x1402477c92d0af6 0x35c25588ef0b5e 0x41da255c03713be 0xf5412a88fd0402) (w 0x20743848cab1b62 0x12ac2b7856b1dd6 0x35c4ef82e7125a 0x135443944ab806e))) (q (q (w 0x277c25580d708fe 0x4a4413447f806e 0x12b6256852f1c82 0x31fc6c4836103b5) (w 0x422c2b98a2d095a 0x24b4173847f16f2 0x277c25580d716ba 0x2f4843447f806e)) (q (w 0x2474711801b0042 0x4a46d882290f1e 0x3bac40e818f032a 0x2d7423f8c950aee) (w 0x65601b84ab13be 0x24e448e81f118dd 0x1854466825103b6 0x15cc2218437145a)))) (q (q (q (w 0xdc5ae892d2116 0x11fe2bd86c301ae 0x1bec0f8860706fd 0x20740948db1123a) (w 0x277c0ca847f1dd6 0x65601b80d70956 0x1e3c84b90230b09 0x15ec3d683b50456)) (q (w 0x1cdc01b8195046a 0x8d401b44ab8a82 0x14bc27144ad832a 0x2d141ae85af0b9e) (w 0x183c19681271d82 0xb9c60e8b79109a 0x3cd43c344d5925a 0x654256857b09aa))) (q (q (w 0xdc25582e701ae 0x1b144e68c2c895b 0x13561738393049a 0x3bac76c81291ded) (w 0x2d7426a847f1e6a 0x65425582e7095a 0x1eb20cac03701ae 0x2843d887372006)) (q (w 0x28639b80d7032a 0x30942d783271101 0x2c8443886a10bce 0xdc050856f0ada) (w 0x28606b81950ce2 0x42442018aad09c5 0x15b459088710d42 0x2844b087710ade)))))) (q (q (q (q (q (w 0x65433885410f62 0x3092050c73701ae 0x143c42986a11c32 0x422c2b8447f8ce2) (w 0x1e3c338847f16f2 0x35c0ca80a1192a 0x24cc5a381da88ff 0x15bc761856d1642)) (q (w 0x422c34844ab8ce2 0x12ac23f857b16f2 0x65433880370142 0x122c46f40a181ae) (w 0xcc223fc6711c62 0x2d746f18871148a 0xb9c718847f0b5e 0x27c223fc671186e))) (q (q (w 0x286459084ab8886 0x654338847f0142 0x2201bc0d7006e 0x28619a8cab024e) (w 0xcc206bcb0f1829 0x6560ed8d99192e 0x1e3a23fc01f1b85 0xa643c744ad9c5e)) (q (w 0x14066ff879489ab 0xc8a2b7c553147d 0x19d40ed457183ce 0xf7426445739446) (w 0x183e01082048c0f 0x1a92348c2051acd 0x30c43e647378b26 0x20146fc47878832)))) (q (q (q (w 0x2a843bc48278356 0x233623d8d6507ba 0x237e1e18369167d 0x1172477c1d9167d) (w 0xf0c67388df06d2 0x9346d28dc888bb 0x13fc282870691bf 0xd6468486a4920f)) (q (w 0x31e412185b2921b 0x18e41578bdf052e 0x14847648c149227 0x24b65a683631952) (w 0x121a499c5b30bb5 0x1d40e54487824e 0x15142c341cb8182 0x36240e4493788b6))) (q (q (w 0x25d6121829692db 0x4b24c1c43508d5 0x304a4cac003000e 0x33402680150416) (w 0x6bc0d6828104fe 0x72c062401585f6 0xefc00a83bc8397 0x4dc06581aa802b)) (q (w 0x279419940cb8206 0xd9427286a70806 0x14f2105c2010a32 0x22540ad42fb9976) (w 0x10fc5a049ab8b36 0x277e4ec81a493b7 0x31a4f1c0071ad9 0x235a0a8c19d02a2))))) (q (q (q (q (w 0x1e3c46bc637049a 0x53407e4a078102 0x68c0d084af060e 0x1c1cb839500aa) (w 0x8cc1c6414d82fa 0x7044af85a0895f 0x28b621d84209433 0x3cf251ccda51681)) (q (w 0x3841cd4a458136 0xc9472a4a5185ca 0x18e42ed4a598dd2 0xcc40fb8e0094db) (w 0xd8c1984aad8666 0x2ad60fc85da9567 0xcc2115c22b0f79 0x297c4fe4ae386ae))) (q (q (w 0x3bb446f4a5f8d86 0x3ee47e34af3995e 0x1b0c0fe89c69627 0x20404c84ac938f) (w 0x26478044ad8d86 0x174c63e4b218102 0x14fa59ac6c307ae 0xbec29d4b4d88f6)) (q (w 0x2d7623d87ce85f7 0x2e961b9836b03b5 0x1eca5d7cc97167d 0x232c3a84bc3859e) (w 0x99412f838a9827 0x2f065e0900e84cb 0x30662b581bb0b35 0x1dd2614c0070841)))) (q (q (q (w 0x11ec26447258e4a 0x184421a89fc985b 0xd8c0f58cd29863 0xfac0118816986f) (w 0x16e261dc5cf07fe 0x1adc5114c3d823a 0x16b42bd8a850ac6 0x2bd40308704988f)) (q (w 0x315e3618ebb165e 0x39c2419c8331c61 0x16b45794cb982f6 0x398469985d495e7) (w 0x3cea65dc6c31ade 0x21a414d4cbd8486 0x1b0c7854cd98d86 0x3426403893a9a0b))) (q (q (w 0x1a942c58ba711f1 0x34ae2a0853a974f 0x35261738dc51f69 0x115a6b0c1dd1d69) (w 0xe4a6b3c1b10982 0x28c62d187f31462 0x364435f85412039 0xb9c1ca81651462)) (q (w 0x35ae6a58e709463 0x15ec17383951462 0x35b6710827c9463 0x2941af80c30f1e) (w 0x163c114826904d6 0x30046f58c710b1a 0x1c0028d910d7e 0x38419a81dd0662))))))))) (q (q (q (q (q (q (q (q (w 0x10645a64d73872a 0x1f543f987fd1af7 0x5942bd8d730ffb 0x15ec3fe4d73872a) (w 0x1afa3fec39502ca 0x21e46c88d879b72 0xe545188d730ffa 0x15ac0de88548ffb)) (q (w 0x388401880c69ae7 0x9ac3c7809904fe 0xe5c114823f04d2 0x1fba018c00902fe) (w 0x362e5e587cd128e 0x214c018883102ca 0x15042c6858f0ad6 0x28c43fe82e50af6))) (q (q (w 0xc60ea81d90d52 0x31723c3c78708a5 0x386c13886c318d2 0x3bec0b281d903aa) (w 0x107462f47fd8d7e 0xf642a7854b0a7e 0x10643918a1f07be 0x259c2f58b3e883b)) (q (w 0x1af43618b2f049a 0x107623d841c8bd7 0x70c39d8a330ea9 0x113c2644a31838a) (w 0x1a9a62fc53f0362 0x3125abc33316ae 0xe5a6c9c09d005a 0xdb44ac4da59ffa)))) (q (q (q (w 0x64400f815a9b6b 0x64601680c7018a 0x36e65698b1f02c1 0xaea259c4b301fd) (w 0x31a215dc1d703b2 0x3faa6e1c23f055a 0x18e44fb4dc586d2 0x379e13d83209bbf)) (q (w 0x35ae1708d6b0729 0xa5a6f9c2711b51 0xbba307c2990c1e 0x148c4d142ef81d6) (w 0x37e674e88531347 0x9a413889f1175d 0x1b3e17b86ce9bff 0x3906126863713ed))) (q (q (w 0x409a72ac1bf1c51 0x196c61a4eab8562 0x76433f8c88986b 0x1c6e108871a9d87) (w 0x521fbc31507ed 0x4bc642408b8116 0x3b1e33c86bd0caa 0x4bc1708c850ca9)) (q (w 0x180e20c86029ddf 0x6b40d7811302cd 0x19646a5848c82cf 0x9342d74ef5872a) (w 0x224c6d94ef78726 0x3bee6bd879e9127 0x1c02780d0250505 0x256c06884950096))))) (q (q (q (q (w 0x6b40088fb11406 0x16141fc816b0356 0x8bc4594a038b0e 0x6b41c580490022) (w 0x13c43834f0b8356 0x86c7fe4f0d89d6 0x3cd61e383c51e3f 0x3413082ff1165)) (q (w 0xefc0658137041e 0x2fba006c1af0272 0x18e405540cb8b5a 0x3c9452a420f8d86) (w 0x31a217fc74d0fda 0x11ec5d687cf193e 0x190c323865b08e6 0x1846e487ed0b4a))) (q (q (w 0x2416287f50b62 0x1f946008393103a 0x22ce0fb8a8b03f2 0x7ac459823f1f2d) (w 0xd4c48287ce94ab 0xc343e187f7065a 0x355c76180090cb6 0x76c12587671912)) (q (w 0x2954126823f050a 0x22ce0fb81eb1166 0x1f3a482c1f71515 0x251c29d83d716ee) (w 0x1df43f6855319f6 0x39c004817d11be 0x5943fc87e503ba 0x16c43fa81f7120a)))) (q (q (q (w 0x237e459881d03f2 0x365c14f82ad05f1 0x224217cc23f0efa 0x410463487c3053e) (w 0x8fc3be88df0d86 0x37ac004805905f2 0x1fe40fb89051f72 0x16417c83311166)) (q (w 0x22cc3fc8deb0012 0xbe60fb89051f72 0x4bc3fb8d9b1501 0xd5418683590f86) (w 0x154c556877d0ff2 0x36640ed88770012 0x22cc3fc81eb05f2 0x7dc4828fb90efa))) (q (q (w 0x21de6ce8dc685f3 0x1f3a448c2f90665 0x5943478419169a 0x18e431b8a8b0fda) (w 0x1c001891d0fea 0x1f0a459c2f90dd2 0xa7c43488df877e 0xb6419b88b3052e)) (q (w 0xbe41258891066a 0x334c6e18dec9167 0xb6443482350d86 0x241617c89d705f2) (w 0x3b124ebcdcb1b3d 0x1f0c44882f9066e 0x10ac5584a55920a 0x181435486430602)))))) (q (q (q (q (q (w 0x30bc2d283bb0c02 0x81c1df87e5054e 0x1fb42d98d991856 0x2954114824d047e) (w 0x1fd4717809d0e9a 0xb9400482d9058a 0xcdc48287c31166 0xbe448e87f71122)) (q (w 0x18e44878d9e854f 0xbe448e82a70c6e 0x313c14a442b858a 0x8fc1cb89d702ca) (w 0xa9c31c86370856 0xb6416282f9123a 0xe5c54a874c854f 0xefc14f8295013a))) (q (q (w 0x8fc19b89050f86 0x2244153836303b6 0x22cc172800905b2 0xa9e17c833505f2) (w 0x11c006c00d0775 0x1f0c0d781ab05f3 0xa5412580a08857 0x6bc27d80810f9e)) (q (w 0xca419b81010856 0xd6c10d82a7064e 0x1b740ed87670fee 0x22ce1258c969123) (w 0x2843e784fb0855 0x1fdc44883551166 0xc9c19483370202 0x378c36e8767054e)))) (q (q (q (w 0xca411f83928653 0x3282193c2a7064e 0x24f2194c2a70202 0x2c1c0fc8bbb0b5e) (w 0x3022448c24b049a 0xa9c1258327051e 0x1f0c1a9842a9167 0x10ae3b387cf09f6)) (q (w 0x302c43481210252 0x40414d832f05b2 0xa9c193824b0fee 0x10aa459c3291166) (w 0x2408e8877065a 0x1fdc08088b303ee 0xca415383270496 0x10ae20e87ce865b))) (q (q (w 0x302c5cc81290ff2 0xcb4148832f05b2 0x92c3f688910fea 0xa9c194824d047e) (w 0x13a44704291864e 0xca61ee85a5131e 0xb9c5838bbb0cb1 0x22c43f283290fea)) (q (w 0xc9c15381010c72 0x2944004432d8522 0xc9c1538db11122 0x1f940fc8e5290ef) (w 0xc9c15381010652 0x1fd42d984b90522 0x1f3c3f6832d10ee 0x22148c2a71272))))) (q (q (q (q (w 0x18dc1268a5108fe 0x3282148c291054e 0xa4415381010496 0x1edc1a187a88523) (w 0xc9e75081da854f 0xe32194c1790f65 0xab4716432d859e 0x17ca23fc6c31a3a)) (q (w 0xe740e94877881a 0x23c48a86d10712 0x6ac0d6810d0226 0xe7c75381ac9123) (w 0xef40898339067e 0x1b32459c1af077e 0x69c1d38389073a 0xc7c7328f1491c3))) (q (q (w 0x238648a88e10356 0xe7c19f808f012a 0x22ce1de83bf1166 0x22440e882611e15) (w 0x7460d5810d1166 0x83418e83830775 0x12a40d148918412 0x243e4aa846a920b)) (q (w 0x25562b581b70b39 0x275e35e8967167d 0x26c5ff85b1195d 0x294646b824d0566) (w 0x3cd252ac0e71ef5 0x23c2540c3c5060a 0x23c60ac815d081e 0x2a2e0af80b102b9)))) (q (q (q (w 0x2d2a54ac05d1ab9 0xe5a28ec51d0a46 0x10346e04aad80b2 0xb9c5d885f307a2) (w 0x2294618440d85b2 0x14243be4ab18d86 0x1e3a5a6c7f90a13 0x2eb670c8b778522)) (q (w 0x35025ddc3dd1859 0xa447834c098876 0x3041358254985f 0x327e2b38b32992f) (w 0x1d124edc43513b5 0x131267dc749131e 0x1f6a6a0c98f0fce 0x129c2474d9d82d2))) (q (q (w 0x68c10080fc894f 0x28e61288a389b83 0x176a6e3c24504e9 0x1b0c63c8dcb89ba) (w 0x1f0c7bc83bc9bc7 0x2e4425386a49bdb 0x38b679287da894f 0xe5a4c1c4091305)) (q (w 0x3b161288e53918e 0x1ac28f4f0b8d86 0x7e44f3406b8006 0xb6417386e914b2) (w 0xb646f0833293cf 0x374c75e4a59975a 0x2eb41738a59064a 0x1eec2bd822a94b3))))))) (q (q (q (q (q (q (w 0xa7c706878e9bc3 0x29645e38f769c1b 0x251c3e549e793ce 0x11fc5d047dd8fba) (w 0xd6c5d68cb294b3 0x296652c82d903b6 0x22659c24d1f3d 0x285443c8ebd9b02)) (q (w 0x76a52cca590662 0x11fe1ad835508fe 0x2e8278ac5a50c01 0x3c9a23fca5908fe) (w 0x150452ccd57056a 0x1cd279dc6bf1e73 0xdc68388fb066e 0x3cec34288fb06ba))) (q (q (w 0x23ee56a86bb0d7e 0xac40f5835b19a5 0xcbc79c88d486b7 0x1adc6974d0786aa) (w 0x72407080d90622 0x2416d893f0662 0x15c0d1896c81b3 0x16c46e488c70afa)) (q (w 0x1b0c35e8679061e 0x65c09d81c892db 0xcc44b686b70622 0x4ec7df88d48277) (w 0xc2460783308277 0x3643a6813b2036 0x341c0fb81f9050a 0x3b641aa8d57056a)))) (q (q (q (w 0x36647d8ad503b6 0xa6409dc0811385 0x23ec06c82ad04da 0x3663fb847f0d86) (w 0x2b8a0cbc35b03b5 0x29640cb431185ba 0x6e4823435b8f1e 0xd6c2a388a32032)) (q (w 0x209a1adc78f01b2 0x151c52c48fb8202 0x3640cb835b0f72 0x408a0cbc47f0f1e) (w 0x161423f82ad200e 0x3640cb87b90a8e 0x31d21adc47f0f1e 0x7e419282430b5e))) (q (q (w 0x7643618cd90532 0xcdc1ae8791055a 0x3a4415680d90786 0x65e3c7819706b6) (w 0x65a1adc2ad1629 0x65e3ed835b04ee 0x1b0c30884150add 0xa146bb8d9e86b7)) (q (w 0x35a46ab85b101b2 0x3054162830905ba 0x65c36183330662 0x1eca06cc3550fb6) (w 0x40423f8285900a 0x2b540ed40d981b2 0x348206cc0d9032e 0x1e3a0cbc21306a2))))) (q (q (q (q (w 0x51423f80d91f4e 0xcc21a8c0d90f1e 0x1eea0c1c1010306 0x3df43ae877314c2) (w 0x1e462a38f9a8adf 0x1e3c39f86391e79 0x25b604080990112 0x76a52cc0890e7d)) (q (w 0x212256ac215115e 0x30ac647484986ca 0x7e431c8c790006 0x76c0f58aa6991f) (w 0x34be0de8b809a0f 0x2c525f8c1c517e1 0x335467c4d69856e 0x335616e8e891b8a))) (q (q (w 0x22720c1c1830355 0xd5423f8d39139a 0x10321aacd5705b2 0x2c544958d951766) (w 0xd7c820440d86be 0x24ae5d68332913b 0x9c48e4bb386be 0x848274d398052)) (q (w 0x22c42e68c6e9aaf 0x360419a85771a96 0x24aa2e6c2e7000a 0x19426cac1f106c6) (w 0xd5c49f4dc58ce2 0x2f7e31c8bde927f 0x2fa26e4c7091d79 0x142fc4be98c72)))) (q (q (q (w 0x3a461e790768bf3 0x1aa659cdf31965 0xf44759406b83aa 0x3ace07590749be7) (w 0x6426a2c57b1a89 0x15ec48c41918366 0x195e32b8ef49233 0x1e4a487c3d1121d)) (q (w 0x2bac51c479383aa 0x175c49389ae9473 0x17a40f983630666 0x93431b829895d7) (w 0x3bd634680aa9d7b 0x243a59bc359166d 0xabc3c9490f87a6 0x82e092820a8f27))) (q (q (w 0x58a46dc08111b5 0x12ac35e4f39839a 0x12ae33885e707aa 0x39f2303c1170c0d) (w 0x6d479a4f3b853e 0x6f42cd4f439a9a 0xd461a882349ea7 0x15ec0de8a310ee9)) (q (w 0x1d14530873a9463 0x5b45184f618e72 0x2a245184f6392d2 0x70c7b18f609463) (w 0x8d42bd81c5037a 0x40f43c74f6186a2 0x20e27b1c0810132 0x3d8404c878f1a1a)))))) (q (q (q (q (q (w 0x3d8404c878f10ba 0x343614f8c029073 0x105420c8b410fe1 0x3e4c23d853f0d92) (w 0x59416290371f2a 0x15ec1cb83930f1e 0xab41ae8c71046a 0xf1c1e2881d04e2)) (q (w 0x3b641a88bf51e6a 0x3d8476c86ff1ec2 0x1bfe7b083c486bb 0x14fc29c81651c71) (w 0x2a6e54d87669c73 0x1eae3a28be10f55 0x20e43d5888b1535 0xd461ae83510af6))) (q (q (w 0x1bfa1aeca890ef9 0x3d841a88d0b13fe 0xd7c0cb4235846a 0xf0a0cbc1d7046a) (w 0x2e0411a43518572 0x17a46f88b728dff 0x65e0cb823506be 0x1eae1e48ed903b6)) (q (w 0x18ea41ccb150469 0xd7c3d5488b852a 0x24bc4f847ab846a 0x34746b48d210786) (w 0x2ecc1af81d903aa 0x18e449949ff846a 0x2e8c59b82dd124e 0xd7c1998cf903ae)))) (q (q (q (w 0xea40c14927846a 0x1df43d987f918b2 0x1bfc0de823506be 0x1bfe1238bee8753) (w 0x24ac0fc90170f1d 0xa7c11a835f0752 0x227420649339072 0xea649983a9046a)) (q (w 0x2cdc0ed8d1d16fd 0x8d41af8b6d032e 0xe5c7de898c881b 0x19fc0ed8ffd1a3a) (w 0x10344958cd70426 0xea4697835f1072 0x171c353489d846a 0x1afc2c785970d8a))) (q (q (w 0x84c0fc81c5125e 0x8d41af892b1702 0x38322cbc89d0752 0x2fc415e493383ba) (w 0x165c0cb893313fe 0x1cdc4e649338752 0x1eac0ed867f124e 0x65c4998d1d03f2)) (q (w 0xea411a835f0b2e 0xea611a8b15113a 0x36464a892703b5 0x8d41af8d1d03f2) (w 0x20e420681970752 0x1f720cbc3a90aaa 0x15040b2881d028a 0xe5c0ed82710d7e))))) (q (q (q (q (w 0x1b1414683551ffa 0x24ac10983a908fe 0x65c41c823506be 0x1cf4379878c828b) (w 0x27346b481450f16 0x1afc63685d109ce 0x20741cb81db04e2 0xa341aa8ffd175a)) (q (w 0x84c1d4847f0d8a 0x8d441c835f1256 0x28e43824145832e 0x1afc0a2863b1682) (w 0x3ff40ed881d04e2 0x84c362828d06aa 0x20e40cb892b08fe 0x5161d4823506be))) (q (q (w 0x1a8a0cbc3a91741 0x22a4184890d10ee 0x34f40a2835f1836 0x33e40cb83a901b2) (w 0x2c520a2c2351766 0x34f40a28cd510d2 0x8d40cb83a901b2 0x36480983c2828b)) (q (w 0xd7c0a281970752 0x2a643e740d9846a 0x16403541458fca 0x8d641484b0832f) (w 0x8d2146c8290859 0x3e243de43558af6 0xea646488d686bf 0x319c1388fd71b99)))) (q (q (q (w 0x7bc12788c91106 0x2ed4536800903f2 0x16b424584d70ca6 0x10363618037129a) (w 0x35da1d4c3a9195d 0x2af42458009049e 0x1b0c0ec867b0cf2 0x320223fc5ad176a)) (q (w 0x32cc64880cb1c4a 0x16b40ed8ff10486 0x165e7858cae8aab 0xa622e8c63313f9) (w 0x19fe464867b9b9a 0x72c71080991f1d 0x1e3c06c822b12ae 0x3c2c2aa82ed0402))) (q (q (w 0x75413880071192 0x18cc23584dd0842 0x28dc1e888150262 0x27f42bd8ac51716) (w 0x138a115c6c307a6 0x23241f682991fee 0x9c41368bef0006 0x27f42428ac50c66)) (q (w 0xf4411586c307a6 0x394c5f7422b972e 0x23043d3446b8d86 0x1bce3f087ff0eda) (w 0x1cde3b088d30fbd 0x1e2e2a3873d8f36 0x8c0148e2f02bd 0x1e3609184e3003a)))))))) (q (q (q (q (q (q (w 0x1b0c3748e7518d1 0x1e3400487ab8496 0x15ec75986c30402 0x1bce3c586f28fbb) (w 0x1f74379904b0e79 0x15ec5c582c5181a 0x121432884b50cb6 0xf4451b8eb3158a)) (q (w 0x39b43de478b972e 0x1f223eec7e10f5a 0x151c3b690391b42 0x22e241cd04b1dca) (w 0xfb401180290006 0x20e4100812509c6 0x1e2c06c82e70fba 0x2e5c1e8857b0d86))) (q (q (w 0x196c51b82c51716 0x2b1411584850ca2 0x7e44cb8d6e8f17 0x8045c586c3024a) (w 0xdda3eec78b0af6 0x22e404f8a8b0446 0x280c3c148398baa 0x223c72e48778f72)) (q (w 0x2096412887715e2 0xfc0d988a31e42 0x7bc63b815f02ba 0x303400380e31072) (w 0x1b0c1008bb50fba 0x28dc1628b9707a2 0x194425a857b1716 0x1e2c562822b090a)))) (q (q (q (w 0x1bce379904a8fbb 0x2e2c51b8839858a 0x1214328865b0af6 0x40aa44ec7dd158a) (w 0x14c0d248a98b8a 0x39ea0c0c1850302 0x23063ee8ac51716 0x1e3c1aac09906a9)) (q (w 0x26c699837e91a7 0x378c36186d9182a 0x249e5da81f90012 0x1eda499c3a50f71) (w 0x16124a6c75b06a6 0x2304493878f1132 0x3b043ee878b1716 0x151c4994899913a))) (q (q (w 0x305410f837e9183 0x7e40048de31a3e 0x23043c78bb50db2 0x1f7444e8ec11132) (w 0x1e2c5c58ac50d86 0x15ec5c588388fbb 0x36456286510cb6 0x20e62428a370fba)) (q (w 0x57c0ae81bf007d 0x80472a8f269133 0x23060da885c913b 0x80446088a31139) (w 0x76c12b8bfe913b 0x20e41008869113a 0x1f7406c8c0d000e 0x8ac2428ac50af6))))) (q (q (q (q (w 0x6d40cf47dd8f16 0x352c39b90430eee 0x1eb406c8c0d0f36 0x20e44a087bc9073) (w 0x1f743f087ad02f2 0x2e2c51b82c5006e 0x121432884b50af6 0x42943bb47dd958a)) (q (w 0x1cdc1008bb51486 0xb143f087d90f36 0x1e2c115857b1716 0x2b1451b87dd05ce) (w 0x3cf479289e08e6f 0x31a40f7828b03b6 0x92c17386c30dd2 0x42943c1428b905a))) (q (q (w 0x2ed414587f31f0e 0x28dc3ee878b0456 0x1bca115c737158a 0xb9c39b822b0402) (w 0x1944162865b0fba 0x12145628a371716 0x418c836422b8af6 0x135c2ed8c1703de)) (q (w 0x15ec36189ed105a 0x28ba145c2e70456 0x1bce0f78be9043e 0x138a39bc6c31fd9) (w 0xf5432683e31726 0x1e2e01b86c30d7a 0x1f762838a5b0f41 0x20e63ee8c450f49)))) (q (q (q (w 0x1f742a490a50f01 0x196c3b388390f1e 0xf3c40a84d70ca2 0xb9c09586c30f16) (w 0x412c145822b05d6 0x194434d84e28517 0x132c32686a48fbb 0x305c6e183750fba)) (q (w 0x2a5c0ed86c30ba6 0x227617582e70256 0x227426b8dc51699 0x20b41ea90630e6e) (w 0x1b0c1458a971576 0xfc3c4428b8456 0x418c7b88a450e6f 0x174c598882d09ba))) (q (q (w 0x1b0c55d857b0402 0x1e2654b81db0a32 0x29147b8803f1e71 0x80468e86c320c6) (w 0x1e2434e800903b6 0x1b0c55d82eb0ca2 0x15ec1458a970a32 0x291444b87368f13)) (q (w 0x13644168dc320c6 0x2aec28c81db0f12 0x80411586c3152e 0x31aa39bc57b0516) (w 0x40844f686bf04e2 0x370c44b81cd18ee 0x1b0c83186e9148a 0x15ec100822b006e)))))) (q (q (q (q (q (w 0x1cdc145882d03b6 0x1b0c14582010de6 0x87c5ff428b8af6 0xa2c3ed46f397d2) (w 0x3bc43b7428b8af6 0x31144b68a89035a 0x1d5239bc2e7006e 0x1cdc04c8ef31512)) (q (w 0xbac11580fd006e 0xf9c2ed81f503b6 0x2ed4100878f0d86 0x2822145c57b0516) (w 0x14ea39bc39502ca 0xe540b287371fca 0x1e266c886be8e6f 0x1e2432c84730e6d))) (q (q (w 0x91c0654737806e 0x1f6244ec6c3118e 0x227439b87d99412 0x8640ed839502ca) (w 0x11cc26b85d30bb6 0x15ec361828b0cb2 0x9c423784488517 0x9040298a87055e)) (q (w 0x3f2c67a8185182e 0x1d0c57787528e6f 0x3c944fa889d8e82 0xa6414f8927855e) (w 0x17620a805d1d16 0x305c02e813b00c9 0x8640ed800300e6 0x3e1202ec5db0ba6)))) (q (q (q (w 0x25c42e281790a8e 0x17400440659102 0x1cdc4408bb512ca 0x1364329869d0662) (w 0x76c1158abb07aa 0x135c2ed85d30432 0xdc14586590916 0x1e3a02ec6c30af6)) (q (w 0x1964239805d00ca 0x239c76a405d8516 0x30ac00d8faf0396 0x24100878f0786) (w 0x107c114824304d2 0x1746878d05086a 0x2aec1ea86530d3a 0x174c10c81db0456))) (q (q (w 0x196424584d70bb6 0x176361857b0516 0x10ec1218dc10eed 0x343c682862b06b6) (w 0x1eb43f081790fb2 0xf54198873700ba 0x15ec55d88810d3a 0x11cc145822b006e)) (q (w 0x76c329848b09b2 0x135c2ed85d30432 0x1fb202ec6c30cb2 0x2cbc23987b31436) (w 0x8640ed805d1902 0x196426b85d30bb6 0x17614580370d86 0x33340d180c120ad))))) (q (q (q (w 0x92402b888304e2 0x19668788c71192 0x69402c80c1039d 0x9cc66688d30346) (w 0x15ec100803704e2 0x385c13a407381b2 0xdc03981a300be 0x774469806f0f1e)) (q (w 0x8ac07e860900ca 0x7cc0ed81fd0012 0x176c0fc82010f1e 0x135c2e9848b05da) (w 0x15ec01b828b00ba 0xcac3c540658d86 0x754361862d1ade 0x1ce01b86710d7e))) (q (q (w 0x176c34e84dd0665 0x1a9a124c6c30baa 0x174a1adc4d10b92 0xc941ad841f8fba) (w 0x194436182490656 0x7cc6e583328493 0x1a2c03981db1f66 0x17411586c30492)) (q (w 0x1d9a039c0650ca2 0x1bcc3c7873d1072 0x396c35f424984ae 0x76c112815f0492) (w 0x1754338865b058a 0x174e56c83d51666 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,3246919721736663646218),(10,35737349513230),(24,5132029053672563771808156218745005),(27,16309264599),(45,8707673947492133757067),(46,73450766955286901938356402),(50,73450766955286901938610356),(53,53199119357152700186869899),(57,73450766955286901938380980),(67,9664061455),(69,35737349513233),(80,7932924208295196278922),(81,117659959230615),(85,9150621010532305518689),(101,8966176092743833829514),(107,8523220017002955939900),(108,1581239),(109,990879889489027212),(123,8117409665079062012051),(141,25993897478173524536410118),(151,134156727574675),(152,9298253517067185127626),(157,1523855),(162,126458199146510),(166,990911227583766667),(168,36558171682005433899783182154179158156),(179,224853819105294),(180,117657945514073),(192,8117405149934226931858),(193,828762940777127962),(200,534852967607865303783185719431),(201,123160269078702),(202,6899906536868590977174),(203,53199119357154349924098187),(212,1745010705),(229,4543774792309250267780996622565512),(232,3947895998188907462682),(233,222104838832168),(240,15717659162145441464860687),(242,4611951761045328355370),(256,123160269013145),(261,75264118782209098832527513),(263,9150661521487938240609),(277,8966135555948604465332),(278,32340684347767820887670790),(282,1053965470590533646),(292,22655884880275685584613058624767526524709369708594),(306,59927343505434),(307,563016478707163165),(317,130845172359183),(322,1523734),(325,73450766955286901938413748),(326,1053944577855815694),(328,12550856879),(339,9150449853946866901047),(341,1918682085339255078928),(349,105565264421038),(351,105564995960976),(352,8634112159971199967296),(363,102264245534735),(369,1099011913835520147),(375,1089987120515678387),(380,26598766360467848302870543),(381,414378999305945094),(382,68725651284021),(383,15704653921),(392,1094475326912929942),(403,1013416030574543001),(404,1523739),(406,517946396431958042),(424,106115221495953),(426,8634080647422957289519),(429,75264155671193647698084007),(430,1277966),(431,1053965470993186880),(435,828762948696744074),(444,1116998273120780440),(446,1116994424628682904),(466,483375),(467,213858702778378),(468,8781708649255543365801),(469,12215238808),(486,34457559077345613054541842),(507,891353099860532900090033365032),(509,463924643125338182),(512,7416487435122425118868),(515,1135044011537080521),(518,73753441172585123491274927),(526,68727195131991),(527,5050921702107968311140683632656534),(533,117656133722219),(534,1053944577855815738),(537,1269782),(540,1071985919098724522),(546,126456051392551),(558,75264561364439886183399599),(561,378343605217148943),(562,1058442681200550027),(565,1058470172212813994),(567,15034097808),(568,544999333096513592),(571,34759827421229969580310534),(575,5030644245775778653231108641431727),(579,8191327264458348617875),(588,112434676557185976996626482),(590,1134990677303287855),(595,1121529362283692178),(597,9335174031210549403860),(598,8228090131721684828175),(599,481917599077490714),(600,1053965470590533690),(601,995394484165582994),(606,53332488675354),(615,4381495706021814894946548746158214),(618,1071953479747092526),(634,9150593969141251276858),(640,69520097636370898410143791),(644,15704752253),(647,1139534415615697111),(654,1139539913442271385),(655,435805674616520401644369838214),(659,1121523314298642585),(660,1117015867454570701),(661,8597191663976556691608),(662,614086269754220192650973413528),(682,614091710400100373837368385704),(683,869290946692645017),(684,1837537373954220104),(685,100066027552782),(686,999917324843294803),(687,138550948528252),(694,139103053611165),(695,9298122889033457795128),(696,463901001544753174),(697,75264598406561666725937320),(698,1094477525533655194),(699,133603213631642),(715,1058470172212813999),(732,8523238035800989048982),(734,824194469963718682),(738,138550948364315),(742,1094506113641406611),(744,9298230999068712730796),(745,6985393051295086916390141412066548122747128818283302885058986907964440714),(754,2029367053930761338907),(757,626468692498543533470875304111),(760,554658800196141051985079140488),(764,8486344547653704138899),(765,68726657867805),(766,757653760826863226768471777298),(769,7248633898),(771,56630687973431),(775,71939572589096243238879400),(785,4021867631414115401768),(786,1639378441399263276),(799,4612203982967640916019),(811,8966135554849025515698),(818,757657087291571744494617780242),(821,36272091640011414164799540),(822,112434676561689027270869044),(823,134704335314994),(829,76171108344370892744507534),(831,76171108344370892744507531),(834,1117027414004564148),(839,73148498588876296307228806),(840,589328978649876424612765630598),(864,74962440810696296556298390),(867,213856219643910),(868,563016481592983602),(869,1139531659721982002),(870,213308745809960),(871,34456636623030742931537938),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,2269453),(876,1044962122311065775),(877,152283568488454),(878,101717107900569),(879,112434676557185976996888658),(880,8302034751044568981649),(881,220455571390504),(882,218258695880776),(883,3285347),(884,1004405532986228875),(887,1139547611365736648),(888,3186995),(891,3350835),(893,8966176068551893524630),(895,8670987650767372263562),(896,3099395317538511470598),(897,3285357),(898,14832722058),(899,224306009833544),(900,133603213631627),(904,130307833077937),(905,8929296118144344219787),(908,563016480384884796),(909,3874275662226906292268),(912,224851335962634),(913,47834259341382),(914,963856092365185052),(916,76171477090065447249969249),(921,58830785011792),(922,134698295296056),(926,9150593966942228054066),(939,1094492919300546707),(962,819750799357165583),(963,1053968771003842574),(964,1139531664554606765),(965,344406966321056587715037903919908218364054),(966,39548914407453328377836146605748813959),(968,68725987008571),(969,589312355587743259894876323974),(972,117659959230487),(981,69521462717971249627226246),(1011,1089997560506671187),(1022,1139533316036714669),(1024,1277969),(1025,136354475475033),(1026,483350),(1027,12550815771),(1028,123157785346075),(1029,1094503917638443206),(1030,119311441690777),(1031,824256599686439062),(1032,100617260703894),(1033,100615380738099),(1034,9150657044280013029574),(1035,1058448728514674830),(1036,1523759),(1037,828762948495417479),(1038,133603213631658),(1039,10469777501),(1040,105563585749051),(1041,828762948696744083),(1042,623992509044666593961065586780),(1043,12483526678),(1044,483342),(1045,481917598943272974),(1046,1094477525801844870),(1047,544971292731129894),(1048,842273746907775115),(1049,623996742166720263963106812087),(1050,109962371203209),(1051,999917328803635350),(1053,12550815758),(1054,837753097467387918),(1055,837771247731761298),(1056,139104596893867),(1057,68723839295544),(1058,725165861937872960),(1059,1121523864993988761),(1060,1121523865665069209),(1061,1139547611231568050),(1062,102816283852946),(1063,106114751733806),(1064,3099395317540793450536),(1065,139103322218696),(1066,1139531664957218976),(1067,106115288629401),(1068,8781690611216795689130),(1069,71937727887666724293689483),(1070,106114617548960),(1071,1040432131183337622),(1072,9150593984536427307062),(1073,1121530462063755417),(1074,9187573042176412975271),(1075,9150593972441799458873),(1076,106114953126063),(1077,213310893555784),(1078,869296444989079705),(1079,71937986182620551390273670),(1080,1139547611231617208),(1081,15973753047),(1082,869297544769192109),(1083,9297996768450534187100),(1084,12550815883),(1085,842269349062525062),(1086,8670811988390934077609),(1087,1062978718233223343),(1088,1139547611231699122),(1089,1094504467595583658),(1090,8781690611216795689102),(1091,1139547611231748312),(1092,123708011520153),(1093,72241951834125271987175566),(1094,1040432130981970062),(1095,1134992872366907451),(1096,2398342472200115019817),(1097,8929278079547182940186),(1098,121508115734677),(1099,116560246309013),(1100,4381495708741934918596408827347078),(1101,8781492448984833335435),(1102,9298023806542314602512),(1103,842274297670213779),(1104,102266997989527),(1105,138553498763357),(1106,138554371612844),(1107,481918149437284378),(1108,1135035761441079388),(1109,100609676402705),(1110,6494024117452704669832),(1111,102816753819802),(1112,16040878255),(1113,35738087776304),(1114,544999333096259609),(1115,455616342022563348727372857480),(1116,71939720181062681064751242),(1117,1116998270905163831),(1118,9150639005139001606187),(1119,463901001343385614),(1120,869290946961055897),(1121,1035881796203896879),(1122,563013732344274973),(1123,1071985919098314891),(1124,1071985919098216587),(1125,66524816007216),(1126,9298194926833534427207),(1127,1117027414004408500),(1128,30790016974873),(1129,8634080647422957437084),(1130,139102986346675),(1131,1058448728514699406),(1132,517946946456313882),(1133,8781438401940410212367),(1134,463901551636135983),(1135,12885360688),(1136,160950038792278780000107315206),(1137,1139547609688015048),(1138,79169199677487),(1139,95667175825457),(1140,15503966230),(1141,83568722632727),(1142,7084252354570109820987),(1143,1089973926376087722),(1144,66800678634040638034854036),(1145,864790646137094288),(1146,134704738697416),(1147,123709622509772),(1148,136904298930380),(1149,12483526807),(1150,1116998273120706712),(1151,8781713134162331394112),(1152,8965959889170965151878),(1153,9298280542513307254996),(1154,8117526775161846710412),(1155,1837521980254421017),(1156,1121530463070650568),(1157,1121515067424448672),(1158,1121515066753458342),(1159,999917878827950237),(1160,8486326530506415587462),(1161,73148535446313658018480273),(1162,17833685210871661313736710),(1163,6383294111765882896523),(1164,8302003221998886633617),(1165,9150454355355659141272),(1166,1094477526070509718),(1167,1013431976446238880),(1168,869295895233290412),(1169,56628540203050),(1170,15503966254),(1171,5111642645316888080567667448692784),(1172,1013431976714641568),(1173,102816686727334),(1174,75264155680200296123195561),(1175,1067450430144184464),(1176,133605831188693),(1178,136905573990569),(1179,794701),(1180,118209782145162),(1181,5838684185),(1182,1094498968359362743),(1183,100617461899411),(1185,563016481593032760),(1186,68725986967626),(1187,63228093325338),(1188,378343605217148934),(1189,1071983718934585510),(1190,9150422813657874776121),(1191,9187491980683735875734),(1192,68723839270941),(1193,126455515504777),(1194,9335065933272942092441),(1196,106115221397657),(1197,6174621755),(1198,3210107309380807507974),(1199,123709622419609),(1200,7181402141),(1201,7181451306),(1202,8523206506205483950226),(1203,134702725243050),(1204,213009),(1205,3959660566),(1207,68725986902042),(1208,385050),(1209,1099011914909311159),(1210,8781708621766947348646),(1211,106114751537198),(1212,237590),(1213,180241),(1214,101708516966422),(1215,48384350666807),(1216,5838921754),(1217,128108138733771),(1218,517972787932618802),(1219,126456052408367),(1220,8928908745346887721017),(1221,14831853656),(1223,56630755123222),(1224,68725987016733),(1225,71939757254709658328088714),(1226,117657945956491),(1228,100616656593031),(1229,1067482319538315442),(1230,1071953480082833430),(1231,8781717661405217898669),(1232,8966176068551625236614),(1233,1013431975439179921),(1234,5838921742),(1235,8486502191785355919560),(1236,5838954521),(1237,4564091871487704361947860422541448),(1238,109413756493959),(1239,1121523865061089449),(1240,9187577553475373555912),(1241,1121520017039089872),(1242,623996742240588306150480822446),(1243,8486331036855090659496),(1244,3959832618),(1245,6174687291),(1246,56630755123282),(1247,1067476821644869837),(1248,824256049930616982),(1249,1523726),(1250,116010826260627),(1251,8523413698177427456135),(1252,9187550532427432263849),(1253,1121529913046130869),(1254,15772475614),(1255,47832514355250),(1256,8966176093294126874824),(1257,8781695141208057888968),(1258,4027015210),(1259,9335142493365686681770),(1260,16913375373),(1261,1090000316467355818),(1262,3099395317540994605071),(1263,9298226487218318581908),(1264,8389402704),(1265,1071953480082743435),(1266,128108541313191),(1267,76171514118675878886400139),(1268,5756032705081943482384),(1269,1121529911972389045),(1270,9298276039463033012434),(1271,73148646198845033249505318),(1272,139104933011692),(1273,8389402712),(1274,5369315345),(1275,8781492448434741321784),(1276,1013432526269063352),(1277,5369282577),(1278,1071986469458690252),(1280,1094503917571096746),(1281,53332488445981),(1282,8929287110393790283914),(1283,1058448728111038479),(1285,128101225758808),(1286,63228093325341),(1287,1116992773347090480),(1288,237585),(1289,999917878961111057),(1290,101167352135815),(1291,9187577560622870315190),(1292,8302025739450220486801),(1293,7181320251),(1294,35738087784477),(1295,7181402194),(1296,7181402171),(1297,1099011914909532372),(1298,36573880323514957748928556),(1299,1053945129088696492),(1300,1035943925054292115),(1301,842270997323333770),(1302,13624254602),(1303,601710797078850408706309668998),(1304,1013432524658188302),(1305,5838675985),(1306,5838921757),(1307,133605831123122),(1308,1090000867967852683),(1309,224855966466058),(1310,1842040971433844776),(1311,50582501416989),(1312,3210111812980367835146),(1313,8389484573),(1315,76171477315273469722001586),(1316,1040432681274515591),(1317,195164521971718),(1318,1013431975707648145),(1319,12953321529),(1320,8929282580403937681553),(1321,48384350715926),(1322,98416760938639),(1323,139104933011676),(1324,100065222246415),(1325,544999332492271641),(1326,139102986576077),(1327,9335115480016877265119),(1328,5838708761),(1329,8597223194669492920498),(1330,10133651470),(1331,5838921745),(1332,95667175825468),(1333,4543774792309250173201555955736712),(1335,83571004416057),(1336,8302025743848535761049),(1337,48384350715929),(1338,8929174493463661822102),(1339,517964539514535942),(1340,3691200537),(1341,136902151184556),(1342,98414076256338),(1343,842236909710966871),(1344,106114885968032),(1345,9298230999068712870090),(1346,1094504467595583709),(1347,8781442908838840983698),(1348,237582),(1349,65288783350142316842197135),(1350,3911169165215450349574),(1351,1013431976244961424),(1352,116004383023126),(1353,65288746488181016082055303),(1354,14027415695),(1355,9187519004481060266153),(1356,56630687957006),(1358,16912228440),(1359,9187451394952519974969),(1360,8389279773),(1361,842257796472168470),(1362,12549775387),(1363,71939720181063231424790694),(1364,66498742309027761852973196),(1365,110016824859400576166346795),(1366,102815746875531),(1367,8191327264454120013898),(1368,9298217483321827008684),(1369,1121496924475957398),(1370,8781690634857772146863),(1371,8929224049554385174726),(1372,9187451429043555442842),(1373,9187550532427432255689),(1374,76171477315286115515269330),(1375,48384350699527),(1376,1121529913046163637),(1377,1094504467595583690),(1378,1139544311555875029),(1379,1139531660124684344),(1380,106115221586095),(1381,6241755206),(1382,106114684526737),(1383,222108463186019),(1384,5436432410),(1385,1237018),(1386,842274846687944858),(1387,13623754766),(1388,1071983720075436198),(1389,9335146996966924705946),(1390,3099395317538511511558),(1391,8781713157805590683851),(1392,9150679564477508681926),(1393,824258249557745814),(1394,8523395679932774531207),(1395,968390481809039495),(1396,102815746990219),(1397,1121523315976364201),(1398,63229099958331),(1399,68723839295536),(1400,4612231007314788229180),(1401,1094503917570973871),(1402,129205167038618),(1403,1089993170044461257),(1404,8929264585249633525961),(1405,999917878961209370),(1406,94012271190042),(1407,14899601514),(1408,13060817284972170494034),(1409,1237006),(1410,999917878962176014),(1411,1094477526137757862),(1412,534854176828936409132123234440),(1413,9335043359741414219801),(1414,68725986951197),(1415,12415672380),(1416,32038452888361113923944458),(1417,1094503914617938054),(1419,71939646596776408078729384),(1420,8929061901822569136274),(1421,9187519002281500024982),(1422,1040432681274704047),(1423,12415672368),(1424,130853696225295),(1425,14563418192),(1426,8523395679932774801543),(1427,8781695141208057913558),(1428,1121502421899804825),(1429,68725986951245),(1430,133050571571215),(1431,139103993299117),(1432,1121523865061171353),(1433,139102986543277),(1434,70126036470390186383564864),(1436,5050894465311299362994449282572462),(1437,139104932823221),(1438,139103993299149),(1439,1089973926376145066),(1440,1090000867967975594),(1441,517961787648368651),(1442,842273746773524627),(1443,1121529912375042229),(1444,102816619602074),(1445,1139539913442230472),(1446,16913350812),(1447,1121520016703463627),(1448,76171514204267913521299656),(1449,8929237560353267286214),(1450,1139547609687752872),(1451,75264192524140601371189414),(1452,6510272537),(1453,63228831531095),(1454,14362239059),(1455,824256598410534972),(1456,3691225113),(1457,1121529911972421813),(1458,68727597441077),(1459,53199119357155448965939336),(1460,9664061466),(1461,15503966267),(1463,139104597401773),(1464,1121530462131069129),(1466,563016481593065532),(1467,12550856750),(1468,123160135016604),(1469,544992186337779753),(1470,1269774),(1471,599232499111769452597506064552),(1473,106113610752145),(1474,309521281802277595749064212552),(1475,8966117537701804040339),(1476,1121529913046376658),(1478,5838954551),(1479,1094477525197996179),(1480,133055471313042),(1482,1121523315305160857),(1483,133605831155925),(1484,9335169527061232910508),(1485,63227824889878),(1486,63227824889926),(1487,1094477524124123270),(1489,1139547609419415733),(1490,136901614207129),(1491,76473745668181519452856504),(1492,139104530170037),(1493,1121523315305357481),(1494,12550856855),(1495,1089973926577488042),(1496,9298280542513306992820),(1499,111611974123661),(1500,9150454355355390812312),(1501,63228831522838),(1502,102816082509963),(1503,1013428126947156118),(1504,1116998272919207993),(1505,102262299353139),(1506,68727597703193),(1507,102815948316811),(1508,8781438344758691323930),(1509,7181402138),(1510,136343804387383),(1511,6510313489),(1512,224854087524358),(1513,1747432393037717551),(1514,27179311110),(1515,123709890822301),(1516,8302034751047790559389),(1517,35738087759897),(1518,1819489987075645487),(1519,1040428282691068039),(1520,483345),(1521,129205167055002),(1522,1094503917571219669),(1523,119311374639250),(1525,133603213615274),(1526,8781708649256617066634),(1527,1058470172212674698),(1529,106115020095641),(1530,106114483224721),(1531,133603213394067),(1532,139102986313901),(1533,128106460790951),(1534,126456320278550),(1535,1040428282691272873),(1536,12550750355),(1537,91812442529806),(1538,1103514961828012178),(1539,8191327264457341853834),(1540,111611974221965),(1541,98416425255046),(1542,8966135548799832473746),(1543,1237009),(1544,8486502191235264069766),(1545,9150233614644098236432),(1546,1040432681274695830),(1547,71939609680754869359984774),(1548,9335065933273478963345),(1550,1139544861177446556),(1551,522480784532529207),(1552,517946396499173414),(1553,1139547061408858291),(1554,1049460773398061206),(1555,26391433494545),(1556,13691871379),(1557,1071983720074961031),(1558,63227757641750),(1559,12550856726),(1560,1071986469458690257),(1561,1121517817747382456),(1562,1103445137805860914),(1563,9187482952041386860713),(1564,1139547611231772898),(1565,581901642305997168734142685359),(1566,8523238035800989048979),(1567,136349106503695),(1568,16913268824),(1569,385046),(1570,3691372569),(1571,76473524266718039268647133),(1572,463901001410535438),(1573,56630687907854),(1574,48384350765111),(1575,1171482),(1576,5838921775),(1577,5369315375),(1578,1116992773616238712),(1579,9335110969817562489005),(1580,12483526683),(1581,4827785482279452340122483097518254),(1582,1425434),(1583,47834258948118),(1584,126449676271630),(1585,164378196393990),(1586,17531121683048928624328710),(1587,55012618834602977764950150),(1588,1071959527463968938),(1589,1071959527463968941),(1591,73450729886136376067539078),(1592,1139547061408858292),(1593,824256600088977543),(1594,9298276039463032791218),(1596,8781690634858845749382),(1597,8966189605742276296870),(1598,1035945574924869696),(1599,1094492919233421465),(1600,9298276039463032750258),(1601,1071958427885191337),(1602,121510397894802),(1603,9335151482422194176171),(1604,139104597393580),(1605,139104597393579),(1606,130307833036971),(1607,69823804974938738677637293),(1608,1139539913509036205),(1609,102816082665626),(1610,15772401839),(1611,4746598883509989897574609851596936),(1612,55919534564749182701256838),(1613,864793393237590071),(1614,9150287705671201398812),(1615,139103322087597),(1616,12550750230),(1617,7181303878),(1618,7181303822),(1619,73450730043779953600913542),(1620,1121523314097250473),(1621,968374537145409671),(1622,55616380669045303061651592),(1623,1058470169796796554),(1624,1058473471284658342),(1625,1058470169796796589),(1626,76170628670472686065156252),(1627,8486321992267675230262),(1628,73450582433783175621877915),(1629,74961924229805188339589286),(1630,8781708621217057087630),(1631,1121502421899878560),(1632,1013431976714305625),(1633,1013432525933666450),(1634,67103352950441142543122578),(1635,8523413698176957669511),(1636,8781442908838773792903),(1637,123709286916241),(1639,1071953480082710663),(1640,1004399485672153223),(1641,8228076619823022727334),(1644,8228117150570334437518),(1645,134702725259445),(1646,1067475718978773158),(1647,7181221935),(1648,8781704123665549222057),(1649,134705611301043),(1650,8117490718327281238161),(1651,136902151110825),(1652,1094503917571219657),(1653,1121523315976298665),(1654,963886882651439303),(1655,544999332425162777),(1656,56221839824645732097507474),(1657,1121524415823773900),(1659,497712046973484638866670493838),(1661,8486466123397393989648),(1662,9150422813659485626426),(1663,9150404799260976144438),(1664,517964540521439261),(1665,136355079921832),(1667,589330187723301519778324537516),(1668,102816283287577),(1670,97317986623502),(1671,1094503917571096749),(1672,468430991934283823),(1673,14295900304),(1674,1094443435437858875),(1675,15033565272),(1676,8597218688323234226386),(1677,1094503367748239538),(1678,106115221545133),(1679,1071953480082833547),(1681,1013431976714764369),(1682,792729752825061391),(1683,1035937327380496551),(1684,9335151508264073207980),(1685,14831730714),(1686,65289927187896921448718471),(1688,76472675432724834878128272),(1689,1071984816164249742),(1690,136904298733721),(1691,9298212957725321977899),(1692,1094484123408851079),(1693,8634098642579275219111),(1694,15503966383),(1695,136902150979737),(1696,1089997559567147030),(1697,3154329622),(1698,1013428127618662560),(1699,900812294585450633),(1700,8965959894120512315530),(1701,133605830647955),(1702,106115020071065),(1703,136902150955161),(1704,1139547061408850093),(1705,73146875099735434166681735),(1706,517972787999858726),(1707,1094477526070321287),(1708,1134986279256858705),(1709,71939831077705953421156518),(1710,14027415690),(1711,1139544310817661106),(1712,11207565354),(1713,106114953126033),(1714,1135033558256771143),(1715,391858802280054798),(1717,1094498968627798197),(1718,864770296446795814),(1719,9150657044280012767398),(1720,1103480874954039442),(1721,1139534413736288413),(1722,1094475876803190950),(1723,9298230999068712468650),(1724,995358745406431261),(1725,63229099958298),(1726,8228072111824878878862),(1727,85772310077578),(1728,12550594707),(1729,8265136729060617158800),(1730,102816283811987),(1731,9335115474514553749642),(1732,968375087236792473),(1733,1089999767046160410),(1734,102816619380883),(1735,63779392733271),(1737,62870636662092568835793031),(1738,1121499123834757255),(1739,56524108186546687029100686),(1740,842273747646120104),(1741,138554706436213),(1742,123159664853081),(1743,9298276038913814216754),(1745,136902151102633),(1746,842272098244427930),(1747,9150548930945954291766),(1748,129205167063215),(1749,1841985993033531402),(1750,9335169496821240537242),(1751,5792971277609987088524),(1752,1094477526137757831),(1753,1053947871424413722),(1754,106114214764697),(1755,544998782669103126),(1756,65287897906419076631494682),(1757,70730720759141332610760839),(1758,76473708779200820555489452),(1759,136903225057464),(1761,1071962826737049773),(1762,1139547611231699154),(1763,8707705472689860870283),(1764,1094477526070386822),(1766,9298230999068712509610),(1767,534854176644378894203255701640),(1768,1040432681274720431),(1769,8523238036351483216022),(1770,601709892007997355495731306649),(1771,1013416031379914905),(1772,1013416030842986649),(1773,71939609680763665520124038),(1774,64684246648835860362362935),(1775,8523238031402807599160),(1776,8228112648614000984111),(1778,139104530211029),(1779,8780902410904737595407),(1780,824254950418882710),(1781,102816082665619),(1782,138551351279664),(1783,1237135),(1784,1139547611231748280),(1785,9187573049875746185429),(1786,1013431972486389905),(1787,66498447125093785481150608),(1788,1139534415682281617),(1789,963872585039691799),(1790,1053942373731975182),(1791,76473745411448850015985837),(1792,842273747645841542),(1793,4966629423),(1794,47832514355238),(1795,32439284244505),(1796,8781447412438468468878),(1797,1139544311555645621),(1799,35738154885145),(1800,265742617134940179),(1801,9298276038912471400504),(1802,118207768879242),(1804,1237039),(1805,130304208887976),(1806,222654258888719),(1807,32989308665885),(1808,105562780344367),(1809,864792845160399020),(1811,515041091202301341315915432076),(1812,106114617442449),(1813,123708011569297),(1814,15033565265),(1815,71937986182618902122774670),(1816,1099011913835569335),(1817,8966158069546815512711),(1818,117659959230490),(1819,8744797145060078903469),(1820,720662261437972554),(1821,8781442908838773768327),(1822,3154329617),(1823,601710797078850408706309669009),(1824,1058448728513847352),(1825,8486466160789045043374),(1826,8120967241),(1827,6863017558368784269427),(1828,8781695141208057888977),(1829,102816485163155),(1830,74962182506741865060286606),(1831,11289920815357093109783),(1832,824257699600760999),(1834,106114617385105),(1835,842259452384067718),(1836,102816619405459),(1839,8781708649254805168267),(1840,8523413698179507732623),(1841,8781474434586323828871),(1842,213858971246598),(1843,1121530462734844057),(1844,131407344877615),(1845,14160846907),(1846,68723839295538),(1847,270248417060904986),(1848,1094498968627724434),(1849,131407546204387),(1851,91812912316438),(1852,1094443435437817915),(1853,1135043455740936289),(1854,1071953480082833423),(1855,4827792911429812183138106617438374),(1856,869292046606901401),(1857,106114617417881),(1858,869291488797147158),(1859,123708011643037),(1860,1121529912375124149),(1861,71938207521027039251513483),(1862,68727262158908),(1863,4381530368342877992108297727049862),(1864,999917328266371207),(1865,1071953480082866235),(1866,274752016621166614),(1867,544999330344738857),(1868,53331817357341),(1869,8302034749395301539980),(1870,1013431976714248337),(1871,11878801464),(1872,123708011618457),(1873,3691102215),(1874,16624648692778191305195530),(1875,2176950012070290743302),(1876,481918149437308975),(1877,106114617516185),(1878,265738769448411174),(1879,1053939631262097546),(1880,950361788171845811),(1882,3154460710),(1883,1089998668676251814),(1884,73451025250240728497700998),(1885,1071985917487882413),(1886,1058448728581857422),(1887,1094498968694833299),(1888,1094498968694874259),(1889,139104932937909),(1890,1071985919098577035),(1891,9335146993666779160754),(1892,117661167575191),(1893,74960485190085164005523606),(1894,4219216619129252624088776238530696),(1895,94019451748399),(1896,15053083652733704405030),(1897,614085967522769794793001386134),(1899,8929061902373466005673),(1901,8302034751047857315985),(1902,9187491980680044454033),(1903,128108541304966),(1904,9150404801458388541468),(1905,563016481593024562),(1906,1135043453593067613),(1907,102808095744022),(1908,47832447180817),(1909,1094477526070435974),(1910,102816082534539),(1911,9003105604190109917365),(1914,8486502173637977514081),(1915,1035952721415782575),(1916,842274297670418578),(1917,8633895944856009097242),(1918,129205166882955),(1919,63779392643122),(1920,1053944570540507150),(1921,34456525915544701768908806),(1922,34456525915544701768949770),(1923,1425430),(1924,819750799357165594),(1925,1058470172212813963),(1926,1837521980254511180),(1927,62871559003796005113151628),(1928,102816283992090),(1929,1121530459982667868),(1930,517973337956999210),(1931,102815948292142),(1932,9187573052623585460403),(1933,1134986279256858716),(1934,76170591646349909124391009),(1935,101716906614955),(1936,9298276008122253246514),(1937,66526963794007),(1938,9664471121),(1939,9664471132),(1940,12483526670),(1941,136345952157783),(1942,918831641232777354),(1943,15704047630),(1944,1425423),(1945,544983388030165042),(1946,106114953076896),(1947,123154966773782),(1949,1071952929722081295),(1950,8781492448434943303822),(1951,117659959230511),(1952,117659959410840),(1953,106114348982425),(1954,6715299437806151417880),(1955,6715299437806151417870),(1956,5838856217),(1957,8781474434036165386382),(1958,9150548933144977547322),(1959,1139547609419391129),(1960,9335174031210079502548),(1961,8302034753247350628509),(1962,75263602025642968384438417),(1963,73450582433781526690152601),(1964,53332220239894),(1965,12214525999),(1966,9150404794861318774800),(1967,66524816048183),(1969,1071985915743019023),(1970,1135012665723846720),(1971,5369282607),(1972,106114483200145),(1973,385053),(1974,1134986277444886544),(1975,1277999),(1976,134702188167317),(1977,105563585773582),(1978,105563585773615),(1979,1425564),(1980,138548934615101),(1982,138548934615096),(1983,1277979),(1984,12550750222),(1985,1425467),(1987,7181443101),(1989,102815746982026),(1990,10402054158),(1991,6752183906659150979086),(1992,15435751495),(1994,1089954680358494234),(1995,6899906536868456636566),(1996,136904768684089),(1997,53332488675387),(1998,3959660558),(2000,1135009370880311383),(2001,100609676410927),(2002,16040943662),(2003,123157785346095),(2004,8191327264458147504329),(2005,12483526703),(2006,12483674268),(2008,6510190618),(2012,102814874558598),(2013,8117346603139205382289),(2014,10470252679),(2016,6899861494274374975636),(2017,5050775608256341763066708629995534),(2020,134702188298408),(2021,12483518599),(2022,102266795638811),(2023,4381495706021261492624337325392006),(2024,828762947153240211),(2025,139101979648157),(2026,8302034746649475285145),(2028,9150449853405433594033),(2029,1121529912375025817),(2030,133603213615258),(2031,136902151078048),(2032,1035930174715650106),(2033,14315236386890255310895),(2034,1135035756072149085),(2035,9003105606937009922230),(2036,9003105606937009897652),(2039,9150679564477508722886),(2041,58827831918639),(2042,864776896872423488),(2043,1425559),(2044,94012204007450),(2045,534854175943384603354314457224),(2046,98967926169768),(2047,128105185681579),(2048,517972784979566639),(2052,14563803233),(2054,63229100089386),(2056,68726658179131),(2058,8966090515553142882451),(2061,139104597393589),(2063,65288156192370657376403591),(2066,128655343083563),(2068,138550948364302),(2070,999917878961627271),(2071,1139547609419407541),(2072,954862089062776981),(2073,1179670),(2074,3691192337),(2076,9298275989428407902297),(2077,1053965464550211643),(2079,1116976280136294497),(2081,133599051866141),(2082,9150593950447473426488),(2084,138548935098415),(2085,136349643186268),(2086,54407565547911714012545164),(2088,1523886),(2089,69521425950599285541626006),(2090,1135043461780275256),(2093,15033139288),(2094,3959873561),(2097,842272097640358027),(2098,66498041350774506225090708),(2100,73448995856160250357997706),(2101,130856917516441),(2102,9298276029012974436449),(2103,6174679099),(2105,98410049232921),(2108,53332488445978),(2109,15704227899),(2113,544992183451983894),(2115,105562780327978),(2116,65289927079803932852248712),(2118,14967038048),(2122,1008889885857603610),(2124,106114617417873),(2126,12215058479),(2128,864776897543503936),(2130,1094477525533565062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2550710 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c1118b3303b5 0x17542ed83d509a2 0xdc2bd86c315b2 0x38c06e80070456) (w 0x1741458073181a 0x9222e9c0650ca2 0x7bc10082530196 0x2ccc3c5424983aa)) (q (w 0x19c42e9824903b6 0xb1411580370af6 0x38c00386510cb6 0xa2c0328073181a) (w 0x1b0c20f424980ba 0x204451828c84a7 0xa3c0568274883f 0xe1c3d940ad813e))) (q (q (w 0x228c4dc842c851f 0xa64114826b0346 0x15ec01b86c3015a 0xa640d1841e815b) (w 0xf1c0568e1b04e6 0x15ec3618375055a 0xeea056c1ff006e 0x228c21687c3111e)) (q (w 0x182603d81a28ba7 0x15ec0568b310ba6 0x32a056c337006e 0xd6c05685d38486) (w 0x2b626881ff0b92 0xa3c216888f06bd 0x8a479a819d1146 0xabc2248297016a)))) (q (q (q (w 0x337445c809f00f2 0x108c01b857b0d86 0x1e3c3048354816b 0x421a05ac037016a) (w 0x2941e180410396 0x8a413482010f1e 0x343c06585d31306 0x2b42ea869d016a)) (q (w 0x2aec0ed83d504a6 0x38c12489ed152e 0x140038d4b01ba 0x1943288073181a) (w 0x1b0c145805d058a 0x140202ec22b0af6 0x388404c80659052 0x2fbc78588c914d6))) (q (q (w 0x27f41388e1b0786 0x17cc1e78dbf0822 0x1e3c10086c303aa 0x1f5c491879a80e7) (w 0x1dc4ec89fc815b 0x87c04c8fc2816b 0x35dc0ed8229044a 0x174361878f00e6)) (q (w 0x1ce50b869d0af6 0x1ecc065d05d0ecd 0x41743d641cb8f42 0x94e3cd82498ec2) (w 0x76c145c2430c1d 0x1b0c7ff8dcc851f 0xa3e361828e86b7 0xd7e7b88ebf01fd))))) (q (q (q (q (w 0x34cc04085971385 0x174039835b051e 0x10ec30840738d86 0x37321adc6c3088e) (w 0x94a211c6c31e3e 0x108c35388472012 0x1b0c6e68ffd0566 0x72a211c5970af6)) (q (w 0x72a216c597108e 0x108c147842d06e6 0x35da211c05d0b2e 0x17436181d5130e) (w 0x72a216c4230f1e 0x76c123857b0402 0x2fbc78581ca8877 0x108c100842d0876))) (q (q (w 0x41b2039c57b00e6 0x2b42e8835b0346 0x8a4123838f01fa 0x165c5f782010f1e) (w 0x27b47f4848b1e16 0x1b0c0398c810d16 0x15ec02e822b006e 0x91c6ca81da80e7)) (q (w 0x25cc5f78009136a 0x1e3c40c8f0b05ce 0x1cc760805d0456 0x76c121867a815b) (w 0x3ca408080811afa 0x165c03986c3104e 0x231c0c24423815a 0x73c05a81a2885b)))) (q (q (q (w 0x15ec07e8423033e 0x3b04216822b006e 0x36405685970d86 0x19fc5f740b580e6) (w 0x37a40ed82430847 0x1cc05680b5024a 0x1b0c21140738d86 0x2d60408f28815b)) (q (w 0x108e24582eb0cb1 0x414221dc2131381 0x6040cf44499a0e 0x140602c81848303) (w 0x165e45c82410539 0x175619584d90cb1 0x1e3a304c29f11bd 0x18ae0fb82291d6a))) (q (q (w 0x34722cbc6c30b2d 0x27a33dc20106e2 0x3afa33fc005000e 0xe5a379c0fd01ba) (w 0x29e43d047379e6a 0x634480478b8ece 0x1f767b685868fb3 0xf0a17ac2f51e05)) (q (w 0x12541e647e1842a 0x251429e83f901aa 0x24dc2a389f313c2 0x18f43f687f90832) (w 0x1ce03984b9211a 0x3563f690110ff1 0x1cc1e6c0370d79 0x8040928de8892b)))))) (q (q (q (q (q (w 0x10ec22448398af6 0x209a464c1d50d86 0x341c15981cf1a62 0x23240808c430f1e) (w 0x15ec03980370d86 0x20e437981d501b2 0x68c1aa48c98456 0x1e3c10186f31f96)) (q (w 0x15ec36182990402 0x9cc70d805d0456 0xdc0ed86bf04e2 0x3b2a101c0731192) (w 0x4ec14c82030402 0x386c06c857b0d86 0x295c0ed86bf04e2 0x80e03988c9006e))) (q (q (w 0x4042ea8d5b1e0d 0x76c35f82710406 0x1cc01b86c31192 0xa9e15387948407) (w 0xd563d08bcd0f85 0xca434a85e103a1 0x1f943d087c30fee 0x5e40e845d58f66)) (q (w 0xd542ea87ec8de7 0x3fa4338805d0cb6 0x8022eac0730406 0x207c3c582ff2132) (w 0x1ecc3ed907b0652 0x80e2bd82030baa 0x24822eac5491405 0x80c0e582011922)))) (q (q (q (w 0x76a464c57b00e6 0x72c100836d1922 0x15ec03982031192 0x13f47d889dc86db) (w 0x20a440286970a06 0x1ecc3d087f70652 0xdb47f4865b06aa 0x35f21b6c57b0fb6)) (q (w 0x1e3c464c0810202 0x1ecc1d28829100a 0x24866be878e9203 0x27f4314890103b5) (w 0xdc1b68b3d0d86 0xdc52b80730406 0xdc52b420380e6 0x2a1a480c07306db))) (q (q (w 0xe6c0bf80591c12 0x56c04e81cc9247 0x240f680330056 0x1b0c1af89230496) (w 0x136410184230456 0x80424a864d09ae 0x313c01549238af6 0xe540f6803302ca)) (q (w 0x135c26c8923214a 0x1934101857b0402 0x36d442644d7892a 0x1934101842309ae) (w 0x5943c544d7892a 0x41143fb4923872a 0x80c26b89229267 0x247226bc4950c9a))))) (q (q (q (q (w 0x125432684d7101e 0x28ba24ac20309b2 0x1b0c100814b0f1a 0x52e32c82030af6) (w 0x18c226bc6c31c7d 0xc1f683cf1e16 0x15ec0a589328f1b 0xcdc328865b1202)) (q (w 0x8041e383788297 0x20b40118e2f0296 0x1742bd86c30f1a 0x80c49e86591202) (w 0xcdc2bd89328297 0x194432d81231202 0x108c004814b09c6 0x804095480f8406))) (q (q (w 0x138c40780030dd2 0x86c10a86bf0296 0x108c03980370af6 0x80c24a893d03aa) (w 0x196441682028297 0x80409187ab101f 0x125449e805d0af6 0x23443b349238406)) (q (w 0xb141e18bc10f42 0x248c0a589010cb2 0x24ce1018495127a 0x3fdc66c8bc111bd) (w 0x9400f8933053e 0x24f421189230256 0x248e4808203092a 0x20b401186091c75)))) (q (q (q (w 0x1afc36181d50f1a 0x1cc01b8ac91782 0x2404101893d0cb2 0x248c271814b00ba) (w 0x23743ac4609892a 0x22d43d248dd8ec6 0x1cf45e088dd11a2 0x189c57389a08e7b)) (q (w 0x1afc101822b08d6 0x3e0245ac03700e6 0xf0c3c680991d5e 0x1e3c35f88b50e7a) (w 0x1cc01b857b0c12 0x196c32c82c503aa 0x2404101893d0ca2 0x248c271814b00ba))) (q (q (w 0x232c3fb4609892a 0xa6c14f87a10f86 0x1e3441680290046 0x24f40ea80370d7e) (w 0x80456486c300ba 0x248c271857b0c12 0x240424a86590296 0x1eaa0a5c0730406)) (q (w 0x203a24ac17f1f7a 0x1a5c3fb46098996 0x7340ac83370f1b 0xcc0f6802b013a) (w 0x134c274857b0c12 0xd7c480865b09a2 0xe5c125822b0ca2 0x52c265893d092a))))))) (q (q (q (q (q (q (w 0x566101805d0846 0xa1e04082871f01 0x89c1c781530345 0x111c2f7828718d2) (w 0xcc0f6802b101a 0x3aac0ac8eed0c12 0x134c480805d0a2e 0x52c265865909a2)) (q (w 0x80c01b80730d7e 0xf3c31841598d86 0x1b0c1d481590a5e 0x2404101822b0af6) (w 0x1cc35f814b03aa 0x2f043c64159806e 0x41c2b842878402 0x1a5c3d287e90ed6))) (q (q (w 0x13a414383c3066e 0x24f4328865b058a 0x19643c7805d0406 0x24040ac82010996) (w 0x9fa143c14b0af6 0x8a44d0802b0102 0x1e3c0ea863108d6 0x103c1438213053e)) (q (w 0x564100852f079e 0x134c26886590d7e 0xdc2bd814b0996 0x240410180730456) (w 0x5665fc81da8297 0xf0c35e865b0e79 0xb14173837b0f1e 0x8ac3c481da8457)))) (q (q (q (w 0x183a0acc20102b2 0x8fc17386bf04e2 0x52c0ac81db0f12 0x17403982031202) (w 0x17601b857b0d86 0x1ce2c389691ed9 0x10642c389f51ed9 0x1f6c79280728297)) (q (w 0x1b0c63581db055e 0x192c35e81db0af6 0xe5c0b2803700ba 0x14c516861480e7) (w 0x1cc62e415984e6 0x64a039c39702ca 0x76c2bd8073047e 0x132c32a407385ce))) (q (q (w 0x3cd41c942038d3e 0xe540b28f108457 0x138a039c1db00e6 0x173c004848b11f6) (w 0x72466c8e8b17be 0xf1c040837b0406 0x364361828d1a3a 0x16bc0ed82ad00e6)) (q (w 0x80e2bd88a300ba 0x405213fc57b0cf5 0x217474580090286 0x347405a81db0d86) (w 0x16bc03985cf03f6 0xa6a143c05d03b6 0x143452340b5816a 0xa1c05a428d8996))))) (q (q (q (q (w 0x76c15680730d86 0x76c101827f051a 0x1d2c5108740816b 0x35644fa4203979e) (w 0x3f942a38f6d0832 0x2d484c82038406 0x16b414740b580e6 0x9fc05a87da84ff)) (q (w 0x1740ed857b055a 0x3da410140b581b2 0xa1e7d383a50962 0xd7e414883d0f29) (w 0x8043c7809901b2 0x2d6039857b016a 0x1eb2207c57b083d 0x138c27485852076))) (q (q (w 0x16bc2078cd90b9e 0x193c0ed82ad04fe 0x1cc17680e300ba 0x15ec45180b501b2) (w 0xa1a071c0731f5a 0xa64210878f0c2a 0xf04135827300f6 0x67c0d190650cfe)) (q (w 0x39c06e80e31ed2 0x1b0c05a82ed000e 0x1cc0ed80370af6 0x50c27140b581b2) (w 0xf541bd815507c6 0x192433b85af0786 0x295c314862d04e2 0x2d442a86bf0d7a)))) (q (q (q (w 0x1740ed803701b2 0x4f40d18f28816b 0x2a1c04d846f0826 0x138c040811f0012) (w 0xa642e185cf03f6 0x192433b880d07aa 0x18b470d827319ba 0x80436186bf0d7a)) (q (w 0x76c2d780730af6 0xdc5fc803700ba 0x2244e140e383b6 0x1fca0a1c89d027b) (w 0xabc0a1414b8296 0x27840a54155853e 0x220a5c7db1e4a 0x1d406d81a113c6))) (q (q (w 0x52c5ef8b4d0366 0x210a143c1550b5e 0x1b0c143440f8686 0x2d410080e3006e) (w 0x15ec02e81db00e6 0x9c435f814281c7 0x38c13f829f055e 0x76c01b857b0402)) (q (w 0x38e05a807300ba 0x52a0a1c15503b5 0x50e0a1814b84fe 0x1942d682031f4d) (w 0x1740a1878f0132 0x1962bd80b500e6 0x1cc0a1c09906bd 0x52c3c7420381c6)))))) (q (q (q (q (q (w 0x15ec032829f0406 0x1cc4e1406580ba 0x80e1d18e0e8297 0x1fb2143c9630fe5) (w 0x1f6c14387b32022 0x52c04082990452 0x1cc2d1857b0d86 0x1940ed82af04fe)) (q (w 0x50c3c7406580ba 0x38c03980650297 0xdc59785ae80cb 0xa1e2838ac684ff) (w 0xa1c3db905d0f49 0x7444488604850f 0x1dac20c88cb02f2 0x1d943ae87590eb6))) (q (q (w 0x168c13f85ad050e 0x1740ed8a571782 0x1cc05a80e300ca 0x15ec0718253006e) (w 0x2c74783406580e6 0x1afc31482710b5e 0x1af432583310202 0x38e01b8a5711fa)) (q (w 0x2243c782af0ea5 0x2bbc3fc42538132 0x249c3c7427f853e 0x105413f8de10f7a) (w 0x3d8c361829f1d76 0x12e43d986c31052 0x16bc071857b04ff 0x264442878e850f)))) (q (q (q (w 0x2bbc414829f0102 0x39f40d6441f8d86 0x1e3c0bc81f902aa 0x12e4361841f1bc2) (w 0x38c14387f90f66 0x54c0d1823481c7 0x2413583e709c6 0x1ae40aa8d1f052e)) (q (w 0x193c17480810a02 0x217c60a85970c96 0x1b0c2d68e3703f2 0x4942bd8201006e) (w 0x55413f85ae82ab 0x1cc05a80e30af6 0x8d602e806503b6 0x8d213fc2af08c9))) (q (q (w 0x38c0aa85af165e 0x76c03980b500ca 0xcd2032c05d006e 0x7ac7a5893920d2) (w 0x3322039c0650d86 0x1afa05ac2b30d86 0xdc36182970c16 0x38e03282b300ba)) (q (w 0x3ca40aac11f1959 0x1afc3058298846b 0x1b0c0e582350102 0x85c05a8009006e) (w 0x1cc02e80e3042a 0x36a403282b308ca 0x2e3a071c0650566 0x1eca10bc24d1f72))))) (q (q (q (q (w 0x1fe47bc8da91cf2 0x6cc84442358f86 0x8d410b81cb0072 0x1fe42a3858509d2) (w 0x24039857b0fb6 0x1941598465016a 0x2f843d4407381c6 0x4f43a640b58e86)) (q (w 0x192c305839301c7 0x17401b86bd0d7e 0x3d943de413d80e6 0x8d60b28be2842f) (w 0x22441489690f5a 0x2df45f142878e8e 0x1d4c04488290f72 0x15ec039828713c2))) (q (q (w 0x86c583413d827a 0x4f2143c1eb10fa 0x1ce2bd80731c5a 0x4f62c489e12071) (w 0x107e2bd80730325 0x19440880731fed 0xb9c40c446f883e 0x1cc3c7841f08de)) (q (w 0x10ec48e844880e7 0x16bc0f981d50d86 0x107e032805d00e6 0x88c68f8b0720a1) (w 0x137449c85d9043e 0x19436181f3083e 0x107e02e80730b5e 0x1a9a224cc9b0f2d)))) (q (q (q (w 0x11be2f48ca909a2 0x12563ad86f30ec9 0x1254258d05d0f65 0x19410384490f42) (w 0x1cfa224c41f00e6 0xa6c14f82b31826 0x12564e180810112 0x1ea441488db0169)) (q (w 0x33840f7846f092a 0x15ec36184490402 0x17403985af00ca 0x207c2c24449883e) (w 0x219c56387de892b 0x138c274828d092a 0x89c24581550b82 0x2f7c01c84d70012))) (q (q (w 0x112420f80370af6 0x1940f78d1f1c2a 0x1b0c02e80730b5e 0xa360e688b682ab) (w 0x57c0c6864f0729 0x345c2748d2d09c6 0x19fc1f38033051a 0xa6c70a8155013e)) (q (w 0x11242bd86c31a3e 0x19403985af03de 0x1f640e6403380ba 0x1374268816102be) (w 0x87415985d91b76 0x15ec3618033043e 0x16bc03281ef0892 0x3fd2019c05d00e6)))))))) (q (q (q (q (q (q (q (w 0x1f6c5e0904b077e 0xa7c10f8dbb214a 0x16bc0f78449083e 0xcc02e806500e6) (w 0x4f43ed41558af6 0x334427186490d7a 0x347c14d809f07ce 0x15ec3618e2d02aa)) (q (w 0x1cc2d781ef006e 0xce019805d00ca 0xa6c0aac0811075 0x1b0c15984d7031b) (w 0x1cc2d781ef0892 0x345a0e6c05d00ca 0x15ec0e6803309d2 0x204416883a8067))) (q (q (w 0x88c7178d1f1b76 0x112436180330436 0x1cc2d7806503de 0x554717403380ba) (w 0x112436181ef08de 0x32a426889350c96 0xcc03280730b5e 0x15ec20f819300ba)) (q (w 0x1af43258a268067 0x55650381ae80e7 0x1b0c2d78d3b1cfd 0x3aac100419383aa) (w 0x73601980650af6 0x72e01980d90396 0x1af435f864b1335 0x72e02e80370396)))) (q (q (q (w 0x192c1588d3b0319 0xdc36186bd00e6 0x72c019806503aa 0xac40c9407380ba) (w 0x1740e580730296 0x73401980d900ca 0x161c1a88e2c80bb 0x151c825836f0a8e)) (q (w 0x15ec0328033039a 0x2b3202ec05d0ff2 0x2d843bb8f370572 0x1743cd8761020e) (w 0x19401980d9039a 0x136432a40338af6 0xb746e8885f061a 0x5dc782405d8066))) (q (q (w 0x41740d5831f035e 0x1af43ff4065820e 0x19d433c87fe80e7 0x1d4c0dc87828297) (w 0x1714083896912f2 0x14645b1876d078a 0x3a241b487a70996 0x1920c6c03306da)) (q (w 0x196179863d0692 0x228c5e78e550ea5 0x1943b682011a9a 0x63403986bd0f4e) (w 0x423401980370af6 0x6fc4518f1a80cb 0x40e452d40739a9a 0x1e9c1e280730eda))))) (q (q (q (q (w 0x19d418686790296 0xcc2bd80650cb6 0x6e48364065a11a 0x1aa481f830d078a) (w 0x353478e40738cea 0x1aa4846857b00e6 0xcc18683c500ca 0x6362a3904a80e7)) (q (w 0x63474484e913e5 0x636032908d0066 0x4be170812f1099 0x3ca40d3844b12dd) (w 0x42340e5c587104e 0x353409786a91146 0x63403280330af6 0x228c0e5406580e6))) (q (q (w 0x1ce846857b0d52 0x2132097c1cb10ed 0xcc17086550916 0x132c26c815e831b) (w 0x228c03988768397 0x15ec84680370d7a 0x19e46f64073831a 0xa7c032803300e6)) (q (w 0x228c793908c80e7 0x5c14d418d8af6 0xf3200bc6c30036 0x6e019818d0cf2) (w 0xa64125850910ed 0x16bc5ef80090136 0x934097418d9146 0x75c361840d0c1e)))) (q (q (q (w 0x1cc100908d0066 0x7362bd83cd1146 0x876019848b05c5 0x423436181cd0319) (w 0x6c039857b0402 0x20920c6c21d079a 0x72c016800908ca 0xb8418383051e42)) (q (w 0x6343298651058a 0x804032908d0066 0xf34451801b00e6 0x218a0c6c21d0af6) (w 0x636019818d06d6 0x138c54585cf0535 0x122c211811f0b5e 0x1cc361812f109a))) (q (q (w 0xc3c18683090036 0x804451858509d2 0x15ec019818d0cf2 0x81414d412fa11a) (w 0x38540af8a8b005a 0x13a4097847f08ca 0xc3c33c88a30b0a 0x6c0c68675061a)) (q (w 0x75c361820100e6 0x6e2bd908d0066 0x254462a85070eb9 0x2f042c29039193a) (w 0x228c00d8065211a 0xcc01b8ba90af6 0x132c58786a480e7 0x1cc01986750caa)))))) (q (q (q (q (q (w 0x4bc1828f12825f 0x228c0198675211a 0x4be2bd807306da 0x223c3b883af0f71) (w 0x634170884c831b 0x19d410e836d025e 0x1dca039c03300e6 0x1cc3cb875d16c2)) (q (w 0x50a00dc0650036 0xcc17082770402 0x34543ca40738af6 0x50e417812f8f4e) (w 0x1ea410b854720dd 0x34543db41cb8f92 0x50e0e581430ffe 0x1e9c2e28a790ed9))) (q (q (w 0x218c35284e913e6 0x194846857b0286 0xc2416280371752 0x50e019830505c2) (w 0x7361af827b141d 0x85e4658aef0f6d 0x20a470a8a8b0e81 0xa7c13d8d1f0536)) (q (w 0x13a435281cd042e 0x1b0c4f089f308c2 0x1e3c1848305060e 0x72c0a181dd00e6) (w 0xdc0198ba905c2 0x1ce2bd908d00ca 0x1ee4814827b1165 0x72c0a186c300e6)))) (q (q (q (w 0xdc0198ba905c2 0x4bc032857b211a 0xcc5d482e10396 0x15ec8468065006e) (w 0x161c225853c80e7 0x1fe20a1c1ad025f 0xe540b281430a8e 0xdc0198ba900e6)) (q (w 0x8740c04143a11a 0x6cc4358e450296 0x1db47b683a701f2 0x41740d58969011e) (w 0x1e9c2e287b92052 0x50c2a385430a8a 0xdc019801b1752 0xca429d401ba11a))) (q (q (w 0x1c6a0a5c65508e6 0x13f434a8263144a 0x1edc49b86af042e 0x1ea43ca87b9054e) (w 0xbcc32d867520de 0x52c2c2858707f2 0xdc5d480730036 0x50c019908d00ca)) (q (w 0x6543158eea8037 0xcd40ee81d903ae 0xcc00d82dd09b2 0x2474f846480cb) (w 0x20a404c878f1956 0xcdc2458c7f09ea 0xcc418686530b5e 0x132c5a382dd09b2))))) (q (q (q (q (w 0x1ce2bd801b0066 0x160434b86ad0ff1 0x1cc77283bb027a 0xc3435e833718fe) (w 0xdc16e84d90662 0x6c01984cb168e 0x2f143ae4073a11a 0x423403987c90f8e)) (q (w 0x132c5a380d918fe 0x1364198830d0d7a 0xdc019801b05ba 0x1cc02e905080e7) (w 0x6040e780650036 0x31fc06c857b00ca 0x1364198830b0916 0xdc019801b05ba))) (q (q (w 0x1742d688d280cb 0x194426830d0ca6 0x6c16e84d90662 0x39ea02ec48b0066) (w 0x194426805d00e6 0x2d1c198830d0d7a 0xdc26584d90916 0xcc63f82dd211a)) (q (w 0x10cc0d1405d8036 0x24e473d882700d2 0x1d5c1988ef90202 0x27ac186830f0cf2) (w 0xb7463f805d0caa 0xdc019908d0036 0x184470d86188037 0x1dcc50887428067)))) (q (q (q (w 0x184202ec1b70382 0x167c36185a115be 0x191c162885e80cb 0x1ce31e85a30b62) (w 0xd5c49f881b0011 0x50e08b879c827b 0xca0a5c8f90d4d 0x285a0cac5ad1392)) (q (w 0xcc0e5c6751396 0x130c1ee8142839b 0x263c3df41cf898a 0x162422f8558842f) (w 0x98c366421d8b0a 0xeec10686b505fa 0x96c588428d877a 0xae61c48387009a))) (q (q (w 0x95638482551039 0x40c2171cdb11dd5 0xd460cf8395096a 0xc7a1afc293072d) (w 0x23dc76d436d8202 0x23d21c3ca4d1a8a 0xf362b58c191252 0x1682206c3651ccd)) (q (w 0x1e3a20fc5211b7e 0x1e6441344339c82 0x2d404489e88893 0x20a2237c8d91052) (w 0x11be0bc846f165a 0x1e8423782d71e51 0x10243778d0285af 0x150450f446f83aa))))))) (q (q (q (q (q (q (w 0x159c2b18cf288ff 0x11ec23f8bf8892b 0x5bc1cb87b088ff 0x11fc3bd894702ca) (w 0x2fe42a0856b04d2 0x9c44f887f488ff 0x2d4c3e7447f88fe 0x158c429840308fe)) (q (w 0x11fe5fc827113e2 0x132e3b78a3f0f29 0x132c68887e70a71 0x28e45bf87cf0f1e) (w 0x324452f8a05156e 0x214c2f384030b62 0x2d0435d84150d3a 0x7540ec85dd08fe))) (q (q (w 0x158c2b5854104d2 0x2fe413889f10ace 0x10645a087ee88ff 0x36447744cb882a) (w 0xefc3e244d184d2 0x9c44f8829f09a2 0x28fc3da44d1866e 0x1dfc35384cb09a2)) (q (w 0x2fe42b5854104d2 0x132e13889f108fe 0x196c6808c1f0edd 0x2fe42b585410d42) (w 0x26a43aa44d188fe 0x13444248bf90ad6 0x2fe42658d7908fe 0x2fe42a08a0c89a3)))) (q (q (q (w 0xe4c23d8a7c89af 0x15ac13484d70ee2 0x2fe423f86a10cb6 0x132e3e784cb09a2) (w 0x1f02268c3bf2141 0x3fdc34744d7877e 0x184c5028637000e 0x13662d8857b0ace)) (q (w 0x150426c84d109ad 0xf942cf83c10ad6 0x214c1ff833707c6 0x132c2bd8ab70d4e) (w 0x9c414f89f108fe 0x11fe5fc856304d2 0x2132265c1c310a9 0x2c240b1889701e6))) (q (q (w 0x584185815a89a3 0x13666c0884c89af 0x1dc226ec8ff0a79 0x5940b68179072e) (w 0x14403f826b035a 0x13d604085670ad6 0x5e43b888af1b49 0x141e10d816502da)) (q (w 0x135a284c8a11b9d 0x2042c5858f14ca 0x76c13884dc8a2f 0x141c28b8ffd077e) (w 0x13d4063829f0436 0x16342b585410d86 0x4ca26ec3370b1e 0x1c0ed8ffb06ae))))) (q (q (q (q (w 0x86c1378f2d0006 0x15ec26e80bf018a 0x16342b385630ad6 0x16c226ec58b0b1e) (w 0x1b0c30c82bb1ba2 0xc02a81330c62 0x2fc062807f1812 0x34343c742bb83b2)) (q (w 0x14404d832f018e 0x20400f80090266 0x1aec24686550576 0x2c24187889701e6) (w 0x15ec26e816302c2 0x16342b385630ad6 0x36e2028c58b0b1e 0x5b414f858b0b1e))) (q (q (w 0xaee2b5877d0f86 0x135c44b88950729 0x23ec0b044dd82b6 0x13d62b5858b0b1e) (w 0x145e16b884b06ed 0xd9442f8d1b0d09 0x9b442082430a2e 0xa6c14c821503b6)) (q (w 0x3fc06f813f0d86 0x145e2b1830b0ad6 0x1e3a297c56b1f55 0x56a28bc52f0a2e) (w 0x13d4284851711f6 0x1442c5858f0ac6 0x3dca27ac2bb0ad6 0x14263c780990ad6)))) (q (q (q (w 0x1e3c19b88e5077d 0x35fc56a45098a12 0x8fc12584d109ba 0x1344284829b0532) (w 0x158c36182bb09ea 0x15ac028858b0b1e 0x19fc6f78ffa8577 0x163c2c580510576)) (q (w 0x1d02028c56b0ac6 0x214c0b6803b12d2 0xaee028856b0ee2 0x1504414809505f5) (w 0x15ec3e783f102f2 0x2e7a15dc8530576 0x23c43538c71112a 0x37ac60085091c36))) (q (q (w 0x163c2b381db1b02 0x2401d84110b16 0xaec429803d006a 0x390464544d180a2) (w 0x57419b830d0a12 0x13440798d811802 0xaec2c5858f0012 0x14442980350076)) (q (w 0xc1409988f081e7 0x76442688971b32 0x20746a8803089a3 0x162c47886a70266) (w 0x76c12284b30822 0x163c01a800709a2 0xf42bd85630ace 0x14415d88530ad6)))))) (q (q (q (q (q (w 0x1b0c43785088063 0xf40ed80350076 0xee02882bb10a6 0xec477888706ed) (w 0x13440ed82450062 0x15ac2bd80f3000e 0x162c2c785670ac6 0xd4208803d0576)) (q (w 0xc63e1805110a6 0x273c3a082c50455 0x1e3c39f80991052 0xcdc42b885d17ea) (w 0xd606c87cf078a 0xd201dc85d1e0d 0xc42bd8ea112d2 0x1cdc62c40358b1e))) (q (q (w 0x163c2b5803502ca 0x246a018c0311d42 0x3640ec83c708fe 0x11ec4c087a2806b) (w 0x15ec06c87cf1a56 0x163c1e383c50a0e 0x11cc69540518ad6 0x15ac28380510caa)) (q (w 0xf141868305078e 0x242c48d40518b1e 0x162c018805101b2 0xd402881db0b1e) (w 0xd6018858b0b1e 0x1dfa028c56b104d 0x2bd43bd40f392f2 0x5940b681db143e)))) (q (q (q (w 0x3ce079847b0a76 0x14407989790ee9 0x3ce2b585410af6 0x5b408283f114ed) (w 0x1dd43e8875f10a6 0x15ac01885410af6 0x28343aa422b81e6 0x3cc11581090ed2)) (q (w 0x3ce018856b0a82 0x6ac0b28c9318b1 0x287c46b877a8457 0x1dfc7a4847b0f1e) (w 0x2040b687750eaa 0x15ec02881af0356 0x9162b580310a82 0x3ca41b1824d1731))) (q (q (w 0x7ac0408333052e 0x10ec0ea86c31afa 0x26454487248577 0x1e6415d878f06ef) (w 0xc42bd82450202 0x9d2079c0f30ad6 0x2bd41238c5702b2 0x1e3a0acc6c30c52)) (q (w 0x8ae3cc8c430456 0x3cc2b5865705ce 0x3522122c57b0062 0xdfc1158dad0e12) (w 0x8ac2f388868457 0x162c2b582450b5e 0xd40ed815910a6 0x5662bd80f30062))))) (q (q (q (q (w 0x37ec3ae8a1d0ea9 0x1f3c0d5822b8212 0x15ec0188035048b 0xaee2b5815918b2) (w 0x265412187050c29 0xdfc3258331136e 0x16b431489f10d76 0x1634361862900ca)) (q (w 0x2f042bd81db0b1e 0x3cc2c5833710e2 0xaee15d80350062 0x4243aa89610ec9) (w 0x316415d84118356 0x15042bd81590f9e 0x1f3a0acc56b0062 0x150462c857b0822))) (q (q (w 0x24d215dc56b0062 0x39448e44118ce2 0x12ce71881f3091a 0x1e64268cf7f0355) (w 0x13640f5833489bb 0xaec26e82e704aa 0x754018856b0af6 0x17e215dc0f302b2)) (q (w 0x19426c884d0b5a 0x163c2c6856b0d6e 0x56407982870b16 0x12cc72144dd8576) (w 0x15ec14384dd1c62 0xaec0ac80f30ac6 0x28a464189c4850f 0x1aec623848d0c16)))) (q (q (q (w 0x15ec3618a230caa 0x56415d80f30ac6 0x33441f784128967 0xcd4110821b0446) (w 0x214c7d681eb065e 0x12cc35b80650b5a 0x15ec2b5858f050e 0x56415d858b01e6)) (q (w 0x232479440658b1a 0x31647d5878f0356 0x3cc2b5806505ce 0x1e64028406582b2) (w 0x15ec032803101e7 0x5567a4815482b3 0x594143cbe30f1d 0x564259c1ab1886))) (q (q (w 0x15ec15d80650f32 0x1e6425940658062 0x35b20acc57b0062 0x2940ee878f1c4e) (w 0xcd4114824d00fe 0x13641c988791f7a 0x15ac0ac82d9072a 0xd42c7858d0ace)) (q (w 0x1e7a03fc06503b2 0x308c18f861b0c06 0x2e8a052c2c51782 0xe5c11480a5115e) (w 0x1e640d58165072a 0x5664a38f94814b 0x5643ba89610f99 0x29416c839502ca))))))))) (q (q (q (q (q (q (q (q (w 0xd42c585410af6 0x1fc032856b0062 0x1fc33c8eee80ff 0x91203fc0650af6) (w 0x12344e2833718b2 0x112433c82dd0caa 0xc42b1856b0af6 0x29603f8065006a)) (q (w 0xc42c5902f01e5 0x1962bd807f00ca 0xd4115807f00a1 0x1fc3e7856b0062) (w 0x251c3e740518af6 0x15042bd8c5901e7 0x1f1203fc07f0ad6 0x14403f87fb1312))) (q (q (w 0xc401a80a500ca 0xd649d87ce8063 0x1e62028cc590af6 0x9141c481011026) (w 0x1d543ad83a10356 0x31642bd80510eba 0x35f457181da80a3 0x20404c81010f1e)) (q (w 0x2a2416281ab0f2a 0x1dc423d8645146a 0x2f22032cc590f6a 0xd8476b407f8742) (w 0x76c60f876f014b 0x2943cb41598efe 0x1fc3e281db183e 0x31643618fad02b2)))) (q (q (q (w 0x14435e865b00ca 0x296018857b0f9e 0x1dbc03fc07f1f05 0x209c080811715c6) (w 0x15ec3e78c590d86 0x1684205816282b3 0x224c02e851d1696 0xc3c341830d02b2)) (q (w 0x19462c80a511aa 0x1f3c02886bd0cb6 0x1dea02ec0310af6 0x19603f877f15da) (w 0x1943da8d7b0f61 0x1afc02e86291126 0x1f3c62c80310d86 0xcdc0c1405d8af6))) (q (q (w 0x252427b87a480cb 0x45c08a810f0662 0x130c264849b0202 0x20404c84d480ff) (w 0x332c50c40a58d86 0x70415980c282b3 0x7440c187a08457 0x1d0c3a0874b0742)) (q (w 0x111c670822b0e76 0x31643618627087e 0x20404c878f0112 0x14401886bf1e52) (w 0x37a439f4183840e 0x1f3c0d58101022e 0x31642bd818302b2 0x3ca404c878f0112))))) (q (q (q (q (w 0x17401886bd0cee 0x9c4052405180a2 0x1440c1c1db1c36 0x1afc35e86791e52) (w 0x1cfa028c05d0062 0x1760d5811712d2 0x1e3c1e280991461 0x38d20e8c2b10436)) (q (w 0x1442bd80d91bb2 0x74602881d118b2 0xc475084cb03b5 0x11220e8c1d100a2) (w 0x15ec028820781b2 0x3d2c3c7405183a2 0x2043cb80990e86 0x126c5ad8b0083a3))) (q (q (w 0x1c3c38a8561093e 0x105c20d86c70da2 0x11ec50d853f1376 0x424087876902f2) (w 0x15fc3548805022a 0x15ec3e78051030e 0x91606c891a8457 0x15ec15dc9a90f9d)) (q (w 0x10640c18d668893 0x2cbc3b286bf1436 0x127e0bc8ba903b6 0x20a41d280811241) (w 0x1d644028101093e 0x8ac2bd87cf0892 0x295c122422b8062 0x11260188ba9037a)))) (q (q (q (w 0x1f3c11588eb1009 0x1c442d0422b8af6 0x35cc0de8fde893f 0x6bc6f383be8967) (w 0x2d52261c6c30682 0x1d040dd8fbb1e96 0x1e3c0b280810112 0x1b0c62181ab035e)) (q (w 0x130c3ca80510062 0x15ec3ad8dfb0f52 0x253456344c38456 0x1ea42618cfd0f6e) (w 0x15ec11587cf0062 0x1af418682448457 0x8ac0de83c50966 0x21b2115c0510062))) (q (q (w 0x8ac4ac8d731d42 0xe40ed44b380a2 0x384139807d02b6 0x6040cf81a5000e) (w 0x1a1c46783d301f6 0x34c403b81588987 0x8ac0db8031034a 0x388446f44cb80a2)) (q (w 0x182c64184d58f1e 0x196421f8ccb0c62 0x54c41f8cc30b42 0x7541b084cb01e2) (w 0x14411581b70d86 0x1af433b86bf0966 0x176226ec3370062 0x116420487871806)))))) (q (q (q (q (q (w 0x16841ff80991c42 0x2f41ea84f58f1e 0x1404543814f02a6 0x9cc0d080db034a) (w 0x386c7e98b2f04e2 0x15ec36184dd03b6 0x1afc26186770966 0x1af4028822b036e)) (q (w 0x56427a414f8062 0x36c543895f07aa 0x9c4139826d0342 0x15ec3618fd3165e) (w 0x12cc028822b036e 0xc435e86770d7e 0x22f450585d882a7 0xfac140908703ba))) (q (q (w 0x16840d084e91f96 0x38841e7843f088e 0x6dc2bd86c30c62 0x12cc04c82770cb6) (w 0xc411586bd0d7e 0x3f2c0d044dd80a2 0x18c429183eb088e 0x1c4410f85a10bb2)) (q (w 0x13743c781ef1ab6 0x8ac0db857b0d86 0x137601886bf00a2 0x13742d68dd51819) (w 0x34c40788cc30af6 0x19dc028822b036e 0x127a26ec0310d7a 0x1b0c6f48d070282)))) (q (q (q (w 0xccc0ee8f00893f 0x13d604c822b0282 0x13d42d084590f0d 0x303424f878f0132) (w 0x34c40788cc30b5e 0x54c0ed84dd0cee 0x1af4261857b029e 0x14411581b70d7e)) (q (w 0x15430c449f8062 0x10b40d08bb700fa 0x1376710828080ab 0x7ac109878f014a) (w 0x68227ac32f03ba 0x4cc0018fcb00fa 0xf5401e84f502c2 0x154325860b12be))) (q (q (w 0x12cc361849f0c4e 0x76c69880f10cee 0x1af4261814f02a6 0x14411581b70d7e) (w 0x56201ec57b0062 0x15611580310c4e 0x2fc0d080db0a01 0x154318843f088e)) (q (w 0x54c0ed803d0072 0x1afc35e84c30cee 0x14411581b70062 0x1565f0874c807b) (w 0x88c10a8ec91961 0xf4407d816302b6 0x1af434184ca829f 0x8ac01881d901f2))))) (q (q (q (q (w 0xdcc0ed40f980a2 0x1afc21f83d5083e 0x8ac0db85250b42 0xc435e867d00a2) (w 0x1e1a0a9c0f9007a 0x16cc23780a51c92 0x54c597847f04da 0x1afc35e8a57087e)) (q (w 0x168422c857b0d86 0xc407c803d0a4a 0xf6028822b036e 0x76a028cd330f1d) (w 0x11ec30340f98822 0xc6c2dd814282a7 0x1fd423d86450992 0x24ac3e787a11f22))) (q (q (w 0x1a9c32d85dd0432 0x15ec1b98b95126a 0x204028422b807a 0x14636181af1886) (w 0x88c10c892b0f32 0x6ba208c03d0af6 0x1a9c10a841f895a 0x15ec20889af0f32)) (q (w 0x2cec07c81db0456 0x3c1a115c031007a 0x107a208c0230536 0x15ec1b182150f32) (w 0x149401e80311676 0x2e9c25585ae88df 0x15ec3388f511be2 0x1f3c3cc8d40893f)))) (q (q (q (w 0x12ae2f482191256 0xdda256cd410f9d 0x7ac3c78009029a 0x2acc6ca892b05ca) (w 0xc425681010f32 0x13a4292851b093e 0x7ae237857b007a 0x274c47c86270b65)) (q (w 0x12ac29086c303d6 0x1494237851b093e 0x1afc2bd803d09d2 0x2cec0ed822b0062) (w 0x2ab400441eb8062 0x2ffc10f8eb70046 0x235c2d8867f03de 0x1b0c1268a510752))) (q (q (w 0x1f0c71080148457 0x5140a7835c85cb 0x7042d084591996 0x1d9c28e82e50072) (w 0x1e3c3e780991e92 0x15ec01881db0456 0x3644eb4145807a 0x53e01e8031028a)) (q (w 0x3cd43c781c31e7d 0x8ac0a7814501b2 0x5162bd803d03b6 0xf0c1e281c50579) (w 0x3d240ac8766829f 0x53c3c790870f9e 0xc343418229049a 0x235431386bd0726))))))) (q (q (q (q (q (q (w 0xc40a281d70d7e 0x1fb20a2c57b007a 0x1fc29f414f8c06 0x1f8c4a3847b07ba) (w 0x274c30187cd0fde 0x8a41ca85f502ca 0x259c0eb88d5079e 0x2e6430d8631061a)) (q (w 0x16cc36186bf0d7a 0x7ac0a2857b007a 0x88c2ec407f8062 0x310c08b855a828b) (w 0xeea0acc0990f9e 0x26943b7422b86aa 0x1f8466c42bd9512 0x20404c878f0562))) (q (q (w 0xb1433f8a2a86bb 0x85418f8cd90dd2 0xac422483c3066e 0x19e40ed8e2b1d56) (w 0xc401e807f0d7a 0xea62bd87cf022e 0x3a1410d8a310789 0xd741d48a27058a)) (q (w 0x1fc35e867903b6 0x1f3c08b8031007a 0x6f4122435d8af6 0x19e40ed81eb1b6a) (w 0x916018807f0d7a 0xd7606c835d0f41 0x1e3c04c80d90579 0x1f3c122835d0bd6)))) (q (q (q (w 0xc401e857b01b2 0xb9c26c8810848b 0xea62bd815906bb 0x15ec224cf5b0f9d) (w 0x11be01e824d0f1e 0x11bc1738cb90aed 0x934305878f0752 0x1af433c81db0af6)) (q (w 0xc435f803d00fe 0xe4c325846a8753 0x1af401e83a908d7 0x14fa1d4c07f0062) (w 0x11be04c84191ace 0x3ccc3cf449f8f9e 0x1f3c24f87f10957 0x17602e87ce893f))) (q (q (w 0x127c3c78c690566 0xe4c162857b0d86 0x76c3e1839702ca 0xea401886bd0cf2) (w 0xf40f5807f048a 0x1afc30d814e83d7 0xea40f58229029f 0x86c66741eb8062)) (q (w 0x9541ae82e31dd6 0xea40f582e71022 0x1fc35e867903b6 0x1ff401e80310d86) (w 0x222a018c031007a 0x6b419285d70102 0x16646df83ff0812 0xc436288e311f2))))) (q (q (q (q (w 0x9c45978c9f0b66 0x9b41c9839702ca 0x26143f2403d8d7e 0x1fe3e787f50fda) (w 0x7ae018890f1f79 0x1e3c6898df906ed 0x2457482910062 0x9b41cb8c0103d6)) (q (w 0x233c2cc86870d7e 0xc40ec86bd007a 0x7ac56986c083d7 0x1af40ec8031007a) (w 0x1afc136839702ca 0x91c51c8a04807b 0x371a0f5cc9f0c52 0x327c02988f908fe))) (q (q (w 0x37ac11f839702fe 0xc463886c50c76 0x7ac01e856b03b2 0xcac8298d8a80a7) (w 0x1b1431d82951b2e 0x1640b283930a82 0x30042478f8b072e 0x14c138826d0ac6)) (q (w 0xc401e856b03d6 0x91647b8af880a7 0xf432d854114fd 0x2f2c3e642558f9e) (w 0x21041cb8165128e 0xf40f5854104aa 0x91442941eb8fea 0x327c018805303d6)))) (q (q (q (w 0x9b46c3403d807a 0x207438485770b9a 0xf6018803d0d8a 0x14e13780bf057d) (w 0x1fe43fa842b0fd9 0x9161b28a4883d7 0xe2a12ac26b1039 0x329a0b7c16f0742)) (q (w 0x1c1a171c0050036 0xb8479a435d87ea 0x1b321bbc395072e 0xce419f8bd31d5a) (w 0x8c404888be8753 0x4460888e108463 0x10ae213842f0bfd 0x6c242850d09c1))) (q (q (w 0x33a46038ad8885f 0x18d42d6801b07c6 0x127e00d86c488ff 0x1eba256cfe70d49) (w 0x1e7a259c7b10b4a 0x381c3bf44c3996e 0x40d43a744cb9ed2 0x1e8c3b487b50996)) (q (w 0x63c60e44cb91de 0x1294075883f072e 0x295c3388dc51102 0xdd41be83c70996) (w 0x7540ec857f1ce6 0x1e821bec27104da 0x13663e784cb9302 0x136227ac9810f35)))))) (q (q (q (q (q (w 0x141e41f839702ca 0x8f2284c63518f5 0xf84380423d8dda 0x120423c8963009a) (w 0x2f2c22b842b07e6 0x10646528a1f0b4a 0x2f9467483d48a1b 0x1486016901e8a2f)) (q (w 0x148e23d81790a7d 0x325a045c2a50115 0x22c3a442a59d5e 0x1d4477187528a5f) (w 0xcd41118d988ab3 0x36419988fd0666 0x158647383be8ab7 0xca42b8c93b0ecd))) (q (q (w 0x173e0028d528b1f 0x24f473880e90aed 0x3df47ba45eb85ce 0x18260188df88bf3) (w 0x3932305c1d711e5 0xeea308cc2b03f6 0x196c2384613831a 0x189e09085ce8c33)) (q (w 0x269a315c54f0e0d 0x6c1e8850b090a 0x18ee7d489a68a17 0x252438a86631601) (w 0x198e20d84190da2 0x39c233bc6391569 0x214732467b85ba 0xe2a042c1af0356)))) (q (q (q (w 0xe1a2fec38d0bfa 0x1d469443878376 0x293466583cd1d36 0xf362b580310b3a) (w 0x19f62a58475143d 0x263a341cbdb1d4d 0x37346d4469f8212 0xe42356c24d0c6e)) (q (w 0xcec0e943919e86 0x150c22f87068d73 0x24dc48385850b12 0x6660cc81628d83) (w 0x5cc0d580d10a7d 0x5460d981508dd3 0x3a52377c3851e05 0x7c40b46f3820e))) (q (q (w 0xd94198401f804a 0x11f40878c5e8e1f 0x1c46182885e88fb 0x23c04a86e90da5) (w 0x328c1ae8419194a 0x1c6e114829486bb 0x1c960fb81f91de9 0x1cde1a18de71195)) (q (w 0x1f0a39ec1c31fa9 0x47447e474f81b2 0x95e06c82570012 0x221a3abc6351d71) (w 0x166a24aca57092a 0x2a7c42147698ad6 0x4453b47778746 0x1e26544877f8356))))) (q (q (q (q (w 0x3e42568b6f0b5d 0x3a2406c84950ce2 0x142628487f4895b 0x15162a1854510d5) (w 0x7923c6cc390fe9 0x36f464441e58466 0x3643cc8f8c8f47 0x32223d5c081093e)) (q (w 0x1e941e183370e6a 0x3d1453d88d119fe 0xcdc24f87cf058a 0x1eac1ca80d90786) (w 0x76a39acdc31b52 0x2b5410a838f1d8e 0x1eac39a829a8f57 0xf0c6e18c69093e))) (q (q (w 0x23440d4873e8e6b 0x20b43cc8f45013a 0xe4c0b28059058a 0x2763e7829306be) (w 0xac31883cf07d1 0x352c32b80090d7e 0x3d1c3e741a9871e 0xa4c4e78a588527)) (q (w 0xfa467b80d90f9e 0xe54162882d0056 0x36419b80a30352 0x76c110821510ae) (w 0xa5412583c31c16 0x215c0ed8215013a 0x382c6d483c3066e 0x27606c86391162)))) (q (q (q (w 0x8fc6f585070725 0x2761e180d9013a 0x2746e188570e69 0x41cc1ca409d8786) (w 0x2fac33c8c868353 0x27415882ad03b6 0x3254018857c813b 0x36402e42939912)) (q (w 0xc241ca8165056a 0xa4e15881db0526 0x11745d7824d0f45 0x27406c82930786) (w 0xa4c11f88ee8527 0x3d0204ec0d9013a 0xdc4149c09d01b2 0xf0c0ec826d18e2))) (q (q (w 0xac606c88ef04d2 0x210413486711771 0x36471a435f81b2 0xac41af839702ca) (w 0xf1c6ff891a88bb 0x141e0ec80d9078a 0x1afc52b892f1771 0x26aa318c1d501b2)) (q (w 0x1cf4429895f0816 0x15ac6008fbd0266 0x70c1bb88551e6a 0xc415881d901b2) (w 0x1e9222ec45d193e 0x196c27a84711302 0xdc413881650d76 0xf141e38377066e)))))))) (q (q (q (q (q (w 0x36422e82b10f9e 0x1f3c23884f48caf 0x19e606c833708ba 0xb1423889cf0f35) (w 0x1f3c33c8165072a 0x11c606c833708ba 0xe5c0b28f2309e9 0x196c35e88410a82)) (q (w 0x36422e87cf08e2 0x1e94774875088e3 0x1e3c3e7837108e2 0x195c0df809d01b2) (w 0x3644c08f0888e3 0xf0c134839702ca 0x1f3c32b81bf08e2 0x360c3184471813a))) (q (q (w 0x117404e83c3056e 0x11c41af83970a0e 0x1042f842b78562 0xf045bc8fbd14aa) (w 0x7244f8862d04e6 0x7641bd8a57031e 0xadc22e839703aa 0x11c41af83930a0e)) (q (w 0x2692020c0d90562 0x3640c7c7a1010e 0x215c1e281bf0f1e 0x1f3c04e80410526) (w 0x2760e187668083 0x1fd2149c1070ecd 0x130c4b142b198ea 0x9dc51342b78f3e)))) (q (q (q (w 0xdee32c87f486bf 0x17ca22ec5ad1b99 0x2a143fa44718b5a 0x141e01889cc89eb) (w 0x1fd22f8c84b0fe9 0x194c3fa462d9902 0x195e51b87f48c63 0x190233ccca50fe1)) (q (w 0x10642ff8a1f0d56 0x1b941fd8ca28d57 0x8e463286eb07c2 0x1fd21f0c4190c0a) (w 0x20841de42e385c6 0x14ea1fdc7b30f86 0x1d7231fc3890c7e 0x45c08487970df6))) (q (q (w 0x410c0d587a90202 0x1f240b6801b0f76 0x2f2c3e046e58062 0x1f240b685530dca) (w 0x5b425e46e58062 0x3cf47cb44bd8a92 0x12f43b946eb8d86 0x1b943de801b0f76)) (q (w 0x34cc35344bd8ee6 0x1b5c03346e586e6 0x98c02280a901da 0x62435a82fd08ea) (w 0x154c55083bd0316 0x43c5308a89075e 0x9d2022c16d0356 0x17f403c82530452))))) (q (q (q (q (w 0x1bd40ed81830f72 0x1d4c3688d7d0dd6 0xc444b4808f0f1e 0x1143d3876d2092) (w 0x2040088101021e 0x28d45448a610356 0x1094018863d02da 0x1dc4032861280cf)) (q (w 0x1cec7a586eb031a 0x1dbc04087550f1e 0x24ec23789690202 0x1b0c0d58981035a) (w 0x1e62bb82bc80cb 0x2a61ae83f90e0d 0x69c04a8a530da6 0x59462c817700f2))) (q (q (w 0x106433e86e900ca 0x12f403387830ef6 0x1f52033c031084a 0x19c3ba87cd1486) (w 0x14f2033c0310036 0x154c0b68045082e 0x1dec3e687f301db 0x328c22c8a188307)) (q (w 0x1504260876d0ea6 0x14fc0d5893b12d2 0x10640b689610faa 0x626018801b1486) (w 0x8e2054c0a914a5 0x18741468603075a 0x1b1c37680a90a9e 0x26404a8bd50da6)))) (q (w 0x5cc0bb8079034e 0x19f40b2817918b2 0x6243ba878300ca 0x6c25e80670306) (w 0x658062 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,3246919721736663646218),(10,35737349513230),(11,1004399485672038535),(13,16309280983),(15,1058448728514551943),(24,16980386015),(25,8781708649256550039720),(26,14361509913),(27,16309264599),(29,106114483224598),(30,1139534413333717165),(32,139102583791803),(34,562997787277926429),(40,128108071297046),(41,515041091312990820105259696264),(42,1179707),(45,8707673947492133757067),(46,117659959164954),(50,8966171585845671755932),(53,53199119357152700186869899),(57,8375646064413279936594),(60,8965959878725402812430),(63,1089999768120901682),(66,213858971205649),(67,9664061455),(69,4362461201),(78,123708011454488),(80,7932924208295196278922),(81,117659959230615),(82,122607359049743),(85,9150621010532305518689),(86,9298217483321826730154),(90,105565599694912),(101,10201030711),(106,138554169368635),(107,8523220017002955939900),(108,1581239),(109,990879889489027212),(113,1523856),(118,68725315739677),(121,117655462445082),(123,8117409665079062012051),(124,9335174031209408135340),(136,391845606865551379),(141,25993897478173524536410118),(151,53332488175631),(152,9298253517067185127626),(157,1523855),(158,824258249356419210),(161,1035927976699158551),(162,8781690619463736828070),(165,1121523865665241272),(166,990911227583766667),(167,139103926190122),(168,4462667441651053929332178511077516),(169,63228831522871),(170,8670811980688378765334),(172,117659959263279),(179,224853819105294),(180,117657945514073),(183,35738087669789),(192,8117405149934361149586),(198,1135009371148263485),(199,100065222516783),(200,534852967607865303783185719431),(201,579424553153906724231464738985),(202,616567590589369617628396077236),(203,53199119357154349924098187),(204,547234786147519752868272906376),(212,842257796472168473),(229,1121529913650462901),(230,75264598460616408066244776),(231,1035927975759634514),(232,71938170577938265384550415),(233,222104838832168),(240,15717659162145441464860687),(242,4612167936026800963631),(245,138554707362006),(256,123160269013145),(257,562985691509088281),(259,963876435612893336),(261,75264118782209098832527513),(263,9150661521487938240609),(267,8486367013419199496214),(270,224308761469016),(277,1116998272918495292),(278,32340684347767820887670790),(280,463903200903553035),(282,129205167054875),(286,14905446625006609326090),(290,1121523313090437255),(292,1008908581313708087),(298,1094477526070567053),(299,5030616993865876554747850454548614),(306,59927343505434),(307,563016478707163165),(317,130845172359183),(319,1058442131310518411),(322,1523734),(323,129205166882862),(325,589330491578065396123341004968),(327,581901339926824181354634535080),(328,12550856879),(329,10200997911),(338,579418808948415062281202778248),(339,9150449853955188408377),(341,1918682085339255078928),(344,9298276030114432434290),(347,8634112154473641459754),(348,262461424392744853085664690216),(349,14361780249),(351,105564995960976),(352,8634112159971199967296),(363,8929088925070674591888),(369,1035946121862733938),(370,105562780327950),(375,1089987120515678387),(378,34456525938062699905761286),(380,26598766360467848302870543),(381,414378999305945094),(382,68725651284021),(383,15704653921),(392,1094475326912929942),(403,1013416030574543001),(404,1523739),(406,517946396431958042),(424,606657117069808158776946278552),(426,136352328237113),(429,1058470172212961421),(431,1053945129088679983),(435,828762948696744074),(438,83016886444082),(443,1094480824873779354),(444,1116998273120780440),(445,124258908258418),(446,42041683449446335911827370676826554465),(451,1013431976378736785),(456,7121285483449277431961),(466,483375),(467,213858702778378),(468,117268202845092329975832614),(469,12215238808),(486,9335106467315634643089),(496,17780513774474063868454860364988956682),(507,891353099860532900090033365032),(509,105565599793200),(512,7416487435122425118868),(515,1135044011537080521),(518,1121530462734835865),(519,563016478237351991),(520,8781546492179757719574),(526,68727195131991),(527,8228090131721684828182),(529,1094498968694907027),(533,58830449418317),(534,8781708649255476093074),(535,1094492921246458006),(537,1058448721131798574),(540,1071985919098724522),(541,100617193595030),(546,126456051392551),(548,14362787887),(558,76171292825327380282613930),(561,378343605217148943),(562,1058442681200550027),(565,9039999100034714394794),(567,58829710942234),(568,8966176093843614138536),(571,34759827421229969580310534),(574,5838684179),(575,8966176092743297212554),(579,8191327264458348617875),(586,9335174031210415136984),(588,112434676557185976996626482),(590,1134990677303287855),(591,16309403863),(595,1121529362283692178),(597,70728875607292471864205362),(598,76473745663672421663121594),(599,481917599077490714),(600,12482699289),(601,8634112156672665083962),(606,1094497317883707456),(609,8634112154473641828406),(613,12214525978),(615,4381495706021814894946548746158214),(616,1277974),(618,105564794388536),(619,7969808679346279465096),(620,14362787866),(622,864770296446763022),(634,1062978720179658866),(640,102264984453263),(643,139103993389281),(644,1058472919313989746),(645,1121529913314828501),(646,517972787932659726),(647,1139534415615697111),(651,1094503917571219660),(654,1139539913442271385),(655,435805674616520401644369838214),(656,65288156192370657376477319),(657,63227757674555),(659,1121523314298642585),(660,1117015867454570701),(661,8597191663976556691608),(662,614086269754220192650973413528),(663,1035907085978050607),(674,213311766110280),(682,614091710400100373837368385704),(683,869290946692645017),(684,76171476869363772042919952),(685,74961997841119104256376982),(686,999917324843294803),(687,138550948528252),(688,95667175825464),(694,139103053611165),(695,9298122889033457795128),(696,10201260058),(697,75264598406561666725937320),(698,1094477525533655194),(699,133603213631642),(711,12483493975),(715,70730388533078430749868174),(732,8523238035800989048982),(734,824194469963718682),(738,138550948364315),(742,1094506113641406611),(743,8929061901823173116039),(744,9298230999068712730796),(745,73450914551757487067209866),(746,6510043165),(754,2029367053930761338907),(757,1094498968627798199),(760,1139547609016713330),(764,1135012669683073071),(765,68726657867805),(769,7248633898),(771,56630687973431),(772,139103321661585),(773,105565264421008),(775,71939572589096243238879400),(776,9150657044280012824711),(780,1103448435669524536),(785,4021867631414115401768),(786,1639378441399263276),(787,8929061901823173140615),(789,1837537373685710920),(790,9298276030114096889970),(792,134155586650226),(797,8486502191785355919569),(799,4612203982966097403930),(811,124259109585010),(817,309519770202164116756264796166),(818,757657087291571744494617780242),(821,36272091640011414164799540),(822,112434676561689027270869044),(823,134704335314994),(827,1040455772025577647),(828,1117021358502051854),(829,8966135550998654394514),(831,9866182799),(833,19647221482718797465067526),(834,1117027414004564148),(839,73148498588876296307228806),(840,589328978649876424612765630598),(847,56630755123225),(853,563013182521360466),(854,1135036313881764015),(860,14905225946975600705561),(864,27381211161),(867,213856219643910),(868,563016481592983602),(869,1139531659721982002),(870,213308745809960),(871,34456636623030742931537938),(872,222652312666118),(873,224851335921670),(874,224853617901608),(876,1044962122311065775),(877,152283568488454),(878,101717107900569),(879,112434676557185976996888658),(880,8302034751044568981649),(881,220455571390504),(882,75264413894063489994137742),(883,3285347),(884,606227),(885,4523440386503828601246992500400270),(887,34456636596009144026218502),(888,3186995),(889,274752016621166617),(891,3350835),(895,8670987650767372263562),(896,3099395317538511470598),(897,3285357),(898,14832722058),(899,224306009833544),(900,133603213631627),(903,1121496924475826326),(904,8523229028602338467990),(905,8929296118144344219787),(908,563016480384884796),(909,792729752825872427),(912,224851335962634),(913,47834259341382),(914,8191178623677325320289),(916,76171477090065447249969249),(921,58830785011792),(923,8781195150378477469711),(935,1499200),(939,8966176092743229816966),(948,9335065933273478987933),(955,9187451394952520015931),(959,517964539514535951),(962,819750799357165583),(963,1053968771003842574),(964,517964539514560538),(965,12215058458),(966,1139547610694828146),(968,68725987008571),(969,589312355587743259894876323974),(972,117659959230487),(977,9335169527061232951468),(1006,1134986277444780048),(1024,1277969),(1025,136354475475033),(1026,483350),(1027,12550815771),(1028,123157785346075),(1029,1094503917638443206),(1030,119311441690777),(1032,100617260703894),(1034,9150657044280013029574),(1035,1058448728514674830),(1036,1523759),(1037,828762948495417479),(1038,133603213631658),(1039,10469777501),(1040,105563585749051),(1041,828762948696744083),(1043,12483526678),(1044,483342),(1045,481917598943272974),(1046,1094477525801844870),(1047,544971292731129894),(1048,842273746907775115),(1049,623996742166720263963106812087),(1050,109962371203209),(1051,999917328803635350),(1052,1004420926685913241),(1056,139104596893867),(1057,68723839295544),(1058,725165861937872960),(1059,1121523864993988761),(1060,1121523865665069209),(1063,106114751733806),(1064,3099395317540793450536),(1065,139103322218696),(1067,106115288629401),(1068,8781690611216795689130),(1069,71937727887666724293689483),(1070,106114617548960),(1071,1040432131183337622),(1072,9150593984536427307062),(1073,1121530462063755417),(1074,9187573042176412975271),(1076,106114953126063),(1077,213310893555784),(1079,71937986182620551390273670),(1080,1139547611231617208),(1081,15973753047),(1082,869297544769192109),(1085,842269349062525062),(1087,1062978718233223343),(1088,1139547611231699122),(1089,1094504467595583658),(1092,123708011520153),(1094,1040432130981970062),(1096,2398342472200115019817),(1099,116560246309013),(1100,4381495708741934918596408827347078),(1101,8781492448984833335435),(1103,842274297670213779),(1105,138553498763357),(1106,138554371612844),(1107,481918149437284378),(1108,1135035761441079388),(1109,100609676402705),(1110,6494024117452704669832),(1111,102816753819802),(1113,35738087776304),(1116,71939720181062681064751242),(1117,1116998270905163831),(1119,463901001343385614),(1120,869290946961055897),(1121,1035881796203896879),(1122,563013732344274973),(1123,1071985919098314891),(1125,66524816007216),(1126,9298194926833534427207),(1127,1117027414004408500),(1128,30790016974873),(1130,139102986346675),(1131,1058448728514699406),(1132,517946946456313882),(1136,160950038792278780000107315206),(1138,79169199677487),(1139,95667175825457),(1140,15503966230),(1142,7084252354570109820987),(1143,1089973926376087722),(1147,123709622509772),(1153,9298280542513307254996),(1154,8117526775161846710412),(1155,1837521980254421017),(1156,1121530463070650568),(1157,1121515067424448672),(1158,1121515066753458342),(1160,8486326530506415587462),(1161,73148535446313658018480273),(1162,17833685210871661313736710),(1163,6383294111765882896523),(1164,8302003221998886633617),(1166,1094477526070509718),(1167,1013431976446238880),(1170,15503966254),(1172,1013431976714641568),(1173,102816686727334),(1174,75264155680200296123195561),(1176,133605831188693),(1178,136905573990569),(1179,794701),(1180,118209782145162),(1181,5838684185),(1183,100617461899411),(1185,563016481593032760),(1186,68725986967626),(1187,63228093325338),(1188,378343605217148934),(1189,1071983718934585510),(1191,9187491980683735875734),(1193,126455515504777),(1194,9335065933272942092441),(1196,106115221397657),(1197,6174621755),(1198,3210107309380807507974),(1199,123709622419609),(1200,7181402141),(1201,7181451306),(1202,8523206506205483950226),(1204,213009),(1205,3959660566),(1207,68725986902042),(1208,385050),(1209,1099011914909311159),(1210,8781708621766947348646),(1211,106114751537198),(1213,180241),(1214,101708516966422),(1215,48384350666807),(1216,5838921754),(1219,126456052408367),(1221,14831853656),(1223,56630755123222),(1224,68725987016733),(1225,71939757254709658328088714),(1228,100616656593031),(1230,1071953480082833430),(1231,8781717661405217898669),(1233,1013431975439179921),(1234,5838921742),(1236,5838954521),(1238,109413756493959),(1239,1121523865061089449),(1240,9187577553475373555912),(1241,1121520017039089872),(1246,56630755123282),(1247,1067476821644869837),(1250,116010826260627),(1251,8523413698177427456135),(1252,9187550532427432263849),(1254,15772475614),(1255,47832514355250),(1256,8966176093294126874824),(1258,4027015210),(1260,16913375373),(1261,1090000316467355818),(1263,9298226487218318581908),(1264,8389402704),(1266,128108541313191),(1267,76171514118675878886400139),(1269,1121529911972389045),(1271,73148646198845033249505318),(1273,8389402712),(1275,8781492448434741321784),(1276,1013432526269063352),(1277,5369282577),(1278,1071986469458690252),(1280,1094503917571096746),(1288,237585),(1289,999917878961111057),(1290,101167352135815),(1291,9187577560622870315190),(1294,35738087784477),(1295,7181402194),(1297,1099011914909532372),(1298,36573880323514957748928556),(1305,5838675985),(1306,5838921757),(1307,133605831123122),(1309,224855966466058),(1310,1842040971433844776),(1312,3210111812980367835146),(1313,8389484573),(1316,1040432681274515591),(1317,195164521971718),(1319,12953321529),(1323,139104933011676),(1324,100065222246415),(1325,544999332492271641),(1326,139102986576077),(1329,8597223194669492920498),(1330,10133651470),(1331,5838921745),(1332,95667175825468),(1335,83571004416057),(1336,8302025743848535761049),(1337,48384350715929),(1338,8929174493463661822102),(1340,3691200537),(1342,98414076256338),(1344,106114885968032),(1345,9298230999068712870090),(1350,3911169165215450349574),(1351,1013431976244961424),(1352,116004383023126),(1353,65288746488181016082055303),(1354,14027415695),(1356,56630687957006),(1358,16912228440),(1360,8389279773),(1361,842257796472168470),(1362,12549775387),(1363,71939720181063231424790694),(1364,66498742309027761852973196),(1365,110016824859400576166346795),(1367,8191327264454120013898),(1368,9298217483321827008684),(1369,1121496924475957398),(1371,8929224049554385174726),(1372,9187451429043555442842),(1374,76171477315286115515269330),(1375,48384350699527),(1376,1121529913046163637),(1377,1094504467595583690),(1378,1139544311555875029),(1379,1139531660124684344),(1381,6241755206),(1383,222108463186019),(1384,5436432410),(1387,13623754766),(1388,1071983720075436198),(1389,9335146996966924705946),(1390,3099395317538511511558),(1392,9150679564477508681926),(1393,824258249557745814),(1394,8523395679932774531207),(1397,1121523315976364201),(1399,68723839295536),(1400,4612231007314788229180),(1401,1094503917570973871),(1403,1089993170044461257),(1404,8929264585249633525961),(1405,999917878961209370),(1406,94012271190042),(1407,14899601514),(1409,1237006),(1410,999917878962176014),(1411,1094477526137757862),(1413,9335043359741414219801),(1414,68725986951197),(1417,1094503914617938054),(1419,71939646596776408078729384),(1420,8929061901822569136274),(1421,9187519002281500024982),(1423,12415672368),(1424,130853696225295),(1425,14563418192),(1426,8523395679932774801543),(1427,8781695141208057913558),(1428,1121502421899804825),(1429,68725986951245),(1431,139103993299117),(1432,1121523865061171353),(1434,70126036470390186383564864),(1436,5050894465311299362994449282572462),(1439,1089973926376145066),(1441,517961787648368651),(1442,842273746773524627),(1443,1121529912375042229),(1444,102816619602074),(1446,16913350812),(1447,1121520016703463627),(1448,76171514204267913521299656),(1451,75264192524140601371189414),(1452,6510272537),(1453,63228831531095),(1454,14362239059),(1455,824256598410534972),(1456,3691225113),(1457,1121529911972421813),(1458,68727597441077),(1459,53199119357155448965939336),(1460,9664061466),(1461,15503966267),(1464,1121530462131069129),(1466,563016481593065532),(1467,12550856750),(1469,544992186337779753),(1473,106113610752145),(1474,309521281802277595749064212552),(1475,8966117537701804040339),(1476,1121529913046376658),(1478,5838954551),(1480,133055471313042),(1482,1121523315305160857),(1483,133605831155925),(1484,9335169527061232910508),(1485,63227824889878),(1486,63227824889926),(1490,136901614207129),(1492,139104530170037),(1493,1121523315305357481),(1494,12550856855),(1495,1089973926577488042),(1496,9298280542513306992820),(1501,63228831522838),(1502,102816082509963),(1503,1013428126947156118),(1504,1116998272919207993),(1505,102262299353139),(1507,102815948316811),(1509,7181402138),(1512,224854087524358),(1513,1747432393037717551),(1514,27179311110),(1515,123709890822301),(1516,8302034751047790559389),(1517,35738087759897),(1518,1819489987075645487),(1519,1040428282691068039),(1521,129205167055002),(1523,119311374639250),(1526,8781708649256617066634),(1527,1058470172212674698),(1529,106115020095641),(1530,106114483224721),(1531,133603213394067),(1533,128106460790951),(1534,126456320278550),(1535,1040428282691272873),(1536,12550750355),(1538,1103514961828012178),(1541,98416425255046),(1542,8966135548799832473746),(1543,1237009),(1544,8486502191235264069766),(1546,1040432681274695830),(1547,71939609680754869359984774),(1548,9335065933273478963345),(1552,517946396499173414),(1554,1049460773398061206),(1555,26391433494545),(1556,13691871379),(1557,1071983720074961031),(1558,63227757641750),(1559,12550856726),(1560,1071986469458690257),(1561,1121517817747382456),(1562,1103445137805860914),(1563,9187482952041386860713),(1565,581901642305997168734142685359),(1566,8523238035800989048979),(1567,136349106503695),(1568,16913268824),(1569,385046),(1570,3691372569),(1572,463901001410535438),(1573,56630687907854),(1574,48384350765111),(1576,5838921775),(1577,5369315375),(1578,1116992773616238712),(1580,12483526683),(1581,4827785482279452340122483097518254),(1584,126449676271630),(1585,164378196393990),(1586,17531121683048928624328710),(1587,55012618834602977764950150),(1591,73450729886136376067539078),(1592,1139547061408858292),(1593,824256600088977543),(1596,8781690634858845749382),(1598,1035945574924869696),(1602,121510397894802),(1604,139104597393580),(1605,139104597393579),(1606,130307833036971),(1607,69823804974938738677637293),(1608,1139539913509036205),(1609,102816082665626),(1610,15772401839),(1612,55919534564749182701256838),(1613,864793393237590071),(1616,12550750230),(1617,7181303878),(1618,7181303822),(1620,1121523314097250473),(1621,968374537145409671),(1623,1058470169796796554),(1625,1058470169796796589),(1626,76170628670472686065156252),(1629,74961924229805188339589286),(1630,8781708621217057087630),(1631,1121502421899878560),(1632,1013431976714305625),(1633,1013432525933666450),(1634,67103352950441142543122578),(1635,8523413698176957669511),(1637,123709286916241),(1639,1071953480082710663),(1640,1004399485672153223),(1641,8228076619823022727334),(1645,134702725259445),(1647,7181221935),(1648,8781704123665549222057),(1649,134705611301043),(1650,8117490718327281238161),(1651,136902151110825),(1653,1121523315976298665),(1654,963886882651439303),(1655,544999332425162777),(1656,56221839824645732097507474),(1661,8486466123397393989648),(1665,136355079921832),(1668,102816283287577),(1671,1094503917571096749),(1673,14295900304),(1676,8597218688323234226386),(1678,106115221545133),(1679,1071953480082833547),(1681,1013431976714764369),(1682,792729752825061391),(1683,1035937327380496551),(1685,14831730714),(1689,1071984816164249742),(1690,136904298733721),(1691,9298212957725321977899),(1692,1094484123408851079),(1694,15503966383),(1695,136902150979737),(1697,3154329622),(1698,1013428127618662560),(1699,900812294585450633),(1700,8965959894120512315530),(1701,133605830647955),(1702,106115020071065),(1703,136902150955161),(1706,517972787999858726),(1707,1094477526070321287),(1710,14027415690),(1711,1139544310817661106),(1712,11207565354),(1713,106114953126033),(1714,1135033558256771143),(1717,1094498968627798197),(1719,9150657044280012767398),(1720,1103480874954039442),(1722,1094475876803190950),(1730,102816283811987),(1732,968375087236792473),(1734,102816619380883),(1735,63779392733271),(1737,62870636662092568835793031),(1740,842273747646120104),(1741,138554706436213),(1742,123159664853081),(1743,9298276038913814216754),(1745,136902151102633),(1747,9150548930945954291766),(1749,1841985993033531402),(1751,5792971277609987088524),(1753,1053947871424413722),(1754,106114214764697),(1755,544998782669103126),(1759,136903225057464),(1761,1071962826737049773),(1762,1139547611231699154),(1764,1094477526070386822),(1768,1040432681274720431),(1769,8523238036351483216022),(1771,1013416031379914905),(1773,71939609680763665520124038),(1774,64684246648835860362362935),(1775,8523238031402807599160),(1778,139104530211029),(1780,824254950418882710),(1782,138551351279664),(1785,9187573049875746185429),(1786,1013431972486389905),(1787,66498447125093785481150608),(1789,963872585039691799),(1790,1053942373731975182),(1792,842273747645841542),(1793,4966629423),(1794,47832514355238),(1799,35738154885145),(1801,9298276038912471400504),(1804,1237039),(1805,130304208887976),(1806,222654258888719),(1807,32989308665885),(1809,864792845160399020),(1812,106114617442449),(1813,123708011569297),(1814,15033565265),(1815,71937986182618902122774670),(1816,1099011913835569335),(1817,8966158069546815512711),(1819,8744797145060078903469),(1820,720662261437972554),(1822,3154329617),(1824,1058448728513847352),(1826,8120967241),(1827,6863017558368784269427),(1828,8781695141208057888977),(1829,102816485163155),(1831,11289920815357093109783),(1832,824257699600760999),(1835,842259452384067718),(1836,102816619405459),(1839,8781708649254805168267),(1840,8523413698179507732623),(1841,8781474434586323828871),(1842,213858971246598),(1843,1121530462734844057),(1844,131407344877615),(1845,14160846907),(1846,68723839295538),(1847,270248417060904986),(1848,1094498968627724434),(1851,91812912316438),(1853,1135043455740936289),(1856,869292046606901401),(1857,106114617417881),(1859,123708011643037),(1860,1121529912375124149),(1862,68727262158908),(1863,4381530368342877992108297727049862),(1864,999917328266371207),(1865,1071953480082866235),(1867,544999330344738857),(1868,53331817357341),(1870,1013431976714248337),(1871,11878801464),(1873,3691102215),(1874,16624648692778191305195530),(1876,481918149437308975),(1880,950361788171845811),(1882,3154460710),(1883,1089998668676251814),(1885,1071985917487882413),(1886,1058448728581857422),(1889,139104932937909),(1890,1071985919098577035),(1894,4219216619129252624088776238530696),(1895,94019451748399),(1896,15053083652733704405030),(1897,614085967522769794793001386134),(1899,8929061902373466005673),(1902,9187491980680044454033),(1903,128108541304966),(1904,9150404801458388541468),(1906,1135043453593067613),(1907,102808095744022),(1909,1094477526070435974),(1910,102816082534539),(1914,8486502173637977514081),(1915,1035952721415782575),(1917,8633895944856009097242),(1918,129205166882955),(1919,63779392643122),(1921,34456525915544701768908806),(1923,1425430),(1926,1837521980254511180),(1927,62871559003796005113151628),(1930,517973337956999210),(1931,102815948292142),(1932,9187573052623585460403),(1935,101716906614955),(1938,9664471121),(1939,9664471132),(1941,136345952157783),(1943,15704047630),(1944,1425423),(1946,106114953076896),(1949,1071952929722081295),(1950,8781492448434943303822),(1951,117659959230511),(1953,106114348982425),(1956,5838856217),(1957,8781474434036165386382),(1958,9150548933144977547322),(1959,1139547609419391129),(1960,9335174031210079502548),(1961,8302034753247350628509),(1962,75263602025642968384438417),(1963,73450582433781526690152601),(1964,53332220239894),(1965,12214525999),(1966,9150404794861318774800),(1967,66524816048183),(1969,1071985915743019023),(1971,5369282607),(1972,106114483200145),(1973,385053),(1974,1134986277444886544),(1975,1277999),(1979,1425564),(1980,138548934615101),(1982,138548934615096),(1983,1277979),(1985,1425467),(1987,7181443101),(1991,6752183906659150979086),(1992,15435751495),(1995,6899906536868456636566),(1996,136904768684089),(1997,53332488675387),(1998,3959660558),(2000,1135009370880311383),(2001,100609676410927),(2002,16040943662),(2003,123157785346095),(2005,12483526703),(2008,6510190618),(2012,102814874558598),(2014,10470252679),(2016,6899861494274374975636),(2020,134702188298408),(2021,12483518599),(2022,102266795638811),(2023,4381495706021261492624337325392006),(2024,828762947153240211),(2028,9150449853405433594033),(2029,1121529912375025817),(2030,133603213615258),(2032,1035930174715650106),(2033,14315236386890255310895),(2039,9150679564477508722886),(2041,58827831918639),(2044,94012204007450),(2046,98967926169768),(2048,517972784979566639),(2054,63229100089386),(2061,139104597393589),(2066,128655343083563),(2068,138550948364302),(2070,999917878961627271),(2071,1139547609419407541),(2073,1179670),(2081,133599051866141),(2086,54407565547911714012545164),(2088,1523886),(2089,69521425950599285541626006),(2090,1135043461780275256),(2093,15033139288),(2094,3959873561),(2097,842272097640358027),(2101,130856917516441),(2105,98410049232921),(2108,53332488445978),(2113,544992183451983894),(2115,105562780327978),(2116,65289927079803932852248712),(2118,14967038048),(2122,1008889885857603610),(2124,106114617417873),(2126,12215058479),(2130,1094477525533565062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2550710 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c7fe83591ae9 0x1e3c49681f9111a 0x6c36180810132 0x6c07687ce80cf) (w 0x10ca076c4bd0153 0x1e42bb80991dc2 0x19425e816518b2 0x76a03cc01b0eea)) (q (w 0x1e3c6f48311197a 0x2643b787550e76 0x24ec4b481010102 0x1e40d581ad1302) (w 0x19400d80ed0eea 0x3d2c7e440798d86 0x1034387878f197a 0x1d5404080990e76))) (q (q (w 0x40408481ad12d2 0x1b0c05487750356 0x1e403284bd0036 0x5941438c5880f3) (w 0x1dbc08b81ab1886 0x6c3e7806501da 0x1e0c51a87a68153 0x6c3e780310152)) (q (w 0x5942bb8c588153 0x93440e40ed8152 0x31ba0c1c0a900ca 0x15dc7de81831b92) (w 0x16f43dc41838152 0x12f403c8183031a 0x1e607680a90062 0x34cc0ed82dd138d)))) (q (q (q (w 0x1b6464787571cc2 0x31644b8878f03f2 0x16b4361801b0bd6 0x1842054c06500f2) (w 0x147388c0d1e32 0x3b62d6801b0d86 0xc2451183d11029 0x7bc2d686c30aaa)) (q (w 0x60e00d875717f6 0x3f240c4c2430159 0x7bc2d68183142e 0x2b20c5c01b0eae) (w 0x27f451183091c36 0x62c4e883cf07a2 0x1d5c0f785ad0d86 0xf3c2e8418b8036))) (q (q (w 0x1b0c018801b13a2 0x3fbc2e842398b5a 0x2fec129c5ad0d86 0x1c2e985730472) (w 0x7bc0c58a371ce2 0x25c43c780ed0eae 0x16b4018801b18b2 0x1e3c00d815881db)) (q (w 0x1e405480ed15e6 0x32fc0ed407980ca 0x2ca2054c86910ba 0x19cc66540ed856a) (w 0x1b0c0ca890902b3 0x3ec0d2418b88d2 0x16542c68069032b 0x399c34081da8473))))) (q (q (q (q (w 0x9044568ba50072 0x8e47b7878f0532 0xa1e66585950d86 0xa361b586811ccd) (w 0xaf615982af03b5 0x163405c81951eee 0x1e3a1aec28d0b2a 0x8e41438f6f0136)) (q (w 0x1efa11ccccb06ba 0xa1e3e78a990a5e 0x1760b2857b00b9 0xdcc0ed826f0342) (w 0x2cc43538fdb00f2 0x163401888491206 0xebe68985910b2a 0xb141fcc9cf0f41))) (q (q (w 0x330c2bd87cf0caa 0xe5c03c82d688eb 0xdc47fe805d0342 0x87c2ca858d06d6) (w 0xebc204846d0882 0x30342e1859680bb 0x30ac14e42d78a02 0xe4c852864b03f6)) (q (w 0x36c0d08cc305ae 0x3ff43448ebb00f2 0x1b0c15f860b0586 0x17cc2ca858d0062) (w 0x11b42208435043e 0x344c7338d350812 0x19da02ec05d075e 0xfac6e886890c96)))) (q (q (q (w 0xd9452482bf0c16 0x17cc02e80d9081a 0xc41d7821f0812 0x298a02ecd130af6) (w 0xcac2ed42bf8c96 0x47466182bf0cb2 0x1b0c52483eb099e 0x10242ca85910af6)) (q (w 0x2646188786857f 0x30dc197878f0c96 0x1a2415f85f313ca 0x1164018857b0d86) (w 0xd94206805d1a26 0x2124204846d087e 0xc3c50a8fce857f 0x102415f81d70612))) (q (q (w 0x1654424840d06ca 0x26414342bf8b22 0x3c40998ccf0f1e 0x1e4112816302c2) (w 0xc43618b510be6 0x165402e8b2908b2 0xafc2c886a71b7e 0x3c1a143cd130af6)) (q (w 0xb0e3618101199e 0x1e3a16bc9a50f41 0xb0c0b080171eb6 0x1f3c2c8859500ba) (w 0x3a3a00bc57b057e 0x2ca403c8017007e 0x15ec15f859500ba 0x16441438b951b7e)))))) (q (q (q (q (q (w 0x5746a38162802f 0x2e5400b8689061e 0xc47338dbf050e 0x5e68985950b22) (w 0x16ca143c33709a9 0xa1c66381fb12ea 0x17459486c303b6 0x5c1b9836b0b2a)) (q (w 0x77470287a0850f 0x1f3c3618d1f0587 0xb0c14d430f8af6 0x1f3c361830f013e) (w 0x26417242c38af6 0x2ca414382c30f1e 0xcdc15f859500ba 0x63c3e74287802e))) (q (q (w 0x19fc14d418f8af6 0x170c0c7878f08ea 0x15ec361869d1446 0x20a43ca418f866e) (w 0x27c8318e050587 0x1e42bd87cf0102 0xebe06d8964861f 0x17640ee830f0532)) (q (w 0x16341e7844107d6 0x1b0c2bd80790b2a 0xa6413583ae881b 0xf544a581dd061e) (w 0x1e42ca858d081a 0xfaa187c6c303b6 0xc3c0ff85d91296 0x1e3a0ffc57b0d86)))) (q (q (q (w 0x8c14d830f9ece 0xebe36185d907ae 0x7ec3c7809909b9 0x63c0ff83af03ba) (w 0x2ca46898459050e 0xcdc15f859500ba 0x63e00b837306d6 0x1411f8cc31819)) (q (w 0x2643c786910c1e 0x15ec36185af0f0e 0x7ec14784d483f7 0x7ee19b845903b6) (w 0x63c0fd840716a1 0xafc00b836b06e6 0xc4689805d1652 0x7aa00bc5950b22))) (q (q (w 0x81202ec0310af6 0x2043c3418f8a42 0x15ec361828f0536 0x1054466845083f7) (w 0x1b0c618803313be 0x16542c684590062 0xd740fd878e83ff 0x63c0ff87870132)) (q (w 0x1fd42ca845906e6 0x242425a828d0b62 0x5c2c8846916a2 0x63e2bd87cf0062) (w 0x1a9c0b180390be5 0x7ec1b2818e83f7 0xc45a88909096a 0x5c23485950b22))))) (q (q (q (q (w 0x168c6c787f4831f 0x1b0c32d869d1c92 0x7ee2bd87cf031e 0x1720ffc5f90f1d) (w 0x67c05981ff197a 0x3a407281db02b6 0x1b0c0fd84b70922 0x5c2ca858d0062)) (q (w 0xcdc2c8818f172a 0x2ce2bd837106d6 0x3dbc3c78cc70011 0x3ec2d9823906ba) (w 0x63c1ea80b301ea 0x39600b846908ce 0x357462d827108c9 0x15ec36180331862))) (q (q (w 0x3d60ed846708d2 0x3d42e1891303fd 0x12d435080e503b6 0xdc41ea80b301f6) (w 0xc419b836506d6 0x5c23384690af6 0x2ce2c8818f172a 0x3841ca819d104d)) (q (w 0x2dc11c8c0b0012 0x5740b18101005a 0x16340188689096a 0x2cc73380170b2a) (w 0x1a0466540e18b22 0x5c0598e6701c2 0x5c0ac8e668167 0x65466540e18166)))) (q (q (q (w 0xdc40ed807900ea 0x2cc7ed80e106e6 0x16442ca858d002e 0x16545fa8374802f) (w 0x164449a81db002e 0x38636188588167 0x1fb43d980671055 0x1ac3c9829f0f1e)) (q (w 0x68428081851f96 0x16542c686c301b6 0x16442348909002e 0x39606c807900ea) (w 0x39471884a90349 0x2cc06c807900ea 0x1634339893503b6 0x2ce66585910b2a))) (q (q (w 0x24d4484845d0a3d 0xf5400180630ce6 0x62c6ae8a9500ae 0x1b0c23484670166) (w 0x5c2c885950062 0x288a072cd130167 0x24d420480e508e2 0x3962c8857b0d42)) (q (w 0xab420a8c530f1d 0x1b0c03c83c71d76 0x68207ac59508b2 0x3aec1378d5d00c2) (w 0x3ee2ca858d0d86 0x3574030806f0341 0x9ac139861480df 0x1b0c07a806f1552))))))) (q (q (q (q (q (q (w 0x11aa037c5950b1a 0x5c03740f5848e 0x1c07e406f8ce6 0x2aa42208df700fa) (w 0x76c485807900fb 0x1634072867300de 0x2cc00b85910b2a 0x16342ca807c80df)) (q (w 0x242c49a867300f2 0x5c2c8859503b6 0x344c55440e58166 0x163403c837504aa) (w 0x75405980170b2a 0x2aa45a6415b81ca 0x56c1e38d1304de 0x16542c6803101ca))) (q (q (w 0x39603780b3002e 0x15ec3cc85950075 0x1ec201dc0d9002e 0x56e39987651352) (w 0x62e3b28a330e95 0x63e3a480671949 0x1f3c0c78a330ecd 0xdd40c5815b0af6)) (q (w 0x5c22c81d50076 0x3943e7806f0166 0x19cc03e403b8af6 0x76c485893500f2) (w 0x16542c680b30076 0x15ba01dc0170b22 0x344c23684411552 0x5c2ca858d0af6)))) (q (q (q (w 0xec19b8031080e 0x36479a8bae80df 0x310c054878e8167 0x36400b87990b2a) (w 0x1aa037c57b00de 0x81a035cd5d152a 0x76c0598f690af6 0x5c2c885951216)) (q (w 0x1e4a054c06f0076 0x3eaa059c6c31cc6 0x2f45b3826b0726 0x2cc3c78835064a) (w 0xe3c7e540b38b2a 0x9d428f8019066a 0x163403a8b670342 0x2cc2b781d50b2a))) (q (q (w 0xc431783370af6 0xc42b740b388ce 0x271c48440bd8af6 0x14041c784b50012) (w 0x2aa406d81a1034a 0x2bc02d8275017a 0x16442ca858d0166 0x16cc0ea8375066e)) (q (w 0x1bc05484670c5e 0x5c01d8031080e 0x5942b887ce80b7 0x16542c6857b0342) (w 0x16c05c856f002e 0x1bc01883370af6 0x7fa02dc0170152 0x2ce01882af01f6))))) (q (q (q (q (w 0x191a05cc3370add 0x91c1c982c516ba 0x36c0d08197030a 0xc42bd80b900ea) (w 0xcc2d187f50b1a 0xec05480b300d6 0x16c2ca8017066e 0x16e03781d50d86)) (q (w 0xf5c1f58bdf061d 0x1ae2bd85b11d6e 0x17444e48b210f0d 0x88c10a821b00d6) (w 0x1bc233805b03b6 0x15ec361803b080e 0xee2c884590062 0x16e3f6841d0ff1))) (q (q (w 0x22035c41d0f3d 0x2bc05b80e90056 0x67c2e185c100d2 0x1e43298655034a) (w 0x1df2034c5950b1a 0x1be3b387a116c2 0x3a40cf8395104d 0x1a466584b70922)) (q (w 0xda42ca858d1212 0x1e64051830b060a 0x102400b857b06b2 0x164401d830d0d42) (w 0x1e3c2e1899c80d3 0x1e402e85f91562 0x11b44848441034a 0x163401886c30c16)))) (q (q (q (w 0xda40ec83370b2a 0x15ec1ac87990616 0xc343508409002e 0xee03485910076) (w 0x1e3a02ec0fd0301 0x16c7a48ab11966 0x1fd400b80310ece 0x363a034c57b0f9e)) (q (w 0x15ec3e780690b46 0x164401d86a50cb6 0x163c3e740698fea 0x5c2bd80690153) (w 0xec2ca83c480d3 0x1ec03a846c815f 0x16340ed8aa900f7 0x19d46df80170b2a))) (q (q (w 0x164401d86a50ce6 0x2ce03480af00f2 0xec352815900d1 0x2cc0ea807d0b22) (w 0x19d433980af00f2 0x5c01d86a500d2 0x5e2ca85910b1a 0x25ec01dc8050e81)) (q (w 0x45c52c8dfc80d3 0x252427684c480fb 0xf641ef853702e6 0x343c12940af8362) (w 0x105433187f50062 0x114c1eb83d90982 0x4540a187a708aa 0x2a64819810f022e)))))) (q (q (q (q (q (w 0x1f3c00b874d0112 0x2ce01884590af6 0x1154229807d015d 0x1f3c22c80b30cf2) (w 0x1d3404480170af6 0x1fd41738d0880fb 0x2ce0848db7015f 0x1ec004840b1525)) (q (w 0x1ee0cf81a502f6 0xcd43c788e71d9d 0x29f40908c730726 0x163403d80f10012) (w 0x2f1c03e85950b22 0x19743fb407b81c6 0x1ee00b87f500f6 0x11ec03d8aa10ef9))) (q (q (w 0x22c3c7407b8fea 0x25a40b28be30117 0x1e1c08085b8816f 0x15ec3a58089035e) (w 0x2e603e80e308b2 0x1c4c1cd832b1295 0x2412889db08da 0x16c461e85b90242)) (q (w 0x1ec45280b91562 0x38c01886c3083a 0xc43fc87f500fa 0x3524661883280f7) (w 0x344c2bb817b02fa 0x38c00b803100f2 0x1ec05cc07d01b2 0x329405b87cc80f7)))) (q (q (q (w 0x116403d87450112 0x11b203dc57b01c6 0x30c459a843f0812 0x1b0c32085a308aa) (w 0x15ec3dd847b08b2 0x1f2400b87c70cba 0x1f04018807d01b2 0x1d0c3e48089083a)) (q (w 0x2e43fa807b0f76 0x1f406c80310af6 0x176461d85b280f7 0x1b0c48e855b0db2) (w 0x7e407180170af6 0x1ec58180b780fa 0x2a643b140b98112 0x116405c81af0212))) (q (q (w 0x1e1a05cc08900f6 0x303c05b40bd9c82 0x1f4c3af8353017a 0x224455878f0172) (w 0x5c03e874f01c6 0x2de03d857b08b2 0x1d143a880b30e71 0x1f407180b70af6)) (q (w 0x11f203dc07b002e 0x16ac38a86d117aa 0x25405282290c06 0x267c55840b3811e) (w 0x114c3c384151862 0x1164018857b0d86 0x1f9439987ec816f 0x116405982af1562))))) (q (q (q (q (w 0x1ec05b80990f1e 0x1ccc3f240b38062 0x186c05940b788b2 0x1fb431e86c31862) (w 0x32ec18740b3816e 0x17d440a821907ae 0x15ec36180b31c92 0x1ec234801708b2)) (q (w 0xcc0528ad68167 0x7640ea826d04e2 0xc43618c311562 0x1fd402d80b988b2) (w 0x15ec3e780310166 0x2f62bd87ce8167 0x39623d865d0c81 0x39b43d885eb0955))) (q (q (w 0x1e7c52789ce81f7 0xb1407d87c101b2 0x332c07287f5146e 0x16542bd87f10fe6) (w 0x2f4059807b002e 0x392405b40fb8062 0x1e3c05282b31a06 0x32944b180990452)) (q (w 0x5c22c857b0d86 0x3ec05e80b300f6 0x106c29f40b38172 0x5cc23e40b782ee) (w 0x1fd42d687e48173 0x3ee1ee85a301ca 0x2524369862b0a71 0x1fd423d80b9016e)))) (q (q (q (w 0xf7c07d87e90b5a 0x1f0a07dc3dd07b2 0x275403d83a31c56 0x1854114887f0f66) (w 0x3d9c3c78cbd114a 0x114420a84550102 0x2cc665849301f6 0xc422c801700f6)) (q (w 0x1f3c01887f90d86 0x187456e40178af6 0xf7c2ff84530172 0x1fb4651841907b2) (w 0x332c24985a3017a 0x5c22c807b0166 0xae200bc0310ff2 0x1ee10682cf0672))) (q (q (w 0x72a059c8830fe9 0x18f417840bd8b5a 0x50e16e87f481f7 0x1fd20acc2e10fe9) (w 0x19443fa415b8cea 0x63e32a87f48317 0x1a1a0cac5ad0fe9 0x20b43fa41978c7a)) (q (w 0x69631e85b2833b 0x1fd20fdc64b0fe9 0x19243fa41ff8c9e 0x81e31e848e840b) (w 0x1fd2111c6710fe9 0x12243fa4239890a 0x9be24587f484ab 0x1fd2139c64d0fe9)))))))) (q (q (q (q (q (q (q (w 0x19cc3fa427585ce 0xa3617587f4850f 0x1fd2147c2e90fe9 0x18f42d842bf90ca) (w 0xb8631e88ce85bb 0x1fd2173c63d1205 0x27ac3fa42e9923a 0xbc66f287f485d7)) (q (w 0x2ada185cabd0fe9 0x2b143fa430f8c7a 0xdae40587f486bb 0x1fd21bac9310fe9) (w 0x18f457c439b9586 0x101e31e8af6875f 0x1fd2204ca230fe9 0x2d1c3fa440d970e))) (q (q (w 0x115656d87f48883 0x1fd222ecae10fe9 0x18f458c4467972e 0x11c650b87f488d7) (w 0x1fd2098c1310fe9 0x18f434244759582 0x12165fb87f488fb 0x1fd2244c8810fe9)) (q (w 0x18f46cd448b93a2 0x12464b987f4891f 0x1fd2249c81d0fe9 0x18f463844ab960e) (w 0x12de31e8b98896b 0x1fd225ecb630fe9 0x295c3fa44c1981a 0x135643887f4899f)))) (q (q (q (w 0x1fd226ece710fe9 0x3d5c3fa45019402 0x148631e8e128a3f 0x367a297c63d20a9) (w 0x18f476b45378c7a 0x156e31e89ee8aab 0x1fd22b8cdf30fe9 0x18f453a45739abe)) (q (w 0x164631e868e8b1b 0x1fd22cacd4b0fe9 0x38cc3fa4037806e 0x16b685287f48b2f) (w 0x1fd22d8c7090fe9 0x15d43fa45b39dd6 0x170682187f48aeb 0x2eba2e1cf190fe9))) (q (q (w 0x18f459f45d18c7a 0x17f658987f48bf3 0x1fd2305cf510fe9 0x3a243fa460f9b8a) (w 0x184e31e8c048c23 0x1fd230acd6b0fe9 0x15dc3fa462b95e6 0x18be31e8bb08aef)) (q (w 0x1fd2253c63d094d 0x18f45c846499b92 0x17362e687f48c97 0x1fd2326cd570fe9) (w 0x18f4477464f9a72 0x194e5c487f48ca3 0x1fd203fc63d00fd 0x3e43fa45d38ba6))))) (q (q (q (q (w 0x19565d487f481f3 0x1fd20e5c1cb0fe9 0x18f40f5437786ee 0x6e00d87f483d7) (w 0x1fd2211c4230fe9 0x127c3fa41cd839a 0x11fe23f87f4893f 0x1fd232ccfdd0fe9)) (q (w 0x145c3fa46638cf6 0x173e31e85ce8a2f 0x1fd2313c63d0c4d 0x18f4177442f885e) (w 0x142e28587f485df 0x1fd22f5c5eb0fe9 0x12b43fa4495892a 0x18f631e87a2895b))) (q (q (w 0x1fd2338cfdb0fe9 0x19c3fa43118622 0x19603287f480cf 0x1fd20c1c1830fe9) (w 0x1e43fa425384a6 0x3d607a87f480f3 0x1d0a05ec0bd0fe9 0x1f42d046739eba)) (q (w 0x20843d9407d8b36 0x1ea47f987c08ceb 0x19e654782068cef 0xe5a017c02f044d) (w 0x2f2a113c48510f6 0x69463c467b8aa6 0x6140d0467d849e 0x3a643c040db81b6)))) (q (q (q (w 0x70c14941858fbe 0x1a0616784ae8cff 0x1612294c5670a51 0x13a45cd46858a92) (w 0x5dc5a181ac8d0f 0x16141f985450d8e 0x2e6c08781150b12 0x1dbc2e0879487e7)) (q (w 0x257c0cc85a08d13 0x2fc06280770436 0x149433840398072 0x666162818e80ef) (w 0x1b82338c5251e7d 0x29744aa468f8376 0x1ab458b46918062 0x6e60dc83768d6b))) (q (q (w 0x1cb438f83f70931 0xce419f86e30daa 0xfde06f837a867f 0x20a20ccc65b0331) (w 0x197467746d7811e 0x1b861a489428db3 0x398233ec67d0011 0xa5c14d824d034a)) (q (w 0x3b943ef42978d86 0xf442f382e68dc7 0x63447687c885cf 0x1bee01b859a8ddb) (w 0x211a384c1290b9d 0xf5c66f471386ca 0x1cb6274897e8e3f 0x636376818d0f51)))))) (q (q (q (q (q (w 0x14ea376c7dd0e8d 0x2422399c8a318b2 0x6143db47358446 0x3e41be86ba830b) (w 0x3e611184d508ea 0x1c405f843d0301 0x1f6a05fc17d00b2 0x38b40c085410b06)) (q (w 0x6d405f817d09d2 0x1c40cd880d0a26 0x4cc0a08149101a 0x364001812b036a) (w 0x2fe103803680e3 0xc095814712b1 0x245c42b413381b2 0x4ac0da813302c6))) (q (q (w 0x1c603880d90006 0x4ac038813f12b1 0x2992038c0d90006 0x319a099c07102ca) (w 0x4fe00180d91d02 0x4fc3c780990265 0x1c402c805f1b6a 0x16606c80030256)) (q (w 0x1eb202fc1bd123d 0x15042674071900a 0x4fe18c83be8267 0x383c49d8385139d) (w 0x1ec57741418682 0x133a03dc3a31086 0x4a43244147806e 0x5261d08e1e8253)))) (q (q (q (w 0x58e1df8f3b035d 0x16720bec39f0775 0x24a4304869108da 0x88e2b580310337) (w 0xc247e480f505d9 0x10241e8845c85db 0x1b1400d84dd05da 0xdac10c81950c6a)) (q (w 0xdf6002850903fa 0x10dc2cc82ed09b9 0x1a6c1ea8435169e 0x11c42f381cd050e) (w 0x8640ca863506fa 0x14240fe800506d6 0x65469e8c16839b 0x6c176c1cd0c6a))) (q (q (w 0x13742e1818286fb 0x94a0c1c1950982 0x1c2e981db017a 0xbb4018862b0306) (w 0x65431a8c1706fa 0x734284836b0432 0x16541fb81a2817b 0x1c14004835b051e)) (q (w 0x6c2f589930842 0x330c64289048307 0x68c0db8d7084a7 0x179c34541a18342) (w 0x62c0d0837517ae 0x198c019805704a6 0x1e40c18007118e 0x65431a801b0062))))) (q (q (q (q (w 0x3640e6836b0432 0x273428480bd03f2 0x52c314830a80af 0x2cc0f983251f92) (w 0x18d421c83d515b2 0x1adc2cc40bd832a 0x272435a41838062 0x2f426081830616)) (q (w 0x102400384dd091a 0xffc20183e30842 0x145c28080b307aa 0x15c0ca86350872) (w 0x1b140d18078817b 0x12444ec80d9085a 0x125412a85c30952 0x145c0598653050e))) (q (q (w 0xdd432b86350872 0x122a0c1c195017a 0x68e31981d50bea 0x8e4210800307d5) (w 0x15c31a84390a02 0x7360ca80bd07a2 0x17d419586b50981 0x75400d84e11ade)) (q (w 0x145c05986330346 0x195c1e886350872 0x7340c18195017a 0x18d421c85011852) (w 0x33b2059c507032a 0x1a6c24540bd899a 0x2f40c5830b1366 0x2f62838057032a)))) (q (q (q (w 0xa4013869d19e1 0x122c07a837b000a 0x76c2048ced07d6 0x72c4e489b30b32) (w 0x2f402b81950c6a 0xf9c1378008804f 0xf3c013830b19da 0x18d461889fd09ea)) (q (w 0x18c2838057032a 0x27f2031c0b30736 0x65431a806307a6 0x141c1e9813080c7) (w 0x3d605980630c1a 0xc2c676801b0b31 0x110c21f80bd004e 0x18c283805707aa))) (q (q (w 0xf3c098402781ea 0x2cc031860d0a0e 0x5dc0d64027804e 0x40c6d54057811e) (w 0x6bc0b9872080c7 0x1b0402b80630356 0x2f666589b28167 0x15f207ac57b070d)) (q (w 0xa443d941318036 0xa8415186d48307 0x68e66585988317 0xa2a038c58500e1) (w 0x11c17a41cb83aa 0x26044d283231c0a 0x16842f68bd6839b 0xdcc03c85250d4e))))))) (q (q (q (q (q (q (w 0x87c6eb8079036e 0x4c400b85250d4e 0xccc3cc425386e6 0x1a9c02882558202) (w 0xa2e00d81d5057e 0xdec2398f910991 0x1e643d0831f058a 0x6c2d7833706c6)) (q (w 0xbd64c787e485db 0x204414785eb00b9 0x75c00d81010f32 0x162c17a805d80f2) (w 0xa2c27484670b26 0x94c2d787cf05da 0x29cc3e642ed8036 0x3d243c7430b8eca))) (q (q (w 0x8a45ff87cf0ece 0x1762185c30b12c6 0x1b0c1b181f316ae 0x168c18543258bd2) (w 0x52c2748b27084a 0x6c2f486c30516 0x107c553878e8517 0x1e6414582151886)) (q (w 0x7540eb82ed064a 0xa2e361801b04a6 0x1e642c980510d4d 0xa2c06c836f0792) (w 0x1f3a145c01b04a6 0x94c109825505ea 0x87c35384e90036 0x1e82176c28b0436)))) (q (q (q (w 0x17643e783d712fe 0x6c36182ed064a 0x87c35384e90426 0x1d6a145c28b0436) (w 0x6ac1a0816506a2 0x31f46b283bf15de 0xbb601887a1098e 0x338c07e842d033d)) (q (w 0x10ec197828f175a 0x9c12981d70d86 0x1a8c10980790516 0x1a9c28d858b0b26) (w 0x1f3a07ec21b043e 0x164c2c580fd05da 0x95435386a309d2 0xa7c109821b043e))) (q (q (w 0x9c00d825303ae 0xfba07ec0790516 0x85411084130822 0x16845eb85ed0d4e) (w 0x1eba0cfc0170d86 0x20144c7808111ae 0x13a4621878f035e 0x7ec02e419f833e)) (q (w 0xafc351858b0a36 0x2acc1b182550432 0x7540cf81010f32 0x9c07e807904a6) (w 0x95202ec01b0516 0x6c3cc8363057e 0x107c3a040fd83aa 0x1a9c10a880512f6))))) (q (q (q (q (w 0x164c0dd80fd00a2 0x1e412981d700ba 0x3c1a028c01b0f9e 0x14406c87991b46) (w 0x4c4028c2530036 0x117434d847080bb 0x11fc1b5850903fa 0x6c0018ae507ce)) (q (w 0x18d424f40fd832a 0x1fdc20787b2832b 0x67e3fc87c30f42 0x24604b80910d8d) (w 0xa0c4b8804d074d 0x33c17b8bd30122 0xd54190831d1196 0x8ac3d084450fee))) (q (q (w 0x2641f04091876a 0x11e44ad850d02ee 0x151c4b7861d0902 0x186c35d87f90d56) (w 0x258c3ed85ff04be 0x1694187857b0832 0x2424350840307a2 0x1a4a04bc7e50fda)) (q (w 0x7562ef85b707ea 0x7ee29c858108a1 0x14fc0238acb0e01 0x13b44a484570a72) (w 0x3b2109c47b09ee 0xe9c2a240ed837e 0x161422f821580ae 0xfd4651421b8b12)))) (q (q (q (w 0x1faa115c5810a8a 0x24aa129c031083a 0x8661b189af0432 0x1e3c79e8f4b03b5) (w 0x95636180810132 0x142211ac2351301 0x9607e802507ce 0x6c36286390755)) (q (w 0x115207ec1230b2e 0x25143fc853f02ca 0x6c07e84e708e6 0x943f6841907ce) (w 0x7fc1ca428b806e 0x14fc2ee81650bae 0x1fdc3b383490d32 0xa2c3ed85110a26))) (q (q (w 0x2b9427485970f42 0xf9c07e84e708e6 0x6c01287ed0832 0x14fc552831c83ff) (w 0x144c3fb87670692 0x1fb420c87a10a22 0x9cc70d83988517 0x195435e81650d7e)) (q (w 0x1f6c4a287f90a7e 0x7fc0ee81f50516 0x139c2398ae50b2e 0x10641f3801b01fa) (w 0x9601b80250fda 0x3f63c785192139 0x13a404c821b035d 0x7d63c787db0f42)))))) (q (q (q (q (q (w 0x162471681bf1705 0x31220ffc4e90fb6 0x943c787e5010e 0xe5c2fc82ad1f72) (w 0x35347a1829f03b6 0x1e840da83c71b6a 0x8840ae408781b2 0x3c428981b72112)) (q (w 0xad615a87c28517 0x1e3c16284450639 0x91c3d08c950726 0x14040308396848f) (w 0x3af4798406184a2 0x6b40408ded053e 0x19d41dd42bf876a 0x7847ce42ed8f86))) (q (q (w 0xfec165825b041a 0x6ac1c4838b05da 0x78633a877d0f66 0x1f3a185c9810f9d) (w 0xc5c1c4430f85c6 0x19d43d981ab05da 0x131c2268588864b 0x1d9c08481af1b3a)) (q (w 0x1d32195c7db0f9e 0xd54297435194ce 0xdbe048843286d7 0x1fb20f0cc5903c1) (w 0x1c3c05543738b4a 0x14c44de437590be 0xdf63f28f9108a2 0x12c41c2c17b0909)))) (q (q (q (w 0x9bc28984e08717 0xd441ccc7cf023e 0x1d9c6fa838b0ece 0x173436243518716) (w 0x1541c382ba8717 0xd443d0838b0f66 0x37d407142bb8ece 0xaec1a887a10716)) (q (w 0x5ee0bd85768577 0x1cb21a8c6f31c1d 0x152c2a785a11482 0x2e343d9438b8a82) (w 0x15ec3e787a1070a 0x16cc3d943858576 0x3643e180050746 0x1ecc19485bc8737))) (q (q (w 0x3643e1839b02f6 0xaec01887f9070a 0x3642de87c282f7 0x1ecc1d187b30652) (w 0x396406c87c30577 0xf265b4878e870b 0xb6c670894f06fd 0x217c64a863901d6)) (q (w 0xca401880d90792 0xf22075c0071272 0x24e419480eb182a 0x271482940eb800e) (w 0xb6e00389390062 0x1b1c1cf82a90d99 0xcdc5ed83bb077e 0x20a416d80110106))))) (q (q (q (q (w 0x1f0c06480eb100a 0x1fe472c87b301b2 0xe1c3a68767070a 0x3964018858f0f9e) (w 0x66a075c3850ff2 0x15ac01880eb036e 0x3132075c3850ff2 0x11ec07587a109d2)) (q (w 0x3943fb419b82f6 0x2a0c2d182dd05ce 0x66c2d08bd70e0a 0x15ec00b87cf00b6) (w 0x6dc0bd80070d86 0xb6e6fa86090ff2 0x144c3e7847b1899 0x5ec07587a109d2))) (q (q (w 0x45c16d903286ff 0x35121c2c0eb0f42 0xa2c01f83cf0816 0xe143e7811f2112) (w 0x140db82db06fe 0x1e84149897a8517 0xb6e145874d01d6 0x2a0c3fb82e705b9)) (q (w 0x1fe45eb87050db2 0x5c018805b0b42 0x1c0cd868f0d86 0x1d9c07587a102f6) (w 0x1f3a02dc2db0516 0xb6c02d817b81ea 0x16c0dd903280b7 0x3ac3d0828b0526)))) (q (q (q (w 0x167a075c4d100b7 0x704289857b1232 0x45c3e782930202 0x28443a6419b81d6) (w 0x66e02d877d0336 0x1f0c7bf82bf1699 0x2714608428b81b2 0x1e3c42180d7066e)) (q (w 0x3dfc00281ad0132 0x1fe406c87c31ef2 0xa2c3d980071272 0x66c3d0805b0af6) (w 0x1df43fc855301e6 0x782079c05b1efe 0x66c3d080d90192 0xa44045428b80b6))) (q (q (w 0x1d9c304874d0516 0x1e8406c87c30212 0x3dfc0d580f30336 0x159c2ce408b80b6) (w 0x1fda145c0311a8a 0x13a4288850f1616 0x1f3c07980d90f86 0x1d9c0cd87a10116)) (q (w 0x16c7bf8d2a85b7 0x1c49c84e108e6 0x66c3d0808b0f9e 0x68c173c0f30062) (w 0x1e8430482db090e 0x1f3c07980310336 0xb9c2cd41a38116 0x36402d82db038e))))))))) (q (q (q (q (q (q (q (q (w 0x3cc018819b0f42 0x11644fd42db8346 0x2efc17383d70b32 0x68c3a682db0a26) (w 0xc404587cf1272 0x1c0cd87a101e6 0x1d3402d88008117 0x29c20cdce9d01e7)) (q (w 0x16c0cd8079002e 0xf7c17d41a38116 0x1e844bf855307b2 0x1e401880d90ff2) (w 0x132a16dcf7f0efa 0x1143fc42e781b2 0x1f3c16d819a85f7 0x16c0d184e90a26))) (q (q (w 0x14a417d419b8116 0x1df4292895f084a 0x182407941a38972 0x1141e5826681e7) (w 0x1df43fb80f30ff2 0x16c04587c30732 0xcdc619857881e7 0x3de402283bb084a)) (q (w 0x1160d1877d0ff2 0x182c2d78c950791 0x1143048563092a 0x68c25c8f7f01e6) (w 0x22c0cd83990f86 0x104142404580b6 0x2bfc3c740f3996a 0x3dfc3be8d430cf6)))) (q (q (q (w 0x45c07985630ff2 0x1140e180d90f42 0x16c04583990972 0x113c29e40f38336) (w 0x3cc27481b112fe 0x11406c87a1022e 0x22c02d8f7f0732 0x1f3a022c19b0a82)) (q (w 0x1142bd807905ce 0x116045805b1efe 0x16a420c8aab12c5 0x3ce38586e70e06) (w 0x1544079893b0905 0x290c4b0853f0a9a 0x1d9c7bf877d0192 0x1fb420c85b500b6))) (q (q (w 0xc3a02dc08b004e 0x16c07581010212 0x116022808b0ece 0x3643e1828f16bd) (w 0xa3c387405b823a 0xe6c7bc408b823a 0x3ae06c87c30ff2 0x3e6a079c28f1045)) (q (w 0x6cc03a80db0a82 0x1143ed80070792 0x1b7400285b30f66 0x186435d40db81e6) (w 0x9c4749419b866e 0x36c107819b1c36 0x1fdc02287db0f9e 0x142d987b301d6))))) (q (q (q (q (w 0xd5c1b0808b00b6 0x3e0a045c0f30dba 0x1ecc045801b06ea 0x1143ed80050b66) (w 0x41aa045c11d051e 0x22c33a82910b9a 0x16e06c804500b6 0x1f6c14785f11539)) (q (w 0x1034274826f008a 0x3ac38c408b8036 0x1fdc76985730ff2 0x6c13781270116) (w 0x1f6c06c87c3051e 0x1d9c01a805b008a 0x22e26c805b80b6 0x6ac06dce450429))) (q (q (w 0x1e8402287db0fee 0x11482d40eb80b6 0x47c27040eb81d6 0x3ac274880301e7) (w 0x22c137801b008a 0x1d9c28c80f281d7 0x6c13780eb14f2 0x16e02d87a10116)) (q (w 0x27cc3fc898b099d 0x1a8410284de8117 0x1b142e585bf01fa 0x3c9a075c01b01b2) (w 0x3ce40f8d3f037e 0x78c18e8e4f0641 0xbdc46840fd90a2 0x187448386f701fa)))) (q (q (q (w 0x3643d08e8d0d5e 0x3f62a3850509fe 0x1a84162836d1849 0x3f432d86311212) (w 0x1fb42d780f90ff2 0x1e841c087e5048e 0x1d9c19b825901b2 0x22c0b4801b0d8a)) (q (w 0x2aba07cc3c306e2 0x133c09587f90a8e 0xdc21187ed0832 0x18e407589cd004a) (w 0x5a400d86c501f2 0x3641e183710116 0x3ac67381da81d7 0x13a404540eb8c22))) (q (q (w 0x111461340eb81d6 0x1e3c0378fb9004a 0x3ff40b482ad072e 0x3644858d3f03b6) (w 0x18446b1874d053e 0x3cc0e440f989d2 0x3e43088d630afe 0x3ce075808b09d2)) (q (w 0x353c0b4801b1989 0x21d4600827301e6 0x1a9c10f81db1ffa 0x184407c83c10d4a) (w 0x364075808b09d2 0x1e3c222832081d7 0x98415540f38f42 0x25ec70783bf05ee)))))) (q (q (q (q (q (w 0xc8418f81e703c6 0x41c3d083410fca 0x42643a640f98f42 0x2d84079897b0efa) (w 0x3e43e187a1020e 0x1bc7a987da81e7 0x346413780bf01d6 0xd243fb850b0d4e)) (q (w 0x3e43e180f3066e 0x1be09a801b0f42 0x139448881f11a4d 0xa4413a8129066a) (w 0x22037c01b00de 0x6c2068b250b62 0x3dfc2d6878e81e7 0x11cc20c853f1c06))) (q (q (w 0xf9c1eb801b09c2 0x21a444d40f98fda 0x2243c7874d0c72 0x56420c84571c06) (w 0xa341f3800907ae 0xf9c00480610fda 0x6746c240fd851a 0x16426841278012)) (q (w 0x1660808127000e 0x6c04e85130df5 0x207c29d409d826a 0x358c45641279efe) (w 0x49c0da8087072e 0x11cc27283ed080a 0x196400d8c1103fe 0x4a602c809d0fb6)))) (q (q (q (w 0x207c093855d0b09 0x1e3c22283228257 0x41c1ca8227058a 0x3643d081290ece) (w 0x27409587da8253 0x3ee43be8b610ece 0x1643d0801b0252 0x201c02d412981b2)) (q (w 0x2fa095c009033a 0x1394273814d0472 0x1c00d839501fa 0x2fe02c812b0252) (w 0x18401b86bd1699 0x3f42738273017e 0x6c02c812b0252 0x29e43b340bf872a))) (q (q (w 0x4ae06c878a81fb 0x2740ff80f909c9 0x5fc09480610256 0x2fc0b28fb900b6) (w 0x3ef402cc01b00b2 0x6d45c1808680b7 0x3643d0805b01fa 0x2740ff405b82ca)) (q (w 0x6d4672808680c3 0x13842398037024e 0x2741ea87db00c2 0x6c7488123085e) (w 0x6a202cc05900b6 0x1d9c07587f70692 0x16c3ed80d90f42 0x6f41bb406180b2))))) (q (q (q (q (w 0x1d9c0308b610efa 0x16c06c87a100b2 0x16e113878e80b3 0x124431890730f41) (w 0x13a42d786970cb6 0x18602c87c306a6 0x2892043cf7f057d 0x19a4333809d875a)) (q (w 0x1fe434c86970776 0x13a40ca87e5158e 0x1fdc1a988f7084a 0x1f0c28987670a22) (w 0x1843fb40bf80b2 0x16c408387a080c3 0x940048043001a 0xd4c274804500c2))) (q (q (w 0x144c3b385110fee 0x21a006c0590f86 0x3405f85670ad2 0x3602c87c311ee) (w 0x21ec6ef406180de 0xd041d5806f808a 0x18401280f30f42 0x3402c87c30ece)) (q (w 0x247c0db8b4c80c3 0x3df2043c01b092a 0x182403681c11c72 0xd54465806f11ce) (w 0x11400487c30f42 0x106404385b10fee 0x6541f187ed07aa 0x8e423984e500b2)))) (q (q (q (w 0x18400d800d09c2 0x1662036c0450012 0xdc03683ed106e 0x1b600d800d09ca) (w 0x3a7422c8a130e99 0x328a037c01b1366 0xd541b787ed1a46 0x94327803700de)) (q (w 0x1643e1806100da 0x6c00684e507ae 0x3cbc2d68f30801b 0x6543f68a1f103e) (w 0x11cc1eb87db07da 0x6c270800d09ca 0x3bb440f8a1e80c3 0x2441b7878f0fda))) (q (q (w 0x1b63e180ab06aa 0x186c30b82050d41 0x105c3f68b8504a2 0x11cc4a28a1f082a) (w 0x133c3fc85470d1a 0xf8c201806d0116 0x1f6c004806107e2 0x11cc137803700b2)) (q (w 0x3400d84e509c2 0x2f4c1d38c4280c3 0x112c40b878f1892 0x151c4f087ed05fa) (w 0x7ec3fc841b0832 0x1f6c3e1808b0e6a 0x3102036c7e500b2 0x1fb420c81fb158e))))))) (q (q (q (q (q (q (w 0x1b43fb835506de 0x193c01483e50f42 0xdc0308025205a 0x139427083d708e6) (w 0x343ed87c30036 0x2b44374402580b2 0x151402b86c702e6 0x2c2c4858508be)) (q (w 0x343ed802509d2 0x16b42bb81f48053 0x1f6c342877d1f72 0xa401284e9001a) (w 0x1a5c0cc831e801b 0x340808ee6804b 0x6ac0b282268053 0x18600681230202))) (q (q (w 0xa403083410ecd 0xa63d080590f86 0xa43c78e190019 0x360068101185e) (w 0x1852014c0311831 0xc44aa40598036 0x1b6018892880c3 0x64a037c6371979)) (q (w 0x18dc0e5408783ae 0x6e00d851e8117 0x11aa05fc10902a9 0x1a043a040eb83fa) (w 0x6b471e87850e96 0x3f241ca40f38f1e 0x17fc12f8c6481f3 0x2f9a07ec41912c6)))) (q (q (q (w 0x11041758359138a 0x1f040bc846e8247 0x6ec82641278f52 0x76c15780528253) (w 0x26641ab81c1018a 0x38c00b80d9005a 0x4ec2bd87cf0b1e 0x239c0e080c480a7)) (q (w 0x254c04c8281053e 0x4843c7833303ba 0x15ec05480171036 0x3643e180530276) (w 0x39b469b878e80a7 0x9c16288b9071a 0x1400180eb066a 0x5e40fe813b0d86))) (q (q (w 0x2bf414e40a98062 0x350c3b6878f0746 0x24ec05481010242 0x15ec3e780310d86) (w 0x14c0bc81fd0276 0x14e2029c7b30e9e 0x2a32054ca410a9e 0x2e405b8647083a)) (q (w 0xec41dc40c588f6 0x2dc36386f917a6 0x3dac77f86610172 0xcdc16280c50ffe) (w 0x16e4524833504b2 0xc400582450242 0x7f42da80530702 0x191a062c47b0e9e))))) (q (q (q (q (w 0x1bd42d386410cca 0x2dc36986d10e2e 0xc4c23d841d0172 0x16d402983810016) (w 0x2de01880c5093a 0x3e3c19b8fe30775 0x3340bb83330d8e 0x26462189710202)) (q (w 0xc400580b70faa 0x2de3a781fd0af6 0x26b400f81a50bb5 0xa7c58f81fd182a) (w 0x1b0c05b878f052e 0x1d3c0fe80530af6 0x1d3c74f8cd0803f 0x7f4255833705d2))) (q (q (w 0x158205bc01f00a6 0x6419b80b7054a 0x12ac32680270926 0x7f43a7801f05d2) (w 0x6602980170006 0x124c0ee82291d69 0x7e70c805305d2 0x254c0f880211d99)) (q (w 0x6ec2b7402181b2 0x36641108999018e 0xccc19a83371c46 0x27f41ad90870042) (w 0x5c01886c301b2 0x15ec70c827700a6 0x7c16e8bef0452 0x4a2010c0030032)))) (q (q (q (w 0x26642b7908713b2 0xcdc16c8d99071e 0x1406c8333066a 0x15ec70c80530062) (w 0x8a40108d610452 0x7c16e800317de 0x15ec01881eb0032 0xc40f54021803e)) (q (w 0x8437f857b003e 0x7c16e80530006 0xe0298b770032 0x210c3d78dfb1775) (w 0x2200cc7cf1f42 0x5740b080f1005a 0xe7c19f401f8366 0x2bbc1de83bf0b4a))) (q (q (w 0x2382010c7ed1196 0xcb441482371122 0x44c0be87ed1166 0xb63d98329050a) (w 0x14e19488d90f65 0x1ecc14286d7074d 0x23c36340b78d9a 0x5dc36940c58a8a)) (q (w 0x3ae5e187a081c7 0x3052090c6c31cbd 0x140c38041298e22 0x161c213804b08f2) (w 0x6b44ad8e990b0a 0x3664050412b8a92 0x3840fc823f0496 0x4ee64881888143)))))) (q (q (q (q (q (w 0x24320a6c6d30d81 0x161a0aace4709a6 0x58622d84530852 0x6bc40280950001) (w 0x5b43c4416980ae 0x5e45a487b682db 0x1dfc0d6417d82ca 0x305449581548313)) (q (w 0xd942bd813103f2 0x1d9a0aac57b0402 0x129a0aac1550166 0x146476f84e3138a) (w 0x4941b2881b108e 0x4c40aa87670402 0x12ca0aac0b30af6 0xa642328c591ff2))) (q (q (w 0x2c405d81b30dd6 0x12a40ae815f007e 0x191c103800907a2 0x206c3618473138a) (w 0x2483180fa807f 0x100406e8897060e 0xfc27183ed07a2 0x4c46c4881b058a)) (q (w 0x20e4092857b0402 0xabc1df80b4807f 0x48479740b1853e 0x2412080b1014a) (w 0x2ee1eb80d903b6 0x2ec06ec86f1f2d 0x2ee1ab83370d86 0x2d144fb81dd0ab5)))) (q (q (q (w 0x3cba07dc3d701b2 0x1b0c07d80b1014a 0x1bb207dc3d701b2 0x20404480c11e4a) (w 0x9a413588411e5e 0x76c210803301f6 0x10140cb80bb000e 0xfb41e783d107fe)) (q (w 0xcdc16e82010d86 0x38ba003c3d706ae 0x1c2e781f70046 0x1e1ab82010d86) (w 0x8fc4fb82c10c8d 0x173c0ed82c51966 0x80406c86c31956 0x4c416e8839024a))) (q (q (w 0x1b0c06e40238af6 0x3060bc87a88177 0x1edc320865f07c1 0x5e43d784b30f62) (w 0x6b406680dd80ae 0x14ea07dc1af02c2 0x1ccc06e8daf1eda 0x32407480df126e)) (q (w 0x90423e86bb0012 0x2240528e1b04d6 0x964239827701f6 0x80409881db0162) (w 0x4845f640a581b2 0x2c405280330486 0x11cc01180bb03b6 0xcdc1ab800709c6))))) (q (q (q (q (w 0x4c436182dd007e 0x15ec100815501b2 0x36ba003c839024a 0x27c0c680f101ce) (w 0x1aec135862708d6 0x28414d8d1f08fa 0xefc1dd829f01c2 0x1d3c06c81310d86)) (q (w 0x38dc60a833703f2 0x4a441c885f03b6 0x1c2bd8201024a 0x3f44004400782aa) (w 0x5446c9809b02ae 0x1d415780c3018e 0x1af44518f6d0366 0xb840ed85410402))) (q (q (w 0x3db40d981808047 0xb6418388d51146 0x1504011893f15c6 0x16242c2845908c2) (w 0x49441c800709d2 0x1d9c0aa857b0262 0x8540c440078166 0x1b1c2a240238356)) (q (w 0x114c00983f50067 0x15c0b9853508a2 0x218c69980f8807f 0x27e6498ba5108e) (w 0x2862c4803f0b0d 0x15ec1008081013d 0xad43a6409f8d86 0x77413d829b027e)))) (q (q (q (w 0x14c436f85a70b76 0x39141fa83fd08a2 0x1cc44f085450456 0x23c36986c70e2e) (w 0x25a4089810d0102 0x1b0c05081ab035a 0x4c405987670402 0x16242c3849b0af6)) (q (w 0x33c24086ca8143 0x6ac0d680950236 0x278402b803f0f4e 0x4c405980070142) (w 0x15042c4857b0972 0x25408d403f8b0e 0x28602b8829100a 0x1612003c0070f41))) (q (q (w 0x2c643580a589fa 0x2ee3be881f02d9 0xe9c10d84fd10d5 0x29438340c380ae) (w 0x2540b986d3018a 0x1fdc06181af0356 0x29602b845b08be 0xfa062c8cb0e85)) (q (w 0x3ee2052c007014a 0x3f040ed40c78322 0x47c0788e4b1eaa 0x1b0c44d80c70012) (w 0x8040d98d930a32 0x117c01140c78af6 0xefc19b801e8047 0x31c0d7829f0202)))))))) (q (q (q (q (q (q (w 0x5941948bbd013e 0x2ec07687c30046 0x80405285191c5a 0x117c22c80b30ece) (w 0x15ec0988007007e 0x324c0ed4007a11a 0xc34182818e803f 0x1edc37087b8807f)) (q (w 0xdc2038bd6813f 0x144c2cd859f014b 0x2fd419340b3800e 0x14647a740bb9112) (w 0xa6c78f829c818f 0x23dc052859a81bb 0x1c27340a5800e 0x3a614a878e81cf))) (q (q (w 0x3c61a9874f1781 0x19aa052c0a51a89 0x18fc57882fd08be 0x151c4f089f31d1a) (w 0x2bea07ccfb10746 0x24dc06140fb800e 0x1b4c786411f900a 0x4c604a8bd08243)) (q (w 0x181209fc1730355 0x2f720a8c04d009e 0x1c2be415597aa 0x5764f38e0082af) (w 0x57e8318e570729 0x1a920b6c8af1571 0x1e3a0c0c35919b6 0x1c3e74189847e)))) (q (q (q (w 0x38741a286b8831f 0x324c162878f063e 0x269409f8165072a 0x1c3e5810b212a) (w 0x59478b419184b2 0x24ea0c9c1ab1886 0x1c3e784fb02fa 0x65e1d185bc82fb)) (q (w 0x5f43ae819982f2 0x1f3c0188fa11e9a 0x37720cdc157000e 0x3d340cd8da71782) (w 0x2e346d3419b800e 0x3d343e7819b01b2 0x454000419b800e 0x15c000ceff02d2))) (q (q (w 0x1d7c3b6865d0172 0xc4189817d0ed6 0xe040ab800705e6 0x2f0455141698336) (w 0x15620bec0070f32 0xe540e282c50112 0x594457817d078a 0x1f3c3cc81af0356)) (q (w 0xc40cd81691b4e 0x1d720b4c00702ae 0x1e640bec0d9032e 0x26a40cbc80502f2) (w 0x1c7a687cf1f42 0x14820cdc1570062 0x1f4c3af87bb06a6 0x67600381570062))))) (q (q (q (q (w 0x4240d78255187d 0x2d9400041a389f6 0x1d7432e80b900ae 0x6740d1876b0eda) (w 0x5a4018831301b2 0x60ab819b0702 0x6ec0b4c38b0a71 0x315461f80b9089e)) (q (w 0x1074567419d8ffe 0x1db45ea80e51776 0x12ec009819d09f6 0x6bc0d58c2d008e) (w 0x46d387cf0f32 0x1c0ab8031002e 0x18841d686b08003 0xd3c363886b0d9a))) (q (q (w 0x2543c781f90032 0x6bc62180c1008e 0x3247d080d91276 0xcc4080812d0302) (w 0x2434352865b1f92 0x75c0ec82f306b2 0x401884e9000e 0x13bc27c81570006)) (q (w 0x3d8c0ed4013831e 0x1d043d88f4b057a 0x2043618805083a 0x310c3c781af0112) (w 0x55c0188fa10212 0x76a00cc013031e 0x86408480e58326 0x427480130032)))) (q (q (q (w 0x5e40be4013831e 0x6040ae815e8033 0x1d5400c875b0432 0x4c3b6847b1542) (w 0xc42748003031e 0x2a2009c00102ae 0x11ec05c84c91292 0x6bc04a893b008e)) (q (w 0xc47d080070f9e 0x13bc27c81570f32 0x6600380130f9e 0x1e3a01ac0070069) (w 0x359462280e51952 0x1c3e780310f4e 0x32a43f140a987ae 0x2eec20e878f017e))) (q (q (w 0x13241eb8f4901ca 0x11ec26480a908f6 0x5940b680070f9e 0x42748019006a) (w 0x55c00380130f32 0x1e3c5f187648003 0x310c20e875b02ca 0x1db43ac8b8d0356)) (q (w 0x4c3e787990002 0x60ab8031000e 0x36400185b300f1 0x3ee45a481a28027) (w 0x6606c800300f2 0x8a4435861d0c05 0x8d41cb86c70fe2 0x5940bb878f012a)))))) (q (w 0x6ac09f8c43035e 0x4240cd80191b4e 0x13ec27c84ef0ffe 0x55c0188007031e) (w 0x42414240198002 0x35831e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,122605747986521),(1,123710024900743),(3,1827031),(6,14429937778),(9,1013432524255715442),(10,35737349513230),(11,15101321425),(12,1117015313335656473),(13,68312536884846371527663730),(15,842272098110210202),(16,70726403662499259624120368),(17,517967288897822746),(18,63473070155292609173970966),(19,129208120254578),(20,1139534415279661201),(22,8633913959253042200631),(23,70124486732194071538966663),(24,16980386015),(25,3579087224648625111046),(26,14966800409),(27,14832820338),(28,557135888056761243597829972110),(29,102264245239824),(30,1139534413333717165),(31,115461137539186),(32,139102583791803),(34,1843347),(40,1121520017240039538),(41,102262299394103),(42,1179707),(43,11),(44,1017936123883069554),(45,842257801707143214),(46,136904164319346),(47,8302034751047589175453),(48,1139534414742790297),(49,224851805790218),(50,8634089659020661194866),(51,75264155680205243925020687),(52,12483428374),(53,8633895950355446554678),(54,1139534415548457120),(55,1058442131310518414),(56,1008908577287110678),(57,8375646064413279936594),(59,1121520014421336178),(60,1013432524591038578),(61,37783175091511413495488558),(62,8302025743846790660240),(63,1053968771004129330),(66,213858971205649),(67,70730536273670254154342569),(69,8671005642625155195053),(72,1117019163639423023),(75,75264635336087407525814387),(78,2535600813684069037527286506037300),(79,623996740063354523317495586841),(80,387342007170957330),(81,117659959230615),(82,1013428127349866653),(85,9150621010532305518689),(86,9298217483321826730154),(87,842273743283347481),(88,14315218390086012469320),(89,1013428124397052057),(90,105565599694912),(91,837699770750697512),(92,712723),(93,1013416029769113745),(94,9187491979584224264337),(96,105565599039515),(97,4464548956787840573463),(98,7084198309174954033168),(99,1139547609352282265),(101,10201030711),(106,138554169368635),(107,8523220017002955939900),(108,1581239),(109,544988887467352087),(110,8781483443984602022030),(112,8523400165387843002538),(113,224851939966982),(115,118211594469526),(116,792727004046802990),(117,102266796138547),(118,1121502421832638609),(120,9150449835259397087257),(121,70729023456002026031177754),(122,123709487816849),(123,8117409665079062012051),(124,563003284097818650),(125,118761684959258),(126,32342381497763845858476038),(136,391845606865551379),(141,25993897478173524536410118),(143,544988886058098743),(144,29319735037954828017942534),(145,1121513967241830514),(147,8633941019884945670191),(148,1040432131384664214),(149,299616249703310025736692318214),(151,53332488175631),(152,224854087524367),(153,139104931954781),(157,1058470172212715693),(158,824258249356419210),(159,180243),(160,391848905669009433),(161,100617462112370),(162,8781690619463736828070),(163,139104932782194),(164,35738087735325),(165,1121523865665241272),(166,436862908958326790),(167,139103926190122),(168,58830448975883),(169,63228831522871),(170,2398310943704054194182),(171,1835231),(172,102816485367922),(173,136905640812658),(176,6510190606),(177,8781438400284364046358),(179,224853819105294),(180,37388756518826913186155204408609226762),(182,1121515067021893786),(183,35738087669789),(189,123705595404374),(193,12282355770),(194,9150593969141519941714),(196,102815948431406),(197,1842007985212497967),(198,1135012671697158205),(199,1826902),(200,554664542114155368603531534361),(201,12550774806),(202,129208120172658),(203,963853891530088472),(204,100613703082043),(205,1117015315617874009),(207,1135043458425634998),(208,606658629444567784278776234124),(210,15705333875),(220,7121285471904203939954),(230,34457595853724774448676870),(231,1035927975759634514),(232,71938170577938265384550415),(233,222104838832168),(234,544999333499256905),(240,864793393506443282),(242,4612167936026800963631),(245,138554170327155),(257,562985691509088281),(261,75264118782209098832527513),(265,36574249195347686021283846),(267,8486367013419199496214),(269,53332219977751),(270,224308761469016),(273,1139534411521564825),(278,32340684347767820887670790),(280,463903200903553035),(282,1058448728514027575),(286,14905446625006609326090),(290,1121523313090437255),(292,1008908581313708087),(297,69521536667040292847534167),(299,5030616993865876554747850454548614),(306,59927343505434),(313,134704335839346),(319,1058442131310518411),(322,1523734),(323,136905641074802),(325,1139534415212970144),(326,102816350888050),(327,100617327632498),(329,10200997911),(339,9150449853955188408377),(341,1918682085339255078928),(344,9298276030114432434290),(347,8634112154473641459754),(348,262461424392744853085664690216),(349,102266863329345),(350,98967926202513),(353,102266795638798),(363,12214525966),(366,15436898419),(369,1035946121862733938),(370,105562780327950),(374,105565599793208),(375,950359589014364275),(376,139103322153074),(378,126449743486998),(380,26598766360467848302870543),(383,15704653921),(389,14361747482),(392,824258247879999602),(402,864793393505951770),(403,1013416030574543001),(404,1523739),(405,15034138776),(406,517946396431958042),(415,2515315931222653408423709325582380),(424,292766415130648601),(426,136352328237113),(430,1139534964968824946),(431,1053945129088679983),(435,828762948696744074),(437,9298276011422532919384),(441,128650578813027),(444,1116998273120780440),(445,124258908258418),(446,1035879047492198480),(453,4564057192239613453068681743581194),(456,7121285483449277431961),(466,483375),(467,213858702778378),(468,117268202845092329975832614),(471,8523395679932774948979),(486,9335106467315634643089),(505,517967289367846983),(508,100061397057586),(512,7416487435122425118868),(526,68727195131991),(529,1017931725836279922),(533,58830449418317),(535,968391028141899890),(546,126456051392551),(548,14362787887),(561,378343605217148943),(562,1058442681200550027),(571,34759827421229969580310534),(580,1139547610090455154),(583,138546586230899),(586,9335174024612942643314),(588,112434676557185976996626482),(595,1121512318041210995),(598,76473745582602679024566386),(599,481917599077490714),(600,12482699289),(602,1139547061005746291),(603,9335169522659562455155),(606,1121511768487010418),(608,8338874179505261527154),(609,8634112154473641828406),(613,12214525978),(615,139104932823154),(619,7969808679346279465096),(620,14362787866),(622,1017931175476478066),(654,1139539913442271385),(657,63227757674555),(659,1121523314298642585),(661,8597191663976556691608),(662,614086269754220192650973413528),(663,1135043453257449528),(667,9298276034515498328114),(674,213311766110280),(682,6863017558368448749683),(683,869290946692645017),(687,138550948528252),(694,139103053611165),(696,9187514500331140194418),(698,842269348861263986),(699,102816619380850),(710,7785363769252576936051),(712,69521425950566297642254451),(729,842273746169413746),(734,824194469963718682),(736,68727127629853),(738,138550948364315),(744,842274847359058035),(746,6510043165),(754,2029367053930761338907),(765,68726657867805),(766,1058448727306453106),(771,56630687973431),(772,139103321661585),(775,1139547610090717298),(776,1121515067424546930),(777,1103481976277581939),(785,4021867631414115401768),(786,1639378441399263276),(790,9298276030114096889970),(791,9298280537012527595635),(797,8486502191785355919569),(798,9335169522659897999475),(805,119311172780147),(808,842273197487636595),(812,102816485163122),(822,112434676561689027270869044),(823,134704335314994),(824,9187491977934889467951),(825,9150449851753615007760),(826,105565599793213),(827,8633941019883402051631),(828,8302034748294850281587),(830,4827785478651235886601713935761523),(831,1013416029835419671),(832,4243233054552609906714),(833,19647221482718797465067526),(835,119304729845782),(836,6863008536322431139894),(839,1013431976445845649),(847,56630755123225),(854,1135036313881764015),(864,27381211161),(867,213856219643910),(868,563016481592983602),(870,213308745809960),(871,34456636623030742931537938),(872,222652312666118),(873,224851335921670),(874,224853617901608),(877,152283568488454),(881,1135043460572577885),(882,75264413894063489994137742),(884,606227),(887,34456636596009144026218502),(888,3186995),(899,224306009833544),(900,7932937721842857205875),(905,1121523864993980569),(909,792729752825872427),(911,13355540527),(913,47834259341382),(914,8191178623677325320289),(916,76171477090065447249969249),(923,8781195150378477469711),(935,1499200),(948,9335065933273478987933),(955,9187451394952520015931),(966,1139547610694828146),(968,68725987008571),(969,589312355587743259894876323974),(972,117659959230487),(1026,483350),(1028,123157785346075),(1036,1523759),(1037,828762948495417479),(1040,105563585749051),(1043,12483526678),(1044,483342),(1047,544971292731129894),(1048,842273746907775115),(1051,999917328803635350),(1057,68723839295544),(1058,725165861937872960),(1063,106114751733806),(1064,3099395317540793450536),(1065,139103322218696),(1069,71937727887666724293689483),(1070,106114617548960),(1071,1040432131183337622),(1072,9150593984536427307062),(1076,106114953126063),(1081,15973753047),(1085,842269349062525062),(1094,1040432130981970062),(1096,2398342472200115019817),(1100,4381495708741934918596408827347078),(1103,842274297670213779),(1107,481918149437284378),(1108,1135035761441079388),(1111,102816753819802),(1113,35738087776304),(1117,1116998270905163831),(1119,463901001343385614),(1120,869290946961055897),(1121,1035881796203896879),(1122,563013732344274973),(1123,1071985919098314891),(1125,66524816007216),(1132,517946946456313882),(1138,79169199677487),(1140,15503966230),(1155,1837521980254421017),(1156,1121530463070650568),(1160,8486326530506415587462),(1162,17833685210871661313736710),(1167,1013431976446238880),(1170,15503966254),(1173,102816686727334),(1179,794701),(1181,5838684185),(1185,563016481593032760),(1187,63228093325338),(1198,3210107309380807507974),(1204,213009),(1205,3959660566),(1208,385050),(1211,106114751537198),(1213,180241),(1214,101708516966422),(1215,48384350666807),(1216,5838921754),(1219,126456052408367),(1223,56630755123222),(1224,68725987016733),(1233,1013431975439179921),(1234,5838921742),(1240,9187577553475373555912),(1241,1121520017039089872),(1246,56630755123282),(1247,1067476821644869837),(1254,15772475614),(1255,47832514355250),(1264,8389402704),(1273,8389402712),(1276,1013432526269063352),(1294,35738087784477),(1295,7181402194),(1306,5838921757),(1309,224855966466058),(1310,1842040971433844776),(1316,1040432681274515591),(1317,195164521971718),(1324,100065222246415),(1325,544999332492271641),(1332,95667175825468),(1335,83571004416057),(1344,106114885968032),(1352,116004383023126),(1364,66498742309027761852973196),(1375,48384350699527),(1379,1139531660124684344),(1381,6241755206),(1394,8523395679932774531207),(1397,1121523315976364201),(1399,68723839295536),(1410,999917878962176014),(1414,68725986951197),(1421,9187519002281500024982),(1425,14563418192),(1429,68725986951245),(1431,139103993299117),(1436,5050894465311299362994449282572462),(1452,6510272537),(1453,63228831531095),(1458,68727597441077),(1461,15503966267),(1464,1121530462131069129),(1466,563016481593065532),(1467,12550856750),(1469,544992186337779753),(1478,5838954551),(1482,1121523315305160857),(1485,63227824889878),(1486,63227824889926),(1493,1121523315305357481),(1501,63228831522838),(1502,102816082509963),(1503,1013428126947156118),(1504,1116998272919207993),(1509,7181402138),(1513,1747432393037717551),(1514,27179311110),(1515,123709890822301),(1516,8302034751047790559389),(1519,1040428282691068039),(1523,119311374639250),(1529,106115020095641),(1534,126456320278550),(1536,12550750355),(1546,1040432681274695830),(1552,517946396499173414),(1562,1103445137805860914),(1567,136349106503695),(1569,385046),(1570,3691372569),(1572,463901001410535438),(1573,56630687907854),(1576,5838921775),(1578,1116992773616238712),(1580,12483526683),(1584,126449676271630),(1585,164378196393990),(1596,8781690634858845749382),(1602,121510397894802),(1604,139104597393580),(1605,139104597393579),(1606,130307833036971),(1609,102816082665626),(1610,15772401839),(1612,55919534564749182701256838),(1613,864793393237590071),(1616,12550750230),(1621,968374537145409671),(1623,1058470169796796554),(1632,1013431976714305625),(1637,123709286916241),(1641,8228076619823022727334),(1653,1121523315976298665),(1661,8486466123397393989648),(1668,102816283287577),(1676,8597218688323234226386),(1678,106115221545133),(1679,1071953480082833547),(1682,792729752825061391),(1694,15503966383),(1702,106115020071065),(1706,517972787999858726),(1734,102816619380883),(1747,9150548930945954291766),(1753,1053947871424413722),(1755,544998782669103126),(1759,136903225057464),(1761,1071962826737049773),(1769,8523238036351483216022),(1773,71939609680763665520124038),(1786,1013431972486389905),(1792,842273747645841542),(1794,47832514355238),(1806,222654258888719),(1812,106114617442449),(1813,123708011569297),(1826,8120967241),(1827,6863017558368784269427),(1832,824257699600760999),(1842,213858971246598),(1844,131407344877615),(1845,14160846907),(1846,68723839295538),(1847,270248417060904986),(1851,91812912316438),(1853,1135043455740936289),(1857,106114617417881),(1859,123708011643037),(1867,544999330344738857),(1870,1013431976714248337),(1873,3691102215),(1874,16624648692778191305195530),(1876,481918149437308975),(1880,950361788171845811),(1889,139104932937909),(1890,1071985919098577035),(1896,15053083652733704405030),(1902,9187491980680044454033),(1914,8486502173637977514081),(1915,1035952721415782575),(1917,8633895944856009097242),(1918,129205166882955),(1921,34456525915544701768908806),(1923,1425430),(1926,1837521980254511180),(1927,62871559003796005113151628),(1930,517973337956999210),(1941,136345952157783),(1943,15704047630),(1957,8781474434036165386382),(1961,8302034753247350628509),(1964,53332220239894),(1967,66524816048183),(1971,5369282607),(1972,106114483200145),(1982,138548934615096),(1983,1277979),(1985,1425467),(1987,7181443101),(1991,6752183906659150979086),(1996,136904768684089),(1997,53332488675387),(1998,3959660558),(2000,1135009370880311383),(2001,100609676410927),(2002,16040943662),(2003,123157785346095),(2008,6510190618),(2014,10470252679),(2022,102266795638811),(2028,9150449853405433594033),(2032,1035930174715650106),(2041,58827831918639),(2048,517972784979566639),(2054,63229100089386),(2061,139104597393589),(2066,128655343083563),(2068,138550948364302),(2071,1139547609419407541),(2088,1523886),(2094,3959873561),(2108,53332488445978),(2113,544992183451983894),(2124,106114617417873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2550710 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac0ed816502d9 0x63c08480a98326 0x6401a80bf80a2 0x66000815709d2) (w 0x55c0cd80010025 0x2f040b1875c806b 0x1ce40e681b903ba 0x1d5404a81650f1e)) (q (w 0x26944c08c4312f6 0xd46d38799146a 0x4361819b0702 0xd600c80070ebe) (w 0x1db400381970eb5 0x660ab80190062 0x6400987990151 0x13a4003803500a2))) (q (q (w 0x92000c00102ae 0x47ac40139522 0x4a00cc7990f9e 0x2e6c0c740138692) (w 0x960c781090002 0x1e7201ac69f0fd1 0x210c7f040a9931e 0xc40008fa1098e)) (q (w 0x1e400185fd06a6 0x401380d9042e 0x42401380010152 0x63c0128027006a) (w 0xd2072c00102ae 0x42c01280270026 0x55c000818f01ca 0x1fc420e87fe81cb)))) (q (q (q (w 0xa7c0fc8cd28217 0xe8c1d283bd0f1e 0x4b42d987b6825b 0x1eda096c7a50ffe) (w 0x4b419b8843015e 0xc43ff87a50006 0x1eda057c0650f8e 0xc7c10182c51a12)) (q (w 0x943e380af1176 0x42401880350ffe 0x40ab80e5031e 0x76c0ee8144815f) (w 0x3a1c19b803f1c0a 0x13143a884731ed2 0x25fc1eb8c5512f6 0x42405780d90f4a))) (q (q (w 0x55c0c786c3006a 0x3ba01ac0250002 0x3c18184a10db6 0x11c09c8137098e) (w 0x6ac0d78697027e 0xd40788065030e 0x55c0128001031e 0x3e0c7810901ca)) (q (w 0xd401280130f41 0x3643cc8001031e 0x1db2007c007001e 0x3c3b3401393e6) (w 0xd61f98b9c801f 0x263c40285a901f9 0x106455f80570dd2 0x13142998070807f))))) (q (q (q (q (w 0x1c09140658356 0x33ec0dd879280e3 0x26404480670f1e 0x436181af0102) (w 0x1c03881db0006 0x55c03c800f00ba 0x263c7ac87d680cf 0x63c084806680e3)) (q (w 0x14ac3514067804a 0x5940b688af0946 0x1c03284bd1276 0x3c0ad81090002) (w 0xd04781831e815f 0x30402380950282 0x1e8408481ab035e 0x164c07b8be681cb))) (q (q (w 0x39405f84bd0b16 0x1c17980af00f2 0x19c0c78025001e 0x2d640c8879a815f) (w 0x2bc0ed806500ce 0x940c7810900ba 0x302032c001001e 0x6ac0d7833b05f2)) (q (w 0x63c084800101ca 0x19e01280670f42 0x146c554826b1941 0x19c05f858b0b26) (w 0x2bc0ed806500f2 0x424012800f00ba 0x7741904065831e 0x36400c406782c6)))) (q (q (q (w 0x663ed8065000e 0x2be308836913f1 0x2f543d88715007d 0x201462181ab0326) (w 0x2bc0ed84c707be 0x1e643e78001004e 0x14403280d9000e 0xfe0078019004a)) (q (w 0x76c1ee819317f9 0x94028897f015e 0x1e643e780a9001e 0x36401f8001000e) (w 0x22a000c01900ca 0x1d9a007c0d9055a 0x13c62540018002 0x26f423b808f035a))) (q (q (w 0x162408a8acb08be 0x661ee898f0b0a 0x292460a811d0cf9 0x58c0408337111a) (w 0x400386c3035e 0x5b400f402583f2 0x41b08554803f 0x6ac0b2801e807f)) (q (w 0x146075807e803f 0x269400f80810dc9 0x19600086c3022e 0x9202ac0550305) (w 0x31e43a780730202 0x1c00186c303f2 0x960ab818f08f6 0x1141948efd0011)))))) (q (q (q (q (q (w 0x1e3c001897102ca 0x76a012c157004a 0x4ec127803f027a 0xc400080ad0d5a) (w 0xca47628e00807f 0x25c462181011222 0xb7401f878f0d86 0x960ab8003004a)) (q (w 0x94018800703d5 0x2e343dc402582ae 0x1cdc4d2403f8f4e 0x1b0c3d387c9022e) (w 0x1e9a022c0070f9e 0x1c224407382a6 0x1e9c11a803e80ff 0xe2c22785388117))) (q (q (w 0x6dc23d80b90992 0x260411a808f18b2 0x22c3d08117134a 0x1e3c01880170002) (w 0x9400387cf00fe 0x33ac00f408b82ae 0x11408b810b0a4a 0xc400087a7007e)) (q (w 0x1c3e7807f0f1e 0x22c0d28157004a 0x113c0db8168803f 0x107405c84c90ef6) (w 0x5c000847b146a 0x1ac4d2808f022e 0x943e781570116 0x7c1294045800e)))) (q (q (q (w 0x22c02287f300e6 0x1c01287cf0062 0xc6ed401f82ae 0x1742012c0070d86) (w 0x7c06c8d1d047e 0x1ae4c08efa808b 0x1ce6a688c103b5 0x155c3d08117104e)) (q (w 0x70c00380d90f9e 0x22e0ab801f0002 0x22c03fc07f0f1d 0x76a045c01f01b2) (w 0x22c5f98557008a 0x55c00f80010386 0x7e00f80d900fe 0x7e41ab8143065d))) (q (q (w 0x3052022c01f0002 0x1b0c033408b81ba 0x1ce039800080cf 0x2a600f81d70ae9) (w 0x7c02c81591ded 0x2b600f857480b3 0x217a057c6c31b85 0x2f7c0048257051e)) (q (w 0xabc68f8cd301c2 0x7c36181f903b6 0x241478366817f 0x440d801f04fe) (w 0xaf47a5885a81c3 0x21a04dc6c30136 0x11402a80bf0566 0x7c0ab8027004a))))) (q (q (q (q (w 0x19c40282a6804b 0x1f3c08b81ab0182 0x94022c7a1000e 0x49c3e74025a0a2) (w 0xbdc3774067800e 0x26044e7808f012a 0x196c45486b3134a 0x1e840a586a1066e)) (q (w 0x15a41ea85270bce 0x14942d085410aca 0x1f3c00b8027004a 0x1e40db8031000e) (w 0x960ab8001003e 0xc405a82bb0abd 0x292c2d5402782ae 0x55c01887f8810f))) (q (q (w 0x38409e8e50817f 0xa7c19b846519a6 0x3860008aef1086 0x744188806f03b5) (w 0x201441481010102 0x29c0c180bf01c2 0x7c00086c3004e 0x2d945e940278626)) (q (w 0x1edc04c86c71f1e 0x2fc1d2806f8f52 0x244414780090086 0x310c080810f022a) (w 0x943e780270f1e 0x55c001801f000e 0xa3c04d8008814f 0x1d041bd809b8286)))) (q (q (q (w 0x312c391808908e6 0x1ebc3d883dd0832 0xc00387cf003e 0x2d2070c1570b5e) (w 0x7c04d40e58332 0x6a04dc1570006 0xc400f80010562 0x26c07240ef82ae)) (q (w 0x1ba04dc02501c2 0x40408781151cda 0x26c3c780671886 0xb1400387cf017e) (w 0x55c00180090086 0x29c2d780ef051e 0x3c1a021c01f004a 0x1c3e78117008a))) (q (q (w 0x6a021c0430f42 0x9c2d788a90136 0x1504018802520a2 0x6dc00b85250b42) (w 0x41b2801f00f2 0x3c3a00dc1570086 0x1e3c3a08075055e 0x22406085c50eee)) (q (w 0x6bc0d580810132 0x17403b81db0062 0x14942d08bd70a82 0x40db80170086) (w 0x1c3e7811700f2 0x55c00f801b0f42 0x31644c086888037 0x1c3e7803f003e))))))) (q (q (q (q (q (q (w 0x55c018801b01b2 0x1e3c2ab8072804b 0x943d081171886 0x70c06c80070f9e) (w 0x6e00d81570002 0x55c00f80030b65 0x25ec0628c3e8007 0x7bc14d8039053e)) (q (w 0x324c05481db00ba 0x6bc0d5808102ca 0xc3e787a1022e 0x6c00b80070d86) (w 0x55c0008079036e 0xc2244025803e 0x1c012878f004f 0x7c0ab80790036))) (q (q (w 0xc7c4bd8672804b 0x16bc01c862d058a 0x2040b28235015a 0x6dc00b81af0356) (w 0x1f3c3d081170002 0x1e402c80070006 0x55c01880250036 0x14940324017803e)) (q (w 0x1e843e78001002e 0x7c0ab80790006 0x1e2001c0070036 0x6c00f8157004e) (w 0xe001878f000e 0x70c2ab80af064d 0x36403f81570002 0x22a000c01b0006)))) (q (q (q (w 0x1dba001c1f90252 0x1e3cd87950baa 0x6b408080810005 0x391406140038356) (w 0x5e49b87b70f2a 0x1e9a00dce6b09c1 0x4bc371854701b6 0x325200fc1ad0356)) (q (w 0x5c3d640258002 0x9e3048292802f 0x2362018c7a5187e 0x40406b40398746) (w 0x1f3a021c3a3100a 0x1bd2022c117032a 0xbdc06782d51c3a 0x1e3c31c800280b3))) (q (q (w 0x5e4001405d92e2 0x1ecc1d2878f0c72 0x47c281821a8007 0x1fdc3d0828500cb) (w 0x19e3ed80030f66 0xa4c6db817b104d 0x1da2037c6090eb6 0x1d343e781c10a26)) (q (w 0x45c1498325033e 0x20a440287a10112 0x1ecc194806700ba 0x44e640678002) (w 0x1d622d8b2a80e7 0x1b5403bc9070439 0x8ea03cc0750696 0x943c7407f98c6))))) (q (q (q (q (w 0x22e00086c48113 0x87204dc4db0b19 0x1d4722870709fa 0xe847378a1c814f) (w 0x469e40a982d6 0x6aa057c78f015b 0x3d9a05fc1af0262 0x1c2477a40c3897e)) (q (w 0x1f3c2798034818b 0x1e8400080c4806b 0x1fdc40c878f006a 0x349419640c580ce) (w 0xa7c0ee8329035a 0x1e3c3fb88cb105e 0x31418982cf0122 0x2463d987db00ce))) (q (q (w 0x7a062c29f0e35 0x125c428401f82f2 0x1804312860481af 0x1c9c39884990706) (w 0x36e1ce839f0daa 0x38611782630c01 0x36c10882091aa9 0x36e2d283bb077e)) (q (w 0x1a0c36880830359 0xaac04281050206 0x1da2041c1d30d9a 0x1de4042c51d036e) (w 0x21433a40e58002 0x20a042c00114de 0xa43b385e111ca 0x2b1c32d84e90d2a)))) (q (q (q (w 0x1f9433a856b0d7a 0xa61df839f073a 0x15ac0db8cc1158d 0x404280290cea) (w 0x44168807e8053 0x52413c825b0092 0x2160b7896b1f3a 0x13a42898b5b0f9d)) (q (w 0x1df42b581b70b36 0xef4537808501ca 0x1fdc2fb80290776 0x43d9809100ce) (w 0xca41be89468053 0x116427485130f9e 0x15ac0db80610b36 0x1d9c042c67500c3))) (q (q (w 0xf32072c00106a6 0xaa404140ef8376 0x1d9c07788e50e9a 0xefc1cf839d0cea) (w 0x20e000808501ca 0x1df40a482d103c1 0xeec1a9876700c2 0x2443d980290106)) (q (w 0x1fe400080670fee 0x18628987ce8053 0xeec1a6820d0c45 0x1ac41318b750862) (w 0x2bbc3fb865d0746 0x19040ea80d68107 0x98c04187e50b4a 0x8341a686b10862)))))) (q (q (q (q (q (w 0x197457783bb16ea 0x19c3fb87b30746 0x14b2014c7c30052 0x3d40dd8ccb00da) (w 0x1b6000856b0c12 0x20e00087250665 0x222042c549025d 0x3141c6409192e2)) (q (w 0x32ac19b82c5077e 0x477a80830e4a 0x1d9c1a982ec818b 0x1f6c02a860900da) (w 0x3142d7835d00db 0x6ac08081ad0102 0x19c01489710f1e 0xca43d987f70122))) (q (q (w 0x150419b8ac6818b 0x20e2798f2b0106 0x1f6c178806d0f1d 0x4044b8878f0106) (w 0xa406287cf0356 0x1e82036c3290fee 0x1d32032c1ab00ca 0x25a43d087db004e)) (q (w 0x39ac26040278356 0x194013408385c6 0xca43d987f700da 0x120c369870c804f) (w 0x9e01387f880cb 0x3c0a036c3290121 0x38144e7817703d2 0x1ebc3ca82a71302)))) (q (q (q (w 0x192033c02900ce 0x2f2c374853f0a96 0x6b4008808f0832 0x9c3d883290356) (w 0x19625c802900da 0x3ea062c2bb004d 0x35e2a389f309d2 0xe2473780cf0141)) (q (w 0x2f0409a81790356 0x12e403283a31086 0x19a032c0c5004e 0x132a033c7b716ca) (w 0x1943e7806702f2 0x1b3a013c027018a 0xc7c1d680d32106 0x30404840658776))) (q (q (w 0x151c83c4067804e 0x391406880328123 0x446d99079011e 0x3043e388051052) (w 0xce01380670f52 0x120c0848e9d0eb9 0x125c2a086d30e1a 0x36cc5e5808f01a2)) (q (w 0x443e080c1016a 0x43d488051052 0xa403380330f7a 0x4541094027804e) (w 0x2d6c1ee80b91776 0x1e842c482488053 0x8e19480228067 0x1f6c01180030f41))))) (q (q (q (q (w 0x26c0408b048007 0x69472380dd0bb6 0x431c8c9503f2 0x1f6a011d02f20a2) (w 0x1622011c0231646 0x1f6c3e78c430186 0x8e0008023124a 0x76c2b68b2f0059)) (q (w 0x31c5ca8675076e 0x12c43b388d91166 0xebc19487b30f42 0xc0118001004e) (w 0x1464019402d804e 0xc011802d09d2 0x118c4144023804e 0x13ac3d980b90a46))) (q (q (w 0x1f3c3ed858909e2 0x3e0a001c0030046 0x8e3fc87b30086 0x1fe43d980390f41) (w 0xe00180230652 0x51c3e781331f35 0xb60568f828047 0x1e3c7d380230f65)) (q (w 0x3e43fc4023815a 0xe63d9803382f2 0xe2021c0951d45 0x1f6c01380030046) (w 0x3240a680a08007 0x404008808f0b22 0x425c88051052 0x3e0c38487b30626)))) (q (q (q (w 0x2e72011c0030f66 0x1c1c78687e507b6 0x12c008810f0da6 0x20144148fb10a86) (w 0x1ecc0bc8f9b0a46 0xe00180230f9e 0x352011c7910ff1 0xe601b87b3099e)) (q (w 0x3e6c2a084cf0045 0x1b43d980390f9e 0xe3ed8003004e 0xe741cf8891016d) (w 0x1e8402988b3065a 0x8e00187b302f2 0xce01b84cf0065 0x3e6c2a084cf007d))) (q (q (w 0x1ecc01987cf0f22 0x1f6c00180270046 0x428a8b388007 0x6678680188047) (w 0x169406d80e1067d 0x11141d48c208067 0xe602189711cca 0x1f9404b8c350fd9)) (q (w 0x8601980208097 0x209a019c5130195 0x14e2cd8f530cfe 0x19e00083af10a6) (w 0x1edc4bd806f0e81 0x19c28980330526 0x294252857880db 0x19fc270859b123e)))))))) (q (q (q (q (q (q (q (w 0x292037c0010202 0x1bc41381bd00be 0x27c3b3405f8002 0x17c27485130066) (w 0x1a1c347403380da 0x209c4bd88050e82 0x401987cf022e 0x14a019c0d90f42)) (q (w 0x311449240538002 0xdc02985130ece 0xea019c0010066 0x45c474403b9c52) (w 0xce00080330f9e 0xcc036cb6b0f29 0x23a2019c00101b2 0x19c02f408f8002))) (q (q (w 0x3b743a040678a22 0x209c0de897b100a 0xcc03387cf022e 0x3643d040678002) (w 0x12b402f406780ce 0x25ec01d405f8a22 0x209c62181bd0f1e 0xcc02f87cf022e)) (q (w 0x406c806d00ce 0x4080801a8067 0x146400987608037 0x1fb400d801389d2) (w 0x1ecc4028045020e 0x6e0198037099e 0x10c09f89370241 0x6ac40480471eb2)))) (q (q (q (w 0x6c3e78117035e 0xb400b401b8066 0x6c01980d9011e 0x6e00080d900da) (w 0x1d843b6817901ad 0x191432d86a506e2 0x40400984e108e6 0xbcc1d940138002)) (q (w 0xa6404286f910d2 0x97431c87db074e 0x2364040878f0452 0x20a402b83a5065a) (w 0xb635483b502f2 0x1f3c16781070026 0x6c0198805022e 0x1b04076875a8027))) (q (q (w 0x25ec3c786d30e82 0xee02b8c43027e 0x2b9444c80df094d 0x2c6c1b88bab09c2) (w 0x86c3e7875b09d2 0xec0808117020e 0xcc00987ad0086 0x1f6a009c0010036)) (q (w 0x201406c802d003e 0x6e009801b0066 0x4fc36385450161 0x24dc0218057002e) (w 0x6c3db87ad1c8a 0x4e01980d90026 0x296400bd0990f1d 0x3f34003882912e2))))) (q (q (q (q (w 0xcc00980d90f2a 0x1bc28982928027 0x79c0f287ea8037 0x1e8416786810bca) (w 0x1b4437e401f8466 0x23406782cb0766 0x3fcc45382650126 0xb0c78a8187100a)) (q (w 0xed43ce80071f9a 0x400400980d90466 0x4c06c801f0d52 0x164453401f8fda) (w 0x3f341618805095e 0x1e3c00f87ed01b2 0x1f6c06b87f8805b 0xce0bc89810f9e))) (q (q (w 0x61433682111229 0x11cc13083b3030e 0xdec13e86fd0e5e 0xc5c0468e1d0912) (w 0x44c16282c70636 0x12bc45381ad021a 0xcc35481790356 0x4c2d783b5005a)) (q (w 0x1e3c00f87ed0466 0xb0c84c8a58803f 0x1e06c801f000e 0x3a0c3bc402d8066) (w 0xeca019c7630baa 0x1be439584990256 0x8dc32183a70602 0xb3c19685a504ba)))) (q (q (q (w 0x6ac089810d11b2 0x41c01980830077 0x26040d587cf0202 0x1c01686a902f2) (w 0x4c2d780d9076a 0x9400f87db0fda 0x12412e807e800f 0x4446c832d021a)) (q (w 0x1e0038f82803f 0x1eca00cca3b0031 0x1b4411e4007800e 0x22fc624804d04b6) (w 0x25c40868113034e 0x3c19340258f1e 0x19fc009800f8aae 0x1c06c87950526))) (q (q (w 0x4c3d785f7004a 0x1d02012c0d90f2a 0x310c4bd878f1c56 0xa4a012c007004a) (w 0x1c7c1867f001e 0x3643d08013004a 0xdc2898052801f 0x1c08b82930f9e)) (q (w 0x9400788048027 0xa4c08b8060801f 0x37d43cc8284804b 0x400380d901ea) (w 0x45c05987ce805b 0x6f406c87a10526 0xb60168069000e 0x1c0d580bb0525)))))) (q (q (q (q (q (w 0x3643d0802d18b2 0x155c42e83268067 0x6ac009829301e6 0x3164007800701b2) (w 0x3643d08033005a 0x1c33f81aa801f 0x316406c800f0f42 0x3ac43074007805a)) (q (w 0x4272400f8912 0xb600085988027 0x20da019c0010b35 0x427040458002) (w 0x136000891e8093 0x2f62029c001137d 0x468c40598002 0x1860008df480bf))) (q (q (w 0x268a033c0010155 0x476e40698002 0x1be000863a80db 0x19e203fc0010d1d) (w 0x9343c740018002 0x2160f6878e8107 0x1e3a046c24b0f1d 0xa243c7408f8566)) (q (w 0x2565de878e8127 0x1e3a04bcc990f1d 0x15d43c7409b995e 0x28613b820a813f) (w 0x1e3a055c6ad0f1d 0x9dc53440ad90f6 0x15602a878e8163 0x9a011c2770045)))) (q (q (q (w 0x19bc02f4027800e 0x1f0a02fc6a70d4a 0x146402f40b3800e 0x44408c86c680bf) (w 0xd043b3805f0f9e 0xc8c1d48231066e 0x1ecc22280eb1842 0x17e18980b30fca)) (q (w 0x168c0a388c30f9d 0x9c044805f0f1a 0x1c00187a880bf 0x1c00180b2816f) (w 0x1b60dd806c8173 0x40a42e2801f0355 0x17c2fb87b300f6 0xe4059401f8166))) (q (q (w 0x7e00f87b30626 0x10c05f80871da1 0xc5473781750fca 0xce415c82cd062e) (w 0xe8c4218aef041a 0x1f3c01b80328073 0x29203dc117004a 0x943e78845009a)) (q (w 0x20145c6875d0ee6 0x1c3e4905d0b82 0xe43fc40258afe 0x17c34685f7004a) (w 0x1ecc01380b9003e 0x2d40c680b0804b 0xa4c03d81c1036e 0x9401cc0071886))))) (q (q (q (q (w 0x7e00f805f0172 0x1ef406080910f91 0xd041a84025800e 0x1cc00f404d8eda) (w 0x1f04060803a803f 0x7c00387bf0f7a 0x2dc00380030d52 0xec00180248077)) (q (w 0x1f92001c007016e 0xdcc3f240218042 0x9c3468020804b 0x1ecc3e186a90fda) (w 0x12a010c007003e 0x84028819f0a22 0xc4c00387b3059e 0xe0578003003e))) (q (q (w 0x1c3d482cf0ced 0x3a92010c01f0006 0x5d40b8839d073e 0x40943408ea90bca) (w 0x843d982cf0fda 0x3a001c003003e 0xc00f83131d86 0x3c05785ae801f)) (q (w 0x1dca010c01f004e 0x1f243e087b30bf6 0x2d201dc007003e 0x84292803b00fe) (w 0xee00380b9004e 0xee01d80071935 0xdc3bb803f0f9d 0x6dc030807d0a82)))) (q (q (q (w 0xc4c054877d0a4a 0xec05c87b30006 0x1d9a01fc021004e 0x8401f804d0406) (w 0x19c2010c7b30076 0x3c2d784950a22 0x7c05c80030626 0xc01c80270042)) (q (w 0x133a001c0b90042 0x187c428400f990a 0x862f38022803f 0x1542de806d1041) (w 0x1e843e187b30652 0x9c05c8003000e 0x15c401b80bc8007 0xe40c8002800f))) (q (q (w 0x24c04540238702 0xc0c4863d0786 0xe63098c88804f 0x9c32883931802) (w 0x112c0b340278006 0x940538b0d0c0a 0x7a01dc7a10ff2 0x2dec16488c509fa)) (q (w 0x123c03a8e451322 0x1f943fc80250a6e 0xe5c001401f8f42 0x12e16c8002807f) (w 0xa026c2df0005 0x20c001405182b2 0x17e1c7800280ab 0xa030c3930005))))))) (q (q (q (q (q (q (w 0x8c169407b872a 0x1fe0c4800280fb 0xa041c08d0005 0x227c0014087851a) (w 0x2466008002811b 0xa04ac0950005 0x374c001409b8136 0x2a64188002814b)) (q (w 0xa04fc09f0005 0xd7c00140b19b1a 0x2d65bb80028167 0xa05bc5770005) (w 0x194400140b99256 0xf601e80028177 0xa05ec4230005 0xe4400140bf8cb2))) (q (q (w 0x2ae05580028183 0xa020c0410005 0x16c00140ad815a 0xe006800280b7) (w 0x192006c02301f9 0x130c32340238046 0x19608680cf01a2 0xd544c081170045)) (q (w 0x1f0c3f287f70ff2 0x181c3f440238f42 0x1f3c0e7886109e6 0x2b402684b68187) (w 0xb7404d807b00fe 0x1401c404d812a 0x26c03d807f009a 0x13601f809505ba)))) (q (q (q (w 0x272062cf5f0f41 0xb2434a84fd0856 0xdac01287f913c2 0x1e8424783550a6e) (w 0x2763f680c50fca 0x39ea062c1b50e51 0x14dc16280c1002e 0xb74055803b0efa)) (q (w 0x2ac3ed87ed0fee 0x2743e1401785ba 0x1f6c00b803b8fee 0xb7402680ab0452) (w 0x25740614017807e 0x24dc0218e450f9e 0x5c3d0800300ae 0xc2a00bc7db0fee))) (q (q (w 0x1f92026c7a10006 0x8a402a87ed201a 0x3e94463809a813b 0xf1c4bb82fe8183) (w 0x1fdc00f877d018a 0xb7406087ed004e 0xe4030401f802e 0x30404e80bb0122)) (q (w 0x7c01d801705ba 0x13400b82dd0182 0x5e3ed801702ca 0x7e06080950135) (w 0x1fb400680430f41 0x2240b98177004a 0x9400687ec804f 0x6b4032801100ae))))) (q (q (q (q (w 0x4604480270356 0x183c0438147001d 0x2242d780110912 0x10c006400f802e) (w 0x5cc0bb80250fda 0x3616e80ab01ae 0x11ec4d2844b0a71 0x27842a3800d0f9e)) (q (w 0x287a006c7a10ff2 0x10c49b854712ba 0x11c27887f90fda 0x260408b89a500e2) (w 0x2243d080030f9e 0x363ed800f001a 0x32007c2dd003d 0x27401f400d816a))) (q (q (w 0x10401b814e802f 0xc7a00fc0550452 0xf0c19b87a10cfe 0x7c31682c51502) (w 0x3405f81db109e 0x1542d7807f002e 0xde401781c6803f 0x144c2f7828b0342)) (q (w 0x14c1e7843f088e 0xdc64586bf191a 0xb5c3e74027800a 0x273c1a187c2805f) (w 0x1f3c0178a59187e 0x18245e083f88073 0x1f3c26e82c50072 0x16c0428005004e)))) (q (q (q (w 0x3402a85af003e 0x1fc00b80bf03b6 0xe4162807a800b 0x14049808f10e6) (w 0x2fc0ed801f001a 0xa002c07f002e 0x8c3e74027802e 0x1400f8017004e)) (q (w 0xfb40094005807e 0x144c07a80691f7a 0x1f3c4b4874d002f 0xadc149810100d6) (w 0x8a402a81650356 0x12200fc005001a 0x144c00b80910002 0x6ac3e781010526))) (q (q (w 0x594006806b0f42 0x6007801f000a 0x7411184d70c59 0xa4c2898bbf036e) (w 0x2b43d081ab0202 0x20c0b280bd02fe 0x400684d900be 0x22400281650b5e)) (q (w 0x1e8452d8766801f 0x9cc02484e90a26 0xc403086bd0cb6 0x6ac08081ad006e) (w 0x6dc019401782ca 0x10047ec8096803b 0x747de80ff07da 0x2efc217806100a2)))))) (q (q (q (q (q (w 0x1e8400d82930a26 0x6b40808081002e 0x140b2800d0356 0x16bc05e8037001e) (w 0x59426c80010112 0x39dc0744001800a 0xa4c0d7808114b2 0xa4c52c40058f42)) (q (w 0x136400381ab035a 0x3e5b889b0800f 0x1bc007827300f5 0x2422007c0371366) (w 0x5e6658469050e 0x28c002802b0159 0x8940db83e9043e 0x1a9c7bf8dbf0be6))) (q (q (w 0xc8c18f81dd066e 0x5c03d82c5010e 0x1e840408033005a 0x3c01784d9034e) (w 0x1600680010022 0x11b4162897d1b7d 0x5e00b843d00f6 0xb142f68f99063d)) (q (w 0x3dfc02c807b013e 0x69c3d08005002e 0x44007802f09b2 0xbd2002c00d0002) (w 0x144429287cf0f32 0x3ef41f6400f89d2 0x26cc0098045036e 0x6ac01b81010066)))) (q (q (q (w 0x140b284d9000e 0x340008011001e 0x261c000c0af016a 0x12d413684b6800b) (w 0x16002803e800f 0xc72006c0990001 0x1c72007c2c9067a 0x1a541fe85e317aa)) (q (w 0x19740ef83191286 0xd1c74b40118226 0x3c1408283045a 0xc2480d400f8022) (w 0x2008c1d90166 0x16002816512e2 0x1d9a00bc3d71e5d 0x1c17780490a32))) (q (q (w 0x594008803f00f6 0x41c08b81ad0f9e 0x3400081af0202 0x3638f8012800f) (w 0x1403980070f41 0x460398004800f 0x1fb43b385190019 0x26943e781070202)) (q (w 0x2640008011035e 0x123c007400d8002 0x16d43fc87ed0fee 0x6b40d78113021a) (w 0x1400680990002 0x1e840088001000e 0xd8c0f980b8800b 0x1fdc5b28154800f))))) (q (q (q (q (w 0x310c02e87f9022a 0x38c360400d9f46 0x6bc4b88103020a 0x28404c87db0ece) (w 0x3e000800500e6 0x5dc36986c10235 0x25c4033800b019a 0xc4c04c87db035e)) (q (w 0x3c25c8001000a 0x62c053400b80e6 0x3e3fb801516ca 0xb940d680f51efd) (w 0x2c00080d90132 0x13c00c400b800a 0x1f946308161035a 0x404c87db0f9e))) (q (q (w 0x3dfa008c00b00e6 0x26417281ad00da 0x44000800501b2 0x1f3c01487e48023) (w 0x1cc00580110fee 0x1afc136803e8017 0x1df40d6856d02ca 0x76c3f680211f0e)) (q (w 0x22c7348aeb1d86 0x22008c1a50002 0x9141b2808d0152 0x4402e832b02ca) (w 0x140458e6915d6 0x404c800b034a 0x192c07340098fb6 0x6bc08080170026)))) (q (q (q (w 0x2c43fb87db006a 0x24000897102ca 0x2c00080050132 0x1c4c2e480b88013) (w 0x13a43b3801306ca 0x463ed821d120e 0x241c00881250ecd 0x28f43ed8075043a)) (q (w 0x1f0c15187f90776 0x4a008c00101b2 0x146438981250b92 0x4c03c87668027) (w 0xa8c00883370172 0x1f0c3fc80010542 0x400a87db01b2 0x1da008c0d90f86))) (q (q (w 0x25c43b3815100c6 0x940508161035e 0x1f6c3fc80010022 0x1f6c0f5800f0fda) (w 0x2404c87f90f86 0x2c000800501b2 0x3e734808a8013 0x4601e8ec303b5)) (q (w 0xcc42e3804b0c5d 0x3df419b808b0172 0x6bc172810100da 0x4406c87c30002) (w 0x18f40524007800e 0x29bc2974011807a 0x1fdc02484e90a26 0x4c00687ce8027))))))))) (q (q (w 0x1bc403e86c908e6 0x443fc8b6517a6 0x6bc4b88101019a 0xc4c00387f7002a) (w 0x3c06c87c30002 0x400280090132 0x59405b40058016 0x404c8005035a)) (q (w 0xe0028002800f 0x1e843e78c510001 0x70006 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h56 h59 h61 h64 h79 h94 h95 h109 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2550710 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z965 u81 81),(R u98 Z1827 98),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨Z300,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u45 Z2083 45),Z3007⟩,⟨Z512,(R u18 Z1306 18),Z2239,Z3632⟩,⟨(R (R Z667 u79 79) u109 109),Z1447,Z2446,Z3959⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1010 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2773⟩,⟨(R (R Z350 u79 79) u103 103),Z1184,(R u34 Z2137 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z546,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2266,Z3813⟩,⟨(R Z721 u94 94),Z1503,(R Z2487 u128 128),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R Z191 u66 66),Z1052,(R u98 Z1944 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z402,(R Z1233 u120 120),Z2185,(R (R Z3229 u94 94) u128 128)⟩,⟨Z595,Z1400,Z2329,Z3902⟩,⟨Z821,Z1649,Z2623,Z4074⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1087 18),(R u39 Z2020 39),Z2969⟩,⟨(R u65 Z443 65),Z1268,(R Z2219 u123 123),Z3489⟩,⟨Z616,Z1428,Z2355,Z3931⟩,⟨Z924,(R u39 Z1765 39),Z2656,Z4140⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z971 18),(R u98 Z1837 98),Z2730⟩,⟨(R u39 (R u15 Z309 15) 39),Z1159,Z2100,(R Z3016 u114 114)⟩,⟨(R u15 Z519 15),(R u82 Z1323 82),Z2250,Z3697⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4023⟩⟩,⟨⟨(R u65 Z130 65),Z1023,(R u34 Z1910 34),Z2788⟩,⟨Z356,Z1199,(R u98 Z2152 98),Z3177⟩,⟨Z558,Z1375,Z2270,Z3823⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1510,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4050⟩⟩,⟨⟨(R u1 Z206 1),Z1059,Z1955,Z2946⟩,⟨Z406,Z1239,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3318⟩,⟨Z600,Z1404,(R u45 Z2333 45),Z3912⟩,⟨(R Z825 u79 79),(R (R Z1657 u95 95) u128 128),Z2630,Z4078⟩⟩,⟨⟨Z275,(R u82 Z1103 82),Z2055,Z2978⟩,⟨(R u65 Z450 65),Z1277,Z2223,Z3496⟩,⟨(R u15 Z620 15),Z1433,Z2370,Z3937⟩,⟨Z937,(R (R Z1793 u97 97) u103 103),Z2682,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z983 18),(R u98 Z1841 98),(R Z2747 u125 125)⟩,⟨(R u39 Z316 39),Z1168,(R (R Z2116 u97 97) u109 109),Z3087⟩,⟨Z528,(R Z1337 u94 94),Z2255,Z3756⟩,⟨Z702,(R (R Z1494 u94 94) u95 95),Z2466,Z4031⟩⟩,⟨⟨Z174,Z1037,(R u34 Z1922 34),(R (R Z2802 u114 114) u120 120)⟩,⟨Z384,Z1213,(R u98 Z2160 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z563 u79 79),(R (R Z1390 u95 95) u123 123),(R u45 Z2281 45),Z3849⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1525,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4060⟩⟩,⟨⟨(R u65 Z221 65),Z1069,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z421 1),Z1254,Z2201,Z3325⟩,⟨Z606,Z1412,(R u45 Z2338 45),Z3916⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),Z2639,Z4121⟩⟩,⟨⟨Z282,(R u82 Z1115 82),(R (R Z2062 u103 103) u120 120),Z2992⟩,⟨Z486,(R Z1286 u81 81),Z2228,Z3553⟩,⟨(R u15 Z630 15),Z1439,(R Z2376 u109 109),Z3945⟩,⟨Z951,Z1799,(R (R Z2695 u114 114) u120 120),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1000 82),(R u45 (R u39 Z1866 39) 45),(R Z2752 u125 125)⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1179 u95 95),(R u34 Z2125 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z532,Z1349,Z2259,Z3793⟩,⟨Z715,(R (R Z1498 u94 94) u125 125),(R Z2482 u128 128),Z4039⟩⟩,⟨⟨Z184,(R Z1044 u17 17),(R u98 Z1937 98),(R u127 Z2850 127)⟩,⟨Z395,Z1225,Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z590 u16 16) u140 140),Z1395,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3895⟩,⟨Z817,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4064⟩⟩,⟨⟨(R u65 Z231 65),Z1076,Z2011,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z434 65),Z1262,Z2209,Z3415⟩,⟨Z612,Z1424,Z2343,Z3923⟩,⟨(R u82 Z910 82),(R u39 Z1751 39),(R Z2645 u123 123),Z4136⟩⟩,⟨⟨Z289,Z1132,(R u45 Z2070 45),Z2998⟩,⟨Z497,(R u18 Z1297 18),Z2232,Z3598⟩,⟨(R u45 (R u15 Z634 15) 45),Z1443,(R Z2380 u109 109),Z3955⟩,⟨Z961,(R u34 Z1810 34),Z2706,(R (R Z4164 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z966 u81 81),(R u98 Z1828 98),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨(R u15 Z302 15),(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2088 u33 33),Z3010⟩,⟨(R u15 Z513 15),(R u18 Z1308 18),Z2240,Z3635⟩,⟨(R (R Z668 u79 79) u109 109),Z1452,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3960⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1011 82),(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R Z2776 u50 50) u56 56)⟩,⟨(R (R Z351 u79 79) u103 103),Z1187,(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z547,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2267,Z3814⟩,⟨(R Z722 u94 94),Z1504,Z2488,Z4047⟩⟩,⟨⟨Z194,Z1053,(R u98 Z1948 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z403,(R Z1234 u120 120),(R (R (R Z2191 u47 47) u59 59) u171 171),(R u127 Z3260 127)⟩,⟨Z597,Z1401,(R u45 Z2330 45),Z3903⟩,⟨Z822,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2624,(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1089 18),Z2026,Z2971⟩,⟨(R u65 Z446 65),Z1271,(R Z2220 u123 123),Z3491⟩,⟨Z617,Z1429,Z2367,Z3934⟩,⟨Z926,Z1780,(R (R Z2670 u50 50) u56 56),Z4153⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z972 18),(R u98 Z1838 98),Z2733⟩,⟨(R u39 Z310 39),Z1161,Z2106,(R Z3017 u114 114)⟩,⟨Z522,(R u82 Z1328 82),Z2252,Z3703⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2462,Z4025⟩⟩,⟨⟨Z139,Z1025,(R u34 Z1911 34),Z2789⟩,⟨Z363,(R Z1205 u56 56),(R u98 Z2154 98),Z3194⟩,⟨(R Z559 u79 79),Z1381,Z2271,Z3842⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1513,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4054⟩⟩,⟨⟨(R u1 Z207 1),Z1063,(R u39 Z1962 39),Z2947⟩,⟨(R u1 Z411 1),Z1242,Z2197,Z3319⟩,⟨Z603,Z1406,(R u45 Z2335 45),Z3913⟩,⟨(R Z826 u79 79),(R u34 Z1719 34),Z2632,Z4115⟩⟩,⟨⟨Z276,(R u82 Z1108 82),(R (R Z2058 u103 103) u120 120),(R Z2989 u50 50)⟩,⟨(R u65 Z452 65),Z1280,Z2224,Z3521⟩,⟨(R u15 Z621 15),Z1436,Z2371,Z3938⟩,⟨Z948,(R (R Z1794 u97 97) u103 103),Z2683,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z997 82),Z1850,(R Z2748 u125 125)⟩,⟨(R u15 Z317 15),Z1171,Z2117,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z529 15),Z1341,Z2256,Z3771⟩,⟨Z704,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2468,Z4032⟩⟩,⟨⟨Z175,Z1038,(R u34 Z1924 34),(R (R Z2805 u114 114) u120 120)⟩,⟨Z386,Z1214,(R u98 Z2161 98),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R Z564 u79 79),(R (R Z1392 u95 95) u123 123),(R u45 Z2283 45),Z3854⟩,⟨Z814,Z1526,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1070 u81 81),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z423 1),(R Z1256 u17 17),Z2203,Z3327⟩,⟨Z607,Z1413,(R u45 Z2339 45),Z3917⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1739 98),(R Z2641 u123 123),Z4122⟩⟩,⟨⟨Z283,(R u82 Z1121 82),Z2064,Z2994⟩,⟨Z488,Z1288,Z2229,Z3559⟩,⟨(R u45 (R u15 Z631 15) 45),Z1440,(R Z2377 u109 109),Z3946⟩,⟨Z952,(R u34 Z1800 34),(R (R Z2696 u114 114) u120 120),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1007 82),(R u45 (R u39 Z1867 39) 45),Z2753⟩,⟨Z329,(R Z1180 u95 95),(R u34 Z2128 34),Z3111⟩,⟨Z536,Z1355,Z2261,Z3794⟩,⟨(R Z718 u94 94),(R (R Z1499 u95 95) u125 125),(R Z2484 u128 128),Z4041⟩⟩,⟨⟨Z185,(R Z1046 u17 17),(R u98 Z1938 98),(R (R Z2855 u103 103) u120 120)⟩,⟨Z396,(R Z1230 u120 120),Z2172,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z592,Z1397,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3896⟩,⟨Z818,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4068⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),(R u39 Z2013 39),Z2965⟩,⟨(R u65 Z437 65),Z1264,Z2211,Z3417⟩,⟨Z613,Z1425,Z2344,Z3924⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1754,(R Z2646 u123 123),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z293,Z1135,(R u45 Z2076 45),Z3001⟩,⟨Z498,(R u18 Z1299 18),Z2233,Z3602⟩,⟨Z650,Z1444,(R u127 Z2414 127),Z3956⟩,⟨Z962,(R u34 Z1811 34),Z2710,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z967 u81 81),(R u98 Z1829 98),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨(R u15 Z305 15),Z1156,Z2093,(R Z3013 u114 114)⟩,⟨(R u15 Z517 15),(R u82 Z1316 82),Z2241,Z3639⟩,⟨(R (R Z670 u79 79) u109 109),Z1453,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z4017⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1012 82),Z1905,(R (R Z2779 u50 50) u56 56)⟩,⟨(R (R Z352 u79 79) u103 103),Z1190,(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z548,Z1369,Z2268,Z3816⟩,⟨(R Z723 u94 94),Z1507,Z2499,Z4048⟩⟩,⟨⟨(R u1 Z195 1),Z1057,(R u98 Z1949 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z404,Z1235,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z598,Z1402,(R u45 Z2331 45),Z3907⟩,⟨Z823,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2626,Z4076⟩⟩,⟨⟨Z244,(R u18 Z1094 18),Z2029,Z2972⟩,⟨(R u65 Z447 65),Z1273,(R Z2221 u123 123),Z3493⟩,⟨Z618,Z1430,Z2368,Z3935⟩,⟨Z934,Z1781,(R (R Z2673 u50 50) u56 56),(R (R Z4154 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z981 18),(R u98 Z1839 98),Z2736⟩,⟨(R u15 Z314 15),Z1162,(R (R Z2112 u97 97) u109 109),Z3071⟩,⟨(R u15 Z524 15),(R u82 Z1329 82),Z2253,Z3706⟩,⟨Z698,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2463,Z4029⟩⟩,⟨⟨Z172,Z1027,(R u34 Z1916 34),Z2799⟩,⟨Z381,Z1210,(R u98 Z2157 98),Z3196⟩,⟨(R Z560 u79 79),(R Z1388 u95 95),Z2273,Z3847⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1515,Z2525,Z4056⟩⟩,⟨⟨(R u1 Z211 1),Z1064,(R u39 Z1965 39),Z2948⟩,⟨(R u1 Z417 1),Z1247,Z2198,Z3323⟩,⟨Z604,Z1407,(R u45 Z2336 45),(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z827 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2633,Z4119⟩⟩,⟨⟨Z277,(R u82 Z1109 82),(R (R Z2060 u103 103) u120 120),(R Z2990 u50 50)⟩,⟨(R Z483 u2 2),(R Z1282 u81 81),Z2226,Z3524⟩,⟨(R u45 (R u15 Z622 15) 45),Z1437,Z2374,Z3939⟩,⟨Z949,(R (R Z1795 u97 97) u103 103),Z2693,(R (R Z4158 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z998 82),Z1852,(R Z2750 u125 125)⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1176 u95 95),(R u34 Z2119 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z530 15),Z1343,Z2257,Z3773⟩,⟨Z706,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2470,Z4034⟩⟩,⟨⟨Z176,Z1039,(R u98 Z1932 98),(R u127 Z2843 127)⟩,⟨Z388,Z1216,(R u98 Z2163 98),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z565,(R (R Z1393 u95 95) u123 123),(R u45 Z2285 45),Z3866⟩,⟨Z815,Z1606,Z2594,Z4062⟩⟩,⟨⟨(R u65 Z226 65),(R Z1072 u81 81),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z424 1),(R Z1259 u17 17),Z2205,Z3328⟩,⟨Z610,Z1421,Z2341,Z3918⟩,⟨(R u82 Z906 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2642 u123 123),Z4123⟩⟩,⟨⟨Z287,(R Z1126 u94 94),(R u45 Z2065 45),Z2995⟩,⟨Z489,(R u18 Z1290 18),Z2230,Z3560⟩,⟨(R u15 Z632 15),Z1441,(R Z2378 u109 109),Z3950⟩,⟨Z953,(R u34 Z1801 34),(R (R Z2699 u114 114) u120 120),(R (R Z4162 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1008 82),(R u45 Z1872 45),Z2761⟩,⟨Z332,(R Z1181 u95 95),(R u34 Z2131 34),Z3112⟩,⟨Z541,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2262,Z3799⟩,⟨Z719,Z1501,(R Z2485 u128 128),Z4044⟩⟩,⟨⟨Z187,(R Z1048 u17 17),(R u98 Z1942 98),Z2912⟩,⟨Z400,(R Z1231 u120 120),Z2174,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z593,Z1398,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3900⟩,⟨Z819,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4070⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1081 18),(R u39 Z2015 39),Z2966⟩,⟨(R u65 Z440 65),Z1265,Z2214,Z3424⟩,⟨Z614,Z1426,Z2345,Z3925⟩,⟨Z917,(R u39 Z1763 39),Z2647,Z4138⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u45 Z2077 45),Z3003⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),Z2235,Z3603⟩,⟨Z652,Z1445,(R (R (R Z2430 u79 79) u103 103) u109 109),(R (R Z3957 u56 56) u120 120)⟩,⟨Z963,(R u34 Z1813 34),Z2719,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z970,(R u98 Z1836 98),Z2727⟩,⟨(R u15 Z308 15),Z1158,Z2094,(R Z3015 u114 114)⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2242,Z3641⟩,⟨Z671,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4018⟩⟩,⟨⟨(R u65 Z129 65),Z1021,(R u34 Z1906 34),Z2787⟩,⟨Z353,Z1196,(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z554,Z1370,Z2269,Z3817⟩,⟨(R u15 Z735 15),Z1509,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4049⟩⟩,⟨⟨(R u1 Z205 1),Z1058,(R u98 Z1950 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z405,Z1236,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3317⟩,⟨Z599,Z1403,(R u45 Z2332 45),Z3909⟩,⟨(R Z824 u79 79),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2627,Z4077⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1095 18),Z2052,Z2977⟩,⟨(R u65 Z449 65),Z1274,(R Z2222 u123 123),Z3495⟩,⟨(R u15 Z619 15),Z1432,Z2369,(R (R Z3936 u56 56) u120 120)⟩,⟨Z935,Z1792,Z2681,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z982 18),(R u98 Z1840 98),Z2739⟩,⟨(R u39 (R u15 Z315 15) 39),Z1167,(R (R Z2115 u97 97) u109 109),Z3085⟩,⟨(R u15 Z525 15),(R u82 Z1334 82),Z2254,Z3742⟩,⟨Z701,Z1490,Z2465,(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨Z173,Z1032,(R u34 Z1917 34),(R (R Z2800 u114 114) u120 120)⟩,⟨Z383,Z1211,(R u98 Z2158 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z561 u79 79),(R (R Z1389 u95 95) u123 123),Z2275,Z3848⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1516,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4059⟩⟩,⟨⟨(R u1 Z212 1),Z1065,(R u39 Z1971 39),Z2958⟩,⟨(R u1 Z420 1),Z1248,Z2200,Z3324⟩,⟨Z605,Z1411,(R u45 Z2337 45),Z3915⟩,⟨(R Z828 u79 79),(R u98 Z1735 98),Z2636,(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z281,(R u82 Z1114 82),(R (R Z2061 u103 103) u120 120),(R Z2991 u50 50)⟩,⟨(R Z484 u2 2),(R Z1285 u81 81),Z2227,Z3546⟩,⟨(R u45 Z628 45),Z1438,Z2375,Z3944⟩,⟨Z950,(R (R Z1798 u97 97) u103 103),(R (R Z2694 u114 114) u120 120),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z999 82),(R u45 (R u39 Z1854 39) 45),(R Z2751 u125 125)⟩,⟨(R u39 Z319 39),(R Z1177 u95 95),(R u34 Z2122 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z531 15),Z1344,Z2258,Z3774⟩,⟨Z710,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2474,Z4035⟩⟩,⟨⟨Z177,Z1043,(R u98 Z1936 98),(R u127 Z2847 127)⟩,⟨Z392,Z1222,Z2166,Z3220⟩,⟨(R (R Z588 u16 16) u140 140),Z1394,(R u45 Z2294 45),Z3868⟩,⟨Z816,Z1617,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4063⟩⟩,⟨⟨(R u65 Z227 65),(R Z1074 u81 81),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R Z2962 u123 123)⟩,⟨(R u1 Z426 1),(R Z1260 u17 17),Z2207,Z3375⟩,⟨Z611,Z1423,Z2342,Z3922⟩,⟨(R u82 Z907 82),Z1746,(R Z2644 u123 123),Z4135⟩⟩,⟨⟨Z288,Z1129,Z2067,Z2997⟩,⟨Z491,(R u18 Z1293 18),Z2231,Z3561⟩,⟨(R u45 (R u15 Z633 15) 45),Z1442,(R Z2379 u109 109),Z3952⟩,⟨Z960,(R u34 Z1802 34),Z2700,(R (R Z4163 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1009 82),Z1888,Z2762⟩,⟨(R (R Z348 u79 79) u103 103),Z1182,(R u34 Z2134 34),Z3113⟩,⟨Z542,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2265,Z3800⟩,⟨(R Z720 u94 94),Z1502,(R Z2486 u128 128),Z4045⟩⟩,⟨⟨(R Z190 u66 66),Z1051,(R u98 Z1943 98),Z2922⟩,⟨Z401,(R Z1232 u120 120),Z2179,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z594,Z1399,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3901⟩,⟨Z820,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2621,Z4073⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1083 18),(R u39 Z2016 39),Z2968⟩,⟨(R u65 Z441 65),Z1267,(R Z2217 u123 123),Z3488⟩,⟨Z615,Z1427,Z2349,Z3929⟩,⟨Z922,(R u39 Z1764 39),Z2655,Z4139⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2080,Z3004⟩,⟨(R Z510 u66 66),(R u18 Z1305 18),Z2236,Z3613⟩,⟨(R (R Z666 u79 79) u109 109),Z1446,Z2435,Z3958⟩,⟨(R Z964 u81 81),(R u98 Z1826 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
