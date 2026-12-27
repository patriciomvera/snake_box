import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369715802) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876141) (lf 101553901350691461164236816) (lf 3522841)) (node (lf 25839664226315) (lf 1433647) (lf 1558296054712647706) (lf 3244369)) (node (lf 954862087250813074) (lf 3825524759) (lf 66528037642313) (lf 95667175669776)) (node (lf 120409073868939) (lf 5973286983) (lf 16309313715) (lf 12483584058))) (node (node (node (lf 4765048839) (lf 15704342629) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 133605361361107) (lf 3260709)) (node (lf 87420906365063) (lf 1450033) (lf 68725718605853) (lf 3408225)) (node (lf 86871620378758) (lf 12416524441) (lf 1630362445917470794) (lf 10939990040)) (node (lf 14832345237) (lf 5167996939) (lf 16644980966) (lf 16643981347))) (node (node (node (lf 110511187370119) (lf 133056611369066) (lf 110511187370119) (lf 110511187370119)) (lf 32438747504683) (lf 16443482325) (lf 3277107)) (node (lf 114908697059469) (lf 132503030849681) (lf 53332555735073) (lf 3285391)) (node (lf 972878684850651272) (lf 1482909) (lf 62129722712141) (lf 10940022812)) (node (lf 10671571086) (lf 14832738507) (lf 1711438235534458972) (lf 11677958190))) (node (node (lf 11476787339) (lf 6862972516324592599178) (lf 8120901657) (lf 3522875)) (node (lf 10403094675) (lf 837768498751226002) (lf 133606435250403) (lf 3219847)) (node (lf 50031738707987) (lf 1679555) (lf 132507057856689) (lf 10940039198)) (node (lf 319523) (lf 183623811121166) (lf 3449251) (lf 1876035)))) (node (node (node (node (lf 1597575) (lf 133055537627226) (lf 1597575) (lf 1597575)) (lf 3154452519) (lf 123709085524113) (lf 3359007)) (node (lf 25840603766799) (lf 1360113478899417102) (lf 120960977617098) (lf 3359063)) (node (lf 2080579607) (lf 170427658059798) (lf 13282196222757233557544) (lf 119856431841296)) (node (lf 8043618172539944263818) (lf 7047159881) (lf 2007157) (lf 15033172003))) (node (node (node (lf 10134610055) (lf 16241279077) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 1089987672217763986) (lf 3309863)) (node (lf 96217938911367) (lf 62125695688745) (lf 68725718491165) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 130307900334283) (lf 13087473688)) (node (lf 18144022454295) (lf 129207314784459) (lf 13872528070710125199448) (lf 102266258800686))) (node (node (node (lf 900812294115631238) (lf 136355548954736) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831894059) (lf 188022394601542) (lf 3408183)) (node (lf 114910844559497) (lf 16174686377) (lf 12987084341976316379168) (lf 3359091)) (node (lf 32437673631771) (lf 1507504) (lf 68726792233005) (lf 13087506460)) (node (lf 18144022470673) (lf 15906513101) (lf 8658067553) (lf 12483076154))) (node (node (lf 13624500363) (lf 1417261) (lf 66526963769369) (lf 3195205)) (node (lf 14161207443) (lf 3825639475) (lf 827491) (lf 3506557)) (node (lf 102815008792731) (lf 1876169) (lf 132506990739632) (lf 119857371365406)) (node (lf 1368227) (lf 7583965261) (lf 3383707) (lf 1884355)))) (node (node (node (node (lf 1335443) (lf 15436873824) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1080978823225868432) (lf 3490079)) (node (lf 2080497675) (lf 97318524510351) (lf 120410617757850) (lf 3539287)) (node (lf 188435) (lf 3825541145) (lf 136905372803241) (lf 15436218384)) (node (lf 51129237069837) (lf 14564335817) (lf 68727597867093) (lf 1884195))) (node (node (node (lf 7305658333200028598407) (lf 1015909) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 7852433491) (lf 3309867)) (node (lf 783713206245908614) (lf 11216124826914660876304) (lf 123709890977949) (lf 3178857)) (node (lf 119309428007063) (lf 1414162721943142426) (lf 129758144512202) (lf 15436283928)) (node (lf 10551681742394114621454) (lf 1679437) (lf 16712016089) (lf 123156980039726))) (node (node (node (lf 5033287691) (lf 16644014200) (lf 5033287691) (lf 5033287691)) (lf 102816082665643) (lf 1777753) (lf 3522871)) (node (lf 936845489248256136) (lf 3959857203) (lf 123709823844560) (lf 3178869)) (node (lf 32437539397643) (lf 680003) (lf 1067481769849749676) (lf 15369207836)) (node (lf 53328528793617) (lf 15906480269) (lf 3162371) (lf 131953878499386))) (node (node (lf 9887797121270329483274) (lf 11879686315) (lf 136904298930377) (lf 3342661)) (node (lf 15944596496403) (lf 12416622771) (lf 1876195) (lf 3441023)) (node (lf 120407060603019) (lf 1026937276964864194) (lf 1990771) (lf 15436333086)) (node (lf 10773348927599370633250) (lf 5436416017) (lf 3457297) (lf 16241279043)))) (node (node (node (node (lf 2617319431) (lf 136354475212896) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 7718264915) (lf 3293473)) (node (lf 3154239495) (lf 96768768688294) (lf 53332555816989) (lf 3490139)) (node (lf 87421443301523) (lf 11511308765289616048152) (lf 9150666052578913616040) (lf 136349106503696)) (node (lf 10537361557) (lf 14564270217) (lf 1117027413064843444) (lf 16107044899))) (node (node (node (lf 40134926016521) (lf 16242229362) (lf 40134926016521) (lf 40134926016521)) (lf 15637881001) (lf 14564368595) (lf 3457327)) (node (lf 82208726765350394861289480) (lf 97318524493969) (lf 995415378645057692) (lf 3391851)) (node (lf 972861642219094152) (lf 102816283967642) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 1288046537603203086) (lf 7315529805) (lf 68727329366109) (lf 128654538260526))) (node (node (lf 9597722763) (lf 102816082649227) (lf 6510288969) (lf 3359035)) (node (lf 3422724115) (lf 7717937171) (lf 123709823844560) (lf 3408249)) (node (lf 50029859659795) (lf 1728707) (lf 13577380161132188991536) (lf 133051376877596)) (node (lf 53328528744465) (lf 5033746447) (lf 3285391) (lf 14630469699))) (node (node (lf 112710479126669) (lf 15906250925) (lf 1117012018828214424) (lf 3440975)) (node (lf 86321931657363) (lf 1482901) (lf 15638257831) (lf 83572547584016)) (node (lf 102815008776331) (lf 581639) (lf 1666395641519685682) (lf 136350046027806)) (node (lf 1417385) (lf 62128917192781) (lf 3195157) (lf 1015875))))) (node (node (node (node (node (lf 1138823) (lf 15436824666) (lf 1138823) (lf 1138823)) (lf 1876149) (lf 132506252353741) (lf 3375389)) (node (lf 1140973579) (lf 26941189349415) (lf 1558296054712582170) (lf 3195219)) (node (lf 954862087519248530) (lf 170428060811302) (lf 66528037642281) (lf 102264245534736)) (node (lf 6862900449933387776138) (lf 7047028807) (lf 16309182643) (lf 1597475))) (node (node (node (lf 9597689991) (lf 15705350250) (lf 9597689991) (lf 9597689991)) (lf 7046897705) (lf 133605361344659) (lf 3309861)) (node (lf 96216999387271) (lf 26941189365777) (lf 68725987057749) (lf 3440993)) (node (lf 86871553228934) (lf 16711622825) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 14832345229) (lf 7181393995) (lf 2039929) (lf 16644333688))) (node (node (node (lf 92919001391241) (lf 136355146301546) (lf 92919001391241) (lf 92919001391241)) (lf 25841543503883) (lf 14832803989) (lf 3309875)) (node (lf 97316511015049) (lf 11879686289) (lf 53332287299617) (lf 3375473)) (node (lf 1269787) (lf 1417373) (lf 68726792478765) (lf 95667980976156)) (node (lf 10671538318) (lf 15906480331) (lf 3129472) (lf 13087752250))) (node (node (lf 13624270987) (lf 8633859947400709554314) (lf 66526963769429) (lf 3350935)) (node (lf 12013707411) (lf 1089973376486105250) (lf 8634112179769926238370) (lf 3375485)) (node (lf 50031738707979) (lf 1745091) (lf 132507057660081) (lf 95668115193886)) (node (lf 352291) (lf 183623408467982) (lf 3482023) (lf 1597541)))) (node (node (node (node (lf 1204363) (lf 136354072559706) (lf 1204363) (lf 1204363)) (lf 3154436103) (lf 132506252353681) (lf 3408159)) (node (lf 2080514063) (lf 1360113478899384334) (lf 990912328639266970) (lf 3408215)) (node (lf 2080579607) (lf 1515577) (lf 136905372803303) (lf 123154966773776)) (node (lf 8043618171440365453450) (lf 99135754527527676485877768) (lf 68727597867123) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 16242221170) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 1744981) (lf 3522857)) (node (lf 711647915559436422) (lf 62125695688721) (lf 105180088500219139439820828) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 172627285393450) (lf 130307900334251) (lf 119856968712216)) (node (lf 18144022454287) (lf 129207314768011) (lf 13872528070710125199416) (lf 11677491246))) (node (node (node (lf 900812294652502150) (lf 16107143280) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 188022394601494) (lf 3424567)) (node (lf 792713258540826760) (lf 16174686353) (lf 12987084341976047943712) (lf 3391859)) (node (lf 50029859676187) (lf 1597507) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 53328528793629) (lf 14027432077) (lf 8658034801) (lf 15369453626))) (node (node (lf 7453250302387237781643) (lf 3288703019) (lf 136904298930389) (lf 3227973)) (node (lf 14161240211) (lf 7852171315) (lf 860261) (lf 3359103)) (node (lf 120407194837147) (lf 1745101) (lf 132506990543024) (lf 123155906297886)) (node (lf 1400995) (lf 5436448785) (lf 3227913) (lf 15705071722)))) (node (node (node (node (lf 1597587) (lf 128657893703776) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 1728595) (lf 3522847)) (node (lf 3154239499) (lf 97318524477583) (lf 1810525) (lf 3359067)) (node (lf 2080563207) (lf 8120639529) (lf 132506789159081) (lf 128652524994576)) (node (lf 10478164982626875818004) (lf 15638077641) (lf 68727597867061) (lf 1884323))) (node (node (node (lf 1122313) (lf 1876092) (lf 1122313) (lf 1122313)) (lf 11879653513) (lf 6241853525) (lf 3359023)) (node (lf 783713206178758790) (lf 11879702701) (lf 121510733455517) (lf 3211625)) (node (lf 119309428007061) (lf 12550824107) (lf 129758144512170) (lf 128653061865496)) (node (lf 1288047087694594070) (lf 5436448843) (lf 16712016057) (lf 11677769774))) (node (node (lf 2885902347) (lf 129204361732267) (lf 6510288981) (lf 3178809)) (node (lf 936845489248239752) (lf 7717953587) (lf 15101296856) (lf 3309941)) (node (lf 50029725442059) (lf 811075) (lf 1080994217999302828) (lf 15436316700)) (node (lf 18143888220177) (lf 5436432455) (lf 3187075) (lf 133053390143546))) (node (node (lf 9887797121271134789642) (lf 1417387) (lf 123709622395033) (lf 3424585)) (node (lf 29139004497941) (lf 1482931) (lf 1908965) (lf 3473791)) (node (lf 120409073885339) (lf 1630279) (lf 64329148424243) (lf 128653464518686)) (node (lf 1384611) (lf 7584096337) (lf 3490065) (lf 16241942642)))) (node (node (node (node (lf 1543626759) (lf 15033401440) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 6107586579) (lf 3178789)) (node (lf 3154370575) (lf 96768768688270) (lf 68725718605909) (lf 3244381)) (node (lf 87421443301511) (lf 12416622745) (lf 1925227) (lf 9664692240)) (node (lf 121506572230805) (lf 15638012041) (lf 2040051) (lf 16107462768))) (node (node (node (lf 9740205152083657170950) (lf 16644882552) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749897) (lf 14832804051) (lf 3506479)) (node (lf 82209907356971112272592904) (lf 132503030849705) (lf 1008927826794610844) (lf 3457387)) (node (lf 972878684850667668) (lf 1532085) (lf 129207784521898) (lf 10201563160)) (node (lf 87421510402190) (lf 7315628109) (lf 14020102025498824900700) (lf 131953073193006))) (node (node (lf 10403029131) (lf 129205167055019) (lf 8120967257) (lf 3391803)) (node (lf 3422773267) (lf 92487031319405306755432466) (lf 1859683) (lf 3424633)) (node (lf 32437673615371) (lf 1859779) (lf 13577380161132188794928) (lf 136349911810076)) (node (lf 10625756950164884652056) (lf 183623811153990) (lf 3293443) (lf 14631329882))) (node (node (lf 918828891648401546) (lf 1417357) (lf 1794139) (lf 3457359)) (node (lf 99516071190675) (lf 2007221) (lf 15504007335) (lf 85771570872336)) (node (lf 120407194820747) (lf 109964519030918) (lf 1666395090623021106) (lf 10604216350)) (node (lf 1482921) (lf 53331750395921) (lf 3375385) (lf 1597564))))) (node (node (node (node (node (lf 1204359) (lf 128657491050586) (lf 1204359) (lf 1204359)) (lf 1026919682631073954) (lf 123709085556881) (lf 3490077)) (node (lf 17043571204103) (lf 25841409253391) (lf 1558295504352788506) (lf 3277139)) (node (lf 954862087519273109) (lf 170428060811286) (lf 66527500509225) (lf 9664225296)) (node (lf 8043492070650799079562) (lf 5973352521) (lf 133605898215603) (lf 1597603))) (node (node (node (lf 10134560903) (lf 16107044965) (lf 10134560903) (lf 10134560903)) (lf 7046766601) (lf 1089990970819895490) (lf 3326245)) (node (lf 96217938927759) (lf 62125695688749) (lf 68725987057741) (lf 3490145)) (node (lf 1253401) (lf 16711622809) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 990878240020267148) (lf 6107521035) (lf 66528306077753) (lf 1015843))) (node (node (node (lf 110511187435657) (lf 15704490090) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 5973368903) (lf 3391797)) (node (lf 114908697059465) (lf 16174686381) (lf 12987084341976316444752) (lf 3457393)) (node (lf 17044376608787) (lf 102266662387868) (lf 68727060930637) (lf 102265050841116)) (node (lf 87421510402190) (lf 13758980237) (lf 8658067577) (lf 119859250413626))) (node (node (lf 11476885643) (lf 8633913990596238000266) (lf 66526426865689) (lf 3547567)) (node (lf 10403111059) (lf 1089970077883973778) (lf 8929260084949279064226) (lf 3391869)) (node (lf 87421711769747) (lf 1679561) (lf 132506789224625) (lf 102265185058846)) (node (lf 417827) (lf 1712209) (lf 3514795) (lf 1876163)))) (node (node (node (node (lf 1335435) (lf 14630748250) (lf 1335435) (lf 1335435)) (lf 10846892702916925472774) (lf 1080987069898653896) (lf 3440927)) (node (lf 3154255887) (lf 1360112928808026126) (lf 120960977617050) (lf 3424599)) (node (lf 204823) (lf 3825639449) (lf 132506789404873) (lf 9664503824)) (node (lf 1286173) (lf 14027399367) (lf 66528306159669) (lf 1876003))) (node (node (node (lf 13355835527) (lf 16643981413) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 5973385299) (lf 3162411)) (node (lf 783705509597364358) (lf 62125695672337) (lf 123709890978005) (lf 3309923)) (node (lf 119307280507029) (lf 172627285393434) (lf 130307900137643) (lf 123155503644696)) (node (lf 18144022421519) (lf 981896882577490058) (lf 13872528070710125068344) (lf 13087653934))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 90068884478223274941366282) (lf 188022394503190) (lf 3473719)) (node (lf 936828446616682632) (lf 8855234388183685070992) (lf 123709890961617) (lf 3424627)) (node (lf 32437539397651) (lf 581699) (lf 132507057873101) (lf 123155772080156)) (node (lf 18144022437905) (lf 15906611405) (lf 8658034785) (lf 15436562490))) (node (node (lf 15944059559947) (lf 3020251149) (lf 123709622493337) (lf 3260741)) (node (lf 14161436819) (lf 7852204085) (lf 893029) (lf 3383707)) (node (lf 120407060603027) (lf 1876173) (lf 132506722107568) (lf 10604027934)) (node (lf 1466531) (lf 6510223433) (lf 3178765) (lf 16107044931)))) (node (node (node (node (lf 873787397950750854) (lf 131956428636256) (lf 873787397950750854) (lf 873787397950750854)) (lf 783718705347707014) (lf 6107603027) (lf 3178785)) (node (lf 25840603750407) (lf 96218744414351) (lf 53332555817037) (lf 3391835)) (node (lf 253975) (lf 8120639513) (lf 8855486620552901755048) (lf 131951059927056)) (node (lf 10478164982626875817996) (lf 14027399305) (lf 112434528969722038816768052) (lf 15704342563))) (node (node (node (lf 22541666230281) (lf 15705358442) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 7852499029) (lf 3408175)) (node (lf 1187857) (lf 132503030849709) (lf 123709890928797) (lf 3309929)) (node (lf 119309428007049) (lf 12550824091) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 1288047087694594062) (lf 6241755211) (lf 16711884985) (lf 15369355310))) (node (node (lf 5033385995) (lf 129205167038635) (lf 8120901717) (lf 3211577)) (node (lf 1204243) (lf 3959840787) (lf 15101296848) (lf 3252619)) (node (lf 50031738724379) (lf 1630403) (lf 1974385) (lf 128653330300956)) (node (lf 53328528777241) (lf 5436432399) (lf 3195139) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 15906218155) (lf 136904298930329) (lf 3359055)) (node (lf 10182981059645284720658) (lf 1515701) (lf 1941733) (lf 3506559)) (node (lf 102815008776339) (lf 598087) (lf 1666395641519816786) (lf 131951999451166)) (node (lf 1417379) (lf 6510223377) (lf 3522833) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 1884261) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 7718199315) (lf 3195173)) (node (lf 87420906365067) (lf 96768768655502) (lf 51133398294557) (lf 3318163)) (node (lf 86871620378770) (lf 16711622837) (lf 59930565173323) (lf 85772107743256)) (node (lf 10537361549) (lf 1663051) (lf 2040039) (lf 16241279011))) (node (node (node (lf 84122371432583) (lf 1884284) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 14832836821) (lf 3522863)) (node (lf 82209907429036952849072140) (lf 11879702673) (lf 1843297) (lf 3244397)) (node (lf 7969822186296669536392) (lf 1532077) (lf 1941613) (lf 86871887822876)) (node (lf 87421510402190) (lf 7315496973) (lf 1711438235534524524) (lf 133052584837166))) (node (node (lf 13624254603) (lf 129204361715851) (lf 6510288921) (lf 3473723)) (node (lf 5570256915) (lf 102816485367955) (lf 13060772240729089523746) (lf 3449251)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 13577380161131920359472) (lf 10469998620)) (node (lf 10625756950164884652048) (lf 1504246260973486094) (lf 3326211) (lf 15033172035))) (node (node (lf 918828892453707914) (lf 1941677) (lf 51133398278171) (lf 3490127)) (node (lf 99516339658901) (lf 3825623079) (lf 1044962122311188646) (lf 86871082516496)) (node (lf 120409073901723) (lf 1646665) (lf 16443662547) (lf 11677319203)) (node (lf 1876137) (lf 62128917192777) (lf 3424537) (lf 123159932829786))))) (node (node (node (node (node (lf 1335431) (lf 131956025983066) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 132506252353737) (lf 3522845)) (node (lf 25839664226311) (lf 1360113478899417126) (lf 121510733439131) (lf 3342675)) (node (lf 1237015) (lf 170428060712982) (lf 13282160193960214593576) (lf 13087408144)) (node (lf 8043618172539944263826) (lf 5436416009) (lf 1099011914909499570) (lf 14631067738))) (node (node (node (lf 11208302727) (lf 16108003440) (lf 11208302727) (lf 11208302727)) (lf 89464347826477860678582280) (lf 981901281160872082) (lf 3211559)) (node (lf 96217938911371) (lf 26941189333009) (lf 68725987057693) (lf 3514795)) (node (lf 48929945346057) (lf 1116994424494424216) (lf 1630361895557480490) (lf 10201096216)) (node (lf 1302559) (lf 58829979607051) (lf 66528305946681) (lf 1335420))) (node (node (node (lf 110512261177481) (lf 133057014022256) (lf 110512261177481) (lf 110512261177481)) (lf 32438747488267) (lf 5973270551) (lf 3359031)) (node (lf 114908697043081) (lf 11879653521) (lf 12987084341976316444704) (lf 3482023)) (node (lf 17044376608779) (lf 1515697) (lf 68727060930605) (lf 10469531676)) (node (lf 18144022470681) (lf 14832771277) (lf 8658067569) (lf 123157785346106))) (node (node (lf 13624369291) (lf 8633913991695749628042) (lf 66526963769417) (lf 3178821)) (node (lf 12013723795) (lf 1482805) (lf 8929278099347788546210) (lf 3416479)) (node (lf 87421711769739) (lf 1745097) (lf 132506990739664) (lf 13087522846)) (node (lf 811043) (lf 6510223437) (lf 3547567) (lf 1884227)))) (node (node (node (node (lf 1597579) (lf 15369764960) (lf 1597579) (lf 1597579)) (lf 96218610196615) (lf 1008921229187940496) (lf 3473695)) (node (lf 25840603750411) (lf 97318524510375) (lf 120960977551514) (lf 3490135)) (node (lf 2080563219) (lf 8120639541) (lf 132506789404841) (lf 15369109520)) (node (lf 51129505521691) (lf 14564270279) (lf 68727329415253) (lf 1876131))) (node (node (node (lf 11208417415) (lf 16644874360) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 6241820755) (lf 3244331)) (node (lf 783713206245908618) (lf 62125695639569) (lf 123709890977997) (lf 3342691)) (node (lf 101715094462601) (lf 172627285327898) (lf 129207851638955) (lf 15369175064)) (node (lf 17044242358287) (lf 1053954476615417994) (lf 13872528070709319761976) (lf 119858445107246))) (node (node (node (lf 1812062219) (lf 16241361010) (lf 1812062219) (lf 1812062219)) (lf 90068884532266470469812234) (lf 188021991850006) (lf 3506487)) (node (lf 936845489248256140) (lf 1466419) (lf 123709823844560) (lf 3506547)) (node (lf 50029725442067) (lf 614467) (lf 132507057873069) (lf 10469810204)) (node (lf 53328528793625) (lf 14832738445) (lf 8657969249) (lf 128655343566906))) (node (node (lf 24740957921293) (lf 7315234859) (lf 136903762026649) (lf 3293509)) (node (lf 7748434236364146507923) (lf 11363716797751741530132) (lf 958565) (lf 3408255)) (node (lf 102814874558603) (lf 1876181) (lf 1085497268139327664) (lf 15369224222)) (node (lf 1859747) (lf 7583965257) (lf 3244301) (lf 16107724912)))) (node (node (node (node (lf 1105927) (lf 133055940280416) (lf 1105927) (lf 1105927)) (lf 1035920284480454790) (lf 7718215763) (lf 3244321)) (node (lf 2080497671) (lf 792729753094504590) (lf 68725987057755) (lf 3473755)) (node (lf 188423) (lf 66524279021593) (lf 9150634525732254580904) (lf 133050571571216)) (node (lf 10478164982626875768844) (lf 15638143177) (lf 1103514964915290292) (lf 15704809578))) (node (node (node (lf 40133852274697) (lf 16108011632) (lf 40133852274697) (lf 40133852274697)) (lf 12416524425) (lf 6241820693) (lf 3440943)) (node (lf 26940249612303) (lf 11879702697) (lf 123709890863261) (lf 3342697)) (node (lf 828746454143238280) (lf 12550758555) (lf 129758144315562) (lf 133051108442136)) (node (lf 1288047087694561294) (lf 6241787981) (lf 1121530463204868280) (lf 15436464174))) (node (node (lf 5033517067) (lf 129204227498123) (lf 5973385241) (lf 3277113)) (node (lf 1812111379) (lf 7718002739) (lf 15101264080) (lf 3375481)) (node (lf 32437673615379) (lf 1663171) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 53328528777233) (lf 5436399631) (lf 3260675) (lf 12483264570))) (node (node (lf 95118293082253) (lf 1450157) (lf 136903761928345) (lf 3408207)) (node (lf 10182981059645553156114) (lf 12416622741) (lf 2007269) (lf 3539327)) (node (lf 120407194820755) (lf 4899528711) (lf 1666395641519816754) (lf 133051511095326)) (node (lf 1482915) (lf 7583965201) (lf 3178773) (lf 16644595832)))) (node (node (node (node (lf 4764852231) (lf 1884389) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 102158438020455122562727954) (lf 3227941)) (node (lf 96216999387275) (lf 96218677297294) (lf 68725718605901) (lf 3375457)) (node (lf 83573018345606) (lf 136901614280857) (lf 59930564976683) (lf 86871619387416)) (node (lf 121506572181645) (lf 6107537483) (lf 1990887) (lf 16241680498))) (node (node (node (lf 92918464454791) (lf 131957099724906) (lf 92918464454791) (lf 92918464454791)) (lf 1400875) (lf 14564368533) (lf 3178801)) (node (lf 82209907429036952849072136) (lf 16174686383) (lf 53332555800609) (lf 3309933)) (node (lf 972878684850667656) (lf 1532061) (lf 68727060930667) (lf 10469269532)) (node (lf 10671571094) (lf 14027432139) (lf 1711438235534524508) (lf 136351119769646))) (node (node (lf 10403045515) (lf 129205167022219) (lf 8120901705) (lf 3506491)) (node (lf 10134659219) (lf 133603213598867) (lf 13060808269526108487714) (lf 3187075)) (node (lf 50031738740763) (lf 1646787) (lf 132507057856721) (lf 10603487262)) (node (lf 10625756950164884619280) (lf 183623811153934) (lf 3350935) (lf 15033983072))) (node (node (lf 1171471) (lf 15906218125) (lf 1558296054712647754) (lf 3539279)) (node (lf 117108525703317) (lf 3825623063) (lf 1908841) (lf 10939924496)) (node (lf 120409073868947) (lf 5436416071) (lf 16309313747) (lf 12482723875)) (node (lf 1482925) (lf 62128917192721) (lf 3490073) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc2429c3f307b5 0x22414448558722 0x1826376860890af 0x1cd242cc6dd0c6d) (w 0x216e424881508d2 0x18ca42ec6dd0db5 0x1b7435146338dda 0x57c3e646a38db6)) (q (w 0x182434f46db9006 0x17a437585c290bf 0x2186376869e8bd3 0x1a7c431c6ed0dd5) (w 0x132c433c5c310cb 0x1966376865890d3 0x2152431c8630dad 0x1bb4361486b877e))) (q (q (w 0x170c2ae886d8dd6 0x184e2f3861290df 0xa7a2f9c6a70be5 0x18cc361487184b6) (w 0x201c24c87568c67 0x21d637a85c290e7 0x1bda43bc6110bca 0x183a43cc5c30bce)) (q (w 0x1d9243dc6390d8e 0x6d243ec76304b6 0x924144487f82be 0x220e3b187651103) (w 0x22160f682df0029 0x221e2e285930b79 0x222615485030ab1 0x222e0e78109036d)))) (q (q (q (w 0x21aa446c2f105c1 0x123426984d50872 0x1b54335488f891e 0x12ae255835d0d36) (w 0x135a34dc31b0409 0xafc1a4489188e6 0x1f0405380149127 0x1a9244ac7a70ff6)) (q (w 0x1b1c33d46a58d4e 0x226620384d6912f 0x18ec44dc6a70cf9 0x17862f0864a8c77) (w 0x197a349c6ed0d25 0x1b9c32d489d8bca 0x1a62450c60b113f 0x1e1c00a489d913a))) (q (q (w 0x1a4c37147878fb6 0x1e9c3fd80149147 0x1e2c3ef8014914b 0x1f0c3c080148f17) (w 0xd2413b83448f03 0xd742ef8670914f 0x1bc42e148a98c4a 0x21e643c86508de3)) (q (w 0x18e234dc3210d35 0x2c0c346398bc6 0x4c0c141878312 0x1e3c00a4183801e) (w 0xd5c1ac84888313 0x191e37686468f1f 0xc1c455c5e50c9d 0x1b7434648ad8c22))))) (q (q (q (q (w 0x1134457c60d0d1b 0x1a2637686889163 0x178430648b38dae 0x18f62f3863c916b) (w 0x1a7a33cc68d0cf1 0x1b9c37248b78d12 0x17962f286109173 0x7c432a86e10c39)) (q (w 0x20cc3d3869a8c23 0xacc102461d867a 0x195641987a70f82 0x188416d85d90c81) (w 0x195415b87c08bb3 0x1956333835c8c43 0x1a6e41987a70409 0x177e0f885df0c49))) (q (q (w 0x702312c0e90919 0x4640df47a7814e 0x71245ec1751177 0x5d43c348bf82fa) (w 0x14ca460c17d02f2 0x1bb433a48c389c2 0x1a5637386948ceb 0x17143bd48c58d16)) (q (w 0x17e637085f8918f 0x2062464c8970c1d 0x192a465c5c90b8a 0x171c39a464b90b2) (w 0x68408148598e76 0x37c466c2f90886 0x12bc0c3806a919f 0x66408148d18782)))) (q (q (q (w 0x106440148d381c2 0x66c08148d59072 0x1ff20cdc0e10886 0xa6a46bc74d0296) (w 0x21ec0db48d984b2 0xe4c28b48db8516 0x1d4a46ec56b0ad2 0x237e3e687710292)) (q (w 0x6da37ac6a70de9 0xe5c2b648e190ee 0x178c36248e38722 0x1b1622d87be8bc7) (w 0x1d3440d84a10ff9 0x9cc13e853691cb 0x13d41e4855291cf 0x7e40ff832691d3))) (q (q (w 0x1b3636e86cc91d7 0x1542364c6ed0d91 0x8e42b685690792 0x1840e046ed83fa) (w 0x23be17a834491db 0x211a478c6d70b5d 0x13d42a848f38ad6 0xa34325830291eb)) (q (w 0x192e325828c91ef 0x174247cc27304c5 0x430d88fb8dbe 0x11a42d648fd83e2) (w 0x24062c5877891ff 0xa32365c6e70d95 0x10fc08149038492 0x241609b813f0676)))))) (q (q (q (q (q (w 0x1dea483c3990091 0x174400049019202 0x5ac0e045d18ba6 0x24262c585788ba7) (w 0xa74485c27104c9 0x7ac14f490d853e 0x2436486890f83d2 0x24460fc81fb0689)) (q (w 0x244e3ea82490f7d 0x198248ac17d0919 0xc5447f45e78bce 0x7bc27884e48cc3) (w 0x245e32c86e291ff 0x246603280670a75 0x15a42b58393081d 0x184031853a881f))) (q (q (w 0x247612d829a9237 0x139248fc06511d9 0x6fa272c59d0b36 0x5fc246492181d2) (w 0x1aee36386ba9247 0x249613982770535 0x85a493c2290535 0xa6c14f8229005e)) (q (w 0x2434032829e9253 0x24b616b832c9257 0x1ae2497c2490a49 0xbcc17046b98dce) (w 0x24c616380ca85c3 0xcaa499c2b90539 0x14342b349358bce 0x18ce3198288926f)))) (q (q (q (w 0xce2116c22d09f9 0xd64248493982fa 0xe64069493b86ae 0x24fe29f85c0927b) (w 0xdc24a0c53f0ab5 0x10f41b84943895e 0x251e2388370928b 0x16b24a1c4ad1285)) (q (w 0x1b9c33b494988c2 0x97414f494b8cb6 0x253e35d8524929b 0x19744a8c6390511) (w 0x255613e88e892a7 0x1c8639487210029 0xd224abc2a10691 0x23ec333495985ea))) (q (q (w 0x23f2333c35d0002 0x166247dc2d105aa 0xcfc25c495b85f6 0x257e21d84d292bb) (w 0xdc20f9c1f30029 0x2740e04961880e 0x135c1e384d292c7 0xd941b5847912cb)) (q (w 0x70407281c292cf 0x22a645481f092d3 0x134a4b5c2770691 0x138a4b6c4d50722) (w 0x11c1b844e389e2 0xe3c1bd404783fa 0x17662ec81f092df 0x131a4b8c2bd0535))))) (q (q (q (q (w 0x123242fc1b310be 0x6ca4b9c4910782 0x101426a49758216 0x170c43185ac92ef) (w 0x131a4bcc58b10c7 0x1a54377497b90ce 0x25fe2e1847f12fb 0xc5e01a83170255)) (q (w 0x26061cf83a50ccd 0x25d44c1c8a1065d 0x19c1d749858292 0x6da4c3c48d0912) (w 0x15424c4c305116a 0x14bc19c4551879a 0x15a24c5c17d0922 0x142c2b6498d8592))) (q (q (w 0x113445b84ca931f 0x26460af81b2916f 0x264e20d84150ccd 0x2656239846d06e1) (w 0x251a4cbc4ff0ad9 0x100c4b0494788d6 0xe8c0a5848292c3 0x159c13c85509333)) (q (w 0x5240d9499b8ada 0x1be40e4871c933b 0x33c011804a933f 0x125c241404b81a6) (w 0x249e493829e9343 0x13224d1c2370091 0x246c05649a587e6 0x21e643c8304934f)))) (q (q (q (w 0x1a3a0ddc09d0375 0x170a455c3051156 0x19ec36386f38de6 0x26a643b81b28cf7) (w 0x6da4d5c08b11c1 0x155a4d6c44b115e 0x22c40d949af87e6 0xfb426548b1822a)) (q (w 0x26ce16383489363 0x11342e186f50d1d 0x26d637785c28deb 0x25ea4dbc4a712f5) (w 0x1b9c37749b9892e 0x16ec2e186e58dca 0x19c6338835c8ddf 0x1bd24ddc2370691))) (q (q (w 0x1b8c2de49bd822a 0x270609780ca937f 0x1312374c6a70dd1 0x1a3a375c6eb10c2) (w 0x1b942e0468f8d4e 0xf9426b46e58b86 0xcc42f386f690c3 0x1ba42de43318b86)) (q (w 0xc2c1a4467d8cfa 0x19424e1c2a10dd3 0xc5443c46518cca 0x124c2e049c5821a) (w 0x15b411c8348938f 0x1b9c4da49c98592 0x27361f284d49397 0x1eda4e7c45109a5))))))) (q (q (q (q (q (q (w 0x194418449d18b3e 0x275608a81b293a7 0xd72436c86d0b85 0x272c32d466b8cd6) (w 0x14da4e5c32f0cb7 0x12224ebc23f073a 0x120a4ecc3a9095e 0x19bc1ae49db82be)) (q (w 0x1bae37585c28cdf 0x124234cc6a70d31 0x45418249dd8302 0x14c403483ac93bf) (w 0x196c19649e18a66 0x13461f284d08cb7 0x21962e188650991 0x25f424049e3892e))) (q (q (w 0x10f426b497d8b86 0x39c0df49e589aa 0x27a6045870093cf 0x138a47fc35b11fd) (w 0x7a410a44e383de 0x109e1ac8426842b 0x139a2cbc4f70b2d 0xd541bd44e783de)) (q (w 0xb960f682e486f7 0x992130c1eb04c1 0x7ac131426583d6 0xeb61ab83ac84c7) (w 0x10a2212c3590849 0x7a410b442986b2 0xb8e0f682e2842f 0x99a2ccc4f70b31)))) (q (q (q (w 0xd5c1d7426783d6 0x21ae1ab886a875f 0x146228ac4f30a29 0x13d42a9451989e6) (w 0x145e27985168aa7 0x1392446c1ed1119 0x7ac48544e583de 0x25be1aa896e9217)) (q (w 0x9324adc44112b5 0x13ac283424d83c6 0x93e0f1824e8a0f 0x1652284c4eb0a11) (w 0x79416d459589de 0x152e276854a85b7 0x83220fc351083d 0x79c26f420d83c2))) (q (q (w 0x13760f384dc89bf 0x2532330c5cd0cc1 0x172c444494d814e 0x243e48789289113) (w 0x134a170c1ed05c1 0x12dc4684929896a 0x26061a7898091a3 0x23e24c9c3511325)) (q (w 0x176c00048f983d6 0x17762ee80008bb7 0x22eac5d50001 0x186c0f840018bae) (w 0x186e30f81f08baf 0x89a0f8c62303e1 0x191417742278c56 0x187e334835c85df))))) (q (q (q (q (w 0xe2a1aec66d06b9 0x1bdc2e1438b8ce6 0xbbe37382ee8b87 0xe2a2fec6dd0bf9) (w 0x1b1c2f8438b8dba 0x17fe35385fe8be3 0x17d2302c6a70c09 0x199430045f58cca)) (q (w 0x181e33286068c03 0x1aaa113c665044d 0x1b7c31646238dbe 0x18b637086828c57) (w 0x187a2eac6e10ba9 0x1b542f5461f8dc2 0x186e36a861a8bd7 0x2322c6d50cd5))) (q (q (w 0x1b041ae40018d82 0x186634e861886bb 0x19ba2edc69d0bb5 0x198c2ee46658d3a) (w 0x7a60f480148bbb 0x520fbc1f70029 0x7ac00a41ef83de 0x7b60f6801483d7)) (q (w 0x520fac1f50029 0x1e4c00a46638ec2 0x19ae3cf80148cd3 0x52336c79b0029) (w 0x1e8c00a466f8e82 0x1a0e3cb80148ce7 0x81200ac6ff0029 0x341024007800e)))) (q (q (q (w 0x460088204801b 0x137a102c7850409 0xd4c26e44df86a6 0x137e27484de89bb) (w 0x62226ec4e909b9 0xd6c27141898fca 0x139e27884e68d3b 0x256a272c35b09c9)) (q (w 0xd6c0f744f789ee 0x8163f2820483df 0x19a2331c7670cc5 0x1fcc33546698fd2) (w 0x19b63f7866c8cd7 0x19ca337c7490cdd 0x1fac34146738fee 0x5638380148d07))) (q (q (w 0x26121e7c3cf11a1 0x17244dc46a7838e 0x1b062e489e28d57 0x1b1e22f84550cc9) (w 0x121422781af07c5 0x1bcc34a868d112e 0x19da0d7c9b50de2 0x55419646d58d2a)) (q (w 0x3400381ec8dbb 0x1b8624984d48dbf 0x26d2373c3a30909 0xe8c4bf46f78d2a) (w 0x1d06014811e8dff 0x3ac3b0c8f90671 0x1b8c2df47858016 0x21b42ad47938bd2)))))) (q (q (q (q (q (w 0x1e6e2f489be8f2f 0x112a3cfc5db0c85 0x6d23d1c5ad1166 0x9e447a47e59192) (w 0x120a13cc5670ada 0x12840aa85c11146 0xde41ba86669167 0x70402c81a49193)) (q (w 0x127c4c948d182ce 0x7040a18483090a 0x1fc04580830ec6 0xf7c380837906ea) (w 0x13541f2840b07b6 0x155a041c77d0f66 0x27a41ef470190da 0x266247cc3e50816))) (q (q (w 0xbe4080495b8942 0x4060df81a501be 0x25da33dc67b07bd 0x184131497f896e) (w 0x70419c833d130b 0x1f963f283de9333 0x62a4dcc31510c5 0x1fc0e149bf800a)) (q (w 0x27a629f86e493c7 0x1e5a37bc6f70905 0x104c24647978a7e 0xefc24449eb8286) (w 0x27be3d689e093db 0x162c4f8c4930b7d 0x27443de87bf0f82 0x1ea44f7899893e7)))) (q (q (q (w 0x55426d82cf0ec6 0x15d42bc81430296 0x1b8c34986c90902 0x1d0c249895513e6) (w 0x1efc3e0858b0832 0xdc425687af096a 0x27443de87ad0f6a 0x1eb43da837113ca)) (q (w 0x1e8e08687a29333 0x6fc0e08029134d 0xe8c26d87630f72 0x11fc2ba81430296) (w 0x1b8c34986c90902 0x102c20c858b0b7e 0x1f043d787430926 0x12d43df899913ca))) (q (q (w 0x1eb43da8371095a 0x1eda349c9d10f7a 0x1a4e34986c98b3a 0x16ea4ccc53d0ad5) (w 0x22e423f85750a3a 0x1b742b984808a3b 0x255c2ad49a78b7e 0x6c645781b092af)) (q (w 0x154a457c53d0a61 0x43422549ef84ea 0x1a4e34984d293e7 0x1e8a4fac02b03d1) (w 0xdd44c047a3862a 0x7344d649f786f2 0x1ada4fcc4610216 0x199435f46b78bba))))) (q (q (q (q (w 0x2840e146bf8a96 0x21d444d88f893f7 0x1f042c589b891f3 0x27fe16b89c493fb) (w 0x1ea2500c45113f9 0x23e43b1817d13fe 0x12241ce848d09aa 0x11b450087228f53)) (q (w 0x1eb43da83710d26 0x23e64e887bd0f7e 0x27fe2a385451151 0x16941a482a10ab9) (w 0x9dc1664a018616 0x28042d74a038692 0x1b5c2d486c30dae 0x23e423586929403))) (q (q (w 0x1a4e3d687b506e2 0x269a502c46b09a5 0x12024d3c4a102aa 0x1a4a503c14b0942) (w 0xbfc2bc469392ca 0x25e434686cd0896 0x1ef420c858b0de2 0x1f0422887bf13a2)) (q (w 0xf7a349c6930f5e 0xfcc3754a0980fe 0x16a411185069417 0x87c2d54a0d90c6) (w 0x1e4a10fc5030aba 0x1f0424b8a0f8b16 0x162c2df4a118f7e 0x152e35e854a9427)))) (q (q (q (w 0x1af62b583930ad1 0x1ef250ac2cb0ad9 0x28465088a1793a2 0xde4226801b07c5) (w 0x286e27085309433 0x16f250ec59f0f79 0xed41ed4a1f8b16 0x6c2ee4a21876e)) (q (w 0x6e1f083db00a2 0x6b43b1816b0379 0x1bc442e8a0c835b 0x41c03f81ac837b) (w 0x187c35981bc835b 0x11340d683e0837b 0x6f41f683750996 0x129c252858b0e86))) (q (q (w 0x1eac3d98a170f82 0x1b1450887af0f7e 0x226c378868d0aaa 0x1f020d6c8750d4a) (w 0x12320d6c1ad0946 0x151c2de41bd82d6 0x13742bb82e903e2 0x16a428086650d5a)) (q (w 0x1b342c58979043e 0x26d445c86f110ba 0x16a210fc6f30bc6 0x287230fc5570b72) (w 0x1eac3d9851b043e 0x7c210fc7b70efa 0x137c291826b110e 0x1ee429f855b143e)))))))) (q (q (q (q (q (q (q (w 0x1ae43be87b3043e 0x1bcc2f189b51172 0x140433286ad0f76 0x1294251861f0a06) (w 0x1bc442e87ab0f66 0x1eec1f986f30bc6 0x112c2b98304843f 0x6b410f87c084d7)) (q (w 0x14c20d6c7bf0d8a 0xd2210fc54d0752 0xed4290461f8596 0x284c3e045218776) (w 0x6b43df89b51172 0xeac24741ad942e 0x1b1627f8a148d67 0x138450d83c113c1))) (q (q (w 0x1d8e17982e48e87 0x3ac214477d8672 0xea44ec87b7891e 0x1c8a1d4c36b095e) (w 0x258426784730f52 0x133e1b387b50f5a 0x27f4391899509a5 0x6b43d887b50f5a)) (q (w 0x15142de47238f7e 0x15d426e86ad0d8e 0x114426883db088a 0x1c8c2c587ab0f66) (w 0x21d436688b91136 0x133c3dd86f1136a 0x146c3df8489073a 0x133e0d687b111f2)))) (q (q (q (w 0x162c268c4930f25 0x1eb444747238f7e 0x3ac0d687b10f6a 0x1c8c26787a98852) (w 0x1ec41d488f906ce 0x133e3e087bd035a 0x1a4e0d686930f61 0x1a4a391c96109a9)) (q (w 0x13440d687b112da 0x1f043de858b099e 0xdac39144cf8f7e 0x6b43d887b50f5a) (w 0x261c1b387a889a3 0x1ec43d684d111f2 0x14fc2de44d1835a 0x1ef42c584d10f76))) (q (q (w 0x1ee44da88b90f7e 0x1efc3de858b13e2 0x1eea268c9b51172 0x1e6c249853f0106) (w 0x1ebc20c83a30dfe 0x21d434a889b09a2 0x1ec426787b9136a 0x1f043de858b035a)) (q (w 0x15ba041c9d10f7e 0x3b43c241ad8a7a 0x4fc4678140899f 0xd94286827889a3) (w 0x1a4e1d7848e84f3 0x261c214800b01d6 0x6f620981bc8f0b 0x2192041c6c90105))))) (q (q (q (q (w 0xf344f747a987e6 0x9323d5c5310a76 0x1342317c61b0c5e 0x104c24447ad864a) (w 0x11dc23783708f5f 0x11de192834888df 0xf1e21e83c710a9 0x12223d8c54d0acd)) (q (w 0x5b424647b38f6e 0x1bc4366857482db 0x165e17d85968f6b 0x26023dbc3e50ad9) (w 0x1ec23dcc3750222 0x9d413047b192c2 0x215622e89f28f77 0x131a467c5890b6d))) (q (q (w 0x4540db46a38d46 0x1994369859491f3 0x27461e089448da7 0x16624f0c1151321) (w 0x143c4c6459985f6 0x27c616f833893df 0x1224f9c45b0995 0x108c0b640c38186)) (q (w 0x27f634786ce82db 0x112a508c2290429 0x10642244a178832 0x287e44e832e943b) (w 0x1f042e286c90f7d 0x4244c440838106 0x1efe21c89868d93 0x1f062c9859113fd)))) (q (q (q (w 0x93a511c1550901 0x2b2512c5d70c56 0x96c19c4a278502 0x28ae15e829c9453) (w 0x1322516c3a30905 0x140c4ff4a2f87ea 0x97c19c4a318a02 0x55c0ad85dc9467)) (q (w 0x12dc25a8370946b 0x28e60be8490946f 0x15d251dc2f30671 0xa4c5084a3d8b16) (w 0xafc14c42938056 0x13e627c82989423 0xa6a51fc0a30539 0x3ac2444a41856a))) (q (q (w 0x99414c4a43891e 0x11ac3d88946948b 0x2926160829c948f 0xeba525c1690381) (w 0xce44b9849104b6 0x293e1d18526949b 0x138e27185870b41 0xeb2528c175037d)) (q (w 0x294e29d85330786 0xb1c52ac3210691 0x8ec1cd804a94af 0x8bc10b4a5981a6) (w 0x2976108829894b7 0x1ee0d2827b00f5 0x1cf252fc14b0369 0xad446e4a6183ae)))))) (q (q (q (q (q (w 0x18f41444a6383f2 0x2504124863294cb 0x299e07381ec8c67 0xa7a534c2590ef9) (w 0x14c2535c1eb03d2 0x1c0a3ddc53b0f76 0xb5c2bc4a6d8556 0x29c629e853694df)) (q (w 0x1b2c2bc4a73873a 0xa1e31e828694eb 0x23f253bc2d70605 0xa2a53cc35309d2) (w 0x9f42a94a7b811a 0x29fe1ff884694fb 0x2a060bb80e90389 0x2774214843b091d))) (q (q (w 0xc005811e9507 0x2a1e21d8428950b 0xcaa4cbc3e5132d 0x1bc47e4a8985a2) (w 0xf0c29d406d80da 0x26c37e406f8a66 0xfdc2ae43c3811a 0x2a3604d88e09517)) (q (w 0x112a547c3f70e15 0x5243ab4a91822a 0x131a549c7d10eea 0x153c2994a95894e) (w 0x262608a8988952f 0x26ba54cc3f307bd 0x29f429949af8b9e 0x24d42e14a9b80de)))) (q (q (q (w 0x18c62ed8630926b 0x19aa54ec2bd0e2d 0x2a7e415800d000e 0x2a8615b82b3000d) (w 0x2a8e15b82b30dbd 0x3400381eb0531 0x3400381e9040a 0x340038780954b)) (q (w 0x8145524aa78f96 0x2aa605481c2954b 0x5dc45d4aab8236 0x1b5636a83de955b) (w 0x17c0554aaf8906 0xa6402f89f49563 0x4455349f58536 0x2a960088aa4954f))) (q (q (w 0x1dbc003800d0cc5 0x1bf2559c76f0022 0xf2447a4ab587ee 0x71255bc5690ada) (w 0x70a55cc11902ea 0x2a40fb4abb8236 0x1a8c2d64abd814e 0x8c411582988d47)) (q (w 0x2b0621d8426957f 0x2b0e2488973075d 0xa5a562c0a90389 0x1d72563c2310456) (w 0x1e2a564c4970932 0x2b2e3e3817902ea 0x2b3640584690e55 0x1d12567c9610ad9))))) (q (q (q (q (w 0xf7a568c7c70932 0x8ac10b4ad38cea 0xa6c14c80a915ab 0x2b6617a832695af) (w 0x2b6e2ef86af09bd 0x99256ec3a307bd 0x2b1e0e08ac700ca 0x2b7e18e8323000d)) (q (w 0x2032570c3f50995 0x2b26564874b094e 0x12e2571c58b1011 0x1f2572c4d312ca) (w 0x2b9e06580d10796 0x2ba61d2839f1325 0x702575c33b1541 0xcec0084aed82f2))) (q (q (w 0x6fa577c2b3056e 0x5d40e04af194ce 0x2bd608f81be95e7 0x70a57bc25b14a5) (w 0x167c2714af9805e 0x25764ae84d289c7 0xcf419d8abf1549 0x2bf61e584d495f7)) (q (w 0x248600589211585 0x2bfe1b283670971 0x25b2472cac911c9 0xc8c1a44aff95fe) (w 0x2c0e29f87729603 0x2ada582c493139d 0x2b02583c29904b6 0x28fa584c587090e)))) (q (q (q (w 0x10241b84a3f841e 0x94c54b4b0b880a 0xa740308264952f 0x8c411581f9157e) (w 0xd7c4b08278961b 0x142c2b44b0f86ce 0x19ee1d1867a9623 0x16da589c3e510c9)) (q (w 0x1a545164b158646 0x14fc3804b17936a 0xe5c28c47018b8e 0x2c6e12485229633) (w 0x1e8a58ec4970ed1 0xd445447a388c2 0x17344284035806e 0x1bda01bc8cb1036))) (q (q (w 0x118439246f782aa 0xe4c28c48a98faa 0x80413e88dc9197 0x116c230872c963f) (w 0x1ce422e88189643 0xdac2084b219642 0x5ec0f44b2386ce 0xe8c4224b2582ee)) (q (w 0x204c22e8732964f 0x1cdc22e88169653 0x2cb603082989657 0x2aca597c3950091) (w 0xa72598c3430682 0x265444c4b2d965a 0xb145594b3386ca 0xc745594b358592))))))) (q (q (q (q (q (q (w 0x167c3bb4b378646 0x285c4fe857a9673 0x8bc14e4b3b8832 0x71c4ba4b3d846a) (w 0x34008868292eb 0xc8c18e882315be 0x2d0605388d8967f 0x2d0e249848d11c9)) (q (w 0x223a02ec05d00f9 0x26c0db4b458962 0x139e1ad84e6968f 0x165a272c4f109c9) (w 0x13d42a845978882 0x27461ab89d08aa3 0x1b7a4a0c5c71281 0x171450946df8022))) (q (q (w 0x24fe2e3893e9427 0x29e24fdc11b13f5 0x173c4d24a7983ce 0x261e3c78986934b) (w 0x2482369c4ef0da5 0x17144bc492182ee 0x282e2e78a0a92f3 0x28c24ffc4ed13fd)) (q (w 0x13b43e04a3189d6 0x1e163c787848f83 0x2c2500c5cb1401 0x482057c0af0006) (w 0xeb2058c11d000a 0x476298853300d2 0x298a090c2050dbd 0x2c53446df8402)))) (q (q (q (w 0x18ce2e3863294c7 0x29a640d81cb0eb9 0x224a553c7cb154d 0x128450948938616) (w 0x2d2e249848c9693 0x1c6a4dfc003137d 0xfd437d4b4d87ea 0x1a413a8264969f)) (q (w 0xd9447a4b518a5a 0x1fc103829c91eb 0x2d561df83ac96a7 0x13c41b684f50239) (w 0x13cc27a856896af 0x2cb4055829c96b3 0x23d647a851696b7 0x7025aec06513e9))) (q (q (w 0x2d860538b5f82ce 0x14cc298806904c1 0x1a4138826096c7 0x70a138c8c31436) (w 0x1bc2a948c3814a 0x44535406f8a66 0x814550800d1437 0x19ca5b2c2b3056e)) (q (w 0x20bc003800d0022 0x2da63e085c096cf 0xcec5524b6b8b7e 0x23fc08e4b6d867a) (w 0x2dc620c857496df 0x20bc415858b1065 0x22942c58a9e9067 0x1c00680110ce6))))) (q (q (q (q (w 0x96c29948339066 0x3400881ee96e7 0x7a25bac4f1000e 0xfdc38b41e98022) (w 0x1d6c250880a96ef 0x1d64250880896f3 0x2df61df83ae96f7 0x64c07880f300d9)) (q (w 0xb1c55940f1832a 0x64e1a4833d0676 0x27725bfc1d70dfa 0xcf455949dd8756) (w 0x128439e4b818676 0x2e162308a169707 0x1bf22bcc9fd0af1 0x2ad42ae49fd8556))) (q (q (w 0x23d647a8ab6956b 0x283a5a5c4131695 0xadc52e4a0f8b8a 0x2dfc190871e970f) (w 0x2acc19f873d03aa 0x27d25bfc33d0676 0x17245894b8982fe 0x1cf43bd8b13894e)) (q (w 0x2e2e3b58b7f067e 0x2e2c2b5853d0dc9 0x1cf43bd84a70b92 0xcec55982c9067e) (w 0x1ea25c5c76b067a 0x1dac2538b7f0b92 0x1dd419f873d0ef6 0x8cc26847a99716)))) (q (q (q (w 0x2e1a5bfc34909a6 0xb5c1824b8b84b6 0xbd455f8b74971b 0x340088720971f) (w 0x1cbe39780070e5e 0x4400680070d05 0x1c0f54b919046 0x5243a54b938022)) (q (w 0x2e5e1d187fc972b 0x2c025cac15f1729 0x8fc14c4b998592 0x12643c34b9b840e) (w 0x1e2a5cec66f0f16 0x2e7e0068011000e 0x2e8633781d70029 0x2e8e0eb81d50df1))) (q (q (w 0xa6a5d2c5cd10d1 0x2e9e001802b04ca 0x2ea60aa815f0e79 0x525d5c14b0e89) (w 0x203c5cf4bad801a 0x440038668973f 0x2a7a5d7c81f001a 0x254c1974a9f8022)) (q (w 0xa2431d83de92a7 0xa1e14385c28c77 0xc1a5d8c5c70de5 0xdcc0184bb3822a) (w 0x2ede01481be976b 0xcac19680530499 0xf461e88552849b 0x13bc10d82ed03e1)))))) (q (q (q (q (q (w 0x29be20c8a6e9773 0x2eee1ca80c50091 0x2ef61ef83a31069 0x2c6a5dfc8811069) (w 0xfdc3cb4bc18a7e 0x287c2414bc38b8e 0x2f16107829c943f 0x19c25e3c4a30cc9)) (q (w 0x14ea5e4c4a50946 0x119c4d84bcb8756 0x2f1e2528bc69363 0x2b6a5e6c6ad09bd) (w 0x177a5e7c58b0b26 0x276a2efc313061e 0x16942de4bd1873a 0x59445d45a58ab2))) (q (q (w 0x2f5605281c097a7 0x148a46cc09f11b1 0x59c4b14bd78d76 0x161c297849097b3) (w 0x56c2e84bdb8846 0x2f7e1f9886897bb 0x2ec22a5c61b0a95 0x15aa5ebc53f17ae)) (q (w 0x12d45854be18816 0x26545f1c4d709a6 0x1b405e4be592fe 0x170428f848297cf) (w 0xa5e10382968a3f 0x2fa619788a10371 0x4ec09b8027120d 0x296a013c2f505f2)))) (q (q (q (w 0x126451149078056 0x2fae58584d894b7 0x2c2a502ca050e45 0x2fb626984d508da) (w 0xdc25f7c2d70cb5 0x238e2b588e3079a 0x15ba58dc4df1635 0x8241814bf194b2)) (q (w 0x1ba41834bf38626 0x2f760ab8bdc97eb 0x91c105820911f5 0x119c2624bf78482) (w 0x2fee17585be97f3 0x24d25fec4970b7d 0x270c18349358492 0xaa43e049c38516))) (q (q (w 0x30064a3889897ff 0x251a601c94709ad 0x301626a84d7096e 0x188e2eb862309b9) (w 0x7c426e858d0aed 0x23c2ed458d8d5a 0x102c26a408f812a 0x238e21e88e2980f)) (q (w 0x2c262c380eb1611 0xcaa604c87b0511 0x125c4d24c0b8492 0x29165968a44981b) (w 0x13523dbc2a10f6d 0x26c43f4c0f8962 0x144e28983709823 0x134a497c3a3125d))))) (q (q (q (q (w 0x13542028c13928e 0x12d44b08c04982b 0x254e1248952982f 0x6fa60cc4091121) (w 0x162c3ae4c1b82d6 0x10644844c1d8eb2 0x1e7e3cf82da983f 0x308642884971015)) (q (w 0x21224ccc9991091 0x21ec1464c23934a 0xa74041487b836e 0x79406d879e984b) (w 0x9f413b8b1081b7 0x11641f688b68f3f 0x116c38c48b786ea 0x27ca517ca2f098e))) (q (q (w 0x27ca588c75b169e 0x2c442538851169a 0xe6c02449f3945e 0xfd41f987148737) (w 0x217e0a5885e945f 0x1e4a588c5c71029 0x43438f4793892e 0x345c94c27822a)) (q (w 0x340c24b93840a 0x126442f4c298022 0x2a7e4158a9e90bf 0x1c22615c08d0e2d) (w 0x1dea616c71b092e 0x52c4034b1d963a 0x2e4c19c4c2f8eae 0x57c4d44c318242)))) (q (q (q (w 0x93e318824e9867 0x16a2318cb390ee1 0x17ba61ac4ef09d6 0x56433345eb8bd6) (w 0x30de2f28a5e8bdf 0x219434a83b30905 0x6121d9c495136a 0x2eb20c2c003000a)) (q (w 0x69224ac0070022 0x210a259c4b301fe 0x28c42ae49139226 0x192e3258308975b) (w 0x2fe261cc043026d 0x110c09c4bf987da 0xf1c0d24c3b887a 0x1c008866e987b))) (q (q (w 0x59c0dd4c3f801a 0x1c008866c8377 0x10642bd4c41801a 0x9f455b4c4385ae) (w 0x125c4024c458ad2 0x58c2ed4c47908a 0x184418c4c4982c2 0x312e20b86668c23)) (q (w 0x1212626c27d0ad1 0x1bea1d3c15d074e 0x1dd2627c1cb03a2 0x172442549fd93fa) (w 0x29a43bd4c518b9e 0x7ec0ff82cc98a7 0x313c53086fc98ab 0x313e04d876494c3))))))))) (q (q (q (q (q (q (q (q (w 0x2672536ca6d0fa1 0x13d45b14c578396 0x316e0e4874c98b3 0x4400680070f0d) (w 0x73c0e5871c98bb 0x1c7c0ea873c98bf 0x209c6204c5f98be 0x31764008c5c9883)) (q (w 0xfd438c84690df1 0x1252630c4c70992 0x76437d4c638e1e 0x21425d1cba30e3a) (w 0x2d32632c73b08d2 0x319e26584c7092e 0x3196630849718c9 0x319a634c45d0e75))) (q (q (w 0xb1c5804c6598ca 0x13241f9885a98cf 0x1cc242dc4bd098e 0x125c39d4c6b88ba) (w 0x31b661681d90e56 0x31be39a81d50ead 0xd0454f4c719416 0x1eaa63ac34318e7)) (q (w 0x161624784910b0a 0x31946168acd15c1 0x57c40647ab98c2 0x5c42454acd8fae) (w 0x30b61fa871695c3 0x31863eb82491089 0x2b4e34f83f515a5 0x34102800703d1)))) (q (q (q (w 0x23c62f488f083d3 0x2cc2568cad10f89 0x143c55b4c6598ce 0x31e60fc82c918ef) (w 0x310263dc3f30ee9 0x2e4263ec3410686 0x32061a08c7f8686 0x125638783410929)) (q (w 0x156a641c61f0e25 0x26443a54bad975a 0x1d4461f4c85933a 0x2d342538b4e987f) (w 0x321e22e8734969f 0x1c72644c93f100d 0x247c1304c8b88ba 0x2740bd81c084c3))) (q (q (w 0x31c6638897a923f 0x2b2626c2c51899 0x23438c4c8d80be 0x2eee0118bba991f) (w 0x2ee213fc27f07a1 0xda458743d183c2 0x1ec61b687b0961f 0x2dfa599c35f1665)) (q (w 0x7ec0134b7f8642 0x2ee62e68bf8804f 0x1afa46ecb5911b9 0x79c5e746bf89da) (w 0x152e276854a979f 0x23ea5fbc1e517ed 0x17243c948fb83ca 0x2b1e0fc8ac68f27))))) (q (q (q (q (w 0x3c25d6c5c51759 0xd843d840f183a6 0x2cce1b48b328f63 0x2ff24d8c5cd1361) (w 0x13bc5e74bf98b92 0x1e5e2e38796979f 0x217a471cb5911c5 0xfd41ef485f8396)) (q (w 0x32460318a8297fb 0x10a421d836b0d25 0x9d45c946939586 0x1c0c0ec872484eb) (w 0x325629f88129927 0x324264bca310b79 0x1b2c28e4c918016 0x1edc05d451d8d2a))) (q (q (w 0x42c4ce40b98172 0x135c4f284788177 0x32664b384110f6f 0xeb429b4c9b95fe) (w 0x327e0aa875c993b 0x1da438481cd0e55 0x328e0e686fa9943 0x22452fc1c914bd)) (q (w 0x1dec38d880d0eba 0x267e4cf871e994b 0x329e3bd81c70eb9 0x32a63ba81c70ead) (w 0x32ae19e833b16cd 0x32b619e833b153d 0x2e7a657c86b0f65 0x265426b4cb18682)))) (q (q (q (w 0x12b42578b0b1967 0x71c6514cb597da 0x11b43914ca3933e 0x285c4014cb789a6) (w 0x70c64681be9973 0x221c2748ada991b 0x221e29f8bc11112 0x12a319c3f70c65)) (q (w 0x200a025c4d7127a 0x6c2444c75302aa 0x116c3e341b18296 0x32ee2308730927b) (w 0x32f619e825b00dd 0x307246ec8f511b9 0x2b8c2e085bd0942 0x316c3b548f58b7a))) (q (q (w 0x1dc2571ca610e16 0x50260ec753038e 0x1dc2597c4d7165e 0x1f3439887530176) (w 0x316e22d881a8177 0x1d32654cca90e69 0xaac3884cbf838e 0x22c38d4cc1906e)) (q (w 0x104426b4cc38ef6 0x331e1ce806a998b 0xcb2319c2ab0c65 0x71c3ac4cc98292) (w 0x1a645164ccb8e6e 0x220e4418772999b 0x267c39e81d30df9 0x8fc195499f9946)))))) (q (q (q (q (q (w 0x2d9c22d8b9e9947 0x212422d8814999f 0x6c60d88b8499a3 0xd22669c93d0fa9) (w 0x81c4864cd5856e 0x1dc44ce875299af 0x336e22d867299b3 0x1ba034c0690535)) (q (w 0x5e44b14cdd83d6 0x2bb60538aec99bf 0x19ba670ca670671 0x2f2a671c17502d2) (w 0x5e43394bcb84ba 0x79c2bd4ce582ea 0x153c36f4ce783ca 0x33ae516877299d3))) (q (q (w 0x2562625c41d1895 0x80462c4ced8ac6 0x6045414c5989e2 0x81c5964a838016) (w 0x18ce046863299df 0x33c61b58421130d 0x33760f781f519b9 0x27c2359c17b0d65)) (q (w 0x8ac1a44bdb97b6 0x4ac079803499e7 0x5e433640358252 0x47c0e14cf582ea) (w 0x23ac4774cf792d2 0x250c6784cf98692 0x3cc16882ee99f7 0xbbe48d81c081e7)))) (q (q (q (w 0xbdc0814cfd9232 0x212a17bc139027e 0x203267fc5cb0b8a 0x2032680c845145a) (w 0x32244024c9f993e 0x340e18a87329913 0x34162e285c71091 0x30cc470808b0e11)) (q (w 0x1da437f87729a0f 0x287e0aa8a1e9a13 0x171c4f44d0b8746 0x343644c8a3693d3) (w 0xfd40468ad30991 0x343e58b881295a7 0x1a0a688c40909ad 0x2f643414d13813a))) (q (q (w 0x2236073888c9a2b 0x28b268bc27304c1 0x1dd2451c93f1146 0x33fc4284b039606) (w 0x325664a88149a33 0x5268dc2b71601 0x14fc4974d1d811a 0x34861f988069a3f)) (q (w 0x319c691c343175d 0xc8466a4d258682 0xd041a18b751a4f 0x34ae45681b29a53) (w 0x25d2682cd051a31 0x1ce43ad87790296 0x31de0fc8c7692eb 0x146268cc8850ec1))))) (q (q (q (q (w 0x325440d4d2d967a 0x34be12c81ea992b 0x206a12bc257198d 0x282a588cc511622) (w 0x22c3814c5188a2 0x22b64568b46998f 0x1b7242dc86710b5 0x21d2433cb49122e)) (q (w 0x17244274917986e 0x30de2ce88389693 0x20a63acb9918e9 0x1fc0468d318536) (w 0x284650880829a67 0x22ac2254d35840e 0x34de13e856a9157 0x30da50fc4a1143d))) (q (q (w 0x15442b74d398b36 0x2812118c1f90462 0x15942db45518f1e 0xd242a884d70b2e) (w 0x1eea69dcd390ae2 0x814007899b0676 0xafc4a189d1099a 0xd242a88b99189a)) (q (w 0x139469d85b108e2 0xa6c01582169337 0x3134102894293a3 0xc742d985511132) (w 0x207c4cd85b50646 0x85c5ad45518b3a 0x1dc435387528b67 0x2a922dac7310f9a)))) (q (q (q (w 0xa6a4cdc323063a 0x2eaa483c299120e 0x30c24c8c1b31322 0x171c34d4b5b9852) (w 0xc8c18e8bab9882 0x30c604581b69853 0x18ea69dc089036d 0x135a31dc3a30492)) (q (w 0xeec2ad4d3d91c6 0xfe434f86c30992 0x34fe04d87768777 0x6d26a0c09b07c1) (w 0x30240db4d438292 0xf941f04c098112 0x351e1f984ca9a8b 0x352621780dd0ccd))) (q (q (w 0x35e21b80d70ccd 0x10de0df81650cd5 0x19aa0ddc1bb13f6 0x1baa333c0a1013a) (w 0x12cc2144d4b87ca 0x173422d86ea8967 0x353e61b884c9a9b 0x2b844044d519a9a)) (q (w 0x3fc4278429092e 0x1cdc6a8849311a2 0x1c5c03181d9185a 0x2d7e0058bd916be) (w 0x354608d81190cd5 0xd040ce8931153d 0x354e01289318686 0x1c5c333866b0382))))))) (q (q (q (q (q (q (w 0x2d7c6a8873703b2 0x13fc0d685c09aab 0xc5447886e31a96 0x282c42685e9108e) (w 0x213c1638c670b92 0x352e1a18341153e 0x213c24b848d1011 0x3945958d4b0926)) (q (w 0x76438b8d5501d2 0x12f45af8d510e6e 0xb2c4e0861e96bf 0xf946a6884c9383) (w 0x1b4a067c0cf08ee 0x282c2d3854508b2 0x213c18385c10b7e 0x20a432d89cb17ee))) (q (q (w 0x170c32882e70fe2 0x10542e785e90dc6 0x1ef42e78a9f12fa 0x33c15e82c3058e) (w 0x12643e989c1108e 0x20240a1817900b6 0x354404e891f0382 0x7540eb87370e2e)) (q (w 0x33e0838b5f0eb2 0x17942d3c09b0371 0xc8418d8a9e96bf 0x31ca6aac3491a97) (w 0xf1c0a04d57858e 0x355c6aa4d59834a 0x1cdc38b87590686 0x1ddc0e781d10396)))) (q (q (q (w 0x26cc54f40cf819e 0xd0c6a580fd1aab 0x4dc0218c7281fb 0xd0c6a580fd0087) (w 0x7440e587170eb2 0x3f606781bf0eee 0x10e0cc8d4b0085 0x356e09c83c701a5)) (q (w 0x1c5c3ac83430085 0x3f406781d10396 0x172424b86ea8087 0x4fe09f884f08a2) (w 0x30b409f83431a95 0x6ec33588090046 0x70c02f816502d6 0xa2c5ff86be827f))) (q (q (w 0x2fdc2188bb90b82 0x18f4371839f0746 0x272c32d87930d4a 0x170c2f4897d0dee) (w 0x213c01b884d10ea 0x20a413482c308ee 0x1ef425e879d0fe2 0x314442341bb8932)) (q (w 0x6ec6a5861f0276 0x5dc3e988090932 0x230c333817501c2 0x4fc3ac81d70e2e) (w 0x10c3bb81c300fe 0x10e06780fd0286 0x6fc0b286670385 0x1ddc38b875901c3))))) (q (q (q (q (w 0x1cdc0e781d903aa 0x3552021c0cf0086 0xa22067c3430682 0xc1c30d8bf7054a) (w 0x21e431c865105a2 0x3f62e38bb10b86 0x301c09fc1a301a5 0x3f43e941a38816)) (q (w 0x8dc0d1833f108e 0x256454f884f0432 0x1fc05287bd068e 0xd0c3ce87f11052) (w 0x33e067830b020e 0x7044b48d530cd5 0x2f6430b80e1019e 0x10c40b877703ba))) (q (q (w 0x2a7a067c0b5031a 0x3f61a08931046e 0x3bc4de8bb50cd5 0xd0454f82e30456) (w 0x10e40d28075018e 0x1354585833f087e 0x251c42685cb08a2 0x20ac3f9897f17c6)) (q (w 0x36a0d1c043102e 0x6e400b815f02ba 0x21e407785e50cd6 0x26c17382f110ea) (w 0xaf416387bd153e 0x3340688075033e 0x12c41cc8809084a 0x68c2668a37096a)))) (q (q (q (w 0x172c05888eb01fa 0x33c08581a70fe2 0x2f8c4a3884d0e6e 0x1fcc021881712fe) (w 0x1eda066c30b1056 0xb2c20580d10732 0x2f8c4a380cd108e 0x1fcc021881712fe)) (q (w 0x238c26a40cd9056 0x4fa06dc2cb0816 0x1edc26a8399068e 0x205c4bf8be3128e) (w 0x3f641587f30086 0x50c0d1c8770371 0x3041e3843f034a 0x33403f80fd1616))) (q (q (w 0x211c2e587370216 0x2f8c4a3884d01b6 0x205c41587f312fe 0x255a066c0cf0086) (w 0x23c436182eb1462 0x1fc42f4887910c6 0x213442385cb0f3a 0xf94585842b109e)) (q (w 0x25fc5f1894708a2 0x20ac3f98043102e 0xe646ab813e81fb 0xd0c07e87b709aa) (w 0x213406d80cd062a 0x33c5f189470216 0x205c3f9882b12fe 0x2da2066c7370086)))))) (q (q (q (q (q (w 0x8642f488630dc6 0x1fc41a08343153e 0x28dc1be83150f3a 0x2134427855519fe) (w 0x124c41587f3180a 0x10c40b873709aa 0x346c54f40cf88a2 0x326206dc3430682)) (q (w 0x10c40b80db0722 0x3f60678555019a 0x15540218c99102d 0x6ee06680cf0722) (w 0x9840eec5371081 0x5a43e9834312a6 0xf2c61581010286 0x251c23583bf0792))) (q (q (w 0x7343bb8043102e 0x1fcc06783c70e6e 0x3f43de82ab1056 0x33e0dd80cd0e2e) (w 0x194407ecbf7060d 0x4344e285c31396 0x20c054829c8377 0xd24185822b0376)) (q (w 0x213c33582c90b8a 0xd040a18165153e 0x234419f807b0fa6 0x20ac3918967087e) (w 0xd0c3f888290fe6 0x33c4238c75109a 0x7343bb8043102e 0x6ee39b80cd0e2e)))) (q (q (q (w 0x1b92178c2c911c5 0xe5c2b3853d0b8a 0x124c2668a37109e 0x211c63a884d0376) (w 0x205c3f9882b019e 0x275c14440cf8086 0x1c5c1558c2b07be 0x140c3e089488377)) (q (w 0x1e743f8855b1516 0x1fcc4158a3706fa 0xe5e426884f0b8e 0xc541cb82af16d5) (w 0x6ec04180db109a 0x1b5c371893f1082 0x17a444d863d0d86 0x1e743f888750b86))) (q (q (w 0x28dc1be84930e2e 0x213c2e387f31056 0x25544238043102e 0x134c26b8d0d07ca) (w 0x1fcc41580cd019e 0x33639b8043102e 0x24fc420859d16dd 0x255420285e90dc6)) (q (w 0x134c25684930aaa 0x74c38b87f31616 0x20ac39b80cd0eb2 0x23d2067c043102e) (w 0x252450082eb1462 0x1e743f88461138a 0x17a437186d7062a 0x134c25680cf109a))))) (q (q (q (q (w 0x1fcc585842b07ca 0x3343ac81d30e2e 0x20ac02188170e6e 0x33e448a88f4819f) (w 0x164c4ff855b0542 0x1b0c37185030a02 0x1fc42f488f110c6 0x33466587770f3a)) (q (w 0x10e44268737062a 0x33c22883c708d6 0x20ac1f28b0b0856 0x1c5c02188170fe6) (w 0x1cdc066875903a6 0x140c2808b68819f 0x17a447888630dc6 0x1e743f8884d062a))) (q (q (w 0x264c0a9848281b7 0x112c1ba837915d2 0x21d43478699089a 0xec42578809021a) (w 0x114424980db128e 0x20ac06784d709aa 0x205c3ce88290fe6 0x33439b87590086)) (q (w 0x171c42740cf909e 0x12a067c0cf01b7 0x135c1788a9f04f6 0xb2c2058c0712b2) (w 0x74c38b80cf108e 0x1fcc39b80cd0eb2 0xa2a025c043102e 0x196c4e5863d17ee)))) (q (q (q (w 0x20a461580cd8b86 0x1f4c0aa80cf8fe2 0xb2415f87bd195a 0x17142b582a10596) (w 0xf343ac8809109e 0x265451b8943109a 0x20ac26b84d508ea 0x10c40b8b330fe6)) (q (w 0x46c59741bb8096 0x29c52042f18276 0x19441418306872f 0x1ef406785c31396) (w 0xe5e0838d51072e 0xe5c0e18bbb0271 0x17143e9815504e6 0xc946a5884d067a))) (q (q (w 0x1ddc5bf82f10616 0x1d64404884f0392 0x134c51b84ad0886 0x102c4b0871708da) (w 0x1fcc4158b330376 0x6ee0258043102e 0x16fc2188a3111e1 0x23d4250848108a2)) (q (w 0x1e743f8880915ca 0x1d641858043102e 0x1b8c43a8699109e 0xc9442685cb0bd2) (w 0xe5e02581bb108e 0x23ec3de82af019d 0x2ab433580171556 0xb441ef8057072e)))))))) (q (q (q (q (q (q (q (w 0x21d432d89cb1136 0x172c3f888291646 0x211c0258325109a 0x17c0a1807f0376) (w 0xf9438b81c3037e 0x32b43e9834304d2 0xb441cb43c783f2 0xc9442685cb0cb6)) (q (w 0x250c0dd88470096 0x20ac4f2889109aa 0x12c02188170fe6 0x2c2c2218d5a872f) (w 0xe5c5dd83c717da 0x9dc656827b0fa6 0x12c3f9882b0686 0x10c40b81c303f2))) (q (q (w 0x4e21cbc1bf0286 0x1f4a0cdc4d30336 0x82c10488fb067a 0x24fc420894d0f7a) (w 0x1b8c1838207109e 0x21e42e185e90ca2 0x4c402684d30926 0x172c1cb81071aa2)) (q (w 0x20a41858325109a 0x12c02188170fe2 0x25ac13481bb108e 0x9a60bc8a328263) (w 0x265409684b711a1 0xb3462a8b7f068a 0x7c21cbc9630f4e 0xc1c0ef83130c32)))) (q (q (q (w 0xb341208bf7016a 0x1e743f888290f7a 0x9bc37241df85a2 0x81c18383130c5e) (w 0xb440ef8281053e 0x19442f3832f065a 0x494021879d1052 0x172c0268107034e)) (q (w 0x354442781bb108e 0x12842e1851b0096 0x1d64453880903f6 0x17c0b3806502f6) (w 0x9a43e983970286 0x1d8c1a487f31056 0x205c0988d4b0232 0x6ec42385cb0086))) (q (q (w 0x1360258d51109e 0xf9437189c709a9 0x77e3cb853f0bd2 0xa84427804d1082) (w 0x205c0988d4b0692 0x211c2e5804b0086 0xbc2026c84d0376 0x2dfc26888cd0192)) (q (w 0x13423a84d309ae 0x4c46a583490232 0x13602188170096 0x135c5bf8bbb09a1) (w 0x8c06142cd89a6 0x30e54f82f9026e 0x7ec11988d3026d 0xb34239846d0186))))) (q (q (q (q (w 0xd2402681c3037e 0x10c40b81311a96 0x57c404404d8096 0x10a4435848b019e) (w 0x66407c87d309aa 0x1d642e5833f0342 0x1ef409b81c9109a 0x8cc38b847508da)) (q (w 0x20ac1638b7f056e 0x1ddc0dd88470096 0x205c1a482a1009a 0xf3c33541318086) (w 0x61c4e580ef047e 0x2fb401e84af084a 0x11cc23687170186 0x5240e485c7132a))) (q (q (w 0x1d64427813b026e 0xd0417982f90fa6 0x9dc0988a9f195a 0x205c3f9882b0692) (w 0x6ec423804b0086 0x2fb2061c04d0eee 0x1d640e487171ab6 0x4d41a3827b0686)) (q (w 0x205c3f9882b0266 0x352c02687770086 0x1aa098c04b0186 0xf4335869917a2) (w 0x4e407788751776 0x110c21d8809030e 0x1c5c2048b0b1286 0x1f4c17187590392)))) (q (q (q (w 0xcf413d82730686 0x124c3bb87f31056 0x172c09884d309ae 0xc9418d8d4b109a) (w 0x10c40b80c30642 0x1340dd88470096 0x32c03f81a280d7 0x1d640a481c90e2e)) (q (w 0xcf413d83430fa6 0x4bc42685cb068e 0x211c02583251a96 0x41c02687770376) (w 0x5245af40c380d6 0x1ef465687d310ea 0x1c5c54e80db058e 0x6ec42387590392))) (q (q (w 0x1ac083804d0eee 0x33a026c0c30692 0x13541e58d590286 0x265409687bd096e) (w 0x2dfc15b82330b8e 0xd043e98a9f109e 0x9dc0268be5067e 0x1ac06183490542)) (q (w 0x10c40b87f31056 0x10e0dd88470096 0x249a025c00b16b9 0x265426c404d84b6) (w 0x30e155885680d7 0x2b0a067c6d50909 0x32096c17f01d2 0x4be12c8925124e)))))) (q (q (q (q (q (w 0x25f2098c58b1291 0x106424241338832 0x9dc13d80d2826b 0x6ee12589928333) (w 0x286a119c39d0a61 0x134a125c00d000e 0x124c26942cd9286 0xe5e4e8829885e3)) (q (w 0x20a18fc31f0b6d 0x9bc19743c7853e 0xf2616b88aa84df 0x521e7c1030271) (w 0x1f32202c00f0026 0x10642404425977e 0x32144c887c488d7 0x12d601580aa88e7))) (q (q (w 0x26d225bc68f089d 0xe9c2f7461994ea 0x1a5424f849b090a 0x26d437f837906ea) (w 0x1ed21d3c3a3035e 0x149a2f7c4ef09d2 0xe9a293c1e303ce 0x10640d785ef069a)) (q (w 0xe8c4da86b90a4e 0x6e41ec844e835f 0x13ec47f43a7890a 0xafc57d83488a4f) (w 0x29545b645ef84b6 0x102c69e8c068c5f 0x1b964a786f28dab 0x1bae5998a37196d)))) (q (q (q (w 0x30f23c9c497098d 0x143c2b640c18182 0x21ae221810290af 0xe461b38391079d) (w 0x6d21e7c02d06f5 0x171c3cd48918136 0x3b4172479b8a7e 0x33c44b68370914f)) (q (w 0x29414e48d192ee 0x13f41c683ce91a7 0x143c1088857053a 0x238e0a18482879f) (w 0xe42372c3a30dc9 0x3ac2134391872a 0x20a075c43b090e 0xc2c30f4427857e))) (q (q (w 0x121e1ce83de8877 0x1b9a463c8c70ef1 0x1da43b987770832 0xdc44a187be8dcf) (w 0x116433842cd859a 0x139c27e47bf88a6 0x2cf446548f58b3e 0x24c62ce84fd0aca)) (q (w 0x253e2e484a710c9 0x249e14f8927042d 0x6924a9c4231585 0x255e03d84d50796) (w 0x250a4c8c58b0ddd 0xcec62049c7880e 0x2114250875493a3 0x28ce19d8b5a9437))))) (q (q (q (q (w 0x1ddc520c04311f1 0x201c0af87d094eb 0x9a63b1826895f7 0x166c2be84f70919) (w 0x274e4e985c28afb 0x41c08a81bf0ed5 0x20c14c82070612 0x2fbc49a86510286)) (q (w 0xdc40982d70b86 0x204259ec27304ee 0x1f1a59ecb3d0b3a 0x204259ecb3d067a) (w 0x2cf45aec8170b3e 0x2d7e16b8330967b 0x184c14481b713f9 0x22846644b698c7a))) (q (q (w 0x2dae2e388749143 0x353a5b7c2bb14b9 0x16403e4bb58b8a 0x2b0a068c0d101a6) (w 0x2ee6005817f099e 0x2efe16282c9153d 0x4dc09d83991289 0x25160318b548733)) (q (w 0x236a5aac09b07c5 0x26c04148db8112 0x314c556873a97a3 0x2ffe40d875d03aa) (w 0x112a61ec2b50241 0x29942e145798af2 0x2ad655a877498a3 0x20dc3888cc11785)))) (q (q (q (w 0x1cc2629c835107a 0x31563b88811039e 0x112a63ac45d0df1 0x1bc4346897b1696) (w 0x28dc4bf8c129697 0x1761e2805c92ff 0x20521e2c8d50895 0x2c743b548d5990e)) (q (w 0x28bc5478814963b 0x1a8e2e686a29827 0x121a43bc87710fd 0xfdc1f04487912e) (w 0x8ac17a8b9290ff 0x321e15e8348990b 0x297427e852b11e9 0x33264f782110a1e))) (q (q (w 0x2672665c10d0899 0x239449f48a19142 0x33fe2e2869a933b 0x2ed44274d0d96ce) (w 0xcec67f8caa976b 0xf3e15d83ce99ff 0x19aa289c513159d 0x131a567c17f0302)) (q (w 0x116c4214d5388b6 0x9d627a82749aab 0x1a0a6acc08b0e31 0x2ab44fd8d5b923e) (w 0x1ec61b587b09abb 0x2a52671c17919c5 0x3c0254a958b92 0x1e4e2e487928097))))))) (q (q (q (q (q (q (w 0x342a6a3c5cf1a8d 0x17140984d0b8942 0xeee2e783ba8263 0x2d12096c00b0259) (w 0x2c4a94d5f9276 0x8c611c823092a7 0x26da125c2050495 0x42c0d849b78b92)) (q (w 0x35261a88d488363 0x9a2625c3511895 0x74c01a42698016 0x30a66148d04806b) (w 0x2642079c30d01e5 0x60464849918b8a 0x6c60e381b09923 0x4ba2e7c5cf17bd))) (q (q (w 0xc6c003412f814e 0x15f42c34bdf8642 0x2b1608d8ac48afb 0x138e271835b0b0d) (w 0x1d32351c45b0d45 0x2cf45cf4d6182aa 0x358e0be888e967b 0x214439d81b10eb9)) (q (w 0x202c2e2880c8363 0x1c6c2e287189acb 0x2ef65de88029acf 0x9ee13d827d17e1) (w 0x1f5a5f8c2c51a6d 0x1d6a69bc7d50b8a 0x35940aa8c9f0b8a 0x1d742e38756993f)))) (q (q (q (w 0x35ae2e3883c9ad3 0x21a4634894f1915 0x229454a866e9917 0x21a45a7897a9adb) (w 0x31a424b872a969f 0x31a626584c908ba 0x32fe62f8cbf0e59 0x1caa6b7cd2718a9)) (q (w 0x2b346804d718212 0x94c1cb4d738ef6 0x1400580aa9aeb 0x2c7658e88649aef) (w 0x26a2593cb271019 0x1b926bcc72d0212 0x2c443fe8813192a 0x73c08488e0992b))) (q (q (w 0x20642e788489af7 0x21d42f288909afb 0xf7c54c8a8e9123 0x2c7658e876a951f) (w 0x1dd2456c1091159 0xaec61e4d7f8136 0x5fc16f8bda8577 0x123c543849097b7)) (q (w 0x30f61a08ae2950f 0x360629882750a75 0xa3e297828f1261 0x1dc2297cb7b109d) (w 0x4343984931822a 0x104c2254b7b8896 0x36161f987d09b07 0x7da498c9310895))))) (q (q (q (q (w 0x70c0e0811b02f6 0x132c1f68bc89b0f 0x5cc5a24d89898e 0x1dac19f8c5e9b17) (w 0x128446887689b1b 0x22e43bb893f0926 0x1dcc3cd89b51202 0x231c3bd87670ede)) (q (w 0x21f455f4d8f8eea 0x8ac11c8b071b1e 0x321c39e8ab30646 0xcec19f833d057a) (w 0x21f66c683290502 0x25fe602840912fd 0xa7a583cd271701 0x2c1c43e4d8d8426))) (q (q (w 0x2c1e083887890fb 0x2ea4511889d1259 0x219e16b8866913b 0x1ddc2498a0f0ef1) (w 0x16742cf8d8f8ef6 0x2cd452a8ab29b23 0x1064119847e966b 0x24fc2e087730a7a)) (q (w 0x17a43718b6b0d32 0x1da424987750b8e 0x1dbc3b3877b1286 0x8ce6c888ff0eee) (w 0x22743b28b991701 0x250c3b484930832 0x1dbc3b38a370e7a 0x8ce1198d8f0eee)))) (q (q (q (w 0x30fa3b7cd910ee1 0x2dae631889d8392 0xe4e1c985650a29 0xe8c0ee451589ae) (w 0x2ea43a241dd873a 0x2e543e28b818296 0x1c4c0e48754972b 0xb1c02380d09b1f)) (q (w 0x36461ca814081a3 0x272a6c9c1151351 0xb2442b4d958492 0x366626e87b49b2f) (w 0x232e58c88cb09ad 0x2c663bc84610e3d 0x14ea38ec3150e39 0x366e12d835b06ae))) (q (q (w 0x129c2e4845d12f5 0x16fa6cec6f90e16 0x100434086450862 0x135425c83b1127e) (w 0xf8c1f2837f13ca 0x12f40e0807f15ba 0xe8c23d870d0e0a 0x26d445c889b0dfe)) (q (w 0x21d434c8a2d0286 0x29545d18d9c8803 0xcf419d8c630592 0x12840c6893f0e2a) (w 0x256c37e84010e16 0x21d44da86991172 0x318a200c4a1031a 0x1c5419e8b990676)))))) (q (q (q (q (q (w 0x10062008d670b8e 0x241c459850b1acd 0xf942b5856d0a7a 0x225c14d807f15ba) (w 0x20c38a8697057e 0x8fc12488a3145a 0x10043818d0b02aa 0x9aa200c4a10746)) (q (w 0x21a2135c6890c8e 0xe1c06b44b988b6 0xe1e51b84d481af 0x272a285c8851451) (w 0x1ca322c65b17ee 0x8ec1cd40738bd6 0xe6e07c81388477 0x21a22f5c4971a99))) (q (q (w 0x174a323c3f503b2 0x20a2340c16b176e 0x13bc27487ff16e2 0x1c6460f871a8d2f) (w 0x2243ba47058e12 0x1a3c22548a38e2a 0x128c2318a0a9167 0x16a4371830f192e)) (q (w 0x16324adc5e90dae 0x14fc2a38a3105d2 0x88c2808bc70b7a 0x1d1c39f874f0b52) (w 0x1b8c36b84a30b16 0x172c37886cd0bd2 0x16f42a385de85d3 0x1b8c17484671792)))) (q (q (q (w 0x1d1c39f874f0bd2 0x1d6a174c58b0b96 0x1d6c174845b12f2 0x283c3ad42e98e9a) (w 0x1d2a174c2e908cf 0x28c43aa849b0752 0x16f43a3873f0a7e 0x26544bc85a9061e)) (q (w 0x1d243a884d308a2 0x1b8c36b84930ae2 0xba42c585cb0bd2 0x119a2c6c75b08ce) (w 0x1c744bc845105e2 0xba6174875b0b1a 0x2f32178c8c50901 0x2b6a047c881011e))) (q (q (w 0x2f0404782a50552 0xaa620c83c8811f 0x4be09782591475 0xfdc1e4c08d15b9) (w 0x1c2420086fa88cf 0xd041a180108803 0x1ab42c78d988b1b 0xe941d185db1302)) (q (w 0x1c7663588108bbf 0x334a29cc53d0a71 0xd0c55347478b3a 0xa7467982168e9f) (w 0x231600282bd014a 0x2d9256dc23b0b6d 0x241a5b8c91d0676 0x2ada483c2730f3e))))) (q (q (q (q (w 0x8e45524ab7867a 0x2d641a48959067a 0x8e45b34ab7956e 0x2f725dbc34912b2) (w 0x2f060db81b3010a 0x22b25e6c33d1a95 0x8e46224c1f862a 0x325e005877c98d7)) (q (w 0x20245da852f162d 0x21b64368bac962f 0x31ca628cc2b18a1 0x156c5bb82c70586) (w 0x14fc37985e30542 0x33ce14c808298e7 0x1f4c54f892f0456 0x25641a4833f0686))) (q (q (w 0x14fc372823f18e6 0x213c42386f30d76 0x9145e74c73976a 0x12ac1da85210a4a) (w 0x10d4191884d0a02 0xd0c3cd87d3153e 0x8844ac8349067e 0x1e5c380893f0542)) (q (w 0x202425884d507ca 0x26d435d88b918e6 0x63441487f10de6 0x211c29f8bb5097a) (w 0x105437f4221909e 0x2e2c656449b8936 0x19aa255ccbd11fe 0x3022290c0a9014e)))) (q (q (q (w 0x116c54a47018212 0x213c2e285c28f2f 0x32b254ac613109a 0x302619e8d4b1366) (w 0x2a5438b80891481 0x325a520c7bd1812 0x6fc0e08d5100c2 0x5a45e68904952b)) (q (w 0x19ac6a881c30046 0x1ddc45e8a9502f2 0x2482cc371482 0xa9432082890486) (w 0x36400c85d905b6 0x140c094812b060e 0x18f4300865105d6 0x170c4e289b911e2))) (q (q (w 0x20a43f8879d08c2 0x213418a87bd0652 0x211c61b89050e6e 0x36c4828737021a) (w 0x213a000c043108e 0x2fec16d40d9894e 0xc342ca85be81b7 0x190c06d8879138a)) (q (w 0x1442e885db0da2 0x120424184150836 0x21d44da86991172 0x213c5da87f10f3a) (w 0x41c40480170a5e 0x50c0be81790cd6 0x7044b481c31496 0x1fc48287370652)))))))))) (q (q (q (q (q (w 0x1ef40008d3f0002 0x1460848a8c8003 0x14f423089ef0789 0x14bc5cc85c1109a) (w 0x43419f8cad109e 0x26d445c86f10d1a 0x36e00089050e6e 0x25ea121c52d13dd)) (q (w 0x10c40b8b2b01b2 0xb2428940d9920a 0x1fcc2578001195a 0x1dda000c4ad1056) (w 0x20ac0008d6300a2 0x10c06d87370fe6 0x1d62000c7bd120a 0x2ed4000833f01b2))) (q (q (w 0x36623a8b7e8003 0x176c13786ad1635 0x50c19882d511f6 0x22404087770382) (w 0xa24105820900fe 0x20a43f8879d050e 0x170c2f3863d0492 0xa32040c6f30d76)) (q (w 0x58c47d820b010e 0xa9c15189351b2a 0x92441487f10102 0x301a040c5c30c7a) (w 0x88454f840b0462 0x36540aa87590686 0x1c5c28d89590692 0x7043bb40878102)))) (q (q (q (w 0x29e206dc14302be 0x1b94527809304de 0xb9c06d833105aa 0x2a7c105820900fe) (w 0xb1c16182870512 0x20438b80870542 0x18f43e982491012 0x1bcc35d85c30bce)) (q (w 0x22402188768103 0x21e38b88090eee 0x213c42687c10b59 0x11d4104830106ea) (w 0xa2c43f855b08a2 0x8c1558b770336 0x1bac1a0866b108e 0x70c39b816502ce))) (q (q (w 0x1e74083810d037e 0x1c5c3f9882b0fe2 0xc2c32283068443 0x33415082878692) (w 0x294a066c5c30ca2 0x88406642a7847e 0x226c04388290fe2 0x21742e1863d10ea)) (q (w 0x30ac37985e30de2 0x14f40ee42218fa6 0xaac5bb855b07be 0x20ac54286eb108e) (w 0x2b403087170fe6 0x36c0df807f0052 0x226c2f182210286 0x21c40488750de6))))) (q (q (q (q (w 0x1ef400087d3176a 0x6fc4df8c8c83bb 0x55461580cd020e 0x1fc404381dd0eb2) (w 0x2ed440487d31052 0x23f2043c7bd0002 0x904105820905ce 0xa241458a9f048e)) (q (w 0x1e7415082c70586 0x17420eec8290fe2 0xe7c03885ed022e 0x90429786f7032a) (w 0x62c06a89cb048e 0x41c0df81c300be 0x181405a87f10f3a 0x1f4c3ac815510ea))) (q (q (w 0xa1a038c0431012 0x14e205ac5c30ca2 0x88c426855909ca 0x90447d83070626) (w 0x19444e5865b0c8a 0xa8437985e30b86 0x211c3f88829016a 0x19403380b50596)) (q (w 0x24c0e089690316 0x1c4066807f0132 0x20442088290fe2 0x20243e9875902aa) (w 0x19e0218c1080cb 0x20243e980650eee 0x1dda032c8750bca 0x19e083806701c2)))) (q (q (q (w 0x20a43f88d570169 0x21d42f280670686 0x8dc09f84d480cf 0x25641a483270182) (w 0x7745e9897f01be 0x1fc3338be3037e 0x5840af80db0eee 0x18f403280670286)) (q (w 0x1f4c3f9882b0b86 0x43de80871012 0xb9c54f4065976a 0xee42db86d3046a) (w 0x9dc5fc85c10b12 0x114c4268477064a 0x114422c8b2b08b6 0x26d435588651172))) (q (q (w 0x19e40b84970fe2 0x213a038cbbf0691 0x2ed4032804300ce 0x12cc57040659012) (w 0x199c056806300b2 0x1d642e9816b0d02 0x194556884f094e 0x21944348b2b0926)) (w 0x1665a48043097a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133053457743986),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1012735900393173226457181380626),(19,815243352043864208),(26,25577393810344079191474197003519500690074068238353),(27,16644833409),(33,16241279009),(35,7822338328240803946633),(37,96768768565387),(38,1058448728514699406),(40,576486592974413849),(44,8929007845429411061840),(46,111611974221965),(50,133055538118770),(52,914327493124669579),(53,68917073743773313179074713),(54,16616688715103144019930474951534026758),(55,1080993118353195178),(56,1090003613324312690),(57,9777116656828877479946),(61,66498447057536491931697290),(65,1425454),(71,270908146706815253709120656368990714249963810110824466),(87,95668115996815),(88,10604445847),(92,673512227711312025688995889160),(93,86446682442476294964969504),(96,4624926718783162830414067023356047),(97,11142342353119804121105),(102,316942875637783672051487391758),(103,3357676760570014154766),(104,524949448326766572244862992529),(107,136128400686889749762659555718424179056646),(108,136904298537113),(109,8928863705500779765787),(117,14832787611),(120,386577386038278509654456906192164514570246),(121,15385107007469691052057),(126,6287794585089327899150326666977302),(128,66498742214450520209424524),(142,1062978719844090060),(144,1026919683100868776),(150,1053962721878532243),(151,8412557566959812821131),(152,13872514559911175585817),(153,576523980396781594),(154,1558308699096301594),(182,1094495670428213395),(193,878304192523108507),(194,981871590655615111),(195,981886983952629915),(196,125903880405126),(201,842274295992426526),(204,114360820310152),(205,68010047157495888950247560),(209,576477796478664718),(214,1085495067505197165),(215,4722929496052166516767),(216,614065413200882294877302546446),(221,17780452909913790132056418558895472646),(222,990912325216346195),(239,8301611362648662564912),(244,1026919682631073959),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(258,107214464712872),(262,1324083581899038726),(266,95668787273862),(267,126455112851590),(271,1085496717980950733),(275,130870057148278909912268808),(278,8560329705973257412745),(280,8892384607350803603625),(281,8929237563101039280158),(285,128102769434758),(289,8892389116447653453993),(293,8412526041763293757582),(294,94911671576630320557309996),(295,2150098843603310626698781677142022),(299,71030775169441384855855179),(304,837765199746654367),(305,1053937981860438154),(306,1053944578930204810),(307,1053944579064422538),(308,1090000314990583947),(309,15237537589268316618774),(311,1414190210337841178),(312,73450951463264431780536494),(314,130304208887976),(316,1085496168560591049),(317,8892267489019131265169),(319,16108069005),(327,4766938248330156740082952647827598),(329,11879637135),(331,792729753094307879),(339,1058470171876868139),(340,4243161012901759090710),(349,8892357563211104788655),(358,70730573176183744649298114),(368,12483715218),(369,133053390684339),(370,133052988022930),(372,9150287690829002579996),(375,1058470167917576331),(376,1544785255830536218),(379,65289816381322892860866696),(395,693282995252667918627511648273),(399,9187577554574280925337),(430,14794739153262386675778),(445,13423403142),(451,8412728721890346549405),(453,127243279833567804797796360),(456,63173790476715710720688274),(457,1049465171041722536),(459,1035924683063902376),(460,564567458592812495182448738452),(461,7969700589106730524808),(467,856757880895007683834642907158),(468,1090000317541212365),(470,119860459298954),(471,128656552321162),(473,4722803382066446860314),(477,15200626076826045120544),(481,86871082655759),(483,93469629595694),(484,12322906976431257280529),(487,1085494518957334697),(488,1819518574713471015),(512,8043483056852460986384),(514,107212048482320),(519,8892393616199057277072),(527,12470512453668838203410),(530,91282533493061170858680334),(531,16174686254),(532,133055135768722),(539,73145878858448118838509682),(541,16174424121),(563,12322934006825852723217),(565,1558308699163549722),(567,9187505488733100589209),(569,86446239720617418101612566),(571,16711549081),(579,233659844657166),(586,774711505421729808),(589,576529478961553493),(597,8929305124791158956146),(602,752188008854315146),(603,235850747658262),(604,576527279267119136),(615,1053958323832209555),(616,995414277253963912),(622,23757406307),(623,23757471843),(625,9150684072475383972018),(626,2040035),(627,16242262243),(635,16645005533),(636,1049465718582927530),(643,1621357445551554600),(644,1621361843598065704),(645,601709890642776143012215996550),(649,596756016009261034817843495081),(650,8597218689972501356712),(651,1117020816129196200),(652,1117024664621220008),(654,8458081755156015649691427482067026),(655,7708172342585058639872490431930394),(656,8929012349031186292850),(659,16242204839),(663,1089990967061004381),(677,277331515939561726010775109666),(680,136905372737755),(681,131957301805228),(700,4280162587441778540566),(702,8966135553749245378714),(706,73451099037210425460940954),(710,125355601141907),(715,16443654365),(716,16645005524),(722,7708226811946787259666526789640240),(723,1288055334031802390),(729,69519728669977427678724230),(730,8486340030308973477930),(737,3539072),(743,62128917250080),(744,14351864145614343323654),(745,120407194837134),(746,14499438098204019736582),(747,14315123789751604543522),(749,14942159955973048975366),(750,15089733908562725388294),(751,1427417852999101255988421393365048682638098438),(752,3449143),(753,3481969),(754,3514655),(755,3547451),(756,3383424),(757,563016480385097808),(759,1085496718114906287),(760,3481873),(761,3514641),(762,3547409),(764,3219733),(766,3449113),(767,3514649),(770,3514653),(771,3547421),(772,3383583),(776,297135834677144667480610062360),(777,3547423),(780,576524531696025650),(781,14647165183078376472610),(782,102816753590396),(783,16174743697),(784,98967925784622),(785,32040224014487368405155874),(786,990912324880752787),(789,3186987),(790,3219795),(791,1026923531190263961),(792,10604134430),(793,4612194984013112664081),(796,3481903),(797,32342123342433154566053902),(798,3547439),(802,38689315873752889654829082),(803,576514084523155473),(805,1844886099645736075278),(808,3547447),(810,14315123807345938333762),(812,3383611),(813,70372704010266),(816,1693419988130209817),(817,711649014735487006),(818,14942313105852063088706),(820,126453636219014),(821,1089951383434608754),(822,1080944184179867760),(823,702641815480746012),(824,15052993570294320398402),(825,1116972981198831736),(826,3383631),(828,2810191),(829,576519582283071502),(830,1508776252302852204),(832,120407194837127),(833,1053922586415644778),(836,3383639),(838,3449175),(839,3514711),(841,8929278094395086880906),(842,3416411),(843,203425893269605),(844,3514715),(845,98967590600828),(846,15705358563),(849,4464634536726974890016),(850,3514721),(851,265735469839654937),(853,563003285842886688),(857,1058466873409265803),(859,13318846477486608433158),(860,3416427),(861,3481963),(862,132506990485680),(863,277331515939597768003812868140),(864,563003285842821152),(866,132505110978665),(867,14942407690241203339330),(868,2066260533831104929806),(869,3416435),(870,3449203),(874,1085491218274975889),(877,1035947773545144347),(878,1414180314733232157),(879,9150670557827942441133),(880,15101198429),(882,576520133112717354),(883,104581012674759269210636314),(884,1441849),(885,8892357587951122882713),(886,8892384587557446713513),(887,576529479565672540),(888,3440768),(889,3473536),(890,70374650331158),(895,576519582350270546),(896,14508844018487257410510865),(898,111834788881277649919819792),(910,126458870825049),(912,684627416971264024),(913,8892357587952868163778),(919,810742502202212376),(928,83573018345615),(929,73450951463264434129682626),(931,1040454671707873338),(935,837768498012987450),(944,8633918497494601515146),(945,16241811602),(951,14832353310),(958,1089973925570625682),(960,837749804301860922),(962,8929278094949205311692),(963,981864992377716826),(965,1008886590141939808),(967,14765744323),(969,12987070831177367224352),(971,12987070844371908952093),(973,68727262290027),(975,136905372786861),(977,576527280542203929),(979,96217939001483),(980,123157852962846),(981,871584749101188862991967985696),(982,1121517817746890888),(983,120960977551443),(984,1085496718383653069),(985,1089992070801293514),(986,576524531696156754),(987,1117016416606290072),(988,247615514018863101183751544838),(989,8670987639222433071242),(991,15052993577442018426946),(992,2535600817311215543840439949131810),(1010,2951812335760220307470),(1049,9150675030637351862389),(1065,1504264404458881094),(1066,188022998581273),(1067,1085494517749383337),(1068,131951596937240),(1069,74962255937879908031365152),(1070,3449209),(1071,38689205305894379926560790),(1072,15101263953),(1073,576527280542253112),(1074,576514084792041504),(1075,4612231017210325721117),(1076,576514084523606048),(1077,995394484165582994),(1078,21270183533374755186143374811437858850),(1079,576522881690370096),(1080,1058448728514674830),(1081,8855419025868775497821),(1082,3506304),(1084,70372502683670),(1085,14206428078128464511811598),(1086,6899870500373311791134),(1087,1504264402646474766),(1088,11142315338119512449038),(1089,747786512751789650465547075598),(1090,8965991420966902775942),(1091,4237642543515028428393852329292712847341879330),(1092,1035947771532107803),(1093,1288082821822488590),(1094,102266997989527),(1095,8412728728488691384474),(1096,576486592974413850),(1097,16174669881),(1098,5866722219609308495918),(1099,3481935),(1100,132506252411081),(1101,3514703),(1102,54408008319310170467590161),(1103,3416379),(1104,2176940998273362272278),(1105,8855148803294063091727),(1106,80273610948732),(1107,133055068405939),(1108,1116994972370542650),(1109,396361850943848470),(1110,2066247026330824859673),(1111,129207784521837),(1112,396355252263313434),(1113,235851150409750),(1114,2547999),(1115,576514083516579862),(1116,3416445),(1117,87421510426771),(1118,102815008759955),(1119,986391133402873998),(1120,842260551895662682),(1121,96217938968721),(1122,1035924132234158225),(1123,136350046101534),(1124,247613398103512853256054390794),(1125,1117024664621424808),(1126,14832279698),(1127,1121523865061097589),(1128,601709589665870997896386068625),(1129,792729752826011793),(1130,1080987066072694873),(1131,8265123215508995563547),(1132,842269899086766219),(1133,14508844000472858901004305),(1134,74962293200719305290121384),(1135,1035930179481075739),(1136,576478346570022926),(1137,1558330689396105290),(1138,123159933321309),(1139,15772237997),(1140,131957301846188),(1141,136351858401432),(1142,94018915745931),(1143,102266997932188),(1144,576527279736946744),(1145,8929287095548503801968),(1146,1053969871657287846),(1147,2066260542078180442126),(1148,157232310509582),(1149,247607957310045204831870730246),(1151,16242229475),(1152,1116979576859156510),(1153,11142315338119445266446),(1155,9187564044322470224045),(1156,13651153631026661179442),(1157,1053944579265749130),(1158,8633913992245169733770),(1159,1035924132972388494),(1160,12483633308),(1161,9150639005139001606187),(1162,990912328639144095),(1163,4722776328030002585614),(1164,129207784136843),(1165,129207784038539),(1166,1058448728581857422),(1167,120407194738827),(1168,128657558593683),(1169,990912328639144083),(1170,11745468558),(1171,1035924132972314758),(1172,123709555384477),(1173,8633913992245169840270),(1174,172631043563546),(1175,13355929156955450859567),(1176,1540357527001825362),(1177,788222854663643278),(1178,576519580135342127),(1179,1085497268072218825),(1180,986391134678106271),(1181,14698438810),(1182,1008908579233275962),(1183,1711436585461702748),(1184,13577366650333239574576),(1185,8412728729038447247554),(1186,119860794843279),(1187,9187505493132019597506),(1188,13872528070710124806169),(1189,2744635),(1190,1058442130840871051),(1191,563003285104230429),(1192,1914056233065988110),(1193,1094503367009583251),(1194,16108069073),(1195,68010194627865137105731722),(1196,1482928),(1197,21270183533375662950495815347705684002),(1198,8302016736649549545659),(1199,123709555384531),(1200,8892357587952331268290),(1201,87421510361227),(1202,15101264077),(1203,136354543018136),(1204,10671513742),(1205,1507501),(1206,15101296841),(1207,14564253830),(1208,96218677125262),(1209,120410617782426),(1210,86447346399161059162128475),(1211,123709823754385),(1212,563016481593032760),(1213,576514084792107040),(1214,576511335945879578),(1215,9187505493130475708561),(1216,247615514018863101733507317766),(1217,157783878352922),(1218,1053937981860438159),(1219,1053963273782313164),(1220,252229069071179790),(1221,71032767710572707816292511),(1222,132506990739625),(1223,1121528813870252208),(1224,563016481593196636),(1225,247615513981974117185715519494),(1226,8412728726838417309849),(1227,132502963167313),(1228,9150521906047507890285),(1229,9187505471139035340972),(1230,114856217986605282539479147),(1231,711654513233231905),(1232,12765709902292852490266),(1233,900821639964467334),(1234,1585329197751697440),(1235,7708172398800220013494626989596701),(1236,576478346570055702),(1237,576478346570022929),(1238,3246996269736592064526),(1239,1657386792527921249),(1240,1585333595798052896),(1241,12349415569),(1242,3408000),(1243,563003285641101341),(1244,576527280542253081),(1245,11812544649),(1246,70374650331167),(1248,8892019777293851410572),(1249,11438341438628461461518),(1250,70376864759833),(1251,72846193360510446223368386),(1252,16174940329),(1253,70372703944730),(1254,15101296721),(1255,15101296729),(1256,1080966726450217072),(1257,70372099932182),(1258,157232310509594),(1259,129758143275051),(1260,1058469622188753101),(1261,12765561280205473407007),(1262,1058466323049701515),(1263,170428060811295),(1264,1288079525166710815),(1265,10671538191),(1266,15101239504),(1267,98416962257043),(1268,68727060914268),(1269,120960976576539),(1270,990912328639324365),(1271,132506990731433),(1272,1094477525197996179),(1273,106394622413788642609471520),(1274,7158129430352400441490),(1275,30226503176130749656219666),(1276,4464481378051263963150),(1277,87421443252359),(1278,8855148803289835233310),(1279,2535581007851665260734022372622370),(1280,15200662114420969373776),(1281,1080965077316993168),(1282,9187564041576979857602),(1283,12765709898993713274909),(1284,183628039061578),(1285,62128917282904),(1286,931039717589282765553613340744),(1287,68727597850716),(1288,132502561013806),(1289,1711436585998639196),(1290,132506722107537),(1291,1540294300586934294),(1292,1540414696908734471),(1293,1053928081825964123),(1294,1540294300586934342),(1295,4612095886679368613917),(1296,183624683593798),(1297,12765561280206010277917),(1298,2150183023526277184971203076702218),(1299,648596970684858415),(1300,1058448728716075162),(1301,96218408689806),(1302,1558304301117038618),(1303,131951059804241),(1304,2535600816102142132265419658395682),(1305,68916815340717699916611740),(1306,123615100291544634567647238),(1307,8412728729037172129949),(1308,986403780672577695),(1309,102816485294234),(1310,13651153631026661310546),(1311,792729753027223687),(1313,120960977551507),(1314,8633913992795529773222),(1315,616566986015765833424005963970),(1316,1085463728604979342),(1317,102815008792718),(1318,66196437098682903925309578),(1319,1630361895557619754),(1320,102815008735379),(1321,1058470171877130378),(1322,11812544665),(1323,11342651537),(1324,8597119583838369095820),(1325,12765583798204147130397),(1326,1040428282691272873),(1327,10551947454772330766350),(1328,711654512695975969),(1329,1089973925906169995),(1330,1950085030084952078),(1331,873796744135131270),(1332,1008892086759727135),(1333,7158124910807975280774),(1334,8855274904080005603375),(1335,1666395641519759419),(1336,129206173646957),(1337,129204025663563),(1338,1288162544939057166),(1339,1396179110363332646),(1341,1360113478899384337),(1342,16108069068),(1343,8929305058264664907793),(1344,986404327542382734),(1345,1089991519904424075),(1346,10201784459),(1347,1089991519904153746),(1348,172627285418026),(1349,13577380161131920097297),(1350,576486592974413846),(1351,12323433926726932578318),(1352,188022394601503),(1353,8855274911783164182555),(1355,1085496717980590253),(1356,1504264404458881038),(1357,131957167767722),(1358,1089968428347703312),(1359,1089970077414260850),(1360,1026919682966675591),(1361,68915929865480813361356946),(1362,8412526042313250930856),(1363,837768498281513018),(1364,96217938968711),(1365,96217938993287),(1366,120407194804371),(1367,3394610781114079592462),(1368,711653962940539014),(1369,810742502202261534),(1370,911196410293036476090521354270),(1371,1085496165607538863),(1372,842260551761551502),(1373,87421443227783),(1374,7158151948349799022735),(1375,101716571013289),(1376,121510666330258),(1377,1053962723422060682),(1378,788217356300263559),(1379,70729023469513376347185294),(1380,119857237205085),(1381,8264857502583775559738),(1382,981886981669904411),(1383,8929210522808557289586),(1384,8265123232005697019962),(1385,38689205310390284046303249),(1386,126456253702278),(1387,8486335536606225973407),(1388,136351858360472),(1389,75264635254997320633229446),(1390,1504261105521393678),(1391,1121521663957368967),(1392,8117553796212875042955),(1393,1008893188419747873),(1394,1013429777423040668),(1395,53199082445646305766228104),(1396,30226503171627150095958022),(1397,1026923531257372807),(1398,102816082550923),(1399,1026923531257372819),(1400,7158142932354115649670),(1401,102815008710798),(1402,716157013348991110),(1403,8670987648018593210506),(1404,91819892392071),(1405,8855419042361449373723),(1406,123709823754381),(1407,123709689503900),(1408,16711549097),(1409,8855491084563197567006),(1410,15100256345),(1411,83021718290482),(1412,9003105606939358675099),(1413,8412728724089973784721),(1414,1053944579802652841),(1415,1085496168560730313),(1416,16107962497),(1417,941321048106991645),(1418,1121530463204868265),(1419,8929206002163748003866),(1420,1116979579207753758),(1422,67707889390474486385737758),(1423,9150670554525783662760),(1424,136354475475033),(1425,131955691233424),(1426,8080547694432385982598),(1427,128657491198027),(1428,1053965468308422745),(1429,1089994265327452249),(1430,96768768655499),(1431,557138306461838821665126088838),(1432,92369581219870),(1433,132506252288153),(1434,8892141386029535010846),(1435,1121498023584841758),(1436,127004197142558),(1437,4243192539750364233750),(1438,1053965470187978848),(1439,1121524962492252266),(1440,842269899086880907),(1441,1008921775722152029),(1442,8412728727937257545882),(1443,1288055334098952214),(1444,133049564938337),(1445,66194370797589734380273686),(1446,79173159493713),(1447,5756032739718975914016),(1448,130305752514731),(1449,96768767614991),(1450,1504242962169978911),(1451,15772459226),(1452,16175112368),(1453,564566551271195428713596698780),(1454,15033319520),(1455,576523978181787674),(1456,96217939026059),(1457,8707921672960638042284),(1458,1026919682966675598),(1459,1116991675178483832),(1460,8782877617357913024864466516492302),(1461,54408008319310177916690463),(1462,1026923531190263976),(1463,1085494515534741673),(1464,1058471269308424334),(1465,1062978719843836079),(1466,124806650757288),(1467,1089950282312196177),(1468,9150566931049000927325),(1469,1540357526599172178),(1470,128656887865482),(1471,123709555024025),(1472,6862900449929091866651),(1473,5829873757559806713886),(1474,12618117945200270843926),(1475,127005338452137),(1476,66195846802871445708161179),(1477,1058472918575866025),(1478,1396179110363332630),(1479,1022418831984132266),(1480,1053941280395296874),(1481,1026919682631098536),(1482,8043618172539943247899),(1483,1008926170479853643),(1484,16712081577),(1485,96768767647783),(1486,67707889381477186628796509),(1487,1008905284121591904),(1488,47153494062834282639663137),(1489,702645114417979425),(1490,544988887132012576),(1491,70729023428980979902242951),(1492,711654509138894875),(1493,1080962878159519873),(1494,61147023406922231373257586619848196130),(1495,126455918198952),(1496,28455182449),(1497,170428060712991),(1498,16241401970),(1499,1117020812505088120),(1500,1053962721878720659),(1501,114910240563337),(1502,12323479010009252757518),(1504,7890565457472423925014783756255249),(1505,563012083009323025),(1506,792729753027199111),(1507,122408351372412926619615298),(1508,123315045737123898500644930),(1509,1058470171944280203),(1511,4612231018310374096936),(1512,11677196303),(1513,87421711753363),(1514,96217939001489),(1515,563012083009732650),(1516,87421711687819),(1517,9003105611887026856083),(1518,117570471193471488694116358),(1519,1026922431410020487),(1520,1085497267669303441),(1521,8412728726287990104209),(1522,8412728714190879137937),(1523,203543699298603833271004418297796624095009789440016390),(1524,2176904968926251892750),(1525,68917073743777711762456721),(1526,8412728728487013326993),(1527,70376462180378),(1528,16174940333),(1529,1396182408294162473),(1530,170436113776662),(1531,30225580726323877744304167),(1532,1711436585662947419),(1534,1504255606821888014),(1535,8265127719112046247969),(1536,75264524628598617919791298),(1537,9187505493131415617730),(1538,9187505493131415535773),(1539,132506252443793),(1541,1414189110826254383),(1542,12987070839973862924320),(1543,123709756670109),(1545,131956428898385),(1546,9187505493132220842129),(1547,75264524628598619060584605),(1548,123708548259985),(1549,120407194837142),(1550,1035914786183061529),(1551,4464323755913066569753),(1552,1117012562409168989),(1553,106394622792077815088644128),(1554,96768164479022),(1555,10604445719),(1556,131953811882113),(1557,1089950282311655439),(1558,1089950282312065105),(1559,8855419025868774957083),(1560,1288047087694561297),(1561,4722776342873476685846),(1562,1693423836756484184),(1563,16712089714),(1564,6789163011584847675537),(1565,995412625906122888),(1566,1008905832937685025),(1567,810742502202245148),(1568,1080962878159519856),(1569,1666395090623094843),(1570,132506856521904),(1571,1053962166686457949),(1572,122407096840672632358789126),(1573,284756435243629658348332335110),(1574,16175136941),(1575,837756396002205711),(1576,73145325325501721108406314),(1577,1080992568865587247),(1578,1035951070201970721),(1579,10551974491763392094230),(1580,129207985717422),(1581,123153624801369),(1582,981883686357368922),(1583,711654513232846881),(1584,1053944575707963435),(1585,810742502202146832),(1586,1121483179171127326),(1587,16711491729),(1588,106393515591121023353356320),(1589,1085496165473321129),(1590,8043465042452072341537),(1591,8855139800492855271457),(1592,72541305245646266477281368),(1594,684626314707804176),(1595,1085496168560328873),(1596,132506856513705),(1597,1080950778497736734),(1598,131952670908528),(1599,1053941280126771306),(1600,128654136025194),(1601,1085496165405638672),(1602,1026922431410167975),(1603,12349464721),(1604,114856808354507320143347802),(1605,5756068768515994812448),(1607,1116971880478531599),(1608,1089991518897430667),(1609,6862873421734660751393),(1610,8855491120853322301482),(1612,9150666048178987663504),(1613,74962256266692162812575888),(1614,8707921668563799457930),(1615,9150566931049268863003),(1616,8043492068451037167649),(1617,172634801659954),(1618,86446239594516636052193327),(1619,711654511353274393),(1620,8855148809893817745441),(1621,136351992578168),(1622,133053457694834),(1623,73148424792895005734371537),(1624,1008900885806555232),(1625,8412728721890614984857),(1626,8412728727937257513105),(1627,8892357587952868016281),(1628,12618608894186114187286),(1629,126454038732889),(1630,1080993118353318063),(1631,8264852999535111446559),(1632,1080990364070191151),(1633,86871083286543),(1634,8855450584057690783888),(1635,837748699420680207),(1636,8892371083905390207145),(1637,188022394503193),(1638,1932103070188789786),(1639,9150593965844059193433),(1640,1117024664016519257),(1641,1117015865373171770),(1642,12349464745),(1643,8633913992243559088167),(1644,86446682316374399376424982),(1645,9150242661980829392985),(1646,8855495607955443761286),(1647,102815008694411),(1648,58639802099289691528446086),(1649,842260551895662620),(1650,9150427321111833264248),(1651,203417369329699),(1652,9150670557278186627245),(1653,104580717184511244448808986),(1654,132507057660085),(1655,96768768434215),(1656,1094503367077224661),(1657,96768433111086),(1658,8855279415932480438384),(1659,87421376118918),(1660,1116994973981704344),(1661,601709589665870997346227650754),(1662,129207784169611),(1663,1116995523469181057),(1664,12766200861174904094746),(1665,1053925883809447993),(1666,16644964481),(1667,65891770407783708416532502),(1668,70730203939511060128219166),(1669,4612167953619255377949),(1670,1116991675178483841),(1671,70730425165314363635752986),(1672,123709555286161),(1673,70728027169676516144496746),(1674,70728027219216661935603818),(1675,102266259726495),(1676,601709588411321238805166506118),(1677,16711540905),(1678,5387097863744825712655),(1679,109412398870107955571154991),(1680,1080983763846643793),(1681,126455918166173),(1682,136904633983121),(1683,11745435801),(1684,124806315090073),(1685,2066206490635576492054),(1686,9150666052577034363022),(1687,7158178969948368552070),(1688,96768432914478),(1689,96768431890447),(1690,132502560030759),(1691,136351925149754),(1692,2039922),(1693,10551749296938616537105),(1694,8892344074954157342896),(1696,1504246260704862239),(1697,10551803340134145040398),(1698,183632468164622),(1699,1585329197751664672),(1700,2028471242300489109506482273075206),(1701,1089972826193207410),(1702,66526963794000),(1703,16241328242),(1704,8928940288138948984946),(1705,12987084355170791555104),(1706,1117021357562667097),(1708,1116971880478400527),(1709,70730240837512706336538730),(1710,8634062602235907547242),(1711,1026944424796725402),(1712,8264843959346414444571),(1713,68917073743779359821881503),(1714,136354072633434),(1715,136349106577424),(1716,131951865372700),(1717,15436095601),(1718,871556941150943524012352536608),(1719,8486511176441534857249),(1720,981868287690530839),(1721,104580717454778903634608220),(1722,8671005639326553186472),(1723,86871284777103),(1724,67705454285131172496531482),(1725,576514080697950222),(1726,9150666047623862616096),(1727,1080950779504091151),(1728,1058470170803470504),(1729,188030649040918),(1730,1080966171660525626),(1731,66195846775840500618510478),(1732,8276094666767776804783863443767328),(1733,8412728727937257791645),(1734,1040427732599685255),(1735,8633778867209890963487),(1736,7969934802677914607764),(1737,70370891915290),(1738,576519580135317530),(1739,132506654998697),(1741,129205704024239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c1a482391429 0xf4556866a80cf 0x19c54f819904f6 0x211c48f82cb12b2) (w 0x1641f283f3185a 0x2d246bd405980ca 0xe0432a40678136 0x26946a08433076a)) (q (w 0x26c1f985cf1532 0xd046a580708103 0x1d6404088470686 0x44c0da8d4317ba) (w 0x23842f2889b0d4a 0x19c39b804310ea 0x2d2402c87770136 0x1f4c41487f10f3a))) (q (q (w 0x32da02cc7bd0002 0x32ba033cb331286 0x13545f684d31646 0x1c641587f300ce) (w 0x210462889d707bd 0x18cc4aa82ab112e 0x1c5c6158b771762 0x30644278bb509ae)) (q (w 0x1c42578943132a 0x20ac3f98067108e 0x5ac6af40718fa6 0x164443682a119f2) (w 0xf9422889b90b26 0x1fc43ce84d509a6 0x2ed40288777109e 0x1cdc426882b0086)))) (q (q (q (w 0x19402c881700e2 0x14642387bd0002 0x23c41138127060d 0x16443e08a310412) (w 0x170415085bf0b26 0x250c258837d19f2 0x1e7442380510926 0x170c328884f0fe2)) (q (w 0x1fcc5da89b51172 0x1cdc42683151056 0x19402c881700e2 0x3142028c7bd0002) (w 0xb2c08689c501fa 0x1fc42588cf90542 0x2ed42e186511052 0x1cdc42683150fa6))) (q (q (w 0x141c02a86b68103 0x33416a838306f2 0x271437a831707be 0x1c5c61588f1021a) (w 0x134c60383e508a2 0x1442aa808109aa 0x1fc43ce884d062a 0x21d444d85ff1052)) (q (w 0x1cdc02187d3176a 0x19402c881700e2 0x250a000c7bd0002 0x14650284af1802) (w 0x107a000cc370001 0x4245a340598862 0x1c669e84d480cb 0x2aac5b08d51086d))))) (q (q (q (q (w 0x20ac09740818002 0x298c00040878002 0xa7c1148cac816b 0x3f615f8ab681c3) (w 0x49e017802910e1 0x19ac53380e51451 0x4be00081270fe6 0x149c43840b5816a)) (q (w 0x4bc05a805f1232 0xcf451940b58002 0x5bc0bc8acf1056 0x96402f829f0452) (w 0x1dda097c0010096 0x23645a087171862 0x1fc070413f8002 0x4fc043877711c2))) (q (q (w 0x96408388750bca 0x10c0978bb50002 0x3943f98ce0810f 0x23ca070c0870cd6) (w 0x14f456e83e516ee 0x210443a86e51136 0x8fc0728bd5176a 0x19ac05a812d1012)) (q (w 0x4148807f010e 0x1fc470877701c2 0x3865da81070086 0x1d62097c0e50381) (w 0x17940d9814b067e 0x384097413f90ea 0x4b4404813f0eee 0x2ed405a81070086)))) (q (q (q (w 0x2c5a043c0870cd6 0x292c0e0814302fa 0x2b9a070c0291082 0x1c5c54e833f067a) (w 0x41c4d5412f8002 0x10c05a80e10eee 0xc0128029025e 0xc1a043cbb5010e)) (q (w 0x11944dc40b5862a 0x14bc20a897c81c3 0x1cdc6c380811012 0x25a40e0814301c2) (w 0x140c2808a310f82 0x2a2c17387770ab6 0x2a745b28c3107ee 0x1fcc41587f10f3a))) (q (q (w 0x179442780430002 0x81c5fa40e190ea 0x178c08380e1053a 0x170c328884f1762) (w 0x41c5fa40e18002 0x384150829d040e 0x38600085c30ca2 0x107c097c62d0c4d)) (q (w 0x112c2c8820d15d2 0xdd41bc8307062e 0xf7c18a84611292 0x2ddc06a873710fe) (w 0x29c2908d510e2e 0x1fc4708777014a 0x1b5c347865101c2 0x21d42e188970bf6)))))) (q (q (q (q (q (w 0x1e744278bb10bd2 0x10c00082811052 0x832070c84d020e 0x382097c41f025e) (w 0x282209fc84d0b96 0x944642416187ca 0x65627d8a9682df 0x332a0ccc3f3129d)) (q (w 0x2ed44e541dd88c2 0x7e41178a448443 0x106c08783a6844f 0x2a7415f8a7e821f) (w 0x8843e9422f8002 0x886000823f04b6 0x353a143c4bd1655 0x1f4c12682d11462))) (q (q (w 0x1e742ad85470956 0x1b0c00082810fe2 0x15544da889f0bd2 0x2132126c84f0a36) (w 0x21a4143845b08ee 0x2102143c0431692 0x18ac427824d1282 0x15741dd83890caa)) (q (w 0x20a43f882bf108e 0x10cc2f486c30002 0x10c5a4886910ca 0x2a7a126c2870542) (w 0x211c2b5895904fa 0x9341f2822f07e6 0xa1c11c861e850f 0x30b41f988470ada)))) (q (q (q (w 0x8be126822f07ca 0x2a7a126c52b079d 0x65414c428792b2 0xbac20a8a30832b) (w 0x1b744be85c10b7e 0x1d6429781431402 0x230c04081bf16ee 0x22e42f289e10eee)) (q (w 0x26d443a85e9113e 0x11e42e5884f01c2 0x43f8879d109a 0xdac1b287d30086) (w 0x8bc40b83a91012 0x205a040c59d08a2 0x206040822f12ca 0x88403784fb053d))) (q (q (w 0x36e00080db124a 0x57c3bb813f037d 0x14dc11080e18286 0x1f4c42380db128a) (w 0x135c4aa847b0b3a 0x326a06dc22f102e 0xadc54f813f8682 0x41a48c870566)) (q (w 0x1fcc415899508f6 0x4fa16dc22f102e 0x2afc54f8959057a 0x23ac23d80010442) (w 0x36c4ca859d05b6 0x1fcc42380811056 0x1f4c070822f102e 0xc1a06dc59d108e))))) (q (q (q (q (w 0xb54281844b025e 0x1a3c328859106f2 0x218c37a887911e2 0x43418a88750b86) (w 0x20ac22889950e6e 0x205c00082810fe6 0x2a2a070c5cb045e 0x164c51887c1055e)) (q (w 0x22e42df85c10b22 0x1c5c5d889b50bc6 0x124c4a1837d0812 0x202407084d309ae) (w 0x20ac3f8879d01b6 0x1f4c11788170fe6 0x167442685cb0102 0x4255884f108e))) (q (q (w 0x96c5b78cac8103 0x65206dc0810002 0x9344f740e1856a 0xd0454f8349157e) (w 0x20400082bf0686 0x4bc06d8344825f 0x38612980e081b7 0x415f895901b6)) (q (w 0x21c52840818102 0x2cb4290827304ca 0x4040829d0532 0x50c5928b16810f) (w 0x19441838107037e 0x2a7c1a18bb50b86 0x21c10382110426 0x1fcc1a489590616)))) (q (q (q (w 0x21e04088410002 0x20ac0a4816f0fa5 0xd0c14340db8002 0x1fc14d80db0eb2) (w 0x34ac32785e514ea 0x8441a4830b1766 0x4540008043040e 0xa1a06dc0870eee)) (q (w 0x406d829904e6 0xdcc6648846825f 0x1184470844d0b96 0x167452a884d0e6e) (w 0x1a343bb81150086 0xa7403f8a750c1a 0x4bc043800101b6 0x21045e1884e8087))) (q (q (w 0x211c54e82a10102 0x20e40008043057e 0x10e0e68c308003 0x284a040c15f0371) (w 0x162c3cd4087831e 0x4be15f8c4481b7 0xcaa09fc5c70cb5 0x65653b816f9736)) (q (w 0x88616b86510bce 0x7aa117c59f0001 0x8ba126c16702ca 0xb5404742538832) (w 0x18f435d82d705a2 0x23e2e186f3126a 0xb5c5af89eb0c31 0x1de45d2876a850f))))))) (q (q (q (q (q (q (w 0x1c640e88818855f 0x43439a42b58ef2 0xbae2e684ca85b7 0x106439584611015) (w 0x2062198c44d089e 0x1a7c27f84c70b5e 0x182410384fd10ba 0x275469583730c1a)) (q (w 0x20d21b2ccbf1162 0x171463043898b3a 0xe9e14083891226 0x2e6419e833b1721) (w 0xe9c42285c51086 0x171c42243a7907e 0xa405643a7874e 0x2b60df81c1150a))) (q (q (w 0xee63fd85c50fed 0xeee10181fd1a19 0xcf468682c90dd9 0x16745d743c59a0a) (w 0x20da227c33d086f 0xc8c22744659ad6 0x1192227c33b078a 0x2e6421b44658b3a)) (q (w 0x113c4b5833b08ca 0x34141648d0c8903 0x113c1a4896b0902 0x1bb41a4444f8676) (w 0xcf467f44818592 0x12ce18e8bae8957 0xd242cb85150b6d 0xcf419d8bae8a0f)))) (q (q (q (w 0xcf424084ab0b3a 0x167412487cc8903 0xe9c124844f1a6e 0x1fec2e387ee874f) (w 0x1dec2e38774889f 0x20442e4883c8a2b 0x171439c45218b3a 0x1d040e045278e76)) (q (w 0xc8461c452f837e 0x165629080368a73 0x16be41e85c51075 0xd0c2b78511175d) (w 0x2b743a9853d07ca 0x25640468d0b125e 0xcac32e88970d76 0x20d402882d71006))) (q (q (w 0x20f438887cd0fd2 0xe9c69c859d103e 0x33e22b7c5950902 0x1d6c6858d6500ce) (w 0xee41d38bb70686 0x31142ca84811a6e 0x15bc2e2884316b2 0x2344a583de8b93)) (q (w 0x327c1f283a3065e 0x34340338bf11aca 0x34dc1dc895919f2 0xd041a18d0c8b97) (w 0x2d642e488450b96 0x15bc6b385af18f2 0x12062ca83a70902 0xd0c34d8c791079))))) (q (q (q (q (w 0xf141a2456f92b2 0x2fc468643c583f2 0x9ec34d43c5878a 0x15bc1e284771732) (w 0x120420589590692 0x12cc1a443c58b2a 0x16542058d0d131e 0x12cc13e8be08967)) (q (w 0x12062ca848112b2 0xf142e28b991075 0x1d4a1e2c48118f2 0x20d43e683411a16) (w 0xb141648baf107a 0xcec2ce83a7078a 0x1fa440f80511006 0x167416282c9175e))) (q (q (w 0x210a240c3c50b2a 0x33fa259c8450b8a 0x12041e282c50592 0x172624085ae8adf) (w 0x28dc6b28c9f1459 0x172e1dc84931286 0xb322e6c9cd0c75 0x17346b2806712ce)) (q (w 0xa2431a86950b96 0xee41d382a1011a 0xb2c6b382c50776 0x15bc69b84b3078a) (w 0x16542e48b0f0902 0x85610a84fc859b 0xe9e3b48ba919d5 0x1c021e2ccfb0001)))) (q (q (q (w 0x11946824481839a 0x3312166c2cd0967 0x8045d5456f92ca 0x141a2cac20303fa) (w 0x62c0e045c98b3a 0x171c3eb45cb92d2 0xa043dd45c78fa2 0xd5c007835b059a)) (q (w 0xcf419d82048b9b 0x17362e6844f1732 0x153c13a800d14a5 0x2594283811d063a) (w 0x167447f85511732 0x291a13acd390ae2 0x2d5c50282750b62 0x173416684650aa2))) (q (q (w 0x2e14503875a84eb 0x270a0d8c4190362 0x359a232c63d0ca2 0x341415082cb0902) (w 0x25641398d0c8a0f 0x8fc29589ef0a0e 0x236a283cd05059a 0x16ba2a8c109039a)) (q (w 0x34dc16b80010b3e 0x178413a83090676 0x9d42938637021a 0xa841658d6714f6) (w 0x16c613a8d0512b2 0x135c4f2893708f1 0x17d45f3447984ea 0x285c59d869105b2)))))) (q (q (q (q (q (w 0x1d740e9810d08c2 0x2346b284db0002 0x271c08e8743146e 0x11e41f28403080e) (w 0x20c43fc82cd0772 0xa8413a85270b8a 0x80c4ac82751ace 0x121c244440385ce)) (q (w 0xaa45c68d650c9a 0x10e422883e5021a 0xee439184d309aa 0xb2c5f042a9862a) (w 0x34dc20182a888f3 0x8240f082030676 0x167c00085270416 0x23423c82750b5e))) (q (q (w 0xaa613a84791ace 0x1352201c2cb0da9 0x1c2243c2a919da 0x1eda2afc55f0ac2) (w 0x25642b184d7071e 0xcec69b438f89fa 0x50c07845cd85ae 0x12c4248875d0bb3)) (q (w 0x104c3278d650c0a 0x173445583051676 0x28542288d67021a 0x1fe413a852709ae) (w 0x33b400084931062 0x157c1c784db0a52 0xc5415484870b3e 0x78410383b90b8a)))) (q (q (q (w 0x82c1048527059a 0xaa613a85b10b5e 0x12c424885d90eb5 0x104c3278d650c0a) (w 0x173445583051676 0x28542288d67021a 0x20b43fa84d509ae 0x121e67684d50926)) (q (w 0x10e459d84891ac9 0x173639184d308a2 0x3c419686590c05 0x228446380ad0286) (w 0x1d6c19d81d31a6e 0x133450a8d670682 0x20b43fa85270502 0x135a266c49304ea))) (q (q (w 0xbf42e684cd19da 0x136c29484870602 0x81c10183b9071e 0x82c104852703c2) (w 0x9d415485b10b5e 0x9d41dc855f059a 0xbf613a85af045e 0x14344ac85650f6d)) (q (w 0xcb21c7c2750b5e 0x91c0f885db01ba 0x1b2c144857b0482 0x19fc33b863d0bce) (w 0x141c13088c681bb 0x3741ef839d0a6e 0xb5c166828109b6 0xb9c5b180011a6e))))) (q (q (q (q (w 0x82c104852703c2 0x16bc2cf882d0fea 0x15a4150828103fe 0xe3c2b38c8f07ca) (w 0xb3417e84790b62 0x341419d82a904ea 0x25ac68640dd84ea 0x37613a80dd064e)) (q (w 0x37468289ef0b5d 0x9d42d741f184ea 0x15c16b8a2484c3 0xc3441687a10546) (w 0x307c2a8887b0612 0x1784166851b115a 0xaa608481b70c1a 0x2e34127c2d9049d))) (q (q (w 0x9b411e830b0d92 0x15c05f80bd0066 0x81c1a781090506 0x2e211ec20b03c2) (w 0xcc277875b00da 0x104c018857513f2 0x250c521848903e6 0xce40d88d650302)) (q (w 0xb5c16c8d37067e 0x8640fe82cf05a6 0x182c36586951a0a 0x183c2f8860d0d1a) (w 0xc62938109036e 0x107433283a10bb5 0x26242bd84ef07a2 0xce0f0834f0aee)))) (q (q (q (w 0xa8c019852b0061 0x2c41ba823d0902 0x78410584fd09b6 0xe741b982a9040e) (w 0x41ef83e1069e 0x215c287859f07ca 0xa046b380af04c2 0x10ac1b382190a36)) (q (w 0x7f40f8854d0a26 0x341416482cd0772 0x178430586cb01ba 0x183c44b85f10c1a) (w 0x149c4638109036e 0x231c0e6808904ea 0xb2436a8d670a4e 0x9d41dc8d0501ba))) (q (q (w 0x4496824e8063 0xd341bc85af0b3e 0xa8c1f081e50a36 0xf7c145828d00ae) (w 0x192433f8639113e 0x50c18384650c9a 0x149c14080ad021a 0x2341f283490616)) (q (w 0xb2436a8d6700e2 0xb341dc8d0501ba 0x3592019c03104ea 0x24e402bc57b0832) (w 0x34dc000833509b6 0x16bc196859f09fa 0xf841b980ad0286 0x8fc44b889f0d96)))))))) (q (q (q (q (q (q (q (w 0xc0c47b864d0c92 0x8ac18582810066 0x2341f283490472 0x1b546b3803100e2) (w 0xee468280dd0592 0x1b2c02b403384ea 0xc142e686491286 0x171441640579a0a)) (q (w 0x19e4198406d9062 0xb6402b40af87c2 0xdd427e898109b6 0x33c1ce80af06e6) (w 0x1b41dc847b0832 0xd1202bc527021a 0x15c6b2816b02fa 0x7ec14080ad0286))) (q (q (w 0xf94115830b03f2 0x10ac1a48239080e 0x1c404681fd12c2 0xb2436a8d670062) (w 0x7841dc8d0501ba 0x16bc2cf80010416 0x32dc018c2750066 0x11aa019c3b91a0a)) (q (w 0x4496865f0d32 0xd044ac8c9f04e2 0x27bc2558d370502 0xee468280671aca) (w 0xc40198493059a 0x15e68289ef1a1a 0x234557839d11cd 0x1af41f28a37193e)))) (q (q (q (w 0x124c02b82c50ad6 0xee40338d650066 0x34dc16684791ace 0xc468289ef0956) (w 0x15e10083ba8067 0x2dfc2b189591a19 0x1b602b89951966 0x1b2057c2c914a9)) (q (w 0x15c019854d0a9e 0x341401882cd0772 0x5040128b2e8067 0x110c686831b0276) (w 0x32dc4ca837108f2 0x2ccc057805700da 0x2ccc28b87b1189a 0x2bc01982cd0772))) (q (q (w 0x4ea019c0311a0a 0x1240028025119a 0x135c26880c9072a 0x11d423b8b7f09a6) (w 0xc60188033064a 0x1482019c09b0101 0xc601880370062 0x16ba01bcd1b0105)) (q (w 0x2afc2b4852b079e 0xafc1a48239161a 0x1b601880831a0a 0xafc02b85ef156d) (w 0x1b401880831a0a 0x15c13e8d0c80af 0x313427c86de80db 0x2564686806d04e6))))) (q (q (q (q (w 0xc40418d05057e 0x1724269405780ae 0xe5a036c0570b36 0xd245cc899b0f3e) (w 0xc404182bf16b2 0x166c02b408180ae 0x20604084b28163 0x30a41a482b700d9)) (q (w 0x204018808304e6 0x9cc4cd406d9622 0x2d6404080570692 0x2e60188083057e) (w 0x2a142e5406d80da 0x171c35385150386 0x8fc1a0833b1ad2 0x2c4423a88590102))) (q (q (w 0x30a2064c05700da 0x20405c834904e6 0x33e0bd87a68173 0xea4353890b0a2a) (w 0x171c1a080c91ad2 0x2e4c14880b1047e 0x251c1598081056e 0x11d442c8595089e)) (q (w 0xafc02b806d1622 0xcec01880830172 0xadc15985951726 0x20c04080b9057e) (w 0x77c5c840318062 0x1a6c5ba8c41197a 0xacc15b82a10676 0x2f0c5c840578062)))) (q (q (q (w 0xaf438c406d997a 0x210c33d880a8103 0x106440540b18062 0xcf45c783488173) (w 0x2d9a064c25b057a 0x96c51d804d124a 0x6c66bb876281bb 0x1fdc0d880a915e1)) (q (w 0xae42cf80dd0672 0x96c655883b14ba 0x37641d859f14c6 0x2ac6bb8aeb13e9) (w 0x37402f87f7105e 0x2a467241b184b6 0x5fc0648af683bf 0x17c0d880a30ce6))) (q (q (w 0x266202fc0dd03be 0x2c437283e507ee 0x32601888431016 0xa44064812d037d) (w 0x17c0ef807f047e 0x1c6405380a90ce6 0x3b449c40c9814a 0xe1c5bc40dd9586)) (q (w 0x212440c885104f2 0x1bfc1f283f707ea 0x37440580b90162 0x32441d89f10002) (w 0x210c3fb882f00fe 0x2a4339805f03be 0xc40528719014e 0x71c52a87388173)))))) (q (q (q (q (q (w 0x4543ad8cab11c2 0x35dc15e8031067e 0x32605c877900fe 0x27e051809f0ce5) (w 0xad40e48d8b0eb5 0x1c643bc87f7105e 0xc408a89aa8363 0x27c38c81b103bf)) (q (w 0x27e05c87790192 0x212439c82bf0c5d 0x2c40ef83f7039a 0x2e43bc882f00fe) (w 0x202fc09f00be 0xcfc4ba40b193e2 0x21d42f2882f0c5e 0xaf404f880b0172))) (q (q (w 0x17e018805f0e32 0x32fa04fc0311121 0x1c8205cc1a70686 0xaf423b40c983b2) (w 0x2b7429f867c8363 0xc443a41f18062 0x8f6018886e83f7 0x192a127c3730661)) (q (w 0x9860f181e503c2 0xc420c858b0f69 0x127c2a286ee84db 0xe9424242718062) (w 0x564087427582ba 0x9e64fb83de821f 0xa8e3c8881d1301 0x274a154c031160d)))) (q (q (q (w 0xc45af82d7050a 0xb360468710856b 0x70c0a181070569 0x1d9a173c07f0382) (w 0x161c00042fd8136 0xcc627080008607 0x139a1c3c8850001 0x15fc000438f8ae2)) (q (w 0xee62c080008743 0x132a172c57105c9 0xc426343bb8062 0x113e01885ac879f) (w 0x16aa232c0310b51 0x108400044798062 0x10a62b884288843 0x2211c4230001))) (q (q (w 0xc42ad44818b06 0x121e0188556890b 0x1702255c0310b75 0xc42ac44b38062) (w 0x132e01885bc898f 0x1312264c0310991 0xc42df44c58062 0x13862b885a0899b)) (q (w 0x2171c57105c5 0xc42ae42df85be 0x141e01888e089cf 0x25ea286c57111fd) (w 0xc443c450f8062 0x145601889c48a27 0x17a228bc0311379 0xc443145218062))))) (q (q (q (q (w 0x14ae0188a0c8a4f 0x1bc22a2c0310b85 0xc44da454f8062 0x155e01886f28aa3) (w 0x1e8a2acc0310dfd 0xc44d4455b8062 0x157e01889a68abb 0x1eca2b1c5710f09)) (q (w 0x15c41d445658ae2 0x5b60b680008753 0x1df22bac03110d1 0x15c4531457f8ae2) (w 0x160e2b885968b03 0x2a2a2c3cb090001 0xc443245958062 0x166e2b888328b2f))) (q (q (w 0x147a2cfc0310cb5 0xc449a451f8062 0x16a60188c348b43 0x2a322d5c03110bd) (w 0xc41d945ad8062 0x16be01889ca8767 0x27ca2d8c031116d 0xc45f745bb8062)) (q (w 0x16162c280008b7b 0x23c22dfc0310f55 0xc463845c18062 0x1476018851c8b87) (w 0x30ca2e2c5711921 0x15c454145c78062 0x17360188ad28b93 0x25f22ecccf10001)))) (q (q (q (w 0xc468445e98062 0x17c60188d068bdb 0x4ca2facd190001 0x15c434941338062) (w 0x138e27180008bf7 0x2d7a300c8d10001 0x254c00046058062 0x6be01881ae8c1f)) (q (w 0x1b92315c031122d 0x15c4373462d8062 0x9a62b882688c67 0x2d2a31ac0311aa5) (w 0xc40d146378062 0x18ee01886f48347 0x322a320c03118d1 0xc455a46438062))) (q (q (w 0x192e0188b4e8c93 0x230cc0310c31 0x15c4543457d8afa 0x193e0188d928c9b) (w 0x26e232cc03110b5 0xc46c4465b8062 0x8ce2b882328cbb 0x35e232fc0311639)) (q (w 0x2f6c00046678062 0x19de0188d948cd7 0x343a322c0310c89 0x15c434b46798062) (w 0x628580008cf7 0x256a285c0310bbd 0xc406645df8062 0x15c62b888a6819b))))))) (q (q (q (q (q (q (w 0x126a323c0310c8d 0xc425c449b8062 0x169601885a48973 0xa1a047c031011d) (w 0xc41b242878062 0xd962f0854e8063 0x239433c467d8612 0x19fe1d18a1a8cf3)) (q (w 0x27d40f782bf1979 0x366c12d817502f2 0x128466681fa8d27 0x1a9e34a85508d2f) (w 0x2c9c38d8bfd1035 0x128428f832e8d6f 0x974493451f82aa 0x144a12ec003014e))) (q (q (w 0x18b440146bd85ae 0x1ff422d880a8d93 0x89e11a82268da3 0x1b4e3e885cf0f8d) (w 0x1b563e38ad10a1d 0x1b7e3aa81cb0ee5 0x1b96024831b026d 0x1b9e27185890a4d)) (q (w 0x4ca376c0970371 0x7544db46ef82aa 0x15a429e84ca8de3 0x129c50746f3857e) (w 0x1bde290869e8deb 0x10e624484390ac9 0x4061b883cb0201 0x10fc54280c100f5)))) (q (q (q (w 0x7040df810106d6 0x5ac258896d09aa 0x406346854e8183 0xae446943cb942e) (w 0x1a7c1dd46ff8422 0x1c5e34f84c48e03 0x250c256840901a1 0x1245dd8aba8e43)) (q (w 0xc9426b84d1072a 0xe62024c0d908ea 0x2faa1b5c36b0886 0x1aa07fc0ff033e) (w 0x11451b8079018e 0x1ae3098544808b 0x1e44ca80ff0271 0x4e6152894081ff))) (q (q (w 0x16f20cfc16b1689 0x106430c43998292 0x1f5449e86d48e6f 0x1d066b087fc8dab) (w 0x110c09d89a31875 0x15262a484b28e87 0x1d6618d83210019 0x1d8e3c581d10029)) (q (w 0x1f1215ac2b50345 0x1dde28983cb05ae 0x1daa3becc930f8d 0x50c2cf478598be) (w 0x1e7e0df879d85ae 0x30fa3d0c50d14a5 0x1c0a3d1cc6303ae 0x285a3d5c74503ae))))) (q (q (q (q (w 0x15da178c41905e2 0x12123d8c4dd07a2 0x1ad429547b394e2 0x1ef61fa85748f6b) (w 0x1a0a171c2f305c5 0x338c46088a50d2e 0xbce0a18ab9197a 0x6622adc58b0ab5)) (q (w 0x1f5c3a287d10f56 0x202c18a89788fa7 0x1fc608683cb101a 0x162c4bc82ff0c31) (w 0x1cec39c84190796 0xb5c0ca47f38e56 0x20260bc8580832b 0xf2a40bc0a91b19))) (q (q (w 0x31d4385482988a2 0x20c661088189057 0x230409a83a30d05 0x1a9e353814302ea) (w 0x304c4728b210989 0x8fc02b859d192a 0x148440b8aab0d3e 0xafc15e8aed0d4e)) (q (w 0x15e0e0817d02d2 0x70c02b81270d25 0xbcc0e040578382 0xbcc579811e85e7) (w 0x2bb414e82130386 0x247407e891d071e 0x2e2c63c405780ae 0xbce15f8b5916da)))) (q (q (q (w 0x1a34096824f11e9 0x153c083811f0472 0xcdc52a81bf0692 0x16745c5821114ba) (w 0x374400412d8152 0x23d42cd829503e2 0xdec2ce81751722 0x13cc0c48cbd07ee)) (q (w 0x1a6c6318c4106d2 0x2bb40968aa516ea 0xbcc05280a900fe 0x1b462040dd8676) (w 0xadc3108b7518c6 0x29419d80dd0542 0x15e041805705e6 0x1b60bb817b0f01))) (q (q (w 0x10da06ec4a108d5 0x4b610081fd0406 0x1a6c0968a0f105d 0x124c101820103fa) (w 0x7c61178bae8313 0x62410181fd0402 0x2acc4e78a908313 0x106453787cb00ae)) (q (w 0x138410081fd0406 0xa1c3e5424f825a 0x158c2998b73047e 0x13c4140824f1002) (w 0x62427a836f06da 0x153c366868d0b36 0x4b410081fd0406 0xa1c124882285e7)))))) (q (q (q (q (q (w 0xa1e04187cb18b2 0x852310c0db1045 0x1234214800506f6 0xa1c3108533066e) (w 0x13cc1b7836909e2 0x7f4101869b09ea 0xcfc3a842158402 0x200441184a118b2)) (q (w 0xbcc509821501b6 0x62434d882f09c2 0x154445c812d0b36 0x7c410081fd0406) (w 0x7c6101820103fa 0x2341b9828f0105 0x14cc1ef83db00fe 0x13c42b28563073a))) (q (q (w 0xf9427a836f06da 0xf244114215845e 0x854400811d049e 0x225c40f822f0b36) (w 0x153c2ab868d0d9a 0x7f4096836d09e2 0x2d640c482030402 0x159c205870f07ca)) (q (w 0x7c441384f509e6 0x209c3798286823b 0x20043a88a31067e 0x132c24984a70946) (w 0xc3c2328a1317f2 0x1544293885d1172 0x8bc2cd8ccf0a9e 0x203c3f0878d09e6)))) (q (q (q (w 0x8040fe869b023a 0x8045d7882f0406 0x80c21b820303fa 0x65208ec20103fa) (w 0x12c43c7412d8616 0x32cc4cf41838306 0x12dc0fd4189823a 0x1dcc69d8712832b)) (q (w 0x7f662d885083e3 0x1a2100c7630cc5 0x27f4441406980c6 0x18f404183c30346) (w 0xd0c55242038a8a 0x15344c64215823a 0x93e11c82c918d6 0xa1e2a282cd14c9))) (q (q (w 0xdc2147c7f10fe5 0x47444742cd823a 0xda608e896085e7 0x26521b6c11d128d) (w 0x474008436f823a 0x3608e800c8023 0x1c8a003c11d000d 0x4742374371823a)) (q (w 0x48608e812086e7 0x2a821e4c11d1545 0x4745854429823a 0x11be08e8ade886f) (w 0x2a92251c11d15dd 0x4745b244b7823a 0x13c608e8bec8997 0x2f92279c11d1809))))) (q (q (q (q (w 0x4745c944f5823a 0x158e08e89428a9b 0x92a2b2c11d146d 0x4745ad424b823a) (w 0x188608e899a8b37 0x1baa349c11d17c5 0x47430046a7823a 0x1bae08e8d5e8c03)) (q (w 0x271a2f7c11d0bdd 0x4740f446f3823a 0x1c3e08e8b4483d3 0x2f7a391c11d1ac5) (w 0x4746c54751823a 0x1e3608e897e8ec7 0x18ba15dc11d0575 0x4742c6462f823a))) (q (q (w 0x19e08e80668b1b 0x1423e5c11d16e1 0x47460a4051823a 0x1fc608e8a048fc3) (w 0x32d23f9c11d196d 0x4741e24801823a 0x203e08e8c02878b 0x32ca40fc11d182d)) (q (w 0x4740604823823a 0x1c8608e87208183 0x1121b5c11d06d5 0x47407f4045823a) (w 0x67e08e819e81ff 0x2cf208ec11d0eb1 0x2d723acc95914aa 0x168604185a105ae)))) (q (q (q (w 0x204c3ac8827857e 0x1f1c41388128eb3 0x2d608680b4904f 0x204a417c1430ced) (w 0x2c3425b45a18b42 0xd0c419c9590692 0x241c3ac83269073 0x16844ac8b9f189a)) (q (w 0x209c3e385a1161a 0x2e5a2d0c8270692 0x2a3c3c587599242 0x1fc05380a9014a) (w 0x209e40981fb1136 0x12c14d892504c9 0x1c2c5e1881a84cb 0x205413282a1057a))) (q (q (w 0x1ff2132c8130b42 0x50c0b4817d0cf2 0x1c2e41388148cf3 0x99633c85a104ca) (w 0x2a3a33cc5a10e15 0x7ec40a889b0eb2 0x2943c5867901fa 0x204c03f80a70152)) (q (w 0x1692132c2650382 0x169618583490542 0xd0c1a482b71961 0x1f1c0a486668cf3) (w 0xd0c05c874d067a 0xc741928323173e 0x34e41cc87c68ccf 0xacc3a68b9f0676))))))))) (q (q (q (q (q (q (q (q (w 0x199c1a48679056e 0x2d72132c2650ed6 0x99440c881b01b6 0x2cf2132c813102a) (w 0x25641a480fd161a 0x2372132c265057e 0x167440c439998d6 0x4a406b812a8ccf)) (q (w 0x45c22640d7876e 0x17a42418ae907a6 0x1a6434784c107da 0x9e41f0411783f6) (w 0x309c5c2863084f3 0xf4e0fd868f0e3e 0x28f21f0c7a90ec9 0x8521a9c35106a6))) (q (q (w 0x85615f8d270682 0x1a2c36583530ff1 0xd441a684510892 0x11fc3ec46798fea) (w 0x1f74269849300ce 0x1a3c34c844908b6 0xd4c2ad86cf0e4e 0x16743fa86790ff2)) (q (w 0xd441a5834f069a 0x1f721a5c7e7045e 0x214c1ed845110c2 0x155c34688970892) (w 0xd441a7834d0a9e 0x261a1a5c34b0fda 0x12c426c434d8976 0xf7c33a8700869f)))) (q (q (q (w 0x198c5358bd086a3 0x13410b435380fe 0x28ec12543db90e2 0x112612d804d124a) (w 0x35d226cc2730a99 0x260c0d9467583f2 0x15d424c8d208cf3 0x24c2e846cb8a1e)) (q (w 0x33e2049c34b0132 0x26615f8051033e 0x190c32583f51055 0x1b3e22d82ea8c87) (w 0x6ca380c34b1191 0x21220d9c305116a 0x1e743e843058b3a 0x200438a470b82fe))) (q (q (w 0x32a40e581c9102a 0x20da393c7570eea 0x1c2e3858759845e 0x1f663938a930ab9) (w 0x15d23eec6f70c69 0x22823f3c63b07ae 0x1d623f6c7570e4e 0x1fb43ba42e385c6)) (q (w 0x1fd608a85068fdb 0x279c3ba8d7f0e4e 0x1fe638580130106 0x1fe42998b8b0a19) (w 0x31042a98333067e 0x25cc16e8759067a 0x1c2c076800b1586 0x1dd46bf87f481db))))) (q (q (q (q (w 0x3b607682e285bb 0x1632171c33f0e4d 0x4542d647f99a4e 0x68445e8104904f) (w 0x245407782f90886 0xf9415080d2820b 0x70403f83df0512 0x8fc14080ad008e)) (q (w 0x235437840479272 0x1cd4256884b102a 0x18e40fd889b008e 0x310403e87570aae) (w 0x41408c833b067e 0x24e44b9839d04e6 0x4c16e8a39122a 0x1c82023c70b0016))) (q (q (w 0x245440a871512e6 0x1d5c3938c6f03a6 0xcec19e833f1882 0x22f417141058e6a) (w 0x1c2c0098047020a 0x11c5268082808f 0x2742023c70b0016 0x8444994105867a)) (q (w 0x30c4041807f0e2a 0x7ec2f282dd0a0e 0x4141718775022a 0x191a082c013106e) (w 0x68639a881511aa 0x11c07481bf0209 0x3fa023c0ed0e16 0x2bf403d4045808a)))) (q (q (q (w 0x3e425881a5008a 0x12c4312800b0026 0x1f4438580130fda 0x1e3438a4045808e) (w 0x14542f288490086 0x1f6416b811503f6 0xb5c08a80450e6a 0x1d6402387d10026)) (q (w 0x1f9c44540438eea 0x235408581cf00d6 0x11640a87750e6a 0x1ee6bf87f90105) (w 0x1312076cca30531 0x312c1f3884b1792 0x1e6431d844b06ea 0xd2c0fd868f104a))) (q (q (w 0x3e42ce8cd081f3 0x20c1058837146a 0x1ec0d1815b0ff2 0x178462b83090eae) (w 0x7ec2a7869f0bca 0x11440a87990a42 0x11c3e882d70086 0xd2c3ba81150eb2)) (q (w 0x11638588bb0087 0x1cd428a8305106d 0x11c3e882d7008a 0x226c13c40458eb2) (w 0xf944f1804783f6 0x21cc24e881509aa 0x20943cc80d50926 0x1d5c0228119100e)))))) (q (q (q (q (q (w 0x1d6203dc8bb02ca 0x33d43e888070dde 0x5943ab8045000a 0x1c5a03dc07b1176) (w 0x8ba07cc521022e 0x235407fc837142e 0x41616d81fb0d1e 0x1e344248b850eb1)) (q (w 0x1a3c39a8013020a 0xb6c022880703f6 0x1a3c07f410580f6 0x13ca07fc80703f6) (w 0x115c424804707ca 0x70403f80ff08c2 0xb6c08287150342 0x20943cc80d50026))) (q (q (w 0x114403807b0e6a 0xf94023410582ca 0x3fc228845709ae 0x2c16d85cb00fe) (w 0x1cd4412879901aa 0x201c082832900f6 0x235436540ff808a 0x3fc40a8c6f102a)) (q (w 0x1ec02281050eae 0x21cc637850e81ff 0x11440a88d5067e 0x41607f87d100f6) (w 0x115c26b83e504f1 0x1a3c3ac8a1708a2 0x1fc08381fb1136 0x1e6406a81c1037e)))) (q (q (q (w 0x1cd40228807104a 0x3fc3e8817500f6 0x4c27a407b820a 0x2bec04581b881ff) (w 0x1a44309833f022a 0x201c22884191522 0x1d6403d8775008a 0x4ca07fc0ff0e2a)) (q (w 0x2bec40387590926 0x11403d8775067e 0x77a07fc0ff09a6 0x3fc39a8715039a) (w 0x20a207fc07b0eea 0x1d6403d8775022a 0x4c3498045100e 0x30bc2ae40ff81fe))) (q (q (w 0x1ec3ba80ff020b 0x35fc0d14117808a 0x219c3e841a18eea 0xaf40d8862f1092) (w 0x1c5442581a10106 0x201c08b8ca90392 0x1dd407f8c2f0eae 0x1dd408a804500f6)) (q (w 0x2ba44d6411780f6 0x22c1ba83790fca 0x135408a88b107ca 0x1c5440388250f32) (w 0x13c438a81c909e2 0x1d5c00984d308a2 0x1ec3ba80ff185e 0x1fc51541d3808a))))) (q (q (q (q (w 0x1e640d080470106 0x1dd408a8807104a 0x7242ae41a187ca 0x2dfc10b81a10e2a) (w 0x135c572842b045e 0x30bc3ab80d5000a 0x1dd408a804501fe 0x120a0d0c11700f6)) (q (w 0x7ec28b869907b2 0x4540d084510346 0x1dd407f8c2f100e 0x74c249804500f6) (w 0x1ec08587748343 0x32a408287748217 0x42c022807b01fe 0x1b1a07fc1a10e6a))) (q (q (w 0xd2c2ed41058696 0x6861a585dc8217 0x19920e9c34b06b9 0xd2c32a41df8696) (w 0xb761a5867085b7 0x1752171c34b0ba1 0xd2c00d43058696 0xd761a589fe8037)) (q (w 0x1f021ecc34b1461 0xd2c51a44578696 0x3c61a580f0893b 0x2f1a279c34b0d7d) (w 0xd2c5e445cb8696 0x17561a588fa8ba3 0x2fda2edc34b17b9 0xd2c62445dd8696)))) (q (q (q (w 0x191e1a58bac8c4b 0x1efa01ac34b0069 0xd2c32e46558696 0x19161a586448cbb) (w 0x177a285c34b0a15 0xd2c06645df8696 0x19961a58bc0819b 0x35a047c34b011d)) (q (w 0x69c65f40d78696 0x19c60d38b948697 0x1e12348c1a71701 0x207c3f846bf8696) (w 0x1b2e5d38a448d8f 0x1dea068c1f901a1 0x7e63b5873d129e 0x212a377c5ad0105))) (q (q (w 0xe6c560470b8b9e 0x134c41184b1072a 0xb341b781c90eba 0x344438d439b8ff6) (w 0x1fec1b782cd0736 0x1fec1b7877b12be 0x144c16780ee8737 0x187401e8187114a)) (q (w 0xdac61d81150616 0x134c40084f50886 0xe6c3fd836f0ef6 0x724494875c807b) (w 0xdbc3bd803d0e36 0x2b340d1403d8ff6 0x12c4661833f022a 0x1c6c0e4875d09a6))))))) (q (q (q (q (q (q (w 0x30643fd836f0ef6 0x120a077c7fb059a 0x154434a8d7304ae 0x31c0628691030e) (w 0x30ec406861d023a 0x200427a849306d6 0xdbc3bd84d31046 0x316077803d0ff6)) (q (w 0xc062874309a5 0xdbc0778367007a 0x15cc117403d8ff6 0x153c41e868d1522) (w 0x2144230865b0a2a 0x329c38d87fb0f1a 0x1dec01e873b039a 0x3160468350807b))) (q (q (w 0x27a063c90d0105 0x288432a40ef8286 0x6e08884470036 0x150428481df0d69) (w 0x61e27384850446 0x144c0fd85731165 0x95e18a810d0cb6 0x112a1a8c7e70a0d)) (q (w 0x1ac2d3436b8202 0xcac029832c8737 0x9be13784b280a7 0xcb638881d90e61) (w 0xc9a064c0c90029 0xd244ac856d0472 0x12cc11c81ac8887 0xb2c1a48959064e)))) (q (q (q (w 0x13141f283f50df2 0x7ec29086a50dc6 0x1cac24b8a0b0e6a 0xafc22141ad8e76) (w 0xc6c1908c628887 0x12561a184948a13 0x150627e859d1a59 0x1d9a2b6cb751b01)) (q (w 0x7160838115038a 0xc240e281430c09 0xb5c11f820706ca 0x158429841c583d6) (w 0x150427e890d053a 0x7141ab835506be 0x1e0411781eb03de 0x145452a8728838b))) (q (q (w 0x14642ce87f705ae 0xd7e2ce878106be 0x224c23c885d0a9d 0x1fdc1af88a50b16) (w 0xa4427e859d09fe 0xd540f781c5052a 0x1eec13341c583d6 0x7ac1ab81ef038a)) (q (w 0xcdc49d41c5845e 0xa560f581c504cf 0x16ac1afc33f0cdd 0x16743fb811508b6) (w 0x1e1c0e281eb0f16 0x52c1af4365852a 0xbc4228895c8a33 0x7141b083630a32))))) (q (q (q (q (w 0xa540f58787022a 0x12841af42f186ca 0x1e1c45282f106bf 0xbc60e2822f052a) (w 0x147425588af0fd5 0xd221b2c3571172 0x41c27e81c30526 0x113c50b84ff0616)) (q (w 0xd9436c868b08ca 0xd540f7845106be 0x10642ce87f70b16 0xa4c19f8ae48527) (w 0xa4e452878706c6 0x1e2c24b83650aa1 0x1fdc20c858b0526 0x22943c381ef0b3a))) (q (q (w 0xa5411782f10ece 0x71633481c503d6 0xa72149c1430b5d 0xa5615e8c8715aa) (w 0x24ea0c1c1831275 0xa4e3c0823f0526 0x7aa0dac1430369 0x99e0f582670526)) (q (w 0xa4e11f82d70655 0xb5c18a81090365 0xd561658cf885e3 0x20a1afc1070f3d) (w 0x13bc2eb4365990e 0x904123857705c6 0x332227c1e305ae 0x128417444ab811a)))) (q (q (q (w 0x2f0a28cc5a3141e 0x41c5c6451d8542 0x15861a082048a83 0xba63ae82e90ead) (w 0x68a2b9c9e91b1d 0x2e3215ac2b5189e 0x72c5cf45ab8dd2 0x295c2ebcc3f1566)) (q (w 0x2fcc31185768cdf 0x1c00682008c47 0x1a2e29087168403 0x19b2060c0c109a5) (w 0xb040414117822e 0x1a4645c85508583 0x115c24384c10965 0x35342dc84868d6b))) (q (q (w 0xc4c23286b507fa 0x170445c86c30dae 0xff622d85510a42 0x356a232ca571721) (w 0x46468a44878d02 0x59434145b9837e 0x16e64fd85b902ce 0x48e0148d130245)) (q (w 0x11961a1834108c9 0x124c0d280df037d 0x2ca430f883f1416 0x73c3b98165097a) (w 0x20fa35ac4650e66 0x124c63b86d99416 0x37c0d2858d068e 0x59441a86b5037e)))))) (q (q (q (q (q (w 0x73c3b984bd1652 0x70206fc4650e66 0x32a091c1bf0246 0x940e140cb868e) (w 0x59c34180a10196 0x73c3b980df0246 0x1b62065c4650e66 0x121c065861f188e)) (q (w 0x1dcc25e8b2901be 0x32e2328733039e 0x73c3b9819d0245 0x37e06584650e66) (w 0x210c16782570dcd 0x4341858b3f0a26 0x124c2458c468247 0x48c30f883f1416))) (q (q (w 0x1dc06f8165075e 0x104c065807500f2 0x1dcc0fd868f10aa 0x11943998b29039e) (w 0x360c5704075897a 0x306c341810700c6 0x124c62385d30d02 0x2bc41f83ff098a)) (q (w 0x1a3c1a083431722 0x1ccc5e981fb0d4a 0x1c4c0e8877303b2 0x233c266407780ea) (w 0x210c23b8c81046a 0x1dc228845b097e 0x22e40ec8733108a 0x1de03a87130aa2)))) (q (q (q (w 0x1dc190831b18fd 0x1d438981d90e66 0x201424c86d880eb 0x1c4c0ea87331aba) (w 0x1d43aa86df03ae 0x7040e1805b1382 0x75c38986df013a 0x1d43aa81d50e66)) (q (w 0x6fc0a180f880b7 0x27ec02d86830232 0x201424c88210f2a 0x1c4c0ea87331aba) (w 0x1d43aa86df03ae 0x13fc17d831e80b7 0xb0c41f823d1722 0x11dc633861f0542))) (q (q (w 0x130c22d8843064a 0x1c4c399805b08a2 0x1d43aa81d703aa 0x201424c859700b7) (w 0x22f466f868280eb 0x13cc259407793f6 0x126442283f304de 0x201403b87cf02aa)) (q (w 0x296c1d9842d1aba 0x15443718699113e 0x1d41c2852103f6 0x1dc3e7815500b6) (w 0x16e43aa8d5d100a 0x16e43aa84990a1e 0x1d602d8d5d100a 0x1d4389805b0f79))))) (q (q (q (q (w 0x1d54589856a80ef 0x25645c88c8104fa 0x1e642280af00b6 0x14f408d823b0acd) (w 0x12cc09d814107ca 0x1d5417c894f094e 0xb145c8831b0682 0x2bc03a805b00f2)) (q (w 0x114429086e3108a 0xe24421407780ee 0x20fc1ff805b0972 0x1d603a871300ee) (w 0x1de41a859d1aa9 0x201203cc33f0f9d 0x1dcc02d81150b8e 0xfcc2cb409d80ea))) (q (q (w 0x1f3c62380fd107e 0x16c2d68083013a 0x27603a8773022a 0x1dcc08a805b0ab9) (w 0x15240e940cb80ea 0x37e18c86110cae 0x37c07cc2ed0999 0x163c229857881bf)) (q (w 0x16c2d84123882e 0x4ee03a8773022a 0x4ec06f821b0cf9 0x211409181250d22) (w 0x1dcc08a87cf05ae 0x284c3ca882100ea 0xb5c28988450d22 0x1d43b981150f9e)))) (q (q (q (w 0x4ee0d8808281bf 0x199404a81418e26 0x116432a82db093a 0x45402d88210f2a) (w 0x35220b2c0750ee6 0x59e1dd837f003e 0x1dcc02d816513a9 0x1ac22d884300ea)) (q (w 0x4543e782d70246 0x37c25280750ee6 0xf5c1dd406b908a 0x1824346869f089a) (w 0x1132091c05b0c1a 0x1a3c3528a9102ce 0x48c4ea815b03f6 0x1dcc08a805b00d6))) (q (q (w 0x1f3c410879500ea 0x1ae42280df094a 0x1954226837f0775 0x1132091c4a50ba2) (w 0x1dcc08a802100ee 0x1274496416580ea 0x1a7c184812302ca 0x182444f85e10d1a)) (q (w 0x1ac47c860b0c1a 0x1f3c16b884501be 0x45402d88210f2a 0x20fa035c0750ee6) (w 0x37e1fc83fb1906 0xc2410d80f90631 0x50207cc11513be 0x682042c095010a)))))))) (q (q (q (q (q (q (w 0x1134027841d003e 0x184c34488f91522 0x4541e786a90d3e 0x1dcc02d879500ee) (w 0x1a8a00fc0cb00ea 0xc2c19288430b16 0x1f7204ac84500b6 0x16c287412380b6)) (q (w 0x65c1de84b28283 0x194c07c82d301ea 0x23e404282e30bee 0x184c30386511172) (w 0x37c26486a90d42 0x5140a084530caa 0x210c19f8755028e 0x1e5400f80950246))) (q (q (w 0x1dcc092805b1042 0x32c035884500ea 0x129c19f8754803f 0x7e0358845003e) (w 0x335408a805b0ddd 0xd0c1a08b910642 0x129c3aa80750ee6 0x7c69c406b908a)) (q (w 0x18da00fc45b1086 0x184c4ea80858286 0x16c1e7809d0d52 0x1d43b9811500d6) (w 0x335c184401f803e 0x1514283865100fe 0x12c034864c80d7 0x20fc41a82bf045e)))) (q (q (q (w 0x2c03b805b0b9e 0x15d44cb85c08097 0x1f3c178877280d3 0x1234491814302ee) (w 0x1ccc2ad884480eb 0x2a43b94095803e 0x50c3e7892b05e2 0xc42538754813b)) (q (w 0x5f40b988450ee6 0x50c3418213013a 0x254209848d00ea 0xc54025805b097a) (w 0x210c117838f021a 0x7c39980770712 0x1a8c135869e8063 0x8bc0188493079e))) (q (q (w 0x210c18a807700b6 0x7c399810d0712 0x1aac4224031906a 0xc4402804b80b6) (w 0xc400f8b288063 0x11a40254031897a 0x7c39983891086 0x34ac2ee86788097)) (q (w 0x1d608483150366 0xbac1e7801901ad 0x178434f812b060e 0xc5430686090bfa) (w 0x1d40ad806508d2 0x20c02d88210f2a 0x4241c488430062 0x1e400f87330ee6))))) (q (q (q (q (w 0x5b408f40318eaa 0xf3c33084930b16 0x2114290869f0dae 0xc40b58681037e) (w 0x11a402d804b100a 0x7c39983891086 0x26dc42240318eaa 0xe24421846900b6)) (q (w 0x7e00f87330062 0x20a018c2d70611 0x2494041404b84a2 0x136026808280cb) (w 0x20a03ac4ff0c91 0x177c4bc40778892 0x2561a8881080f3 0x153c086868d1971))) (q (q (w 0x32e1598674813b 0x35e106810b0c51 0xc14048815b0345 0xc24189820d0c4e) (w 0x151432882d7171a 0x3d6618870281bf 0x14ea018c1150061 0x3e60098357038a)) (q (w 0x4d2084c5cf106d 0x43c39f86710a16 0x1064503868f0bca 0xa32091c1fb0d32) (w 0x1b4a0a0c1e303c2 0x44100414599a6 0x59613984b6828f 0x35620b3c8e50a1d)))) (q (q (q (w 0x65e04a850708b6 0x2540cec45b1075 0xcc3e641a5822a 0x16a441640339006) (w 0x6ce0ae89928363 0x17aa100c08f1009 0x1e4a11ac9a107aa 0x287211dc7c719a6)) (q (w 0x1ab4082810b06f2 0x9c4087827509ba 0x1a642c581af04da 0x7ec3eb86130d1e) (w 0x1f243bf87d50a8a 0x129426441af8832 0xddc1ee423d87ce 0x42c2e5809707da))) (q (q (w 0xe742bd84dd0d5a 0x124c246848f0826 0x172c3da42518a36 0x1f5431a87c684d7) (w 0xa3631a8c2284fb 0xb0e27584ed135d 0x26c416e84630cb9 0x44c0db423d847a)) (q (w 0x216042855c8227 0x1c3c21c817116f9 0x5c625884d509a6 0x1f3c3e880db0fad) (w 0xa5c04141b78faa 0x1f142c58bf8858b 0x148437187d50fae 0x9142a1852285a7)))))) (q (q (q (q (q (w 0x1d4c3538730848b 0x20da16ec81105b7 0x20a175c45b1a8e 0x29cc25940a38146) (w 0x11441a742f18906 0x104c210844b086e 0x12c40a181a9091a 0x44e04b81128353)) (q (w 0x79c3ca8bd70f49 0xc2c64341e383c6 0x153c2f085f1171a 0x1c0c414869283cf) (w 0x30c40f387c30f8a 0x4545a384730106 0x79e11781fb0bca 0x35e10d81e101ad))) (q (q (w 0xc1431385ad0419 0xc40f0801d0436 0x15742f0804f02ae 0xb5c289854f0a0e) (w 0x22a412b404f822a 0x22c38188010e4a 0x1f543e181150a0e 0x158a027c1e7009e)) (q (w 0x8ba0f3c4d31a22 0x3482027c59d009e 0x20a10dc3bb0f26 0x55c06f42f984ca) (w 0x44c08a855d168e 0x1f1c3c481fb0bca 0x202027c04f1032 0x81c0f0829d01be)))) (q (q (q (w 0x25c0ab80830612 0x16b42f0807f0116 0xb5c2a785070aba 0x68411e87d68103) (w 0xa74103830905b2 0x25c0418703057a 0x178403f80910116 0x153c28385ad0d3e)) (q (w 0x1f543bf87c90a42 0x8bc02781150102 0x20622d8084809f 0x2e340ab80d70611) (w 0x1674027408585ae 0x2461398a44809f 0x202a04bcd031085 0x35e2bb880d0b16))) (q (q (w 0x13ca06fc2150ce1 0x30f40a3411388be 0xd2415b82bd0566 0x220426e844e828f) (w 0x18f42a786cd0512 0xa0c19541a18a8a 0x13741768576842b 0x1abc10a88810342)) (q (w 0xc41058209093a 0x1b3431e85e704c2 0x144c0d581570bc2 0xb5c15a854f0a8a) (w 0x6860278115034e 0xde454883b51a91 0x1a3c28b8a0b06ea 0x1d1c02ac05503f6))))) (q (q (q (q (w 0xad40fd889b1532 0x1dfc3e88c4f0f8e 0x4540d381a10f92 0x144c1858146842b) (w 0x8f608a81a705ae 0x334c3eb858b00f1 0x1dfc3e887c70faa 0x2a9a03cc04f047a)) (q (w 0xc8c18e8b8d0172 0x17840a3830b064a 0x4540d380790a9e 0x1e610a8083009e) (w 0x114410ac2570e49 0x8f63e181e71002 0x1c0c0e486eb0e89 0x50c0d08079047a))) (q (q (w 0x13c08a81a7056a 0xa0c0d787c48507 0x6860d087d50fa2 0x79c3f084710ac5) (w 0x6862ce81a0835f 0x18ec2288d4509ad 0x56c01880850042 0x16f444d85e10356)) (q (w 0x8608a81fb0a9e 0x79e26a896d0821 0x68403c8021009d 0x349c1a0874e8043) (w 0x7340e487250e8a 0x8f40d787d48507 0x19c4099423d8f86 0x114426986930926)))) (q (q (w 0xc2c11e87770f8a 0x1f0c1418703190e 0x1e40d080830042 0x1ec2010c04f022a) (w 0x1274120810b0d5e 0x302c029832b02ae 0x153c36682d70b7a 0x82c0f085450bce)) (w 0xc40a3808300f3 0x153c28985e10616 0x13c16b8115034e 0x343)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,581890458266250536891381235826),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(13,826974172967211623360617529367),(15,15704342625),(16,1080990916645117983),(19,815243352043864208),(24,1396179110363185183),(25,86446682586606868887756822),(26,3122240455364267479424979806590255961794068497),(27,16711491630),(30,8301953654364767748129),(33,1080984317696565360),(34,131956093378672),(35,30226503176133495952130062),(36,9187491980130221498512),(37,102815948431406),(38,1058448728111824942),(39,127006075519007),(40,1121528813467689154),(41,172627285393419),(42,279804675603051016157399343131),(43,8523238029752802369582),(44,12470525977662262501394),(45,128649974784033),(46,111611974221965),(47,1116995523670302840),(50,11610996782),(51,1085491219952844953),(52,72844274430684240670031904),(53,579412159893151998946272600086),(54,8080511661237051899962),(55,1080993118353195178),(56,1085491219214647472),(57,9777116656828877479946),(58,111230030891126848917733406),(59,1058448727105191982),(60,4243016880670447558687),(61,131952066846832),(64,8080218893168157122582),(65,1425454),(66,6287831721174406548283869634838534),(67,114852565094406978030247963),(71,309519165923802806174295015455),(72,8633913992795529765030),(73,1751926095852224527),(74,8486511128603584094230),(75,1117021360649748537),(76,596755109093454320271275319448),(78,1035947768780881945),(79,25840670990362),(81,79724190687278),(86,783713756672884880),(87,16174620825),(88,842266599142613106),(90,170432422789145),(92,1008901434487611423),(93,86446682442476294964969504),(96,68010194907110304973562008),(97,11142342353119804121105),(98,29319698112940385641955345),(99,8633913987295756763182),(100,45944568243219653464956961),(101,129208052736173),(102,3689614552960193445902),(103,120408268595339),(104,64080743203950997387051153),(107,111834788881261705860694066),(108,136904298537113),(109,563016481593237611),(110,12765709912188456771610),(111,72845824249963293366804507),(112,1085496718316134573),(117,14832787611),(118,11585348008042423607346),(119,85215305531423),(120,47189622319117936396342877935039029254),(121,15385107007469691052057),(122,86445058939791640270987286),(124,1058470170333364358),(126,132506856153263),(127,131956496031856),(128,343),(130,1824024376250146892),(132,1080990360916394016),(133,1823976541990764550),(135,12766687287315840360467),(137,299615343451878874705568563244),(139,8855450541172038983792),(142,101716369547403),(144,98968060395688),(145,36225235799600312179430746460159991814),(147,1058448728514551943),(150,94912114654336789968216123),(151,132506856521903),(152,13872514559911175585817),(153,63228093358106),(154,1558308699096301594),(156,111225787599529898594918445),(157,136899466502190),(159,563012079788113946),(160,166029410197518),(162,9150666047628291555360),(163,1008907483346092065),(176,183632468762698),(178,810744701695385768),(179,8265123215509063139360),(182,990912325082046578),(183,11585348008035242885159),(184,8634089656821772165235),(193,1013430325769355422),(194,981871590655615111),(195,61146921975065359687923792996582498352),(196,557135889348186451694786314273),(201,842274295992426526),(202,5503500310),(203,614087780984966374224193380374),(204,563012082338103325),(205,68010047157495888950247560),(206,136354877677657),(207,1013430325702025373),(208,8523404670632643223583),(209,17044175241230),(210,9150621011626044948511),(212,56829060904242351094661733644459302939),(214,9150566928848098361368),(215,1121520016971808913),(216,206724829847640),(217,2028466290540331967985382945153030),(218,1288114707726852110),(219,9150666053125850161210),(221,17780452909913790132056418558895472646),(222,990912325216346195),(226,94018043199622),(233,1805998431794724936),(238,188024609095705),(239,1824012830304206920),(241,15704399907),(243,1080987620392665232),(244,98967590600871),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(248,708172430461504676964849680406),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(252,8264852999530279600158),(253,428),(254,136354475245657),(256,38884340751521551012092130160068018207),(257,594281947880402496384498090006),(258,107214464712872),(262,1324083581899038726),(266,6862873409091485237306),(267,126455112851590),(269,106394327545096192712704032),(271,1085496717980950733),(272,15975673097581874339896),(275,1053970418393014441),(278,8560329705973257412745),(279,1892466),(280,8892384607350803603625),(281,8302030238648714027038),(282,104576695627672738332885007),(285,871584749322702903815969390624),(289,8892389116447653453993),(290,13356005718149585920045),(293,810744151738220686),(294,7158106903557298151558),(295,132504909979817),(296,2268343350421759632948175033725904431188121292667885862922),(297,15502893139),(299,66528171720729),(302,1058472368014614667),(304,25840872243214),(305,1053937981860438154),(306,128657894269024),(307,986382336437338246),(308,1058448727440711795),(309,62476251402708054973633861817473892424),(310,563016481593114715),(311,114859537981668596111482906),(312,563013732679770189),(314,1558295504352436235),(316,826974172745810157128567111694),(317,8892267489019131265169),(318,106394622720056504598609952),(319,16108069005),(321,6862976957242795089937),(323,1035907082354024490),(326,12987624852547017867296),(327,1117012564556800088),(329,172634802118715),(330,1035924131294593158),(331,792729753094307879),(337,69516592313606197901148166),(339,1058470171876868139),(340,10133897266),(343,74961665669069155716038686),(349,1085466478256726191),(352,132503030603822),(353,202317723639905),(354,792727002435403815),(358,116561924391106),(361,9150566947541004066874),(365,8892366595150376566808),(366,8892366578101369667608),(367,102816350888050),(368,12483715218),(369,1751918947952836614),(370,98968060182643),(371,716135566630313999),(372,1117024659453141020),(373,12987588818254051418144),(375,1058470167917576331),(376,940939010611021069652740235290),(377,1013430877135847578),(379,65289816381322892860866696),(380,128657893621806),(382,107212987293711),(385,1099002567986659442),(395,693282995252667918627511648273),(406,1035911486843396129),(408,129208120270962),(421,1008892088638775327),(422,70730425575205709320650908),(425,7158048349614041513999),(426,9150670530335185502353),(430,309519165997517732022256468002),(431,87418892410903),(434,12349218862),(436,1085491219483205826),(437,5906251798),(438,1121520016837673154),(439,1013429226861772953),(440,1085491220020101314),(441,1121515617918664857),(445,13423403142),(451,7158178972145177116786),(453,127243279833567804797796360),(455,15705333875),(456,63173790476715710720688274),(457,1049465171041722536),(459,1035924683063902376),(460,74962293200719305894133932),(461,25840603840534),(464,15235440754),(467,856725237389422676683484782622),(468,1058469622188712051),(470,119860459298954),(476,15235178610),(481,86871082655759),(482,70730462468694405824397426),(483,93469629595694),(484,7158147446950403104914),(485,63228026224662),(488,1819518574713471015),(489,711652312129167390),(492,309521583996843522005055995938),(493,8671005645373866885254),(496,123155905986590),(510,37783396483986938428407841),(512,8043483056852460986384),(513,132506252230801),(514,107212048482320),(519,8892393616199057277072),(527,12470512453668838203410),(528,120410819158130),(529,120410684416114),(530,91282533493061170858680334),(531,16174686254),(532,98967926202503),(539,1013426478418247825),(541,16174424121),(545,1117025212699107480),(555,309521584144435491191459741730),(563,12322934006825852723217),(565,1558308699163549722),(567,136901614207111),(571,16711549081),(572,1693419988130267192),(576,14161436786),(578,1657386792527724592),(586,92369514004496),(589,68726658130005),(590,15089702383366206349318),(593,102816216899731),(597,3689614552960193445905),(601,208915598770268),(602,752188008854315146),(603,810744701695393960),(604,66526963695648),(610,1585320401323098192),(611,1657386792527921200),(613,98967926202510),(614,208915598835804),(615,1053958323832209555),(616,995414277253963912),(620,12080996520),(622,23757406307),(623,23757471843),(624,16644882547),(625,9150684067525970772082),(626,2040035),(627,1657386792259289136),(632,1013430875457790097),(633,33853944816845430664527916),(634,1013416579323601041),(635,16645005533),(636,1049465718582927530),(643,17594266599438),(644,833260499332366352),(646,15436898419),(647,53332488683552),(649,3758506006),(650,8120582169),(651,5906153503),(652,5755947167478973341787),(654,797205861105491985),(655,940939013525403961419945697309),(656,413),(659,66528238829624),(661,113652309244507547402698824),(663,87421510418578),(668,761192459732680849),(672,1396198905330753592),(674,432),(677,277331515939561726010775109666),(678,98967590625448),(679,420),(680,416),(681,131957301805228),(683,424),(684,58830046847058),(686,17594266632214),(687,940939013525403965817992208413),(688,107213927809181),(689,1013431426891710658),(690,1013431425616593053),(694,1058456975187476648),(695,1080987620124197008),(696,116010557792371),(697,579403091805748244500957110303),(698,53332220182560),(702,8338914725095779025010),(703,842266599142604915),(704,842269347921617011),(705,16443482227),(706,72544220132991775053922418),(707,9003029042994028437618),(714,1657386792259026961),(715,53332488618016),(716,16645005524),(717,65893357062023359596052636),(719,3959832602),(720,1085496168090648672),(722,114861530230044503286054969),(723,1288055334031802390),(725,1396212649226100758),(726,25840670990358),(727,3959767066),(729,69519728669977427678724230),(730,8486340030308973477930),(733,12987624806370683658272),(734,7718002714),(735,106394622693016218626695200),(736,66527433523256),(737,8855139800491848597592),(738,986391132329042035),(740,986399381619040371),(742,3579082722150455705617),(743,62128917250080),(745,120407194837134),(746,30225322435874200030887942),(747,67706487500997274711064609),(748,1053963273782337650),(749,14351832620417824284678),(750,3689614555160626159655),(752,3449143),(753,3481969),(754,3514655),(755,3547451),(756,50583642456090),(757,563016480385097808),(758,8634058098082430205982),(759,132506923262127),(760,8043428966921446613014),(761,3514641),(762,579414578187675272741955616882),(764,3219733),(765,8634062599486658658419),(767,3514649),(768,70730462473201303583596658),(770,63225878364186),(775,1053962719663906930),(777,3547423),(780,63779392602162),(781,14647165183078376472610),(782,102816753590396),(783,16174743697),(784,1121498023853416620),(785,4126059831970073725397927895832702252485017634),(786,14942272559708702466054),(789,409845160357371918),(790,59380809293866),(791,102816149790873),(792,10604134430),(793,104580717454763507585368090),(794,1585333595798208544),(795,8080367511959618453526),(796,3481903),(798,3547439),(800,12987489696179685031968),(801,8264843990136297103392),(802,450392401484505114),(803,7464236255727811446930856802123810),(805,702640713217277984),(806,986399379404505203),(807,2147737626),(808,3547447),(812,9150666008039900545056),(813,66528238829593),(815,8265123216607433457694),(816,1693419988130209817),(817,711649014735487006),(819,127008626376800),(820,126453636219014),(821,9003069574291767058546),(822,1080944184179867760),(823,554651545608124637337055535137),(824,981886983817388059),(825,1116972981198831736),(827,58827831894042),(829,203424281813093),(831,1053928080953532491),(832,120407194837127),(833,1053922586415644778),(837,53332488683600),(838,3449175),(839,3514711),(842,3416411),(843,563008783400542234),(844,3514715),(845,98967590600828),(846,15705358563),(850,3514721),(851,1085491218274820249),(853,563003285842886688),(857,1058466873409265803),(859,100953940022974205121232910),(860,3416427),(861,3481963),(862,63225878478870),(863,1008893188419813409),(864,563003285842821152),(866,132505110978665),(867,1121528813467484317),(868,1035947768311275562),(869,8633913992795529773191),(870,3449203),(871,1585333595798110240),(872,1117015867520663641),(874,74961665939339014528516128),(877,1035947773545144347),(878,1414180314733232157),(880,15101198429),(882,495230725806284813912507547782),(883,614088989394430290376474165304),(884,1441849),(886,1288046537603203079),(888,563003285641076761),(889,8892344074954895663298),(890,563016481593106461),(891,353),(895,1040427732532715665),(896,30226244885682719197118474),(898,111834788881277649919819792),(901,1080932086800121888),(903,1013430325702008986),(910,126458870825049),(913,8302025745496863629471),(915,72543629724567234864349217),(919,810742502202212376),(923,63779392675890),(928,8265123215508995792923),(936,101716369547399),(944,8633918497494601515146),(945,1013430325702254749),(951,14832353310),(958,8264979098125117898785),(960,837749804301860922),(963,981864992377716826),(965,1008886590141939808),(966,1121520015293784209),(967,14765744323),(971,12987070844371908952093),(973,68727262290027),(974,10402816059),(976,8671005662415961538675),(977,54408008319310177917214753),(979,96217939001483),(980,123157852962846),(981,6862891436133170233377),(982,1121517817746890888),(983,120960977551443),(985,111229846284081118363385904),(987,1117016416606290072),(988,247615514018863101183751544838),(989,8670987639222433071242),(997,129205167054990),(1001,8855274910682847125562),(1008,1121520017038917777),(1016,1121528813467697346),(1017,1085491220019953817),(1018,2147737614),(1024,1013430325701976209),(1028,842269348257161331),(1031,1121520016233693378),(1035,1040427732599824519),(1041,1013424279059447961),(1043,3154378783),(1047,85219332284463),(1048,1117015867520909405),(1049,1053944579198673068),(1052,1053944579198673053),(1070,3449209),(1077,995394484165582994),(1080,1058448728514674830),(1086,6899870500373311791134),(1087,1504264402646474766),(1091,4237642543515028428393852329292712847341879330),(1092,1035947771532107803),(1094,102266997989527),(1098,5866722219609308495918),(1099,3481935),(1100,132506252411081),(1101,3514703),(1102,54408008319310170467590161),(1105,8855148803294063091727),(1106,80273610948732),(1108,1116994972370542650),(1118,102815008759955),(1119,986391133402873998),(1120,842260551895662682),(1121,96217938968721),(1122,1035924132234158225),(1125,1117024664621424808),(1131,8265123215508995563547),(1134,74962293200719305290121384),(1135,1035930179481075739),(1137,1558330689396105290),(1138,123159933321309),(1140,131957301846188),(1142,94018915745931),(1143,102266997932188),(1146,1053969871657287846),(1148,157232310509582),(1152,1116979576859156510),(1153,11142315338119445266446),(1155,9187564044322470224045),(1156,13651153631026661179442),(1159,1035924132972388494),(1160,12483633308),(1161,9150639005139001606187),(1162,990912328639144095),(1164,129207784136843),(1165,129207784038539),(1167,120407194738827),(1168,128657558593683),(1169,990912328639144083),(1170,11745468558),(1174,172631043563546),(1175,13355929156955450859567),(1176,1540357527001825362),(1180,986391134678106271),(1181,14698438810),(1183,1711436585461702748),(1184,13577366650333239574576),(1190,1058442130840871051),(1192,1914056233065988110),(1194,16108069073),(1195,68010194627865137105731722),(1196,1482928),(1201,87421510361227),(1202,15101264077),(1203,136354543018136),(1206,15101296841),(1207,14564253830),(1208,96218677125262),(1209,120410617782426),(1210,86447346399161059162128475),(1211,123709823754385),(1212,563016481593032760),(1216,247615514018863101733507317766),(1218,1053937981860438159),(1221,71032767710572707816292511),(1222,132506990739625),(1224,563016481593196636),(1230,114856217986605282539479147),(1231,711654513233231905),(1234,1585329197751697440),(1240,1585333595798052896),(1241,12349415569),(1245,11812544649),(1252,16174940329),(1258,157232310509594),(1260,1058469622188753101),(1261,12765561280205473407007),(1262,1058466323049701515),(1267,98416962257043),(1268,68727060914268),(1270,990912328639324365),(1277,87421443252359),(1278,8855148803289835233310),(1281,1080965077316993168),(1285,62128917282904),(1287,68727597850716),(1288,132502561013806),(1291,1540294300586934294),(1292,1540414696908734471),(1294,1540294300586934342),(1295,4612095886679368613917),(1297,12765561280206010277917),(1299,648596970684858415),(1300,1058448728716075162),(1301,96218408689806),(1302,1558304301117038618),(1303,131951059804241),(1308,986403780672577695),(1309,102816485294234),(1311,792729753027223687),(1314,8633913992795529773222),(1316,1085463728604979342),(1319,1630361895557619754),(1321,1058470171877130378),(1322,11812544665),(1323,11342651537),(1324,8597119583838369095820),(1326,1040428282691272873),(1327,10551947454772330766350),(1328,711654512695975969),(1331,873796744135131270),(1332,1008892086759727135),(1333,7158124910807975280774),(1334,8855274904080005603375),(1337,129204025663563),(1342,16108069068),(1344,986404327542382734),(1346,10201784459),(1348,172627285418026),(1352,188022394601503),(1356,1504264404458881038),(1357,131957167767722),(1363,837768498281513018),(1364,96217938968711),(1365,96217938993287),(1366,120407194804371),(1368,711653962940539014),(1374,7158151948349799022735),(1375,101716571013289),(1377,1053962723422060682),(1378,788217356300263559),(1379,70729023469513376347185294),(1380,119857237205085),(1381,8264857502583775559738),(1382,981886981669904411),(1387,8486335536606225973407),(1388,136351858360472),(1389,75264635254997320633229446),(1390,1504261105521393678),(1393,1008893188419747873),(1395,53199082445646305766228104),(1396,30226503171627150095958022),(1398,102816082550923),(1402,716157013348991110),(1403,8670987648018593210506),(1404,91819892392071),(1405,8855419042361449373723),(1407,123709689503900),(1408,16711549097),(1409,8855491084563197567006),(1410,15100256345),(1414,1053944579802652841),(1415,1085496168560730313),(1418,1121530463204868265),(1420,1116979579207753758),(1423,9150670554525783662760),(1424,136354475475033),(1425,131955691233424),(1432,92369581219870),(1433,132506252288153),(1434,8892141386029535010846),(1435,1121498023584841758),(1436,127004197142558),(1441,1008921775722152029),(1446,79173159493713),(1448,130305752514731),(1449,96768767614991),(1450,1504242962169978911),(1456,96217939026059),(1460,8782877617357913024864466516492302),(1461,54408008319310177916690463),(1463,1085494515534741673),(1466,124806650757288),(1469,1540357526599172178),(1471,123709555024025),(1473,5829873757559806713886),(1475,127005338452137),(1476,66195846802871445708161179),(1478,1396179110363332630),(1479,1022418831984132266),(1484,16712081577),(1486,67707889381477186628796509),(1487,1008905284121591904),(1488,47153494062834282639663137),(1489,702645114417979425),(1495,126455918198952),(1496,28455182449),(1500,1053962721878720659),(1502,12323479010009252757518),(1505,563012083009323025),(1506,792729753027199111),(1509,1058470171944280203),(1511,4612231018310374096936),(1513,87421711753363),(1514,96217939001489),(1516,87421711687819),(1524,2176904968926251892750),(1534,1504255606821888014),(1535,8265127719112046247969),(1539,132506252443793),(1541,1414189110826254383),(1542,12987070839973862924320),(1543,123709756670109),(1545,131956428898385),(1550,1035914786183061529),(1554,96768164479022),(1555,10604445719),(1560,1288047087694561297),(1569,1666395090623094843),(1570,132506856521904),(1575,837756396002205711),(1577,1080992568865587247),(1578,1035951070201970721),(1582,981883686357368922),(1586,1121483179171127326),(1587,16711491729),(1589,1085496165473321129),(1590,8043465042452072341537),(1596,132506856513705),(1597,1080950778497736734),(1598,131952670908528),(1603,12349464721),(1604,114856808354507320143347802),(1612,9150666048178987663504),(1614,8707921668563799457930),(1616,8043492068451037167649),(1618,86446239594516636052193327),(1629,126454038732889),(1630,1080993118353318063),(1632,1080990364070191151),(1633,86871083286543),(1635,837748699420680207),(1639,9150593965844059193433),(1640,1117024664016519257),(1641,1117015865373171770),(1644,86446682316374399376424982),(1645,9150242661980829392985),(1646,8855495607955443761286),(1649,842260551895662620),(1651,203417369329699),(1652,9150670557278186627245),(1655,96768768434215),(1657,96768433111086),(1659,87421376118918),(1660,1116994973981704344),(1662,129207784169611),(1664,12766200861174904094746),(1675,102266259726495),(1677,16711540905),(1678,5387097863744825712655),(1679,109412398870107955571154991),(1681,126455918166173),(1682,136904633983121),(1683,11745435801),(1684,124806315090073),(1687,7158178969948368552070),(1688,96768432914478),(1689,96768431890447),(1690,132502560030759),(1692,2039922),(1702,66526963794000),(1718,871556941150943524012352536608),(1719,8486511176441534857249),(1720,981868287690530839),(1726,9150666047623862616096),(1730,1080966171660525626),(1735,8633778867209890963487),(1736,7969934802677914607764),(1739,132506654998697),(1741,129205704024239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334c3eb86e912f1 0x1c0c165859d0faa 0x840d087c703a2 0x1e428941a1809e) (w 0x178401882d7022a 0xafc07640798a9e 0x1e411ec08301db 0x17842f38031040e)) (q (w 0xc616b854f0a8a 0x102c60742b58042 0x7340e387030e8a 0x7363e180670e4a) (w 0x15943eb83790245 0x11441c0889909a6 0x1f0c08a83cb032a 0x7343e284190f92))) (q (q (w 0x13c15a80210342 0x13e02d88128043 0x2b3413087ff0401 0x4540d5815f15f6) (w 0x7ec2f281150b4e 0x17840b7830880b7 0x48e2a285e70a9e 0x1fc14d823f065d)) (q (w 0x15142f381150346 0x86010822e82df 0x20f20d0c01f1025 0x20dc0f1881d011e) (w 0x23e01080830342 0x141c184801d0109 0x153c2f08281022a 0x20ea00ec2d702b6)))) (q (q (q (w 0x45404080211a72 0x23c132801d0103 0x17944ea80210db6 0x349c5d7401d83f6) (w 0x1d4c042c3410686 0x1cba0e6c1a718aa 0xc94191831d0172 0x73205cc1a7028e)) (q (w 0x7413281cd8396 0x269200ec021011e 0x56c0a182d704a2 0x20dc3c8881d02ae) (w 0x7ec44d85210d3e 0x20441e854f0d9a 0x8440880210db6 0x179c149401d803a))) (q (q (w 0x23e69c81a48103 0x193a0adc23f0b5d 0x209c041401d803a 0xaf424a8ae2834b) (w 0x4540d38123056e 0x20a0f1c2d703a2 0x2a620f1c1e300f2 0x20dc41d845b00aa)) (q (w 0x7202ac81d0f22 0x1520e6c021039a 0x840fd889b1a72 0x7600e81e30356) (w 0x7402ac1150735 0x8440881cd0106 0x56e0ad829a803b 0x4540358cef0611))))) (q (q (q (q (w 0xb5c15f854f0bc2 0x454618406b803a 0x34e40cb41cd8e22 0x1ae010806b022a) (w 0xc1a06fc0df1ae1 0x1fc52482070876 0x4542a785070bc2 0x1ae0d2801d00d6)) (q (w 0x8fc14d84b50531 0xb5c15f8bcb0656 0x1ac00e81a701be 0x14342a285e702be) (w 0x2d4c184406b8042 0x37e2a785e10a0e 0x1ac15f843b0441 0x7415f82d701be))) (q (q (w 0x193c010808f0a8a 0x1a621d806880d7 0x2042035c06b0349 0x72035c06b0042) (w 0x5941cb408f8062 0xafc0a38959161a 0x91206fc021034e 0x18fc35782b109be)) (q (w 0x82c2ed849d107a 0x98414489030412 0x18f412481150356 0x842a886b90a8a) (w 0x20c0fd85e50b4e 0x742aa81a101be 0x23c03581d1022a 0x25646b784b681bf)))) (q (q (q (w 0x5960d382bf0196 0x1ac434380590a55 0xde41ba85db093a 0x145c225815702be) (w 0x1a3c69c883b08b6 0x14840fd82610dae 0x59404181150aaa 0x7404780df0042)) (q (w 0x20c02a806b0356 0x7401080df02ca 0x76010881100d6 0x7402cc0210f99) (w 0x1ae36d855c803b 0x179400e88010399 0x2ea047c02103f6 0x17940a1808f0e1e))) (q (q (w 0x60c01081fb0aba 0x1aa047c1a7003a 0x23e08a808f0042 0x3e205dc5290605) (w 0x37e1ad8009001e 0xdb440783930b6d 0x138415b81e70b06 0xc2c0418123190e)) (q (w 0x16416b8b8d00f2 0x194408a801d0752 0x200a07cc0210a8a 0x3e43e685bd02be) (w 0xc43e640f98042 0x16d2018c02101f2 0x2afc11f85af0352 0x321c15e82f5096e)))))) (q (q (q (q (q (w 0x16400e81a71002 0x3e601081fb0d1e 0x349c18d889d0a11 0x12c41ca899f09a2) (w 0x135c26989650822 0x12c44cf4123834e 0x104c4ec81e706de 0x3e409184510896)) (q (w 0x45400e81a70196 0x23c0fd868f0062 0x6a446f40f98042 0x45400e81a70b4e) (w 0x840fd868f0bca 0x524387875282af 0x55c1e181a30286 0x16408a801d034e))) (q (q (w 0x3e404141578042 0x3e6018808f02ae 0x10842448b511319 0xda43798239157e) (w 0x110c1a48959096e 0x19c01082bf0196 0x1c3a0b2c01d00a2 0x267c0d181838286)) (q (w 0x59404184030786 0x740d380f900ce 0x3e6018808f022a 0x1fc0b2c6db0345) (w 0xbd425b8a3f052a 0x3e408a8c87057a 0x1c0a0cbc0210196 0x153403741a98506)))) (q (q (q (w 0x6ae69483411a4e 0x22c20a870d1301 0x68c37685e913b6 0x43c3c8837d0926) (w 0x328464c81e702be 0x179408a81a712ce 0x7360fd86990d1e 0x8fc4878027053d)) (q (w 0x1fc0ad84cb0b5e 0x7340d586710346 0x32c69c81970352 0xc40478115003a) (w 0xca013c02101f2 0xc60fd85e5022a 0xc2019c3c302c9 0x20a0b2c02101f2))) (q (q (w 0x2fa2013c165004e 0xa7411f815f00fe 0x2bc1158abf1942 0x6a41a48959096e) (w 0x840d382bf0196 0x9c20180f9022a 0x20a047c01d011e 0x9c201808f0066)) (q (w 0x8400e81a701f2 0x1b2a013c0df022a 0x1fc15e8295124a 0x45461885070e06) (w 0x9c01081fb0bca 0x4540c1855c8067 0x45466c408f803a 0x840fd85e5034e))))) (q (q (q (q (w 0x1802019c08f0066 0x194464382bd025a 0x27b40f3408f8bce 0x11445488413011e) (w 0x1a3c2a284d309aa 0xaf467c408f83f6 0x16ca07cc801035e 0xacc492803d0052)) (q (w 0x349c1b781230ae6 0x12c439380f9133e 0x1640478493095e 0x8400e81a70066) (w 0xf60d28033804e 0xf402c807902ad 0x24c2019c0330106 0x79c22883bf0f5e))) (q (q (w 0xf1201ec4d309aa 0x12c44b6837102e2 0x1e6013801d0066 0x1440d282bf19f1) (w 0x1e400e803300ce 0x267c0288354811f 0xcc0338079011e 0x1aa019c01d034e)) (q (w 0xcc0d384f5184e 0x3d2035c021003a 0xcc03581150be2 0x5ba035c1fb0bca) (w 0x20c3e682bd0db6 0xc601080330062 0x1e60d386db0405 0x7340af85bd1a71)))) (q (q (q (w 0x16403c80851942 0x69c03581150062 0x9c0108033003a 0x166338864e8063) (w 0xa5a035c0330062 0xc2c477830704e6 0x313a03ccc87057a 0x69c03c808300b6)) (q (w 0x68c03f85450ca2 0xc40138671022a 0x330a02dc06b0066 0x16c6c7808b0802) (w 0x19c403581150346 0xcc01381a70062 0xd241188ad88063 0x1a9c20582cb180e))) (q (q (w 0x17c4663405b8d8e 0x56c0d4406b8a0e 0x1e61e18083057e 0x1ac36d81a300fe) (w 0x840d3811500b6 0xc4019801d004e 0x9e01980590043 0x68c03f840300f1)) (q (w 0x740d38027022a 0xcc01086710062 0x9e03f85068043 0x1f6c3a484b10915) (w 0xd640a1815f0292 0x25c4383403186ae 0x7142d3808b0106 0x1fc00780090026))))))) (q (q (q (q (q (q (w 0xc408a81a30067 0x843e181fb0bca 0x124c2cb401d803a 0xc612386048043) (w 0x187c1638b751535 0xb5c60540598682 0xb5c1af830880d7 0x1f1411d87d680f3)) (q (w 0x3d622a8112811f 0x240c03f882f0381 0x19ca089c5450c7a 0x8fc1784123955a) (w 0x200c3e68889065e 0x55e00e87708293 0x1143368aab0e69 0x1acc6098020808b))) (q (q (w 0x1a043344021923e 0x1c740cc8aad0ea6 0x8441b883d0212 0x2cd2084c81102ae) (w 0x1cf438f83430682 0x1de448086f50cc2 0x56e3bd85210dae 0xd220afc17b05dd)) (q (w 0x59606582bf0c42 0x27ec25385cd0e21 0x5be41e871d0ea6 0x27ec1a4827b11dd) (w 0x15d432583e50596 0x18da0b7c68102de 0x6fc0b8c1070e3a 0x5bc3348aad02ee)))) (q (q (q (w 0x59404187bb073a 0x14340ab815f09c2 0x197a084c1091022 0x33f43d0416f98f6) (w 0x29451541839a2e 0x69668b8a52832f 0x200c41b8c0d1079 0x204408481fb0d4a)) (q (w 0x157c632873c834f 0x1a642f386e30dfa 0x1514290815b07ea 0x1da43bd865f03f6) (w 0xb4a0d4c01d0eca 0xafc0b28349025a 0x60c2a285e70ca2 0x69c40881a90a1a))) (q (q (w 0x31ec25c41098212 0x740c1c779025b 0x3a466d8636834f 0x70424681070052) (w 0x5142de8143037e 0x7ec352828d0926 0xe743d940218042 0x1fc05083df14da)) (q (w 0x1b60df81c300da 0x4242ce8021034d 0x1d340a8813e8043 0x337400b86810216) (w 0x145420e872d155a 0x136c26e815f0d5a 0x206c2c589090aee 0x206416b854f0d9a))))) (q (q (q (q (w 0x1dac3e38789102a 0x167428d801d0042 0x740ad40218212 0x26c42c5826a82a3) (w 0x1f5c3ea827d19a6 0x1b5c0fd86a50f92 0x116c091415f8a42 0x6f448441239642)) (q (w 0x69e33988a51ada 0x6a60df81070c6d 0x143c24981a702ee 0x1b340fd86a50246) (w 0x27ec67c41238a9e 0x69e34085bb0596 0x2c0bd83ab0c99 0xb5c0d3812282f7))) (q (q (w 0x15540fd815f0d4a 0x16740a8817b02a2 0x42a010c1090042 0x1e2c356801700a6) (w 0x10742bb8aad09ba 0x18642f386cd0e5a 0x1e242a2854f0a2a 0x5ec091c2d70b16)) (q (w 0x206c3b587c71032 0x146c00e859d0042 0x33f40d240218212 0x116c10d870a82a3) (w 0x1bdc0d2c28d1062 0x4242ce8021037b 0xb5c2c58736839b 0x1ff440d866703a3)))) (q (q (q (w 0x8408481cd0f8e 0xb5c62180d6839b 0x3b6076815081af 0x1e410380d709b6) (w 0x1b3416b815b02a3 0x153c16986510bce 0x734010801d0a8a 0x206c0e88818839b)) (q (w 0x16740e687c70ffa 0x20a010c1090042 0x1e742fd410980d6 0x61a0e6c0cf1242) (w 0x2e3418583490542 0x269421984590036 0x226c2e783f30586 0x151432881fb0d4a))) (q (q (w 0x20dc0c3c5210d86 0x13842d187910f9a 0x78e40880210342 0x15d425c818719a1) (w 0x81c0f081971826 0x194403580790106 0x6840a285450bce 0x1674010801d0306)) (q (w 0x994084414583c6 0x15142f381450f8e 0x20ca084c0210342 0x56c3b54145857e) (w 0x2b5c1a44183803a 0xafc0488187857e 0x1ac03c8083040e 0x19440d081830f9a)))))) (q (q (q (q (q (w 0x2cda048c5450bce 0xafc1a48c45120e 0x78c605808283c7 0x78e00e876505ae) (w 0xafc0c3895909b1 0x80e03587cc8403 0x2e640f182010106 0x6842a285e70122)) (q (w 0x16842aa815e8123 0xa620afc0910b3a 0x81c15f814504e6 0x57c03580790106) (w 0x6842a286510bce 0x84048859d0306 0x7409640218212 0x24469c87788123))) (q (q (w 0x24600e80210ed6 0xfd437e82cb00d1 0x116c3bc876b055e 0x1dac0488d390ef2) (w 0xbaa034c021003a 0x204441d81fb0d4a 0x8411780211a72 0x1acc0b686688123)) (q (w 0x18d43cb84930ea6 0x1a940d3883d1076 0x1a469c822f03f6 0x8bc40880210122) (w 0x116c35540698042 0x204441e883b1006 0x841178d3900d2 0x42669c81bc80d3)))) (q (q (q (w 0x333a096c01d0c61 0x47c31b80af0682 0xd0c0b581bf020e 0x5b60fa834482bf) (w 0xb2c48f834905ea 0x34e40d3815f0b76 0x4b449081fb0d4a 0x8403480910b42)) (q (w 0x1a6c3558c5c825b 0xd0c0578341199e 0x2dec23e880282bf 0xc9c0418d970cee) (w 0xf9428782f51072 0x190459082cb0c3e 0x1a94047815f0b7e 0x16840d081fb0d1e))) (q (q (w 0x1b4428f875a811f 0x179c37181fd08b6 0x148436a850f0d32 0x23c56481fb0a8a) (w 0x34e4047c5a10342 0x840348091025a 0xc2c00d8b8c8043 0x1b0c24282a10692)) (q (w 0x14842cb889b0ca2 0x1e0c2e781fb0a8a 0x6e1f987c30fc6 0x6a034c0df0041) (w 0x6843ef87fb0a7e 0x6e01087ef00d2 0x124c00d84890211 0x1fbc0fd86a5134a))))) (q (q (q (q (w 0x843ef835706b2 0x2b0c0b5834c8037 0x1d241a1856080d3 0x1f6c047851f1732) (w 0x1a642f386e300d2 0x1fec0fd85450a42 0x71400d853b0342 0xd5c1b087670f86)) (q (w 0xd641b1800f0026 0x74010835b0012 0xafc48883968037 0x8611f82490106) (w 0x20d2034c46104ad 0x23e2a285e700d6 0x200c4448a2d1069 0x23e04787cc8123))) (q (q (w 0x42623a804909a5 0x2b440181430265 0x57e4aa8532825b 0x33c0c1caab19b9) (w 0x60a0d3caad0106 0x115a0c1c0cf155a 0x43432d8485062e 0x32ec1fb837d0542)) (q (w 0x1c4464c8cf90e62 0x17fc0cf80f90306 0x20dc29086c303f6 0x20f40ab883b0f22) (w 0x115c26640f98036 0x8741c186450322 0x1214145887f017a 0x33041fb808d09ce)))) (q (q (q (w 0x7ec44d85f30e22 0x1b8c36185450c7a 0x20743c888370a42 0xa241eb86468323) (w 0x196c16885dd0b22 0xa8428a81dd016a 0x200467c87311976 0x1d4c07c80830322)) (q (w 0x1e4440e883b107a 0x194436187cd106e 0x1514290868f0c7a 0x6c0ab819f03f6) (w 0x1664170858681f3 0xd8c009893b0f1e 0x3e627080f906b6 0x1b920c8c5531939))) (q (q (w 0x65c08c801101f6 0x6ac10b8cdd15fe 0x9740658d271556 0x3dc2fc862681f7) (w 0x2ba41128a1f041a 0x17041ba8379082a 0x2dec16a812b0252 0xc5405a81dd1512)) (q (w 0x20f465d810d0a2a 0x1cc440e883b1006 0xeb43c88537047e 0x3ec3e689670aa6) (w 0x55c14080cb04ba 0x19440fd868f0bfe 0x6c07c85450bce 0x52624981488257)))))))) (q (q (q (q (q (q (q (w 0x7ec34c84f109ea 0x148437185450bce 0xef436e80728357 0x8741c180190076) (w 0x121412085dd048e 0x2fc145887f017a 0x2341fb82870b2a 0x20f40d587111982)) (q (w 0x49441b881d1006 0x18f40fd889b0be6 0x148436185450bce 0x3e409580830f9a) (w 0x58c06640198036 0x3dc2fb82e30126 0x82c1ba82a3143e 0x10542c985dd0252))) (q (q (w 0xc5405a81dd0836 0x2dec32d810d0a2a 0x200c41e8cbb0e62 0x643c8881d1076) (w 0x194409580830f9a 0x7ec2a285ff0d1e 0x29f429a401981f2 0x4c1ab8361038a)) (q (w 0xee1ad8009001e 0x2aac33440198032 0x20046298083019e 0x1ce00e8771155a) (w 0x2dea049c2bd0105 0x32ec17086e70826 0x1cc418a80db1242 0x20dc41d8835107a)))) (q (q (q (w 0x1dc40fd868f00e6 0x2d843ab4073803a 0x201c425866d0a3e 0x20a03dc07b0fa2) (w 0x147c68f8753010a 0x20dc4018835107a 0x179c0fd86990f9a 0x1ae429086e30a8a)) (q (w 0x6ea042c0730aa2 0x127c2928a1906ea 0xe8c29f81dd16f6 0x20f43988cbb13d2) (w 0x207441d8803106a 0x2143e68791106e 0x7ec347889b00e6 0x1fa4039c5510d72))) (q (q (w 0x134a00cc01b0032 0x12aa042c4750ede 0x2b4041810d0286 0xf341e08534817b) (w 0xa4c0af880f09aa 0x14342a285e70f9a 0xd205fc03b1a72 0xec42288435184e)) (q (w 0x79c269879b0e7a 0x2c04249830b1662 0xa84156893f0692 0x1d7c3b686fd1786) (w 0xe9a01ac71f0eea 0x1e343f081af0926 0x1dec3b98085006a 0x1a642ff801d0eca))))) (q (q (q (q (w 0x2fc29086e303f6 0x30625880c0806b 0x2f0c08682a10b55 0x20d441e87110e62) (w 0x42469c87cd106e 0x2fc2a28651035e 0x1b7440240f7806a 0x346c5d740f98eaa)) (q (w 0x1d4c04183410686 0x20d441e851f1a3e 0x3dc3e688371006 0x15142f381fb0d32) (w 0x154435c85210dc6 0x643f480f7817e 0x10fc4ab40198036 0x159405484d3049a))) (q (q (w 0xda411588ef053a 0x9740388349080e 0xafc0c382010196 0x177428a40718806) (w 0x33e415082870516 0x1f3403380c10e62 0x1c44046883b103a 0x20c2a2863d0806)) (q (w 0x1a9c0a4412980e2 0x50c066412b8fe6 0x4ac39880ad021a 0x1a642f386e30252) (w 0x7ec2a28521011a 0x1f3440e883d0e22 0x33620180710106 0x4a600c801b02ae)))) (q (q (q (w 0x25c18a80210e49 0xa140e18107060e 0xa1c212891300fe 0x20c67c83550542) (w 0x18f403380990182 0x860ab85450ca2 0x20c1008227025d 0x1c440a280bc8257)) (q (w 0x1d4c092805b0686 0x20f4401851f05b6 0x843e6881d106a 0x148434c85e70dc6) (w 0x4a40ab81fb0a8a 0x16e3f480190036 0x7405ec76f0fe1 0x124c024812c8253))) (q (q (w 0x1fc402884031a72 0x1f32024c12900e2 0x124c0fd86990122 0x12436387f100a2) (w 0x6402d87e90093 0x145438f40198036 0x79c2498a0e80a3 0x276428a871f1002)) (q (w 0x2ce416b86190826 0x1da202dc01d0eca 0x1dec480805b03a2 0x7459c87790eca) (w 0x1dec06d822e80b7 0x743b987790eea 0x24610a87d480e3 0x345c1f2811b00d9)))))) (q (q (q (q (q (w 0x60c4118cdd0106 0x242094c7d1155a 0xea409480919152 0x1b0c0fd889b02f6) (w 0x10417b41298a42 0x2c8c20886810236 0x20041b7882319ba 0x50c1794041955a)) (q (w 0x1cec507813f0926 0x4b616b85150e6a 0x12cc1be858f06b9 0xc342498563099a) (w 0x50c28982f30622 0x214439c813f021a 0x1e40f0812d1092 0x1944371812905ae))) (q (q (w 0x5ec02085450a42 0x285a020c22f0752 0x1ab4082897905fe 0x9b4138873709ba) (w 0x1f5c3ea87c50b16 0x4160fd868f0fa2 0x136c67e829314a5 0x1b3433d810501ae)) (q (w 0x146c2a2854f0bce 0x20a020c22f0082 0x84c041410584b6 0x4a61078082821b) (w 0x98a054c0a90105 0x964041412d8502 0x4fe15b8082825f 0x20a053c0a70105)))) (q (q (q (w 0xa0405940a5814a 0x51614880828167 0x20a0a4c2110105 0xacc041415f8572) (w 0x60e487808282c7 0x133a0ddc94d0105 0xa0450141e38502 0x83627c808283cf)) (q (w 0x20a107ca6b0105 0xf2404142118b02 0x85621480828427 0x20a10bca5d0105) (w 0x2b1c041421b9556 0x88655f8082843b 0x20a112caf70105 0x128c041422790e2))) (q (q (w 0x8ee26580828463 0x20a122cabd0105 0x2f14041424d9186 0x95e5c7808284a3) (w 0x261212ccb890105 0x1e9c041425b8502 0x98e5e5808284c3 0x1d82132cce90105)) (q (w 0xa042fa426b8502 0x9c65ea808284db 0x20a125c24b0105 0x349c041427b9452) (w 0xa0e2f7808284fb 0x2ee2142c3970105 0x2dbc04142898502 0xa465628082851b))))) (q (q (q (q (w 0x20a14bc87d0105 0x28fc04142998576 0xa7631780828537 0x20a070c0e10105) (w 0x2924041429f918a 0x600080828547 0x20a156cb610105 0x1f2c04142af997a)) (q (w 0x49e09380828563 0x20a02fc05f0105 0xa0405642b39b36 0xad66978082815b) (w 0x20a15bc6ff0105 0x205c041425d84ba 0xaee57680828573 0x20a15ec8090105))) (q (q (w 0x291404140fd81fa 0xb0e1ed8082857f 0x20a04cc0990105 0x2e1c0414295852a) (w 0xb66554808285a7 0x345a065c0cb0105 0x61c04142818502 0x65e0cb8082830f)) (q (w 0x20a022c0450105 0x2e404141cd839a 0x5960b280828173 0x20a0a3c1470105) (w 0x33c04142018402 0x3ee07d8082819f 0x19a203dc07b0105 0x20e48f8aad13f6)))) (q (q (q (w 0x29406f8af919b9 0x19a216dc29f032e 0x1a040df848d01d2 0x129c359875302d6) (w 0x20f422d8a0b0926 0x55c408883b106e 0x8ac1a0824a85c3 0x65c05283650316)) (q (w 0x9740658271053e 0x20f41f985ea853f 0x204441d88371006 0x97416d42e185c2) (w 0x1e1c2f588a485b7 0xbae6a688e517a6 0x6fc24880e904cd 0x103c0b586810a5a))) (q (q (w 0x8ac12788ef032e 0x9740c382010692 0x5b20c3c42704ca 0x6fc050817702d6) (w 0xb2c4ac891f0386 0x15a405d849082db 0x5ac11c84130b12 0xc9c5bd888d0cb6)) (q (w 0x5b44ac873119f2 0x1fa416580830692 0x2ee2a7868d1076 0xe741a183410ad9) (w 0x75c0578bfd0ea6 0x2ec388832d011a 0x61c27081fb1136 0x20ec22d82e102ae))))))) (q (q (q (q (q (q (w 0x1b1205dc01b1022 0xc2c2f585c107ca 0x5de22d82cb0692 0x5dc38883f50bd5) (w 0x20ec41e80bb1006 0x1cc205dc2e11022 0x3494041875303aa 0x2043be41779022)) (q (w 0x13940d3854500de 0x59416d8d3901be 0x55c00d80bb0196 0x6c0bb80ba80df) (w 0x193469c408182ae 0x2ff43a9839d02d6 0xcb404681d7155a 0x226c04088110e22))) (q (q (w 0x55c00d806f03f6 0xd04553406f8176 0xa9c19540818fa6 0x20416b85450bce) (w 0xa7c69c850d1022 0x9740658165006e 0x20603780bb02ae 0x137435686250b79)) (q (w 0x1f3403c8c430416 0x1944401841919ce 0x34e42a786cd0a8a 0x146c05d806f0102) (w 0x294698406f82ae 0x20c19340818126 0x2941b28959043a 0x86c33440bb8126)))) (q (q (q (w 0x248405d832d02cb 0x55c067806f05f2 0x86c5d040bb8036 0x73469c41779746) (w 0x1bc0ab80bb0f9a 0x87426c80808177 0x24c052836512b2 0x304c2f588028103)) (q (w 0xbe441d8081107a 0x55c037812b0176 0x62c1a1846e8103 0x70c0728a85023e) (w 0x4ec13880a506ca 0x1ee4a0807a81cb 0x47e23b821b0542 0x31b45d1893f18f9))) (q (q (w 0x39441e8c13023e 0x6840958081006e 0x148437186c305f2 0x154434a85450bce) (w 0x6c03781570176 0xfcc09c88868103 0x20ec4088837107a 0x1b8c36187cd011e)) (q (w 0x1e442a886b90a42 0x23e03781a10102 0x2ee2a285e70405 0xd241cc8c6b163d) (w 0x396037808f0596 0x348a08fccc1050d 0x75c05787530682 0x20440478711065a))))) (q (q (q (q (w 0x34e2047c01b01ca 0x684040808f0176 0x25e43bd406f80de 0xd0c35f408188b6) (w 0x2043bc8325166e 0x743b581470616 0x206037822f0036 0x65c4ac806503d1)) (q (w 0x23e15b8093014a 0x86c5e982ad0f01 0x2ee3e3877d0f56 0x6fc24680e90191) (w 0x13140b586810926 0x69c6098b211746 0x3260dd80df047a 0x37c1748bd319b9))) (q (q (w 0x3960dd821b047a 0x75c0728b210359 0xb5c064870503b2 0x1b342f385210d3e) (w 0x194403c82070a9e 0x23c05d822f0a8a 0x32600d806f0102 0x1d043a680dd1035)) (q (w 0x1e2c5568bd30ffa 0x206428a872d0436 0x1e410381bb0192 0x15142a886510d2a) (w 0x20404780bb05ae 0x1674037822f0036 0x5ac2fd40c980de 0x33c117892102ee)))) (q (q (q (w 0x1ec35b40e5811e 0x28bc03f80a90542 0xab41a180c7057e 0x81c0eb823d05d2) (w 0x1b0c16b80790e0a 0x179c32885210dc6 0x1a542a786cd0a8a 0x3940fd889b0aa2)) (q (w 0xbe4040808f0176 0x6c03780c90342 0x1bc2ce806f045e 0x169420b835c80f7) (w 0x88c28086e3061e 0x14844bc86190bc6 0x116c16b8bb107fa 0x2040ad87748103))) (q (q (w 0x6c3bc877b1202 0x2ce43b5875f0eca 0x1bc2ce801d00de 0x188c120832a8103) (w 0x19442f386cd061e 0xb5c2a2854f12f2 0x31e2ce806e8177 0x2ab4036811b0f01)) (q (w 0x5ec0488d850fa2 0x7ec44d85210d86 0x187c34087aa80db 0x25e4556830b0f02) (w 0x1f5404887d700da 0x1ec1408cd30f8e 0x204037822f02f6 0x1641a4406d8036)))))) (q (q (q (q (q (w 0x41c1a186bd0616 0x5ac34081bf144e 0xf442a040598ba6 0x9040858577037e) (w 0x14c26d8143029a 0x194454d859f0656 0x153c36685450bce 0xba410581e105ae)) (q (w 0x14e2a2865100f2 0x5b416581070b55 0x6fc0a1892c8193 0x2e8c5568ba10236) (w 0x194406f80530192 0x5ec02c85450bce 0x48c40d40538502 0x1ec03680531032))) (q (q (w 0x1bc117817b0a36 0x1cda029c01b0102 0x162c4bc8a1705fe 0x334c3ea87d70f8a) (w 0xc202cc54f0d1a 0x4440df810b0286 0xb2462e4031820e 0x1af418583490682)) (q (w 0x1b61178a9b0686 0x203403686f50e95 0x16f4312880b0ffa 0x136c26e86ad0062) (w 0x1e406b81e10416 0x153c32886cd00b2 0x146c03d82810a8a 0x204037822f00a6)))) (q (q (q (w 0x1eaa018c06f0b3a 0x31e430f8aa70682 0xc2c1a48277036e 0x1f1c3ea87d712f2) (w 0x15142f3806b19a6 0x1ec01881a100de 0x31c037822f0036 0xc659085c28037)) (q (w 0x14e26d80d70661 0x14202cc05b0035 0xb5c0e8876900ce 0x1dec0ab8b3900b2) (w 0x743b2801b0ef2 0x1674024803480a3 0x133201ac0510036 0xa2c22b8645031e))) (q (q (w 0x2342808503090a 0x3304388859507ee 0x1b8c3618083034e 0x1e442a2863d0a42) (w 0x14641b883d103a 0x1a1425984a903a5 0xdd4281841f06ba 0xb5416885c10862)) (q (w 0x145418a865b03ba 0x14465d873116f6 0x20ec41e88370ea6 0x1f340cf8791103a) (w 0x6400d847b09c2 0x7ec34785210dc6 0xc3c2894051806a 0x185c171861b0222))))) (q (q (q (q (w 0x175436e81db0c2a 0x91c120850306f2 0xa1c2ca808d10fe 0x20dc0d58cc10e22) (w 0x207441d883d1006 0x7409280fb0f22 0x14843618019097a 0x15142f381fb1136)) (q (w 0xd402887cd0036 0xf6405b848480b3 0x106c20a85c104f2 0x2a245bd831507ee) (w 0x20dc65d87310e22 0x207441d883d1006 0xeb42a98537047e 0x1b0c12e80cb053e))) (q (q (w 0x179c0fd868f1136 0x1e4400d89670a8a 0x64200cc0190a42 0x1d4c08f8bd90686) (w 0xde42ee8981143e 0x2d420d841506ea 0x1cc45bd851503ba 0x20ec41e88031976)) (q (w 0x1e4400c8281103a 0x1443e6805912ce 0x7ec2a2868f0ca2 0x6c06680350036) (w 0x1e740484019806a 0x100c0338099015a 0x6400d822f0082 0x283c3ea4051806a)))) (q (q (q (w 0x81c07640598fae 0x16416b807900a6 0x179c32887f30926 0x1042a786cd0a8a) (w 0xd400c801b045e 0x244117405380a2 0x14e029801900b3 0x14402982d702a1)) (q (w 0x153c32885e70d9a 0x64020822f0a8a 0x2fa00cc01b006a 0x642ce801b0092) (w 0x2f3c32d401981be 0x82416e854308c2 0x44c28f892f149e 0x20d4401883d0492))) (q (q (w 0x55c09587cd1076 0x1b8c25e80730042 0x179c0fd86990a42 0x642a886b90a8a) (w 0x25e2010c7e90036 0x8bc01ac991160a 0x1b0c37180418b4a 0x1f3c3e8853f0a42)) (q (w 0x6401087d70faa 0x147400a40518036 0x33cc1e388950d06 0x5606780450572) (w 0x24242c584450175 0x20fc422871310fe 0x1ac17388211086 0x4945568801002a))))))))) (q (q (q (q (q (q (q (q (w 0x1b342f381fb1136 0x78410382d70a9e 0x562a2865100f2 0xdec4b7838d09ad) (w 0xb4c15c88cb09fa 0x11e407983d8808b 0x25c5078035085e 0x5406082e90e66)) (q (w 0x78429086d70aa2 0x1b3416b8909107e 0x210c422858b0a9e 0x1e4103804500d6) (w 0x151432885e7071e 0x540e88804802b 0x1140358843108a 0xe3c1498079040e))) (q (q (w 0x1c42a285e70ca2 0x14400d80190042 0x1c0200ac021045e 0x1fc56e83e307d6) (w 0x50c0a9814f0382 0x1d141d1849b0d2e 0x226c03386a70f8a 0x1d943e4877f03f6)) (q (w 0x1c0c02c801b003a 0x543eb87cf0806 0xd601080190036 0x14141f880390715) (w 0x152c38084f301ea 0x120c20a83a5073e 0x55451184b304de 0x1d5438982d505a2)))) (q (q (q (w 0x210c402884501f2 0x34d201cc8210f2a 0x1944149807900d6 0x8bc022c5450bce) (w 0x124c3b7803900a3 0x19c35387f30806 0x1a6429086e30a9e 0x742a285e703f6)) (q (w 0x6400d80150aaa 0x176201cc0350042 0x134c1b8845112f2 0x1de43bd871f062a) (w 0x25e2029cb0f0ac6 0x11444218845012e 0x14c11784d3008a 0x54587801d0ac6))) (q (q (w 0xd401080190036 0xf4c3b440458072 0x74411740538ef2 0x1144218805108a) (w 0x14400c8021006a 0xd401c804500a6 0x56010801d002a 0x1fdc3f7853f0081)) (q (w 0x1d9c3f580510ff6 0x1b8c01080150f86 0x6400e85210d86 0x167407b40158036) (w 0x12200cc0150036 0x5400d80190b3a 0x642ce87e88033 0x13a42bb4015802a))))) (q (q (q (q (w 0x1d9c05e401989de 0x7605381c28037 0x863b3876f09e1 0x198a01ac3290029) (w 0xe600a857f036a 0x10600a850d055d 0x413d83ab0b09 0x4fc67982590252)) (q (w 0x41419e833b16ea 0x1060208015055e 0xa5a022c33f0029 0x66441e40498396) (w 0x1245304051906e 0x11417480510093 0x52028c01505f2 0x10402840498092))) (q (q (w 0x14e0e780b880a3 0x20dc41e81990ea5 0x10417c8053008a 0x14601a805107c2) (w 0xce410885711585 0x5202cc0151476 0x95400a405b8676 0x1b612f801480d7)) (q (w 0x52037c1050029 0x60400a4071870e 0x1e60bf801480e7 0x5203dc1730029) (w 0x5e400a408182fa 0x24619a80148107 0x5204bc1690029 0xce400a409982ea)))) (q (q (q (w 0x12e0258014814f 0x5205ac12f0029 0xb7c00a40b7867a 0x2ee19980148173) (w 0x5205ec3370029 0x230400a40bf917a 0x31e4c580148183 0x52064c1e30029)) (q (w 0x248c00a40cd917e 0x2c6058801481af 0x52072c57f0029 0xd456540ed8422) (w 0x3ce1128014806b 0x5207ac2270029 0x277400a40f78462 0x3ee3d4801481f3))) (q (q (w 0x52082c2590029 0x171400a410b8326 0x44e2e480148223 0x5208fcce30029) (w 0x9b400a412384d6 0x4a62cd8014824b 0x52095c27b0029 0x187400a412f922a)) (q (w 0x4ee14180148273 0x52026c04d0029 0x9a400a41478512 0x53e51c8014829b) (w 0x520a8c7230029 0x1d8c00a4153852e 0x55e335801482ab 0x520adc29d0029)))))) (q (q (q (q (q (w 0xac400a40018002 0x49e093801482d3 0x520b5ca3b0029 0xacc00a405f80be) (w 0x5ce49c801482db 0x520bac2b50029 0xaf400a41798576 0x15e02b801482f7)) (q (w 0x5207ec0fd0029 0x1dc00a417d8586 0x1de6138506802b 0x5d403884230af9) (w 0x6060af829a82ff 0x2520c3c07f0589 0xbe407d845b022a 0x61c18440959076))) (q (q (w 0x1944309811511f2 0x10469c8094830f 0x634024405180a2 0xbe402287530093) (w 0x4ec020c0510082 0x256213810480a3 0x106020805101f9 0x6f2028c04505d1)) (q (w 0x9f42a6418b8082 0x62c62a804b00b6 0x298433786be831b 0x62c0b58045016e) (w 0x3ca0c5c811031a 0x8d4401418d9232 0x1a6408a81a3107a 0x50c41d877103f6)))) (q (q (q (w 0x62e408818b0082 0x3b60c680ed01e5 0x106447c83d508fd 0x20f440186c1092e) (w 0x15140fd86130d32 0x62c0208d3902de 0x10402980fa8083 0x3b2020c8110316)) (q (w 0x4ec02040538a1a 0x3b407e804081db 0x405480148083 0x99c0b940ed84ba) (w 0x33400e84810152 0x18dc2498107091a 0x204307819d0a1e 0x1384020808101da))) (q (q (w 0x138407682f8803b 0x104040801d0082 0x7d402287a2803b 0x2a4122878b03e6) (w 0x9c40e081079242 0x204076801d019e 0x5a200ec4e10082 0x2640c681ef0152)) (q (w 0x1040b4c25d01da 0x5d20b7c01d09c2 0x3f40d2418b8232 0x740b785210d3e) (w 0x2e8a0b7c16f05f2 0x3f40228c1305d6 0x704130805f0152 0x7427080ed04e2))))) (q (q (q (q (w 0x5f20c7c04102de 0x1a5c0604127824e 0xc208fc143023e 0x47c10d802f0546) (w 0x50c0fd86991a02 0x2940e1809711ca 0x2940e18127009e 0x25c041809902ee)) (q (w 0x1040b7801d031e 0x279c072401d9022 0x20403780ed0256 0x24840ba402f8082) (w 0xbc020808100b2 0x332027c01d1a72 0x13c054829102e2 0x13e40880410102))) (q (q (w 0x10202ccadb0279 0x117404e40cd837e 0x1cc40c580a681db 0x3b40bd80cd14ce) (w 0x7469c8041009e 0x49e0768730819b 0x7406682911a72 0x11aa066c04f0082)) (q (w 0x25c0a180c1173a 0x49a09ec0990106 0x4f609e82d90236 0x13c06681fb0d32) (w 0x204400e8d390082 0x7040178106809f 0x10404080cf04e2 0x58c3d1402f809e)))) (q (q (q (w 0x11dc02d8037008a 0x4f44088271024e 0x34e440881fb0d32 0x74020804f005e) (w 0x92c10a8250803b 0x12b4210848c805f 0x3e41d082628083 0xac10a8cf2809f)) (q (w 0x540b5804f0002 0x2d40bf400180de 0xf1c114824a8057 0x1960b580651a62) (w 0xac066c481014d 0x3e627080010d3a 0x3e4248806300c9 0xac05880a703da))) (q (q (w 0x19627080010d3a 0x12c07cc05b005d 0x141c58c410780ca 0x404498815b184e) (w 0x104c083807f028a 0x403280031586 0xc56180cd09c2 0x196270800100ca)) (q (w 0x142066c05b0429 0x7ec2f289d50296 0x3f403288030ee2 0xd22080c06500a6) (w 0x392083c2850442 0x1bea07bc10701ee 0x52c03f808b052a 0x309c40185070aba))))))) (q (q (q (q (q (q (w 0x4fc52a8771008a 0x194025805b0a9a 0x3e403f807680cb 0x4fc52a877100ca) (w 0x196025805b0a9a 0x1dec3b48b030c59 0x61c2a240778ee6 0x2c410980a7059e)) (q (w 0x1943b880a702d6 0x50c4ea40658202 0x50c32787708163 0x2aa032c06501f3) (w 0x58c02d823b000e 0x13c0828093027e 0x13e03784e10002 0x246c079405380a6))) (q (q (w 0x13c00a812b0772 0x4fc1a4401580a6 0x32c02d825716ea 0x13c00a818d00de) (w 0x153413e899e802b 0x9f40c0899e809f 0x11402d802b0a9a 0x10dc068402b816e)) (q (w 0x29c090827d133e 0x10417984af0056 0xae05b804500b6 0x2ef4020c07f1849) (w 0xd243db822b07ca 0x7ec09f827d1136 0x2dc0158aff0252 0x1a7400e805b008a)))) (q (q (q (w 0x5d40c0854c8057 0xac03240538096 0x138a015c4e1002a 0x180407584f70122) (w 0x6240c183908123 0x68c257856300fe 0x1dc43478115007a 0x1e407e814303f6)) (q (w 0x2444cf80bd00b6 0x19400e801509c2 0x34c200ac02b00f6 0x58c698403d8126) (w 0x1144cf827d0252 0x1fc05e805b007a 0x1dc42f281150372 0x50c032801503f6))) (q (q (w 0xdc2a640158056 0x3dc00a804b00b6 0xae07c80151a72 0xe5420487ad133d) (w 0x55426b84d30ac6 0x158c4bb899e80cb 0x194238847506da 0x114094406582aa)) (q (w 0x19402d8037016e 0x5600e80150056 0x70449080a90cd1 0x2040008081019e) (w 0x52000c01509c2 0xae00084e102d2 0x1c405f8175014d 0x11457f80a91932))))) (q (q (q (q (w 0x7413881790382 0x19600084e1002a 0x196032802b01f9 0x5404c808302c9) (w 0x2b9c0128cf68123 0x29412680b70126 0x740488aff1932 0x19404180970002)) (q (w 0x601580fd002a 0x2eba00ac0b70021 0x402d8037016e 0x4cc33f81348003) (w 0xae29f86c8803b 0x23e40a4813f0081 0x12c02d80fb0a9a 0xbe40248050806f))) (q (q (w 0x36c3bd40418256 0x16c02740498ee6 0x9c027c04b008a 0x1dc029802f022a) (w 0x17ec025823f00b6 0x9e0958175016a 0x7ec2f280370001 0x17c2838048805f)) (q (w 0x29546128c2700fe 0x16c2a68149027e 0x4ac01780ff0096 0x1ce2017c001004e) (w 0x71c399873b01b6 0xba40a9809314aa 0x16c022804f0a9a 0x10408b804b0256)))) (q (q (q (w 0x9c00280b5005e 0x2ec0538001045e 0xbe2b1848c804f 0x39201bc22f0001) (w 0x4169816b002a 0x13ec6794027804e 0x4013822e8083 0x12603780fd004f)) (q (w 0x4ac0b580e10241 0x1240008027051a 0x13e02480a68097 0x5ac14c820d1889) (w 0x12c02780010092 0x193c3bc4027804e 0x12e05e80268093 0x9c039807919b9))) (q (q (w 0x12c0138105019a 0x57c558804c809f 0x13ec07a404d842e 0x2dc02d8b7480a7) (w 0x12c026804f031a 0x612026c001004e 0x9c027804d008a 0xe61a98038809b)) (q (w 0x28c327807511e9 0xe408683c7005a 0x7ec29085e50d86 0x1e403981050542) (w 0x12c01381430002 0x2c4013402d809a 0x1a6431981fb0bca 0x50c026802d03f6)))))) (q (q (q (q (q (w 0x2ac107402d804e 0xb404a80268073 0x1040c6404f8096 0x4013804b009e) (w 0xb0455880528083 0x9c027818d0082 0x2842020c02d0002 0x12c0168041021a)) (q (w 0x3f401640418002 0x24c01c402d8082 0xe603c8073020a 0x68c384807f0079) (w 0x18cc08a81c9003a 0x760fd86990286 0x7408280cd0071 0xb4025804505d2))) (q (q (w 0x3f200ec027009a 0x8bc00e80278276 0x76000859d0002 0x401b80b700ad) (w 0x30c3884001803a 0x18e414389fd106e 0x25d4405401d8aae 0x34c0b08ae6805b)) (q (w 0x7ec44d805d073a 0x9fc47480d2806f 0xfc28680370a62 0x1ac2a6806d058e) (w 0x740368cdd008a 0x20f201bc001047e 0x20dc41d883501b6 0x26ec5734037806e)))) (q (q (q (w 0xb1c002800b0166 0x8fc00e806b0022 0x2e0008037008a 0x20dc41a802b1079) (w 0x401b800b028e 0x319c00e400b847e 0x8fc000806b0a9a 0x224388400b8016)) (q (w 0x51c08985fa803b 0x14fc29286c9073a 0x1aec41b8835107a 0x411f800b0aae) (w 0xae2868a9a8017 0x26740d040378016 0x36c28c88048073 0xfe41d803d907a))) (q (q (w 0x228c4038a5f0e29 0x114174803f0eea 0xb201fc1fb0bca 0x39c29c8837007a) (w 0x29c090814701c6 0x179402280b701ca 0x51c01f402d83f6 0x401b802d01ca)) (q (w 0x24fc41e402d8016 0xdcc02c40378086 0xdc61381f0807b 0x124c2c1803d133e) (w 0x7ec2f280d712e6 0x1400085210dc6 0x1dc400e87f4800b 0x1d5a00ec0d9133e))))) (q (q (q (q (w 0xe464488a30c56 0x7407d8ae31686 0xc8c6338005194a 0x48406480e301ce) (w 0x11405b80e5014e 0x148437181fb0bca 0x4005802d0056 0x2e4138000800b)) (q (w 0x20ec00ec30b0261 0x2bc5cc83490e62 0x2dc41e8baf0592 0x1600285210dae) (w 0x140421783b703bd 0x121426389910d5a 0x15dc152854709ba 0x1b0c2c589090c46))) (q (q (w 0x1b3400c85e10a42 0x16c00240198a9e 0xae4a88556800b 0x1dc400080ef0009) (w 0xde63d86ce805b 0x201cc59d0059 0xbfc00c403d8b5a 0x29ca00cc979061e)) (q (w 0xf7c01fc485047e 0x31ec02281f88083 0xfdc02040438ed6 0x1dd437e89fd16d2) (w 0x42c00e871e8083 0x111c00c401d8042 0x7437e804110fe 0x1b5c2ce87790086)))) (q (q (q (w 0x7ec290889b0d86 0x1d7c3bd87750a8a 0xb428d80010fea 0x1fcc59982328033) (w 0x1a438f802181f6 0x643fa80390ef2 0x106000809b0033 0x1e5c021c01d0ed5)) (q (w 0xe43bc80450e7a 0x7ec29086a50dae 0x641e180410ef6 0x200438c40198002) (w 0x1bf44fe8bc28083 0xdc021404b8eea 0x1a9402580390ef2 0x429086d703f6))) (q (q (w 0x2c3bd80190ee6 0x10e03380fa8073 0x10642f680451705 0x1a438f80430ed2) (w 0xb401c859d0ef2 0x2e005877b0032 0x206400cc0870b4d 0x11453482e90396)) (q (w 0x7ec2f2859d022a 0x400585210dc6 0x1cec400871a805b 0x6402087388073) (w 0xba40e381c90072 0x1794371802d008a 0x2c08a81fb0a42 0x1c0200cc59d0002)))))))) (q (q (q (q (q (q (w 0xfa4023402d87d2 0x65413a84550e02 0x10641e5810f0136 0x203442588510f4a) (w 0x7ec34c868f0bca 0x52c043880a8073 0x19ec01c85a700a2 0x153c2f286e30d9a)) (q (w 0x45400c81fb0a42 0x662ce80010016 0x79a01cc0b70bad 0x256401c4041864a) (w 0x2b8c1a582cb14ae 0x19c201899e8087 0x11e00580450086 0x4a2021c0450085))) (q (q (w 0x2dc4cf80af00b6 0x11c0218403008a 0x10200cc0190016 0x40d7899f01b2) (w 0x50c02a80008083 0x2b8a002c019000a 0x8cc3f04019808a 0x214020899f15fe)) (q (w 0x2c00280fb0036 0xfc3b9400b808a 0x12c1fb802b07be 0x1b0c0fd889b0786) (w 0x27f437e87750a42 0x1dec29086d7003a 0x2c3bc800101f6 0x14010401b800a)))) (q (q (q (w 0x1a438f401b8036 0x1400587790036 0x2e0f580e4800b 0x7040df8029144d) (w 0xb940ff812c8037 0x70200ec12301ca 0x49c40840218142 0x534005402b8b3a)) (q (w 0x23b4005403f800a 0x1c6c5a680c48017 0x2c84147404183fa 0x51c08885fa8087) (w 0x12e03080e4808f 0x103452c822d01a5 0x12ec163836706f6 0x4bc063801100fa))) (q (q (w 0x3a4073805b12e6 0x2fc02280b7037e 0x106020881a809b 0xe740208a0f1af9) (w 0x289c5408b43029e 0x10c022814d009a 0x1401f80bf1642 0x29a020c59d0002)) (q (w 0x39c008814f0486 0x2dc0df805b01d2 0x2fc2ce80430082 0x2042020c005007e) (w 0x2d0c0088c670cb2 0x1140df80e900b6 0x1343218810809b 0x2c52026c005008a))))) (q (q (q (q (w 0x12ec21e84410a22 0x3a402d812f0022 0x11405b821f037e 0x143402684e10056) (w 0xfc05b80bf0082 0x2b641a4402b800a 0x2c07240418596 0x3245a1400b800a)) (q (w 0x1ff420c8559008a 0x13600081470342 0x10c026859d024d 0xac00580bf028e) (w 0x6a005c0050002 0x400580030042 0x294c00f4003800a 0x7d40f7869b023e))) (q (q (w 0xd40f581f303ee 0xc04080990106 0x165c3fe400b800a 0x1a00fcc130266) (w 0x2bc05b802b80b6 0x1caa00fc9fb003e 0x167409987fd01da 0x2c472801f0086)) (q (w 0xc0a18081012e 0x1bc439c4003800a 0x2ffc50788190eb6 0x4463380431642) (w 0x2fc074805b1686 0x2dc01f80450036 0x7040148001029a 0x2e0018005037e)))) (q (q (q (w 0x6c02d8c670029 0x6fc2978a850086 0x6e025801c802b 0x2c02380150232) (w 0x140df81c10002 0x1d2c0eb87088017 0x27ec39540158266 0x1ff43a5801503aa)) (q (w 0x25c47281330182 0xc00581430102 0x7ac0534003800a 0x46c01f801a8017) (w 0x560e080bf037e 0x6e39580691015 0x1b340a0867b04f2 0x15142a7889b0c7a))) (q (q (w 0x10dc017842b03f6 0x1f406983e50812 0x319c1a48967046e 0x53403f8001058e) (w 0x4407480d5008a 0xa401f80b700b6 0x1400181bf0382 0x760028001015a)) (q (w 0x44b18a670245 0x140df81c10052 0x1400080ad003a 0x7400a8000803b) (w 0x7ac5294015800a 0x20c00fc1ef003b 0x540408099005f 0x47c4524035800a)))))) (w 0xfe04c80830d06 0x2dc633854d14a5 0x16c00a80810106 0x10e2ce850d000a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589294),(1,15033974899),(2,13020414067),(3,98967590600839),(5,7158138426005172338822),(6,98967590600843),(8,98967590600851),(10,13020381299),(12,123155906691105),(13,1117012564556800090),(14,71032730812572161925005446),(15,8670951606024682946694),(16,87421510361223),(19,1974318),(21,11544100999),(22,279804675123404142844536045578),(23,71032435556561350665846918),(24,74962256262154478055858268),(25,10552415829133376012303),(26,129205636481139),(27,106394327274878016046759966),(28,8264952085324387024929),(29,16108052675),(30,106654775631894),(31,128653532029062),(32,1117025210014564497),(33,1121525512851824755),(34,157),(36,1116979577059803162),(45,181),(56,873796743262683250),(61,14698127515),(64,14698143899),(65,10671579275),(71,127004264505390),(73,11879456814),(75,10671595675),(76,10671579283),(78,1035947768780881945),(79,25840670990362),(86,716157013348974639),(87,16174620825),(91,173),(92,12013690994),(95,10671562899),(99,8670992152169519923359),(110,12765709912188456771610),(111,1925315),(114,93468824322163),(120,47189622319117936396342877935039029254),(126,16175153198),(132,1121520012944941200),(135,12766687287315840360467),(142,101716369547403),(143,716157561896673387),(146,70729318477786623937232943),(148,8043591158639566766236),(153,63228093358106),(154,1558308699096301594),(156,12416393340),(160,166029410197518),(167,120410617757855),(168,1013430877135847583),(171,1099007516392710258),(179,8265123215509063139360),(182,15772180526),(185,120408470012063),(205,68010047157495888950247560),(208,15705309290),(209,17044175241230),(212,8080390061294441136160),(214,9150566928848098361368),(216,206724829847640),(217,2028466290540331967985382945153030),(226,94018043199622),(245,873792345753075846),(253,428),(258,107214464712872),(279,1892466),(297,15502893139),(301,1053936882281472047),(316,826974172745810157128567111694),(340,10133897266),(358,116561924391106),(377,1013430877135847578),(382,107212987293711),(437,5906251798),(439,1013429226861772953),(460,74962293200719305894133932),(481,86871082655759),(485,63228026224662),(514,107212048482320),(555,309521584144435491191459741730),(563,12322934006825852723217),(576,14161436786),(578,1657386792527724592),(589,68726658130005),(635,16645005533),(646,15436898419),(656,413),(659,66528238829624),(663,87421510418578),(674,432),(679,420),(683,424),(684,58830046847058),(689,1013431426891710658),(695,1080987620124197008),(702,8338914725095779025010),(723,1288055334031802390),(733,12987624806370683658272),(753,3481969),(754,3514655),(777,3547423),(783,16174743697),(792,10604134430),(796,3481903),(798,3547439),(820,126453636219014),(822,1080944184179867760),(829,203424281813093),(837,53332488683600),(839,3514711),(844,3514715),(850,3514721),(853,563003285842886688),(870,3449203),(880,15101198429),(896,30226244885682719197118474),(936,101716369547399),(977,54408008319310177917214753),(987,1117016416606290072),(988,247615514018863101183751544838),(1024,1013430325701976209),(1041,1013424279059447961),(1070,3449209),(1077,995394484165582994),(1087,1504264402646474766),(1099,3481935),(1101,3514703),(1131,8265123215508995563547),(1134,74962293200719305290121384),(1137,1558330689396105290),(1138,123159933321309),(1148,157232310509582),(1184,13577366650333239574576),(1201,87421510361227),(1203,136354543018136),(1241,12349415569),(1252,16174940329),(1258,157232310509594),(1277,87421443252359),(1294,1540294300586934342),(1302,1558304301117038618),(1323,11342651537),(1346,10201784459),(1390,1504261105521393678),(1393,1008893188419747873),(1395,53199082445646305766228104),(1396,30226503171627150095958022),(1402,716157013348991110),(1407,123709689503900),(1424,136354475475033),(1450,1504242962169978911),(1461,54408008319310177916690463),(1471,123709555024025),(1484,16712081577),(1486,67707889381477186628796509),(1487,1008905284121591904),(1489,702645114417979425),(1495,126455918198952),(1539,132506252443793),(1545,131956428898385),(1550,1035914786183061529),(1555,10604445719),(1587,16711491729),(1612,9150666048178987663504),(1646,8855495607955443761286),(1651,203417369329699),(1678,5387097863744825712655),(1688,96768432914478),(1689,96768431890447),(1692,2039922),(1702,66526963794000),(1736,7969934802677914607764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x26404080830039 0x16742868005002a 0x1cac06e873a803b 0x15bc228809d0ea6) (w 0x11e0fd869915fe 0x12e5cc80b7000d 0x1674021801d008e 0x5404b80810286)) (q (w 0x76002800300b6 0x16c05b8c67000d 0x50c2ce80468087 0x7401f8043012e) (w 0x1400180150102 0x16c00e803f0096 0xba00ec005002a 0x1ee450e402f8102))) (q (q (w 0x124c26984510796 0x106409a813319ce 0x1a64366867b0036 0x10ac0fd854f0d1e) (w 0x5c00dc967059a 0xc57f8143006a 0x1400a80970102 0x50c00d4043803a)) (q (w 0x7404b800315fe 0x204021803f002e 0x1d4200dc005002a 0x11b40818137016e) (w 0x46c0e180230336 0x26404b8035003b 0x6c02d8005002a 0x7401f40238006)))) (q (q (q (w 0xc00d805b0046 0x1400a8099012e 0x8ba002cd390007 0x309c01e40158006) (w 0x760108af48037 0x5cc0e0827304b5 0x2e429740218102 0x8600080810042)) (q (w 0x6e00a801b0ee1 0x2b427b81570039 0xc000808102a2 0x6c04081a88047) (w 0x2c8400a881102ce 0x49201ac045000a 0x6fc0e08a850052 0x9e2014c0030002))) (q (q (w 0x740a080d5103a 0x704056880300fe 0xb1c015403d87ca 0x2840e1802515ce) (w 0x140228c99016e 0x20f425080f0804b 0x1c44398881d0ea6 0x200c15481e50057)) (q (w 0x10e00b85210c06 0x1fc0a0802b1005 0xd2418580430386 0x16c00382190592) (w 0x5c01280b70816 0x50c04180990cd2 0x180c31c8897007a 0x5400085210aae))))) (q (q (q (q (w 0x2bfc166842b0f6e 0x144b380450046 0xb241cc8348802f 0x9405b805b000e) (w 0x2bfc0418015007e 0x11400b80290102 0x6c01a8023800a 0x11460e87308037)) (q (w 0x9600d8003045e 0x2e407480c70af9 0xa6040852f037e 0x11440888e50061) (w 0x5400180250052 0x1a2c408402b800a 0x5402089c907ca 0x94022802911ca))) (q (q (w 0xac0028b210006 0xa45d188108053 0x5c00a801b008a 0xc0104017804a) (w 0x1d4a00bc017004a 0x2c8440881ad03aa 0x11400a80171a72 0x94011801b0006)) (q (w 0xfc4b18124802f 0x5c001800113f6 0x258c038800a8037 0x2fc4fd8003005e) (w 0x16c006400b802e 0x275401b876a8043 0x26cc00340238092 0x3372012c0170ea2)))) (q (q (q (w 0x9452b80110042 0x4600b80b700b6 0x2bc05b831b175d 0x5c00a80110c3e) (w 0x295c02d80388023 0x82014c07b002e 0x2dc012812514ae 0x8c0a1802180b6)) (q (w 0x40fd85e50d4a 0x440018017000a 0x5c01080008047 0x8c01480110006) (w 0x2dc16588dc8043 0x440028021015e 0x1dc2008c015002e 0x16ec354861311f2))) (q (q (w 0x16ec47c876a8043 0x7ec34f80450bca 0x400883c30a42 0x460088019000a) (w 0x295c02d80b70251 0x4400cc045002e 0x1dac46b809e8047 0x8bc01183c30042)) (q (w 0x11400180011a72 0x8c0228ae30022 0x7ac03881728023 0x6fc08d80bf0006) (w 0x53a010c0170102 0x18403181730902 0xc04081c10042 0x258c00f40238022)))))) (q (q (q (q (q (w 0x2fc4fd801b005e 0x353441d401b802e 0x304c00a8811000a 0x11401188e50036) (w 0x47c092401f8022 0x2c08e81390342 0xc00089fb0c3e 0x4400b801f016e)) (q (w 0x16ec02d8b9e8017 0x1402281fb0d4a 0x7c05780b70016 0x1e8c5cf4005802e) (w 0x2dc005800500b6 0x5c022801f015e 0x2e0018630800b 0x2dc1b78b7f16d5))) (q (q (w 0x68c0a182f3095e 0x1794005811511f2 0x11440083c303f6 0x5c002805b0002) (w 0x1d4a00cc0190023 0x200c0d1814b008a 0x45400080110786 0x2e00a80190016)) (q (w 0x474411836f1b21 0x12bc2b1886b016e 0x11402d81510042 0x5c002800b017e) (w 0x4400d800a8023 0x6e00a87110033 0x2ba4293830106d5 0x12141ef837508ae)))) (q (q (q (w 0x82410583f710fe 0x226c155828b107a 0x6c42ab85e303f6 0x11457f856f08a2) (w 0x44401854f10ba 0x50400a801b1076 0x6408485450c7a 0x1400080170016)) (q (w 0x2002c015106e 0x6002801b011a 0x2dc00680070cd1 0x16c00080af045e) (w 0x5c001800b017e 0x2001c0090003 0x3c000400586b2 0x260098000800f))) (q (q (w 0x2005c3570001 0x1f8c000400d8f06 0xc00481c4801f 0xec0004011800e) (w 0x68c2f280328027 0x12440a1811503f6 0x1400580010ece 0x126c0168b54802b)) (q (w 0x4c3f583a315ba 0x226c0ac815d0ff6 0x19b408a81fb0346 0x3c00687db0ece) (w 0xc00480070002 0x4e000801505fa 0x6cc2ac843306d5 0xfbc1f483790e02))))) (q (q (q (q (w 0x68c56e83e302ba 0x43c44d81150746 0x7ec34c868f0bca 0x1012006c00f001a) (w 0x1fc0458d310126 0x4c0b687eb001a 0x19b43b380150fb6 0x1c00880030002)) (q (w 0x37c000400d8012 0x295c05b8204801f 0x101401f801d00b6 0x1fac0fd889b08ce) (w 0x53c3ed866d001e 0xc0048001001a 0x4e003800b000a 0x34cc15089410ff5))) (q (q (w 0x23c20283f715ba 0x7ec2ab889b0bc6 0x1f6c00787eb0026 0x4336800d029e) (w 0x1400580030022 0x43f48009000e 0x169c0a180e4801b 0x17943f48115045e)) (q (w 0x44004876703f6 0x4600680270002 0x53c3ed86ab0ff5 0x43ef845b0022) (w 0x1562009c00b000a 0x1fdc00984c104a6 0x226c56e87e90b3a 0x440a787db03f6)))) (q (q (q (w 0x143ef800f0fd6 0x28b2009c00b0002 0x7040a18097173a 0x53c3ed801300fe) (w 0x1fac0fd86990022 0x240018007001e 0x4e00580050002 0x8bc20c86e10ab1)) (q (w 0x1f6c56e83e50fd2 0x7ec44d8011029e 0x4009800f0fd6 0x238a00ac00b000a) (w 0x347460381c10926 0x1a64009801500fe 0x53c3ed83a303f6 0x3400787eb0022))) (w 0x40048003000e 0x3c07e800b000a 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h27 h31 h39 h43 h51 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4126,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z912 82),Z2037,Z3439⟩,⟨Z303,Z1129,(R (R Z2299 u47 47) u61 61),Z3691⟩,⟨(R Z509 u66 66),(R u27 Z1349 27),Z2664,Z3900⟩,⟨Z664,(R u34 Z1801 34),(R u123 Z2953 123),Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),Z2096,Z3493⟩,⟨Z331,Z1182,Z2339,Z3759⟩,⟨(R (R Z563 u91 91) u107 107),(R u96 Z1437 96),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨(R u94 Z716 94),(R u39 Z1856 39),(R u123 (R (R Z3068 u91 91) u107 107) 123),Z4013⟩⟩,⟨⟨⟨Z176,Z4159,Z176,Z176⟩,Z1025,(R u98 Z2160 98),Z3559⟩,⟨Z383,Z1218,Z2450,Z3823⟩,⟨(R Z617 u80 80),(R u96 (R u94 Z1538 94) 96),Z2756,Z3942⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1936 98),(R (R Z3201 u30 30) u61 61),(R Z4033 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1070,(R u43 Z2233 43),Z3596⟩,⟨(R u65 Z437 65),(R Z1282 u91 91),Z2525,Z3868⟩,⟨Z637,(R u98 Z1731 98),Z2898,Z3962⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3333,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z922 27),Z2055,Z3460⟩,⟨Z308,(R (R Z1153 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨(R u27 Z518 27),(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2671 u51 51),Z3908⟩,⟨Z668,(R u34 Z1813 34),Z2965,Z3999⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R Z2114 u107 107),Z3505⟩,⟨Z343,Z1189,Z2349,Z3764⟩,⟨Z588,Z1447,Z2732,Z3927⟩,⟨Z725,Z1886,(R Z3092 u59 59),Z4018⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4163,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1038,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3574⟩,⟨Z398,(R u96 Z1226 96),(R Z2459 u47 47),Z3833⟩,⟨Z621,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2773,Z3948⟩,⟨Z779,(R u98 Z1943 98),(R u63 Z3267 63),Z4057⟩⟩,⟨⟨(R u65 Z239 65),Z1076,Z2242,Z3633⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨Z647,(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z3971⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2014 39),Z3341,(R Z4092 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4135 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R Z2060 u103 103),Z3465⟩,⟨(R u39 Z315 39),Z1158,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨(R u43 (R u27 Z528 27) 43),(R u27 Z1402 27),Z2691,(R Z3912 u51 51)⟩,⟨Z680,(R u98 Z1836 98),Z2977,(R Z4005 u51 51)⟩⟩,⟨⟨⟨Z139,(R Z4151 u126 126),Z139,Z139⟩,(R u82 Z1007 82),(R u34 Z2125 34),Z3524⟩,⟨(R Z351 u103 103),(R Z1208 u32 32),Z2359,Z3793⟩,⟨Z601,(R (R Z1473 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),(R Z3934 u51 51)⟩,⟨(R Z746 u47 47),Z1905,(R u123 Z3105 123),Z4025⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4167 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1051,Z2223,Z3579⟩,⟨(R Z404 u80 80),(R u27 Z1236 27),(R (R Z2483 u80 80) u111 111),Z3842⟩,⟨Z626,(R u34 (R u1 Z1668 1) 34),(R Z2804 u126 126),Z3954⟩,⟨Z786,(R u98 Z1950 98),Z3317,Z4061⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1103 82),Z2266,Z3641⟩,⟨Z460,(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨Z653,(R u98 (R Z1745 u66 66) 98),Z2912,(R Z3975 u51 51)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2018 39),Z3395,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4139,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R u43 Z2076 43),Z3473⟩,⟨(R u39 Z319 39),(R (R Z1177 u95 95) u119 119),Z2333,Z3739⟩,⟨Z539,(R Z1420 u32 32),Z2699,Z3916⟩,⟨(R u94 Z703 94),(R u98 Z1840 98),(R Z3017 u126 126),Z4009⟩⟩,⟨⟨⟨Z160,(R Z4155 u51 51),Z160,Z160⟩,(R u82 Z1011 82),(R u98 Z2145 98),Z3540⟩,⟨Z374,Z1214,(R Z2380 u126 126),Z3803⟩,⟨(R Z613 u80 80),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z3938⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1917 34),Z3194,Z4029⟩⟩,⟨⟨(R u65 Z221 65),Z1063,(R u43 Z2228 43),Z3589⟩,⟨(R u1 Z414 1),(R u27 Z1251 27),(R (R Z2487 u80 80) u128 128),Z3859⟩,⟨Z631,(R u98 (R u65 Z1694 65) 98),(R Z2881 u55 55),Z3958⟩,⟨Z795,(R u39 Z1971 39),Z3324,Z4083⟩⟩,⟨⟨Z288,(R u82 Z1115 82),(R Z2273 u107 107),Z3683⟩,⟨Z486,(R u94 (R u82 Z1331 82) 94),(R u123 Z2629 123),Z3895⟩,⟨Z658,(R u43 (R u39 Z1764 39) 43),(R (R Z2935 u59 59) u61 61),Z3979⟩,⟨(R u82 Z906 82),Z2025,Z3413,(R Z4101 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4127 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z914 82),Z2051,Z3451⟩,⟨(R u39 Z304 39),Z1130,(R (R Z2300 u47 47) u61 61),Z3699⟩,⟨(R Z510 u66 66),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2665,Z3902⟩,⟨Z665,(R u34 Z1802 34),(R u123 Z2954 123),Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4144,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z985 18),Z2109,Z3495⟩,⟨Z332,Z1185,Z2341,Z3760⟩,⟨(R (R Z564 u91 91) u107 107),(R u96 Z1438 96),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨(R u94 Z717 94),(R u39 Z1866 39),Z3071,Z4014⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,Z1026,(R u98 Z2161 98),Z3560⟩,⟨Z385,(R u96 Z1222 96),Z2453,Z3826⟩,⟨Z618,(R u96 (R u94 Z1540 94) 96),Z2762,Z3943⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1937 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4052⟩⟩,⟨⟨(R u65 Z233 65),Z1072,Z2235,Z3613⟩,⟨(R u65 Z440 65),(R Z1283 u91 91),Z2537,Z3873⟩,⟨Z638,(R u98 Z1732 98),Z2901,Z3963⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3335,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u27 Z934 27),Z2057,Z3462⟩,⟨(R u39 Z309 39),(R (R Z1154 u31 31) u55 55),(R Z2324 u111 111),Z3718⟩,⟨(R u43 Z519 43),Z1394,Z2678,Z3909⟩,⟨Z669,Z1824,Z2966,Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),Z2117,Z3515⟩,⟨(R Z348 u103 103),Z1192,Z2351,Z3765⟩,⟨Z590,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2733,Z3930⟩,⟨Z726,Z1898,(R Z3093 u59 59),Z4020⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4164 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3575⟩,⟨(R Z400 u80 80),(R u96 Z1228 96),(R Z2460 u47 47),Z3835⟩,⟨Z622,Z1659,Z2776,Z3951⟩,⟨Z781,(R u98 Z1944 98),(R u63 Z3269 63),Z4058⟩⟩,⟨⟨Z244,(R u18 Z1077 18),Z2261,Z3635⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z648,(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z3972⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2015 39),Z3353,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,Z2064,Z3467⟩,⟨(R u39 Z316 39),Z1161,Z2329,Z3733⟩,⟨(R u27 Z529 27),(R u27 Z1403 27),Z2692,Z3913⟩,⟨(R Z694 u30 30),(R u98 Z1837 98),Z2978,(R Z4006 u51 51)⟩⟩,⟨⟨⟨Z141,(R Z4152 u126 126),Z141,Z141⟩,(R u82 Z1008 82),(R u34 Z2128 34),Z3536⟩,⟨(R Z352 u103 103),(R u96 Z1210 96),Z2362,Z3794⟩,⟨Z607,(R u94 Z1478 94),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1906 34),(R u123 Z3106 123),Z4026⟩⟩,⟨⟨(R u1 Z211 1),Z1053,(R u43 Z2224 43),Z3581⟩,⟨(R Z405 u80 80),(R u27 Z1239 27),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3848⟩,⟨Z627,(R u34 (R u1 Z1669 1) 34),(R Z2805 u126 126),(R Z3955 u51 51)⟩,⟨Z788,(R u39 Z1959 39),Z3318,Z4062⟩⟩,⟨⟨(R Z272 u2 2),(R u94 (R u82 Z1107 82) 94),Z2267,Z3654⟩,⟨Z471,(R u94 (R u82 Z1319 82) 94),(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨Z654,Z1746,Z2922,Z3976⟩,⟨(R u82 Z901 82),(R u39 Z2019 39),Z3397,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4140 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u43 Z2077 43),Z3488⟩,⟨(R u39 Z320 39),(R (R Z1179 u95 95) u119 119),Z2335,Z3745⟩,⟨Z543,(R u96 Z1432 96),Z2700,(R Z3917 u126 126)⟩,⟨Z704,(R u98 Z1841 98),(R u127 (R u123 Z3045 123) 127),Z4010⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4156 u51 51),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1012 82),(R u98 Z2148 98),Z3542⟩,⟨Z375,Z1215,(R Z2381 u126 126),Z3806⟩,⟨(R Z614 u80 80),(R u96 (R u94 Z1527 94) 96),(R (R Z2752 u119 119) u125 125),(R Z3939 u126 126)⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 Z1922 34),(R Z3198 u61 61),Z4030⟩⟩,⟨⟨(R u65 Z225 65),Z1064,(R u43 Z2229 43),Z3591⟩,⟨(R u1 Z423 1),Z1260,Z2488,Z3860⟩,⟨Z632,(R u98 (R u65 Z1695 65) 98),(R Z2883 u55 55),Z3959⟩,⟨(R Z800 u32 32),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3325,Z4084⟩⟩,⟨⟨(R Z296 u66 66),(R u94 (R u82 Z1119 82) 94),Z2276,Z3684⟩,⟨Z488,(R u94 (R u82 Z1332 82) 94),(R u123 Z2635 123),Z3896⟩,⟨Z659,(R (R Z1794 u103 103) u107 107),(R (R Z2938 u59 59) u61 61),(R Z3980 u126 126)⟩,⟨(R u82 Z907 82),Z2026,Z3432,(R Z4102 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R Z916 u66 66) 82),Z2052,Z3456⟩,⟨Z305,Z1141,(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨(R Z511 u66 66),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2667,Z3904⟩,⟨Z666,(R u34 Z1810 34),Z2958,Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z986 18),(R Z2111 u107 107),Z3496⟩,⟨Z334,Z1186,Z2343,Z3762⟩,⟨Z565,(R u96 Z1439 96),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R Z719 u80 80),(R u39 Z1867 39),Z3086,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z185,(R Z4161 u126 126),Z185,Z185⟩,Z1032,(R u43 Z2172 43),Z3564⟩,⟨Z386,(R u96 Z1223 96),(R Z2456 u47 47),Z3829⟩,⟨Z619,(R (R u94 Z1551 94) u126 126),Z2767,Z3945⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1938 98),(R u63 Z3265 63),Z4055⟩⟩,⟨⟨(R u65 Z237 65),Z1074,Z2239,Z3620⟩,⟨(R u65 Z443 65),(R Z1285 u91 91),Z2538,Z3874⟩,⟨Z645,(R u98 Z1735 98),Z2904,Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3337,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4132 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z940 u51 51),(R Z2058 u103 103),Z3463⟩,⟨(R u39 Z310 39),(R (R Z1155 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨(R u43 (R u27 Z522 27) 43),(R u27 Z1397 27),Z2679,Z3910⟩,⟨Z671,(R u98 Z1826 98),Z2969,Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4149,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R u34 Z2119 34),Z3517⟩,⟨(R Z349 u103 103),Z1198,Z2356,Z3773⟩,⟨Z595,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2736,Z3931⟩,⟨Z729,(R Z1900 u103 103),(R Z3094 u59 59),Z4021⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1046,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3577⟩,⟨(R Z401 u80 80),Z1231,Z2472,Z3837⟩,⟨Z624,(R u34 (R u1 Z1663 1) 34),Z2782,Z3952⟩,⟨Z782,(R u98 Z1948 98),(R u63 Z3270 63),(R Z4059 u51 51)⟩⟩,⟨⟨Z249,(R u18 Z1082 18),Z2262,Z3637⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z651,(R u98 Z1740 98),(R (R Z2910 u119 119) u128 128),Z3973⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2016 39),Z3372,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4137,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z964 u91 91),(R u43 Z2065 43),Z3469⟩,⟨Z317,Z1167,Z2331,Z3735⟩,⟨(R u43 (R u27 Z531 27) 43),(R u27 Z1404 27),Z2696,Z3914⟩,⟨(R Z695 u30 30),(R u98 Z1838 98),Z2989,Z4007⟩⟩,⟨⟨⟨Z158,(R Z4153 u51 51),Z158,Z158⟩,(R u82 Z1009 82),(R u34 Z2134 34),Z3538⟩,⟨Z353,Z1212,Z2368,Z3799⟩,⟨Z611,(R u94 Z1479 94),(R Z2749 u119 119),Z3936⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1910 34),(R u123 Z3107 123),Z4027⟩⟩,⟨⟨(R u1 Z212 1),Z1058,(R u43 Z2226 43),Z3582⟩,⟨Z406,(R u27 Z1247 27),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3854⟩,⟨Z628,(R u98 (R u65 Z1689 65) 98),Z2859,Z3956⟩,⟨Z790,(R u39 Z1962 39),Z3319,Z4063⟩⟩,⟨⟨Z275,(R u82 Z1109 82),Z2268,Z3680⟩,⟨(R Z483 u2 2),(R u94 (R u82 Z1325 82) 94),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z656,(R u43 (R u39 Z1751 39) 43),(R (R Z2933 u59 59) u61 61),Z3977⟩,⟨(R u82 Z902 82),(R u39 Z2020 39),Z3399,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4141 u51 51),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R u43 Z2080 43),Z3489⟩,⟨Z328,(R (R Z1180 u95 95) u119 119),Z2336,Z3756⟩,⟨(R (R Z561 u91 91) u107 107),(R u96 Z1433 96),Z2706,Z3918⟩,⟨(R u94 Z705 94),Z1852,(R u127 (R u123 Z3049 123) 127),Z4011⟩⟩,⟨⟨⟨Z172,(R (R Z4157 u51 51) u126 126),Z172,Z172⟩,Z1021,(R u98 Z2154 98),Z3543⟩,⟨Z377,(R u96 Z1216 96),Z2435,Z3813⟩,⟨Z615,(R u96 (R u94 Z1528 94) 96),Z2753,Z3940⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 Z1924 34),(R (R Z3199 u30 30) u61 61),Z4031⟩⟩,⟨⟨(R u65 Z227 65),Z1065,(R u43 Z2230 43),Z3594⟩,⟨(R u1 Z424 1),Z1267,(R Z2511 u51 51),Z3861⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),(R Z2884 u55 55),(R Z3960 u126 126)⟩,⟨(R Z801 u32 32),(R (R u39 Z1980 39) u47 47),Z3327,Z4085⟩⟩,⟨⟨(R Z298 u66 66),(R u94 (R u82 Z1120 82) 94),Z2283,Z3686⟩,⟨Z497,(R u27 Z1343 27),(R Z2643 u119 119),Z3897⟩,⟨Z660,Z1799,(R u123 Z2941 123),Z3981⟩,⟨(R u82 Z909 82),Z2028,Z3434,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4129,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,Z2054,Z3458⟩,⟨Z306,(R (R Z1151 u31 31) u55 55),Z2309,Z3706⟩,⟨Z512,(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2670 u51 51),Z3905⟩,⟨Z667,(R u34 Z1812 34),(R Z2963 u125 125),Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,(R Z2112 u107 107),Z3500⟩,⟨Z340,Z1188,Z2345,Z3763⟩,⟨Z574,(R Z1444 u91 91),(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨Z724,Z1872,Z3087,(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z186,Z4162,Z186,Z186⟩,Z1037,(R u43 Z2179 43),Z3572⟩,⟨Z392,(R u96 Z1225 96),(R Z2458 u47 47),Z3830⟩,⟨Z620,(R u96 (R u94 Z1643 94) 96),Z2768,Z3947⟩,⟨Z778,(R u98 Z1942 98),(R u63 Z3266 63),Z4056⟩⟩,⟨⟨(R u65 Z238 65),Z1075,Z2240,Z3632⟩,⟨(R u65 Z446 65),Z1288,Z2539,Z3875⟩,⟨Z646,(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z3968⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2013 39),Z3339,(R Z4091 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,Z949,(R Z2059 u103 103),Z3464⟩,⟨Z314,Z1156,(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨(R u43 Z525 43),(R u27 Z1398 27),Z2680,Z3911⟩,⟨Z675,(R u98 Z1827 98),Z2971,Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R u34 Z2122 34),Z3521⟩,⟨(R Z350 u103 103),Z1201,Z2357,Z3774⟩,⟨Z599,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2745,Z3933⟩,⟨Z735,(R Z1901 u103 103),(R Z3096 u59 59),Z4024⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4166 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1048,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3578⟩,⟨(R Z403 u80 80),Z1235,(R (R Z2482 u111 111) u128 128),Z3840⟩,⟨Z625,(R u34 (R u1 Z1666 1) 34),Z2783,Z3953⟩,⟨Z784,(R u98 Z1949 98),(R u63 Z3272 63),Z4060⟩⟩,⟨⟨Z261,(R u18 Z1083 18),Z2265,Z3639⟩,⟨Z455,(R Z1311 u30 30),(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z652,(R u98 Z1742 98),(R Z2911 u128 128),Z3974⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2017 39),Z3375,Z4096⟩⟩⟩,⟨⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R Z967 u91 91),(R u43 Z2067 43),Z3471⟩,⟨(R u39 Z318 39),(R Z1176 u95 95),Z2332,Z3738⟩,⟨(R u43 (R u27 Z532 27) 43),Z1414,Z2697,Z3915⟩,⟨(R Z697 u30 30),(R u98 Z1839 98),(R Z3016 u126 126),Z4008⟩⟩,⟨⟨⟨Z159,(R Z4154 u51 51),Z159,Z159⟩,(R u82 Z1010 82),(R u34 Z2135 34),Z3539⟩,⟨Z361,(R u96 Z1213 96),Z2370,Z3800⟩,⟨(R Z612 u80 80),(R u94 Z1481 94),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1916 34),(R Z3123 u128 128),(R Z4028 u51 51)⟩⟩,⟨⟨(R u1 Z213 1),Z1059,(R u43 Z2227 43),Z3585⟩,⟨(R u1 Z411 1),(R u27 Z1248 27),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3858⟩,⟨Z630,(R u98 (R u65 Z1692 65) 98),(R Z2880 u55 55),Z3957⟩,⟨Z792,(R u39 Z1965 39),Z3323,(R Z4064 u126 126)⟩⟩,⟨⟨Z287,(R u94 (R u82 Z1113 82) 94),Z2269,Z3682⟩,⟨(R Z484 u2 2),(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨Z657,(R u39 Z1753 39),(R (R Z2934 u59 59) u61 61),Z3978⟩,⟨(R u82 Z903 82),(R u39 Z2021 39),Z3412,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4142 u51 51),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),Z2089,Z3491⟩,⟨Z329,(R (R Z1181 u95 95) u119 119),Z2337,Z3758⟩,⟨(R (R Z562 u91 91) u107 107),Z1436,Z2710,Z3919⟩,⟨Z715,(R u39 Z1854 39),(R u127 (R u123 Z3055 123) 127),Z4012⟩⟩,⟨⟨⟨Z173,Z4158,Z173,Z173⟩,Z1023,(R u98 Z2158 98),Z3545⟩,⟨Z378,(R u96 Z1217 96),Z2448,Z3816⟩,⟨(R Z616 u80 80),(R u96 (R u94 Z1529 94) 96),Z2755,Z3941⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1932 98),(R (R Z3200 u30 30) u61 61),Z4032⟩⟩,⟨⟨(R u65 Z231 65),Z1069,(R u43 Z2231 43),Z3595⟩,⟨(R u65 Z434 65),Z1280,(R Z2512 u51 51),Z3866⟩,⟨Z634,(R u98 Z1730 98),Z2897,Z3961⟩,⟨(R Z802 u32 32),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3328,Z4086⟩⟩,⟨⟨Z300,(R u82 Z1121 82),(R (R Z2297 u47 47) u61 61),Z3688⟩,⟨Z498,(R u27 Z1344 27),Z2647,Z3899⟩,⟨Z663,(R u34 Z1800 34),(R u123 Z2952 123),Z3985⟩,⟨(R u82 Z910 82),Z2031,Z3437,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
