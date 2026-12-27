import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2539076 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094124061) (lf 62129722499121) (lf 119858445107246)) (node (lf 10404224881745549475850) (lf 15906611405) (lf 3449251) (lf 15704342629)) (node (lf 95668787273890) (lf 12765570287405265141786) (lf 3514795) (lf 95668787273890)) (node (lf 132503030849709) (lf 1612345298024710182) (lf 126453501706256) (lf 132503030849709))) (node (node (lf 13624369291) (lf 614467) (lf 1666395641519816754) (lf 15435874358)) (node (lf 121508719763613) (lf 53331750412365) (lf 3326245) (lf 136355548954736)) (node (lf 90067113590792198824411146) (lf 6510321693) (lf 3506539) (lf 90067113590792198824411146)) (node (lf 133603213615283) (lf 136905372803303) (lf 1875992) (lf 133603213615283))) (node (node (lf 11745239183) (lf 7047094345) (lf 1103514964915290292) (lf 13825065027)) (node (lf 53328528744465) (lf 123709085573265) (lf 3522871) (lf 53328528744465)) (node (lf 11879686315) (lf 1843297) (lf 3408249) (lf 11879686315)) (node (lf 170427993702438) (lf 138004616011947) (lf 128653330300956) (lf 170427993702438))) (node (node (lf 7674638256168252850316) (lf 1053962173398221003) (lf 7852630109) (lf 136353267253326)) (node (lf 10773348927599370633250) (lf 1745045) (lf 3342661) (lf 10773348927599370633250)) (node (lf 1071953480082866342) (lf 1053968771944571042) (lf 3408255) (lf 1071953480082866342)) (node (lf 33539064422427) (lf 132507057627309) (lf 1876003) (lf 33539064422427)))) (node (node (node (lf 40133852274697) (lf 103916399665309) (lf 1657386792527724592) (lf 126455514972206)) (node (lf 14698127515) (lf 44535523139655) (lf 3383707) (lf 16241279077)) (node (lf 7046832169) (lf 137453719216282) (lf 3342691) (lf 7046832169)) (node (lf 797232803100295312) (lf 130857454854310) (lf 136349106503696) (lf 797232803100295312))) (node (node (lf 86321394720907) (lf 11953940565911115726914) (lf 1126034063570518194) (lf 16643981366)) (node (lf 8117414157133615890572) (lf 44535523123217) (lf 3359023) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 121510733455517) (lf 3408241) (lf 102816082649227)) (node (lf 4094074931) (lf 136905372803241) (lf 16241279000) (lf 4094074931))) (node (node (lf 13892706443) (lf 1646729) (lf 1693419988130267192) (lf 15435874371)) (node (lf 15100813469) (lf 132506252353737) (lf 3522875) (lf 15100813469)) (node (lf 15906250925) (lf 1585320401457250336) (lf 3506553) (lf 15906250925)) (node (lf 3825655849) (lf 9224444023324234498218) (lf 11677319203) (lf 3825655849))) (node (node (lf 15944596496403) (lf 1679437) (lf 208914994790460) (lf 128657491050586)) (node (lf 1417385) (lf 2040021) (lf 3162451) (lf 1417385)) (node (lf 1450033) (lf 827491) (lf 3539327) (lf 1450033)) (node (lf 1414163272302936090) (lf 16175194343) (lf 15704342563) (lf 1414163272302936090)))) (node (node (node (lf 1812062219) (lf 4094107697) (lf 1085498367919587504) (lf 136351119769646)) (node (lf 12550627467) (lf 12322848423588720590862) (lf 3522841) (lf 128658296356966)) (node (lf 11879653513) (lf 53332555817045) (lf 3506535) (lf 11879653513)) (node (lf 1466419) (lf 62129454243913) (lf 11677319192) (lf 1466419))) (node (node (lf 918828892453732493) (lf 1745101) (lf 2007157) (lf 123157785346106)) (node (lf 10738679950) (lf 62128917192777) (lf 3506479) (lf 10738679950)) (node (lf 6862972516324592599178) (lf 1008927827197329612) (lf 3506545) (lf 6862972516324592599178)) (node (lf 12685058227) (lf 9150666052578913616040) (lf 10469425180) (lf 12685058227))) (node (node (lf 26939175854089) (lf 129206509478091) (lf 136905574121656) (lf 16643981379)) (node (lf 319523) (lf 63228026200147) (lf 3473729) (lf 319523)) (node (lf 25841409253391) (lf 123709890896033) (lf 3375485) (lf 25841409253391)) (node (lf 66524279136281) (lf 9224444022773874507946) (lf 12482723875) (lf 66524279136281))) (node (node (lf 1261038684137005064) (lf 7315628109) (lf 2056431) (lf 15033213024)) (node (lf 1876141) (lf 16711950549) (lf 3391835) (lf 1876141)) (node (lf 3288719377) (lf 1876195) (lf 95667175669776) (lf 3288719377)) (node (lf 1126003273486450842) (lf 16040943823) (lf 16241279011) (lf 1126003273486450842)))) (node (node (node (lf 10403045515) (lf 175925887369248) (lf 1990771) (lf 14630469686)) (node (lf 1286173) (lf 1071971074416656526) (lf 3178789) (lf 131957099724906)) (node (lf 58827026571307) (lf 6241869909) (lf 3359083) (lf 58827026571307)) (node (lf 32439284424723) (lf 66528037642281) (lf 13825064984) (lf 32439284424723))) (node (node (lf 43433863553039) (lf 56630151028807) (lf 8121131093) (lf 128655343566906)) (node (lf 53328528777241) (lf 132505178595533) (lf 3408183) (lf 53328528777241)) (node (lf 4094009387) (lf 1008927826794610844) (lf 3309941) (lf 4094009387)) (node (lf 31339772796967) (lf 1630362445917470794) (lf 119857237147676) (lf 31339772796967))) (node (node (lf 114910844559503) (lf 129207314800843) (lf 16846250203) (lf 126457662455886)) (node (lf 1368227) (lf 7852433491) (lf 3178821) (lf 1368227)) (node (lf 1360112928808026126) (lf 63229100089443) (lf 3506557) (lf 1360112928808026126)) (node (lf 8120639529) (lf 7584194637) (lf 14630469667) (lf 8120639529))) (node (node (lf 50029725442059) (lf 13758980237) (lf 3227907) (lf 131956428636256)) (node (lf 56628540153895) (lf 51133398278219) (lf 3375457) (lf 56628540153895)) (node (lf 7583703085) (lf 1892455) (lf 113259361976336) (lf 7583703085)) (node (lf 4094124077) (lf 16040714415) (lf 11677384750) (lf 4094124077))))) (node (node (node (node (lf 1335435) (lf 499765) (lf 62129454063665) (lf 123156980039726)) (node (lf 10404368996933625331722) (lf 14832738445) (lf 3482023) (lf 15705350250)) (node (lf 126455112851618) (lf 138003407790235) (lf 3539297) (lf 126455112851618)) (node (lf 132503030849681) (lf 130857454854370) (lf 128652524994576) (lf 132503030849681))) (node (node (lf 13624500363) (lf 680003) (lf 1666395090623021106) (lf 15704342582)) (node (lf 6936696433977169445004) (lf 62127843434573) (lf 3162411) (lf 136355683172466)) (node (lf 90068884478223274941366282) (lf 123709890978005) (lf 3539307) (lf 90068884478223274941366282)) (node (lf 102266662445218) (lf 132506789404841) (lf 15435874328) (lf 102266662445218))) (node (node (lf 13892722831) (lf 1712329) (lf 1117027413064843444) (lf 14630469699)) (node (lf 6509830169) (lf 132505178595473) (lf 3359035) (lf 6509830169)) (node (lf 12684992683) (lf 1585320401457348688) (lf 3424633) (lf 12684992683)) (node (lf 1515577) (lf 131407411962059) (lf 131951865233436) (lf 1515577))) (node (node (lf 3422773267) (lf 981897982156300426) (lf 7852499005) (lf 123159932829786)) (node (lf 1384611) (lf 16443482325) (lf 3359055) (lf 1384611)) (node (lf 1071953480082866318) (lf 1089997568963535010) (lf 3441023) (lf 1071953480082866318)) (node (lf 32439015923739) (lf 1067481769849749676) (lf 1335397) (lf 32439015923739)))) (node (node (node (lf 13422952585) (lf 103916399599773) (lf 1657386792259289136) (lf 128654538260526)) (node (lf 102814874558603) (lf 43435743043599) (lf 3375385) (lf 16242221170)) (node (lf 7046897705) (lf 1126020867820175514) (lf 3359079) (lf 7046897705)) (node (lf 1080961229026328720) (lf 130857387704486) (lf 10469212184) (lf 1080961229026328720))) (node (node (lf 112710479093899) (lf 1679561) (lf 137455330025650) (lf 12482797626)) (node (lf 1319067) (lf 62128917192783) (lf 3408175) (lf 1319067)) (node (lf 129205167055019) (lf 121510733389981) (lf 3441009) (lf 129205167055019)) (node (lf 4094107701) (lf 132506789159081) (lf 16643981336) (lf 4094107701))) (node (node (lf 113811198697611) (lf 1663051) (lf 206716307144760) (lf 15704342595)) (node (lf 15100813457) (lf 123709085524113) (lf 3375425) (lf 15100813457)) (node (lf 15906349229) (lf 1585320401323032608) (lf 3539321) (lf 15906349229)) (node (lf 3825655833) (lf 8781713157805590528170) (lf 11678277678) (lf 3825655833))) (node (node (lf 46731190542357) (lf 6241755211) (lf 208914994659388) (lf 131956025983066)) (node (lf 1482921) (lf 1843401) (lf 3277139) (lf 1482921)) (node (lf 3288719405) (lf 860261) (lf 9663873040) (lf 3288719405)) (node (lf 1414162721943142426) (lf 16175194319) (lf 15704809578) (lf 1414162721943142426)))) (node (node (node (lf 2885804043) (lf 4094042145) (lf 1085498367919390896) (lf 12482723894)) (node (lf 14698111115) (lf 12322848423038629232654) (lf 3162395) (lf 131956831289446)) (node (lf 15637815465) (lf 53332555817037) (lf 3211625) (lf 15637815465)) (node (lf 32439284441139) (lf 66527500755017) (lf 442392) (lf 32439284441139))) (node (node (lf 1171471) (lf 1876173) (lf 8121131123) (lf 12483076154)) (node (lf 1318945) (lf 53331750363153) (lf 3522863) (lf 1318945)) (node (lf 8633859947400709554314) (lf 1008927827197329564) (lf 3359091) (lf 8633859947400709554314)) (node (lf 16443154611) (lf 1925227) (lf 102265050841116) (lf 16443154611))) (node (node (lf 44532435656719) (lf 113813212455051) (lf 16846315755) (lf 119860592590926)) (node (lf 352291) (lf 12470404363979179180050) (lf 3506497) (lf 352291)) (node (lf 1360113478899417126) (lf 15101206689) (lf 3391869) (lf 1360113478899417126)) (node (lf 3825639449) (lf 1941613) (lf 12483584058) (lf 3825639449))) (node (node (lf 1269787) (lf 14027432139) (lf 2048238) (lf 15369764960)) (node (lf 1876149) (lf 16711950537) (lf 3490139) (lf 1876149)) (node (lf 7583703087) (lf 1908965) (lf 9664118800) (lf 7583703087)) (node (lf 1126003273486385306) (lf 16040943791) (lf 16241680498) (lf 1126003273486385306)))) (node (node (node (lf 11476787339) (lf 175925618933792) (lf 64329148555315) (lf 15033172022)) (node (lf 85837127663781805736280076) (lf 130855844044942) (lf 3195173) (lf 133056611369066)) (node (lf 58827831877675) (lf 6241869853) (lf 3391851) (lf 58827831877675)) (node (lf 63225878470707) (lf 108807456308923179341512744) (lf 14630469656) (lf 63225878470707))) (node (node (lf 43433863536651) (lf 43435608825863) (lf 8121131061) (lf 131953878499386)) (node (lf 2214830097) (lf 123709085573321) (lf 3424567) (lf 2214830097)) (node (lf 7315267629) (lf 6510338139) (lf 3342709) (lf 7315267629)) (node (lf 1396146674501828646) (lf 1630362445917470762) (lf 123155772080156) (lf 1396146674501828646))) (node (node (lf 114910844559501) (lf 120410416439435) (lf 16846250171) (lf 128656685744206)) (node (lf 1400995) (lf 7852499029) (lf 3195205) (lf 1400995)) (node (lf 97318524510351) (lf 106993846205060452603936802) (lf 3539325) (lf 97318524510351)) (node (lf 8120639513) (lf 7584194605) (lf 14631067738) (lf 8120639513))) (node (node (lf 50031738724379) (lf 14832771277) (lf 3260675) (lf 133055940280416)) (node (lf 56628540203047) (lf 12765570287955625001034) (lf 3408225) (lf 56628540203047)) (node (lf 3288670225) (lf 1612345848116297798) (lf 119856431841296) (lf 3288670225)) (node (lf 4094124061) (lf 8855513644349823500462) (lf 102266258800686) (lf 4094124061))))) (node (node (node (node (lf 1327242) (lf 499757) (lf 1657386792527921232) (lf 11677769774)) (node (lf 10537361547) (lf 8707854109071898132620) (lf 3514795) (lf 16107044965)) (node (lf 7046766631) (lf 137453719216330) (lf 3162467) (lf 7046766631)) (node (lf 132503030833297) (lf 1071984270166999206) (lf 131951059927056) (lf 132503030833297))) (node (node (lf 7453250302387237781643) (lf 811075) (lf 138005152948451) (lf 16107044918)) (node (lf 8117288054694580748428) (lf 53331750412361) (lf 3244331) (lf 8117288054694580748428)) (node (lf 90068884532266470469812234) (lf 123709890977997) (lf 3285391) (lf 90068884532266470469812234)) (node (lf 133052988022946) (lf 136904835915945) (lf 15704342552) (lf 133052988022946))) (node (node (lf 113811198713999) (lf 15638077641) (lf 2039929) (lf 15033172035)) (node (lf 6509830161) (lf 132506252353741) (lf 3391803) (lf 6509830161)) (node (lf 15906218155) (lf 1585320401457348640) (lf 3449251) (lf 15906218155)) (node (lf 3825655861) (lf 129207851638955) (lf 133051376877596) (lf 3825655861))) (node (node (lf 5570256915) (lf 1053955576194228362) (lf 7315628093) (lf 15369715802)) (node (lf 1417379) (lf 14832803989) (lf 3457359) (lf 1417379)) (node (lf 1071953480082833550) (lf 1089999767986790562) (lf 3473791) (lf 1071953480082833550)) (node (lf 1414163272303001642) (lf 1080994217999302828) (lf 1876131) (lf 1414163272303001642)))) (node (node (node (lf 13423149193) (lf 103916332548268) (lf 132506789224625) (lf 131953073193006)) (node (lf 120407060603019) (lf 12322848423588720623686) (lf 3424537) (lf 16643981413)) (node (lf 11879653543) (lf 137453651968154) (lf 3424615) (lf 11879653543)) (node (lf 1080961229026295952) (lf 1908841) (lf 286744) (lf 1080961229026295952))) (node (node (lf 112710479126669) (lf 1745097) (lf 134156727894194) (lf 113262180548666)) (node (lf 1319055) (lf 53331750412305) (lf 3440943) (lf 1319055)) (node (lf 129204361715851) (lf 123709890928797) (lf 3457393) (lf 129204361715851)) (node (lf 7852204085) (lf 8855486620552901755048) (lf 10940022812) (lf 7852204085))) (node (node (lf 13892968591) (lf 58829979639883) (lf 206716307046456) (lf 16107044931)) (node (lf 123705863938193) (lf 132506252353681) (lf 3408193) (lf 123705863938193)) (node (lf 1433647) (lf 15101305041) (lf 3187075) (lf 1433647)) (node (lf 8120639543) (lf 9224444023324234301610) (lf 442403) (lf 8120639543))) (node (node (lf 14228553877) (lf 7315497035) (lf 208914457788476) (lf 133055537627226)) (node (lf 1876137) (lf 2040033) (lf 3342675) (lf 1876137)) (node (lf 3288719401) (lf 893029) (lf 85771570872336) (lf 3288719401)) (node (lf 846779546229620890) (lf 16175194287) (lf 16107044899) (lf 846779546229620890)))) (node (node (node (lf 2885902347) (lf 175925887434800) (lf 1085498367650955440) (lf 548918)) (node (lf 14698373275) (lf 130855844045002) (lf 3244315) (lf 133056342933606)) (node (lf 8560118009301034123400) (lf 6510321755) (lf 3309929) (lf 8560118009301034123400)) (node (lf 63225610018867) (lf 66527500754985) (lf 12482723864) (lf 63225610018867))) (node (node (lf 43431850270731) (lf 1876181) (lf 66528306159669) (lf 15369453626)) (node (lf 18143888220177) (lf 62128917192721) (lf 3162419) (lf 18143888220177)) (node (lf 8633913990596238000266) (lf 1008927827197264028) (lf 3391859) (lf 8633913990596238000266)) (node (lf 12685058197) (lf 59930564976683) (lf 10469531676) (lf 12685058197))) (node (node (lf 44533509398541) (lf 129207314784459) (lf 16846315739) (lf 123159127523406)) (node (lf 417827) (lf 12470512450370236071954) (lf 3522881) (lf 417827)) (node (lf 1360113478899417102) (lf 123709823778976) (lf 3416479) (lf 1360113478899417102)) (node (lf 8120639541) (lf 7584194667) (lf 1335363) (lf 8120639541))) (node (node (lf 50029725442067) (lf 14832738507) (lf 3162371) (lf 126458870415456)) (node (lf 1026919682631073954) (lf 136354475966664) (lf 3539291) (lf 1026919682631073954)) (node (lf 62125695688721) (lf 1941733) (lf 102264245534736) (lf 62125695688721)) (node (lf 1126002723126591642) (lf 16040911055) (lf 16643981347) (lf 1126002723126591642)))) (node (node (node (lf 13624270987) (lf 1441184869865881632) (lf 64329148424243) (lf 827446)) (node (lf 121508719730843) (lf 130855776895118) (lf 3227941) (lf 136355146301546)) (node (lf 58827831894059) (lf 6510321749) (lf 3441003) (lf 58827831894059)) (node (lf 63225610002451) (lf 108807751456828358694338600) (lf 15033171992) (lf 63225610002451))) (node (node (lf 43433863536647) (lf 56630151012359) (lf 112434528969722038816768052) (lf 133053390143546)) (node (lf 6509830173) (lf 132505178595529) (lf 3473719) (lf 6509830173)) (node (lf 7315365933) (lf 6510338127) (lf 3252619) (lf 7315365933)) (node (lf 170428060852274) (lf 1630362445917274154) (lf 15369207836) (lf 170428060852274))) (node (node (lf 114910844690577) (lf 129206509461643) (lf 16846119099) (lf 131955220676686)) (node (lf 1466531) (lf 1810645) (lf 3260741) (lf 1466531)) (node (lf 97318524477583) (lf 106994141352965631956762658) (lf 3359103) (lf 97318524477583)) (node (lf 12416614568) (lf 132507057873101) (lf 15033172003) (lf 12416614568))) (node (node (lf 50031738707987) (lf 15906513101) (lf 3293443) (lf 136354475212896)) (node (lf 56628540137479) (lf 12765570287955625000986) (lf 3440993) (lf 56628540137479)) (node (lf 7583703081) (lf 1612345848116297766) (lf 123154966773776) (lf 7583703081)) (node (lf 499771) (lf 1974385) (lf 11677491246) (lf 499771))))) (node (node (node (node (lf 13745036271623) (lf 499741) (lf 1657386792527921200) (lf 15369355310)) (node (lf 12550643867) (lf 1695823) (lf 3547567) (lf 16108003440)) (node (lf 3825606697) (lf 120960977551514) (lf 3309923) (lf 3825606697)) (node (lf 132503030800529) (lf 127558852821158) (lf 133050571571216) (lf 132503030800529))) (node (node (lf 24740957921293) (lf 630857) (lf 137455330025698) (lf 16241279030)) (node (lf 8117414157133615939724) (lf 62127843434569) (lf 3391789) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 123709890977949) (lf 3375473) (lf 102815948431499)) (node (lf 3825639475) (lf 136905372803273) (lf 16107044888) (lf 3825639475))) (node (node (lf 11745222795) (lf 1908937) (lf 206716307144808) (lf 1876035)) (node (lf 10805813393) (lf 123709085556881) (lf 3506491) (lf 10805813393)) (node (lf 12685025453) (lf 12986944728738600452128) (lf 3473785) (lf 12685025453)) (node (lf 66524279136309) (lf 9224444023324234498250) (lf 136349911810076) (lf 66524279136309))) (node (node (lf 5570453523) (lf 1053962173263995018) (lf 208914994790492) (lf 126458467762266)) (node (lf 1482915) (lf 1843413) (lf 3490127) (lf 1482915)) (node (lf 1071952929991475342) (lf 1876069) (lf 3506559) (lf 1071952929991475342)) (node (lf 1414163272303001626) (lf 16175194347) (lf 15436374118) (lf 1414163272303001626)))) (node (node (node (lf 1138699) (lf 103915929829532) (lf 1085498367919587536) (lf 133052584837166)) (node (lf 120409073885339) (lf 12322848423588720623630) (lf 3490073) (lf 16644874360)) (node (lf 15637749927) (lf 1810525) (lf 3457383) (lf 15637749927)) (node (lf 1080961228892078224) (lf 66528037642343) (lf 1335320) (lf 1080961228892078224))) (node (node (lf 918828891648401546) (lf 1876169) (lf 137455262777522) (lf 119859250413626)) (node (lf 1269903) (lf 62127843434513) (lf 3457327) (lf 1269903)) (node (lf 129205167022219) (lf 123709890863261) (lf 3482023) (lf 129205167022219)) (node (lf 12416622771) (lf 9150634525732254580904) (lf 95667980976156) (lf 12416622771))) (node (node (lf 1187857) (lf 120410416455883) (lf 16712114409) (lf 16241279043)) (node (lf 1335331) (lf 8855378520966094717072) (lf 3440961) (lf 1335331)) (node (lf 26941189349415) (lf 15101304993) (lf 3219847) (lf 26941189349415)) (node (lf 66524279136297) (lf 9224435015574619766954) (lf 1335350) (lf 66524279136297))) (node (node (lf 1261038684137005076) (lf 6241787981) (lf 3129438) (lf 136354072559706)) (node (lf 1482925) (lf 2040009) (lf 3359067) (lf 1482925)) (node (lf 62125695688745) (lf 958565) (lf 10939924496) (lf 62125695688745)) (node (lf 1126003273486450858) (lf 16040943847) (lf 16107462768) (lf 1126003273486450858)))) (node (node (node (lf 5033517067) (lf 175925887434784) (lf 1085497268139327664) (lf 13825065014)) (node (lf 120409073868939) (lf 114363102478478) (lf 3522845) (lf 136354877866086)) (node (lf 1400875) (lf 53332555816989) (lf 3342697) (lf 1400875)) (node (lf 63225878454323) (lf 66528037642313) (lf 548888) (lf 63225878454323))) (node (node (lf 43431850270727) (lf 125358554317000) (lf 7852679221) (lf 126456320278586)) (node (lf 2214830105) (lf 123709085573325) (lf 3359031) (lf 2214830105)) (node (lf 3288703019) (lf 995415378645057692) (lf 3424627) (lf 3288703019)) (node (lf 16443220149) (lf 58830516477995) (lf 113260167282716) (lf 16443220149))) (node (node (lf 44533509398537) (lf 120410282221707) (lf 16846315707) (lf 15369617486)) (node (lf 811043) (lf 6241820755) (lf 3547567) (lf 811043)) (node (lf 1360113478899384334) (lf 1859683) (lf 3473789) (lf 1360113478899384334)) (node (lf 3825541145) (lf 7315742765) (lf 13825761358) (lf 3825541145))) (node (node (lf 32437539397643) (lf 15906480331) (lf 3187075) (lf 128657893703776)) (node (lf 1368103) (lf 1794139) (lf 3318163) (lf 1368103)) (node (lf 3288702993) (lf 2007269) (lf 9664225296) (lf 3288702993)) (node (lf 1548349) (lf 16040911023) (lf 16644333688) (lf 1548349)))) (node (node (node (lf 11476885643) (lf 581699) (lf 1666395641519816786) (lf 1876022)) (node (lf 121506840682637) (lf 1712209) (lf 3309861) (lf 133057014022256)) (node (lf 58827831861259) (lf 6510321741) (lf 3457387) (lf 58827831861259)) (node (lf 92487031301390908245950482) (lf 108807751488355205353373736) (lf 827416) (lf 92487031301390908245950482))) (node (node (lf 9731956875) (lf 7047028807) (lf 136905641320629) (lf 136351925076026)) (node (lf 2214797329) (lf 132506252353743) (lf 3506487) (lf 2214797329)) (node (lf 90673421238059478307651596) (lf 6376087631) (lf 3375481) (lf 90673421238059478307651596)) (node (lf 170428060852262) (lf 1630361895557480490) (lf 126454307012636) (lf 170428060852262))) (node (node (lf 7674566190327676371080) (lf 129207314768011) (lf 1130536563082215610) (lf 133054732320846)) (node (lf 1859747) (lf 2007253) (lf 3293509) (lf 1859747)) (node (lf 792729753094504590) (lf 133606435250403) (lf 3383707) (lf 792729753094504590)) (node (lf 1531963) (lf 132507057873069) (lf 15033720928) (lf 1531963))) (node (node (lf 50031738707979) (lf 14027432077) (lf 3350935) (lf 15436914790)) (node (lf 127005338443943) (lf 12765570287955624935450) (lf 3490145) (lf 127005338443943)) (node (lf 7583703057) (lf 1612345848116068390) (lf 15369109520) (lf 7583703057)) (node (lf 4094124085) (lf 62129722695761) (lf 113261375242286) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a960bf81730ae1 0x1a9e155833d0519 0x102a354c243046d 0x151425646ab8d4a) (w 0x1ab62af84ca895b 0x150a26ac48709a9 0x1ac626786af8a8a 0x1ace2a185450a55)) (q (w 0xe0a35ac17f0435 0x157c25446b786be 0x150c2a284fc8d73 0x150e225834909fb) (w 0x11ba35dc38f088d 0x14fa244c4890aba 0x157c2ae46bd8abe 0x1b0623784f90d7f))) (q (q (w 0x157c26146c38692 0x137c27b849e8987 0x143a362c22901c2 0x1b1e1c0850f8906) (w 0x11bc35fc6bf0a7d 0x12a635684a88d93 0xc1235ec6bd096d 0x43c1d846cb84b2)) (q (w 0x1aa613986a88763 0x157c29346cd8536 0x1b4609581668d9f 0x149a369c0fb02a5) (w 0x5cc10d46d58d72 0x19ac18b85c28daf 0x1b6e2b3846e8db3 0x1b3414e46dd890a)))) (q (q (q (w 0x1aae1c786aa8d9b 0x1236fc11d02a9 0xb0414d46e181ba 0x12642a684b48dc7) (w 0x6ea0cfc0e1033e 0x94c14a44b5839a 0x852372c4710572 0x9f420846e783fa)) (q (w 0x101a374c471082a 0x142a0b7c16f0732 0x1acc203450b8d9e 0x1ace1ea838f089a) (w 0x132a367c2b9046d 0x116423946eb8986 0x154c2aa84fa8ddb 0x1bc61fc84728ddf))) (q (q (w 0x134c379c50109fd 0x139237bc3470deb 0x140427344e58a5e 0x12ea258c4b109cf) (w 0x155426646f98902 0x1bf610c86fb8aa6 0x13e4277c55f09dd 0x121624284c68dff)) (q (w 0x13ca262c5550989 0x176c0024485890a 0x1c0627785508bb7 0x122efc5df0009) (w 0x1c0e04285d38ba6 0x12042b1c56308dd 0x180402686528903 0x176c02486528e0b))))) (q (q (q (q (w 0x1c2624184ae8e0f 0x1952385c4d102ae 0x8da386c5df0092 0x1794002470f856e) (w 0x1992388c2370bcb 0x12da389c6730676 0x1ac422544b78abe 0x1c5e25b84ca8e2b)) (q (w 0x6440f34719837e 0x1c762e780048e37 0x11bc257852f0ac9 0x12ca38fc157095f) (w 0xfdc23944b3890e 0x1c8e2aa85528e43 0x186c392c1cd0cf9 0x24402480b08e4f))) (q (q (w 0x1cae02681628e53 0x11fe070847f0941 0x2c2250c45d08e5 0xddc214472d808e) (w 0xcec2ed472f86e2 0x1bd410c47318bbe 0x180c09485de8e67 0x25404885da8e6b)) (q (w 0x116c09583cc8e6f 0x1cee26284b88e73 0x13e4271c55f09c5 0x13c62aa84f08e7b) (w 0xe8e07f83a30711 0x8da256c4ad0975 0x1cfe1aa829504ea 0x11bc10c86ad0ab9)))) (q (q (q (w 0x18dc0fd85be8abb 0x17140fd863c8e83 0x1d1610385ae8e87 0x102a3a3c2070b81) (w 0x172c002450b8a16 0x175e2eb80048b97 0x109a3a4c3590ced 0x58a3a5c37106ee)) (q (w 0x1d3e025874d8252 0x104c2088245075d 0xdcc1bb8450848b 0x90c12384148ea3) (w 0x1d56241852c8ea7 0x1d5e2dd831b0cc5 0x14623acc4330895 0x1d7629f875b8abe))) (q (q (w 0x1d7e100811d03d1 0x86a3b0c1710435 0x14da385c1710e16 0x157c29945378a8a) (w 0x146635685188a67 0x10c07d870b0af5 0xcf419d86530e0a 0x1bec10b455f8066)) (q (w 0x1c1610386ad88d6 0x1d8e30c80fb0ccd 0x1542385c0fb0e15 0xdd41f147658eb6) (w 0x1da639185408ecf 0x85a3b5c44908ce 0x1bac0f3476d8996 0xcfc331476f842e)))))) (q (q (q (q (q (w 0x153423a47718caa 0x14d62aa85348ee7 0x562299c5330a7d 0x12a410c4775823a) (w 0x5c40fe84a982aa 0x11dc23a80008eef 0x11de391852888eb 0x4d2294c73b0381)) (q (w 0x1554255473b8282 0x72c0e685aa8ef3 0x85c37581e88ef7 0x18423bec1fd0dd7) (w 0x197a3bfc63f023a 0x185a3c0c67b067a 0x19823c1c61b067a 0x194a3c2c67d067a))) (q (q (w 0x1dc63b8833b067a 0x7aa3c3c2bd046d 0x3ec0ac41eb8336 0x121e24384c88f13) (w 0xe02264c1d10895 0xdc41b1478b81f6 0x7d4318436381be 0x1e3e0c8878d8336)) (q (w 0x1e4600d801d07a1 0x11323c9c1cd0435 0x120c2684795871e 0x1dbe0fd876e8907) (w 0x108a241c4830a59 0x1c5c0de47978336 0x14bc28f4799842e 0x1e6e08681628a3f)))) (q (q (q (w 0xef23cec19b03cd 0x155428d479f823a 0x175a3d1c4b90f43 0x7923d2c5df067a) (w 0x1b540aa47a7890e 0x146e3bc851a8dab 0x173c3c180490009 0x18b419e86308b9f)) (q (w 0x1c3419d87068ef3 0x18c23d4c771050e 0x103a3d5c62f0676 0xcec33347ad87a6) (w 0xcec33447af8cea 0xcf432c47b18cee 0x7343c247b38cea 0x13642a684e88f6b))) (q (q (w 0x1ede02685ca89d3 0x1ee630681710b09 0x1ee23ddc14d02e6 0xf5423647b98d4a) (w 0x1efe17382368f7b 0x10223e0c4550619 0x151428647c387aa 0x1f161fa829c8a1b)) (q (w 0x8da3e3c3f50529 0xb7411b47c9864a 0x1f3613d82430f97 0x1f3e02683f90531) (w 0xeba0c7c0ef031d 0x44e20784130226 0x1f4617382eb046d 0x54a3e9c0c906a9))))) (q (q (q (q (w 0xbcc11b47d5895a 0x11b423b840685e7 0x1f6615b87d08faf 0x62a3e4c3230f91) (w 0xef20c5c18d01d2 0xaec387418d8a3e 0xb0402182968e1f 0xfe4026829c8fb7)) (q (w 0xfac15f82948fbb 0x1f8622d83c68fbf 0x19922c7c58f0009 0x13623f1c657067e) (w 0x1c11480010ee6 0x1c403580690012 0xd82003c0b500de 0xdf2004c3f707e6))) (q (q (w 0x1a61c780fb0a16 0x1ae330833f0cdd 0x175a037c0e30009 0x8da071c5db067e) (w 0xfc05844d98592 0x186419f86168a17 0x166419f859a8ee7 0x1f9e1ab84288fcb)) (q (w 0x17fa3f4c24306a9 0x1ee41f5857902e2 0x3ec3ea81c08fd7 0x17e40e585908fab) (w 0xf5418d846c8fdb 0x1fc606580b08fdf 0x6dc10747f3807e 0xd861b88360836f)))) (q (q (q (w 0x1fd632d833d0ced 0x1fde2ff833d0c05 0xcd2399c7330689 0x14c2199c3330462) (w 0xb8c21343358a02 0xfc412c829485c7 0x6f438b821a8ff3 0xc3413a83088e2f)) (q (w 0x11bc35f844a8ff7 0xd123fec4330d7f 0x13c42b047ff8d82 0x992278c46f05f6) (w 0x200618483050042 0x85a401c207042d 0xa041f147158e2a 0xc341e281f487c7))) (q (q (w 0xf541dc43c5812a 0x201e1d08414900b 0x11340b4838d0829 0xbca404c1db0436) (w 0xb1426c42f385e2 0x103c0a483e289b3 0x115c23943e3882a 0x203618a82fe9017)) (q (w 0xfe43cdc79b02cd 0xcd619a84fe901f 0x20461c882b10809 0x12ea409c0890161) (w 0xd22240c1bd0902 0x158423744bb854a 0x205e19087fe902b 0x158240cc3150ffd))))))) (q (q (q (q (q (q (w 0x11bc2a9c5530aaa 0x8a240dc4670ac3 0x154423444e189c2 0x207e2298472903b) (w 0xfc4239482187e2 0x209637d846c9047 0x154e237855308d9 0x200a413c4870ad1)) (q (w 0x135c260482989aa 0x20ae06187fe8983 0xd0a416c20103cd 0x622417c405066a) (w 0xfbc23948318196 0x20d626081c09067 0xd0a41bc2ab0811 0x3242d748398d82))) (q (q (w 0x20f636486ba9077 0x17fc41fc2ab1071 0xcec18a860d1042 0x15962b2846e9083) (w 0x1014296c52d0a5e 0x1b26364844c8a5f 0x207a421c5f903a2 0xec41c5484587de)) (q (w 0x1c2b843b18706 0xd043fb846e908f 0xd0c27f85010ace 0x20842ff87f70556) (w 0x180412a8305061e 0x8dc22983411082 0x180a2b3c60d0c0e 0xc122b3c56705da)))) (q (q (q (w 0x1804420c255064a 0x137e26f82289093 0x127c1bd84f70472 0x41c21380e106ae) (w 0x102c21884390876 0x144429886bb089a 0xf6c27f85010a92 0xaac1c7882f0686)) (q (w 0x180412a83048473 0x1fdc11c830f062a 0x17f430188210bfe 0x182422986050b92) (w 0x1834303823704d2 0x109a27fc5670c22 0x6cc221451186ae 0x210a298c427085e))) (q (q (w 0x1834308838f067e 0x17fc2c888490c12 0x8dc22984ff1042 0xe7a27fc5670c0e) (w 0x4161bd8381020a 0x13fc2a4c3e7103d 0x159e1f3847289ff 0x13ca274c4e90451)) (q (w 0xba427f48438a02 0x212e04b830c9093 0x1832413c82708dd 0x44a426c609107a) (w 0xb7c27f484f87ce 0x8e41ec882e90a3 0xaac1c78601062a 0xf9c1e1860d060a))))) (q (q (q (q (w 0x114c30285c90bfa 0x180c41185ff08e6 0x1824424861105ce 0x114c27f82dd084e) (w 0xb9c3fb423990a2 0x13fc22982391046 0xf1c01182628473 0x209c0f343c38792)) (q (w 0x1b06360834689ff 0x8e2411c2dd06a9 0x103a11cc4531066 0x1b7427948278742) (w 0x1b760ed871489e7 0x1aaa417c1cb0435 0x1aae1aa829f058e 0x4021b0c0df06c1))) (q (q (w 0xddc220410181b2 0xd9606f83648883 0x4c20d2c0dd0349 0x36c09a413181b6) (w 0x4ce06d8132826b 0x68a081c0d90205 0xddc22140dd81ba 0xeb61b983ac8347)) (q (w 0xeba1f2c37507c9 0x1243db43af86e6 0x1cee06d873a8887 0x48a004c0df0011) (w 0xdac1cd412381a6 0x49606981248737 0xe7a1cec36b0739 0xdbc21e439f86d6)))) (q (q (q (w 0xb4e11182d2887b 0x48216ac22305a9 0x35c1ae412181a6 0xd6e06b835a86bb) (w 0x20323a7c3f90e9d 0x17dc00247b78676 0x67e06a819e8bef 0x20621e2c45b0789)) (q (w 0x11f4000480d8676 0x11e623c800088fb 0x382000c47b0001 0x126c070447b8932) (w 0x126e24e80e08933 0x4fa070c49f01c1 0x136c114413f894e 0x8a626e8228893b))) (q (q (w 0x4fa237c56908dd 0x1514246413f8aaa 0x123e280848e891b 0x125a248c4d70921) (w 0x1534282449789ae 0x124e2a68492893f 0x1262251c54d0945 0x153c24e44998a9e)) (q (w 0x11e629e8478893b 0x224dc53d0935 0x149411440018a4a 0x11f627b847c8453) (w 0x12253c4f709bd 0x39c00240d981b2 0x37e06f800481cf 0x12067c0cf0009)))))) (q (q (q (q (q (w 0x39400240db81b6 0x135e2ea800481cb 0x1226dc5e30009 0x17cc00244dd8bce) (w 0x13de2f7800489bf 0x12280c5ad0009 0x15bc00245058bd6 0xe00180f4800b)) (q (w 0xd6a07ac22506b9 0xda407a435b844a 0xd6e1b4835a81eb 0x221aec37106c9) (w 0x1164365400986e2 0x10161ea840486cb 0x149611c860b071e 0x52407483af0829))) (q (q (w 0x1ec416453d8ece 0x153630387be8a8b 0x18322a7c0030dc1 0xd5414f82c50a4a) (w 0x13142a285af065e 0x14962b288150eaa 0xcfc2ff82b70e7d 0x64411886070a4a)) (q (w 0x76c03d876e8a4b 0x149405980c90b5e 0x115c0c885fb0b22 0xd84213842d08e2) (w 0x182411c86010a9a 0x15560fd82168a4b 0x149617685250c21 0x104a278c24d09e1)))) (q (q (q (w 0x181c29845698502 0x213419f85fe8adf 0x86a2d6c2c5056e 0x164406586a503b6) (w 0x183435d854b09aa 0x8622eac0b30c12 0xd842b745e382d2 0x179e11c854d0462)) (q (w 0x8043f787690d75 0xcbc1f185af0c1a 0x182c2d686090c0e 0xe4c1ca86c48bd7) (w 0x175441886e88727 0xebc2d685eb06aa 0x68c2fd80eb01de 0x18442f3847108ae))) (q (q (w 0x8e4300854d0462 0x68e17685250862 0x4ca1cac01f0265 0x50e0fa81f10286) (w 0x1022292c4890995 0xbb42b7452d8a5a 0x8e422a823106c2 0x2c20d1c54d0346)) (q (w 0xbfc2b7c03300e6 0x17561f484728b5b 0xa542f3c01d04cd 0x5243b345eb8536) (w 0x15922f7c40f082a 0x182c30688050a3e 0x18260bf84088be7 0xbfa352c20508fd))))) (q (q (q (q (w 0xc6c03d846d0e02 0xd5c1d846cb8402 0x862380c6070be6 0x1244423476f904a) (w 0x172c29181d10fe6 0x14c41ab88050bf2 0x181c17f807300f2 0x8c42e485fd0c0a)) (q (w 0x10ba03cc61104d2 0x6d4036449186ae 0xd520dac0a5014e 0x1efe19782c7019a) (w 0x1e240cc01b0265 0xc6c176859109e6 0x1534305824d0c1a 0x2142e540798472))) (q (q (w 0x3241aa827f036a 0x8c403c85af065e 0x149410d40798a9a 0x20b61fa84728c1b) (w 0x1e60d180790bfe 0x92c12687c70bfd 0x211e03980a69063 0x86c424c6b10899)) (q (w 0x103c0b4838d109b 0x17540d148518826 0x644215407980f2 0x12460c8849090a7) (w 0x1f9a42ac11b0d89 0x20c430547e78322 0x9ec418c1a30472 0x154e1ea855290af)))) (q (q (q (w 0xbfa42bc8570a99 0xc3c42b885989e6 0x17ec19785af00f6 0x215e03c854d08ae) (w 0xadc2ff824d0e01 0x182c2a681a3058a 0x1c0603c84710472 0xc6c41d48319062)) (q (w 0x1ec41d485b85fe 0x85c26584ef10b6 0x20c42c881fd03b6 0x215c38083550166) (w 0x1e422b85fb0c22 0xe841f1407985da 0xf4c0b4876e8e03 0x1dbe1d0840f082a))) (q (q (w 0xc94418c4550609 0xf54296483b84e6 0x1e441d86008a5b 0xfa4428483b8a9a) (w 0x181c29883570be6 0x92c13b80b30c22 0xd542c8830503b6 0x115411881a30472)) (q (w 0x153403c8601064a 0xc1203cc83b0c22 0xbb403c423984e6 0xadc221829a80f3) (w 0x180419f85ff07ea 0xc1412b85ca8be7 0x1e42f98455064a 0x11aa03cc1a30a9a)))))))) (q (q (q (q (q (q (q (w 0x8f414841a38e46 0xfac239423d806e 0x17ce29282168523 0x5a423683d30825) (w 0x20ee2b0846a8bff 0x8762ad84d50439 0x11ac2a2841d05f9 0x10760ed87fc85fb)) (q (w 0xe6a42bc4a70a29 0x201224cc4990a26 0x10cc1ac86bb0eba 0xf6c1ec86c48d77) (w 0x76c0fe871487b3 0x92c039830a8d8b 0x216e0fe855c8ebb 0xbf618d807b05f9))) (q (q (w 0x102e10d84830815 0x1bf610386fd0fdd 0x1076308841d0b21 0xd0a274c4e905a9) (w 0x42c1cd485d8de6 0x217e06182168737 0x1642233c3d508cd 0xe343d648618186)) (q (w 0x218e22d84728f5b 0x1ffa35bc3ef0d6d 0xd7c298486590c2 0xd7c1e3486788a6) (w 0x109a435c3ef10d3 0xe6c225486d85be 0xe6e24e8513088e 0x108420f806705a5)))) (q (q (q (w 0xf7412a83c680cf 0x144e0448308893b 0xc842d7830f08aa 0x9c413583b890df) (w 0x9c623f851684d7 0x11ac377c6ef0689 0x21ce37a834490e3 0x10cc2334875842e)) (q (w 0x21a413a83c288cf 0x6c40d2486986be 0x7d443cc1f310ef 0x21f6265821a90f7) (w 0x1c6a43fc4d906a9 0x1154184842b00e6 0x220e173887e9103 0x107a442c2eb00f1))) (q (q (w 0x11fc29d488786b6 0xcac19482369113 0x222e22c88328653 0x11ac0e1843108a1) (w 0x13ec26a8723042e 0x1dbc14f83470a06 0x126c25281228edf 0x126e22c85668247)) (q (w 0x1dba252c2ab0d85 0x11841dc476f8742 0x223601980b088c3 0x1272380c3e90e01) (w 0xba411b449d88b2 0xf74207488f85de 0x224e0fe82169123 0x19a44ac1fd0431))))) (q (q (q (q (w 0x19e082828908c2 0x482082c3ef06c5 0x107a090c47b0946 0x2032230c5630a6e) (w 0x7f439948978186 0x224626c88909133 0x11ca3b7c1fd0edd 0x684215489b87f6)) (q (w 0x80417e489d887e 0x10c06380b085fb 0x22861ee8236913f 0x8da451c3f50705) (w 0x51409848a584a2 0x22a6201821a914f 0xc2a455c3f10dd9 0x6c14c43298652))) (q (q (w 0xd9616e8364915b 0xd12457c43308d5 0x5f423f44fd89fa 0x69c0cf48b182f2) (w 0x129c29c843c833f 0x219643286028a73 0x10f23e5c2750f95 0x9dc20748899112)) (q (w 0x22d612882949167 0xa6a15ec2bd0529 0x2c22f3c7c70bce 0x14f245bc29d0042) (w 0x22cc2f7453d84ee 0x14f629e81129167 0x17ba45cc3a11145 0x66c3cc48bb871a)))) (q (q (q (w 0x17ec2fc87ed03fa 0xc54300860f08ba 0x224184860310ca 0x180418783210b5e) (w 0x21bc3018865062a 0x180c43283150c02 0xe0c12383b08fdb 0x436086810090cb)) (q (w 0x132c1a488a90899 0x158c24486f30d5e 0x21843f6486f8db6 0x1efc3e847ed8c06) (w 0x2216442860e90c3 0x7c2454c4330e29 0xbb420e48bd8dc2 0x10763f688850fda))) (q (q (w 0x7a2242c48503d1 0xadc17947ed890e 0x110616f8440910b 0x49245fc35f0761) (w 0x10ba092c47b0946 0xc5444c43c5878a 0x22660ed86288947 0x2252460c12b03e9)) (q (w 0x1b9a37bc3150dee 0x80423648c38a4a 0xe5c1cc83d8918b 0x2326042871c918f) (w 0x1f0a465c12f03e9 0x76c43a44838906 0x754101821690eb 0x85c0d6846a83ab)))))) (q (q (q (q (q (w 0x5b423d48cd8406 0xcb411b48cf82d6 0x115c2ea48d1865e 0x5ac0b680e091a7) (w 0x187c001871c91ab 0x236610385b091af 0x10cc20f48db865e 0x4360ae810c883f)) (q (w 0x7ca0aec18302c5 0x1bda46ec45b0256 0xa7246fc0c502e2 0x40c0b348e18096) (w 0x1cec0b3480f901e 0xf04239473b82ca 0xf743e843c18826 0x239606480b091c7))) (q (q (w 0x99a473c04d0535 0x1bfc17d426784e6 0x24438e46ff868a 0xf2413b826291d3) (w 0xe3c426426387a2 0x43c081484d82e6 0x68421f842891d7 0x10fe28888048343)) (q (w 0x1d7a288c0ff02c1 0x72c2ce475f80f6 0x23be0d981a491db 0x912478c4a10c61) (w 0x212a0c0c0e90302 0x15443de484b88ba 0x23d6259815491e7 0xaf614a82bd0d9d)))) (q (q (q (w 0x1b3e3e1811d0da9 0x1f0a36ac1cb0e15 0x1ef42ab875502fe 0xb7422c83088aaf) (w 0x1e9247bc23704ca 0x1e9247cc047009a 0x1e9247dc77104ae 0x23fe3b888fd8126)) (q (w 0x83a3ccc1cb0f31 0x24060a381b18362 0x66c2ce80b30f31 0x1e0c3b884550f02) (w 0x24160fd87989207 0x2c423981fd1205 0x1dc447888f911fe 0x1c5e0e5871691e3))) (q (q (w 0x3dc481c7190435 0x72c3a7816702d2 0x186c2ce85df0e6a 0x2cc47888f9029a) (w 0x2442ef47358c62 0x242631880b1120f 0x1f7239ac8f90e6a 0x3a409a490b84b6)) (q (w 0x7c39d880f0206 0x99c14d490d901e 0xf5c23442678fba 0x8c3ee41f983f2) (w 0x23e447885df02ce 0x12dc2658892921f 0x2cc488c1cb037e 0x186c2ce80850162))))) (q (q (q (q (w 0x3dc47c87350bbe 0x1c6410b4913921e 0x2cc38cc1fb0396 0x243c07b861b0b3a) (w 0x1cd639a89130b76 0x243e05880210fb9 0x23e447885df0e6a 0x1dc447e80b08e6b)) (q (w 0x23c402387a491e3 0x10bc3c6867a91f3 0x152c26081bd0322 0x223c3c287250f2a) (w 0x1e0c18687fb0046 0x11c433987a50126 0x19e41fb87b30012 0x1cd41fc877107da))) (q (q (w 0x109c0d9842e8e4b 0x6cc06e842e8367 0x1ed43fd888e81bb 0x6ce3b886f9037a) (w 0x1974186824b1009 0x24c0d9851d07da 0x1fd41ac87710bae 0x11c41fb87b307e6)) (q (w 0x6ce392833d0cae 0x6ca39ac12910f5 0x24c39a862d0336 0x1c9419e84710bae) (w 0x16620d9c7810ee2 0xcf40b281690e2e 0x2b447c80b30e4a 0x6cc3c088f90336)))) (q (q (q (w 0x117439a85d68367 0xcf40d9862d012a 0x9920d9c7710e4a 0x2543fd86e1078a) (w 0x6dc21343c588aa 0x7cc00481470142 0x74094816702be 0x2543e08309078a)) (q (w 0x240b3414788aa 0x115400e802301ba 0x6cc0a387c10f4a 0x23da004c77111f2) (w 0x22520a3c30d0ff6 0xad40d9c17f0906 0x36400441b78166 0x1ed43ac43c591fe))) (q (q (w 0x23ac20747358f0a 0xc1c140827b0e02 0x14fc39a888f11f6 0x1e040cd81c1096e) (w 0x3dc3b8865708aa 0x1c9419e83ed0012 0x18b41f6847311fe 0x19723acc725067a)) (q (w 0x23e42bc8759036e 0x1fd4392833d0c5a 0x31c38c85b6836f 0x18b40db87598166) (w 0x23fc00480f70b32 0x6de392833d11f2 0xa040a4809f0061 0xf340b1830b004a))))))) (q (q (q (q (q (q (w 0xfcc22c825f025a 0x1dc43168759036e 0x166400480f711f2 0xcf447f83c5008e) (w 0x7dc3cc40098e4a 0xc60fa81f30322 0x1664004845d0252 0x1c9419e88ff078a)) (q (w 0x1e0c47c80b30ee2 0x59a04fc90b0013 0x27c0dbc0db01b2 0x27e00483f9009a) (w 0x240a1e2c3f90535 0x1e3607b87598396 0x5a43ee802302ce 0x18642cd83f9009a))) (q (q (w 0x1c9419d809f0bb6 0x166a3d9c0b30012 0x18bc05986191222 0x1341fc816501ee) (w 0x242ed87b30e9e 0x243c392833b013e 0x24026809f0bb6 0x22da004c7250676)) (q (w 0xfd42ed809f8092 0x43c08047258ee2 0x166a080c3830716 0x1c642dc474f8396) (w 0x1cdc2cd80850c5e 0x157e2af80b10bb6 0x157c3d9c0c30b35 0x180433180fb0e9e)))) (q (q (q (w 0x186439287af0012 0xfd404f85de8abf 0x27e2af833b0ee2 0x3ec2dd80b70e31) (w 0x177c2ce861b010a 0x180c3d480b11212 0x1ebc004855f0676 0x2ec10c409f813e)) (q (w 0x23b430d455f83f6 0x1c9605f86b48e33 0x96418680af0539 0x24c2ef47a988b2) (w 0x2c4143870c8fbb 0x18c23eec09f0fba 0x1c5c0cd878f08ba 0x1f040b880bf0f02))) (q (q (w 0xfc00e801b0afa 0x23fc3c1859d0f4a 0x180c04f87dd11e2 0x229c1e3478f8012) (w 0x14a40f547dd87a2 0x146c1de41eb8336 0x1e2425681c08a37 0x1b542e744ad81f6)) (q (w 0x1426e80c50b1e 0x124019878f0886 0x18b2294c3f50086 0x1e040c8819b03ea) (w 0x30c3f587c10e2e 0x166401f801d0036 0x14a400485d70b9e 0x2bc04f878f067a))))) (q (q (q (q (w 0x1af40de40af88e6 0x17dc21981d10992 0x14a61d684508993 0x132235ec0930161) (w 0x37426f888f0336 0x93c05880950ba6 0x1af406f871d053a 0x137a264c6bd0b1e)) (q (w 0x174c06e811d03d6 0x1374039809501f6 0xfc41fa80b10a0a 0x172c38e80df0992) (w 0x7ae35e85e50d7a 0x23c2264c1fd0f31 0x2bc04f800903d6 0x12b408084dc815f))) (q (q (w 0x11c400485cf0336 0x115426f80df0066 0x110c22c8505023a 0x2bc22e80490ba6) (w 0x30426441eb813e 0x166401f819b0af2 0x18b43c085d70b9e 0x11743c7833d03d6)) (q (w 0x7ae04f80af08aa 0x23c405883030539 0x27c057847103d6 0x2be22a80dc813f) (w 0x180a06ec17302a5 0xd2a0f5c00902e6 0x27a181c7c3066a 0xfc4431434b8156)))) (q (q (q (w 0x27c0598902895b 0x180c30d80fb03d6 0x186c2ce81cb0012 0x173e3a8868e83d7) (w 0x5cc2cd80fb0eb1 0x27c05980090c02 0x102236ac1eb0676 0x11f43aa80e107b6)) (q (w 0x67407e80f909a2 0x1d6435a860f032a 0x5fc3e087170396 0x17242e5800f04b6) (w 0x3e05986050bfa 0x3c07d81750eb1 0x27c0598009056a 0x3ec0b98758801f))) (q (q (w 0x4bc30540f98166 0x1c8c22e87bd03ea 0x6440cd84cd0bf6 0x72c3cc860f1006) (w 0x96c2d787450f82 0x3e42b885cb018e 0x27c0598009001e 0xf4c22c83ce801f)) (q (w 0x1ef423681170b4a 0x133435c872302a6 0x3f60b982190996 0x7c408b81910fa9) (w 0x7f42ca845d03e6 0x3ec0b980fd03ee 0x164412d87c106c6 0x2cc004800f0b1e)))))) (q (q (q (q (q (w 0x172a007c379013e 0xc1c12d858f01f2 0x27c004800f061e 0x3e36a834b03d6) (w 0xc3407cc4710539 0xcec30c80fd84b6 0xd2c00781eb0e3a 0x1a60ba8068801f)) (q (w 0x15ea0cac4b302a5 0x166a0cec57d0676 0x18020f5c59d0676 0x6ea23ec6030676) (w 0x228c33f45718336 0x37a2d7c37106e6 0xfd43e2810104b6 0x137412d829c8b93))) (q (q (w 0x17ee00780090b92 0x96c2fd84710619 0xd2c00485c909ba 0x5cc41745fb801e) (w 0xefc29184d50c03 0x2cc40587ab023a 0xd5c04f81eb0496 0x1cc412e835d0f62)) (q (w 0x1f1400483f50202 0x3e00785fb0f5e 0x180e30d833b0c31 0x3c23ec00908f9) (w 0x19aa007c5fb0c06 0x19b22fdc6790676 0x1e1a302c67b0676 0x182e1f5829b0dca)))) (q (q (q (w 0x19f236ac1cb037d 0x1812372c66f0676 0xe243d746058866 0x1c5e23e80f701f6) (w 0x4743c4805102a5 0x112c30284570f56 0x1c24247853f00e2 0x6fc25e84bf096e)) (q (w 0x74423e80b301f6 0x11cc30582e90dca 0x180c0f58713013e 0x1cc414e825d0f62) (w 0xfac14d82c3033a 0x1c5a028c00f0bf6 0x1abc0df844d071a 0xefc291851d0982))) (q (q (w 0xd7422b87ab023a 0x1443d7810106ae 0x744125825d0f62 0x182c17486e5053a) (w 0x180c389800908e6 0x3c2fd83eb08fa 0xc32028c73103d6 0x11cc1f584f704b6)) (q (w 0x3e028834b001e 0x3ec31b40f981f2 0xefc3d181c0833b 0x47407d83590336) (w 0x141426e85d309be 0x92c12d85cb0e3a 0x3c22e845501f2 0x2402885c91156))))) (q (q (q (q (w 0x195c19e8672801f 0x10ac218844a80a3 0x1e143da81bd0322 0x1abc447800f0f06) (w 0xefc291851d0982 0x1fec02880af06ae 0x1fdc08e81df0496 0xc3412f87f50012)) (q (w 0x1dc43d2809f0156 0xcf42ce4009801e 0x14444740f98b32 0x14fc39a4051801e) (w 0x1443da81bd096e 0x1e0c00487810336 0x1dc404f80ab0ff6 0xc43bc4009801e))) (q (q (w 0x2cc18680230012 0x1e0c04f80ab0ee2 0x2600780f90f4a 0x66c04f80b30991) (w 0x11743bc84550f02 0x1e0c07c87710012 0x11740f94009801e 0xc608e8776801f)) (q (w 0x2252028c753046d 0x2b400440f982e2 0x3ec33a4009813e 0x7ae1d08384813f) (w 0x7fe0c981ff03c9 0x22821a5c4330cd9 0x66c482447d8ea6 0xf2413b83d0891f)))) (q (q (q (w 0x13261768008897f 0x147607d84af02b1 0x186a291c0fb0e3d 0x81c2dd409f813e) (w 0x14a607585288b93 0x7f42e5c7a708dd 0x1a2c00184de8bf7 0x25422e81f48c07)) (q (w 0x57c1fb81028c0b 0x3640b0460b82c6 0x362372c00301b6 0x660b181610032) (w 0x7cc0f684570349 0x1c5e04881f28e27 0x1ef200cc01903e5 0x81c05d831b043a))) (q (q (w 0x6061f68180843b 0x1d9a38fc3ed02c1 0x1cc6208841504fa 0x16e227ec4fd0895) (w 0x197239ac321062a 0x18c23acc2ad056a 0xc541a34771920e 0x1de6271828e8eef)) (q (w 0x3d623f850901e9 0xa3a284c24d0519 0x11c0024781849a 0x1fec13247838082) (w 0x4a406d4265861a 0xfcc22d82628f0b 0x3e04a800e84c7 0x161a3c3c4330cbd))))))))) (q (q (q (q (q (q (q (q (w 0x6c0f947898866 0xd823c7c0910162 0x18823ccc3e707d2 0x1e3c45e47a586b2) (w 0x98e09582628f1f 0x10aa368c3f30da1 0x8b419b47a78862 0x1cd43ab47ab8456)) (q (w 0x1ebe3d587e88eaf 0xb2e16382cb046d 0xf341e5845306c5 0x1ec615583468797) (w 0x4d60b2801b0269 0x1ed61d083e90821 0xeba3eac03302c5 0x1fae209841707d2))) (q (q (w 0x1fd61a080091055 0xbfa3fbc3ed08e5 0x1174184482f849a 0x14ba453c08f1143) (w 0x24251452f87aa 0x4741dd44a38682 0x91e12386b69157 0x105235bc3a50709)) (q (w 0x72c30648b787d6 0x1b1c2b248bd8186 0x1ec42c46c786b2 0xf1602583c490b3) (w 0x1cc422882df08f9 0x11f605e86f685bf 0x1d321d4c3a90e61 0xaac30b474d808e)))) (q (q (q (w 0xc943e848ed8c4a 0x187c143877311e3 0x114c43548f78012 0x12761f3849c90d7) (w 0x209a39cc3f30e71 0x1164420482787d2 0xe8e1f483a29083 0x68245ac3f11169)) (q (w 0xfdc28841a188ae 0x23e61fa838a8a23 0x13a2298c74b0a61 0xdbc29c44e98446) (w 0x203e1fc880e8a73 0x402247c0b7091d 0xcec46f48fb87ea 0xea607483a891bf))) (q (q (w 0x2242434c45310d1 0xdb41ec489187ce 0x1bde19d86f687b3 0x231a1e0c3e70781) (w 0xdac1c948c786d6 0x11f619d847c8727 0x1ec247ec3f91219 0xfd42f347b1867a)) (q (w 0x60607881808bcf 0x13c241fc33d107d 0xfbc43444f1867e 0x21d6061887490d3) (w 0x87245fc3ef117d 0x7ec2ae421d82fe 0x1d9e115876691ff 0xdc411983750785))))) (q (q (q (q (w 0xdcc1ba84108787 0xebe3b383ae9207 0x2c23b3c7cb06a9 0x11ca482c047010a) (w 0x11414d490788aa 0xf1c01181309213 0x9c41ce43c78792 0xe761d0845084e3)) (q (w 0x242e2be82af0ca9 0xf961e484bf07c9 0x12fe34a838f0d45 0x243634780030bed) (w 0x218a487c24d077d 0xf9c431491187da 0x244e19787d090c7 0x245634784330d15))) (q (q (w 0xc2fb84330c05 0xabc32f4917922a 0x10cc34f49198b0e 0x171c18d866e9237) (w 0x171418d866c923b 0x248609c8120923f 0x18a2491c3f308e5 0x249e31389258866)) (q (w 0x62494c24f0fa1 0x24ae22d812b07e6 0x24b622e808f0615 0x1f0a12fc25f1095) (w 0xf3a23bc7bd08ee 0x20ca082c3cd020a 0x116c1e4492f88b6 0xf461f983d09263)))) (q (q (q (w 0x24ce1f281490791 0x22ba1d7c3af0e61 0x1e9c23545618ac2 0x1e9e0cd81bc8e63) (w 0x7e00f80230f81 0x22be14c80490b1d 0xf5410381730fad 0xfc42d385a5071e)) (q (w 0x168c2c888af07d6 0xcbc3e387cf0b16 0x1f9417587d10f96 0x1f5e1a6830f0b42) (w 0x22be00485a111e1 0x2426487d70b55 0xc2c747d7915e 0xc2eb48af8b42))) (q (q (w 0x3ec30b49358cae 0x146c36f49378cb2 0x934331451b823a 0x1e8c0dd49398caa) (w 0x66c1ac80fb1156 0x22ae1f483828f47 0xe7c13682d910ad 0x108c210823f0212)) (q (w 0x54c1be8381077e 0x1c241ac811d0f46 0x14d425e851f0a1e 0x3ec0cd81bb0972) (w 0x12e61d088aa84db 0x188a25ec0390cbd 0x18c2384c613023a 0x176a3d1c0090ffe)))))) (q (q (q (q (q (w 0x215e28085df062e 0x1e0631187810c2d 0x137249dc0030009 0xa3a49ec67f0006) (w 0x11ba258c1550962 0x10c43f34195832a 0x143422484b506fa 0x54a3f3c6af0df2)) (q (w 0x5cc10c493f822e 0x188c07d86909283 0x1b9a36fc1570dbe 0x7343064825904a) (w 0x576020815c8c1b 0x129a242c48505fd 0x80c3524943863a 0x251608b83bc8d4b))) (q (q (w 0x13824a3c8b10a75 0x10f24a4c31f063a 0x250a4a3c1ad128e 0x10ec07a431f863e) (w 0xe5c27040f58866 0x73c0e3847e9287 0x73e043889e838f 0x252e04380c90f1d)) (q (w 0xeea4a6c0410161 0x214285494f8a3e 0x6ee26081ba92a3 0x1d6c0f4875d077d) (w 0x3fc35b475d8986 0xf544a7856481ff 0x1fb63f6846e8d6f 0x254e1ee82510799)))) (q (q (q (w 0x255623683b505fd 0x1dda398c7230e61 0xbc443f4777856a 0x2a617080a885e3) (w 0xdf41c0823f073d 0x1d4c140823686fb 0xc54235439f8826 0x172e08e85ca8ea7)) (q (w 0x255e1aa832f05e5 0x3841ad84350841 0xf9c209435b8a0e 0x32c1668354886b) (w 0xe7e16e839e8a0f 0xf323c8c7910539 0x7920a0c1410292 0x18c0cf4149823a))) (q (q (w 0x1ffa031c1e903ca 0x145c1be419f861e 0x5cc42d437d88fe 0x1e7e126879e8a2f) (w 0x10424acc2c705e5 0x10cc2e242df85be 0x1e4e0b8879292b7 0x16da4aec17b0435)) (q (w 0xaac2c2495f840e 0x194a3acc7590af2 0xd141a48315055a 0x20ee18a883a92c3) (w 0x22663bd88990b25 0x36a4b1c1730ab9 0x22943f049658006 0x6140c3854e8fc3))))) (q (q (q (q (w 0x5c401c84a8830b 0x12a60b98836830f 0xcd625483350f61 0x1d82254c3150af5) (w 0x81c2e145258a4a 0x1ec437a86d68a9f 0x190c278864a906f 0xab446f48a58446)) (q (w 0x1ec2db48df8ae6 0x1b5c2a749678ca6 0x1a944a44969842e 0x25b610385c692d7) (w 0x15b23bfc77f0d39 0x90429c496f83f6 0x25c60b9860c8a73 0x20227fc19b09fd))) (q (q (w 0x194040c479092a 0x196c1ea865c88f3 0x185c0e68660892b 0x235c0e6890c92e7) (w 0x243600184f691af 0x18fa4bac3150cd1 0x1a3434e86a304da 0x1d7c337426d8ca2)) (q (w 0x1d7e31f869d0b8e 0x25de31d811d0d31 0x186208ac0f70229 0x30c2d34979901a) (w 0x25f600185da92f7 0x25f2486c6871219 0x15fc49d497d8cca 0x25fe19085b69277)))) (q (q (q (w 0x170a42cc8590b85 0x11b24c0c5a70172 0xb940364983892a 0x14c2036c0a3014e) (w 0xbbc1d640a390da 0x258425442e588a2 0xab42c343ad868a 0x16bc43244518cbe)) (q (w 0xdcc1c1486d86f2 0x13e41568778930b 0x261e1c786c88ef3 0x1f0a366c3f50d99) (w 0xf5440d4989856a 0x15b415a85c29317 0x263e3de866a931b 0x161a35ec03f0d79))) (q (q (w 0x115421344bd897a 0x227622b889c9323 0x14220aec3ed02b9 0xfc44a94509867e) (w 0x2546063895092a7 0x12ea448c2331121 0xcec3bb433d867a 0x91648182448977)) (q (w 0x482138c36b04e1 0x34c490412181a6 0x3d606b80f48eef 0x239a16fc90305bd) (w 0xcfc41748e787f2 0x3d61b780f4905f 0xe7a412c1fd1049 0xcec41d439f9206))))))) (q (q (q (q (q (q (w 0x1dbe1f4876e8677 0x170241dc2ad051d 0xf5433b492180f6 0x26564a885de9327) (w 0x16ca4cbc19103d9 0x2a24ccc62f0636 0xabc36740a9865a 0x52e0a583e48d9f)) (q (w 0x207a1d7c3af0489 0xe3c49e43e587e6 0x207e48689170892 0xfcc1e5815b0531) (w 0x130c42981e682b7 0x214e42087d08797 0x21b2376c3f30dd9 0x5d4367486d87ea))) (q (q (w 0xb1e16387d08d9f 0x14c24cdc31b0ca5 0x4d40b0499d85c6 0x267e0ed884c826b) (w 0x16524d0c0c50f05 0x192c1ec49a38186 0x1a9427043d98bd2 0xc543778752934b)) (q (w 0x85c0fe863c8ddf 0x2360468328934f 0x1e3a194c95109ed 0x21c28049a9810e) (w 0x9641f887dc9357 0x26b61fc829c8fbb 0x17da4d7c0db03e9 0x8c45649b18122)))) (q (q (q (w 0x7660ec895c915b 0x8ac11982770225 0x6024aec5eb052a 0x30c2b5418187be) (w 0xb8c19849b3818a 0x26de0c88148936b 0x157c1ac875d0995 0x16242e386a303f6)) (q (w 0x1d7610388a88abf 0x1dfc30881710abd 0x162431f86970d3a 0x12f401885868abf) (w 0x16ca25ec63d0d36 0x22a44dcc1fd040e 0x1d1445444bd897a 0x212435a47458c1e))) (q (q (w 0x1962424c1db071e 0x19724ddc667067e 0x15ea4dec66b067e 0xcfc1a549bf867e) (w 0x7f40a4434b8f0e 0xfe402681b68f0f 0x270e3a587d09383 0x271617682e70a61)) (q (w 0x102e1c781db0815 0x15d21a9c3530011 0x25be10b86b512de 0x22a24e3c2570609) (w 0x22ca3a0c6950e82 0x257229ec53d06e6 0xdd420748b387d6 0x81c38a49c986e6))))) (q (q (q (q (w 0x95c04b830a9397 0x18b419f862e8617 0x21964c28864939b 0x15ea4c2c9c71001) (w 0x15e24e7c33f055e 0xd3c00449bf937e 0x16dc19f85b893a3 0x27561a6800893a7)) (q (w 0x22162c2c50fa1 0x8e440049d790a6 0x9dc08684128473 0x1f1c47c86cd0bce) (w 0x9443e8410d87d6 0xd74086886c91f3 0xfac2ea895c821b 0x8da4aec00905da))) (q (q (w 0x276617682eb0d1e 0x1a0c40f876908cd 0x3c4343868b0d1e 0x179a233c0f301da) (w 0x22cc3b4c7c704ea 0xa043e381129167 0x10cc36249db84ea 0x17dc2e984df0b1e)) (q (w 0xc14183845d0126 0x76c42849dd8166 0x2786314859313bf 0x1a5a018c0310c25) (w 0x12f413647418e82 0x2406580c90166 0x15cc01885f884db 0x2406580b30c46)))) (q (q (q (w 0x16ac247863e8063 0x1dec42886a30b8e 0x11744ee827713c2 0xd5406480b308e6) (w 0xc2247c0090fa2 0x185c2b985f90072 0x1d1225ec0090196 0x12f43bd874104da)) (q (w 0x32c06480b30abe 0x81c36e426d8012 0x18a42d88593124e 0x12f600480c90166) (w 0x157e34a875d0b7d 0x1c2c3c489cb0ad9 0x32c06480b30abe 0x1c2c2c446dd8012))) (q (q (w 0x32c05986dd0d2e 0x2543fd46dd8012 0x11c41f683e904da 0x241aa87d1091e) (w 0xfb40c4426d87fa 0x3c41ba89c90fd6 0xd54065826d01da 0x1aec26e426d8012)) (q (w 0x13dc2fb850509be 0x6ca12bc24b04ae 0x188c2b98613055e 0x1c520d9c6250c2e) (w 0x324059891b0a9e 0x219412b448f8012 0x1f441ae80ab060e 0xe436742578012)))))) (q (q (q (q (q (w 0x1e54358896e8d9f 0x32c06480b3091e 0x2ac0a346b18012 0x95c23889c70157) (w 0x112a0a3c0090fa2 0x1ad426786af122a 0x1a1c347857f11ae 0x51c07980ed01e2)) (q (w 0xd5406580b304da 0x1d2c05541478012 0xd540a38455130a 0xd2c4e540ab8012) (w 0x274c03580b3028f 0xd543b9877b0192 0x1a12bc0090156 0x1a08fc1e9023e))) (q (q (w 0x115c4cc811f00ee 0x190c2ec866908e6 0x21441e9846d0636 0x1c541b78269137e) (w 0x1c8c26584c3040e 0x200c267848d099a 0x3ec25a400793a6 0x10a403c89bb0322)) (q (w 0x11c41f683e90f32 0x132c21884b7000e 0x2410388030e2a 0x32405989d30ee6) (w 0x1e00483550196 0x102423689cf1335 0x1dc1ea83d880ef 0x5fc10384390876)))) (q (q (q (w 0x112c1cc8397137e 0x1c8c3578755089a 0x1ad426684cf09a2 0x1f4412b8007137a) (w 0x274c3f289bf0ef6 0x2ac3b987e300d6 0xd5405980c90196 0x2dc45440078012)) (q (w 0x1de34f85a70a9e 0x15aa055c0950f1d 0x2dc0a3411f8176 0x274c4a880e284af) (w 0x135439289bf04ae 0x1f941a5844b0a96 0x2724471885081c7 0x157a136c00907ce))) (q (q (w 0x2104004434b8d62 0x1a1c426867e8733 0xfcc1cc87d10a9a 0x1164004847307de) (w 0xd54059826d0166 0x21044ec43998012 0x1c44c82e70732 0x1b142d943998012)) (q (w 0x51a1ecc95b0b16 0x7443f182e710ce 0x1ac3b980090fca 0x133c35787951376) (w 0x9b44de8725028f 0x32406589d3137e 0x74400383550166 0x1ac3b980090fca))))) (q (q (q (q (w 0x51c40140078732 0x1dcc3f281d1016e 0x9b41a5414780d6 0xd2e00480c90166) (w 0x1c521ccc8f70c2d 0x24542de8207016e 0x2419387c9091b 0x11543a587c8896b)) (q (w 0x27643eb81d1096a 0x12d600482e7064a 0x19022a6c33f0cd1 0x1ef42f445d9914a) (w 0x1e644e246b1918e 0x1ac44de885108e2 0x10e412b82810bb2 0x1c8c23687150876))) (q (q (w 0x1134103830f099a 0x2dc40184cf0d5e 0x1f8c3e8832f13a6 0x1f5c25a806b03a2) (w 0x95e00383990012 0x95c0a3826d1379 0x1f5c03581d1016e 0x1f8c3e8832f13a6)) (q (w 0x1c1cc84b50012 0x95e2a6865a800f 0x5fc39282af0905 0x16dc2b6858b0b82) (w 0x6740ab426d8b86 0xa6401980310dbe 0x6763e7847108ae 0xe6605b80bf0ad9)))) (q (q (q (w 0x11c400488230e7d 0x153411985ea8a9b 0xd844e2454d88e2 0x17ae00487c70bb3) (w 0x15342f582751385 0x1536003800913a2 0x17ae05988991005 0x11340b4838d116d)) (q (w 0x133c35c86af033a 0x1e4c2b6419d8996 0xcc018819d0bd6 0x1f1c3e7829900f2) (w 0x21444ae827708ae 0x32c06480b307d6 0x15343e883551132 0x1b32018c009000e))) (q (q (w 0x46c09f40ad815a 0xe4c1eb8177004e 0x1a642c2863b0d26 0x9e10385ed0c9a) (w 0x1e5433387ef0d21 0x1c8c357844d004e 0x133426784390876 0x2cc10385eb0e2a)) (q (w 0x1aca013c0090196 0x15b42e085bf02fe 0x115c05680270b86 0x226406580c905ce) (w 0x9e00487d104d2 0x20b4056c3610a61 0xb9c0038031004e 0x9e004854d06aa)))))))) (q (q (q (q (q (q (q (w 0x1a1c018c3eb1391 0x1a0c2de857f043a 0x1d7c308413f8cca 0xf4c08988d311ce) (w 0x130c39183eb08da 0x87426584cd0d42 0x162418d82070bd6 0x9c337869d0b8e)) (q (w 0x32c0648007027e 0x242a683551132 0x1a6c10e866c804f 0x256c21987891236) (w 0xf541c7876a833b 0x81c2a785c10b7e 0x12f20cec19d0d5a 0xa643a280330dba))) (q (q (w 0x1c1f5853d0f9e 0x226406480b3004e 0x1aec2c344398012 0x1f3c35a824b0b06) (w 0x21342a5874509aa 0x157c21c848f0f2a 0x32c44c82e7021a 0x1c00480b30192)) (q (w 0x1f6c0044439804e 0x10ec1cc819c8877 0x234444c87d7061e 0xd5408688b30f96) (w 0x1c00484391046 0x434089419d804e 0xfac23683d305ce 0x87426686a10e46)))) (q (q (q (w 0x16243bd82070bd6 0x32406585c7123a 0x19bc01380070012 0x4360ce869d0c52) (w 0x162405a81750df9 0x1f3c2e3843b0c22 0x1f2c3eb88d10d42 0x1a7408683551166)) (q (w 0x1c004819d0cde 0x32c3bd813e816b 0x43630f80090192 0x1f5c0e8803108cd) (w 0x179c0868355061e 0x2d4119868f0c3e 0x9e01380070012 0x32c2d088490afd))) (q (q (w 0x162a018c0090166 0x2fc2d340b5823e 0x2fc385410d8b0a 0x16ac2c486970c22) (w 0x4fe4108006823f 0x5d63c487050ad9 0x157c3a2899f00ed 0x276c3f0839907b2)) (q (w 0xfc43eb88d10502 0x4fc1b180070012 0x12b41a540779132 0xb9c3e8807706aa) (w 0x10c3e787c7027e 0x1c1f888f90532 0x18a203bc0091132 0x1f1c44c8077023e))))) (q (q (q (q (w 0xa6402180330f9e 0x1c1f8800911f2 0x47e021829a80ef 0x1c942bf413f87e2) (w 0x1e542a584d5027e 0x243445181d10cfe 0x1a3c30f89c90b42 0xdc407680f106e6)) (q (w 0x9c1f8807701e6 0x11c414a4027800e 0x2449487c9060a 0x1232003c027000e) (w 0x74425a83550192 0x1a3c30f85a11322 0x24003837106ee 0x3641c54007804e))) (q (q (w 0x197c19f866c804f 0x4fe0ba858880ef 0x5d610384330d59 0x220cec17f0815) (w 0x1ef2003c00705d6 0x2fc002421d840e 0x3b40ee8750860b 0x87431d41dd81e6)) (q (w 0x1a19fc5b30c72 0x1c92003c00905da 0xa7c0ce434b8906 0x2754003419d800e) (w 0x1c3f182c48717 0x5fc1a542c58012 0x26fa1a5c007053e 0x1c004834b058e)))) (q (q (q (w 0x1ac3b981d10fc6 0x1f9412b82c5137a 0x1a12bc00905da 0x95c162c0090fb2) (w 0x15fc0e8834a858f 0x1a3c30f86830d0e 0x95c16082bf058e 0xb12163c0070012)) (q (w 0x95e12b82c70b42 0x1a2163c09109ed 0x203a034c007053e 0x132412b43d98252) (w 0xd4e1a9800684af 0x115412187c90471 0x102e12b80070012 0x2416487c91105))) (q (q (w 0x2ec38242c9800e 0xc9c16585c30b0a 0x1c004830f0646 0x153c04480a68873) (w 0x9fc08688a903ee 0x10e417387d10596 0x1a8434f81cd1236 0x1c00482c90c4a)) (q (w 0x29e1a982570816 0x18d4086c45d0155 0x2fc45486c503ee 0xb3448a857f0b42) (w 0x1a1c46b89910c06 0x3b41bb80f10d1e 0xd4c05380f306e2 0x29e12b80070012)))))) (q (q (q (q (q (w 0x16a2164c0951141 0x10e62c3869b0696 0x7f421dc17f0ae9 0x1c8c3aa84690f86) (w 0x10cc22585410a8e 0x112e1ea8007053e 0x112c2c4834b0b55 0x2fc362444b9132)) (q (w 0x16942c186390866 0xb2c21c844b0d3a 0x2422e889905ce 0x1a72225c257000e) (w 0x4fc382834b0866 0x22641cc826d0872 0xc8c19382cb0fae 0x95c0038009061e))) (q (q (w 0x8e420580a707fa 0x102c2258257000e 0x1af42f2413f814e 0x8cc16780090196) (w 0x29c1fe813f045e 0xb14053c257000e 0x2c404a88fc827f 0xc40348607009a)) (q (w 0x180c451867f06b2 0x1a0c343857f1322 0x3c41b9868f0c3e 0x3cc1b880ed06ee) (w 0x29c15f82c1027e 0xbb412b80070012 0x1a1c11b40318012 0x2fc0ce89ba80d3)))) (q (q (q (w 0x220c0a389bc814f 0x1f8c018800906a6 0x21ac053413f93a6 0x1aa4165827d137e) (w 0x1c00482e70fa2 0x29e4de87e30062 0x2409f80c91106 0x26fa09fc06b0fc6)) (q (w 0xb9c45482cb017e 0x7443f180070012 0x1dc03581fd0ee6 0x27341c587e5027e) (w 0x270a03bc00905da 0x1164004883104aa 0x1dc09fc38b0062 0x16cc3ae863c828f))) (q (q (w 0xe6408b877d0c7e 0x1aa4165827d020a 0x1cc04482e70fa2 0x116400380090612) (w 0x51c1c580770062 0x144c246419d9132 0x116444c819d0d1e 0xe2c03b81470062)) (q (w 0x16844eb8030828f 0x1de2648077028e 0xc440583e7014d 0x51e04887f2814f) (w 0x1dc3f280a700d5 0x38c4de40a7827e 0x1c00482e709b2 0x1dcc03581d10fc6))))) (q (q (q (q (w 0x36a035c0a70fca 0x21dc0fa80e3825e 0xd44055803108b6 0x116c04a80070012) (w 0x116c18440ab8062 0x1ac05580950062 0x241768077014e 0x1ac410803080d7)) (q (w 0x152c26a87248063 0x15fc0e8886d103e 0x3b4078861f0b42 0x276403480f306e2) (w 0xafc15b82e70fa2 0x2403582bb0582 0x241768031000e 0x261cc80b4800f))) (q (q (w 0xc62ca80b70b65 0x982035c0070911 0x7f42f9407784ea 0x216a055c007014f) (w 0x263c33440b5800e 0x6cc3bd8216827f 0x16b4149419d83fa 0x6ce00384e309de)) (q (w 0x132c2a885ff0dcd 0x8e624481fd08e2 0x95e00380b3068d 0x15f40fe890b0aad) (w 0x1d62130c6790cee 0x2552136c2ab0652 0x132c26684ef0e46 0x76c4b386eb1126)))) (q (q (q (w 0x7f4330859911a2 0x195c32982ed05d6 0x1c18786550cb6 0xa3c2b7882e856f) (w 0x1c12684e309de 0xe7c0b480b48577 0x15f2162c471069a 0x14240d982a9018e)) (q (w 0x13a427580010476 0x1fc03e82d905aa 0x1c8c41782fb08d6 0x132c26684e309de) (w 0x7f41cf8169112a 0x19142ee826904f6 0xb1419983310ce2 0x11c420c830f049a))) (q (q (w 0x1c22982b705ba 0x5a430686188003 0xd34176839f0cde 0x1c23880010cc6) (w 0x169414089de8003 0xd3417687d10d3a 0x114c23886770d06 0x1cc41740018002)) (q (w 0x1ec396850080fb 0x13540ce407f80e6 0x1ee403f882f09ea 0x5cc42c419d816a) (w 0x6740308041083a 0xcdc14180b502d2 0x676003824d061e 0x11b40d9c6fb1125))))))) (q (q (q (q (q (q (w 0x16841ea81db03fa 0xcbc468806913b2 0xd3416e830f033a 0x6761a782eb05da) (w 0x76c2dc81b31189 0x19bc2cd88d107aa 0xc3c0ce86650cd6 0x29a0cec2eb05da)) (q (w 0x67434e85a503b6 0x1c229845705da 0x135438c8892833b 0x19e40fe87bd0ab6) (w 0xadc187819d0cee 0x16da000c00108a6 0xbac4688599016e 0x8e20cec6550cae))) (q (q (w 0x2dc2e041b3800e 0xbb444c81b28477 0x8e20d9c30f069a 0x6cc198827b0e32) (w 0x6ce00382dd061e 0x146a11cc00709e5 0x107401983d502e6 0x1ec03f80b10b86)) (q (w 0x20ba03fc00700e6 0x93403f82398472 0x2dc2dc407f8166 0x1a203fc07f0b36) (w 0x7f403f832f0aa6 0x1c17582dd061e 0x1694468823a80d3 0x1a617580690d06)))) (q (q (q (w 0x1e7c039894d0839 0x1544277875b105e 0x9840fe83d50f7a 0x1a433186770cf2) (w 0x2cc229830f0366 0x60038001033a 0x1c03d82010909 0x166203fc24d00d3)) (q (w 0x194c25181b38186 0x1c0cf423b82d2 0x268436f841c833f 0x1c05980b10066) (w 0xaa606185a484c3 0x98403987b3105e 0x1b6c23788430966 0xc3c0cf82f50e02))) (q (q (w 0xcc413d82330456 0x8ec00382dd0682 0x114c238839f02d2 0xb741a0833104f6) (w 0x6cc1a2419f8002 0x7f44c185590de6 0x222211dc0070367 0x17b434282d907ae)) (q (w 0x1ef43a9846d020e 0x128c0fe88cd1126 0x140c26a824d05f6 0x13ec39184f909de) (w 0x4fa130c007068a 0x1c3ff413f83fa 0xd0c15d84f8858b 0x1c059897b0556))))) (q (q (q (q (w 0xaac42e8558859f 0xb56003866b027e 0xb1416a82cf0551 0x114c187819f0476) (w 0xe425840018002 0x8ee13682ba833f 0xe7c0b4860d0c25 0xbb431f87cd08e2)) (q (w 0x18d417588d10062 0x156a136c00708ae 0x76c136833f1052 0x18fc2ca80310b66) (w 0xc3c17682eb11a2 0x9b622b863508a6 0x20ec11e80350101 0x1b8201ac007055a))) (q (q (w 0x10b401a857512a2 0x1c0422783610c6e 0x13bc17f806505ea 0xd1437f84f909c6) (w 0x18ac2e882dd061e 0x18e41368631049a 0x11c422983e30132 0x1c22b86350f9a)) (q (w 0xc0c063843a806b 0x13e431d823b0556 0x8ac4d18345006a 0x9b419983310c62) (w 0x18e431782dd061e 0x115c000862d08a6 0xb8c19b4001800e 0xd6434835f0502)))) (q (q (q (w 0x1ab426584310795 0x1cc2040c2011126 0x423940998e36 0x8ac11683308477) (w 0x52424883be847b 0x1d6c261824d023a 0xe43bc83468293 0x15f2136c007055a)) (q (w 0xaa64d9859d017e 0x1fda11dc3e70475 0x1c28e42bb8002 0xd7c14089b4859f) (w 0x130c04c430390d2 0x15a204cc4cb099a 0xa04427432384f6 0x1c8420e432984f6))) (q (q (w 0x170c4bb807e865f 0x15421a5c1df0d32 0x1b021a7c7bd0292 0x67415b4351800e) (w 0x2641ea8920833b 0x5cc44c86e7104a 0x10742ea834b03fa 0x674176830f0e42)) (q (w 0x1c1a08001006a 0x1c8c2ea813e8133 0x76c05b8803099a 0x264337859b0b72) (w 0xbb4000830f006a 0x4fe3a589128133 0x176204cc0010132 0x67617582ed109e)))))) (q (q (q (q (q (w 0x76c05b807b0101 0x20635085a70b86 0x107444c81731185 0x1764003847307e6) (w 0x2060ce82ed0102 0x16e40ed80b7014d 0xa04040866f0b36 0x418783370466)) (q (w 0x264176834d05ba 0x206000813f000e 0xbd204cc0010ba9 0x204053c23d05ba) (w 0x1c0d98654827f 0x6ce4c98678833b 0x6cc415883f0b4d 0x1c40a872308da))) (q (q (w 0x19e41a78676856f 0x524479897a85eb 0x1bda130c41904c2 0x169415581730186) (w 0x7f417a82610d32 0xb5616a866284c3 0x67416a8261065d 0xc0c09f84450e02)) (q (w 0x9ec1198001061e 0x1c04082dd0662 0x10a424389b6827f 0x1fdc2188503083a) (w 0x7f40618871068a 0x166432d819d04c3 0x109a0cec0070caa 0x154423582f58862)))) (q (q (q (w 0x52633b81fd0292 0x5240fe82f50675 0x6743fb841d06c2 0xada0a4c00706c2) (w 0x6740a4830f03fa 0x4040813f06c2 0x98416a4149861e 0x5242cd86630cd2)) (q (w 0x204000830f033a 0x4fe003813f06c2 0x135442f81cb0c2d 0x7f406183450a06) (w 0x52600386550b32 0x10740b987191185 0x1c2b386791246 0x9861f3839e833b))) (q (q (w 0x20342b3883f12f5 0xc3c0a4819d061e 0x5260008081027e 0x98420e81730cd5) (w 0x7f439981691246 0x5242cd86630186 0xcc413d8001061e 0x1c09f808105ba)) (q (w 0x194c155866a8103 0x5261268804827f 0x15720cec03f00bd 0x17540564261800e) (w 0x52215bc00105ba 0x1d6c29882d586ae 0x18e431d833f0aa2 0x22642f942f58c5a))))) (q (q (q (q (w 0x25c44b6432f800e 0xcbc003854f11b6 0x1c8403c8337067f 0xccc15b87ab0002) (w 0x163c0a3856a8683 0xe620a3c0b70176 0x162c28080910fe6 0xccc1a08147828e)) (q (w 0x404082b705ea 0x2b600080ad061e 0x262c3d08431087d 0x2b217ac24d102a) (w 0x1f42056c33305ce 0x41f383c30652 0x11bc0e688288653 0x16cc00386130683))) (q (q (w 0x20431f80810062 0x1ce419f80788063 0xccc19b828104ea 0xb9c01883290f56) (w 0xccc0568001006a 0xccc01881470f56 0x19bc1a086188063 0xd600380310b72)) (q (w 0x16e401a80b70b35 0x1c40a40318062 0x1e600382f4806b 0x15ca056c6fb1281) (w 0xc217ac58101f6 0x92018c33305da 0x1c2574025808e 0x4401b84788653)))) (q (q (q (w 0x13bc14782fb105e 0xab41a384f909c6 0x50a01bc007049a 0x268c31842fb8dc2) (w 0xcde1b0899c8667 0xbb418783330f45 0x15f219fc2b70102 0xd0600387190a4a)) (q (w 0x113c20b81850ffe 0xd840d0842f084e 0xaec187841d000e 0xcc4140827b0466) (w 0x2641b082e305da 0x1c00082b7067e 0x1b844a882a88133 0x1e3c105881903ea))) (q (q (w 0x21c04c80b30162 0xadc19f82ed0576 0x244a04cc0010062 0x29c196853106e2) (w 0x1f0a053c0010062 0x1bcc29387b10426 0x61615585210eb6 0x19e40a487650f79)) (q (w 0x21c01242138cee 0x3fe1fb80fe804b 0x11da13dc0010e41 0x5240b982ab030a) (w 0x18e431d8631083a 0x18020c2c0070c5a 0x185c2cc80c310e6 0xade00386550cba))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1130537111965614286),(1,1026919682631073931),(2,9664806928),(3,95),(4,10470162465),(7,120409141239978),(12,75566645222872955261149354),(15,133605361016971),(18,61057653761045744510402699),(19,130857387704458),(24,1094496220117319836),(26,416),(27,145656971797817566969107077688709546737681),(40,8892402625597872373936),(49,52174511276858908223245567086349860904),(51,1247046469598402444110914919839952431605977935049799202810015844524104),(52,3394610777814538207261),(53,413),(54,6936786507619185672332),(55,1384586),(59,1053963823470985419),(60,75566829352499734200934479),(62,12765845015779298992207),(63,32342160285471893740666909),(64,1094496220117319739),(70,75566276427611317466275979),(76,8966203115990731669710),(79,1035951066040360999),(81,137455598461154),(83,1117026313083502798),(84,8301994203254759858316),(85,3959881760),(86,1715933584462045216),(87,133605831172282),(90,3959816224),(103,1130531),(108,1368202),(109,1400970),(110,1360149213027319846),(111,1859722),(112,14905419600110310195234),(113,15772115115),(114,1417354),(115,1482890),(122,4464639043075850993704),(124,1441184319505956881),(126,986402128183541899),(127,1121523315976298665),(128,130857387704494),(129,15436415143),(130,9224462037722743783594),(134,120409141239968),(137,614091106047893552814687387848),(138,8560118009301033877543),(143,130855844044945),(144,247605539200129040543652315146),(145,2150183021712667094620374800023562),(146,2150183023526277184971203076702218),(152,837765199746654346),(153,1053937981860438154),(154,71939720181063231424790694),(159,8855419053355559501905),(160,9224444022772263690413),(161,75566497644411818020651146),(163,123707608760353),(164,13355951674954057736271),(165,619042563973584676605262274730),(173,584378731421040985658298343599),(174,132502896590993),(183,13577348635934796931113),(186,4464630030376152334365),(192,9150670557278186627245),(194,39881586512054134820526407659876474938),(195,2914855805465093472273),(197,131953275027600),(198,1914089222441615402),(199,1080963428250878096),(202,423364756406353958),(206,7674566190327542145160),(207,232756908816962640674497576977),(208,1121529913046163637),(209,229255959773244),(210,16241819827),(216,103915862720668),(217,1080992568462647392),(218,8117522243524672831628),(219,130853628919946),(221,1950089428668399654),(227,123617129618052973334986786),(231,113812004118673),(234,175929981050912),(236,1441218403963764753),(238,2040037),(245,9187564047074940698790),(252,1711431637256331309),(255,1414162722278776874),(265,4868357728518248352369821824442428),(270,1711429987989159965),(276,14794739153262386675778),(284,481935743771074586),(285,8966203116540487483598),(286,123160135155913),(290,74962293218737005958398120),(291,133606435250377),(299,1585355586030764112),(303,129207314636939),(304,4026925088),(305,71032730812578761746538634),(306,9224425999577929433226),(307,71939720325195461930631306),(309,1630361895557636173),(310,29319845682389375690997777),(312,297137347494716228791800496162),(317,8966158072847430959279),(328,16779190479),(340,15033565217),(347,8855446074952988082223),(350,8892402625597872398538),(354,6510313504),(355,131953945960560),(356,14765744315),(357,1026944424327389329),(359,463901001343385614),(361,1522266157712302098),(362,13356465088610716835919),(367,75264524673638461141811372),(369,1126033512673812693),(370,9187577558973266985128),(376,9187564041576979857568),(377,136904500322508),(378,1035907082286850064),(381,9224425981983595905162),(382,940939013525358918276846411805),(385,619043470557241895489472512206),(386,79174098493465),(389,9224362949183079407755),(399,14942313113000029519938),(401,1085498366912733360),(404,303),(407,16643489824),(409,123157785034785),(410,34156139337732942140399648),(411,9224489063168731824349),(413,63778184716348),(414,1585320400450560032),(416,1008885487811026976),(424,53332488618016),(429,549957784193497929607120731413282958934050),(430,16242262243),(432,15705358563),(433,16242229475),(434,129207314849999),(446,487304290122605574901487157182466651111458),(457,2454431560583041301546289728946210),(458,1053937981860438171),(461,62476170260689030679343860028145205314),(462,1121530463808970936),(463,1085498366912757936),(465,132506654728361),(468,9187564047075141615785),(470,106393515834324199324500000),(471,614091106047884545611942690984),(472,74962256325246109626417352),(480,1085496716772638891),(482,114363102257291),(483,619041959436878880846095171756),(488,9224430507025579237546),(492,8486434621845341847691),(498,16309379247),(514,1657386792460812368),(526,11677712430),(527,1666398390298886226),(538,1085497268340654256),(542,13724918087124272185396),(544,16443654324),(545,13892706350),(552,8929151952371149709393),(560,522480785271013458),(567,3539038),(570,14351864145614343323654),(573,14315123789751604543522),(574,3579078221850168655901),(575,15089887040847405711394),(576,51680805052466),(578,232760536037143348928926007322),(579,3547451),(580,3383390),(585,3186971),(586,1080992567254687822),(587,3547421),(588,2271889873848535090615370251567138),(589,16175161563),(590,1085496717980950733),(591,3187043),(592,15973703867),(593,436899195593818144),(594,508960090515693600),(595,14942313105852063088706),(596,981863890114289680),(601,3547439),(603,3383607),(604,136905372786914),(605,12987016787981838319633),(607,9150675058121249792105),(608,3547447),(609,3383611),(610,3416379),(618,3547457),(619,1130563),(620,1085492869623087313),(621,1130597),(622,15436169318),(623,16241475698),(624,15052993570294320398402),(625,3383631),(626,3481935),(627,3514703),(628,34458075586179676921987090),(631,3383643),(632,481935743771099215),(635,16107257968),(638,36574286124868480226754592),(639,4243174508307478405146),(642,15704604778),(643,132506252443793),(645,87971266175115),(646,3449191),(647,3481959),(648,1040428282691272873),(651,508958438899179552),(652,2974017),(655,3481963),(657,3800452647788931833870),(658,423369154452783121),(660,75264635363109004216041653),(662,508965588073840688),(663,508965588745044048),(665,3088755),(666,3416435),(667,3449203),(668,2434178864865653283477311055216692),(673,36574286124868479421448224),(674,1414180314733232157),(676,16309428459),(679,131951865233469),(682,1441184320109936669),(686,51681073430560),(688,544998783139414076),(689,3440734),(690,3473502),(691,16779190507),(696,11437499272096421175334),(711,1130520),(727,15369625702),(740,123155772080189),(741,3948026603128125538351),(743,15369437304),(745,12483379258),(746,16779190503),(747,13825556558),(749,14630862938),(751,15033516128),(753,175933739204640),(759,8892402628897749467340),(763,16644128888),(765,51681006338090),(768,11806425144171730042905),(770,120409074057386),(772,1657386792527724561),(773,792729753094520974),(774,544987235649716256),(850,1842027227269890082),(851,12322934001327489499206),(853,7464483873659977164725422817943655),(854,522468138336845856),(855,3449209),(859,508965588342390826),(860,3383599),(862,120407261847691),(863,66528238878776),(865,53332622835744),(867,4243233078744483151910),(868,66527433572408),(869,3984920108318981578781),(871,4169446089253156413457),(872,1058448728514674830),(873,11142297321521979711530),(874,170427993604121),(875,1441214006924009504),(876,8855419025868775497821),(877,3506270),(880,1466506),(881,1071980420265025678),(882,71939498793112749145948328),(883,175925820325936),(884,1130536013192077488),(886,15772377263),(887,4280081525947624816672),(888,16778911919),(889,3514721),(890,2892097),(891,3579078221850168655904),(892,3449143),(897,102265118744634),(899,119856364732494),(900,1053944571010342955),(902,123154899664974),(903,1026944424327389391),(904,116561924391050),(905,846779546363838618),(907,1126003273486385291),(908,15033172025),(910,1130550),(911,1085464278964977830),(912,16779108527),(913,3416445),(915,136354475016249),(916,113812004143243),(917,1071970522580246698),(918,96218006110347),(919,137455262802098),(920,15385710590983217578044),(922,119857237205085),(923,12550627418),(924,1062978718233223343),(925,71939720181062681064751242),(926,2892111),(929,1089973374874959933),(931,128653330300989),(932,8634085096041432768608),(934,1071959527463968907),(935,119852807692343),(936,16711983288),(938,3481969),(939,123159933321309),(940,1080977169931051089),(941,3383659),(944,1441182670238515217),(945,1035947767102824487),(947,8412728721890547925152),(948,8634116679520659046607),(950,226503422312480),(951,616566985867583821208428699680),(952,123155704971322),(954,11142315338119445266446),(955,247606446115881703097323814922),(957,16643465271),(959,9150639005139001606187),(960,827014676003563426205791600654),(961,11745222672),(962,12550791339),(963,1414189110826254383),(965,13208332681418425950255),(966,752131377562124313),(967,1126003273486303386),(968,75566645434563580304900235),(969,11806461172968749006865),(971,13651108582383788974135),(972,16175194339),(973,1071952929991499918),(974,11585073225236054728730),(976,3416427),(977,1008908577286864928),(978,1035891143395270710),(979,1396179110363332663),(980,130857656082639),(982,1085498366039531625),(983,1013429776415981724),(984,12987016787981905813536),(986,1121528814205984944),(987,1558298803491651610),(988,131953073455153),(989,131951059410991),(990,1711429987989159996),(991,123708816728209),(992,133605361270938),(993,1657386792460615728),(994,127007486197902),(995,127007553347786),(996,1026944424931451080),(997,125359158288584),(998,15302631633),(1000,15302664396),(1001,123709823778973),(1002,1071953480082866191),(1005,123708951314577),(1006,619041052373507220360624717962),(1007,132506252337354),(1011,8539513486603704060704792282325030),(1012,123709823721632),(1013,74962293209714411527602344),(1014,423371354281426970),(1016,123705394077838),(1017,123705394077835),(1018,6510313497),(1019,16779190447),(1020,129207314809039),(1021,137453651992730),(1022,66528171769912),(1024,9224426000128558088396),(1025,175925618802717),(1026,1630365194696540234),(1027,9187564047074940551344),(1028,931027632500577751654765690905),(1029,16309403835),(1030,6510305312),(1031,1035941725494132878),(1032,13577312604388663763017),(1033,120407261945998),(1035,53332622442525),(1037,63778922938460),(1038,226507180834876),(1040,16309379279),(1043,1121528814205984976),(1046,16779108559),(1047,12765628834750780792858),(1048,133605428519114),(1049,16779141351),(1050,238047958810662),(1051,34155733486838174024327200),(1052,53332622934096),(1053,100948885029553636389298190),(1054,544999334170386526),(1055,62128917282895),(1056,129207717552333),(1057,3514715),(1058,16309379303),(1059,8117414157133615824923),(1061,120410080764043),(1062,4464621029224211669024),(1065,129207918928091),(1066,145657470096019569166547312004427082432546),(1067,1008926173768532061),(1071,1441205211099496473),(1072,125359426347153),(1073,16175161531),(1078,1117024664487215311),(1079,4464621025928226996256),(1082,4464548966684787441689),(1084,9224462010780950544538),(1085,1126032960300335258),(1086,226503153811488),(1087,8892357587952868163744),(1088,94909679945352030903042107),(1089,1085492869623152800),(1090,1121521666642026703),(1091,111838699131638170830815314),(1093,15772475611),(1094,10738679823),(1095,16711975116),(1096,8892389116998885998797),(1097,175925820325920),(1098,175925820260384),(1099,6510305305),(1100,2031673),(1101,9224453029423641903278),(1102,136905506644149),(1103,113809990828177),(1105,127558852821199),(1107,120960977428637),(1109,132506722296034),(1110,1071971074416402571),(1111,98967590600728),(1112,15089945614031377539106),(1114,129206576603341),(1116,1121528813870399695),(1117,8892402628896138821737),(1118,436900844592824345),(1119,74962367014719950363066568),(1120,9224430485583491883162),(1123,299615645683329272013247643682),(1124,10537361462),(1125,9224430485583491711115),(1127,14315123789751940145186),(1128,1026944424931295389),(1129,133606837903547),(1130,14905419600110645796898),(1131,1116991675178483769),(1132,10469482550),(1134,1058449279075868826),(1135,43524908584347950702313519),(1136,1071970524325077131),(1138,123705595478158),(1139,13960339631),(1140,12550627382),(1141,15638249639),(1142,1080977166776803382),(1143,16443654323),(1144,125359426871515),(1146,1950085030084952078),(1149,127008761307310),(1151,423370803787333661),(1152,103915862761628),(1153,132507124932784),(1154,96218006134923),(1155,16309403867),(1156,1071971074416435345),(1157,8265069165717538734161),(1159,13355924648408021327914),(1160,132506923262127),(1161,125359426871453),(1163,9150675030637351862389),(1164,8929151952371149840465),(1167,1089990967061004381),(1169,16779141295),(1170,136347294523446),(1173,1058449279075877039),(1174,990912328102273181),(1175,15772475579),(1176,8781713157805590405290),(1177,75566719235055623102406826),(1178,927840490828922958),(1179,1035941169227751463),(1180,8265123242997524987979),(1181,810742502202146832),(1182,1035926881885814886),(1183,1360181098931675174),(1184,1441214007192444960),(1185,1010195646232350740450671951938),(1186,1630397080600928330),(1187,2434178864865948503441732438204450),(1188,15052993577442286829634),(1189,1126023614518747293),(1190,96218006110353),(1191,1914089222441812010),(1192,10537279627),(1193,9224457533571481575594),(1194,7708172336237054321208571025776666),(1195,9187505493131415257245),(1196,1121521666642026641),(1199,113260167282749),(1200,106393515834298360599412753),(1201,508958438966288416),(1202,1026919682631098536),(1203,8043708243427744768027),(1204,11806997156850347401248),(1205,247617327739620402908436430882),(1208,4464621024276342235168),(1209,136353266909241),(1210,1053962166686457949),(1211,8855491099955487432747),(1212,119853277429792),(1213,131948912320545),(1214,981883686357368922),(1215,927827291655610446),(1216,1080949679992872993),(1217,114856808354500720858873916),(1219,544997684231782456),(1220,13577312603838504894481),(1221,522479686363365468),(1222,8855139796093801996316),(1224,134156727894235),(1226,123155839590496),(1227,846779545692618803),(1228,981886983817895994),(1233,102261091418145),(1234,247613398103517356857493880866),(1235,11807006180546168946720),(1236,1126003273486303389),(1237,102814740201500),(1238,113813010899086),(1239,1126002723126460554),(1240,136351992471672),(1244,12483526717),(1248,13892968586),(1252,132507124932816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539076,get4 s2539076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c640a485190dad 0x169215dc6770cf2 0x243c31186990c02 0x140c27c84d50eb6) (w 0x45c05982bb068a 0x37c04581f300da 0x107415b800706ae 0xa0c44e82ed061e)) (q (w 0x6140038371111e 0x29c176827b06ae 0x20404c80010062 0x1d6441c406d861e) (w 0x84c00380df12a2 0x1b420e81f7056e 0x26401882ed06ae 0x1c13d80a7061e))) (q (q (w 0xf544d1833480db 0x18e431d8631083a 0x1ef2045c0070c5a 0x242c0cf40ad815a) (w 0x19dc33c857d049a 0x70c08a4185800e 0x1354259821b02a6 0x6143ac82570a06)) (q (w 0x45c0938965074a 0x62c3dd800b0dc2 0x31c0f881f30166 0x1c20e80870f1e) (w 0x1c0d0841d056e 0x2e11982ed061e 0x3dc0ab81a30955 0x1eec1d28431070e)))) (q (q (q (w 0xcc4a88003084e 0x10740d080b105f6 0x27410580a1000e 0x8cc045800b03ee) (w 0x9ec03682e30662 0xc3c05382ed047a 0x26401880810002 0x2e33289128007)) (q (w 0x2c036c83f0cc5 0xc329866b061e 0xcdc001c0990062 0xc3c03c400b8002) (w 0x1e631d862d0c72 0x92005c2ed0015 0x1b844d740258252 0x1dc04380250117))) (q (q (w 0xd8417183310506 0x404080790016 0x226c01880990006 0xe04c80010006) (w 0x194c187800b00d9 0xe00180990cd6 0x85c0b481f70031 0xa0413a87388017)) (q (w 0x960e687e68033 0x1b611982350661 0x24fa03bc2ed014d 0xf9c19183cd02d2) (w 0x1ec203cc2750502 0x3ec03c863b0666 0x18b41878923083a 0x13e400386370c62))))) (q (q (q (q (w 0x184c23784890966 0xc0c16e83310102 0x1c03b80010006 0x1ee4154855c80f3) (w 0xf3c0fb80df12a2 0x206003808703e6 0x26634980fb0c49 0x20da040c0e30101)) (q (w 0x20204ec0c30396 0x9d414080310476 0xb7419880790032 0x600180770002) (w 0x1832001c0070ac5 0x2c10d4019800e 0xc600384fc8017 0xd1203bc0070691))) (q (q (w 0x1c17f4079800e 0x29e00383468103 0xc02071c0070685 0x1c1474115800e) (w 0x54e003828c824f 0x1ff20c2c0070525 0x1c240418b800e 0x68600386be833f)) (q (w 0x1b6a0d1c00708dd 0x1c2b24213800e 0x8f600382fc8477 0x1dba12bc0070d95) (w 0x1c43a4275800e 0xa06003841c84f7 0x17ea141c0070d85 0x1c297428d800e)))) (q (q (q (w 0xa4e00386c6851f 0x150a15bc00708c1 0x1c45e42bb800e 0xb8e00388fe85bb) (w 0x1e0217ec0071079 0x1c40d42ff800e 0xc0e00385608603 0x1ada191c0070909)) (q (w 0x1c4aa4331800e 0xcde00385ca8667 0x145a19fc0070a59 0x1c0ca4343800e) (w 0xd160038522832b 0x1fb21a3c00712c1 0x1c4b84349800e 0xd3e00389628697))) (q (q (w 0x261a1a9c00709fd 0x1c4c54387800e 0xe66003883a8717 0x1b221d2c0070759) (w 0x1c40b43ad800e 0xf2e00385248787 0x12921e7c0070ddd 0x1c43743e3800e)) (q (w 0x102e220839c800f 0x104a20ec1630501 0x1c7a0a0c3df0282 0x31c40943df91d6) (w 0x10be37a8076885b 0x220a21cc7210501 0xc4c053443b873e 0x81c2e242a18542)))))) (q (q (q (q (q (w 0x10fe1f488068627 0x9c2217c42f0ec1 0xfc26f44418216 0x112e06185a8807f) (w 0xd52227c2950cbd 0x116c46544619226 0x9f408244678122 0x11be03584ca820b)) (q (w 0x1c8c01a4215842a 0x137c014819c88ef 0x1714468834d0492 0x16a405f8587016e) (w 0x1a2c059844b0cf6 0xa404280a4833b 0xd5416582e109be 0x2dc2c385c5033a))) (q (q (w 0x112c33d85a9017e 0x982014c68b0166 0x81c4a040a582d2 0x90e12187f8833b) (w 0xe62124c45b1181 0xb8615680a70e7a 0x6c448080e90c15 0x32c16583548363)) (q (w 0xe6626c840e869b 0x16ea225c06b10f9 0x1db223cc6310aaa 0x2fc1e5448180d6) (w 0x121629b80028907 0x8ea244c31b0e61 0xc5403c418d831a 0x123e28f823a891b)))) (q (q (q (w 0x12461ea806b1039 0x6fa252c10302c1 0x2a255c1a30982 0x1da005c12b07e6) (w 0x5fc4c444ad8556 0x4260848498895f 0x7ba0c6c24d0319 0x68a0f7c1f1072a)) (q (w 0x82437241bb8376 0x11dc23641f18416 0x82e05982608413 0xe56265853f1011) (w 0x11b615382a309c1 0x40e0b3879b0205 0x82205dc0bb05c5 0x10cc180420983fa))) (q (q (w 0x7a619981e88603 0x24c2199c46f1005 0x123c1df449987e6 0x1034011860a8963) (w 0xf1445187c50746 0x4bc43c43a3808e 0x20d40d143c588ce 0x8941dc864a88cf)) (q (w 0xb6c21e44b58442 0x15440fe820908d2 0x4b41e8443d80d6 0x9643c843d184ba) (w 0x132606487e8897b 0xe7a097c12f0e2d 0x1d2433a439f8f9a 0x13ce0b987c2899f))))) (q (q (q (q (w 0x41227ec7bf05e5 0xfa40f5410584e6 0x1d64485867883d7 0x14063dd826089ff) (w 0x112a281c2070ad9 0x4ac24c450982e6 0x144e35780028933 0xa6a220c2410881)) (q (w 0xaf2139c29d04e6 0x5cc4bb429d87d6 0x145e1188890857b 0x1caa28cc0911355) (w 0x116c097451b87f2 0x14761fc88e0825f 0x1fa185c45d0615 0xf9c0a0407f8636))) (q (q (w 0xe7e481839e8283 0x99a089c9c90225 0x34c091426787f2 0x4261b581088247) (w 0xbea1b5c3f10979 0x116c00542fb88ae 0x12f622c87dc8017 0xf12205c0ef0815)) (q (w 0x5ac08443c588b6 0xc60e880308213 0x1faa0a2c1450489 0x3a43e882eb07c2) (w 0xe42c2424581e2 0x14860e5848087c3 0x148e2ca81db0c7d 0x195433b81b30319)))) (q (q (q (w 0x73435045258cc6 0x3ec0dd452d8c4a 0x224a0ddc5a30b26 0x5fc130452f839a) (w 0x185c16e85988a63 0x150618a86528a7b 0x1f6a2a1c4570de1 0xb063d782c10ece)) (q (w 0x44a046c25b0119 0xaac31d425b85d6 0x1dc15289488a8f 0x4dc091407780f2) (w 0x560f381e5002a 0x1ef2091c4770439 0x8040f4413788ee 0x7a6103830283cf))) (q (q (w 0xd22089c3eb0225 0xabc304421d823a 0x11de0b984088693 0x9f63da827d087d) (w 0x152e2d5877b10bd 0x65426581b90dcd 0x7f408e806b066e 0x162c05e859c8a9b)) (q (w 0x30c05b85ba817b 0xd6431b4553817a 0x1e9431145558c72 0x1566026880e8aaf) (w 0x8da2adc11d0da5 0x1f4a121c3650486 0x1b84124455d91a2 0x147612e851c8493))))))) (q (q (q (q (q (q (w 0x157e15680c10505 0x19e433b84cf1009 0x158610385be899f 0x19e22b1c7b90895) (w 0xf322b2c6310686 0x9761f8825d115a 0x822025c04b07b1 0xf3605a83510802)) (q (w 0xd6a0c7c0eb031d 0x52c1e441a7834e 0xd6e37a88928297 0xfa4481827d111d) (w 0xf26139823684fb 0xa543b482470f95 0x114c4a942478002 0x104c0ad813087b3))) (q (q (w 0xf6412883dd0282 0x4c615c83eb08a6 0x25320a0c5af0791 0xa7c3d643c98196) (w 0xfc618a835087b3 0x5161f6814507bd 0x106c1efc53b0879 0x7fc1dd828d1162)) (q (w 0x121c11d851f07aa 0x10060fe84910346 0x101a1efc8b107bd 0xa34200841b0a72) (w 0x147c3aa81ff0776 0xb6c0d184870476 0x82413781fd0922 0x90442a41ff87aa)))) (q (q (q (w 0x101c0e4826f03fe 0x8ec3aa86e7067e 0x124416d81a309aa 0x7fe1ea820903fa) (w 0xedc0a9886d0cc1 0x19416943b789ce 0xedc211880505f2 0x138411f83910d2e)) (q (w 0x147c109868d0ca2 0xff401a85350476 0x8240fe849105b6 0x196276863f07aa) (w 0x89c135835904e1 0x8ec28f840300ca 0xf541ef88b10412 0x5f42fa81790c7e))) (q (q (w 0x146c33040658d1a 0xd74032828f08da 0x45c20c819b0f3a 0x100445883df0502) (w 0x17d40ff816902e6 0x68c243868d0ca2 0x8240fe849105b6 0x19631f869d07aa)) (q (w 0x1940e281930379 0x19631f81a30982 0x5840c9c0f70381 0x68c260862902d2) (w 0x2cc446812682c3 0x5fc1a48261076a 0x8ec2728755055e 0x2cc3bd8480837b))))) (q (q (q (q (w 0x19840de8589129a 0xfb435081170a36 0x45c02081630c52 0x5a4105894c837b) (w 0x1cc34e8589037a 0x6f63bf863f03c2 0x171c06288e50cf9 0x17da05dc0bb04c2)) (q (w 0x58205dc0bb008e 0x2ec0bf86a107da 0x1cc3bf8117037a 0x2ee31f81e103c6) (w 0x8e20b0c17f0895 0x5520dec66d123e 0x73425541e18652 0x12fc1c2862701ee))) (q (q (w 0xecc1ae828f071a 0x21842e241e38d46 0x89e4a884de83ff 0xe2c03a82d909d1) (w 0x171448f81bd09e2 0x246417b8689044e 0x1d614382a3054e 0x11fc35281d30901)) (q (w 0x1a8a0dec6890be2 0x1a8a113c2ed072a 0x171440181db05da 0x68c26a80b30192) (w 0x24cc49541db8b52 0x116c09583f30296 0xbc419282f28297 0x11641b584bc847f)))) (q (q (q (w 0x9c622e829084d7 0x224c0e5821100c5 0x1354344816b02da 0x1a6c08e81a3090e) (w 0x68c26a88950c1e 0x6f403b428f8186 0x6f606186890c9e 0x1bcc0de82710cbd)) (q (w 0x183c0b6816b0426 0x189a0dec28f0c7a 0x16a40de827185ba 0x5cc13841bd8936) (w 0x16a430781bd0d3e 0x16a444b866c837b 0xa9427041bd837a 0xa8416282830622))) (q (q (w 0x112a138c2130de6 0x183a0ebc16d03ae 0x72c313428f8796 0x161c05f828f0543) (w 0x142434f428f8b52 0xa9e166811e8547 0x10ea169c0290895 0xb660de867b0d16)) (q (w 0x33417bc3330b89 0xf9c169816905b2 0x6f433d8029059a 0xa430782a3051e) (w 0x16a2066c5a90542 0xfc058428f8542 0x141c187882f00e6 0x14242c3869f0196)))))) (q (q (q (q (q (w 0x1354014828f0ec2 0x1a6c10988430346 0x6f433d80cd0c1e 0x1a7c1f582a6819b) (w 0xa43b085090b0e 0x68c26a81bd0cf6 0x33432f82a10c1e 0x1d0a066c5a90cda)) (q (w 0x32c283810d064e 0x12042c3869f03ee 0x33414787610a12 0x13540de867b0052) (w 0x1232066c60f0346 0xa7c141410d8de6 0xa860e585a8837b 0x189a151c04d0199))) (q (q (w 0x7f424082a7839a 0x43c09a42d38c7a 0x8c13340e981d2 0x6b4240410f935a) (w 0x4d645886a50922 0xa4066800b134d 0x1a940e684808017 0x99e0148282835b)) (q (w 0x23740f989450d35 0x24b422e808f0496 0xb14336830f08ca 0x22542e2863d101a) (w 0x1ac26580cd040e 0x9840fb823b0a3e 0xa2422742d98052 0x2422144c24b053e)))) (q (q (q (w 0xad432f858707f2 0xbe614f80cd0556 0xacc070831f0589 0xa8c14d42b382ee) (w 0x99c14f80cd07da 0xf041de869a8547 0xa2401f8163022e 0x104c1e9823b0a3e)) (q (w 0xb640b480cd07da 0x99c1518451053e 0x3dc020816482c7 0xa8c228816306fe) (w 0x10fc20a8695071a 0x99c14f80030a1a 0x3341f682d902d2 0x7540ec82b282c7))) (q (q (w 0x6fa0ecc06b0996 0x3dc3138289839a 0xc37c803f02ca 0x161c06683ed02d2) (w 0xb640b186a303b2 0x193c344802904ce 0xbe434f403f8be2 0x1c8201fc267007e)) (q (w 0xa3c225416388b6 0x1a8a0ecc1690052 0x19ec01482ed0032 0x7443134267807e) (w 0x1ba4351838d075a 0x1a2c3e882ed0b52 0xfc33d872103b2 0xb4c35141d1819a))))) (q (q (q (q (w 0xfc33d802905da 0xa3e066872108b6 0x1c8c3de89130625 0xc3c147869b006a) (w 0x1a7c01f867b0d16 0xa417b428f83a2 0x19ec17686a3054e 0x1d432f42a3807e)) (q (w 0xd7434d886d03c6 0x74434f80cd07ee 0x1d601f867b05da 0x4ac495851103e1) (w 0xfdc453866d00ea 0x1a2c14781d9019a 0xbb435182d30546 0x1d601f867b0052))) (q (q (w 0x5fc25f89590b0d 0x19ec345833f080a 0x4ae14f8075007e 0x1f3409588830d3d) (w 0x1a6c01f867b0d16 0x19ec0ed806b0a4e 0x89c2d4412b807e 0xfb4095802900d6)) (q (w 0x74601f867b019a 0xc3c46881230b89 0x1a6c01f867b0d16 0x161a091c1d10d3e) (w 0xd54133817f0196 0x4ac01f867b0246 0x7fa091c1d10d3e 0x1a2c2d481cb1006)))) (q (q (q (w 0x132c01f867b0052 0xa84225412b80d6 0xa4095858702fe 0x5a40a283ae8257) (w 0xe9c1d586a30032 0x1a7c1f684d90bde 0xa4066868b0256 0x8ac03a803f0cf6)) (q (w 0x2a014c123045a 0xa403584cb0542 0xfd41c4400b8c4e 0xfe21982fc8053) (w 0x16642d088b50fa1 0xfe40b9828080eb 0x22641c340cd852a 0x169a091c2ed0b56))) (q (q (w 0xbb413b81230226 0x166438787d105d6 0x44e2d182e70b42 0x4ae08987df0b31) (w 0xe3c1ea80cd080d 0x149c089812b0b4e 0x16842cc870f00d6 0x16ac2d185a505ce)) (q (w 0x94c2c740cd85da 0xb9c38780cd0f8e 0x1d42d087d10b32 0xb9c2d085990e1e) (w 0x2cc29586aa80eb 0x226407d884d004a 0xa042d5838f0b26 0xbb42d087d107ca)))))))) (q (q (q (q (q (q (q (w 0x1d4143800108a6 0x962d185a110a6 0x942d5803f0015 0x96a012c2ed0b46) (w 0x169c1f384d907ba 0x16843e882ed004a 0x144c223402585ce 0x16ac422800b0866)) (q (w 0x1f4428b838d05da 0x221a01fc0250b42 0x231c23d82d1093e 0x2692066c433027a) (w 0x6ac06683010632 0x14dc2cf85970b1a 0x3361cb810b0006 0xf6c46384a7034d))) (q (q (w 0x33423584690632 0x10cc2cf85970b1a 0xc29b806b0aa2 0x166a066c3970216) (w 0x14fc22380cd1082 0x2c219818b00d6 0xecc2d087d104d2 0xbb42d5802506f2)) (q (w 0x168445f803f0b4e 0xfc01282eb05da 0xc640e38942804b 0x3d41c581a1088e) (w 0x14fc0a4818d0232 0x1ac29383d502de 0x163a01fc23b0a3e 0x1f4417587c90616)))) (q (q (q (w 0xfc2c940cd8b42 0x16442d380cd0b36 0x1634239872107d2 0xbb42d5859f0b2e) (w 0x1d42d087d104d2 0xfe1bc80250b4a 0x14fc223838d0705 0x2c1ae843300d6)) (q (w 0x16ac01f847108ae 0xe6201fc02505da 0xe342d383d307d2 0x1684223849108d2) (w 0x10cc440800a819b 0x16ac17380cd0862 0x16843e4859505da 0x14fc0d1848705d6))) (q (q (w 0x169401f806b0aa2 0xfc2ca81fd004a 0x3d61fe83b0819b 0x61c2c588610ad5) (w 0x1d42d0811d00fe 0x1fe0fe80250b4a 0x13d420984d50bc5 0x95c03d808107a6)) (q (w 0x162a040c1fd0636 0x220c05980810aba 0x93401f859505d6 0x169403a80cd0b36) (w 0xb9c26c83e9004a 0x80418141138b42 0x91c2c5800b0257 0x1364089830f11a2))))) (q (q (q (q (w 0xb9c17585a107d2 0xfc2ca82ed0b56 0x147c16a4113819a 0xa041fb823b01ea) (w 0x162c430856b0d9e 0x44c2d383d504ae 0x1654066859b049a 0xbb417585a1007e)) (q (w 0xfe03a80250b4a 0x169c01f81230b45 0x7f416b846a819b 0x7e421081970726) (w 0x14fc2a88537088e 0x10cc0358003056e 0x165c2c6800b06b2 0x3d62d585a304d2))) (q (q (w 0x96c089c3ed0501 0x11a403183d3023a 0x42c0fc81cd03fa 0x10642cf81a1088e) (w 0x33417384d901ea 0x68c24385a10fa2 0x165403585510a7e 0x16ac01f80250b4a)) (q (w 0x3a420a412385da 0xa0412283ed075e 0x2cc44a807f02d2 0x26442cd80011106) (w 0x68c26a81230862 0x165407a8361050e 0xfc06682e709b2 0x1f4401285a500ea)))) (q (q (q (w 0x68203ac2ed0b42 0x1fe17685ab1132 0x6442c888990375 0x2c22b84290fee) (w 0x1d403f84310866 0x9401f8361019a 0x7a2012c2ed0b56 0x5fc2b5403f8636)) (q (w 0x1fe04280da80eb 0x2f4066c9510b1d 0x53c0f240bd8552 0x2a074c19b0ae2) (w 0x13644ab40f58a92 0x115c0054123865a 0x516469800a827b 0x5261f582bf0531))) (q (q (w 0x5be49a890f12f9 0x260a0c3c8450015 0x71400a418d92be 0x24da00ac1070336) (w 0x19720cbc2f50072 0x115400541a787c2 0x6ee213800a8357 0x2a0e3c42b0015)) (q (w 0xd7c00541d188a6 0x76e20c835c83b3 0x6920f1c4250015 0x106422f41a58832) (w 0x7c63e0800a83d3 0x2a0fcc41906c5 0x208400541ff9016 0x2be057800a8403)))))) (q (q (q (q (q (w 0x2a113c9070015 0x106448b422d9322 0x7e00f800a848b 0x2a123c3e50015) (w 0x20c400540018002 0x95e17d800a84a7 0x23ba12dc4190815 0x10641e242678832)) (q (w 0xa3e244800a84ef 0x21ea082c4190209 0x1cbc00542958832 0xa862a1800a8533) (w 0x2a051c0a30015 0x1d5c162400b8262 0xa8e49c84ce8263 0x1464039831b0471))) (q (q (w 0x98c28285d70e6e 0x24406f80951382 0x86c02b80708473 0xcc3c18127017e) (w 0x6dc2c789c10bae 0x132c238858f0396 0x84c273806b0916 0x15e4e085d7049a)) (q (w 0x8e402b80db0529 0x1e1422e829480af 0x15e11c80570bb6 0x8e402b813d0115) (w 0x15c124850480af 0x7340ba40578472 0xa0c15684a880e3 0x5d6406859c8117)))) (q (q (q (w 0x29202bc0570e39 0x14c431240a58166 0xc37c81c10ae6 0x1fdc052815f01ee) (w 0x2cc02381b112a2 0x7dc0fa81910e5a 0x8e402b812903e6 0x8e4105872c814b)) (q (w 0x294238874d02d2 0x67c46c415f80ae 0x23940c7839d1132 0x11c43a681030792) (w 0x4f41338191008e 0x7b438981af014a 0x15c094815f03ee 0xdc30b41af8472))) (q (q (w 0x25440c785730746 0x186c10383150b62 0x18542e686230c32 0x117439680b303be) (w 0x11c23881030e9a 0x29409e845b03b6 0x8e40af81f70e26 0x119c0d780570252)) (q (w 0x57c0fb81ed0322 0x294238816701ee 0x8e402b8129008e 0x1ec18d81e6806f) (w 0x11c096810280af 0xa7c05340a587e6 0x2704011851a8207 0x253a094c04d0f8a))))) (q (q (q (q (w 0x101a096c23b06b2 0x2f20afc4090882 0x59e4ca80bd8186 0x18ec31883e30c59) (w 0x6be1f18616831f 0x3042b989510e39 0x6c644c818a8183 0x2e41e141e78c52)) (q (w 0x16c417685930c36 0xc8409540b983ce 0x6c622281b08257 0x6c60d882ed0c51) (w 0xb9c11b827f0369 0x22419384c906aa 0x6742d841f58192 0x2dc2c9420b8c4a))) (q (q (w 0x2cc1aa42378b62 0x71e0c881c68473 0x8dc124c61f10c1 0x98c05f857284c7) (w 0x30430d42638b26 0x3062c9823704c6 0x17e211bc6130156 0x3040d882a10796)) (q (w 0x92444c82370ae6 0x30444c83ca846f 0x9242b989230bf2 0x1182124c1b103a2) (w 0x84c27382ff053e 0x187c30c80c90492 0x8de30f81f5046e 0xcc06488c90161)))) (q (q (q (w 0x52a11bc2ed046e 0x42c4b5414b83b2 0x2ee05d81e48493 0x11e20f2c16d06f9) (w 0x1bcc05342638e4e 0x2dc2de427f89a6 0x8438e42a18b42 0x860d582530612)) (q (w 0xb120e3c431038d 0x23c430d830f0182 0x1882010c61f0042 0x1c72129c3d5025a) (w 0x1882046c61f011a 0x1c241ea812d0f8e 0x8ac04684590c46 0x2e4195892d0bf2))) (q (q (w 0x93c14e408d849e 0x111a127c61f0462 0x223c31489251176 0xfac00186af0c3e) (w 0x90e30f824f0486 0x1abc22382410735 0xc141826f063a 0x12e43148925058a)) (q (w 0x30430a861d06f2 0x76c31281b10c36 0x18940de82428483 0x90e0d8861b0182) (w 0x93e0f3861f111d 0x1864127808d035d 0x304141829f101a 0x155a046c1b10c36))))))) (q (q (q (q (q (q (w 0x93c1ab849d0482 0x6c430d880d0c32 0x6be04686250182 0x188c12080670c41) (w 0x14dc28681e7088a 0x6bc01a87a10006 0x8a4275831f0a2a 0x2341218617054a)) (q (w 0x1874141880d0c32 0x186c06082c5063a 0x185412782690362 0x9541ee828480cf) (w 0xab42b9802d00ce 0x23431282430c2e 0xa0c30c830f053e 0x2e4060880d058a))) (q (q (w 0xb612781b10c36 0x157c14f88e70c2d 0x30406385730506 0x6c401685930c36) (w 0x241438e40678172 0xb601680b900ce 0x85a033c2a90681 0xdc140408d839a)) (q (w 0x6be1ea812c8173 0x24ea0d8c1c30429 0x5a40b88417059a 0xdcc07880ed01e6) (w 0x79e0b9868706ea 0x5a40f381131205 0x70c3a888d68453 0x3c407680f30483)))) (q (q (q (w 0x68c26087a70487 0x1c42127c6350c3e 0x2fc043893b0fe6 0x79c00c85a1028e) (w 0x8bc12780370502 0x3cc07682350466 0x774347861f01e2 0x2544370829883bb)) (q (w 0x1fc305422f827a 0x79c14080410792 0x18d40fe821502d2 0x7740768243045e) (w 0x8a40bf868680ff 0x15fc2d080bf0896 0x200a03fc24300fe 0x16f40d184d50486))) (q (q (w 0x1fe03f82a100fe 0x7761b883770459 0x45c1df828b059d 0x7bc107808f052a) (w 0x3cc07d81a50526 0xd64140845d01e2 0x187c01a87a10d06 0xfa41f5893d0cae)) (q (w 0x3b40ee83e707da 0x23e25080f301e2 0x60c1f880c50afd 0xfb42078903053e) (w 0x1fc339837506e6 0x6fa047c08f0cca 0xa0430f81dd81f6 0x23e00186f9011e))))) (q (q (q (q (w 0xdc404788ab0cfd 0x3c4076824106e6 0x70c2e7408f81e6 0x15fc06280b483cf) (w 0xfb448181690306 0x23c31a807f0ce6 0x16f4409866483df 0x1a3c122812b0676)) (q (w 0x3b40fe807f0ce6 0x1d42095c0f301e2 0x4ae0fe812b0362 0x47419188470b79) (w 0x1a0c18a847d049a 0x6ac0e8866500da 0x7f403f86730256 0x1a0c2a6861e80db))) (q (q (w 0x16432b806d078e 0x624161805d00b6 0x103c481829f02d2 0x8341ba837306e2) (w 0x3c4076808f0c6a 0x1660f7828101e6 0x47414c81910519 0xc340b7405b8c6a)) (q (w 0x12c43d080730496 0x16c1ac8035043a 0xfac341893d023a 0x16423883e707d2) (w 0x18d40fe81ef0502 0x3c407980ed011e 0x19cc06185a080b3 0x2340f3405b80fe)))) (q (q (q (w 0x7f430f805b1126 0x17631a806b0996 0xf5409a88111291 0x19cc32385e106ce) (w 0x164343817d00fe 0xc541ea833480db 0x1fc1f18672811f 0x1a92076c0590d0e)) (q (w 0x98422584070216 0x17841b3806d1292 0x1ac29388110c8e 0x19cc02c868707aa) (w 0x195c2d782c500fe 0x1fc339805b01da 0xdd41b884990d06 0xb14339405d80ba))) (q (q (w 0x922036c05b00fe 0x119423b84070562 0x19cc32385e106ce 0x14241a7817300fe) (w 0xa04035852700b6 0x1b402c868700ba 0x16e284863a80b3 0x1762be84a9014d)) (q (w 0x223a036c05910c1 0x65c47a407f80b2 0x1f42076c1950346 0x16417940f180b2) (w 0x42e02c887e81e7 0xb2a095c0591109 0x1644ab413580b2 0x62602c829c82df)))))) (q (q (q (q (q (w 0x23420cbc0591225 0x1641a641b180b2 0x7be02c84fc83cf 0x8fa106c0590581) (w 0x164178422980b2 0x14602c8050845b 0x7d2091c0590245 0x16447841f580b2)) (q (w 0x8ac0d8810a80b3 0xb6c4a3410b8462 0x124409b848104c2 0x6c60fb834e826f) (w 0x884115c48f1009 0x89420f422f844a 0x47425842318446 0x18ac11282210502))) (q (q (w 0x45c3ea81848467 0x87c10984b109ce 0x8d61f482250442 0xf4c00c88270ca1) (w 0x54c25a829f00a6 0xd427387a1030a 0xecc110821f0426 0x8d40b481830aee)) (q (w 0x209c144865080a7 0x12d40a8829f07a6 0x13043d0818502a6 0x68c01a84b109ce) (w 0x894110821f0426 0x190402982810766 0x8c4299844c80a7 0x22e41c68651039a)))) (q (q (q (w 0x5140ed80531146 0x1e342cb41518766 0x103415f82a90052 0x4a447381690306) (w 0xa602981510466 0x7f444980151129 0x14e1b28188802b 0x4a611182250f2d)) (q (w 0x192a029c25900a5 0x4a20a8c029030e 0x5460a88129890a 0x192c0a8892f0c55) (w 0x4a431540298052 0x62607a891102a3 0x3ec1c0850f0475 0x62411ac5fd0463))) (q (q (w 0xa43248225043e 0x89410f82308313 0x72c2cb42318c92 0x54c1ec83b8847f) (w 0x1434272851f06f6 0x88410f80030476 0x192c0148649044a 0x86a120c3ed0312)) (q (w 0x68c26a823f018a 0xb0c2bb841102d2 0xe3420782bf0c8a 0x87c001850d06f6) (w 0x8ec28f83b907a6 0x19240c4864b044a 0x19041f682210052 0xa432482350482))))) (q (q (q (q (w 0x1e2a014c225043e 0x1932062c225043e 0x19220c4c029045e 0xc28680c51066) (w 0x17f40c4864b08b6 0x49609c8124818b 0x191403987f10aed 0x1a9c08a80330072)) (q (w 0x84c2728843030a 0x88410f86430476 0x76411841398446 0x19342fe8139015e) (w 0x314119864b0052 0x4e6062862b0252 0x23ea0a8c0c502a1 0x19042fe823103b2))) (q (q (w 0x8cc32581510272 0x29426b40c5818a 0x203c08b84b10c96 0x3141128221009a) (w 0xffc12384b48273 0x139428f837b02a6 0x87c001823b0a1a 0x190406282250442)) (q (w 0x193432481290272 0x12d20a8c62b0052 0x3dc01983ff0da2 0xdec1c0818502a6) (w 0x8ec28684e50a3e 0x894110821f0006 0xa43268649018a 0x4e60a881390c82)))) (q (q (q (w 0x192a0a8c0af0c85 0x201432541538456 0x193411d851f044a 0x18ac0b182210052) (w 0x4a606281390252 0x1cc03d88e50b69 0x5441118221022a 0x18ac0ec82131086)) (q (w 0x31409c81290296 0xf4426b41158052 0x4a40ec81d1018a 0x45432240c58272) (w 0x19040c286a70066 0x1934110821f018a 0x54c10984e70052 0xa432682250442))) (q (q (w 0xce440040298c2a 0x4f422d81da818b 0x4a6406861a822b 0x75c0b581a908fd) (w 0xb74138819f0902 0x30e01480c30396 0x1894350852f0c75 0x250429684808273)) (q (w 0x14220a5c06b0996 0x14220a8c65d12e6 0xec23a41539132 0x6fa01dc029007a) (w 0x54c31280990a5a 0x2ba01ec0030df2 0x4f441640af86c2 0x7dc06389a882a7))))))))) (q (q (q (q (q (q (q (q (w 0x72c3fa84810db2 0x10ba0b1c625027a 0x72c0b1858509fe 0x189433c85a712f6) (w 0x13da0b1c2870502 0x1bb41404097812e 0x1b644c08078830b 0x626063894c80f3)) (q (w 0x6a618a827f1125 0xc7a0ebc06d0b09 0xa403b41d98052 0xa6014896a80ef) (w 0x38c039894d0eb1 0x13e442183150f6e 0x1a64126806b0426 0x38e406865d0166))) (q (q (w 0x38e07183f303fd 0x189414080990955 0x9ec03f86a083ff 0x19e400785a703ee) (w 0x4f4184830f0ff6 0x25e04b84f7003e 0x25e04b80590591 0x169a025c04b09ed)) (q (w 0x189402581ff0396 0x71c0cf404b82a6 0x54e350852d0342 0x19e20e3c625027a) (w 0x19ac0e382ed01c6 0x54a071c04b012e 0x25c09e816305da 0x38c312804b0cba)))) (q (q (q (w 0x25e091822c8097 0x1ab2071c3f50281 0x12407e41238642 0x6ac18440938126) (w 0x5c401c815481fb 0xf7412e800a8283 0x1fdc140400b8572 0x556123828082a7)) (q (w 0x15e20b1c4310375 0x12b2026c041009a 0x96c16f417189f2 0xc42ca41bb8742) (w 0x142c2ef40318c7e 0x6d20e3c1df0ee2 0x3820dac2e7032e 0x1cec14040e183b2))) (q (q (w 0x4d61738134843f 0xb9c02c81e70011 0x2f42ef405983ea 0x1af415440bd80b2) (w 0x16602c80bd0166 0x3205ec9b906a5 0x3602f80610222 0x17e15481670aa5)) (q (w 0xc14042802b0369 0x2407880b3004a 0x574140402b80be 0x2cc000835480c3) (w 0x2dc18185c68003 0x8e418781971372 0x6012800105da 0xbac07882790019))))) (q (q (q (q (w 0x402187db0166 0xac02f8059026a 0x3602282808003 0x265a015c1830501) (w 0x30410a819f03ee 0x9406081cb0002 0x1fcc05887bb0036 0xdc14080b30122)) (q (w 0x2fc457401b8002 0x14073806f01ca 0x40368146800b 0x6e00d8005800a) (w 0x24022c10b01e1 0x6c00280910fe6 0x602f80b30002 0xdc14080c30bb5))) (q (q (w 0x1812002c0cf09b6 0x1406640098dc2 0x240e785d70e3a 0x31c0e3895101b6) (w 0x6e0e584aa800b 0xde26e858f01f6 0x40fe85210b1d 0x144a8871d0ba6)) (q (w 0x1660fe8520800b 0x1a4a02fc35b0919 0xa0a037c65907c6 0x132c00a40858562) (w 0x5601a84c500d6 0x7f409b40b38686 0x56415e8156816f 0x1b60368574817f)))) (q (q (q (w 0x30e31f85230315 0x18c2066c1cd0155 0x1e31f8523000e 0x33e0d184d50271) (w 0x74c078c47f00ed 0x18a405986a08223 0x7ec19741358d1a 0xfdc14041478b62)) (q (w 0x34406e85ec82af 0x14b40e6806481a3 0x1a618b806880cb 0x174a06ec80d0c5d) (w 0xf5c1dd41598126 0x4ec1dd415d8236 0xdb4234411b8236 0xf7403f413b86de))) (q (q (w 0x5f60be821a82cf 0x18b20c1c3f10c5d 0x7240be418b8a8e 0x43608684c682fb) (w 0x60a0b3c1670869 0xc3c18341978316 0x71e0b4827c836b 0x224c0b481c30375)) (q (w 0x74e24e807e8377 0x6ae0d587fb00fd 0x132c1f481bb0169 0x1a0400a41bb80d6) (w 0x47608e828c83cf 0x34c06b83310bd1 0x7d602c85a681af 0x38e1bc82e901c5)))))) (q (q (q (q (q (w 0x85617a84bb0131 0x18bc2ba84bb0c75 0x4fc02b85c28437 0x1cd41a887b10316) (w 0x121c10986f31086 0x4fe03585510346 0x15ea110c3f10c31 0x151433542238a8a)) (q (w 0x86c0cd8223056a 0xd443798487131a 0x86e39a82130346 0x166a071c2ef01c5) (w 0x15ea111c58b047a 0x19ba02bc56d00ae 0x9a112c63f047a 0xfcc140402781be))) (q (q (w 0x5960b282808457 0xa02099c14d0265 0x1041404047808e 0x8b60a683fa8083) (w 0xa02117c3f90501 0x53408041b7836e 0x8c60a688fa8203 0xa02119c60b0501)) (q (w 0x56c140423591ce 0x8e60a6826a82b7 0xa020c0c1810501 0x5340a140ff81fe) (w 0x8ee0a682568287 0x158a11ec4a50501 0x1564140423f829a 0x90e48282808483)))) (q (q (q (w 0xa02122c3c90501 0x1474140410f821e 0x2960528280848f 0x7fa0c4c1890501) (w 0x134140414d829a 0x7fe4d68280809b 0x112c07b816902c9 0x9260d184c10ae2)) (q (w 0x18fc31d83870c6d 0x40e680ab0a46 0x7f4265854a849f 0x95631f867d00d6) (w 0x3dc0df424f849e 0x68c0b484c102ca 0x73412783e70032 0x144dc40f78886))) (q (q (w 0x2ac1e585750902 0x15d207bc1cd01ee 0x6b40bd8165800a 0x120427c89b900ee) (w 0x18cc316801900d6 0x54a0bdc1cd0ba2 0x142c041ad83a2 0x3dc066817a837f)) (q (w 0x3dc055863081ef 0x2aa07bc001039a 0x3dc12a40ab8ef6 0x5ee064804481ef) (w 0x93e2ba87030489 0x12040bf89b91126 0x3dc09c81cd0032 0x2a212ac06b0996))))) (q (q (q (q (w 0x93c028804f005e 0x26e444980c90216 0x64240816903ee 0x29412a8181039a) (w 0x1ac26580f70456 0x141a027c34b005f 0x224c028c575073e 0x7341e5801902d2)) (q (w 0xbc027813907ce 0x407b806b0996 0x13e0fe832e805f 0xbe017863f0002) (w 0x492052c8991125 0x18dc1a286d30026 0xda421040138ba2 0x71400940a986de))) (q (q (w 0x16c0b9834f02fa 0x1ac26586330c76 0x1652009c1a30966 0x5fc0b2405b8396) (w 0x132c401844b0b66 0x3de31d805b00d6 0xc29b80a90029 0x42e0cd83b3002b)) (q (w 0x2640e0412581ee 0x68c0cd84c10686 0x41d981250026 0x5204cc02f05da) (w 0x4ac0b740158336 0x2640aa41258192 0x4c1a181f48133 0x832009c3b30132)))) (q (q (q (w 0x400940998196 0x18c40ac80dc8027 0x198c1e180828257 0xa340a781c08107) (w 0x66c00a8139816a 0x68c26083b30256 0x744005807e8257 0xbc009812b0017)) (q (w 0x9440ad84128257 0x53e1f383dd0572 0x3ca095c0010255 0xbc009812b029e) (w 0x26e4290859481e7 0x210c02c8222829f 0x68c1098551090e 0x8e4092814f00d6))) (q (q (w 0x4ac00080f303f2 0xbc009800b005e 0x4ae24d801281e7 0x15d401583c100c1) (w 0x18b40c1829f055a 0x3cc009812b0c62 0x6b400083b3002a 0x74c017402b8026)) (q (w 0x4e2079c01303f2 0x68c26080dd0336 0x18c402c859c8257 0x401580f30256) (w 0xbc176801301ea 0x91c22181b68027 0x18ea015c01307de 0x5842be402f800e))))))) (q (q (q (q (q (q (w 0x13fc14187270cf2 0x226412440f3800a 0x3cc131821b0082 0x6141f7806b0996) (w 0xbe009802b005e 0x12040bf824f1371 0x148c31d801901e7 0x90c013412b8c7e)) (q (w 0x73409a40278192 0x4ac01389b90902 0xbc00983ef0766 0xbe0cd819e804f) (w 0x18b2013c001004d 0xc54156862f0f52 0x142ba80310576 0x18fc318801307de))) (q (q (w 0x48c2d940318a46 0x148c21980311372 0x1e9a018c6310c7e 0x48e04684cb096e) (w 0x41d980150061 0x540bd8026802b 0x266422c84388063 0x18fc01885b300e2)) (q (w 0x73409140318026 0x54018817b1372 0x11640a94071804e 0x130c2778723044a) (w 0x7ec10b84cb099a 0xc4038817b0b8e 0x43bd8027002a 0x9e0008508802b)))) (q (q (q (w 0x5431f834b0c75 0x1c61a186a08063 0x1c400a834b019d 0x1b9a018c0150062) (w 0x1354260848701d2 0x4018407183fa 0x33606680c28063 0x33433e81fd0a95)) (q (w 0x336061806b0996 0x641e5816900a1 0x4c1f7863f0a46 0x13c0668031002a) (w 0xc6161811e802b 0x4a00ac0010029 0x4a00ac015030e 0x65c318404f9116))) (q (q (w 0x13c01580010216 0x18ec02d85088057 0x2a4059866a80a3 0x20340cd80030a6e) (w 0x42b280510766 0x9d2015c04f0056 0x3743184051862a 0x13c00a80130376)) (q (w 0x5417680010056 0x16c079844a802b 0x4c00a81868057 0x5640880e08027) (w 0x92c02081ff031d 0x18c425788050aea 0x149c2aa86390c76 0x4c01a87a100d6))))) (q (q (q (q (w 0x33600284fe809f 0x22603980890179 0x110c0498193043d 0x6d205ec013045e) (w 0x10dc00a40cf8496 0x10840ae83d5079a 0xd43d0852706b2 0xc29b819b0152)) (q (w 0x1bc03584cb02fa 0x3c200ac1e701ae 0x224c08d81c50392 0x1a4c05a865d06b2) (w 0x13e426580150bda 0x2a401a87a100d6 0x2f40f380030a6e 0x4c0cd81a30982))) (q (q (w 0x33c1044015809e 0x22400a81b3099e 0x13c00980350f42 0x110c0878240802b) (w 0x2f600a801300df 0xd4c3ab80730311 0x12bc0fe83cd0952 0x540f3806b0a4e)) (q (w 0xfc2039c04f0026 0x1974335813f019a 0x5405e81e700e6 0x79c151804f0026) (w 0x1e840278015017a 0x560008013006a 0x482027c2030eed 0x120413081c502f2)))) (q (q (q (w 0x6bc4028017009e 0x155431c863b02fa 0x1ac26586330c6e 0x5e00980350f42) (w 0x13e0098065005d 0x132c04680bb06a5 0x4c0d1848700d6 0xbb402740738336)) (q (w 0x560008017002a 0x3ec2ad82110ae1 0x18b200bc19b066e 0xa2c14f8033052e) (w 0x201427980bf0496 0x18e431d80fb0f16 0x1ac29386370aaa 0xc28681a30966))) (q (q (w 0x5400980350f42 0x4c1a18698806b 0x472027c035002a 0x402740bb8336) (w 0x5600a80350176 0x3da01ac77b005d 0x15f2015c63b0056 0x1074020804d02e2)) (q (w 0xa340b4817f022e 0x1360cd806b016a 0x11c0b481170465 0x13427b80b5051a) (w 0x76c07f819b02ae 0xac0098015006a 0x1d402384f6806b 0xa340b48117083a)))))) (q (q (q (q (q (w 0x7a40448245016a 0xd401781cb0872 0x55c009802b0336 0x342015c001002a) (w 0x8140af402f81a6 0xd3c1a581c507aa 0x18e431d81730dae 0x132c00a83790ba2)) (q (w 0x4c015806b0a4e 0x2a40598698802b 0x1e1c00185370336 0x68c24380150336) (w 0x5600080130056 0x4dc16280850051 0x17443188007088a 0x1b44dc40078c66))) (q (q (w 0x18fc00c808d02fe 0x1ac265817d000e 0x15d200cc0130c72 0x49431681ef0692) (w 0x6422281371372 0x132c293817d000e 0x18cc2e8801500d6 0x4c31c863b07aa)) (q (w 0xabc1da8126800f 0x660a083490072 0x224a003c001000d 0x4c03584cb00ca) (w 0xf0c2e14029800e 0x169c2c680b68057 0x7f402c813b0b4a 0xa4222806b0aa2)))) (q (q (q (w 0x40098015000e 0x6e401d8774800f 0x98419b88cf0332 0x560e281a30966) (w 0x1b4a014c3eb0061 0x112a018c11902d6 0x5c2d24035838e 0x72c0d184c10966)) (q (w 0xe60fe8072802f 0x40c209403b8186 0x45c09683d308ca 0x112c0b483a9047a) (w 0x1ac27c84cb042e 0x18c431b805b0226 0x1c01d80130c72 0x45c1d4823c808f))) (q (q (w 0x13605a828d02d2 0x1c08980470336 0x792023c03b0026 0x132c10b844b0406) (w 0x13e001850d00d6 0x13c0e281c906f9 0x155431b80fb0062 0xff42e886330c72)) (q (w 0x14340d184b3000e 0x1c2001c0130006 0x5e05d8691002e 0xec22280470006) (w 0xe00080130346 0x53c018c0c9012d 0xe00380030186 0xc0cd804d0071))))) (q (q (q (q (w 0x400381130026 0x68c00b80028073 0xe00080390026 0x2343d184630341) (w 0x1ac265863f0a46 0x18c411380dc802f 0xe600381130006 0xee046817b1371)) (q (w 0x16c10b4047800e 0x11c31f80311372 0x1ac26580070072 0x3ec02d84aa8073) (w 0x2ba01cc6370072 0x166a023c0130006 0x89c02c859d101a 0x1c08980390006))) (q (q (w 0xc02c80248007 0x5d404140038072 0x233c3ba84930022 0xcdc06a81990372) (w 0x68c25985a5043a 0x1642a881fd0276 0x132c44981c5016a 0xe4009804700d6)) (q (w 0x2ac01c40118006 0x8a4065856a808f 0x2644b3404d800e 0x35400a803100ae) (w 0x1342d2821d066e 0x4ec02c889301f2 0xc008804703fa 0x154426580070072)))) (q (q (q (w 0x210c0d1848700d6 0xe00080130426 0x132c31f803b002d 0x4055800700d6) (w 0xc01a80068023 0x78c2ea40158022 0x76c00a81c3073a 0x4400180070972)) (q (w 0x7aa001c0010026 0x8d2003c0df01b2 0x46001861b037a 0x18a009c0030059) (w 0x40084015822e 0x15cc00686e28023 0x16c411782e302fe 0xc3098625046e))) (q (q (w 0x802006c0010022 0x89c03740118026 0x4611780110026 0x184c30d889900bd) (w 0x92c04040178006 0xafc11b81490b62 0x186c02880168063 0x110c11386190062)) (q (w 0xc30980110026 0xa6a006c00d045e 0x40064011857e 0x5e1a18624801b) (w 0x3400186130182 0x132c05286128063 0x164a01ac00300d6 0xfac141829f072a)))))))) (q (q (q (q (q (q (q (w 0x186a01cc06b0c52 0xc41f580390022 0x12438e40118006 0x4600080030022) (w 0xc3098237028d 0xe617680108063 0x3400180170c25 0x1440298618802f)) (q (w 0x7e411c89788077 0xec005800d0006 0x2e00186130022 0x41c0b5810d00c5) (w 0x8430c805f0946 0x1c240fe861d005a 0xc309861b0016 0x401c8017001a))) (q (q (w 0x361e185b68017 0x1042a0842d12fd 0xaac0c584ff079a 0x1862008c2830016) (w 0x23b401081730dee 0x4c00580030c26 0x186c00186250022 0x5e17680118006)) (q (w 0x400b80310021 0x5e0ec88d48023 0x82006c00d0ca9 0xd2010c0030026) (w 0x5420e402d8002 0xcc0b4810702ee 0xab417081a90dee 0x7f408680050ae6)))) (q (q (q (w 0x554311824d062a 0x184c00980110226 0x2c30b80c10c3a 0xc01086190c36) (w 0x184c00288de802b 0x186430d800b0c2e 0x5600a80030042 0x29c0b4829f02cd)) (q (w 0xa3c26684fb112a 0x74408685450322 0x7ec009802d0022 0x186430d83170182) (w 0x542d886130042 0x1542b940138006 0x18410c809b014e 0x1c2426a849709f2))) (q (q (w 0x1a427a84ef022e 0x4c311824d105e 0x8430c831700f6 0x186c00a85b103f6) (w 0x185c06086130022 0xb417680030016 0xa005c1df0007 0x116c00140118096)) (q (w 0x5604a80028027 0xa010c0910005 0x7cc001402d810e 0xd60f680028063) (w 0xa01cc45d0005 0x1cdc001403b827a 0x11e47480028083 0xa024c1450005))))) (q (q (q (q (w 0x3c001404b9096 0x1363c78002801f 0xa005c00b0ee1 0x97c001404f8e26) (w 0x14e431800280a3 0xa02ac92f0005 0x146400140579362 0x16e4a5800280b3)) (q (w 0xa02fc2c70005 0x8ec00140618286 0x19613b800280c7 0xa034c12f0005) (w 0x73c001406d852a 0x1c605c800280df 0xa039c7290005 0x240014075822a))) (q (q (w 0x2601586788007 0x32015c0390145 0x23b4110400d87c6 0x16c4103821880f7) (w 0x94c3124081846e 0x11bc04040838c46 0xae1b0802a8103 0xc60fb81170061)) (q (w 0x2164af85210b31 0x21e2dc874f1005 0x27a044c3e30e4d 0x85a048c763042a) (w 0x5ac0b681110d4a 0x4ec00b407780ee 0x42422482110606 0x14fc10986f3067a)))) (q (q (q (w 0x13540ea806b0aa2 0x1b200bc4330346 0x25e032809581b6 0x25404cc4710201) (w 0x169a04dc1db00e2 0xd4404281cb0556 0x1d5c292896900f6 0x1b408b80230096)) (q (w 0x26c04c81a309aa 0x1540ed800500e2 0x69407781328097 0x1252030c06100da) (w 0x149c0d3840907c6 0x1eec03581e100ce 0x19e036811709fe 0x112c02e83470e31))) (q (q (w 0x13fc3dd82130de6 0x12c03880670072 0x45c0f0404b80aa 0x19e009809680ab) (w 0x19c038822d08e5 0x3403c40678096 0x1bcc00289690e32 0xe40d184d50426)) (q (w 0xb92006c07100ce 0xd4027826701d6 0x8fc08b81f70386 0x1eec02580ed0a02) (w 0x1722006c071001a 0x1bcc1a7895f0f62 0xb43ab82130012 0x26038800d002a)))))) (q (q (q (q (q (w 0x22d43dd80550209 0x1d40ed80330086 0x1c411880e300fe 0x6742c5400d8012) (w 0xce4b481cb0b4e 0x1eec021c0910329 0x45c0418033018e 0x1b403280730126)) (q (w 0x84c3798071012a 0x82a025c1a309aa 0xd202ac06f0066 0x14a2033c0db0dc2) (w 0xd601a804f04ce 0x70c01a81170085 0x1eec280823f03ee 0x12c01c82ef00aa))) (q (q (w 0x84c0d186f309aa 0x26006800900e2 0x8400588570589 0x24005c015005a) (w 0x22428440098002 0x5c225400d82a2 0x3433c852d0d42 0xbc01e815106f2)) (q (w 0x1c400481a30966 0x8c4284814c801b 0x19c03281db1132 0x24038814b03ee) (w 0xd2c02f400d801a 0x1c40068057008e 0xc32004c0010012 0xe403680950046)))) (q (q (q (w 0x1c01b871c801b 0x1cd44a8808a800f 0x1b5200bc2c50a82 0x5c30d859d013e) (w 0x76c25c81a30982 0x24038800700ca 0x140984007801a 0x3410986f3074a)) (q (w 0x15f400285c8801b 0x19f430d8793011a 0x68c26a8071001a 0x159c0044007800e) (w 0x24c030400d8026 0x1c32009c0710072 0x1fc1398707101a 0x2400983eb050e))) (q (q (w 0xb1200bc007001a 0x22641e5857d0952 0x1c40148013002e 0x2c003800d0012) (w 0x83c02740078002 0x1fcc07280db01ce 0x140c2404009800e 0xbb4003400b8796)) (q (w 0x3444c800a801b 0x75a004c0710012 0x1140e583cb0a12 0x9400480c9046e) (w 0x1e0008071000e 0x10402c803f00ad 0xf2003c00d000e 0x1dc2c94009830e))))) (q (q (q (q (w 0x16c2006c61d0c36 0x1952009c2371006 0x36c00140178a7a 0xc5404e400380a2) (w 0x177c2ed858f0e3a 0x840d880688043 0xc00880710002 0x440b98017000e)) (q (w 0x6aa001c00700e2 0x17200bc007002a 0x1d5437980050032 0x25d439a86b909c6) (w 0x20dc26584d109a6 0x8615580010dae 0x9600081cb00f5 0x942d2808f0b35))) (q (q (w 0x403880170042 0x3f200bc0070022 0x2b41878757002a 0x642be80050b92) (w 0x134435c84e30eaa 0x186c33b86010996 0x403880170b3a 0x5e00180070022)) (q (w 0x1d64002897f0319 0x134439187550f86 0x185c32d8601099a 0xc00b86550b32) (w 0x1c00881730002 0x284058400380e2 0x8c00e80c5001e 0x7c407e82650ff6)))) (q (q (q (w 0x1c200bc03b002a 0x440018899004e 0x6fc2b04003800e 0x72c241852103ba) (w 0x68c260800100e2 0x64246859a8033 0x76000806b09f2 0x16c41038163079d)) (q (w 0xc541368573000a 0x743118619049a 0xec239879900e2 0x12417480170002) (w 0x6a002c00701ea 0x1c42ce861b013e 0x166400c8616802f 0x1c0248017000a))) (q (q (w 0x7c13240058006 0x3e01d8015001e 0x6600180070091 0x12040fb800f0039) (w 0x185a007c0070002 0x112c00785cd001a 0x403584f90996 0x6400b805300e2)) (q (w 0xe00288990006 0x24038400585da 0x1c01d8567000e 0x42004c001000a) (w 0x1c400080070a12 0xaa006c0051132 0x1c002800d0092 0x1f4026400f8012))))))) (q (q (q (w 0xec0fb895f0e8e 0x32c283830f000e 0x4c02d80870016 0x1204265884303ee) (w 0x2401d806b0426 0x1c44c800f00e2 0x40028003001a 0x1600382010007)) (q (w 0x4a2004c03b0521 0xec416400b8102 0x18a006c0070006 0x1c03880150126) (w 0x652002c003000a 0x2443dd85010062 0xcc016889f024a 0x132c003803b0522))) (q (w 0xc002806b09f2 0x2a006c00d00e2 0x3430c862502e6 0x1c01d829100e2) (w 0x153a002c003000a 0x52c11f850900de 0x1c00288990012 0x800300e2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h108 h111 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u79 (R u75 Z545 75) 79) 107)
  have u73 := (R u107 (R u79 (R u75 Z551 75) 79) 107)
  have u67 := (R u107 (R u79 (R u75 Z556 75) 79) 107)
  have u91 := (R u107 (R u79 (R u75 Z557 75) 79) 107)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R u108 (R u107 (R u75 Z2200 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2205 75) 107) 108)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539076 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u62 Z1510 62),Z2875,Z4024⟩,⟨(R Z639 u15 15),(R u98 Z1948 98),Z3333,Z4143⟩,⟨(R (R Z964 u67 67) u91 91),(R Z2302 u61 61),Z3763,(R (R Z964 u67 67) u91 91)⟩,⟨Z1212,(R (R Z2620 u55 55) u59 59),Z3912,Z1212⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2934 u59 59) u61 61),(R Z4044 u91 91)⟩,⟨Z713,Z2013,Z3496,Z4163⟩,⟨Z1044,(R u62 Z2345 62),Z3808,Z1044⟩,⟨Z1268,Z2678,(R Z3933 u76 76),Z1268⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z1811 34),(R Z3016 u126 126),Z4079⟩,⟨Z795,Z2046,Z3579,Z795⟩,⟨(R u82 Z1103 82),Z2435,Z3859,(R u82 Z1103 82)⟩,⟨(R (R (R Z1367 u11 11) u31 31) u59 59),Z2735,Z3956,(R (R (R Z1367 u11 11) u31 31) u59 59)⟩⟩,⟨⟨Z403,(R Z1899 u97 97),(R u62 Z3194 62),Z4112⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 (R u98 Z2158 98) 108),Z3641,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1177 u95 95),(R Z2537 u97 97),Z3882,(R Z1177 u95 95)⟩,⟨Z1455,Z2795,Z4002,Z1455⟩⟩⟩,⟨⟨⟨Z159,Z1532,(R (R Z2883 u55 55) u64 64),Z4028⟩,⟨(R u79 Z648 79),Z1959,Z3341,Z4147⟩,⟨(R u18 Z983 18),(R (R Z2325 u105 105) u111 111),Z3774,(R u18 Z983 18)⟩,⟨(R Z1229 u96 96),(R (R Z2645 u99 99) u123 123),Z3916,(R Z1229 u96 96)⟩⟩,⟨⟨Z275,(R u34 (R Z1729 u2 2) 34),(R Z2960 u123 123),(R Z4048 u91 91)⟩,⟨Z723,Z2018,Z3536,Z723⟩,⟨Z1063,Z2362,Z3827,Z1063⟩,⟨(R u18 Z1293 18),Z2691,(R Z3937 u76 76),(R u18 Z1293 18)⟩⟩,⟨⟨(R u79 Z341 79),(R u108 (R u98 Z1840 98) 108),(R (R Z3093 u59 59) u64 64),Z4091⟩,⟨(R u79 Z807 79),Z2054,Z3596,(R u79 Z807 79)⟩,⟨(R u82 Z1115 82),(R (R Z2460 u44 44) u64 64),Z3863,(R u82 Z1115 82)⟩,⟨(R u32 Z1399 32),Z2748,Z3981,(R u32 Z1399 32)⟩⟩,⟨⟨Z460,Z1905,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4128⟩,⟨(R u82 Z906 82),(R u108 (R u107 Z2252 107) 108),Z3697,(R u82 Z906 82)⟩,⟨Z1182,(R u34 (R u18 Z2551 18) 34),Z3886,Z1182⟩,⟨(R (R Z1471 u31 31) u61 61),(R u127 Z2837 127),Z4007,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u32 Z1617 32),(R Z2907 u128 128),Z4032⟩,⟨(R u79 Z658 79),(R Z1983 u55 55),Z3439,Z4153⟩,⟨(R u82 Z1008 82),Z2330,Z3791,(R u82 Z1008 82)⟩,⟨Z1235,Z2653,(R Z3922 u76 76),Z1235⟩⟩,⟨⟨(R Z299 u66 66),(R u98 Z1739 98),Z2965,Z4056⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2028,Z3542,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1070,(R Z2376 u126 126),Z3831,Z1070⟩,⟨(R u82 Z1319 82),Z2699,(R Z3944 u91 91),(R u82 Z1319 82)⟩⟩,⟨⟨Z359,Z1881,(R (R Z3119 u123 123) u128 128),Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),Z2070,Z3617,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1141,Z2476,Z3873,Z1141⟩,⟨Z1404,Z2752,Z3985,Z1404⟩⟩,⟨⟨(R (R Z590 u11 11) u44 44),(R u34 Z1922 34),(R u127 Z3254 127),Z4133⟩,⟨(R u82 Z912 82),(R u108 Z2261 108),Z3735,(R u82 Z912 82)⟩,⟨(R u32 Z1190 32),(R u98 (R u82 Z2577 82) 98),Z3900,(R u32 Z1190 32)⟩,⟨(R Z1496 u95 95),(R u127 Z2846 127),Z4011,(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2912,(R Z4040 u91 91)⟩,⟨Z671,(R Z2008 u111 111),Z3488,Z4158⟩,⟨Z1027,(R u62 Z2335 62),Z3801,Z1027⟩,⟨Z1247,Z2665,(R Z3928 u76 76),Z1247⟩⟩,⟨⟨Z310,Z1752,(R u62 Z2977 62),Z4060⟩,⟨Z790,Z2040,Z3574,Z790⟩,⟨(R u18 Z1081 18),(R Z2381 u126 126),Z3848,(R u18 Z1081 18)⟩,⟨Z1343,(R (R Z2721 u55 55) u61 61),Z3951,Z1343⟩⟩,⟨⟨Z389,Z1892,(R u127 Z3164 127),Z4108⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2125 34),Z3632,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2499,Z3878,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1412 32),(R u62 Z2767 62),Z3997,(R u32 Z1412 32)⟩⟩,⟨⟨Z627,(R u98 Z1938 98),Z3321,Z4137⟩,⟨Z926,Z2281,Z3758,Z926⟩,⟨(R u32 Z1197 32),Z2594,Z3906,(R u32 Z1197 32)⟩,⟨(R u32 Z1502 32),(R u127 Z2852 127),(R Z4017 u91 91),(R u32 Z1502 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u62 (R u32 Z1513 32) 62),Z2878,Z4025⟩,⟨(R Z640 u15 15),(R u98 Z1949 98),Z3335,Z4144⟩,⟨(R (R Z967 u67 67) u91 91),Z2322,Z3764,(R (R Z967 u67 67) u91 91)⟩,⟨Z1218,(R (R Z2641 u99 99) u123 123),Z3913,Z1218⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),(R Z4045 u91 91)⟩,⟨Z718,Z2014,Z3517,Z4165⟩,⟨Z1046,Z2356,Z3809,Z1046⟩,⟨(R (R Z1282 u73 73) u91 91),Z2680,(R Z3934 u76 76),(R (R Z1282 u73 73) u91 91)⟩⟩,⟨⟨(R u79 Z335 79),(R u108 (R u98 Z1836 98) 108),(R Z3017 u126 126),Z4083⟩,⟨(R u32 Z796 32),Z2047,Z3589,(R u32 Z796 32)⟩,⟨(R u82 Z1107 82),(R (R Z2456 u44 44) u64 64),Z3860,(R u82 Z1107 82)⟩,⟨Z1394,Z2738,Z3957,Z1394⟩⟩,⟨⟨(R u1 Z423 1),(R Z1900 u97 97),(R u62 Z3196 62),Z4124⟩,⟨(R u82 Z901 82),(R u98 Z2160 98),Z3680,(R u82 Z901 82)⟩,⟨(R Z1179 u95 95),(R Z2538 u97 97),Z3883,(R Z1179 u95 95)⟩,⟨Z1464,(R Z2804 u126 126),Z4003,Z1464⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1534,(R (R Z2884 u55 55) u64 64),Z4029⟩,⟨Z652,Z1971,Z3432,Z4148⟩,⟨(R u18 Z985 18),(R Z2326 u111 111),Z3784,(R u18 Z985 18)⟩,⟨(R Z1232 u96 96),(R (R Z2646 u99 99) u123 123),(R Z3918 u76 76),(R Z1232 u96 96)⟩⟩,⟨⟨Z282,(R u98 Z1735 98),(R (R Z2961 u105 105) u123 123),Z4051⟩,⟨(R u79 (R u75 Z751 75) 79),Z2019,Z3538,(R u79 (R u75 Z751 75) 79)⟩,⟨Z1064,Z2364,Z3828,Z1064⟩,⟨(R u18 Z1299 18),Z2692,(R Z3938 u76 76),(R u18 Z1299 18)⟩⟩,⟨⟨Z342,Z1852,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4093⟩,⟨(R u79 Z812 79),Z2055,Z3614,(R u79 Z812 79)⟩,⟨(R u82 Z1120 82),(R (R Z2461 u44 44) u64 64),Z3864,(R u82 Z1120 82)⟩,⟨(R u32 Z1400 32),Z2749,Z3982,(R u32 Z1400 32)⟩⟩,⟨⟨Z472,(R u34 Z1910 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4129⟩,⟨(R u82 Z907 82),(R u108 (R u107 Z2254 107) 108),Z3703,(R u82 Z907 82)⟩,⟨(R u32 Z1184 32),(R u34 (R u18 Z2557 18) 34),(R Z3895 u76 76),(R u32 Z1184 32)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u127 Z2840 127),Z4008,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1620 32),(R Z2909 u128 128),(R Z4034 u91 91)⟩,⟨(R u79 Z659 79),(R Z1984 u55 55),Z3441,Z4154⟩,⟨(R u82 Z1009 82),Z2331,Z3794,(R u82 Z1009 82)⟩,⟨Z1236,Z2655,(R (R Z3923 u76 76) u91 91),Z1236⟩⟩,⟨⟨Z300,(R u98 Z1740 98),(R u62 Z2966 62),Z4057⟩,⟨Z777,Z2029,Z3543,Z777⟩,⟨Z1072,(R Z2378 u126 126),Z3833,Z1072⟩,⟨(R u82 Z1323 82),Z2700,Z3945,(R u82 Z1323 82)⟩⟩,⟨⟨Z362,Z1882,(R u127 Z3161 127),Z4104⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2086 u43 43),Z3618,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u108 Z2479 108),Z3874,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1406 32),Z2753,Z3986,(R u32 Z1406 32)⟩⟩,⟨⟨Z618,(R u98 Z1932 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4134⟩,⟨(R u82 Z914 82),(R u108 Z2266 108),Z3739,(R u82 Z914 82)⟩,⟨(R u32 Z1191 32),(R u98 (R u82 Z2583 82) 98),(R Z3901 u91 91),(R u32 Z1191 32)⟩,⟨(R Z1497 u95 95),(R u127 Z2847 127),Z4012,(R Z1497 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2921,(R Z4041 u91 91)⟩,⟨Z695,(R (R Z2009 u99 99) u111 111),Z3489,Z4159⟩,⟨Z1032,(R u62 Z2339 62),Z3803,Z1032⟩,⟨Z1248,Z2670,(R Z3930 u76 76),Z1248⟩⟩,⟨⟨Z316,Z1753,(R u62 Z2978 62),Z4061⟩,⟨(R u32 Z791 32),Z2042,Z3575,(R u32 Z791 32)⟩,⟨(R u18 Z1089 18),(R u63 Z2385 63),Z3849,(R u18 Z1089 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),Z3952,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z395,Z1893,(R u127 Z3165 127),Z4109⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2134 34),Z3633,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1158,Z2511,Z3879,Z1158⟩,⟨(R u32 Z1413 32),(R u62 Z2768 62),Z3998,(R u32 Z1413 32)⟩⟩,⟨⟨Z628,(R u98 Z1942 98),Z3323,Z4138⟩,⟨Z935,(R Z2297 u61 61),Z3759,Z935⟩,⟨(R u32 Z1199 32),(R (R Z2615 u55 55) u59 59),Z3908,(R u32 Z1199 32)⟩,⟨(R u32 Z1503 32),Z2855,Z4018,(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R u62 (R u32 Z1515 32) 62),(R (R Z2880 u55 55) u64 64),Z4026⟩,⟨(R u79 Z646 79),Z1955,Z3337,Z4145⟩,⟨(R u18 Z974 18),(R (R Z2323 u105 105) u111 111),Z3765,(R u18 Z974 18)⟩,⟨Z1224,(R Z2642 u123 123),Z3914,Z1224⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1669 1) 34),Z2943,(R Z4046 u91 91)⟩,⟨Z719,Z2016,Z3521,Z719⟩,⟨Z1048,Z2357,Z3823,Z1048⟩,⟨(R (R Z1285 u73 73) u91 91),Z2682,(R Z3935 u76 76),(R (R Z1285 u73 73) u91 91)⟩⟩,⟨⟨Z336,(R u98 Z1837 98),Z3071,Z4085⟩,⟨(R u32 Z797 32),Z2051,Z3591,(R u32 Z797 32)⟩,⟨(R u82 Z1109 82),(R (R Z2458 u44 44) u64 64),Z3861,(R u82 Z1109 82)⟩,⟨(R u32 Z1395 32),Z2745,Z3958,(R u32 Z1395 32)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1901 u97 97),(R u62 Z3197 62),Z4126⟩,⟨(R u82 Z902 82),(R u98 Z2161 98),Z3684,(R u82 Z902 82)⟩,⟨(R Z1180 u95 95),(R Z2539 u97 97),Z3884,(R Z1180 u95 95)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2805 u126 126),Z4004,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z1548 u96 96) u126 126),Z2904,Z4030⟩,⟨Z653,(R Z1979 u55 55),Z3434,Z4149⟩,⟨(R u82 Z997 82),(R (R Z2328 u105 105) u111 111),Z3787,(R u82 Z997 82)⟩,⟨(R Z1233 u96 96),Z2647,(R Z3920 u76 76),(R Z1233 u96 96)⟩⟩,⟨⟨Z288,(R u98 Z1736 98),(R (R Z2962 u105 105) u123 123),Z4053⟩,⟨(R u79 (R u75 Z755 75) 79),Z2020,Z3539,(R u79 (R u75 Z755 75) 79)⟩,⟨Z1065,Z2368,Z3829,Z1065⟩,⟨(R u18 Z1303 18),Z2696,Z3942,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z346 79),Z1866,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4095⟩,⟨Z818,Z2057,Z3615,Z818⟩,⟨Z1129,(R u108 Z2472 108),Z3866,Z1129⟩,⟨(R u32 Z1401 32),Z2750,(R Z3983 u91 91),(R u32 Z1401 32)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u34 Z1911 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4130⟩,⟨(R u82 Z909 82),(R u108 (R u107 Z2255 107) 108),Z3706,(R u82 Z909 82)⟩,⟨(R u32 Z1187 32),(R u34 (R u18 Z2560 18) 34),Z3896,(R u32 Z1187 32)⟩,⟨(R Z1494 u95 95),(R u127 Z2841 127),Z4009,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2910 u128 128),(R Z4036 u91 91)⟩,⟨(R u79 Z660 79),(R (R Z2005 u99 99) u111 111),Z3445,Z4155⟩,⟨Z1021,(R u62 Z2332 62),Z3799,Z1021⟩,⟨Z1239,Z2656,(R Z3924 u76 76),Z1239⟩⟩,⟨⟨Z304,(R u98 Z1742 98),Z2969,Z4058⟩,⟨Z788,Z2031,Z3553,Z788⟩,⟨Z1074,(R Z2379 u126 126),Z3835,Z1074⟩,⟨(R u82 Z1331 82),Z2710,Z3947,(R u82 Z1331 82)⟩⟩,⟨⟨Z369,Z1886,(R u127 Z3162 127),Z4105⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2088 u43 43),Z3619,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2485 u111 111) u128 128),Z3875,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 Z1407 32),(R u62 Z2755 62),Z3991,(R u32 Z1407 32)⟩⟩,⟨⟨Z625,(R u98 Z1936 98),Z3317,Z4135⟩,⟨(R u82 (R Z916 u66 66) 82),(R u108 (R Z2275 u76 76) 108),Z3741,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1192,(R u98 (R u82 Z2586 82) 98),Z3902,Z1192⟩,⟨(R Z1499 u95 95),(R u127 Z2849 127),Z4013,(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R u32 Z1632 32) u64 64),Z2922,(R Z4042 u91 91)⟩,⟨Z707,(R (R Z2010 u99 99) u111 111),Z3491,Z4160⟩,⟨Z1038,(R u62 Z2341 62),Z3805,Z1038⟩,⟨Z1251,Z2671,(R Z3931 u76 76),Z1251⟩⟩,⟨⟨Z319,Z1765,Z2989,Z4062⟩,⟨(R u32 Z793 32),Z2043,Z3577,(R u32 Z793 32)⟩,⟨(R u18 Z1094 18),(R u63 Z2390 63),Z3854,(R u18 Z1094 18)⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3954,(R (R (R Z1364 u11 11) u31 31) u59 59)⟩⟩,⟨⟨Z399,Z1894,(R u127 Z3166 127),Z4110⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R u98 Z2154 98) 108),Z3637,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1161,Z2512,Z3880,Z1161⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z2782,Z3999,(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z637,(R u98 Z1943 98),Z3325,Z4139⟩,⟨Z937,(R Z2299 u61 61),Z3760,Z937⟩,⟨(R u32 Z1200 32),(R (R Z2616 u55 55) u59 59),Z3909,(R u32 Z1200 32)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z2859,Z4020,(R u62 (R u32 Z1504 32) 62)⟩⟩⟩⟩,⟨⟨⟨⟨Z146,(R u62 (R u32 Z1516 32) 62),(R (R Z2881 u55 55) u64 64),Z4027⟩,⟨(R u79 Z647 79),Z1958,Z3339,Z4146⟩,⟨(R u18 Z981 18),(R (R Z2324 u105 105) u111 111),Z3773,(R u18 Z981 18)⟩,⟨Z1227,(R (R Z2644 u99 99) u123 123),Z3915,Z1227⟩⟩,⟨⟨Z261,(R u34 Z1719 34),(R (R Z2959 u105 105) u123 123),(R Z4047 u91 91)⟩,⟨Z721,Z2017,Z3528,Z721⟩,⟨Z1057,Z2359,Z3826,Z1057⟩,⟨(R u18 Z1290 18),Z2690,(R Z3936 u76 76),(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z340 79),(R u108 (R u98 Z1839 98) 108),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4088⟩,⟨(R u79 Z805 79),Z2052,Z3595,(R u79 Z805 79)⟩,⟨(R u82 Z1113 82),(R Z2459 u64 64),Z3862,(R u82 Z1113 82)⟩,⟨Z1398,Z2747,Z3959,Z1398⟩⟩,⟨⟨(R u1 Z426 1),(R Z1903 u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4127⟩,⟨(R u82 Z903 82),(R u108 (R u107 Z2250 107) 108),Z3686,(R u82 Z903 82)⟩,⟨(R Z1181 u95 95),Z2541,Z3885,(R Z1181 u95 95)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u127 Z2834 127),Z4006,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z1552 u96 96) u126 126),(R Z2906 u128 128),Z4031⟩,⟨Z654,(R Z1982 u55 55),Z3437,Z4150⟩,⟨(R u82 Z1000 82),Z2329,Z3789,(R u82 Z1000 82)⟩,⟨(R Z1234 u96 96),Z2652,(R Z3921 u76 76),(R Z1234 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1737 98),(R (R Z2964 u105 105) u123 123),Z4055⟩,⟨(R u79 (R u75 Z761 75) 79),Z2021,Z3540,(R u79 (R u75 Z761 75) 79)⟩,⟨Z1069,Z2370,Z3830,Z1069⟩,⟨(R u82 Z1316 82),Z2697,Z3943,(R u82 Z1316 82)⟩⟩,⟨⟨Z353,Z1880,(R u108 Z3111 108),Z4097⟩,⟨Z830,Z2060,Z3616,Z830⟩,⟨Z1130,(R u108 Z2474 108),Z3868,Z1130⟩,⟨Z1403,Z2751,(R Z3984 u91 91),Z1403⟩⟩,⟨⟨(R (R Z588 u11 11) u44 44),(R u34 Z1916 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4131⟩,⟨(R u82 Z910 82),(R u108 (R u107 Z2257 107) 108),Z3733,(R u82 Z910 82)⟩,⟨Z1189,(R u34 (R u18 Z2561 18) 34),Z3899,Z1189⟩,⟨(R Z1495 u95 95),(R u127 Z2843 127),Z4010,(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2911 u128 128),(R Z4038 u91 91)⟩,⟨Z664,(R (R Z2006 u99 99) u111 111),Z3458,Z4156⟩,⟨Z1023,Z2333,Z3800,Z1023⟩,⟨Z1242,Z2664,(R Z3926 u76 76),Z1242⟩⟩,⟨⟨Z307,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2972 62),Z4059⟩,⟨(R u32 Z789 32),Z2039,Z3572,(R u32 Z789 32)⟩,⟨(R u18 Z1077 18),(R Z2380 u126 126),Z3837,(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),Z2719,Z3949,(R u82 Z1332 82)⟩⟩,⟨⟨Z372,Z1887,(R u127 Z3163 127),Z4107⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2122 34),Z3620,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2488,Z3877,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1411 32),(R u62 Z2762 62),Z3994,(R u32 Z1411 32)⟩⟩,⟨⟨Z626,(R u98 Z1937 98),Z3318,Z4136⟩,⟨Z917,Z2276,Z3756,Z917⟩,⟨(R u32 Z1196 32),(R u98 (R u82 Z2587 82) 98),Z3904,(R u32 Z1196 32)⟩,⟨Z1500,(R u127 Z2850 127),Z4014,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2933 u59 59) u61 61),(R Z4043 u91 91)⟩,⟨Z712,Z2011,Z3495,Z4162⟩,⟨Z1043,(R u62 Z2343 62),Z3806,Z1043⟩,⟨Z1259,Z2673,(R Z3932 u76 76),Z1259⟩⟩,⟨⟨(R u79 Z328 79),(R u34 Z1802 34),Z2995,Z4063⟩,⟨(R u32 Z794 32),Z2045,Z3578,(R u32 Z794 32)⟩,⟨Z1100,(R u63 Z2396 63),Z3858,Z1100⟩,⟨(R (R (R Z1366 u11 11) u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3955,(R (R (R Z1366 u11 11) u31 31) u59 59)⟩⟩,⟨⟨Z401,Z1898,(R Z3175 u126 126),Z4111⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 (R u98 Z2157 98) 108),Z3639,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1176 u95 95),Z2525,Z3881,(R Z1176 u95 95)⟩,⟨Z1447,Z2783,Z4000,Z1447⟩⟩,⟨⟨Z638,(R u98 Z1944 98),Z3328,Z4142⟩,⟨Z950,(R Z2300 u61 61),Z3762,Z950⟩,⟨(R u32 Z1202 32),(R (R Z2619 u55 55) u59 59),Z3911,(R u32 Z1202 32)⟩,⟨(R u62 Z1507 62),Z2871,Z4022,(R u62 Z1507 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
