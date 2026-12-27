import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2576532 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119858981978166) (lf 90119) (lf 90119)) (lf 11879686285) (lf 63227757748243) (lf 3260675)) (node (node (lf 44531361882121) (lf 15369715802) (lf 44531361882121) (lf 44531361882121)) (lf 31339772698647) (lf 136903762043081) (lf 3350935)) (node (lf 119307817394325) (lf 12550750362) (lf 893029) (lf 3473779)) (node (lf 1400995) (lf 5973286983) (lf 112434528969722038816768052) (lf 10469359644))) (node (node (node (lf 9666409167489918369799) (lf 15369453626) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 11215841098488869093392) (lf 8929206034056095482002) (lf 3424537)) (node (node (lf 5570256915) (lf 1876074) (lf 5570256915) (lf 5570256915)) (lf 31339772813337) (lf 1794139) (lf 3457359)) (node (lf 3959644179) (lf 95509714816837451367415836) (lf 13282128667113555558440) (lf 3359103)) (node (lf 30239724216359) (lf 58829979623499) (lf 2039929) (lf 1335342))) (node (node (node (lf 110512261177481) (lf 136352327729216) (lf 110512261177481) (lf 110512261177481)) (lf 63225878437907) (lf 1540279456911474758) (lf 3326245)) (node (node (lf 954862087519248530) (lf 138555109113976) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288719541) (lf 53332555816989) (lf 3490139)) (node (lf 1286173) (lf 581699) (lf 68726792478765) (lf 13087408144)) (node (lf 7046897705) (lf 14027432139) (lf 136904768684216) (lf 1876003))) (node (node (node (lf 13624369291) (lf 16241942642) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 53332287348761) (lf 3277107)) (node (lf 100615582834823) (lf 7084382990303170461848) (lf 53332555800657) (lf 3228009)) (node (lf 106113677893785) (lf 1745101) (lf 64329148555315) (lf 102264782405656)) (node (lf 58827831894059) (lf 53331750395921) (lf 2072820) (lf 1597486)))) (node (node (node (node (lf 1204359) (lf 12214648886) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 102158438020455122562727954) (lf 3350935)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396146674501730326) (lf 123709622493337) (lf 3547567)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 1941733) (lf 3309941)) (node (lf 827445) (lf 7047159881) (lf 136905641320661) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 7852433491) (lf 3490077)) (node (node (lf 14161191059) (lf 16644874360) (lf 14161191059) (lf 14161191059)) (lf 66524816023607) (lf 1558296054712647754) (lf 3277139)) (node (lf 6107389979) (lf 11806492703664571351088) (lf 15638012073) (lf 3473791)) (node (lf 56628540203047) (lf 58829979607051) (lf 13872528070710125199448) (lf 12483584058))) (node (node (node (lf 900812294652559497) (lf 14630469699) (lf 900812294652559497) (lf 900812294652559497)) (lf 102816619602099) (lf 119311441748167) (lf 3162411)) (node (lf 3691192343) (lf 106115288719513) (lf 51133398229021) (lf 3342685)) (node (lf 720662262378037388) (lf 1630403) (lf 16980484301) (lf 9664503824)) (node (lf 15637749927) (lf 15906480269) (lf 70926889492573) (lf 868387))) (node (node (node (lf 24740957921293) (lf 16913031292) (lf 24740957921293) (lf 24740957921293)) (lf 4094107701) (lf 53332287332377) (lf 3424567)) (node (lf 118209782145159) (lf 1531963) (lf 1585337444088873040) (lf 3441003)) (node (lf 123708011454621) (lf 1630279) (lf 1666395090623021106) (lf 117657945423896)) (node (lf 102815948431499) (lf 14027432081) (lf 3129472) (lf 827438)))) (node (node (node (node (lf 1335435) (lf 138550679928886) (lf 1335435) (lf 1335435)) (lf 166029410254886) (lf 133605361377491) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 15033221216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100617327796375) (lf 136904298930329) (lf 3260741)) (node (lf 7969822190145161576584) (lf 33539064438813) (lf 56631493189671) (lf 3424633)) (node (lf 1417385) (lf 13490512009) (lf 139104933028053) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 12953460881) (lf 16443416787) (lf 3473695)) (node (node (lf 12013756563) (lf 16241279078) (lf 12013756563) (lf 12013756563)) (lf 35737953542169) (lf 14698561738) (lf 3408215)) (node (lf 102814874558603) (lf 106115288670369) (lf 59930564976683) (lf 83572547584016)) (node (lf 100616656707719) (lf 112163810721930) (lf 13872528070709319761976) (lf 1335363))) (node (node (node (lf 5033517067) (lf 1876035) (lf 5033517067) (lf 5033517067)) (lf 102816619585683) (lf 118761685926038) (lf 3440943)) (node (lf 5838659603) (lf 136901614297241) (lf 68725987057741) (lf 3514795)) (node (lf 86321998758028) (lf 696397) (lf 1941737) (lf 133050571571216)) (node (lf 12416524425) (lf 22415016010) (lf 68727329235005) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 15369683030) (lf 95118293082253) (lf 95118293082253)) (lf 12148170901) (lf 66526963769369) (lf 3211577)) (node (lf 1253401) (lf 32439015923739) (lf 15101198496) (lf 3178861)) (node (lf 123708011454609) (lf 6912925767) (lf 1099011914909499570) (lf 15369175064)) (node (lf 3288703019) (lf 15101206673) (lf 8658034785) (lf 16241279022)))) (node (node (node (node (lf 873787397950750854) (lf 117660227125306) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737416622121) (lf 8929206034056162730178) (lf 3178765)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 9150593986187843240088) (lf 3342667)) (node (lf 1946378251) (lf 68723839311925) (lf 1612345298024710182) (lf 3219847)) (node (lf 1876141) (lf 8560262142083443769480) (lf 9298276040563618513076) (lf 133051376877596))) (node (node (node (lf 84122371432583) (lf 15369502784) (lf 84122371432583) (lf 84122371432583)) (lf 63225878454323) (lf 16443416725) (lf 3195173)) (node (node (lf 86321931657363) (lf 16643981418) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023593) (lf 120410617757850) (lf 3539287)) (node (lf 120409073868939) (lf 12953452704) (lf 1630362445917274154) (lf 9664053264)) (node (lf 3825541159) (lf 7315497035) (lf 136904835801273) (lf 14630469667))) (node (node (node (lf 11476770955) (lf 1597542) (lf 11476770955) (lf 11476770955)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3178801)) (node (lf 5838921751) (lf 106115288604825) (lf 68725718491165) (lf 3457383)) (node (lf 2342938) (lf 1745091) (lf 1908913) (lf 10200834072)) (node (lf 32438747504683) (lf 6510223437) (lf 14020102025498287898684) (lf 12214255662))) (node (node (node (lf 9664848010) (lf 136353804124246) (lf 9664848010) (lf 9664848010)) (lf 1098979476296319124) (lf 119311441764505) (lf 3473723)) (node (lf 10330573028832560988180) (lf 1414162721943142426) (lf 125359560868002) (lf 3285391)) (node (lf 352291) (lf 118210990497927) (lf 66528306159701) (lf 136349643374616)) (node (lf 7315267629) (lf 63227757764691) (lf 3162371) (lf 105565330604086))))) (node (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 15906250925) (lf 63228026183699) (lf 3285391)) (node (node (lf 1225005488064790536) (lf 14630568026) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 30239992635415) (lf 119311441666201) (lf 3375425)) (node (lf 119307280490633) (lf 102816283967642) (lf 958565) (lf 3506547)) (node (lf 1466531) (lf 7047028807) (lf 112434676543674628493180980) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 12483084346) (lf 11208302727) (lf 11208302727)) (lf 11215908654132547092496) (lf 1744981) (lf 3244315)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 66524279136309) (lf 51133398278219) (lf 3490127)) (node (lf 6107127827) (lf 1581121) (lf 13282196222757233557544) (lf 3383707)) (node (lf 56628003282983) (lf 7181393995) (lf 66528306077785) (lf 12214255651))) (node (node (node (lf 900803498022609030) (lf 138551351017536) (lf 900803498022609030) (lf 900803498022609030)) (lf 92484965266054652776169490) (lf 1540279456911474710) (lf 3162407)) (node (lf 1237015) (lf 101717107974297) (lf 68725718605909) (lf 3539291)) (node (lf 10478020865789331144716) (lf 614467) (lf 59930564993069) (lf 117657408552976)) (node (lf 11879653543) (lf 15906480331) (lf 1121530463204868280) (lf 1335397))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 3825639475) (lf 66526426882121) (lf 3309875)) (node (lf 118207768879239) (lf 9150449853405433594024) (lf 12987084341976316444752) (lf 3309929)) (node (lf 123705863938201) (lf 1876173) (lf 1666395641519816786) (lf 105563317338136)) (node (lf 58827026554891) (lf 53331750363153) (lf 2072812) (lf 14362001454)))) (node (node (node (node (lf 1335431) (lf 12214681654) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 120410953392339) (lf 3449251)) (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146124410372118) (lf 136903762026649) (lf 3178821)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 2007269) (lf 3342709)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 136905641320629) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 7852466261) (lf 3359007)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 1558296054712647706) (lf 3293523)) (node (lf 50031738707987) (lf 1441222253865304120) (lf 1117020815994978472) (lf 3506559)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 13872528070710125199416) (lf 12885426211))) (node (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 119311441748119) (lf 3309867)) (node (lf 5838675991) (lf 136902151184567) (lf 68725718605853) (lf 3318163)) (node (lf 720662262378037388) (lf 1663171) (lf 16980484269) (lf 15369109520)) (node (lf 12416589993) (lf 1062963875027697804) (lf 70926889492541) (lf 1335402))) (node (node (node (lf 9887797121270329483274) (lf 119861129461846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7852204085) (lf 66526426865689) (lf 3473719)) (node (lf 819738705199775878) (lf 33539064487979) (lf 123709622460577) (lf 3457387)) (node (lf 106113677861009) (lf 5839069255) (lf 134706483585203) (lf 119856968712216)) (node (lf 94569476931722) (lf 15101206729) (lf 8658067577) (lf 1876014)))) (node (node (node (node (lf 1597579) (lf 105565599039546) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 120410953375891) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 15033253984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828762948696850582) (lf 136903761928345) (lf 3293509)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 1612345848116297798) (lf 3449251)) (node (lf 1482921) (lf 14564335817) (lf 139104933028021) (lf 15369207836))) (node (node (node (lf 7305658333200028598407) (lf 119859653066816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 14295916693) (lf 3490079)) (node (node (lf 14161240211) (lf 16643981414) (lf 14161240211) (lf 14161240211)) (lf 66524816023605) (lf 120410617757850) (lf 3424599)) (node (lf 120407060603019) (lf 106115221553312) (lf 58830516477995) (lf 85771570872336)) (node (lf 92370185240710) (lf 1679437) (lf 136905641238745) (lf 1597603))) (node (node (node (lf 9814001136677395988491) (lf 1597541) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 133603213631667) (lf 118761685827734) (lf 3457327)) (node (lf 47832446984211) (lf 106115288703129) (lf 53332555702301) (lf 3539297)) (node (lf 87971467526284) (lf 827477) (lf 1941713) (lf 136349106503696)) (node (lf 15637881001) (lf 22415016006) (lf 14020102025498824900700) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 14362132566) (lf 112710479126669) (lf 112710479126669)) (lf 16443154611) (lf 66526426767385) (lf 3359035)) (node (lf 31337759301641) (lf 1414163272303001642) (lf 123709555343520) (lf 3244397)) (node (lf 1008894837687255184) (lf 5839052807) (lf 133605831098546) (lf 10201382936)) (node (lf 4094009387) (lf 1008921229187940496) (lf 8658034753) (lf 16643981358)))) (node (node (node (node (lf 1105927) (lf 119859250413626) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 8043744303020015894674) (lf 3490065)) (node (node (lf 3422740499) (lf 835685) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 9150562459341049888920) (lf 3359055)) (node (lf 3959660571) (lf 68723839311917) (lf 1908841) (lf 3375485)) (node (lf 1876149) (lf 1663051) (lf 9150688575524852891828) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 12885737536) (lf 92919001325703) (lf 92919001325703)) (lf 32439284424723) (lf 1761367) (lf 3227941)) (node (node (lf 99516339658901) (lf 16912449642) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023577) (lf 53332555817045) (lf 3359067)) (node (lf 837755303000948874) (lf 106115221553312) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 7046766631) (lf 6241787981) (lf 136905574121688) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 868419) (lf 11476787339) (lf 11476787339)) (lf 8929061901273753084066) (lf 66526426882133) (lf 3211569)) (node (lf 47832446984199) (lf 136902151184553) (lf 105180088500219139439820828) (lf 3539303)) (node (lf 2342934) (lf 1679561) (lf 15906709713) (lf 10939990040)) (node (lf 58827026571307) (lf 6510223433) (lf 14020088509751603462204) (lf 12482723886))) (node (node (node (lf 9664848006) (lf 138552827412566) (lf 9664848006) (lf 9664848006)) (lf 1499191) (lf 123709622509769) (lf 3506491)) (node (lf 10330573028832560988168) (lf 102816351084699) (lf 1876069) (lf 3482023)) (node (lf 417827) (lf 109964519030918) (lf 66528306159669) (lf 138548666662936)) (node (lf 7315365933) (lf 63228026200147) (lf 3187075) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214640694) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 102157552558725185994768402) (lf 3293443)) (node (node (lf 1225023082331250696) (lf 14630600794) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 1396146674501828646) (lf 136903762043033) (lf 3408193)) (node (lf 119309428007061) (lf 35738222026805) (lf 1876195) (lf 3539315)) (node (lf 1859747) (lf 5973352521) (lf 112434676557187076642734132) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 12483117114) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 5973385299) (lf 3326235)) (node (node (lf 10403094675) (lf 16242221170) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 51133398278171) (lf 3539279)) (node (lf 3959644171) (lf 35738222010417) (lf 16712016073) (lf 3408255)) (node (lf 56628540153895) (lf 6107521035) (lf 66528306077753) (lf 12215148598))) (node (node (node (lf 900812294115631238) (lf 14362001475) (lf 900812294115631238) (lf 900812294115631238)) (lf 92487031301390908245950482) (lf 1540279456911376406) (lf 3211559)) (node (lf 1677910035) (lf 136901614297269) (lf 51133398294557) (lf 3178845)) (node (lf 10478164998020038557708) (lf 680003) (lf 13429720636300764741676) (lf 119856431841296)) (node (lf 12416524455) (lf 13758980237) (lf 2072701) (lf 835619))) (node (node (node (lf 7453250302387237781643) (lf 16644595832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074931) (lf 66526426882073) (lf 3326259)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 1585337444088905816) (lf 3342697)) (node (lf 106113677893777) (lf 1876181) (lf 1666395641519816754) (lf 10201096216)) (node (lf 58827831861259) (lf 15101206733) (lf 16980541676) (lf 14630469678)))) (node (node (node (node (lf 1597575) (lf 133053121708086) (lf 1597575) (lf 1597575)) (lf 166029477404714) (lf 133605092925651) (lf 3482023)) (node (node (lf 7674638247921714299016) (lf 15033213024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957927) (lf 136904298930377) (lf 3195205)) (node (lf 7969822190145161576596) (lf 33539064504349) (lf 57731273482311) (lf 3252619)) (node (lf 1384611) (lf 14564270279) (lf 139104664576213) (lf 119857237147676))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 12953460905) (lf 7852499029) (lf 3408159)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 1558296054712582170) (lf 3342675)) (node (lf 85232590957988797898440714) (lf 1441222253865304112) (lf 59930565173323) (lf 3539327)) (node (lf 56628540137479) (lf 120410282221707) (lf 13872528070710125068344) (lf 12886237248))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 102816485367955) (lf 118761685926086) (lf 3359023)) (node (lf 47832447000599) (lf 101717107875993) (lf 68725987057749) (lf 3375457)) (node (lf 87971467575444) (lf 1728707) (lf 15906480301) (lf 9664512016)) (node (lf 11879653513) (lf 5436432455) (lf 68727329366109) (lf 16241279011))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 7852236853) (lf 66526963769417) (lf 3506487)) (node (lf 963853893275631750) (lf 33539064487963) (lf 15101264080) (lf 3506539)) (node (lf 123705863905425) (lf 6912811079) (lf 134156727894226) (lf 123155503644696)) (node (lf 102266058326154) (lf 123709085524113) (lf 8658067553) (lf 835630)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 35737416622125) (lf 133605092909203) (lf 3522823)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 101167352135846) (lf 9150593986187843240136) (lf 3342661)) (node (lf 1269787) (lf 68723570860061) (lf 1612345848116297766) (lf 3539321)) (node (lf 1876137) (lf 15638143177) (lf 139104664330421) (lf 10469818396))) (node (node (node (lf 13745036271623) (lf 123158187999296) (lf 13745036271623) (lf 13745036271623)) (lf 32439284441139) (lf 16443449557) (lf 3522847)) (node (node (lf 14161436819) (lf 16912449638) (lf 14161436819) (lf 14161436819)) (lf 66524279119897) (lf 14698561690) (lf 3473751)) (node (lf 120409073885339) (lf 12953518256) (lf 1630362445917470794) (lf 9663963152)) (node (lf 1384489) (lf 5436448843) (lf 136905641238713) (lf 14362001443))) (node (node (node (lf 9597722763) (lf 1876163) (lf 9597722763) (lf 9597722763)) (lf 133602945163411) (lf 118211594469526) (lf 3506479)) (node (lf 3691175943) (lf 136902151184565) (lf 68725987057693) (lf 3408231)) (node (lf 19193348118) (lf 11953940565911115726914) (lf 1941681) (lf 138548129792016)) (node (lf 8560118009301034123400) (lf 22414966854) (lf 14020102025498824900668) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 14362165334) (lf 112711552966797) (lf 112711552966797)) (lf 16443187381) (lf 123709622509781) (lf 3391803)) (node (lf 48932092846089) (lf 1414163272303001626) (lf 1859683) (lf 3309933)) (node (lf 1335331) (lf 6912794631) (lf 2007157) (lf 10201415704)) (node (lf 7315234859) (lf 1728595) (lf 8657838145) (lf 16912449582)))) (node (node (node (node (lf 2617434119) (lf 123157785346106) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 8929188018558074372242) (lf 3211543)) (node (node (lf 5570224147) (lf 1876070) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 9150593986187843141784) (lf 3408207)) (node (lf 6107144219) (lf 68723839311901) (lf 66527500755017) (lf 3391869)) (node (lf 1026919682631073954) (lf 6107537483) (lf 9298262528114529304756) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 12885770304) (lf 92919001391241) (lf 92919001391241)) (lf 63225878470707) (lf 48934106587159) (lf 3260709)) (node (node (lf 117108525703317) (lf 136355683172466) (lf 117108525703317) (lf 117108525703317)) (lf 66524279021593) (lf 53332555817037) (lf 3391835)) (node (lf 981870491076804746) (lf 106115221553312) (lf 1941613) (lf 102264245534736)) (node (lf 3825606697) (lf 7315529805) (lf 136905574121656) (lf 15033172003))) (node (node (node (lf 13624270987) (lf 1597546) (lf 13624270987) (lf 13624270987)) (lf 8929043885775664726162) (lf 53332287348809) (lf 3244337)) (node (lf 84023517546404981246148614) (lf 136902151184537) (lf 105181121517887267174711324) (lf 3178857)) (node (lf 19193348118) (lf 1745097) (lf 129757943038128) (lf 10200924184)) (node (lf 58827831877675) (lf 5436416017) (lf 16980541676) (lf 12885426222))) (node (node (node (lf 9597698182) (lf 123159932829786) (lf 9597698182) (lf 9597698182)) (lf 31339772796967) (lf 136904298930391) (lf 3522875)) (node (lf 101715094462613) (lf 12550815914) (lf 827491) (lf 3391859)) (node (lf 811043) (lf 1646665) (lf 68727329415221) (lf 10469269532)) (node (lf 11879686315) (lf 63228026216531) (lf 3195139) (lf 13087719478))))) (node (node (node (node (node (lf 1138823) (lf 15369420854) (lf 1138823) (lf 1138823)) (lf 1062946280693907596) (lf 102158438002440724053245970) (lf 3326211)) (node (node (lf 114908697059469) (lf 133055537627226) (lf 114908697059469) (lf 114908697059469)) (lf 1396146674501828630) (lf 136904298930389) (lf 3522881)) (node (lf 119309428007049) (lf 35738222026797) (lf 1908965) (lf 3277173)) (node (lf 434221) (lf 7047094345) (lf 139104933028083) (lf 105563585773596))) (node (node (node (lf 10134610055) (lf 133053390143546) (lf 10134610055) (lf 10134610055)) (lf 12953460909) (lf 6241820755) (lf 3391773)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 51133398212635) (lf 3162451)) (node (lf 6107127819) (lf 70922862567481) (lf 16712016041) (lf 3441023)) (node (lf 30239724199943) (lf 7181262859) (lf 66528305946681) (lf 12482723875))) (node (node (node (lf 900812294652502150) (lf 14362894422) (lf 900812294652502150) (lf 900812294652502150)) (lf 92487031319405306755432466) (lf 1540278906820018198) (lf 3326247)) (node (lf 1677910023) (lf 106115288719529) (lf 68725718605901) (lf 3244381)) (node (lf 86322065875085) (lf 811075) (lf 13429788191944442740780) (lf 123154966773776)) (node (lf 11342766217) (lf 15906513101) (lf 70926889558125) (lf 1335398))) (node (node (node (lf 15944059559947) (lf 16912449603) (lf 15944059559947) (lf 15944059559947)) (lf 7852171315) (lf 66526963769429) (lf 3408183)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 1585337444088905808) (lf 3391851)) (node (lf 123705863938193) (lf 1026937276964864194) (lf 1666395641519685682) (lf 13087473688)) (node (lf 90068884532266470469812234) (lf 123709085556881) (lf 16980541676) (lf 15033172014)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 166029477404710) (lf 133605361361107) (lf 3514795)) (node (node (lf 7674638256168252850316) (lf 15369764960) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101717107957911) (lf 123709622395033) (lf 3227973)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 57731273482279) (lf 3375481)) (node (lf 1482915) (lf 15638012103) (lf 139104664576181) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 14564368595) (lf 3440927)) (node (node (lf 14161207443) (lf 868454) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 1558295504352788506) (lf 3359063)) (node (lf 102814874558611) (lf 1441222253865271344) (lf 59930565173291) (lf 3309953)) (node (lf 88859811120682653817520134) (lf 119860459299010) (lf 13872496542763149099064) (lf 1597475))) (node (node (node (lf 5033385995) (lf 15033983072) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 972895731106496662) (lf 3408175)) (node (lf 3691175955) (lf 136901614297257) (lf 53332555767837) (lf 3490145)) (node (lf 87971467575436) (lf 1859779) (lf 139104127393965) (lf 9664544784)) (node (lf 15637815465) (lf 183623811153990) (lf 68727329366077) (lf 16241680498))) (node (node (node (lf 95118293049483) (lf 14362124374) (lf 95118293049483) (lf 95118293049483)) (lf 12416622771) (lf 53332287234073) (lf 3522871)) (node (lf 963870385950048390) (lf 33539064422427) (lf 15101264032) (lf 3539307)) (node (lf 123708011454617) (lf 56630687899719) (lf 134156727894194) (lf 10201374744)) (node (lf 1417261) (lf 14027399313) (lf 8658067521) (lf 868398)))) (node (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (lf 26941189365777) (lf 133605361344659) (lf 3391755)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 101167352135830) (lf 8265118743802991411352) (lf 3244363)) (node (lf 1946378259) (lf 35738221977629) (lf 1612345848116068390) (lf 3187075)) (node (lf 1482925) (lf 14564270217) (lf 9298276040563618513108) (lf 10469851164))) (node (node (node (lf 22541666230281) (lf 12885729344) (lf 22541666230281) (lf 22541666230281)) (lf 63225610018867) (lf 14564368533) (lf 3178789)) (node (node (lf 46732801187861) (lf 16241279082) (lf 46732801187861) (lf 46732801187861)) (lf 35737953443865) (lf 14698496154) (lf 3490135)) (node (lf 120409073868947) (lf 12953518240) (lf 1630362445917470762) (lf 10939924496)) (node (lf 3288670247) (lf 6241755211) (lf 136905641107641) (lf 14362632278))) (node (node (node (lf 10403029131) (lf 835651) (lf 10403029131) (lf 10403029131)) (lf 133603213598867) (lf 1777753) (lf 3522863)) (node (lf 5838659591) (lf 136901614280857) (lf 68725718556701) (lf 3424615)) (node (lf 19193348118) (lf 1646787) (lf 1908945) (lf 85772107743256)) (node (lf 1400875) (lf 1712209) (lf 14020102025498824769596) (lf 16912769148))) (node (node (node (lf 918828891648401546) (lf 133055269191766) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443154581) (lf 136903762043093) (lf 3440955)) (node (lf 10330573011789929414664) (lf 1414163272302936090) (lf 63229100089443) (lf 3342701)) (node (lf 319523) (lf 56630687883271) (lf 68727597867123) (lf 133051108442136)) (node (lf 4094042157) (lf 50033618231379) (lf 14167680481138641207360) (lf 102266795671606)))) (node (node (node (node (lf 4764917767) (lf 12483076154) (lf 4764917767) (lf 4764917767)) (lf 35737416572945) (lf 8929206032956583854226) (lf 3375385)) (node (node (lf 3422773267) (lf 868453) (lf 3422773267) (lf 3422773267)) (lf 35737953558581) (lf 9150593986187708924056) (lf 3440975)) (node (lf 50031738724379) (lf 68723570810909) (lf 66527500754985) (lf 3416479)) (node (lf 1368103) (lf 7181279307) (lf 9298276040562678857908) (lf 376867))) (node (node (node (lf 110511187435657) (lf 133053792796736) (lf 110511187435657) (lf 110511187435657)) (lf 63225610002451) (lf 48934106488855) (lf 3309861)) (node (node (lf 954862087250813074) (lf 138554706460786) (lf 954862087250813074) (lf 954862087250813074)) (lf 94298575369917379513745432) (lf 68725987057755) (lf 3473755)) (node (lf 981886983751221386) (lf 1597507) (lf 68726792478797) (lf 105562780467216)) (node (lf 7046832169) (lf 7315628109) (lf 136905573990584) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3162419)) (node (lf 118207768879251) (lf 136901614182553) (lf 1843297) (lf 3211625)) (node (lf 88521223381137) (lf 1876169) (lf 1990771) (lf 100065759117336)) (node (lf 32438747488267) (lf 6510223377) (lf 16980541676) (lf 548910))) (node (node (node (lf 1187857) (lf 14630559834) (lf 1187857) (lf 1187857)) (lf 31339772796951) (lf 123709622509721) (lf 3277117)) (node (lf 119307817394327) (lf 12550815898) (lf 860261) (lf 3424627)) (node (lf 1368227) (lf 5436416071) (lf 68727597867061) (lf 10940022812)) (node (lf 15906218155) (lf 50033618214931) (lf 3227907) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd9a461c4110899 0x1c8c31548c58726 0x231e0ab86830c57 0x1b5c464c7130ca1) (w 0x233623887729197 0x55a467c7230d05 0x222441488d18252 0x1a1e308868691a7)) (q (w 0x233645988cd1121 0x207246ac7130e21 0xe4c24f48d78252 0x236e241836691b3) (w 0x1c3a46ec7230c99 0x18ac36648df8c56 0x17a2471c15b11c3 0x16b2309c6130e42))) (q (q (w 0x1c82388c60b0e22 0x17a436688e58e46 0x19ca474c4e911cf 0x183436c46738e46) (w 0x1c3a475c5190db3 0x23b62f488e591ca 0x2312326c8cf0c99 0x184431a48ef8782)) (q (w 0x186e368861a8c6b 0xbf2478c1a90415 0x1cac2f448f384a6 0x23de319860f11eb) (w 0x23e62f486110e59 0x23ee32986fb0c61 0x56247ec19f0535 0x78410648ff8252)))) (q (q (q (w 0x60c12b80189203 0x197e38b865e9207 0x24160c582450c6e 0xca2483c2a90509) (w 0x9d42cf49098616 0x15fc18785d49217 0x23ec0ac457f8bd6 0x243e064815a921b)) (q (w 0x177a488c26f04b1 0x19cc341491383fe 0x17b4185832b05e6 0x5840b18834922b) (w 0x13c421788ee922f 0x246625b84b509de 0xd54363870d0d1d 0x12142e044db89b6))) (q (q (w 0x2476169819c9237 0x6248fc5250b75 0x422490c8470f6e 0x1b443674923859a) (w 0x249637d86a08d9f 0x1db2493c3eb09e5 0x1a8a494c7630bea 0x182c33446a38da2)) (q (w 0x24ae47084e68c17 0x1aee36687230d75 0x19d233dc60f0cf5 0x24be316892d8e3e) (w 0x207233dc67b0d81 0x2262498c8130bea 0x17d441949338bde 0x1eec00c493590fa))))) (q (q (q (q (w 0x21a400c47bb9096 0x1eb400c49378fae 0x213c00c47ad905e 0x1ea400c47bf8f7e) (w 0xb2419b47a9902e 0xd5430486949273 0x1c9c2f4493b8c82 0x23e647c866e8e4f)) (q (w 0x24f62f182030671 0x236a48ec2d91239 0x1834329447988f2 0x142428585de91b7) (w 0xd2c1a684b0927f 0x250e307866c9283 0x1aca4a2c6330512 0x251e31786b38e26))) (q (q (w 0x1c8c3574949888a 0x252e305862e8d5f 0x250e31989430515 0x1e963fe87a50031) (w 0x17a432986fb0e51 0x195a4a7c20f129b 0x1ae410786578c22 0x254e359869e92a3)) (q (w 0x20c43ff82a910f1 0x1ffc22f880e92ab 0x1c7c38e49579006 0x183e307863292b3) (w 0x6724adc4850b7d 0xaa444b495d8392 0x19824afc803106a 0x91e31e82470c06)))) (q (q (q (w 0x180e43887b70339 0xbf23dbc68b06a9 0x24724b0c1810306 0x67248ec961127e) (w 0x24743ebc8ad0fae 0x19024b0c2d305b2 0xbf2304c18b0c12 0x2572320c33503fa)) (q (w 0x16fc2e0850b0b16 0x142c2b7495d82fe 0xbf24b2c50512c7 0x11424b3c2ff00be) (w 0x60c14d49698826 0xd3422a496b82fe 0x24b4333496d8692 0x25c62c3856e92df))) (q (q (w 0x1a6e36687230d35 0x21024b9c71f0d79 0x13b24bac5ef0bd6 0x14941b3897787ca) (w 0x25e62df85c10b22 0x16ea4bdc5f310f1 0xf94278497d8b0e 0x2606492863092ff)) (q (w 0x17ac44b498387a6 0x17c442049858bda 0x17cc44b4987906a 0x203a4c3c9870bea) (w 0x1ad24c4c8030be2 0x19a24c5c5170db2 0x89c19c46699192 0x26360b783369193)))))) (q (q (q (q (q (w 0x56a4c1c98302b5 0x1836329860d0c62 0x1f8c329c94902b5 0x2646389869e931f) (w 0x264e45883fd1105 0x265618583090f39 0x17a419688cf0e41 0x1fd24cbc31d119f)) (q (w 0x624ccc781063a 0x623d0c7a10fc2 0x224a4b5c96d12d6 0x9c4060499b89ee) (w 0x1e3c08e887c8183 0x22442f888b2933b 0x1414285856c933f 0x268e306820e9343))) (q (q (w 0x1e520d9c17f0365 0x1caa4d2c8230236 0x18ce319872b8da2 0xbf24d3c8f702b5) (w 0x142c2de49a98492 0x117c3f949ab8a0e 0x132c43e49ad8fc6 0xbda4d7c78f1132)) (q (w 0xb924d8c31503c2 0xcba4d9c191032e 0x1c4c37f49b58436 0x113a33bc677136f) (w 0x220a227c349069a 0xbf24dcc8010352 0x9bc17f49bb8466 0x26fe341832a937b)))) (q (q (q (w 0x18dc4e0c7170bf1 0x78c4e1c18b000a 0x15e42d649c583b6 0x272638f86fc938f) (w 0x1b524e5c1e10421 0xcb236ac6fd0e3e 0xc2c326c20d0c9a 0x17e400249cd8436)) (q (w 0x15d42ea45f98bf6 0x273e2bb85668bf7 0x1de24e8c71f0c9d 0xcd24e9c2a70552) (w 0x7843f949d5845a 0xaa43ee49d79052 0x6a410849d98fb2 0x1846308867c93b7))) (q (q (w 0xcba33ec1a90a31 0x15d42ee49dd8552 0x27862ba85e093bf 0x17824f1c4350b35) (w 0x274437e49e584e6 0x158c29e89de8dfb 0x279e09b84b493bf 0xbd2375c6fb0dd5)) (q (w 0x78429c49e9847a 0x27b638f86e693d7 0x10c420e49ef8cce 0x27ce163833493e3) (w 0x178a4fac4f70a75 0x1c4c37449f78a7a 0x1ba62b185350dfe 0x1b9a37fc61105e5))))) (q (q (q (q (w 0x6a414246e793a2 0xd2c1a684b893a3 0x1a9e38b86a693f3 0x16442f049fb8d16) (w 0x27fe157884093fb 0x12e2500c5e31085 0x1c4c36b4a038822 0x281e18a8786940b)) (q (w 0x2826016803108a9 0xd9a505c38d08a1 0x82a506c47508f6 0x12341b346698cd2) (w 0x2846119829a941f 0x16ec2e082750b39 0x285623285ac9427 0x285e41d84f71079))) (q (q (w 0x16ea4efc9df0a69 0x1bac29c4a198aea 0x287646d820c9437 0x287e14b81c50365) (w 0x1d6c00c4a218536 0x2704345475b8ece 0x270a345c355000a 0x624e0c2350476)) (q (w 0x72c172418d831a 0xd9a511c339066e 0x142c5094a2587d6 0x13d42b74a278b76) (w 0x28a6129829a89eb 0xd6c1b0849b09dd 0x28b628d85bc9457 0x62a517c2c7066d)))) (q (q (q (w 0xe4c277493b9276 0x10d42ee4a3189e2 0x28ce1f2855306ce 0xd9a27cc50509f1) (w 0x210a020c1950082 0xbfa51ac5ed0bea 0x10442284a3784a6 0x28ee20784b49473)) (q (w 0x28f62dd81d30b7d 0x1fd2505ca0b08a9 0x91c0c54a3f8bc2 0x290647084e4848f) (w 0x15ca521c0cb02ad 0x1c7c3164a4584a6 0x29264978158948f 0x23962f488e50b59))) (q (q (w 0x239c2724a4b8aee 0x12a44b98724949b 0x17b425f8a4f8bd2 0xdc15e80fa94a3) (w 0xe741d2868a806f 0xe9649782f681f7 0x12d425880610761 0xa1c4a5815a94a7)) (q (w 0x17bc18e832a94ab 0x9cc2b5859a94af 0x14ec178856894b3 0x941c8804685e3) (w 0xe460b08336808f 0x234435eca470d79 0x1a2a523c129095a 0x17a21ffc3ff07ee))))))) (q (q (q (q (q (q (w 0x297637d8a5b8e52 0x297e247848906cd 0x2892507c487141d 0x4742564a2587ca) (w 0x9cc17e4a618746 0x56447084e894c7 0x46c0ab48e187be 0x299e25f84ac94cb)) (q (w 0x1aee25586bb09c9 0x18ce2f4863302b1 0x1b042b186d10e05 0x29a6129856e8e07) (w 0xf3a535c8f9050d 0x1a8234dc4e90d36 0x29b61ea8a5d94ba 0x56a537c8f702ad))) (q (q (w 0xa1a538c3d11302 0x251c0ad4a739296 0x25240ab4a758886 0x29de1ed84e89293) (w 0xcea53cc47109c9 0x1c942f44a7b8456 0x1c7453ec71f0e4b 0x17a439586b68e3b)) (q (w 0x29fe1b884450e57 0x174a540c4d51499 0x1a541aa4a838e3a 0x2a16072875c8d2b) (w 0x1ada543c55b0b75 0x5b427946b78da2 0xbe4308872c9513 0xdec2264a8b8bd2)))) (q (q (q (w 0x19be344866e951b 0xbe226802f08a1 0xce2547c31505e9 0xbc5464a91845a) (w 0x2a4e16785c0951b 0x6ca54ac47d09d9 0x2a5e14a8297005a 0x55a54cc3710881)) (q (w 0xf1c2764a9b81b2 0x2a76206847d06ce 0x16c254fca8709d9 0x1acc22148ed91da) (w 0x2a8e16382949543 0xa5a552c72b0881 0x92c2b74aa7815e 0x1a3c1aa4aa98b16))) (q (q (w 0x2aae06c82868d1f 0xbdc33aca7d0ce9 0x2ab621885ba94fb 0x2764157816f0eb9) (w 0x161c2ee4aaf8fb2 0x2ace23e8a8c9563 0x139a55ac12905f1 0x17a439087230d9a)) (q (w 0x175a391c4bf0e43 0x39424f4ab78aea 0xd5255cc44d08aa 0xaec3ae46938d26) (w 0x15cc139859e9577 0x6ec2914abd8ada 0x1d720ddc5130a32 0x115c238845101be))))) (q (q (q (q (w 0x2b062f68a4c957f 0x18c40ac4ac3897e 0xf4c562c6a10df6 0x27ee4fd8354958f) (w 0x1b02564c48b0b7d 0x19d417a46c18da2 0x276415d8a848ceb 0x10d454649d98fba)) (q (w 0x1b5e4c886d6950b 0x17ac3fa858d0bb9 0x2b2e1b883ce9323 0xf4a552c3711549) (w 0x1bec22986a106d2 0x17a44d387290186 0x1bee06188fc8d43 0x302394c2cb0b7d))) (q (q (w 0x61427c40c1814e 0x97e0c1825e89f3 0x106a2cbc50b0b2d 0x142c2cd441b869a) (w 0x1676285859c8b37 0x107a12ec18304b9 0x6040f5441f869a 0x10661a6841883d7)) (q (w 0x108220ec34d0839 0xd241bd4421869a 0x1666285859886f7 0x96212dc18304b5) (w 0x142c48542598306 0x167e285859e91fb 0xec20f6c18103d9 0xd2c1d743b18696)))) (q (q (q (w 0x23be1a588ee875f 0x2442295c5070a55 0xd344f8490b8306 0x278e28589e29223) (w 0x14824f8c50b14b1 0x140c2c1452189fe 0x29662fa84e88b07 0x79a1d5c3430755)) (q (w 0x13fc29141e782f2 0x161628185848a47 0x9122c0c5030b01 0x5ec121424582f6) (w 0x151e28085468487 0x10222a2c5010a89 0xd142024409868a 0x101e1a28406880b))) (q (q (w 0x24120d7c177035d 0x5e44e2490582f6 0x3ee1a180fa938b 0x25e21ffc34507fd) (w 0x17bc4cb49799356 0x18163028004932f 0x12303c6070009 0x17fc00245fd8bfa)) (q (w 0x1630080048bff 0x14a010c6150041 0x18dc0c540538c2e 0x185631c818a8c03) (w 0x62a30bc63b0315 0x18fc0c546378c7a 0x18e634683548317 0x17a21aac69106a9)))))) (q (q (q (q (q (w 0x1cbc2fb45e98e5a 0x189e38f86268bef 0x1882029c71f00a5 0x1b4431446218e26) (w 0x8634480208c53 0x192231dc7170c85 0x1c642fe463d8e2e 0x185638c86148bfb)) (q (w 0x1b8231cc7190c71 0x1c342ff463f8e1a 0x185e38686168bff 0x12321c70d0d1d) (w 0x1be431b40058df2 0xd5637c83548c6f 0x1812324c6cb0d55 0x1b2c34946058d96))) (q (q (w 0x189634086248d13 0x1992323c6810c8d 0x1a0430346658d02 0x5fe0bf80188c0f) (w 0x620c7c18f0031 0x5d400c4185830a 0x6060c0801882eb 0x620c1c1830031)) (q (w 0x1f0c00c46818f62 0x1a3e3e380188d1b 0x62348c7cf0031 0x1f4c00c46938efe) (w 0x1b2e3e580188d57 0x67200cc7370031 0x440ce400b8016 0x5600a819c8023)))) (q (q (q (w 0x13e20cec7b30339 0x10c44f846d1869e 0x6161a781848dc3 0x1a020bac7af02e9) (w 0x214c346433f867e 0x67642a819c8d03 0x1a42346c8590d1d 0x1e24349468f90c2)) (q (w 0x1a4e43286aa8d23 0x62355c85d0d95 0x17bc48440198e82 0x1be61f58a328d97) (w 0xf52386c5ed0e45 0xe8c5654713924a 0x1c6652d89250e2f 0x1fbc3f2871f8fc6))) (q (q (w 0x2a342f587ed07ae 0x162427687f50fe6 0x13e42b684350b1a 0x1c643f7472d8fc2) (w 0x1fac1b3840d0fc6 0x264238cc7ed0fc2 0x155c2dd472f8aa6 0xf5c38c872f0fe6)) (q (w 0x1cb4217843109da 0x1f943f087eb06ce 0x1c5e1eb87168e33 0x15b2396c11f151d) (w 0x294a397c7e109f2 0x1fac1b38719081e 0x8c0d947198fc2 0x4400581828e6f))))) (q (q (q (q (w 0x1d740948a428eff 0x324535478982c6 0x12ba3d7c7d9155e 0xcaa3d8c1290746) (w 0x1ec43ed47b38612 0x23d436087af04a6 0x25dc23f875d0466 0x15bc05a841b12fe)) (q (w 0xd843f787e109f2 0x1cbc1fa87e50e32 0x23d436087b08f5f 0x1ebe3d787f28f63) (w 0x1e043c4871709e1 0x2494307892d0e5a 0x1e2652d88f50e4a 0x1c623e1c3a3149d))) (q (q (w 0x28843ec47c792ee 0x23d435b8443019a 0x1d7400480af016a 0x11f424887e30836) (w 0x1cbc1fa87c708ae 0x1cbe38c83610f5e 0x17ac3fa85490bb9 0x1f2e0648a548f5f)) (q (w 0x5bc165875d0fb2 0x17743fa85ef0fba 0x8cc05a841b153a 0x13bc1b087eb0fc2) (w 0x1ebc3f985bf053a 0x1f8427c856d0ade 0x15ba3e7c7190e5e 0x11f43e9c41b016a)))) (q (q (q (w 0x15b43d787f30f9e 0xd843f084f90e5e 0x15242f1472f8e32 0x13e43f58abd0f5f) (w 0x1f3e38c83610fc2 0x214e28e851f1275 0x1c7a42ac5b50669 0x1fb427683d7151a)) (q (w 0x1c7e3f087ef0fca 0x62c1d485410a69 0x14441b7868907fe 0xfdc0dc82a1035a) (w 0x110c535828b088a 0x19bc12987d9019a 0x17a43ed89ed0d6e 0x1d743c4872511ea))) (q (q (w 0x115c23e84910fc6 0x1fa42b982330e3e 0x1f8427c879f0fbe 0x1f9438c83b30fda) (w 0x1f3c2c387f50fde 0x17c0f543f78e5e 0xbfc17e819707ff 0x240578a208a23)) (q (w 0x1e2609e82fe8e3f 0x1a0a3e7c0b305fd 0xa5c55749098c26 0x184c38785ad053a) (w 0x115c3e7841b0896 0xfdc2b5836109e2 0x15d43e387f307ca 0x1ec24bfc7190e5e)))))))) (q (q (q (q (q (q (q (w 0x1f944bf87db07ea 0x1f623d8c3f70fde 0x1adc22180cd0e3e 0x1f8c20d875d11ea) (w 0x115c3d8847d0922 0xfdc1fa856b0f8e 0xfde397871906c2 0x1fcc2f587af0fe9)) (q (w 0x263a3e3c7190f63 0x5bc22b875d0192 0x1f8c1b884f109da 0x1fb452287d91566) (w 0x1c641f287e109f2 0x12b429885da92ff 0x24b44b9895905ee 0x132c18a862d0a63))) (q (q (w 0x1d743c081291486 0x13c43f1816f02d2 0xf944bf87db152a 0x161c3fa85ef0fba) (w 0x15d438c87ef0f8e 0x25fe35e81588bb7 0xd843e78a950835 0x1ac4221499187ca)) (q (w 0x32c26583150a62 0x115c3ae87810252 0x13b43f1816f02d2 0x26443ed8a9509e2) (w 0x1fd42f787dd07ca 0xfd42b587b10b0e 0x1cbc2ba83f70bb6 0xfde3f287190fde)))) (q (q (q (w 0x14c63f585e31579 0x1d7447a860f1485 0x14c454a84910fc6 0x4541e183c109da) (w 0x1f8427c84b50962 0x115c552453186c2 0xfd420887e312ee 0x1c641fb87ed0a62)) (q (w 0x2a2edc7c70a63 0x1f742ae8227045a 0xf0c3fa81830bde 0x162c2c385b3075a) (w 0x15b42b984b10162 0x1cbe3f587e1096a 0x18d43d8c0cb02b5 0xfd454c87c78d72))) (q (q (w 0x12443f1875d0e5e 0xf942768a9508ae 0x13e43f685310bb6 0xfde38c83f70fc2) (w 0xf52298c7170fdd 0x10c42b945db92a6 0x2b141ea47178ade 0x5a43c0811d0e33)) (q (w 0x35c06886068e5f 0xc6c304497782b6 0x27c61eb83d09323 0x106a519c4cb14c1) (w 0x32c4d34a4f815e 0xf4254ec75d151f 0x59c2784aa594ba 0xcda566c3e71597))))) (q (q (q (q (w 0x6fc3044acf853a 0x2b4e484832e95a3 0x1ab256aca4905ed 0x2c3d04ad78c0e) (w 0x178256cc011002a 0x153c1ff4adb8b0e 0x2b762f182ff05fa 0x178a562cac507a1)) (q (w 0x4745214adf878e 0x5bc0b4875d0f02 0x13d611984f495c3 0x2a8631784651541) (w 0x178a571c29d0669 0x70c14a4ae58786 0x158c4db869e95cf 0x2bae1ba83d295d3))) (q (q (w 0x12ac256840301f5 0x2a3429887e295db 0x1fba298c7ed0fc2 0x242452b4aef89ee) (w 0xb5416d8ad895e3 0x24241954af38fd6 0x158c29685d29213 0x159a57ac9590952)) (q (w 0x251c0aa4af78466 0x2bee08e863295f3 0x10c42f04afd8f02 0x2c06061845295ff) (w 0xff457080cb1541 0x292a550c16f0eba 0x1adc2214b038576 0x2c1622b80cb11ea)))) (q (q (q (w 0x15d42b14b078eba 0x2c2e34486e29613 0x2c3623280cb14e9 0x2c12587c9c90ac5) (w 0xfdc3f887e307fa 0x13bc23a84890eba 0x2c163f087eb06ce 0x1d74588c16315f9)) (q (w 0x32c2214b1388ca 0x1c3c4f085ac962b 0x2c0c3fa8b150d5e 0x2c4c588875d0576) (w 0x2c461fe8aa10fba 0x158c380892513e1 0x10c42ee87f50aee 0x2a341d184f707ea))) (q (q (w 0x1f842a987ef0fda 0x2c4e27683f70fe2 0x7ec2a286890de9 0x1bd60b48afc83f7) (w 0x2bf630a86df0a41 0xd9c5888b130fc5 0xfdc3f887e10fd6 0x14d437586b49623)) (q (w 0xe8c1b884f70882 0x2c0c51f46b587fa 0x1d7455087dd147f 0x11d424484350fc6) (w 0xd9c5828b1108ae 0x1fc43f987e10fd6 0x2ac3d04b0587ee 0x12d40308451005e)))))) (q (q (q (q (q (w 0x2c4e2058b118962 0x1d7258bc1150c65 0x2c6e0b78b19961a 0xe6c47a86a313e1) (w 0x2c762768b17096e 0x1f9258fcb130fc5 0x294a58ecb05163a 0x2c742178b218fc2)) (q (w 0x1fac1b38b050fca 0x46c0ac4b058fc2 0x2c8e0b48781163b 0x1f8c34e83fd161d) (w 0x15d42188ab30a62 0x155c3f685bb09ee 0x121c1fb87f109da 0x14c63f087eb06ce))) (q (q (w 0x294c592c5571559 0x1cb2593c48709da 0x14c45824b298c22 0x2c12298c7e50fde) (w 0x1f843f58367164e 0x16442ee45318a62 0xfd41cd84b0960b 0x2cae1fa8450964f)) (q (w 0x175c14e85750b7d 0x47426584aa965b 0x1c7e05a871e965f 0x2c62598c3e50a61) (w 0x2cc42764b1982c6 0x2cd611982fe9667 0xe42381c7030951 0x29405f4b378592)))) (q (q (q (w 0x115259cc153029e 0x7d42a34b3b8056 0x1fac56c4b3d8a6a 0x2cfe4fd840695b3) (w 0x14f429a84f70fd9 0x14825a0c7ef0746 0x2d0e47285a90382 0x2d161d184f70a69)) (q (w 0x1f9a5a3c6090ded 0x8a456c4b49949a 0x2d3627083d09697 0x107a5a7c5771505) (w 0x2d46229844d015e 0xf522a2c6f30a89 0x1a8c2268b5386d2 0x1f0c1fa88f50746))) (q (q (w 0x293422b89ad0fde 0x2d5e118833896ab 0x27b43fa8b410bc5 0x2d065aa84bf0e4a) (w 0xf525acc3cd0a25 0x1a8c5a64b5b86e6 0x2d543f783a311ea 0x16c41358582969b)) (q (w 0x1634206856c8b07 0x160e2c185a88b1b 0x1fd45aec9e111c9 0x57c01f811096bf) (w 0x276415d875d0906 0xcf2241c29d0fba 0x27660b2833d8462 0x1ce45af829d0906))))) (q (q (q (q (w 0x160c28683cf07be 0xd9c1be83550e0e 0x13e41d185350b1a 0x1f8429e85490fde) (w 0x1fc43ef87e90fd6 0x13043c084bb097a 0x1c9c46a84bf0fea 0x23d4351872513da)) (q (w 0x1fd43f985e30fda 0x2d345a08b55097e 0x110425183d48907 0x1c9c47a86b30d46) (w 0x120c3f187ed06e2 0x114a241cb4d16aa 0x163c2b744a381ca 0x181c1d383d48b07))) (q (q (w 0x13a41ed83d90d2a 0x1f7c3f487ef01ae 0x23d436786a30f3e 0x1104222809d084e) (w 0x2d061b887270d66 0x2d361dd83b7079d 0x2d064d68b410fc5 0x1104222809d0811)) (q (w 0x2d065a087ec8813 0x1a225aac3c30761 0x2d860c58b5f87b6 0x1b7c39388d51685) (w 0x27ec2044b438c72 0x2d8e13f824293f7 0x1b1e32186c709b9 0x10125b2c3f50ad9)))) (q (q (q (w 0x2d9e2b285630146 0xc6c2ea81f90659 0x1f725b4c2b30316 0xf7c39c8b6913b2) (w 0x13543c0879f0fd2 0x14341e949d9853a 0x1edc35389d916ce 0x16a428f851d0d12)) (q (w 0x1f7c3f48a4b0aee 0x23544db85e90d0e 0x1a8c39289590e4e 0x276626684d111ea) (w 0x12d45b4c11502b1 0x27645a14b6b8822 0x13443ef87e907b6 0x1fc42748577099a))) (q (q (w 0x120c3f287f316d6 0x17a431a8b410876 0x12da4ecc8f50d9e 0x13dc29a839b16d2) (w 0x178c29e87ef0fda 0x1c944f685e90c6a 0x120c3f289d90fea 0x1f945b587f093b3)) (q (w 0x2d042f4863513b2 0x2bbc3f649d98906 0x1a9c39389b716ce 0x1fa426885770f6e) (w 0x119c236843b0fbe 0x2d0e061815695df 0x2d0c289836908a5 0x12dc2b181150b46))))))) (q (q (q (q (q (q (w 0x14d4529839b07ea 0x1f842f1853d0a92 0x1fbc27b84570fe6 0xefc1db85349687) (w 0x18d45a187e496db 0x1c9c4db8a050bd2 0x1fd43f6872513da 0x27642418b4115de)) (q (w 0x10445884aef8fe6 0x2c4457787f09623 0x1f945a089d908ae 0x18fc37949d98906) (w 0x27664ec8a4c8c7f 0x15945b380a315ad 0x12c2d181ad0ac6 0x1e843ec85130a32))) (q (q (w 0x113401780e506d2 0x1e7c3ef8abf08a2 0x1d74233845f08ae 0x150c29a4abf88e2) (w 0x17e434a8601073e 0x8fc0d2804b0c0e 0x39407187d90f42 0x14541b4837508a6)) (q (w 0x15a42d1857b0a26 0x2afc1fa84130ac6 0x115c3cf87df0fd2 0x1d743f2846708da) (w 0x27b43f684f708e2 0x1c9c3928a05136e 0x27644d687f10fde 0x269a2a1c4830fe6)))) (q (q (q (w 0x1e8622885a38186 0x26b422b85430822 0x120e4ec84830fca 0xf42060c0c1021d) (w 0x15ac17f45438736 0x4d417f49ad8bc2 0x24ae495815693b3 0x107255fc0630601)) (q (w 0x1f7256bc4b70166 0x123c3ae8b031636 0x289448c84ed08ae 0x1f8c3f987eb0fc2) (w 0x2cc1ae84830fce 0x2bbe59083f5083a 0x233a581ca2509e1 0x14f42ae4b218616))) (q (q (w 0x265c19282130baa 0x5bc28d87810fba 0x126c2d488e502c6 0x1f8458184ed08ae) (w 0xd843f985770fd6 0x1c9c46a853107ca 0x120c3f3872512b2 0x2bbc3f84b418fe2)) (q (w 0x1d72577c35d06b6 0x115c24787dd147e 0x1f8458184ed1542 0xfac1ae87f30fd6) (w 0x2d0251fc4830fce 0x1f92550c7f515de 0xd742cb8aa1147e 0x1fc43f187f51682))))) (q (q (q (q (w 0x1fb43598a988b2f 0x115c52983f50e4e 0xfac1ad87e109da 0xfd42204a3f87ee) (w 0x2bbe2d385d69543 0x1f9c2cb8a3f0fc5 0xfd458c4a3f8906 0xcac27c8999157a)) (q (w 0x123c3ee875d0576 0x1f8458184ed15c2 0xd743f187f30fd6 0x120c3f383f707d6) (w 0x1f942f486870c6a 0x1f3a2cbc597147e 0x292a3e7c41d016a 0xdc422249999576))) (q (q (w 0x2c0c23a84ee947f 0x115c23f89989577 0x13b41f58b309333 0x1f9c2cb899915c3) (w 0x1fd43f887dd0906 0x11ec49349998fe6 0x2cc623d8ae09633 0x1f9c2cb899907ee)) (q (w 0x2c641fb49998906 0x2d060618b2a9633 0x12d45a1c3f50acd 0x56414b81150466) (w 0x183c061829d155e 0x23d44d38a4b136e 0x1fd43f885770e4e 0x1fac2cb8abb0fe6)))) (q (q (q (w 0x2abe24187e70fc2 0x2aec55786f50fc9 0x2ccc22b87eb0fc2 0x120c3f385971332) (w 0x2abe1198b428deb 0x454599c2ff08a2 0x30c59181590fb6 0x23d44d389b70c1e)) (q (w 0x1bd423d89270e4e 0x120c3f389990b2e 0x1fcc3fa87f10aee 0x1f6e1cd84b68deb) (w 0x1f9c2cb8b190de9 0x25cc5974b198906 0x11340ac83f50c5a 0x13b43f2838b023a))) (q (q (w 0x1e041fb847b1622 0x266437a8b1902d2 0x120c3f387f50b2e 0x120c3f385310f5e) (w 0x120c57087e68b2f 0x2cc1d884b68deb 0x2666529841d001e 0x1f9c37a848f1539)) (q (w 0x2cc43f185970906 0x120e24187e70b2e 0xf42247c2530529 0xa7419545979302) (w 0x2a7616583348deb 0x277a2e6c5cd0a69 0x12d425b83f50736 0xa64137825e93bf)))))) (q (q (q (q (q (w 0x115c2df4b198536 0x2c8e1958a4d053a 0x2cc620080d1088d 0xd9a5a1c37107a9) (w 0xd9a5b7c48108ee 0x284a245c4930916 0x12c25b8c35d0a4a 0x2c242dd4ad795ae)) (q (w 0x2dce16e85c09613 0xcb25bac30b0655 0x10c45294b778616 0x1f8450985bb06c2) (w 0x168c2294b798fd6 0x144c1b483710fc6 0x13dc2418b790a36 0x1fc43f68727140a))) (q (q (w 0x17345b34b798fde 0xf360dd8371079a 0x1a243db86e30d4e 0x29341ed83d9099a) (w 0x184c36684f709d2 0x27b439389b7140a 0x1fb45bc84570e4a 0x16843ef87e90fea)) (q (w 0x1f9c3f287f10906 0x1a8c5a145cd8fde 0x164c16285bc96f3 0x27b458b89de96f7) (w 0x13dc3938725136e 0x1f943f885cd0fda 0x164c2f045cd8fde 0xc04058825c96fb)))) (q (q (q (w 0x18d40ac4b7f85fa 0x2e0e57085cc9703 0x158a5c2c37107a5 0x13dc5c3c727136e) (w 0x2e2e1fa84b49713 0x32c0ab8443022a 0x183c248875d08ae 0x1f8c3f288f50d6e)) (q (w 0x17342418b8308fa 0x2e0e128829a8b9b 0x14c25c6c24905fd 0x1a2a298c35d06c2) (w 0xdd41b6804d0a7e 0x13dc289853b0a6a 0x28144f68a670fda 0x1c941fd84030d82))) (q (q (w 0x1fa43e188f50e4e 0xe8c3f8879f0fbe 0x146c2e684bf0fde 0x284c1ae8a8c971f) (w 0x1f0c1fa83fd0fc6 0x1fc424187eb0fc2 0x2e3c2e684bf0fde 0x14d2509c7e70fea)) (q (w 0x1fb427b8b8f93ee 0xe8c3f8872513da 0x284e50985cd0fde 0xda41b88b510fc5) (w 0x144c28d8a269723 0x13dc3938a051722 0x1fbc3f884a10fda 0x284c29884830b9a))))) (q (q (q (q (w 0x6ec31f85469727 0x14ec1c383bd03ea 0x27b41e785130a6a 0x1c9c39286a3140a) (w 0x1fb427b8b9111ea 0x284c2988b930b8a 0x16843f487ef0746 0x1fc42e684a10906)) (q (w 0x7d422b8ac283eb 0x2a62298c5cd0fce 0x2b0c3f3463f87fa 0x1fd25c8c4571427) (w 0xe8c27b8531171e 0x1fb439289ed0fde 0x2c1a298c7f10b9a 0x11f43f183fd0922))) (q (q (w 0x1fc40fa84830a62 0x1cac31f41f58b9a 0x17364db87268a63 0x15ca37ac6f5052d) (w 0x3240ab472b882e 0x2e4e1e184b0960f 0x2a325cac41116de 0x11343f08b97871e)) (q (w 0x23d43078b6a9733 0x2dae0fa8b910fca 0xf645a484cd13f5 0x1fb41b883d307b6) (w 0x1f8c47a86a30d6e 0x1fa43fa8b9116d6 0x1f9c0fa855f0fbe 0x2e545584b4988ae)))) (q (q (q (w 0x7d456d8b4896d7 0x2d943e14b498906 0x1f625b2c7ef09f2 0x2d925c8c28f14d6) (w 0x1f9c25f81f50fc2 0xf6c3914b658fea 0x299c21280a1167e 0xecc3f783a30f86)) (q (w 0x2d942c4852506ce 0x1f7c3f487eb0fc2 0x12fc24181f50abe 0x284c47a86c10fce) (w 0xe0459f47238fea 0x284e27183cf084a 0x157439c81cb1695 0x284c39cc3d707be))) (q (q (w 0x1f0c29f8a670142 0x174c29e87ef0746 0x16ec2e085750b16 0x1c6c35186c10e46) (w 0x1fa430988f50d9a 0x120c0fa855f0fbe 0x1f9c3fa84bf1692 0x284e1d183d48e47)) (q (w 0x1fbc1b888f50d46 0x2e62391c7230fda 0x8cc5c84b4b8822 0x170414e84f90ae6) (w 0x104422880c31696 0x1f945a484830fc2 0xcaa5a5c1f50e46 0x6943048b658632))))))))) (q (q (q (q (q (q (q (q (w 0xb7416887dd0fb2 0xecc0f786950eba 0x2b6422e845908c2 0x103c137844106ce) (w 0x15b42b7829d07ea 0x1fa43f587e10b7e 0x1f9c241879f0fbe 0x1c8c3f287f51692)) (q (w 0xf525c8c37103ea 0x2e442ba85d30a5a 0x13e41b885130a2e 0x1fbc29385250fda) (w 0x1fd424187e10a36 0x1a8c309871b0d06 0x1c9c50288f50d6e 0x139a27ccb4b0fc6))) (q (q (w 0x162c2e9853d0e72 0x13e42dd85c10aea 0x7d430986cd0e36 0x1fd45a487e70906) (w 0x1f8c5c287ec89f3 0x1f9447a86a31622 0x14b60fa8b490e46 0x14b41ed84e113f5)) (q (w 0x1f7c3f487ed06e2 0x133447a86b70abe 0x1f8c3f387f509a2 0x1c8c3f284f91622) (w 0x1fb227ccb4903ea 0x152c2ef452d86e2 0xd9c2a48ab08e47 0x2b6c27c4739881e)))) (q (q (q (w 0x15b227cc48303ea 0x94c54b47d38fa6 0x27ee198855c8fbf 0x7d41fb848d15c1) (w 0x196a0fac48309f2 0xd9a110c2210c2a 0x2c141b344838b22 0x56408c897689f3)) (q (w 0x170e2ba85c28cb7 0x175a2f2c6e10bc9 0x69428a4ae18aee 0x3640ad41a58a3e) (w 0x2d2613189049623 0x16025a5c2cb066d 0x2582384c6890e12 0x2e4619b8339044a))) (q (q (w 0x1c225cac29d0509 0x15b2215c26d0856 0x174a384c40d0b12 0x2342215c5d90856) (w 0xe5424a4b9981b2 0x2e764bf84aa9737 0x107a5cfc6610485 0xff42214ba1885e)) (q (w 0x2e563378b949747 0x29d25d2c3fd0881 0x19ec17b4ba787fa 0x90c33286948cf7) (w 0x16fa5d5c2671753 0x15242414bad8b26 0x14942f184838bc2 0xcd25d7c7eb0fc2))))) (q (q (q (q (w 0x164c2ef4bb195e6 0x2ec62a58bb09767 0x15442ac88550bbd 0x2b642c985bc8aa3) (w 0x2156113822d15e6 0x15442f18bb19762 0x17b43ee87f30fea 0x15463f385f50be2)) (q (w 0xdd41b6897315d9 0x4740ac8ac70c5a 0x1fa40b487810996 0x7d42f787dd0f3e) (w 0x1fa62c785e08f3f 0x1c0a376c6a30dd9 0x1ad427b85c70b92 0xfdc3f187f107fa))) (q (q (w 0x1fcc22b848d08fa 0x28ca2e3c3a30bd6 0x1e042e4c11d12fe 0x1fbc2e384f302d2) (w 0x7d42f787dd0fda 0x15d458786b08b8f 0x1fbc2ee863f09ee 0x1fc41fe85490fda)) (q (w 0x283c23e83f70fc6 0x1fd43f587e1091a 0x2832358c4570b8e 0xdc43f187038f5e) (w 0x1fac3f084f10e5e 0x7d43f985f30fba 0x1ac43f687ef0746 0x7d42a885c70fea)))) (q (q (q (w 0x25fc53045c78fca 0x171c27646b1823a 0x13ba2e3c1f50aa2 0x121c1fb87f10f3e) (w 0x28941f587ed0846 0x1fac3f085eb0fe6 0x178a397c3d703ea 0x1cbc3fa87818aa6)) (q (w 0x1f940fa85510b8e 0x21545d8855c8aa3 0x1fcc2fa87dd175e 0x171e2f687f50be2) (w 0xd9c397c42f14a5 0x1f962f185490f3f 0x17b43fa85c70726 0x15440fa87eb0fc2))) (q (q (w 0x32c296898e8fdf 0x11f424887e30eba 0x14b622b85eb0fe6 0x121c1fb8ae515ad) (w 0x1f842468a0f08fa 0x154429687f50fd6 0x21563f787e703ea 0x1f963f587e10fc9)) (q (w 0x294c3f183f51635 0x1f743f2835b08f6 0x13c442a87f30be6 0x1f9c29687f50fc2) (w 0x21562a881f50fde 0x1fd442a83930fc9 0x7d43f787e70a5a 0x13b43f3452d8aa2)))))) (q (q (q (q (q (w 0x171e29681f50b8e 0x1f9606583711305 0x1d7458987e30fda 0x1f7451284ef02de) (w 0x1fd42f685ef0fce 0x15440fa87eb0fc2 0x1fb62e383d70a5a 0x17023f7c2db0b81)) (q (w 0x2ebc2f1854b15e6 0x1fb429685f50fba 0x13e242ac7e703ea 0xf941f58591150e) (w 0x1fb442a897f944a 0x171c29687eb0fc2 0x12c449285428fdb 0x2c6c3d883f50c62))) (q (q (w 0x13bc0b7875d07ae 0x17cc3ee852d0aa2 0x1fcc2f887e70b8e 0x289458f81f50fda) (w 0x1fb43f985f10fce 0x7d43f587e10b8e 0xcd20fac52d0aa2 0x10d42ce45438426)) (q (w 0x5fa2e3c5bd0aa3 0x203a3eec02d015e 0xe8c25647e18576 0x1fb61ef84e68fcf) (w 0x241242ac4711499 0x4943034983813e 0xacc5b2498f8242 0xcac13585d6958f)))) (q (q (q (w 0x864300426b8632 0x49c3024ae5842a 0xef42a34aed8246 0xc14158832a95e7) (w 0x85410c818a961f 0x5400887a49627 0xf7c39d4b1b900e 0x2d9609a8300963f)) (q (w 0x15b258dc00b1635 0x106a5d7c435085e 0x32c3294bb1885e 0x293e2178a4e8ca7) (w 0x18fa5dac3a30a75 0xbf22edc3710bb6 0xd7424e4bb7849e 0x201c58d44998932))) (q (q (w 0x8ac16c833a893b 0x2ee616983369637 0x5325ddc2250671 0x17d447a4bbd825e) (w 0x53c0528152977f 0x2f0610185e2814b 0x1ff43d289030e55 0x93c2c5856e8e57)) (q (w 0xc0405882fc9787 0x2f1e08f89b0978b 0x1225e4c11d02b1 0x83a024c10703a2) (w 0x14f429b4107833e 0x1b5636a856283a3 0x9725e5c657020d 0x1f742294bcd84e6))))) (q (q (q (q (w 0x195c10647dd889a 0x2f462a085d4979f 0x1154228838d06f5 0x15ca5e9c413071b) (w 0x9cc2b94bd58822 0x270a5ebc4110ada 0x9642b94bd983e6 0xa5a5edc41117ae)) (q (w 0x6cc0c981c504be 0x68c4e141c59632 0x13dc2b14bdd8356 0x2f864d588a897bf) (w 0xa125f1c6570415 0x9cc2ef4be5847a 0xd1c27e89c297cf 0x2fae113833497d3))) (q (q (w 0x2fb61ca838f08a5 0x1925f7c20905e5 0x1772032c1ff040a 0x6a44484bf18b66) (w 0x2bfe57f84b497e7 0x2fd611a830f05e5 0x270a508c19f1421 0x1592033c06700d2)) (q (w 0x14242ef406989ee 0x2fe6306821097ef 0x8425fdc0c9134d 0x6a44a74bfd929a) (w 0x3006561883297ff 0x194a5f9cbf31005 0x20243af8c0386e2 0x14b64e8852c980b)))) (q (q (q (w 0x29524e8c4d509c9 0x1bfc2f44c0781b2 0x1a3a604c30b0dff 0x302e45280110016) (w 0x2084008800b0f51 0x543d64c0d802a 0x303e41c800b0022 0x30462b7871711f9)) (q (w 0x20c23f6c4d50fd9 0x7aa609c83b06e2 0x7fc0f549139226 0x9bc17e4c158bc6) (w 0x16662f18598982f 0x306625f84c10f39 0x306e44484710ed5 0xf3a5f6cbed0a55))) (q (q (w 0xe8c1e84c1d8746 0xda438986be983f 0xb6c00546bf8952 0xe5c024471385aa) (w 0x30861ef84e88093 0x308e4de825d05fd 0x30643c684d51115 0x30961ef87529833)) (q (w 0x2022613c5550bbd 0x305c19b4c2989ee 0x26be60c89ae9857 0x3aa616c2db0675) (w 0xd9a617c451005e 0x6ea1f3c3e707da 0x17c17f41bb86e2 0x2d8a1f6c27314c6))))))) (q (q (q (q (q (q (w 0x2a925b1c2630136 0x18409d4aa58746 0x4ee295855c80c3 0x13b2618c5f51499) (w 0x164c2dd4c33944a 0x30de1f78366986b 0x144a61cc1350969 0x1b5428946d78dae)) (q (w 0x2d44004837a8dab 0x78429b4c3b883e 0x22642f888c0987b 0x24cc41a4985930a) (w 0xb2c14a4933946a 0x17d41538ad2946b 0x13dc4758a5a987f 0x20a4232876091d7))) (q (q (w 0x203c232875e9883 0x311616585c09887 0x311e447845f17c1 0x312622f84650ed9) (w 0x31243bc8461112d 0x21b423887689893 0x313605a825e9897 0x145a627c2730ad6)) (q (w 0x312c43c4c5186e2 0xe8c45d4c499892 0x314e13982949897 0x11324b5c96b1241) (w 0x118444a4b97972e 0x2b412f4c558eee 0x13b262bc299052a 0xdec2294c5987ae)))) (q (q (q (w 0x317616e898c98b7 0x1c4c00880150d55 0x317e16d82d51142 0x3186226838f0b81) (w 0x1272631c2dd066d 0x1e0a632c22d044e 0x28342794c678236 0x293e2258a4e89e7)) (q (w 0x2c6a634c1611771 0x5846314b1b82d6 0x2dde2f78b7698d7 0x2b823bfc0150efd) (w 0xd7c5b84ae18bd6 0x2b1e2f58ac696e3 0xcaa5f4c17d17d1 0x12046304c6d8bea))) (q (q (w 0x31be4a08a5298c3 0x2cfa55ec9a11579 0xd3439c4b3f868a 0x292e2f58a4a8e73) (w 0x2f72135c5ef04d5 0x13fc4294bdd82ee 0x26664a0899890a7 0x1e603c800700f5)) (q (w 0x2c8203dc19d0efd 0x17bc604477f8bde 0xdc41ef83d29643 0x31c64d983349813) (w 0x15ba606c8211819 0x2cea2cfc7170b3e 0xb5419b4b3b804e 0x31d627b851498e7))))) (q (q (q (q (w 0x1d5263bc2c10669 0xe8c2ed4c7987be 0xb1c1608ad88bb7 0x97c00481b298f7) (w 0x31fe1b888b498fb 0xa62640c3710f29 0x2cc2b94c83804e 0x185433882be990b)) (q (w 0x16f41398296857f 0x4400a86928ce3 0x21ea643c8a90016 0x22c2644c8770aee) (w 0x10c42284c8b86e2 0x5541d18596991b 0x165e1138a9c82ab 0xbfa647c0ab05fd))) (q (q (w 0x65c4d483ff87fe 0x324611689f29353 0x3042649c0e5052d 0x152c2f14c9584a6) (w 0x3266368859e992f 0xff42b14c9b84a6 0x152c2cc8722993b 0x327e1f2855c8b33)) (q (w 0x123a650c171066d 0x22b2651c7df0386 0x329645488a50aee 0x1a4c49b85771815) (w 0x32940058011002a 0x4400a8184994b 0xbf2653c5050016 0x92403d4ca983ae)))) (q (q (q (w 0x1676218859c9957 0x32b63cd84cb1111 0xec233fc6370cfd 0x15dc40743c18782) (w 0x32c6208856c995f 0x181a659c411005d 0x181a65ac119022e 0x4d425b4cb7818e)) (q (w 0x1ae03581449973 0x94c247802d052d 0x6c46558296828b 0x11945d1402d805a) (w 0x320e0148c829977 0xa5a65ec9c90ac9 0x112c5224cbf81ce 0x17ac38e8ae09983))) (q (q (w 0x330e2e38c448e3b 0xdc428c4cc58a4e 0x16f42a885c0998f 0x17c0318a029993) (w 0x4400a875a9407 0x332e3b8800b0ee2 0x1aaa666c5cd0acd 0x228400a80110016)) (q (w 0x23de47b88fe999f 0x334600a800b0301 0x23fc669c11b0f19 0x1bf41054cd582b2) (w 0x195c48046fd8aca 0x33662aa85e299af 0x26dc3174cdb866a 0x161c2de4cdd8aca)))))) (q (q (q (q (q (w 0x206c2ed881899bf 0x338641288271046 0x334a671c3a310f9 0x27bc1424cd38252) (w 0x2b624f7c1a9187a 0x336c16d82d50a96 0x8f427b89ee95b3 0x27bc17e8c0c93df)) (q (w 0x1a3c0c08ad90d1a 0x540058ccf12e2 0x329c0ce801100f6 0x142429e854b093a) (w 0xb6c16582d5053a 0x10a45854ad999b6 0xe0c0df85230772 0x146429d85690aca))) (q (q (w 0x7844f7820b0a2a 0x1bac36c88db09ee 0xa1433389c90cd6 0x1c8a333c1a9047a) (w 0x3243b449ef8b6a 0x25bc17c4b0b81b2 0x784405496f850e 0x2b642f14cdb8fee)) (q (w 0x33962f8872095b3 0x22543bb85f110a9 0x5400587be90ab 0x15c03b47bf8022) (w 0x23a202bc153029a 0x4743c240778be2 0x1d84065881899cf 0x1d7c06587fe99d3)))) (q (q (q (w 0x3243b94ceb9616 0x307c4054ced8352 0x83447d88fe99df 0x66008801899e3) (w 0x1a7a3dfc88f0f7d 0x2c346469f8c16 0x33ce44e8011002a 0x268a605c0151815)) (q (w 0x1d8441180c90352 0x14f41cd853899eb 0x33e61198a9699ef 0x22ca5f1cbe30bd1) (w 0x12d267dc80f0352 0xe4c4614cfd8822 0x3641444cff8716 0x340e08d8b069a03))) (q (q (w 0x13d2334c6690509 0x16ac48385150aea 0x13d646a860b140a 0x19a2682c24f0b05) (w 0x8ec14546698352 0x37c07181809a0f 0x342e10989a29a13 0xa5c686c0c302b5)) (q (w 0x1604332870a9a1f 0x21ea2c0c267048a 0x141c2dd4d118bc2 0xe8c4574d138a16) (w 0x34561e983d106e2 0x240440581a9115d 0xaa45694d17841e 0xd341ac8abc9a33))))) (q (q (q (q (w 0x2b42284d1b869e 0x19ee33d84ac9a3b 0x33c230fc62b0c3d 0x13343444cf183c2) (w 0x348615d8c6c9a3f 0x1a524c8c3191321 0x29da691c4d1099a 0x134468f4a7788da)) (q (w 0xab415186089a3f 0x4be09789209a4b 0x14da693c12910d5 0x2bbc5264d298dd6) (w 0x348c577c6130e36 0x2b1c1958a770c12 0x26fa695c6130d9a 0x34aa577c61315de))) (q (q (w 0x242695c6130d06 0x10942034d2d82be 0x34c609285f89a5f 0x16fa699c9551211) (w 0x185c2a24d358922 0x34de08d878a8a8b 0x20c418585ef1a65 0x34e618589089a67)) (q (w 0x13ba69dc0710c05 0x19d269ecacd14be 0x9fc5374d279a4e 0x1c5c20d4d3f8cea) (w 0xf7c3904d418ae6 0x1e2c0b489189a87 0x211c43881150236 0x351e0b483389a8b)))) (q (q (q (w 0x5726a4c169066d 0x21aa6a5c2f7125e 0x1c826a2c1291a8a 0x3542fc4d4d89aa) (w 0x354652482f49a9f 0x34626a9c3150236 0x31244724d558be6 0x356615389089aaf)) (q (w 0x29bc535c2ed14d5 0x35761e38a5e9ab7 0x35626afc549141d 0x1da41538ceb1ab6) (w 0x10a42c24d598ffe 0x2c0c24384ee8b0b 0x358621a85e09ab7 0x13bc278848907cd))) (q (q (w 0xcdc0b7876887cf 0x26326b1c29d055e 0x9d42f0498d85a6 0x2df43014d65866a) (w 0x35a606a815a9acf 0x183c09081250bf2 0x233c5df8d3f15ca 0xa7c4844d3f9212)) (q (w 0x21144368d3f9a7e 0x1f8c3ff87b510de 0x21ec418830b0bde 0x1d0c1f88a889ad7) (w 0x1dfc6ac821b0922 0x14f42fd4a898bde 0x34cc54488308bf7 0x20646b587e310f6)))))))) (q (q (q (q (q (q (q (w 0x17a43438b229513 0x14641c185229647 0x276c4394d338a2a 0x1ffc43a81e11ab3) (w 0x17b42f486570fc6 0x35ae40c887b10da 0x21ca6b6c1e110e9 0x4846984d6f8352)) (q (w 0x6846b8c6011a63 0x2fd41088313034e 0x184432b8a8b05e6 0x17ac3194bf58bd2) (w 0x33c6a74d739a8a 0x21ec6b988789a9f 0x35ce40c8a891ad6 0x19e633c88db1ab1))) (q (q (w 0x73c6bac2270c05 0x34d45b983330b16 0x574675849105ba 0x1ffc6ac86550c1e) (w 0xbdc18a878b02d2 0x35666a287ff0cf2 0x77c0d381a11381 0x35b46ac4d7783b2)) (q (w 0x21ec5448d6b1ae6 0x1ffa6acc7e31032 0x8f46a282f90cf2 0x1f8c6b688770ffe) (w 0x2a2440c8d6b1ab2 0x138e23684e28cf3 0x1bfa544cc730c05 0x17d469f46ff83c2)))) (q (q (q (w 0x21b43da886f108a 0x1f8c40c87ff1062 0x35662fa89089a7f 0x16162b285850ad1) (w 0x19bc48382eb0421 0x17d40d485e90cae 0x14dc1dc85469ad7 0x35ac4394d738a76)) (q (w 0x21b44188d3f10f2 0x35ae40c87ff0fc6 0x21dc5f28325041d 0x17a432b866f15b6) (w 0x21cc43685f50352 0x20644188d3f1ad6 0x34fe33c87e30ffe 0x17a432b89cb10e9))) (q (q (w 0x150c1074d6b8352 0x17c46b588728a87 0x21e43f187ff1032 0x34fc33c8ad910da) (w 0x35ae0ec820a9a7f 0x151a6bcc0b504b1 0x23744df4d7b8dee 0x17cc43a81e113b6)) (q (w 0x17cc1758bfc937f 0x241a4dfc9bf0352 0x17cc0d489bf11f2 0x21e4418895510e6) (w 0x26fe40c87ff0fc6 0x18022e6c5cd0ac9 0xfc456549db9a9e 0x24b46a282f69597))))) (q (q (q (q (w 0x35f60f082110c9e 0x35f41418d451a95 0x352e3ff887503c2 0xa24336860f160d) (w 0x35f63ff876919d6 0x263419c82d91ae9 0x35f46bac16f066e 0x1ffc6a582ed1ade)) (q (w 0x1f8c3ff88191ac6 0x352e4df88791a7e 0x1ffc6a28ceb12dd 0x358c6ba887503c2) (w 0x34fc3f187ff1032 0x25be6a589bf10f2 0x26fe4968d6d05f1 0x13c42778d5d0bc5))) (q (q (w 0x77c0ec89da9a8b 0x21bc4228a8b14de 0x171468841d98f6a 0x58c48c41df8b0e) (w 0x46c094878b10d6 0x276e4238871022a 0x1ffc11e8ceb14a9 0x26fc31681589a23)) (q (w 0x1ffc11e8d1113b6 0x21dc11e81d8937f 0x27a20ecc9db0ffe 0x276c0ec83271492) (w 0xa9414f82a70ed2 0x20640ef8877137e 0x34fc33c87e30ffe 0x25bc56c883112de)))) (q (q (q (w 0x23ec10641d98cf2 0x17d469c881883bf 0x34aa193c87b10da 0xc2c2fa877f042a) (w 0x23ee68f8b128cf3 0x21bc42286790fc5 0x206443d886d0f6a 0xc9e43c83270572)) (q (w 0x19e616282cf0c05 0x24145ee82190415 0xbdc13181250242 0xc2c46e867305e6) (w 0x28c2c0467383c2 0xbd425585d70852 0x18b4496897312b2 0x160625f812911fe))) (q (q (w 0x8424b7c3e9186d 0x18ac46e815b0df6 0xcac48a86830466 0x157237dc30b0bea) (w 0x34b22fdc5bd0bf6 0x248424b8c830072 0x12dc62783ad0b7e 0x2a5c1b38255096a)) (q (w 0x21c42fd85270a4a 0x1e2c4b781d9108e 0x21c408a811b1476 0x1c6c56a8819108e) (w 0x21cc37d829d0ce6 0x273410982150e86 0x211443a81e10c9a 0x1f8c2c0886b10de)))))) (q (q (q (q (q (w 0xc2c19385a10abe 0x9ec43685f510f6 0xbca2c0c81903b2 0x8a430145fb83c2) (w 0x27c5a44673845e 0x2c8a37dc2f705e6 0xf3a490c5f5156e 0x1a541d5836d07b6)) (q (w 0x347c371436d8d32 0x23ac28a8d330706 0x1c6c49043cf89ee 0x1a6618585f50c26) (w 0x14ec1e7804f17b9 0x8544f68a0505ee 0x90411c86110432 0x17a43bf87250e4e))) (q (q (w 0x13dc34c81e10dfe 0x21bc422887310ea 0x1684185886d0bea 0x21ec40c87e310ee) (w 0x9064188581064e 0x160a193c4f70ad1 0x1bec19543cf8496 0x160e5a385468b03)) (q (w 0x35ea34ccd371031 0x14ec30489218772 0x27b429d49bf987a 0x276e27b89cd8e4a) (w 0x276c30489211879 0x27b42c0823909ee 0x86410a8683125a 0x1bfc46786130e4a)))) (q (q (q (w 0x9ec3da886f10e6 0x20640f085f503b2 0x240440c49218fc6 0x269c00e8d309477) (w 0x23d4307821102b2 0x2b9455bca5b11b6 0x296c46d8a3b1647 0x17d43da886f108a)) (q (w 0x20640f0830510da 0x21d42e289210fc6 0x906418824110da 0x1824490c6e51a65) (w 0x2d2630788fe968f 0x152c507867912f1 0x19e642388710a92 0x315a4f5c3a313d5))) (q (q (w 0x30c37a4c378b26 0x349c53786830466 0xc2c2f781d90c26 0x20c440c886b0252) (w 0x4543ed89da8deb 0x1a0c308858105ee 0x17a40f08219042a 0x21cc43a877f0c26)) (q (w 0x76413d886f0fc6 0x20c440c830b0bde 0x13ba2c0c87b0dea 0x30c14c46f5941e) (w 0x844641c15b033e 0x17a432b8a3a9a23 0x21e42f987e310ea 0x5b41f34a3b9062))))) (q (q (q (q (w 0x1da45878b2282db 0x784309816d0d06 0x1f8c10d88750e86 0x211443c85f31476) (w 0x211c3da887110de 0xf9e12088311032 0x9040ec86790bc5 0x23fa120c3e70b02)) (q (w 0xf9e2f684bf1482 0x22222c0cc011085 0x23a233cc8c1097e 0x86c4ee4a3b87be) (w 0x290665582fe93bb 0x188e2ff86230259 0x2efa591c5270939 0x2f3c2f44c018c1e))) (q (q (w 0x3645398a9a9a4f 0xc8633f83209a57 0xdc433e467f84ca 0x42696ca050cfb) (w 0x10fc1e943ed87da 0x23a44d386a3087f 0x70c19a4d3791ea 0x184c34189b49a73)) (q (w 0x34fe0398366936b 0x352e33588db0421 0x1d7a6aecc070ebd 0x1d8a3f0c9d30fc2) (w 0x188a4e9c9d313fe 0x4466849ff8f72 0x10f42554cd1833a 0x4409e4d638d82)))) (q (q (q (w 0x1ebc1b34d6d802a 0x8a4117807a9adf 0x8be4f085668453 0x29ba6bacafb0f2d) (w 0x358e52688f51ac6 0x29bc35b84a50885 0x22926bdc8f5149a 0x7ac5e249a19342)) (q (w 0xbf25e2c25d001e 0x229460543ff87fe 0x35f610d864c9817 0x35fe3a982a90e75) (w 0x2d5268cc21b1a31 0x5fc14a4b5580c6 0x3606005801102ff 0x299a6c1c4bf0f85))) (q (q (w 0x12fc3a24d858746 0x33441814d878eaa 0x334417e4d8980f6 0x36226c6c07b1b17) (w 0x18d45b44d6d9ada 0x2436486820c9b13 0x363e26984cf0d29 0x364643685f51061)) (q (w 0x358a5e5cbcb0531 0x4a45374d638252 0x17a40618bca9b27 0x8cc33a4bcb934e) (w 0x36561bf84088ceb 0x349a53ec1e114f9 0x3006600815905de 0x349e28184ff0b51))))))) (q (q (q (q (q (q (w 0xa626cbc54917e1 0x8326ccc19f053a 0x36641974d9b85de 0x3644004d99841e) (w 0x48c3454d9d90d6 0x175c1de81fa9b3f 0x32ac54b41fb8ba6 0x4be098812e8ba7)) (q (w 0x53a045c3d70115 0x2409e4da180e2 0x149c0ea4da3800e 0x2ef605c8bbc9b4b) (w 0x626d3c9911a45 0x1ea00cc00b002a 0x2409f4da984e6 0x2b0c408413f800e))) (q (q (w 0x36b609487f69b57 0x36026d7c0bb0211 0x60c0bf4d8180f6 0x36c66d485e082ff) (w 0x30024ebc9d71171 0x149c48d4c018bea 0x3726dac2df1b67 0x5dc1084db78c3a)) (q (w 0x2ec0864db982f2 0x5641778ab69b77 0x2efc600860f15ca 0x23da177c3050bea) (w 0xf40844ab78bde 0x138e1ed84e2977f 0x300616b858b0b7d 0x1a326dec1a918a1)))) (q (q (q (w 0x321a6dfc013002e 0x1a426e0c49d0552 0x370e008800b002a 0x23a2379c6f30a8d) (w 0x371e22e8dc587b6 0x21fc3dc88491275 0x12f425d86949277 0x71e0e387369b93)) (q (w 0x1cde45d84bf1109 0x2fbe11e8bef17c9 0x337a044c2030111 0x8cc1454cdf8a4e) (w 0x37362c585bc9b97 0x1a2a6e5cdcb05f9 0xf6c0d58dcf87f2 0x23ac22083a7073e))) (q (q (w 0x117c5a18b851662 0x1acc52d892506e2 0x19dc17c439f8e4e 0x78455a46778ad2) (w 0x1c8e2ba8722956b 0x12ba598c4c114c1 0x33421d4c1270752 0x2cc43c24dd183fa)) (q (w 0x6a463a4b31904a 0x24fc116807a9ba7 0x375e0eb8b7e9bab 0x376645d8ad91171) (w 0x23926edc91d0669 0x2c743cb4ddd88be 0x335440d4ddf904a 0x1e6c5e388889bc3))))) (q (q (q (q (w 0x2f1e41488b91182 0x37824d8c11b1361 0x546c04de39792 0x3046494d81833a) (w 0x5ac19e40c181ca 0x378e6f18784867b 0x2d5a633cc670fed 0x34e414c4de582d6)) (q (w 0x19de27b86769bcf 0x4f26f4c4f71879 0x1d8209ec2ff12ce 0x35ea6f5c76b11fe) (w 0x1eea6bdc4610196 0x37b600a80110016 0x2eea57bcaf7052d 0x22046f64def82ca))) (q (q (w 0x37c623888289bdb 0x37ae60d8deb11fe 0x1cc2641cc83041d 0x139c1ef875308e2) (w 0x84c5e54df389ca 0xb145d64df5866a 0x24fc6558d8a9bef 0x663a580189b17)) (q (w 0x37e63bd84711181 0x1d5a6f8cdf10ec1 0x13543cd4dfb8f62 0x139425f8c789bfb) (w 0x8c419a4dff89d2 0x37cc25f8df89c03 0x2d5e0b28b569bf3 0x37fa6fecdfd1181)))) (q (q (q (w 0x5946164df99bf2 0x59419d4e038456 0x123c6614e058456 0xb1c0c981c3039e) (w 0x330e5e4879c839f 0x175a703ca4b1815 0x382643d88791912 0x1af60ac86bd0fcd)) (q (w 0x1ea705c5271525 0x2aa63688a971552 0xcca706cbe100f5 0x1ec4b84333844a) (w 0x38465d787d29c1f 0x28da709c2cb0fbd 0x51414b80ed0156 0x65c2cc40ab84a6))) (q (q (w 0x16663688c94828b 0x26a46684e158fbe 0x2b640a28cab05fa 0x2fac3014e17927e) (w 0x142c5f5807a9c33 0x2a5c1258e191962 0xc41c64e1b8da2 0x2af270ec29908aa)) (q (w 0xd745424e1f975e 0x2a3c70d48fd91fa 0x29342e886fe950b 0x21e4624887511ca) (w 0x174626f887b1032 0x174420888fd1961 0xa74368859f0466 0x17461658d1b0582)))))) (q (q (q (q (q (w 0x324454780f1150a 0xcd4115817291fb 0x1f9c43a422b866e 0x12fc47f862d12e6) (w 0x21ac43d88190252 0xcd41008150950b 0x89611283348403 0xcdc112820102e5)) (q (w 0x114c24f835f00f6 0x4fc07482990062 0x303425f8a46827f 0x2aa2100cded0fae) (w 0x89616589ab17d6 0x37b466783a30401 0x6cc14c80c317d6 0x2a5c12580bf027e))) (q (q (w 0x4fe206841509be 0x37b46678d830fad 0x37fc61087448403 0x4540ac862b0d9a) (w 0x15740c183af00ca 0x127c46c803306b6 0x137c22b80490892 0x361c60d8c208067)) (q (w 0x542024cdf31bf2 0x81a032c18300de 0x7b41b3854d00ea 0x454032800706f2) (w 0x124369863502b2 0x59403c803308a6 0xce11381990672 0x24b43668a79178d)))) (q (q (q (w 0x137c4d7862d0c56 0x378409486ba80cb 0x26bc0328deb1bc6 0xca032c0f109be) (w 0xa3c10080bf17da 0x4fc60882c1051a 0x105420680650da2 0x89468d80f107ea)) (q (w 0xce47e8a8f150a 0x2af41ae8baf1519 0x89468d80330da2 0xce54788fd150a) (w 0x8ac70288e30091 0x112c368857280cb 0xb1c0c88aa312ba 0x313c527872880f3))) (q (q (w 0x10c1168da4827f 0x1e4148813f18c2 0x16f2021c2c701d2 0xa6470e81c9189e) (w 0x8ac7018043052e 0x192021c2c709be 0x10c16384df0186 0x2a1401982c71bce)) (q (w 0xce47e8a8f01e2 0x10e41581291115 0x3262032c361093d 0x384c70a40798326) (w 0xa5c1658598827f 0x104452741ed84a6 0x1b446228a450156 0x2a8c0e48c9b052e))))) (q (q (q (q (w 0x94c4d4813f058e 0x321a019c0f10066 0x1d4209fc7d71c0e 0x84c4a7420187be) (w 0xa640cf8a9d040f 0x150a115c2cb044b 0x3c402486d30cae 0x67c1038c768093)) (q (w 0x2c425a42078532 0x81c12f8e190826 0xa5c547822b0092 0xcc2d18299033e) (w 0x292c43b40499c02 0x81e43d88791892 0xa6c00480b50719 0x11c409f428d9632))) (q (q (w 0x23843a9428f990e 0x80425b8a4b022a 0x23447384e918f2 0xd6c2ae83b1040a) (w 0x10bc20f849f11b2 0x2824113845308ae 0x2401180310052 0x6cc5f6828f000e)) (q (w 0xa741608207051a 0x168c11584df0092 0x8e0788a8f0066 0x12641581e11175) (w 0x1c7c58c80310389 0x81622884530403 0x174a011cc910045 0x8ae16589ab0b2e)))) (q (q (q (w 0x1c018849f0fb9 0x180c0d9835f06ca 0xa641248cab033a 0xebe1158a9717d6) (w 0xf7c6fe8def0ea5 0xc02224c8e9149a 0x15740ff844b96d2 0x1dc47a83d70c1e)) (q (w 0xa3c5f682270892 0xebc14e82c1040e 0x2a3c07884df0b46 0xce01980230456) (w 0x3312103c2491351 0xca147c2c70326 0x13c34540339922 0xda41ea83d3076a))) (q (q (w 0x314063815908a6 0x11a422b89a70186 0x3c426f8c4908de 0x11c445387d110c6) (w 0x112647a860f0d46 0x127e01980230456 0x112416381cf0669 0x8e0118033093e)) (q (w 0xce03d800b1441 0x73e36883cf192e 0x112664885a3127e 0x97c00489d50365) (w 0x127e14b829913ca 0x2b640a2893f0065 0x168c24f82c1058e 0x385a24fc0230892)))))))))) (q (q (q (q (w 0x8c224849f1922 0xa5469c8a968047 0x278c646859a8893 0xa640e18caa893f) (w 0x150e49f8335052e 0x8aa35dc2c70065 0x7fc2f147dd851e 0x1a6634c815891b3)) (q (w 0x23863c2811d1035 0x13543cb89010f09 0x238e2f48a4d0cae 0x1e74473c11b0c65) (w 0x238e10988e31056 0xa6401880b50389 0x394649845308a2 0xc601881b291fb))) (q (q (w 0x117c4148b1d0f35 0x31f462b41b38d32 0x195c68849a9952e 0x78447a85e90c1e) (w 0x291e01187610eea 0x354c3c94a798722 0x8cc03d8c0d0fae 0x29e454b824b17d6)) (q (w 0x3fc1124a8593aa 0x26a41398729066e 0x2a1452389d5152e 0x115c47e81b2844b) (w 0x27544d48c7711c6 0x291c11288f50c1e 0x2cfa0d9ca79150a 0x299c25583a10146)))) (q (q (q (w 0x18b44968973156a 0x23fc6b1846708da 0x89625f83e70252 0x1dac1ef8d370ba1) (w 0x37bc3ba8731044a 0x1dec16587790ede 0xb1c1608ccb0ec2 0x157c01181b30592)) (q (w 0x8440cf828c844b 0x269c0f086570186 0x137c3ba85e91aae 0x1ddc2bb8761053a) (w 0xb243bc877b044a 0x8960d982cb0046 0x46c3ba831514f9 0x1d843bd82250eae))) (q (q (w 0x6ce01181b30592 0xcd41638c971995 0x17a432b820d0426 0x1b443ba83cf03c2) (w 0x84c10642258ec2 0x514665428d866a 0x195c14682c1058e 0x8943ba81e10bd2)) (w 0x6cc56c80230ec2 0x146cb37044b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(16,15975195640698585022471),(17,7121267441558949847065),(22,68915671629080378624761991),(23,118761685926023),(24,13356040359),(25,8412539555310954938518),(27,84629271881429188815798289),(32,7822338328240803946633),(33,1135026965348057115),(35,109412682498185),(36,1135009369000632363),(41,15384917846937680576523),(43,7527046289180872310928),(48,914332989407846546),(50,9150593986187239162008),(51,16616688715103144019930474951534026758),(52,13651113095330943262770),(53,47193029763942231168648880212066566154),(59,66526963761232),(60,1135043461848121513),(61,1026919683100868776),(68,71635238106271946609098888),(69,5903611203607747166289),(82,87971467518092),(85,8966081492959786098840),(96,534855084556336815274632355976),(125,247615514018863101733507317766),(131,166037463367727),(151,7896048723000072126550),(157,9150648024434629542056),(158,981887535050621074),(159,623996742129682639735615062072),(162,139104865894573),(170,481935193276629014),(182,1026944423118971025),(186,80273610948643),(191,7158165463545855164550),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(197,14905419600110310195234),(198,873791246241448070),(199,873797843311214726),(206,107214464712872),(210,13208413748962376736809),(215,10847144912192706764806),(217,76169447916704234488995887),(221,891425031574011810672575963208),(226,8929061901821495361670),(227,1368201),(231,9335147001363092013206),(232,1630433364417462314),(236,117660227911766),(239,157783140196394),(243,10994736881380184383498),(245,11544125578),(246,9298253493974487982230),(250,46),(253,517250467903347457704092858406200857395266),(256,8929174500610688868502),(258,8929197027404918743190),(259,12550856885),(272,247603725700719154157431570448),(274,58337533809443580916015151),(276,1026919683100909713),(277,1121502422638190760),(279,1666470958066188338),(288,117660630597718),(289,11289668611578937106450),(290,11289920813158069854226),(291,2312442300355490579888528234397714),(300,837769598330101906),(301,1089973376620331187),(302,1089971177462849682),(303,1089973376486105234),(309,14020966716625669070901),(326,58337533809446329695084591),(327,9298280542510689738921),(351,2028399433919380983149711151349784),(375,247617326743464694981815820322),(376,7505387856700126030729720984199195),(400,2515266397298923014271456770277404),(403,13651108587333000773682),(409,869295894763405457),(414,106115221364881),(415,80273610948675),(426,14794739153262386675778),(438,555396320233986056471815510634630354583562),(445,13423403142),(454,118211594076294),(456,106115221397657),(463,174244678769698794867704280008054574276642),(466,1292566082363932698),(468,1558304301049856011),(469,12175328519691929477130),(471,4543737652597209624804435369836630),(472,13691871370),(480,14027415690),(486,152227352245898735853438927594917568786319055415146388936003821640),(487,1139544311555612853),(502,9039931519648602062987),(507,133605763907630),(511,12550815916),(514,12470404365078758055954),(515,12470512451469814947858),(516,846853145309220565352855535686),(524,1089990970954121427),(525,981902380739747986),(526,1089988771796639890),(527,1089990970819895442),(528,1089990970954113170),(533,4237315833064303522959802078134545244209348674),(543,1504251209648308247),(548,106115221610674),(549,19194667178),(551,118761685803158),(572,8412692696941886718105),(577,9335174027911678722242),(581,9187505488733100589209),(583,1094477526137757862),(588,1117015867454570648),(590,819754099772031030),(591,9150688575523980214422),(593,972895730301067417),(621,2028478672963555933725056765018140),(625,12987084355170791555145),(633,68917073721255315042222240),(634,69955552220664109067963232467118645286),(636,76473745632148872733720770),(648,12550840498),(656,1621353597059530792),(657,1621361843598065704),(661,136355079848104),(662,11437958663447668777010),(664,4722884453457749278807),(673,76471679376112044857458838),(674,269902968788123804504984715298),(675,1639378441399271468),(680,1135041812513890484),(703,14020088512500382261301),(704,9298140903428007329856),(705,307042076661049923723839471650),(706,921139219441970303187357696050),(710,1139544311555875029),(715,136902151168173),(716,9298276039460415545527),(717,1117027414004367540),(718,1135041812513841332),(719,9298276039463032750258),(721,1237120),(737,1121523865061097589),(739,76171514204269013099806900),(740,68726658129949),(742,576524531696156722),(745,8412557571909225906344),(749,4243233078744281972823),(754,1139547061006000307),(756,3539072),(763,14905550244087023272000),(764,14351864145614343323654),(765,11585037196439035723823),(766,14499438098204019736582),(767,14647012050793696149510),(768,14315123789751604543522),(769,963869287847886934),(770,14942159955973048975366),(771,15089733908562725388294),(772,15089887040847405711394),(773,3449143),(774,2482198),(775,3514655),(776,3547451),(777,3383424),(778,14499591230488700059682),(779,14647165183078376472610),(781,3514641),(783,2351385),(784,3449113),(785,1825580289944514897476308764278790),(786,3350811),(787,3416349),(788,3514653),(789,3383583),(793,1048602),(794,3547423),(795,14794739135668052885538),(796,14499591248083033849922),(797,3186983),(798,3186987),(799,12618090917005437370455),(800,869297544769192109),(801,14647165200672710262850),(803,3350823),(804,3318099),(806,4722659249833994739754),(809,48384350666777),(811,3547439),(813,15090724729621026455581),(815,3186995),(818,3350835),(819,19940752678828459972228400124432670767),(820,31131906138138427236147242),(823,3547447),(824,9187523484988258820246),(825,963869288183242838),(826,806214706070511642),(827,284758551601710761349782781978),(828,9298276025712023183453),(829,27808651491857247890653210),(830,13208332681419566800943),(831,2515266397298923009767857142906908),(832,80273610948709),(835,3547457),(836,14942313105852063088706),(837,2028448957264014187361744988487686),(838,80273610948710),(839,1089951383434608754),(840,702641815480746012),(841,1116972981198831736),(842,15052993570294320398402),(844,1288147153655660630),(845,4722803380417381089350),(847,2744631),(848,118761685254224),(849,3514703),(851,3187027),(853,80273610948714),(855,3383639),(856,58830046847005),(857,3449175),(858,34760602292582301121052759),(859,3514711),(861,68915892994512863303663766),(862,58830046847002),(863,896266909489184842),(864,3514715),(867,2515266406971510306941989988876316),(869,11806479192865622130736),(871,3514721),(872,227),(874,35063091988392191936053318),(875,1508763056686776390),(876,3481959),(880,136355885244595),(883,2973999),(884,35063092006408789468790858),(885,3481963),(886,2974031),(889,1783493629475127340),(890,9187505493131147100320),(892,9335079445721696051394),(893,52174511276858908223245567086349860904),(894,287236849347309189185243791398),(895,4722848401019082522671),(897,9335079445721696100546),(900,1121529913046393045),(902,68725987041360),(904,15532735037343984713784),(905,9187505475537685807239),(907,133605831123122),(908,4966629402),(910,563016481593065532),(911,14161469587),(912,70375254491216),(913,16979959925),(914,3408000),(915,3440768),(916,1121530462130938039),(917,601707171482019217629267410998),(918,11585118278274758623261),(919,986407629701611714),(923,1135026959979126877),(924,76473745663674071132037320),(941,684627416971264024),(959,68723839295536),(960,2072785),(964,8043622687134687838346),(975,8412701705240653136066),(976,118761685926016),(978,819735405792378934),(980,837749804301860922),(982,864771402066083904),(983,2072781),(984,19193847833),(985,11806492703664504242205),(987,14315123807345938333762),(989,981864992377716826),(991,1008905284121591904),(993,576519582350270546),(995,23019053081),(997,30790016974873),(999,1089988771796639931),(1001,9003105606939157643476),(1003,1135006073687965820),(1005,14698102859),(1006,9298280542510689771703),(1007,1094477526137757864),(1008,1116992773347090489),(1010,56630687957017),(1011,1558304301117038618),(1012,16980533429),(1014,12987084357369814294545),(1015,1121523865061171369),(1065,2454431560583041301546289728946210),(1066,8929233021562958790748),(1121,1094495120471548102),(1122,8412692695292954902722),(1123,21542158358),(1124,12953428128),(1125,2941231),(1126,1117015863091576921),(1127,70373106745392),(1128,157236270161942),(1129,10552654622728702066710),(1130,3449209),(1131,1008908577555570715),(1132,16979959979),(1133,3481903),(1134,3383599),(1135,3088671),(1136,981886983817609243),(1138,576527280542253112),(1139,8590417949),(1140,70375254458448),(1141,4722884455657577693222),(1142,576527279736946744),(1143,1026940026280878283),(1144,11142297321521979711530),(1145,133603213631658),(1146,3506304),(1147,8590680123),(1148,2547840),(1149,170157800778040553344717729201773397532706),(1151,19193880635),(1152,1360145915297792047),(1153,8965991420966902775942),(1154,282280554095039643588122443794),(1155,11437526296992653131814),(1156,70373106745400),(1157,837771247731761298),(1158,26391433527322),(1159,19193585689),(1160,1103514963975757970),(1161,139104596877450),(1162,37782510824073876493189162),(1163,725165861937872960),(1164,8412728727937257570458),(1165,1121523864993988761),(1166,9334921798841869369497),(1167,136905573990601),(1168,123323642009937538569273382),(1169,55314591967526261657600136),(1170,3481935),(1171,123709555286176),(1172,1008911879848861720),(1173,4722803382616403951638),(1174,3416379),(1175,2580767),(1176,1008911882130563130),(1177,138553499058305),(1178,1008926176184377434),(1179,1134987379708313724),(1180,106115154313369),(1181,539769061058762446553242501160),(1182,139101174341792),(1183,2072805),(1184,1794243),(1185,1292563332980850710),(1186,1292563883072208918),(1187,2810143),(1188,396364600662245398),(1189,2547999),(1190,2482304),(1191,70371965788198),(1192,188569465774118),(1193,2810191),(1194,9150548936445525671993),(1195,9150593984536427307062),(1196,3416445),(1197,1121530462063755417),(1198,9187573042176412975271),(1199,9150593972441799458873),(1200,7121285487298574753916),(1201,133606032556210),(1202,16309330098),(1203,12550815883),(1204,986407080079573139),(1205,6752183951195412414550),(1206,14430003350),(1207,1026937277300359313),(1208,1139547611231699122),(1209,3416411),(1210,136352327803005),(1211,15090724729621026455562),(1212,9335174021313803600056),(1213,1117010363989803073),(1214,1139547611231748312),(1215,76473745596118427252695234),(1216,2744607),(1217,282280554095039643588122443803),(1218,138555109933185),(1219,136354475802753),(1220,1117015865105063990),(1221,1544791853705510950),(1222,123708011618457),(1223,15089733922307694616582),(1224,123617277192009961460531234),(1225,1089990963436904531),(1226,1134992872366907451),(1227,68723839205405),(1228,1089991520709935308),(1229,1008869545362612320),(1230,1008926173768187931),(1231,136354475286630),(1232,15369650290),(1233,26391433494550),(1234,102265051201563),(1235,1048598),(1236,8929061902373466046632),(1237,16711983288),(1238,1139544310549012634),(1239,1135030266030686301),(1240,11585118287070851620893),(1241,1116994424628682904),(1242,576496490189807633),(1243,3449203),(1244,981884780365078567),(1245,12550750259),(1246,102816753819802),(1247,4036603678768488501333539082732380446903304226),(1248,16616688732438838669006218255830958086),(1249,2028404384168011861222355525255174),(1250,2170465435547780508135207559380998),(1251,113643749955256794804297784),(1252,3416435),(1253,1360145915297783846),(1254,576519582752784426),(1255,13651153631026661179442),(1256,12987084357369814777885),(1257,1116998270905163831),(1258,12953518249),(1259,136351925076011),(1260,120409074057373),(1261,4722884455657577725994),(1262,96718788480624496352813073),(1263,916185046192895401651203825762),(1264,2072693),(1265,1117027414004408500),(1266,16980025523),(1267,120410617634963),(1268,11585073225236054728730),(1269,13355929156955450859567),(1270,3416427),(1271,1139547610560274605),(1272,22416072778),(1273,106115154444457),(1274,13355960682153647882282),(1275,2072685),(1276,14698438810),(1277,8707908152266621132961),(1278,16980582613),(1279,4421788142752551492939548494741510),(1280,129755257995328),(1281,1094495120404078731),(1282,3449191),(1283,7084252354570109820987),(1284,118211594215559),(1285,118211594494102),(1286,8412728726839155589314),(1287,9187505493132019597506),(1288,100615380688935),(1289,183625623232582),(1290,113643749955257344492765209),(1291,105560834596928),(1292,136904768684149),(1293,1914089222441615402),(1294,233649442512938),(1295,824256599552082054),(1296,100617260548230),(1297,9150454355355659141272),(1298,1026944424327389378),(1299,9298280542513307254996),(1300,1094477526070509718),(1301,9150598488137598763160),(1302,136905573728361),(1303,106115154387104),(1304,15101141152),(1305,1558314197728321565),(1306,1121502422369714342),(1307,133603213631642),(1308,1094495120471548054),(1309,70375254458385),(1310,136905573990569),(1311,1540287703315832854),(1312,8412557571358731862170),(1313,157236001456153),(1314,1094498968359362743),(1316,2580506),(1317,563016481593032760),(1318,70375254491224),(1319,119861331779735),(1320,563003285842837578),(1321,120410617774274),(1322,30790016974870),(1323,1441220604597829661),(1324,1585320401054597185),(1325,3473536),(1326,2744448),(1327,8412728726838417309849),(1328,1558304301117038621),(1329,134702725243050),(1330,157234122432534),(1332,1099011914909311159),(1333,38687876996188294187540502),(1334,8590540870),(1335,8590147606),(1336,5369315350),(1337,1292563883072307222),(1338,48384350765078),(1339,1585337445699559497),(1341,869295894494970001),(1342,4722848401019082498074),(1343,576517383058546710),(1344,576529478290440221),(1345,576529479565672540),(1347,1121530463540412625),(1348,75263528346763511171645526),(1349,576493191252230170),(1350,972895731106513090),(1351,8590647321),(1352,12953395360),(1353,1121523865061089449),(1354,136904298914000),(1355,101167352135848),(1356,1540287703315832914),(1357,157236001693722),(1358,136902151168176),(1359,1121530463540486360),(1360,1540347076943732806),(1362,70375925571664),(1363,950360688727310483),(1365,1396163716999209010),(1366,1121523865061335251),(1367,1666447872617250931),(1368,139104933011692),(1369,9187491976835109552322),(1370,11585037213481465954351),(1371,68725584175163),(1372,614085967264501865862003212471),(1373,1026944424528593056),(1374,9298276039463033012434),(1375,111612980838539),(1376,68725987049560),(1377,68725987041368),(1378,5369315354),(1379,1441220608355999797),(1380,1121530461929537689),(1381,15100780689),(1382,123708816728209),(1383,12953321529),(1384,123616539322239865447612450),(1385,70373106712624),(1386,32989308600346),(1387,1089991520709935306),(1388,16980582593),(1389,16980582643),(1390,139101979762866),(1391,16980254925),(1392,14020088512500852293692),(1393,12953452601),(1394,117269494144196338226946082),(1395,828762948696940713),(1396,1508769654561849426),(1397,183625354706951),(1398,14942272563556993163270),(1399,38690238458675448378826812),(1400,576529476142694429),(1401,1639378441399312428),(1402,567652471836961082712777695863899983405138),(1403,111832427540413526741770322),(1404,23018553366),(1405,8590680093),(1406,259998239548003133278107533346),(1407,139102919499930),(1408,118761685827607),(1409,1026944424327266464),(1410,139104932954325),(1411,157233853972505),(1412,111834825837855774541103186),(1413,117657945169943),(1414,66526292623385),(1415,11806492703664504217625),(1416,19193847863),(1417,122105197422654854925770786),(1418,1540279456911474713),(1419,1269888),(1420,8929061901822569136274),(1421,106114214731921),(1422,19193618461),(1423,819734303528853558),(1424,562985691509047338),(1425,9187527987488173162550),(1426,1121515068766970065),(1427,14697521227),(1428,15975443367817631907869),(1429,118761685434451),(1430,940909693458729988909940834361),(1431,1558314196654506013),(1432,12765984654306117902394),(1433,916140918998382802898674155635),(1434,12550619187),(1435,106115154288793),(1436,7822230223157244133516),(1437,118211594018951),(1438,901329760961706433388141428779),(1439,282280555275775397087943393298),(1440,118761684885527),(1441,183625354764362),(1442,13355960682703672369243),(1443,59485386955573298366970991795922845730),(1444,28790448187),(1445,136902151168160),(1446,183624683593798),(1447,4722929499351238410332),(1448,8929206035155875692742),(1449,22415990858),(1450,15906463915),(1451,12953297041),(1452,13208337187768711651403),(1453,183624280915975),(1454,1139481082589806648),(1455,122407429021691294629068866),(1456,16617317549041412775322158930233458722),(1457,1378133375638200343),(1458,120409073991837),(1459,916177787583101432530488442964),(1460,2343067),(1461,626472924476817990714052501698),(1462,1630361895557636173),(1463,9187505488733838868674),(1464,1135044011537137865),(1465,1121523865061171353),(1466,11806492736650255753272),(1467,1441220604597854256),(1468,235852157083722),(1469,1139547610493149365),(1470,16980582581),(1471,1089973926376145066),(1472,3547162),(1473,842273746773524627),(1474,183625354764368),(1475,576524531696156754),(1476,4722888963655520280658),(1477,14698102867),(1478,102816619602074),(1479,1630442160510484554),(1480,7121285473553404272764),(1481,130306826453197),(1482,1950160347168391206),(1483,1049457474863251650),(1484,1288079527045980215),(1485,9150634522432981614804),(1486,50583642456090),(1487,14757656497436332810258),(1488,1089990971155439762),(1489,12618090910408166268950),(1490,12618090910408166268998),(1491,517963990832963606),(1492,16617053857906804222975521130776256530),(1493,19441987887311658655405553198144315410),(1494,1139547609419415733),(1495,133605831155925),(1496,981904030141407378),(1497,139104932954293),(1498,1630361895557619754),(1499,133603213615274),(1500,106115020095641),(1501,106114483224721),(1502,842261101785850003),(1503,55616823422429918951276689),(1504,16979992749),(1505,1121529913046163637),(1506,8929066404873380454572),(1508,19193880605),(1509,828762945340440623),(1510,1103514961828012178),(1511,238047489024042),(1512,114852675792886373519163437),(1513,986406525961658502),(1514,1094498968963571890),(1515,1094498968963571893),(1516,16616688737389691836617105506075492358),(1517,73450582456316567458594962),(1518,2089335797133173826439968242941962),(1519,13651113095330943262802),(1520,15369437304),(1521,576487143736950822),(1522,11437499272096421175334),(1523,139104060088499),(1524,29922832695026112912244742),(1525,12953518253),(1526,1117020815122301078),(1527,6369444173129812637842476311650351),(1528,1139547610761994457),(1529,1008906378531954727),(1530,21270183481367067735327128900281384994),(1531,16980541669),(1532,25841342136342),(1533,8590385177),(1534,70371898638374),(1535,576517380843634735),(1536,1121529912375025817),(1537,56630755123225),(1538,819738700971434038),(1539,47832514355250),(1540,1504258906900848657),(1541,1089970077414260850),(1542,837768498281513018),(1543,864790096045736000),(1545,117660629655616),(1546,16979943562),(1547,102816753819818),(1548,1135026963334570077),(1549,9150566928848098377817),(1550,1504261105521393734),(1551,183625623232592),(1553,8929066406522781909138),(1554,1116971880478941265),(1555,16980541617),(1556,819718361281486902),(1557,869297544567799968),(1558,1121502421899878560),(1559,7969961829223346929810),(1560,53332488683585),(1561,1026944424595849410),(1562,1139547610493419701),(1563,626472924550667999259517182118),(1564,120410617634973),(1565,73148055839996933675049160),(1566,13355929156955920621615),(1567,436884901674221593),(1568,9150422813659485626426),(1569,9150404799260976144438),(1570,1121523865061171383),(1571,1031447472318914647),(1572,1117015867252736089),(1573,138546787344459),(1574,1089987120784113843),(1576,1612345848116207654),(1577,1103483076057931942),(1578,8929233021562488823895),(1579,8929061902373466046630),(1580,15101263953),(1581,972895730435014790),(1582,136904298733721),(1583,1121502422503882858),(1585,136902150979737),(1586,869294795721678902),(1587,837769596718465051),(1588,106115020071065),(1589,136902150955161),(1590,1441205211435073592),(1591,14698561740),(1592,9150454355355390812312),(1593,136902151151776),(1594,13208386729564038815782),(1595,106115154485424),(1597,869296445190406190),(1599,138546787311687),(1600,85767746019356),(1601,11143121551181348208687),(1602,1094498966211616915),(1603,1116991675178483832),(1604,9298249001915302977622),(1605,133048558084167),(1607,102816283811987),(1608,12953510057),(1609,968375087236792473),(1610,76171477315281164759933111),(1611,2072749),(1613,9298276039460415529140),(1614,13651113095330339184727),(1615,1062977070509433008),(1616,123708011643025),(1617,1094477526137757873),(1618,76171477310752275358351477),(1619,124806650757288),(1620,12550815787),(1621,8412557571359201657000),(1622,9150566931049000927325),(1623,9150404784419448447030),(1624,1099011914909573335),(1625,1094495120471548039),(1626,15089733908563463725062),(1627,123615100178949695544115210),(1628,120410080764061),(1629,103367622207080622914215958),(1630,1878064824006230066),(1631,968375087236792467),(1632,73450582447309368270971031),(1633,1288168042363060315),(1635,1612345298024849446),(1636,9298280542513306992820),(1637,810742502202212376),(1638,576524531696025650),(1639,98967590600810),(1640,1026919682631098536),(1641,119857236893723),(1642,157244793782331),(1643,1950117466483327023),(1644,2072753),(1645,837769589873303595),(1646,1292596872448065586),(1647,1139547611231355049),(1648,8929206034054416891962),(1649,1008926170479853643),(1650,66526963794000),(1651,837755298705260571),(1652,963872585039691799),(1653,117659959230487),(1654,684577383084515351),(1655,1504302337207435318),(1656,481935191867523119),(1657,98967590600806),(1658,6862873374452842102831),(1659,1630433370859986986),(1660,101167352053811),(1661,1116992771199459367),(1662,133605361377434),(1663,1094495120404390089),(1664,1396163716999208998),(1665,1288061932712206361),(1666,1139544311555645621),(1667,11437247068317056942099),(1668,7932973744041330139274),(1669,97309933486102),(1670,2343063),(1671,157242512302258),(1673,16711983320),(1674,183624549458000),(1675,1360187146983833647),(1676,4722911454162376318993),(1678,972895731106341011),(1679,122408351372412926619615298),(1680,11806461196059701379097),(1681,123315045737123898500644930),(1682,123617129618052973334986786),(1683,1693423836756484184),(1684,1914089222441812010),(1685,391843957598208026),(1686,15532622434706970304559),(1687,12470512453119216607250),(1688,14351864159359312551942),(1689,108816532174561988472799270),(1690,1121530462734844057),(1693,64684172933940255078326358),(1694,68917073626653331433922705),(1695,68916594038347704447410317),(1696,8966135553199758000274),(1697,70375254491153),(1698,9335079445720152146073),(1699,123708011577501),(1700,123708011643037),(1701,170977212579878),(1702,576529478290374685),(1703,14351864157160289263626),(1704,32989308665882),(1706,66524816007216),(1707,614085967227338116651662868536),(1708,53330676514872),(1709,1121521666641903776),(1710,6715299437806151417880),(1711,76473745636652473770516674),(1712,16980320469),(1713,4722803382617142648891),(1714,139101174407344),(1715,9335174015263536644182),(1716,19193585671),(1717,11142099159290017587238),(1718,68916815340722098231640220),(1719,1139536064279019714),(1720,2028404386283927211470834052063238),(1721,110025605586145804856688682),(1722,85770497769563),(1723,2028404386284037923464322595741730),(1724,950361788171845811),(1725,576514084724989977),(1726,4722659249833927589905),(1727,9150404794861318774800),(1728,8412544060560386654376),(1730,12765709907790813421594),(1732,3547291),(1733,9334894775044746346664),(1734,1026923531458674856),(1735,123314123386407213708361757),(1736,1008923977161121878),(1737,70374851567638),(1738,6937420966373134871370592548429897),(1739,1139547610560536781),(1740,792372905794208221733037932591),(1741,11142108172536653406235),(1742,981902378725490711),(1743,16617195854582279560451134473835200518),(1744,779210707002671249),(1745,119857237680263),(1746,9187307307807158878344),(1747,20771215915288153484462613428554760226),(1748,1103507265045233832),(1749,9297978721614217019446),(1750,837769592356388891),(1751,55617266144289887205113992),(1752,1139536062064197800),(1753,1121514517064655001),(1754,136903627448473),(1755,118477903405421912725274630),(1756,20267261987),(1757,65288783476248604570755222),(1758,13208337187767973240879),(1759,13087326310),(1760,74960116241692341310070841),(1761,8412526040113757782044),(1762,70375254458441),(1763,70375254450249),(1764,123314123386407214983479362),(1765,11437823592292419944470),(1766,1121529913448792245),(1767,156546505898354161178027518096747805097990),(1768,1026919682966642856),(1769,108203104088588605979025455),(1770,9334921794993176060076),(1771,1089973926376144939),(1772,106111194562666),(1773,9334921798841265389721),(1774,4722911482202741727288),(1775,157242646298730),(1777,1288149352678916154),(1778,12953264273),(1780,109412029912708484048576559),(1782,981883686357368922),(1783,106114483200145),(1784,9150422813660022513722),(1786,869295895434231855),(1787,1139547609419407541),(1789,1288115265536188444),(1790,9298275991627162722397),(1796,7707939646129764596837884078243900),(1797,136903694672041),(1798,6789212565475876470904),(1799,626472924476817994559859818664),(1800,9003105606939157668054),(1802,9298276039460415529128),(1806,968389380955103382),(1807,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576532,get4 s2576532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6441488e70f35 0x272a0d9c1b3051a 0x195c14c8ddf033e 0x23d42f480c30c1e) (w 0x363c67243a1934e 0x29dc1ef8aeb0c0e 0x208c39e81170232 0x1e9c40f88150f0a)) (q (w 0x1b3419e83a102b2 0x23d4351860f0c26 0xa3411282c90366 0x89627b89de8367) (w 0x2ac3688cc112b9 0x94c2478641052e 0x8c3bc87dd0596 0x311403c40ab8366))) (q (q (w 0xa5c0e4833b01fe 0x94c24787df1946 0x7260d980ab0592 0x3092146c7dd0365) (w 0xa346fe8721067a 0x2ac16483910392 0x158c27b87748157 0x269c061845107ea)) (q (w 0x355c22b87251392 0x16643bb85771496 0x16840d984df0ee6 0x37d414e877b0156) (w 0x1b343f640ab8046 0x1ec30987930e96 0xe445f5833d0fae 0x2ac1648a970492)))) (q (q (q (w 0x370a055cc910366 0x2fac2e941c98f26 0x6cc055828d927e 0x2da21d0c335045a) (w 0x7fc47a83010c1e 0xb241638ccb0bc6 0x8c05583a10582 0x104459d40238366)) (q (w 0x6ce28583ec8157 0x19c21d0cad90289 0x2b464743e7858a 0x123e2f884e287db) (w 0x1512147cad9051d 0x5ec6bb44e38a02 0x16660af8d3c8a8b 0x160a2e8c84913fd))) (q (q (w 0x5ec4e045838a02 0x19c60c98c9a8ba7 0x27723eec5f114ed 0xf7c1e847ed8be6) (w 0x217c5d2884491c7 0x7fc66848fd8682 0x2706160833692bb 0x150e49f86bb0a85)) (q (w 0x150c0c881cf0289 0x38722a1c93f040e 0xca35dc297189a 0x127c35d82c717ee) (w 0x127e2aa8be68067 0xcc1608c77052e 0x2bd2019c5430742 0x1efa2a1c9731392))))) (q (q (q (q (w 0x51410386bb9922 0x15941198d0e93bb 0x1c9c4db85e90c6a 0x13dc44849df853a) (w 0x2394011889513be 0x226444a85771126 0x10f457b49ff8046 0x1c9c4d389b70186)) (q (w 0x15dc4ff8c490592 0x21b444c8895112e 0x245c3c749ff8046 0x291e065811b0eda) (w 0x1dea18fc31f0485 0x1d5a533c577151e 0x2a3c3ba4a77951e 0x13dc547877294f3))) (q (q (w 0x299c47289df14f2 0x277c547877693bf 0x46c17f8c4093bf 0x159c0ac8233022a) (w 0x1c9c21e860f136e 0x1dec2bb89a711ea 0x277c23287570eee 0x85c08c89c293bf)) (q (w 0x183c033808302b2 0x31c06280f30c36 0x269c47a82b5057a 0x211443787b51496) (w 0xc7c70440838e86 0x198c20284d90ace 0x32d430286ad0d2a 0x5645e481190236)))) (q (q (q (w 0x1c6c4db846b08e6 0x20c06380c50c1e 0x269c47a86130e4e 0x2114644878b10ee) (w 0x1da443d87b510de 0x21e2041c27b13be 0x5bc0418779151e 0x20e4ff816902e2)) (q (w 0x8c4368a8f0ed9 0x94c08d881c81e7 0x30c307829702b2 0x245c3c789a711ea) (w 0x8c19180f30592 0x28dc67440f38106 0x56408a811b134e 0x5bc47a8a770c1e))) (q (q (w 0xaf604180f302d2 0x183c06181ed0d31 0x20c15e88f5134e 0x2072041c0f302d2) (w 0x245c3c7811b13ba 0x269c0ac80cb0eda 0x21b447a860f0646 0x37544f940f38046)) (q (w 0xc0417f895d03fe 0x81c58b85e3127e 0x33a44d341ed8106 0x1a640ac8a770236) (w 0x7b40ffc8f50c1e 0x20c079816902de 0x269c523815881e7 0x290a0f6c8f50c1e)))))) (q (q (q (q (q (w 0x31243b685ad11be 0x15d4320829d0592 0x17c489811503d6 0x225c12988f305fe) (w 0x7b440e42bd90da 0x20c0798323057a 0x30520f6c02310da 0x23cc15ec2ff00be)) (q (w 0x954030431f84a6 0x11ce2b984b50962 0x5a40b7831f03fd 0x20e04180f303da) (w 0x2a72079c0cb14c9 0xb2c6fa41ed8426 0xd342b640838106 0x23244e087be83ff))) (q (q (w 0x206234cca2f09b3 0x330c44548df9882 0x221c5e4879891e7 0x332c2328602922f) (w 0x23bc56b49c3827e 0x2b3c52549dd89e2 0xb044e18c8693bf 0x28bc4648337053a)) (q (w 0x122458149c38106 0x24e44e149f389de 0x24e60418b4b0106 0x2e8c4e1c3711105) (w 0xf5c5c249ff888a 0x13bc4f185e0948f 0x28bc46480230f7e 0x2d2c04189391382)))) (q (q (q (w 0x20c51749398106 0x296c46d890094cb 0x84c1138c0d199e 0x299e19b83390582) (w 0x24e40418a651c2a 0x21d4232877494cb 0x1ec38b8b0294ef 0x1b443df819d127e)) (q (w 0x29944e088c9145e 0x20e49c80830046 0x207238bc11d15f1 0x2e7a49cc81908be) (w 0x20c0fa4a65800a 0x2a1663f865294f3 0x1dec232887b0ef6 0x117c43d4a8f90f6))) (q (q (w 0x1e454b4aa39132 0x1e63688253192a 0xd661a483591571 0x2c020aac11d02a9) (w 0x70c4d44aa986d2 0x143c5f14ab998ae 0x2bde18a871c95eb 0x7d257cc39b16a5)) (q (w 0x10442584b019bea 0x2d4e08d82f49677 0x2e7e19c821319e1 0x2262595c4571655) (w 0x32f25e3c7f50046 0x1c94119857709ee 0x324c44888951126 0x7d40b980230592))))) (q (q (q (q (w 0x2cca0b9ca79178e 0x2cce2bb8a4b08ae 0x102c4ae8a250ab9 0x229448b84b50602) (w 0x4544b68bed1666 0xcc44d381590186 0x2c0414e82c1058e 0x1c944e488f50c1e)) (q (w 0x90a5f6ca7902e6 0xfd42b48b870af6 0x46430284b50cc6 0x56404c80c7022a) (w 0x1dec47984f7134e 0x22ec45a879d117e 0x27245f687d510ce 0x5bc47a87250c1e))) (q (q (w 0x5ce174827b02e6 0x4541d7829d1665 0x27244d381590186 0x225447a87250c1e) (w 0x2f1c64881f50046 0x10ec0b9816902c2 0x115c3d0417394f2 0x8cc687829d1496)) (q (w 0x27242b1856507ea 0x1c942bb84f70c1e 0x224444a889311ea 0x5c45e381f50046) (w 0x2a320b9ca7902e6 0x13dc5c3892707ea 0x302c6528cf308ae 0xb0409f819d199e)))) (q (q (q (w 0x1a6409fc337053a 0x28bc46481f50046 0x214a0b9ca7902e6 0x292c2d5876d08d6) (w 0x8e4687829d0592 0x159429d83b90466 0x13dc0f08c3d0a82 0x1ef444a88930aee)) (q (w 0x20745e38891109a 0x183c309870f0046 0x1c944e489ed11ea 0x30c10242c983ea) (w 0x183c525845702b6 0x26c445b420591ea 0x8141d7c799104e 0x17a43088b01053a))) (q (q (w 0x816164816903ea 0x8144158b1d0f39 0x23d430782c902d2 0x13620b9c17314f2) (w 0x29e2102ca2f0046 0x8144648a2f027e 0x90a09fc17303ea 0x13dc2b48b870afa)) (q (w 0x198c25a88b907ea 0x46c08c88890c0a 0x2f2406280c7022a 0x183c4e489a702b2) (w 0x1e6c3bc88f50e4a 0x1f4413d816902de 0x8c44b88c110c6 0x23244e08c8682e7))))))) (q (q (q (q (q (q (w 0x1fcc45e8173145e 0x378a09fc13f1166 0x23d4307817399aa 0xb262088472840b) (w 0x1e453c86d1040a 0x33f443e446b827e 0x183c0ac88ff022a 0x11ac0b4881d11ea)) (q (w 0x4fc03c81f50046 0x28bc533446b94f2 0x1e40fa846b08e7 0xc0d74079827e) (w 0x5ec30a89050c8a 0x13f42808c3c8007 0x7dc13281b70006 0x240455a82f70422))) (q (q (w 0xb04146400383c2 0xc7c64881451b16 0x2b9c54b413f80f2 0x321c22f87be828b) (w 0x1c5c65d428d8c06 0x11ae49c8828863f 0xda42b48a110a31 0x1366228845307ea)) (q (w 0x168c0198c91039d 0x8c03c8083111e 0x168c01941cf83ea 0x812019c1f50106) (w 0x5a401982c902d2 0x7d403c80830da2 0x7d423981cf027e 0xf1c5064033827e)))) (q (q (q (w 0x94465f40798bc6 0xd5c1a683588107 0x73e27b84d8827f 0x167a102c0e712d1) (w 0xb2612986d1171a 0xd5e1298a1f1451 0x9441acc0e71441 0x1b4c31a8156878f)) (q (w 0x264458988ce88e7 0x1a665268d231a3e 0x3942288aaf1441 0x210c41f88310aee) (w 0x1e86072896a8e2f 0x1c5e22f84570e2d 0x1a620e7c0e5039d 0xc2c41348f38a3a))) (q (q (w 0x249e2d385770656 0x24e614d80b51631 0x25a61288a1f1705 0x7a618081e91481) (w 0x26c63ab8afb0ed5 0x28463ca8afb1105 0xc0417f82510301 0x117c22882408303)) (q (w 0x110c1204a1f88ae 0x37c44688c1a9453 0xbc2520c0c301ca 0x10443ba877709ee) (w 0x12dc25a839b07ea 0x30c0728df114de 0x299e39289c913da 0xbfa53cc15f1b41))))) (q (q (q (q (w 0x1e843ad425184a2 0x63c07882e68eb7 0x4fc3ad817f031a 0x2cac255413f8876) (w 0x30c47a86c1149a 0x10e40a8417f94de 0xd742178c5a85cf 0xb9c2cd4439883e)) (q (w 0x181c1b78dc885cf 0x35c0688ba509ca 0x20fc418845f1746 0x20b441b87ab1076) (w 0x15a22cdc6cf0d6e 0x181c3adc17b02fa 0x35c068836f0d2a 0x1e861fe8ba3174a))) (q (q (w 0x129c0eb853d0a71 0x22dc0ac83010bc6 0x1adc30787a1117e 0x2b0c39289ed136e) (w 0x12ec39388d51a4e 0x23d436784e5097a 0x3441bf868a8f43 0x22c45d18ba501ae)) (q (w 0x1dc35b87a10f8a 0x12ec39388d51a4e 0x23d436784e5097a 0x178c0eb81d08f43) (w 0x2abe27b81d18602 0x21cc43b887510f6 0x1adc56188fd0f42 0x1e8639289ed11ea)))) (q (q (q (w 0x159420183bd1751 0x322418c85431506 0x26dc3928e091546 0x2114309871b0e4e) (w 0x12fc386887710de 0x21d427b81d11546 0x119c236887310ee 0x27b42cd87a108be)) (q (w 0x137c13d88f50e4a 0x28dc019804b05d2 0x166e0af808e8a87 0x2124442839f03e9) (w 0x221c44187b910fe 0xe7e2a1886b146e 0x1e6427b83a3171d 0x1e622a1c4c11832))) (q (q (w 0x11c408e89b1039e 0x150c526817f08ae 0x35d450289b713da 0xe7c39387251422) (w 0x20f4557884282ff 0x2f2a0e7c83b107e 0x150e10d89b5053a 0x14ec32181db0de5)) (q (w 0x219c1d187dd0a6a 0x23d436784f703a2 0x17820e8c72513da 0x7a4036819305ce) (w 0x228439b874f03d3 0x22940f4875085cf 0x7a43a64643917e 0x190c0e8889d116a)))))) (q (q (q (q (q (w 0x12f40e7854305ce 0x29345618d270976 0x1c944f6872711aa 0x1c5a0e8c03303ea) (w 0x11c40e787630b8a 0x13dc2d184d8839f 0x115c39389b7140a 0x1c842bb81fa83d3)) (q (w 0x227c42d87371176 0x119c309871b03d2 0x166c3ba41e988da 0x154c2aa8aaf0e9e) (w 0xc0402c805b0bc6 0x11c439289ed03d2 0x10cc0a840598a86 0x1b40728451083e))) (q (q (w 0x3c3a8877700b7 0x233402d874c83d3 0x73c2a181e900b2 0x27b40e8845708e2) (w 0x7d43938725136e 0xe7c00784df0066 0x168c1ab405982fe 0x2e841c6405980b2)) (q (w 0x221c4d380c309b2 0x221427b805b9106 0x26dc5028887001e 0xe7c02c88830e4e) (w 0xf1c09f4059946e 0x1a341fe8326827f 0x211c42e88610466 0x4fc0c082ff002e)))) (q (q (q (w 0x1c9c4db803309be 0x23ca09fca3700b2 0x292c56385a90572 0x1a0c39388d50aee) (w 0x9443dd417f8c26 0x111202cc13f00b2 0x71209fcba31916 0x1640e7c00f0b46)) (q (w 0x7a621c838c83a3 0x23fc41283711425 0x90447a86a30c1e 0x2d6c095868a85cf) (w 0x8cc5458dc70746 0x208c45781e11a82 0x3c17387c510ae 0x23d435186d10096))) (q (q (w 0x12ec39388d51a4e 0x90422f8a4d097a 0x1782095c03303ea 0x28841c682e78dc2) (w 0x23fc561882b0b46 0xc9e02c88f50c1e 0x20943e184e11839 0xda447f88f50d46)) (q (w 0x290450f845307ea 0x183c0e8812b08ae 0xc9c019805911ea 0x4ae02c81d10256) (w 0x15a45c3837f1755 0x23d435b83fd174a 0xe320e8c727136e 0xd5e07383278e3e))))) (q (q (q (q (w 0x12ec25e81d10482 0x1b3413d84e509d2 0x205440f80330c26 0x208c41284f7012a) (w 0x11ac52084d8812b 0x183c26f809508ae 0x1c9c4db8a0511ea 0x208c41284f70f52)) (q (w 0x16409588f7104e 0x95438f8572812b 0x23d45a486d10f52 0x25602c812b012a) (w 0x14da095c2bb1429 0x27b40f084f713ee 0x5fc4458725110a 0x220c3dc887f1092))) (q (q (w 0x7d422f88871036 0x25401988330482 0x11b447d41d180b2 0x5fc3bf8ac70e3a) (w 0xe7e30986830616 0x1c9c4db8a0500b5 0x221c441888509ee 0x16e04a81d106ae)) (q (w 0x2c4c34c86491b29 0x1dfc2668ac70432 0x1a0c22f88e9149a 0x74647a86b70c26) (w 0x16a461e832515e9 0x178c2ba853d1bba 0x184c387845f0bc2 0xd5e0f0872513da)))) (q (q (q (w 0xacc15c82151305 0x242446786ff05ee 0x222c44281e106ae 0x21242f4861103a2) (w 0x157c40d87b910fe 0x24ec1bf851686af 0xf1e3dc884910a6 0x9ec120835703e9)) (q (w 0xf1a1abc8831066 0x85410c86fb0412 0x1dfc56384cd0656 0x184c341887f0616) (w 0x17a43088727140a 0xf1e52688e90776 0x67c37f832517c5 0x78464982990466))) (q (q (w 0xaec3b580e5053a 0xf1c445888516ba 0x157c019883304f6 0x347c2eb43c79106) (w 0x2b1c1958b130b4e 0x1c6c341830b0efe 0x1bfa21cc46d0c26 0x2884119888505de)) (q (w 0x21fc42480331066 0x183c1e38a410f72 0xd5c40d81f511ea 0x16404a805b0066) (w 0x16e03184b680b3 0xc0204acb891079 0x16e4fc818100b6 0x5d419f817f0d1d)))))))) (q (q (q (q (q (q (q (w 0x1620bac6810d1a 0x89441e405b80b6 0x1c9c39289b713da 0x2520c0c83b107e) (w 0x210c2bb84b507ea 0x73a04ac83b107e 0x5ec0bf41cf80b6 0x276c45d417f939e)) (q (w 0x23ea0bfc17f0092 0x208c45a8b77158e 0x1f340e8433f8f8a 0xcfc0bf8827117e) (w 0x904220834106fe 0x1adc34188e9149a 0x349c39389b711ea 0x24da0bfc6130e1e))) (q (q (w 0x73c0bf841302ea 0x12d425b83f50736 0x16c04a81f50942 0x20920bac0590066) (w 0xc2c411882717be 0x20920bfc9270bae 0xd1c27e84f7073e 0x73e4e7856302f6)) (q (w 0x228c42f87cd0871 0x13f419f41d1904e 0x7442b181cf068e 0x1a0c236892702fe) (w 0x1c9c4db86130e36 0x1244fa88ba82ff 0x5fa0e7c8b5117e 0x12dc1cd81cf1716)))) (q (q (q (w 0x7d40ba872513da 0xcc02c805b012a 0x5d605a8aa6812b 0x1dcc3bb82250ee9) (w 0x30c0728a2882ff 0x73c38f81c4839f 0x2d741fa82bb02fe 0x1adc02c8181096a)) (q (w 0x27b439389b711ea 0xcc02d80950e4a 0x39453388cc812b 0x115c10284df038a) (w 0x25422f84710482 0x16e02c805b0066 0x9041b8833f1825 0x349c220837f0682))) (q (q (w 0x23a4341870f0d6e 0x117c30988f5149a 0x104416481f50482 0x16c01984b507ea) (w 0xb9c14b409580b2 0x30c5ae829d096a 0x23d435b82410886 0xfd40198a370822)) (q (w 0x1044120845f096a 0x16c04a8a37096a 0xe6202cc03300b2 0x2412020c5290082) (w 0x2c5c02c405b83e2 0x204c6f4883e80b3 0x321204ac83d1076 0x13dc5da40b18162))))) (q (q (q (q (w 0x6062008dce82ff 0x371c1ce84590f6d 0x35c2fc8b430a62 0x1f4443c89a701a2) (w 0x22f402588a710c6 0x73e45988f50d46 0x22240e78d0d03d1 0x16434988f50c1e)) (q (w 0x74647f8828839f 0x21e425b839b1685 0x89627b88b8840b 0x28841fa82330ad2) (w 0x8140ad80c3071a 0x23d4351860f117a 0x1644598727136e 0x1bea0e7c1cf040b))) (q (q (w 0x233c0de821513ae 0x17a430882ef1ab2 0x1fcc45388630fa2 0x73c51b88290abe) (w 0x164019884104f6 0x269c0618968839f 0x23d430781d1039e 0x8140e8c0591112)) (q (w 0x21e45bc88f4840b 0x12e41cd8cfd1166 0x16410281d1082e 0x4e425b41cf839e) (w 0x81622b8c5883a3 0x344a164c0e717a5 0xeb425842e788fa 0xd341a4844c85df)))) (q (q (q (w 0xd1e1d681d0867f 0x279a1abc38f06f5 0xbbc637438f8826 0xe7627b86d485df) (w 0xe7e1b0840f18dd 0x26aa1e3c42f18dd 0xb860cd819505c2 0x1132200ca870bcd)) (q (w 0x274c3fc438b8716 0x22ec3f3888a881f 0x201c06487708873 0x47c18a867a8973) (w 0x8b461644d98746 0x150e0d48bfc8a53 0x20ca2cdc2a70df5 0x55a2d3c8890be6))) (q (q (w 0x1b442b64643928a 0x1efc2f88c868cf7 0x6a40648bf88d03 0x275c2f888928d1b) (w 0x1a6617481f503c2 0x1b5644485f110f9 0x8a379c2270ab9 0x1f8419747178be2)) (q (w 0x1e862a586f28e3f 0x25d446085f31085 0x1eee06489a28f53 0x21263ce8a611175) (w 0x233644585ef1065 0x12a41d18b2f0f2d 0x1d340d4873a8953 0x23ee68e8c2e91e7)))))) (q (q (q (q (q (w 0x7aa47ec467167d 0x1afa493c06d00e2 0x1afe228845307ea 0xa1227ac2a909e9) (w 0x17b4011493b99da 0x25d6136832092d3 0x22e24a2c94502b5 0x3244a246b18d62)) (q (w 0x22bc3ba81a91307 0x274e6d182fe9363 0x383a49dc93b14a9 0x2b6445f49db994e) (w 0x47432149e78bda 0x218445284828c87 0x27d606589488907 0xcdc16a88c91815))) (q (q (w 0x120c2ee4a118a52 0x149c3f744838b22 0xebc08d8a488bbb 0x25123f7c799104e) (w 0x6a40648335053a 0x1fc4458822b101a 0xb6c2e385dc928b 0x171e56c81930a4e)) (q (w 0x22c40d48d0b1289 0x8ac40680c90fe2 0x251662e87770b8e 0x251450881690fdd) (w 0x1fbe56c88bf0fe2 0x20fc2f78cd9117d 0x357c2ae49458fde 0x120a508ca251866)))) (q (q (q (w 0x365c507448386ba 0x25142418c331422 0x1fbc41f85ef117e 0x7fa241c8a510c2) (w 0x15241b381ff869e 0xd3e49f8ab10b0e 0x1fbe43d85ef1061 0x334143869f07a5)) (q (w 0x21c43b8880706e2 0x1a7e1eb8a25113a 0x251628489fb05c1 0xcc4389854d0ab9) (w 0x1fbc6758a748e27 0x283c1a381830e26 0x242c34f84f1128a 0x124422b829d0b72))) (q (q (w 0x1fe234fc47d0466 0x1dea389c8110bde 0x20ea4fdc7630bde 0x1102508c8b50bde) (w 0x17bc609498b9316 0x28440d4898b18fe 0x156419a87ef0e26 0x115c34f85bd0a36)) (q (w 0x1f1c220469f88fa 0x17bc3bd8c7f0e27 0x304c38987628f8f 0x2a72389c7ef0f8e) (w 0x1c4c16585bd0ab2 0x1f4c05a83f70d3e 0x19ec1fa86d10ade 0x124423e845703fe))))) (q (q (q (q (w 0x38320ffc48d069e 0x33d43fb424b8496 0x22b42f7883887ef 0x21a42f7882e8cf7) (w 0x6a44a884448d3f 0x300c6df4713819a 0x115c00688470ece 0x1bce2a686f28f8f)) (q (w 0x8b46658c0319e5 0x1f4e379858b066a 0x1bcc3e989d50c05 0x304c32947d38b16) (w 0x2a144a8c5ef1073 0x283c3e987ef13f6 0x11f422b87c7144a 0x142c246834f0922))) (q (q (w 0x7fe0ff85b70b66 0x1d9c34880cb02a9 0x5bc0b483d7108e 0x5c42e833f1096) (w 0x13bc276800d0026 0x7fc6898c331282 0x28941a7869e82ab 0x5540ff8d1307d6)) (q (w 0x161c48f834e82ab 0xdc436b83d4869f 0x7fc0aa84ec891b 0x55424384ec82ab) (w 0x162424385bb0aae 0x22ea0aac48302aa 0x251c22341ff8bde 0x21cc60388088b67)))) (q (q (q (w 0x1b5e6ae87688d23 0x31ba3e3c1691191 0x13b41b08557155a 0x1f4e4a08d131866) (w 0x33ac1fb860d1a2d 0x15441398a630892 0x7ac10983310b7a 0x7d456c86f30aba)) (q (w 0x11262ac833487ef 0xf944ee83f70b72 0x26641e183ad06c6 0x1f4c243847d15ae) (w 0xeb60aa855f18ba 0x36fc3d283710e25 0x3400980170ece 0xbcc2e58c3c87ef))) (q (q (w 0x2404327892d13da 0x26a22e5c4f703c2 0xb2c3948a9704e6 0xe8c68a88748c1b) (w 0x220c5c2886a8e27 0x1cb44978bc88e53 0x21ec435878b1032 0x5542af860c8e5b)) (q (w 0x115c4ff460d9922 0x1acc4f488010c1a 0x32c316862f125a 0x222c3b580f3062a) (w 0x5546698ad90f1a 0x3ce1d6816902de 0x247e0ab88d119cd 0x31fc1b88b2f0f29))))))) (q (q (q (q (q (q (w 0x1acc223892f87fa 0x247c316862f12e6 0x5a40aa8ad907fa 0xeb4079881a923f) (w 0x8cc59486c281e7 0x1d5c3bd8297165e 0x33ac67480cb0596 0x3cc1fe891f0186)) (q (w 0x5540b781690876 0x8cc39640f395b2 0x5a40ec82cb052e 0x1b0e07983ad15b2) (w 0xcfc2df84311865 0xf4a48fc47d1a26 0x155c54a4947924a 0xb542ce898b8b76))) (q (q (w 0x1b0c23e8451123e 0x1b0e0aa855f15b2 0x108420f84311315 0x157c1d68a4f015e) (w 0xdea057c6c302aa 0x2b64017844d16e2 0x762210c1550abe 0x108607984210c1a)) (q (w 0x1cb41658c9119f1 0x5a4210847d03b2 0x2bc07983ad15b2 0xe8c4d8880a815f) (w 0x2c9461940f394e2 0xcfc210cab3152a 0x5542af8b711a26 0x3b2226c47d15b2)))) (q (q (q (w 0xa5c51a802d07da 0x165c14789ab1956 0x7ac53140ed8596 0x5419a85590b7a) (w 0x26ac0aa855f0b8e 0x5600780af17d6 0x211a0c7c967031d 0x15421fbc45707ee)) (q (w 0x5542af85bd031e 0x7d456c83f70ab2 0x3b400a83350426 0x157c0b780af089a) (w 0x6cc3c4418f82aa 0x5a400a818f0b7e 0x157c2e38beb075a 0x5a44e980af02aa))) (q (q (w 0x16f200ac0af075a 0x5470682730ab2 0x171c5f585a1066a 0x220a00ac1550abe) (w 0x24944a38b85125e 0x56c316863112e6 0x344c2758944831f 0x3cc43541b38a0e)) (q (w 0x13b2079cceb031e 0x3cc1eb855d0b72 0x2dfc14e815512ba 0xb6c16a83310366) (w 0x2b640b481f5002a 0x2bc22680ed075a 0x560b781550abe 0x1a52057caa907a5))))) (q (q (q (q (w 0x16fa076c46908de 0x3ce62b82c518a6 0x139a0c7c1ef1815 0x181a0d9c3d9097a) (w 0x77c0ad43f7818a 0x3fc1e4815283bf 0x1a2a07fc49706ce 0x2f62050c4270142)) (q (w 0x264026801d0372 0x56c0ac820f041a 0x9a613486350cae 0x26400e804d0c0d) (w 0x56c0ac820f041a 0xc9a226c62b11ba 0x9a419643278012 0x3662134c687065e))) (q (q (w 0x302a24bc6870cae 0x302a2a8c2d905a6 0x2efc60545b994f6 0x15162a282888c1b) (w 0x1b0e0a581030125 0x784545472d80e6 0x247e2f98b5c8f13 0x24be2f889e71179)) (q (w 0x21024a2c0c31291 0x254c31f494780b2 0xfa427c463f970a 0xff425744f987de) (w 0x254e6b083669293 0x16561b385950bc1 0x11f43f784571509 0x24cc3d4849113f6)))) (q (q (q (w 0x1fbc24889fb12a2 0x24cc22b87a908fa 0x7fe0ff883c92a3 0xf5c1fe8ae91839) (w 0x1f4c2768575119a 0x1fbc1b889510b76 0x5540ff8a1109ee 0x13b20ffc9330f52)) (q (w 0x254449981ff0aae 0x157c5b8842083ff 0x1ea44a881ff02aa 0x7fe499867b0d3e) (w 0x155e60785f50f7d 0x20f441f86670ff1 0x19ee41b882d1076 0x224c44a86671005))) (q (q (w 0x199e446884d1122 0x199e33385f50cf5 0x66c0ca81990aad 0x213c2fa882e8cf7) (w 0x1ea62ef81fe8d3f 0x1fbe41f85f31179 0x20b644885f51075 0x20be44985f51079)) (q (w 0x2252466cc1716fd 0x14dc04a84f70bea 0x24c441781e1105a 0x200c2fa87f8812b) (w 0x25462f181fe9267 0x20fa4aec5e103fd 0x20f24b3c8950bea 0x303a4c5c8b90be6)))))) (q (q (q (q (q (w 0x1eb24d8cc870be6 0x155a349c6930be6 0x199e33382cf058a 0x151a3d6c97b1061) (w 0x335c377497b8de2 0x25641782e9012a 0x1ad44b385871c21 0x261c22b81ff126a)) (q (w 0x18c0e846ef9b22 0x26620e8c1eb00c7 0xb3c48549d38b0e 0x15b413780b50aae) (w 0x2d64c381ff12e2 0x199a485c2cf0aad 0x16842de829d016a 0x24c40fa86d1130e))) (q (q (w 0x18e0318912816b 0x18c60b890b16fd 0x7fc4c389d30a96 0x19bc296893280c7) (w 0x8cc1fa84410d72 0x18c4b8856d14d2 0x274c2de80b5053a 0x261c22b81ff0a96)) (q (w 0x20b46c883710da2 0x4544a2829880c7 0x70c0e8830116fe 0x20b46c883710322) (w 0x45466e8158816b 0x7f417e83010466 0x259c27b80b50aae 0x1ea42ba85870b6e)))) (q (q (q (w 0x261c22b81ff1766 0x2d6031882f105a 0x2d44988ab10129 0x1bbc031855d0426) (w 0xd6c1ae83950902 0x20b4368898703fe 0x7fa031c1f5105e 0x7fc2c883670f5e)) (q (w 0x18c34f867b130e 0xd9c1e386ee812b 0x2543d4854916de 0x19ec4c381ff00c6) (w 0x20bc41686d10d3e 0x261c5f8855c80c7 0x2560ff80630a7a 0x2d60d4823d0df9))) (q (q (w 0x78405a8ab91265 0x13dc10981f51262 0x1c120e1c82d12ce 0x84c1198565179e) (w 0x24d41fa84b083a3 0x14ec5da85630736 0x82c32789ed1392 0x7440a289330352)) (q (w 0x16dc2ba821303ea 0x1ea42c3896709ee 0x7fc031853d012a 0x375c417882d130e) (w 0x15d42c385b70386 0x2543d48593105e 0x7fc4c380630a7a 0x195c31a8c828387))))) (q (q (q (q (w 0x51411985650e0a 0x16dc4b384f70386 0x84c3d485750b0e 0x7d4031853d012a) (w 0x261c0ff882d105e 0x261c27c81fe80c7 0x18c2a9869f0cf6 0x25456f83f2812b)) (q (w 0x18e031839303fe 0x18c42e8a0f1315 0x70e24187ee812b 0x17cc4598859141d) (w 0x1a4a0e8c0631076 0x4e0068013002e 0x103a0fecd6103fd 0x27dc35a43938fc2))) (q (q (w 0x7443d689990b4e 0x18c22b81ff141a 0x26c21e3c98b0026 0x103e0cd81950332) (w 0x7fc20787af078d 0xf1e03181c303fa 0x211c42585db1b7d 0x115c5078095001a)) (q (w 0x18c1e3847d0386 0x7f40ff8999127e 0x1ebc03183c708fa 0xdc40e8409583fe) (w 0x28343d684570ca6 0x4c2078a5f0ef2 0x18c04a855f02aa 0x70e0ff89510a92)))) (q (q (q (w 0x28343d684571071 0x297c0e185f30ec6 0x103c0ff89510a92 0x2542af81550026) (w 0x8f4145401380c6 0x25619f884680c7 0x31ba0e1cb970b75 0x13dc05a41d18a92)) (q (w 0x7f661d8418816b 0x286437443c78b22 0x13b2207c3a309ee 0x1e0427644198ab6) (w 0x120e0ff89870026 0x12d41cd81151589 0x37ec3c544f98962 0xd741a789988a5b))) (q (q (w 0x4c24181ff06b6 0x155c2a58950869f 0x120c70581ff16f6 0x2c9c1ea45a78026) (w 0x18c43598925088e 0x176e58880d90c5e 0x12d41cd81150e31 0x362425b46678962)) (q (w 0x1234289839b0db6 0x1ce44b3882f09ee 0xd3c2d3851b0cce 0x20b41b885db1266) (w 0x7fc49f84830876 0x114c57c84b6869f 0x56c0ac80c3022a 0x1c143808635124a))))))))) (q (q (q (q (q (q (q (q (w 0xfd45ef882e8b4f 0x259c2f181d1105a 0x169c4ae85750b0e 0x120c009834f1b22) (w 0x25fc276434f83fe 0x250449f834f0b4f 0xd3e241801303fe 0xf5c31889251a29)) (q (w 0x21cc40484ed1622 0x382c1a7882d1106 0x1e0a2edc4830026 0x24cc08e84ef02c6) (w 0x2c440ac8d9d19d6 0x4c705834f02b6 0xe8c41746678906 0xf541eb84ed126a))) (q (q (w 0x199c3188925170a 0x199e1a7801306e2 0x7fc04a85a71b21 0x169e24181950026) (w 0x169e2d386670bb5 0xe8c0ad898107a9 0x24d4499882f0192 0x2d44619892906d2)) (q (w 0x28f42e0859105be 0x6541a785a7067e 0x4c293897d1c16 0x155a2d3c1ff0906) (w 0x120c0ff8c9716fa 0x325c0ff45578b4e 0x199e5828c328bb7 0x30d4667467b90ba)))) (q (q (q (w 0x344c33d455b8ab6 0x30ca2adc4ed0ab6 0x164454f467b8a12 0x7fc00984830aae) (w 0xff420c840e8d27 0x1a4c33d809510b2 0x5542ed855b0a7a 0x4c24185a70aae)) (q (w 0x2ecc0ce409583fe 0x1a744e48b08881f 0xdc424683d50a36 0x10661fe83a309ee) (w 0x169c2ed8bb319e5 0x12360ff8483012a 0x249433dc9f109d9 0x1a4e1d181590c62))) (q (q (w 0x13b46b383eb1565 0x2542468419081e 0x5542d385db0ab6 0x7fc00984830aae) (w 0x179c1f583c6881f 0x7fc04a84ed081e 0x5542af834f0026 0x13b204ac4830aae)) (q (w 0x155c24185930802 0x199a1e3c1ff0026 0x22041e38ded0a96 0x169c2ab80951096) (w 0x4c0ff8483069e 0x208c5ff87f68027 0xff422340959a2e 0x20743d9878e83ff))))) (q (q (q (q (w 0x2c521a7c013106a 0x1c4c1e843c788ca 0x12bc1d48d9e881f 0xdac4b984c70986) (w 0x29b439287c306e6 0x13f45c3436b8746 0x5f429d43738a06 0xd041b5441982f2)) (q (w 0x10641fe8a6d06e6 0xdae1d1872513da 0x7621b9ca1b14b5 0x248a20cc241166e) (w 0x139201dc03b01c2 0x4c47a40e1897e 0x21b2246c60f0907 0x211c22b80e113e6))) (q (q (w 0x130e366801310e2 0x2da22abc2d90721 0x5622adc557091a 0x22430145938c56) (w 0xb8a044c0bb028e 0x24a171c5b704ea 0x180c101854f118a 0x21c442380bb028e)) (q (w 0x21e44aa87108407 0x3fc0ab84930c5e 0xb8c10181090186 0x21c44238575086a) (w 0x178422b8013022a 0x130a07fc12f0072 0x3fc101c87b0b26 0x156c09a886b022a)))) (q (q (q (w 0x21c442385990832 0xcbc10c81f481ff 0xed434a8991054a 0x3842738425070a) (w 0x12fc25684ab0bb2 0x51c013810a870b 0x124e01c80930122 0x211c255c0bd12dd)) (q (w 0x9d469d44ad90e2 0x1784256811302a6 0x12b601c82130926 0x44408980270111) (w 0x21ec256832f053a 0x256434186cd070a 0x2da4316862b12e6 0x1ed4437853d01fe))) (q (q (w 0x4d44358115108a 0x4bc01c855b0ffe 0x211c2cc886d0832 0x226418801310e2) (w 0x30c013808b1255 0xcbc2c986828117 0x12fc0458111053a 0x4540a385e310f6)) (q (w 0x4bc01c813510d6 0x30c463832e8117 0x22c089810b053a 0x22e0978039022a) (w 0x130c07fc5e310f5 0x45406181570c56 0x22420c813510d6 0x22c2f182028227)))))) (q (q (q (q (q (w 0x106409a886b022a 0x21c4423859910da 0x22e04488310026 0x51c1c2c96f0125) (w 0xe44388847017a 0x80a256c213025e 0x44c08482e30bbe 0xe409a886b022a)) (q (w 0x22404584ad025e 0x3fa089c4190ab6 0x30c1eb892b097e 0x12b4089810b0926) (w 0x4c044808b0426 0xe409a886b022a 0x16644368419025e 0x180a044c871108e))) (q (q (w 0x156c0448def18d2 0x21c442385988113 0x2260af80888117 0xe12043c0870295) (w 0x634088806d0396 0x2f4438884701de 0xf4044814d0172 0xe6469f40ef82be)) (q (w 0x72c0e9896f0126 0x3bc013802b0222 0x21c4423814d017a 0x3be044803d02be) (w 0x1a0c216844d0d29 0x21e44aa832f0b5a 0xf64339872d0916 0x13a427283d707b6)))) (q (q (q (w 0x211c13486d30e2a 0x21c442287b510de 0x64c045886d02be 0x2242ab88310026) (w 0x2f424a40ff88ae 0x42e0e983950212 0x21c04989270601 0x57c08581d5020a)) (q (w 0xb7c6d24105807a 0x1f8c07f8213020a 0xf404580270052 0x24a013c08903b2) (w 0x1f2045c07307d2 0x21a02ac09300aa 0x211c02a815f0956 0x22401e815f10e2))) (q (q (w 0x1f8a013c0ef004e 0x3bc013821301fe 0x25bc05e814c804f 0x21c442386730122) (w 0x22401e819302be 0x57c0a64027804e 0x2ec6d0860280ab 0x57c013808900aa)) (q (w 0x17042488768804f 0x373202ac29d054e 0xb5419a407d85aa 0x7ac1098c70810f) (w 0x236c0eb805f041a 0x8cc31882fd05fe 0x33ac15787cb02b6 0x76443c87ff0ed2))))) (q (q (q (q (w 0x236446640898fc6 0x3fe47c828481df 0x8cc07f41058352 0x42e675828881ff) (w 0x91a088c09b048d 0x298c2ef411384ca 0x52e0df8afc825f 0x34ca0c6c16313e5)) (q (w 0x75c225419384fa 0x17a431a85430407 0x1f8c3ff81d910e6 0x23242948a8885bf) (w 0x17b443c886d002a 0x222171c0130bd6 0x21e42f8886d131a 0x4c171887b15b2))) (q (q (w 0x17c611438585be 0x8b40f58335001e 0xe841c2860316fe 0xb7c00982e310f6) (w 0x2b6404442df83b2 0x180c116833505b2 0x22616f8c970fd2 0x25521b9c3a306e5)) (q (w 0x22416f829d19be 0x1ffc07f83fe870b 0x180c1c2801303b2 0x1b444398d050352) (w 0x76416f87ff0fc6 0x2bc2044cc970112 0x21b207fc87b05c6 0x1da422b849113a2)))) (q (q (q (w 0x1ffc4aa82a70b7e 0x20c4044887b05c6 0x14542978542870b 0x296c38d86d90baa) (w 0x21cc43a81a90c26 0x8cc65485428733 0xfa60d4860b050a 0x194431782030421)) (q (w 0x1f8c43981a907d2 0x22443d82e30ffe 0x80e19a829d03b2 0x3fe418808901fd) (w 0x1e2c0138d190e85 0x21ec17187ff01fe 0x269a07fc8310112 0x22443d82e319d6))) (q (q (w 0x9c52b878a87d3 0x26d430987430d06 0x1066044887b05c6 0x255443c80ff07d1) (w 0x53a07fc20303ea 0x4d403a81510202 0xa9c3c583670ed2 0x20c41c2842f1762)) (q (w 0xa1414e8beb0b7e 0x15bc2b6823304ae 0x149443887ff108e 0xb7c0ec8bc30c06) (w 0xc941cc41018a4e 0xb8c3ff851b17fe 0x80e439808910f6 0x20c410184190215))))))) (q (q (q (q (q (q (w 0x4042ba85b517d6 0x17a436686030cde 0x6a436886131786 0x21ec17182df0ffe) (w 0x21cc29381d90112 0x1f8a07fc1f501fe 0xb8c3ff887317fe 0x406109808910f6)) (q (w 0xb8c5ff40ff81fe 0x42e3ff808910f6 0x115c01389d10f15 0xa9c2e0886d0ed2) (w 0xa1443c829d00aa 0x17a4366866f120e 0x22443d82e30c26 0x1d0c3ff81a901fe))) (q (q (w 0x9e119810b0436 0xb8c19a8b950bd1 0x8cc013883110f6 0x1ffc0d481010112) (w 0xc0c0eb8210804f 0x17a432b863516d2 0x6a4013887b05c6 0x9e0ec80890ffe)) (q (w 0x21ca02ac24f0a21 0x1e0a013c7e3004e 0x3fe0b48089963a 0x40622c845d0d29) (w 0x25c0ab861f01f1 0x374207cc407013a 0x42e19c83370396 0x35320eccad91021)))) (q (q (q (w 0xf8c3db42038bda 0xcdc00942df87c2 0x12d437082fe85c7 0x18425a43038bc2) (w 0xee42c140618962 0xe660098724870b 0xf865d28d9d0889 0xf8e41482a91025)) (q (w 0x20321f4c19f129d 0x1b6433e44079622 0x112e11e8a8a8833 0x113639882af0ea5) (w 0x209c45b81e117c5 0x17ac0aa88bc8927 0x89c1168c0a892b 0x72c13a8c0a8957))) (q (q (w 0xe4213ac339066e 0x9bc08544ad92c2 0xb046f644c3866e 0x16cc5884525858e) (w 0x13dc2e6452f81b2 0x155e00985a28a9f 0x269a115c28f0455 0x266c448428f8026)) (q (w 0x2b340b386f48ab7 0x7fe1b881fe8b27 0x8ae129822b0aad 0x221c034c0691109) (w 0x107a2abc56707fa 0x149c66445678862 0x924129807b059e 0x321c38b8c7a8b4f))))) (q (q (q (q (w 0xb1e16382c10f7e 0x16841658be11b01 0x30c33a82968b67 0x1a642f8881c8b6b) (w 0x12fc6b145cd93ae 0x177e02481de8bb7 0x187e64385eb0fad 0x22fa296cb1d0a59)) (q (w 0x14b46744667892a 0x2614019452d82b6 0x23244e086808ce7 0x243233acad9145e) (w 0x33c443a467d8236 0x16d62da8a6e8d3b 0x258a115c22b0531 0x153c41f469f994e))) (q (q (w 0x153e009883d1076 0x1ebc63784311331 0x1ad65068c328863 0x363a35cc45f09c9) (w 0x8ac14a46e98cb6 0xa561b88aa08457 0x1bbe0d882cf0455 0x13c421a807913b9)) (q (w 0x1a7c668443589de 0x1bd649780128d3f 0x4a2b6c5870ad9 0x17b44e84015802a) (w 0xb2600482c88dfb 0x4a2f7c5ef16e9 0x17b407043ad875a 0xb1e16582c681c3)))) (q (q (q (w 0x16233ac6750025 0x132c26c40598be2 0x136619f8a8c8997 0x52a380c013128d) (w 0x17b4540414b89fe 0xc7e065831e8e0b 0x282020c35d0081 0x57c39640a1868a)) (q (w 0xf8621d83e08e23 0x2bba0c0c3450301 0x17cc27a43458bea 0xc8c009832c89eb) (w 0x1662d080588be7 0x1022fac5eb169d 0x39c193404187de 0xe0948002864f))) (q (q (w 0x14ba1f7c4851965 0x584085452f86e2 0x26cc320410b98d2 0x1c4e1898bd08c83) (w 0x1c5e29c86e70421 0x1782396c16909dd 0x102c35a44318862 0x24fc63784310d6b)) (q (w 0x1aea218c7af1282 0x1b441e785e30a96 0x27940a246bb8ce6 0x32443df82c118ee) (w 0x17c433986bb0742 0xb1c19a46bb8066 0x19ca163c6730a96 0x2f9a163c2c70bc6)))))) (q (q (q (q (q (w 0x13dc61e81450a7a 0x193c1e789ed117a 0x89c116820d190e 0x19d416382130662) (w 0x20a434c87f31166 0x19cc36888b90066 0x325c1038c86858f 0x1aec33982c71922)) (q (w 0xb04113861e858f 0x2a3a339c3370672 0x194a33ac16f0bd6 0x8161b887e5040a) (w 0x8cc08d83f50ced 0x20a44eb80610cce 0xb041038bd7152e 0xb240b4879b190e))) (q (q (w 0x81436888b910f2 0xcc0b787791166 0x324429586f3058e 0x22a42768a0d08f6) (w 0x22cc102887910ca 0x186163816f0ef2 0x13ac33bc40b09b1 0x21e40308a2507d6)) (q (w 0x219445488b3040a 0x186163816f0ef2 0xd84518879f09dd 0x219445480611606) (w 0x24043fa4061858e 0x19dc33a46998426 0x22b461984ef06ba 0x199a1aec5eb10d2)))) (q (q (q (w 0x14f459d8c3d09ee 0x283423d813b0786 0x22b433a84eb1922 0x20ac1ae88b510d2) (w 0xb1c01980610bd6 0x13c4523887a8277 0x1bac34c813b1576 0x21a445688db124a)) (q (w 0x1842f5882b116a 0x1dea09dc2c70066 0x21ec24483d70fca 0x22b455d8b0309e2) (w 0x4ec0fa43c390d2 0x1e7408d81590c62 0xd741e1882b02d2 0xcc03085eb116a))) (q (q (w 0x1842f588bb058e 0x1bcc30f413b8066 0x11ec648852b040e 0xf0c33a84eb141a) (w 0x21a445a835d0276 0xcc03085eb115a 0x163c34f4061858e 0x32ac35a891105fa)) (q (w 0x325c648854903a2 0x178c2f08941127e 0x1841638303026e 0x4ee3d78c6e826f) (w 0x182102c20510f1 0x22ca1aec2c70862 0x1dca102c779040a 0xf0e1e3844106e2))))) (q (q (q (q (w 0x8141e18c910c05 0x1e84296862f0d66 0x289422b849b072a 0xf3c1cf84111866) (w 0x1b4409d83f506ba 0x24fc0b78169026e 0x4de16380611282 0x24fc58183e50e5d)) (q (w 0x4ee27784f11282 0x18609b82c700c2 0x1e6c4448cad0d61 0x17ac44541379182) (w 0x131434442059112 0xdd445a435d8992 0x39c49b804b0bf2 0xfd4201845501d2))) (q (q (w 0xf741b484af0f6e 0x1c6426484c512e6 0xe8c35e862d158a 0x1d5445d811d1792) (w 0x219c3ea88ab0f3a 0x5c40b481370bd6 0x1840198205058e 0x2914188882a8097)) (q (w 0x2040c586d10286 0x3e401b80f7056a 0x2cfc35480c5012e 0x12bc1aa835d07ea) (w 0x189c4b9862107ba 0x2b1426484c508ae 0x1af4349862d0c5e 0x22ec08e8bc90746)))) (q (q (q (w 0x22ac3bd879d0eaa 0x4dc2f588670faa 0x5a40b7804b0cce 0xcc10282c702e2) (w 0x1d4a01bc43b00c2 0x4da025c7550bd6 0xcc03081690bd6 0x19d44604081858e)) (q (w 0xb1c01980370102 0x22bc0018822806f 0x236c31689ed125a 0x29dc4fa40038c62) (w 0x2d0c1b883a30eea 0x206455a88748103 0x7d411980030102 0x9ec3688573148a))) (q (q (w 0x2494316892d023a 0x4fa001cbc90c62 0x21dc3bb84650196 0x18bc35983f50006) (w 0x2c343ba40039792 0xc25783a310ea 0x4745e4862d12e6 0x119464086528007)) (q (w 0x194a040c78b0eae 0x21ac3b584651386 0x5bc03080810006 0x30ca001c2c702d2) (w 0x221c368858d0e06 0xdc03088811096 0x178c01b4081858e 0x39e5068692812f)))))))) (q (q (q (q (q (q (w 0x22dc3cc8861023a 0x2834648819c81ef 0x152c2aa8c7709da 0xb1c01b80970a92) (w 0x103426c40978006 0xf9419f8c3301ee 0x5a404b83eb09d6 0xc49f8081058e)) (q (w 0xc7c6654003806e 0x2063018ded0392 0xcd204bc40f0e51 0x3de4d48a97093e) (w 0x674606812901cd 0x3dc1608525199e 0xb1c3d783a100c2 0x4f2073c037127e))) (q (q (w 0xc9c49f80e71956 0xe84163816900c2 0x1a7443540e7806e 0x115c0618ce113fe) (w 0xf5c4f284ed0526 0x24941078097033e 0x18bc31886b311b6 0x84c0fa82070a5a)) (q (w 0x39c04082c118ee 0x5bc03083a11922 0x157c01b82c702d2 0xf741ae40038006) (w 0x4741d186bd158a 0x1d4c44485f71172 0xc43188a70f36 0x5a403084df0646)))) (q (q (q (w 0xdc2e282c702e2 0x17ac41540038066 0xc46440379052 0xc51786728103) (w 0x2e7c66740338066 0x24fc6c640e7981a 0x27046f680e701ef 0x7d451780610066)) (q (w 0x8aa001c0030102 0x2d2c0014033833e 0x2062d9800280c3 0x268a073ca9d0005) (w 0x30c115819f03da 0x2b642cb85a7052e 0xc16585a117c2 0xb2c0a240f983ea))) (q (q (w 0x156c28a41378006 0xf9c44a851b1122 0x281409b82910496 0xb2c2d0820f0ca2) (w 0x8b40408213033e 0x4f600180e7044e 0x1bd428d8c751169 0x4dc148824b07ce)) (q (w 0x281416585a11176 0x2044b4820f0ca2 0xc56c8227045a 0x4f4011819f0426) (w 0x84c2ef402381ce 0xb2c14c80c3066a 0x2060018ad912d2 0x1684113822d0495))))) (q (q (q (q (w 0x39e54e80030596 0x20601180f90101 0x8c00180e71469 0x24042e5894c81cf) (w 0x225419a82131122 0x28d411982cb01ce 0x2b6444c80f9103a 0x224c04080230006)) (q (w 0x168a011c1f50102 0x8c0308003002a 0x2041f482988103 0x54165821303ea) (w 0x2a7401180610006 0x155c4c940038006 0x2002011cccd1392 0x222a030c76b0192))) (q (q (w 0x10c21c40819092 0x1d8415d882881cf 0x4de4a1815a81f3 0x4f666983a519a9) (w 0x4fe20a82570ae5 0x222a0a1cb6f1525 0x109459f41459896 0x7261f187f6833b)) (q (w 0x4163b981050ebd 0x7b644482a90bdd 0x14d4103c6ed07a1 0xa4616c89d48497) (w 0x26543c2831d1055 0x52e429814a8527 0x11a160c2b7065d 0x11e047808d02be)))) (q (q (q (w 0x9a163c0d91011 0x1702120c2410006 0x1adc51f42cb941e 0x13a41ed8d22863f) (w 0x7e4300432789ca 0xcac0de85d904d6 0x32cc120435d865a 0x136a1cac45708be)) (q (w 0xfc427943a5877e 0xb4469a43c3959a 0xf7666988e0879f 0x20ca1f1c5871479) (w 0x20021f2c76b054e 0xf8c4ed43e79b5a 0x2224095876a87c7 0x4ae009886b1066))) (q (q (w 0x14621f4c7b10ec5 0x2dc20d6c377035a 0x35ac300440f8abe 0x105614f82a515ca) (w 0x14d2069c0d31a0d 0x1452218c3b5077a 0x1b2a21cc1c10372 0x1bfc5f1868304fa)) (q (w 0x9f618581e10c26 0x208a232c5ed1505 0x202a23dc82509ee 0x34ac401449f9852) (w 0x136e0f088f0898b 0x34b2275c6e50a45 0xf542a187270a66 0x79a279c37114ba)))))) (q (q (q (q (q (w 0xdd434545258c96 0x100c1fd8bb5009a 0x1f9c1ea843106fe 0xe8c60f87c309ee) (w 0x1b0452d86eb124a 0x1d2c0c643fb91ea 0x9a2201c7310e82 0xc743ca452b8436)) (q (w 0x32744374557916a 0x140c27e887f1146 0x8e01187248b2f 0x220a2d3c52b0bd1) (w 0xb0c6d745b3956e 0x1d603a814e8587 0x4c2f885ed1bb1 0xc601884528b97))) (q (q (w 0x107c0988abf1971 0x11444b584330182 0x71c018810f0362 0x39414c80830876) (w 0x56a041cc9304a6 0x387c01740c19a9e 0x4c61c584d8821f 0x24220b3c1670785)) (q (w 0x1f3430489910562 0x2c3c6b841b19146 0x94e37a89a6838f 0x23d4307838f122d) (w 0x32443b877702c2 0x203437a825301b2 0x55447a438b8006 0xabc0ad88bd0c1e)))) (q (q (q (w 0x5bc3bb80c90f96 0xc406838b112a 0x42c180438b8466 0x203456787ca8787) (w 0x73419d441f8006 0x4240868397008a 0x1144648550808b 0x8cc1c5841f0eee)) (q (w 0x11605380ad0012 0x4260b58bbb0aa1 0x5ac08483330c19 0x43619985b88213) (w 0xc60582db1445 0x1dda086c10d1776 0x736001880d17f6 0x4340b888950dea))) (q (q (w 0x93405380450212 0x6a44584045815a 0x1fc4317860b0516 0x2032053c003101a) (w 0x42600180ad97f6 0x203406480a702b5 0x1bf2086c0030466 0x85c300424d88be)) (q (w 0x75c108820d0342 0x56408c83011a9e 0x94c2f486570c6a 0x2034451885f0f9a) (w 0x1d443cc86f50006 0x225419b816b02c2 0x1fc40868777131a 0x11412e826f04c2))))) (q (q (q (w 0x1bd458b410d8006 0x29c0ab4253821a 0x22544c687770192 0x974119880d04a6) (w 0x43408a8003008a 0x2c1c1578a72808b 0xe841ff40a78192 0xbfa129c045021b)) (q (w 0x17ac2f44333808a 0x18d445e8253117e 0xe2e2f58a8084a7 0xcca129c25302b1) (w 0x318c129c253022a 0xc5ff880c8667 0xcd410986f51162 0x1fc4199816f112a))) (w 0x7360e6825305ba 0x1bd444a810d0ccd 0x22c045039a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1581239),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(9,1572993),(10,136904298471553),(12,810742502202146832),(16,15975195640698585022471),(17,73148055443625734130294834),(19,14362787926),(22,68915671629080378624761991),(23,118761685926023),(24,972895728287670422),(25,1121499123901980711),(27,1135043458022514746),(29,6752269527285920596103),(32,65289521436104438704316561),(33,1135026965348057115),(34,133053860503666),(35,515043206896254627164032450700),(36,1135009369000632363),(37,1135043455203942416),(41,15384917846937680576523),(42,16308986037),(43,7527046289180872310928),(44,100614307520609),(45,2312442299146564760276648040136722),(48,981884784526180375),(49,11437499272096353927190),(50,9150593986187239162008),(51,16616688715103144019930474951534026758),(52,111833681617250121631350834),(53,47193029763942231168648880212066566154),(58,923333042105458842),(59,66526963761232),(60,76472970819352134455795906),(61,1026919683100868776),(62,1121529913448865973),(64,12766281925970344509532),(65,7969961816579097682073),(67,136902151151792),(68,1288129559455555638),(69,7563957791726800871560),(74,11142671190115408543791),(75,183633073324112),(80,2028471242300489109506482273075206),(82,87971467518092),(83,544965794837250073),(85,1094495120403849351),(86,1089971173972656153),(87,1504321037226606615),(88,133605830647955),(90,2353044272575195376354240345006122),(96,14352854955127034101770),(105,11437373171306787553299),(112,1585335794821455960),(115,12766281925972357775452),(118,123314123386405014953541657),(119,9335142475223610605741),(121,75264561468022127991382182),(123,1139513522142937256),(124,9150422813657874776121),(125,247615514018863101733507317766),(127,86446498006573949735362614),(128,123314123386405015691821122),(130,55011733179155577137651736),(131,166037463367727),(132,1089977221286608921),(133,1026926829389455513),(135,76171477315281166639186055),(136,2312442300355490579888528234397719),(137,2312442301262406305528384630046738),(149,931005870987166365753912754266),(151,1139540460647653546),(152,118761685926097),(155,30239925518358),(157,139103322202272),(158,981870484700749866),(159,1094498968694907027),(161,616564265674340709086543667369),(162,138553095848011),(165,20106703297252134850209573165670432802),(170,136904298209394),(179,8412728725738234290321),(182,1026944423118971025),(185,157244794028188),(186,116010826260627),(191,13355960682153648021546),(192,2332724718724998253256490438705158),(193,873796743799586950),(194,124804368777350),(197,14905419600110310195234),(198,1026944423119003801),(199,1089970077145382957),(201,7302553858654304744000000899833896),(206,282280555386464868729455443986),(210,13208413748962376736809),(214,13208332681419566800903),(215,10847144912192706764806),(216,8296104729562785754580132531863577),(217,1585337444088897613),(221,891425031574011810672575963208),(225,9187577545778121031874),(226,8929061901821495361670),(227,3568293472953451970434335979400704360628559878),(228,9150449853955188408377),(231,9150409303963135377505),(232,139104127508690),(236,1121502422302162998),(239,26391433527318),(243,10994736881380184383498),(244,8929206034601757261958),(245,11544125578),(246,792356586586802898517442912311),(250,46),(253,517250467903347457704092858406200857395266),(254,8929206035155674357960),(255,12618090917005437362198),(256,8929174500610688868502),(257,68725986951197),(258,1135043460169998426),(259,24361173066),(272,247603725700719154157431570448),(274,1116958686003912803),(276,1026919683100909713),(277,1121499123901980838),(279,1666470958066188338),(288,14362820694),(289,11289668611578937106450),(290,11289920813158069854226),(291,2312442300355490579888528234397714),(293,486447590205423690),(294,12987070844371909402653),(296,102816619380883),(300,837769598330101906),(301,1089973376620331187),(302,1089971177462849682),(303,1089973376486105234),(308,1072094763337013074250898464802),(309,14020966716625669070901),(314,9039994573341920067698),(318,316950432936816305724792897583),(326,74961665921321318558793817),(327,1572886),(328,12953395353),(329,1135009371148263485),(330,1540347077950373975),(350,139100771729579),(351,2028399433919380983149711151349784),(352,11806492703663765921817),(353,55315034689386229911437448),(355,100062403944471),(356,120410953146515),(357,75264192587205291147804856),(367,117269494288329120636485649),(368,1121522214183026840),(369,12349341825),(371,136904567431383),(375,14698561675),(376,7505387856700126030729720984199195),(385,1139547059864952986),(399,1932100870897066006),(400,2515266397298923014271456770277404),(403,1010265462251925879490217705538),(414,106115221364881),(415,14497276099),(418,4612231007314788229180),(419,120410282090635),(423,96722330575308749361905720),(426,14794739153262386675778),(427,15637995654),(428,968374537145180294),(430,64475265903538122851603215420137898018),(437,4722929496052166516823),(438,555396320233986056471815510634630354583562),(441,576520133112717354),(445,13423403142),(450,37480722136060135406370850),(453,563016480385073181),(454,118211594076294),(455,120410953179283),(456,106115221397657),(457,1116998272919207993),(458,73450324053236762993762393),(460,3408064),(462,35063092001903540909523014),(463,16309248213),(464,139104462839981),(466,2211030263823540322784191168659484),(468,1558304301049856011),(469,12175328519691929477130),(470,136904298946689),(471,94909605901635366624837679),(472,13691871370),(480,14027415690),(481,8412584595154512593049),(483,1540297598853333017),(486,152227352245898735853438927594917568786319055415146388936003821640),(487,1121530462734835865),(494,119859250954267),(496,103371201177185291808202822),(497,76473745663674070930456748),(498,8043645190834743615543),(499,981886985562406939),(500,1288135056745488448),(502,12550594707),(503,9187573043827760636039),(507,123615100178949695544049670),(509,2596433187819015606109535933579298),(511,12550815916),(512,1139547611298726097),(513,1013396237485015056),(514,12470404365078758055954),(515,1288162546549669975),(516,846853145309220565352855535686),(519,1135044009792184435),(522,64473683330876377718920003313610309666),(524,15680196387296646717487),(525,981902380739747986),(526,1089988771796639890),(528,75264044999736955525202114),(533,4237315833064303522959802078134545244209348674),(536,1630361895557537869),(538,626471715514104891236127621280),(540,1612345298024603689),(543,1504251209648308247),(548,15637946552),(549,4722884429266077171738),(550,9150269686871960772624),(551,118761685803158),(562,563013732344275036),(565,9150593984536695742522),(569,23689642006),(572,8412692696941886718105),(573,102262299713594),(577,3506368),(581,9187505488733100589209),(582,2351296),(583,1585333595798208585),(585,73146874852003912710742054),(586,1089994813539852402),(587,130872972157224903070056495),(588,1117015867454570648),(590,819754099772031030),(591,100063276458038),(593,972895730301067417),(596,12765849529274531012690),(597,1089977224776786034),(598,7121285480150742540412),(604,125906296438807),(609,1026926829926441120),(610,67706560945655460802215962),(613,4612167953619255377949),(620,118761685926088),(621,91277847448039477437923375),(625,32947139636544433371283490),(629,1837534625711849512),(633,4722848424660461609007),(634,1042418959786412277015595376678),(636,14698561616),(648,12550840498),(656,1621353597059530792),(657,1621361843598065704),(658,14905446625006609326090),(660,136902151053472),(661,1072094763337013074250831249425),(662,1288147153655660696),(663,56630687973431),(664,4722884453457749278807),(673,576517380843626538),(674,51509613241051774149857492653679403030),(675,1639378441399271468),(679,1089976670725079090),(680,8929093428119875035250),(683,1134992874849968189),(685,123153020641376),(691,1103514964244193426),(694,1139547611231699154),(703,14020088512500382261301),(704,9298140903428007329856),(705,37480722140563735033741346),(706,921139219441970303187357696050),(710,1139544311555875029),(713,9187505493130475708561),(714,9335079434175682986165),(715,1666464917665529957),(716,8412728714190879137937),(717,427413596380040555867525794764878065762329),(718,1135041812513841332),(719,9298276039463032750258),(721,1237120),(723,38689315873756188189671441),(729,981853445089140795),(730,6789226048229694988314),(737,1121523865061097589),(739,136905439584425),(740,68726658129949),(741,8657911905),(742,1117015865373499435),(744,539769060099315557196938428422),(745,2028404386284037923462673126735878),(749,4722929486155488092219),(750,136903694753961),(754,1139547061006000307),(756,3539072),(759,1441220604597854264),(761,175926223011888),(762,563016481593196636),(764,14351864145614343323654),(765,11585037196439035723823),(766,14499438098204019736582),(767,14647012050793696149510),(768,14315123789751604543522),(769,963869287847886934),(770,14942159955973048975366),(771,15089733908562725388294),(772,15089887040847405711394),(773,3449143),(775,3514655),(776,3547451),(777,3383424),(778,14499591230488700059682),(779,14647165183078376472610),(781,3514641),(783,9298276004824792498305),(785,1825580289944514897476308764278790),(786,3350811),(788,3514653),(789,3383583),(793,1048602),(794,3547423),(795,14794739135668052885538),(796,14499591248083033849922),(797,3186983),(798,3186987),(799,4243215057748501389392),(800,74960522101592658541912216),(801,3357559653233391280150),(803,3350823),(804,3318099),(806,4722659249833994739754),(809,48384350666777),(811,3547439),(813,15090724729621026455581),(815,3186995),(818,3350835),(819,1135040162104877170),(820,31131906138138427236147242),(823,3547447),(824,9298276039460415529129),(828,9298276025712023183453),(829,183633543102538),(830,265738769448386589),(831,2515266397298923009767857142906908),(832,9150593965844059193473),(835,3547457),(836,14942313105852063088706),(838,463901001343385625),(839,1089951383434608754),(840,963870382660976690),(842,15052993570294320398402),(845,4722803380417381089350),(848,118761685254224),(849,3514703),(851,3187027),(853,80273610948714),(855,3383639),(857,3449175),(858,68917073739273562312245442),(859,3514711),(860,12987084355170791555159),(862,58830046847002),(863,7969961796231957798986),(864,3514715),(865,4401797920247394928487996469682316),(867,2515266406971510306941989988876316),(869,11806479192865622130736),(871,3514721),(872,227),(874,1117015867520983130),(875,7896026202246511738904),(876,3481959),(880,136355885244595),(883,2973999),(884,5801016763972117429209115585167389),(885,3481963),(887,1121499123834757255),(890,133049564938337),(892,9335079445721696051394),(893,52174511276858908223245567086349860904),(894,1585335794821431325),(895,4722848401019082522671),(896,9150449852302700060736),(897,9335079445721696100546),(898,68725987016733),(900,1121529913046393045),(902,68725987041360),(904,537328848756432790100636803217),(905,114852675792886373519155245),(907,3984978645766476480550),(910,563016481593065532),(911,96723215973969597569703984),(912,70375254491216),(913,16979959925),(914,3408000),(915,3440768),(917,601707171482019217629267410998),(918,123709555220637),(923,1135026959979126877),(941,203417369329699),(959,68723839295536),(964,4722848400468722704410),(976,1139538263033782445),(978,819735405792378934),(983,2072781),(984,19193847833),(985,11806492703664504242205),(987,14315123807345938333762),(989,247724370938871833),(991,1008905284121591904),(993,576519582350270546),(995,123708011552925),(997,30790016974873),(999,1089988771796639931),(1001,136904298946776),(1003,1135006073687965820),(1005,14698102859),(1006,193522167455817),(1007,1094477526137757864),(1008,1116992773347090489),(1011,1558304301117038618),(1012,16980533429),(1014,11806461178466844139537),(1065,2454431560583041301546289728946210),(1066,8929233021562958790748),(1121,1094495120471548102),(1124,12953428128),(1125,2941231),(1126,1089973926577488042),(1127,70373106745392),(1128,157236270161942),(1129,10552654622728702066710),(1130,3449209),(1131,1008908577555570715),(1132,16979959979),(1133,3481903),(1134,3383599),(1135,9150548933144977547322),(1137,183624952004625),(1138,576527280542253112),(1139,8590417949),(1140,70375254458448),(1141,4722884455657577693222),(1142,576527279736946744),(1143,1026940026280878283),(1144,11142297321521979711530),(1145,819734300173066256),(1146,3506304),(1147,8590680123),(1149,7969961829223347151000),(1150,20106885878558996460207921833785753618),(1151,19193880635),(1153,8965991420966902775942),(1154,282280554095039643588122443794),(1155,11437526296992653131814),(1156,70373106745400),(1159,19193585689),(1161,139104596877450),(1162,37782510824073876493189162),(1164,8412728727937257570458),(1165,1121523864993988761),(1166,9334921798841869369497),(1167,1139477232084328504),(1168,123323642009937538569273382),(1170,3481935),(1174,3416379),(1180,8929174493463661822102),(1181,11437665903633299292207),(1182,139101174341792),(1183,2072805),(1184,1794243),(1188,12765664862997775466522),(1189,2547999),(1193,9335079441322777051330),(1195,9150593984536427307062),(1196,3416445),(1197,1121530462063755417),(1199,9150593972441799458873),(1202,16309330098),(1206,14430003350),(1207,1026937277300359313),(1208,1139547611231699122),(1209,3416411),(1210,2515308499047396165929477815418908),(1211,15090724729621026455562),(1212,9335174021313803600056),(1213,1747464832456163372),(1217,30790016876569),(1218,138555109933185),(1220,1117015865105063990),(1223,15089733922307694616582),(1224,123617277192009961460531234),(1227,68723839205405),(1228,1089991520709935308),(1230,1008926173768187931),(1231,136354475286630),(1232,15369650290),(1233,26391433494550),(1234,102265051201563),(1235,1048598),(1236,8929061902373466046632),(1237,16711983288),(1238,1139544310549012634),(1239,1135030266030686301),(1241,1116994424628682904),(1242,576496490189807633),(1243,3449203),(1244,981884780365078567),(1245,12550750259),(1246,102816753819802),(1247,4036603678768488501333539082732380446903304226),(1250,2170465435547780508135207559380998),(1251,113643749955256794804297784),(1252,3416435),(1253,1360145915297783846),(1254,576519582752784426),(1255,13651153631026661179442),(1259,136351925076011),(1260,120409074057373),(1263,7121163857119864053848),(1264,2072693),(1265,1117027414004408500),(1266,16980025523),(1269,13355929156955450859567),(1270,3416427),(1271,1139547610560274605),(1273,1026944423119028377),(1275,2072685),(1276,14698438810),(1278,16980582613),(1280,129755257995328),(1281,1094495120404078731),(1282,3449191),(1283,7084252354570109820987),(1284,118211594215559),(1285,118211594494102),(1286,8412728726839155589314),(1291,105560834596928),(1294,233649442512938),(1295,63475689917244338323857497),(1296,100617260548230),(1298,1026944424327389378),(1299,9298280542513307254996),(1301,9150598488137598763160),(1302,136905573728361),(1305,1558314197728321565),(1307,133603213631642),(1308,1094495120471548054),(1309,70375254458385),(1313,157236001456153),(1317,563016481593032760),(1318,70375254491224),(1320,563003285842837578),(1321,120410617774274),(1322,30790016974870),(1324,1585320401054597185),(1325,3473536),(1326,2744448),(1327,8412728726838417309849),(1330,1338782651207984607975840436797446),(1332,1099011914909311159),(1333,38687876996188294187540502),(1334,8590540870),(1335,8590147606),(1340,779209057533894801),(1342,4722848401019082498074),(1343,576517383058546710),(1352,12953395360),(1354,136904298914000),(1356,1540287703315832914),(1357,157236001693722),(1361,9298167937122211668057),(1362,70375925571664),(1365,1396163716999209010),(1370,11585037213481465954351),(1371,68725584175163),(1373,1026944424528593056),(1374,9298276039463033012434),(1376,68725987049560),(1377,68725987041368),(1379,1441220608355999797),(1380,1121530461929537689),(1381,15100780689),(1384,123616539322239865447612450),(1385,70373106712624),(1386,32989308600346),(1387,1089991520709935306),(1388,16980582593),(1389,16980582643),(1390,139101979762866),(1392,14020088512500852293692),(1393,12953452601),(1394,117269494144196338226946082),(1397,183625354706951),(1398,14942272563556993163270),(1401,1639378441399312428),(1403,4612231017210392829981),(1405,8590680093),(1407,139102919499930),(1409,1026944424327266464),(1413,117657945169943),(1414,66526292623385),(1415,11806492703664504217625),(1416,19193847863),(1417,122105197422654854925770786),(1420,8929061901822569136274),(1421,106114214731921),(1422,19193618461),(1423,819734303528853558),(1424,562985691509047338),(1425,9187527987488173162550),(1430,940909693458729988909940834361),(1431,1558314196654506013),(1432,12765984654306117902394),(1434,12550619187),(1436,7822230223157244133516),(1437,133605361377482),(1438,901329760961706433388141428779),(1440,118761684885527),(1441,183625354764362),(1442,13355960682703672369243),(1443,59485386955573298366970991795922845730),(1446,183624683593798),(1449,1414163272303001629),(1450,15906463915),(1451,12953297041),(1452,13208337187768711651403),(1455,122407429021691294629068866),(1456,16617317549041412775322158930233458722),(1457,1378133375638200343),(1458,120409073991837),(1459,916177787583101432530488442964),(1460,2343067),(1461,626472924476817990714052501698),(1462,1630361895557636173),(1463,9187505488733838868674),(1465,1121523865061171353),(1467,1441220604597854256),(1470,16980582581),(1472,3547162),(1474,183625354764368),(1475,576524531696156754),(1480,7121285473553404272764),(1481,130306826453197),(1484,1288079527045980215),(1485,9150634522432981614804),(1486,50583642456090),(1488,1089990971155439762),(1489,12618090910408166268950),(1491,517963990832963606),(1494,1139547609419415733),(1495,133605831155925),(1496,981904030141407378),(1498,1630361895557619754),(1499,133603213615274),(1500,106115020095641),(1501,106114483224721),(1502,842261101785850003),(1504,16979992749),(1505,1121529913046163637),(1506,8929066404873380454572),(1508,19193880605),(1510,1103514961828012178),(1514,1094498968963571890),(1515,1094498968963571893),(1517,73450582456316567458594962),(1518,2089335797133173826439968242941962),(1520,15369437304),(1522,11437499272096421175334),(1524,29922832695026112912244742),(1525,12953518253),(1527,6369444173129812637842476311650351),(1529,1008906378531954727),(1530,21270183481367067735327128900281384994),(1532,25841342136342),(1533,8590385177),(1534,70371898638374),(1535,576517380843634735),(1536,1121529912375025817),(1538,819738700971434038),(1540,1504258906900848657),(1541,1089970077414260850),(1543,864790096045736000),(1547,102816753819818),(1550,1504261105521393734),(1551,183625623232592),(1555,16980541617),(1557,869297544567799968),(1559,7969961829223346929810),(1560,53332488683585),(1561,1026944424595849410),(1563,626472924550667999259517182118),(1564,120410617634973),(1566,13355929156955920621615),(1567,436884901674221593),(1569,9150404799260976144438),(1571,1031447472318914647),(1576,1612345848116207654),(1578,8929233021562488823895),(1583,1121502422503882858),(1586,869294795721678902),(1587,837769596718465051),(1588,106115020071065),(1589,136902150955161),(1590,1441205211435073592),(1591,14698561740),(1593,136902151151776),(1594,13208386729564038815782),(1599,138546787311687),(1609,968375087236792473),(1611,2072749),(1615,1062977070509433008),(1616,123708011643025),(1618,76171477310752275358351477),(1623,9150404784419448447030),(1624,1099011914909573335),(1625,1094495120471548039),(1626,15089733908563463725062),(1627,123615100178949695544115210),(1628,120410080764061),(1635,1612345298024849446),(1636,9298280542513306992820),(1637,810742502202212376),(1638,576524531696025650),(1639,98967590600810),(1641,119857236893723),(1645,837769589873303595),(1649,1008926170479853643),(1653,117659959230487),(1654,684577383084515351),(1655,1504302337207435318),(1657,98967590600806),(1659,1630433370859986986),(1661,1116992771199459367),(1662,133605361377434),(1663,1094495120404390089),(1664,1396163716999208998),(1665,1288061932712206361),(1666,1139544311555645621),(1668,7932973744041330139274),(1673,16711983320),(1679,122408351372412926619615298),(1680,11806461196059701379097),(1681,123315045737123898500644930),(1682,123617129618052973334986786),(1683,1693423836756484184),(1684,1914089222441812010),(1687,12470512453119216607250),(1688,14351864159359312551942),(1689,108816532174561988472799270),(1697,70375254491153),(1698,9335079445720152146073),(1699,123708011577501),(1700,123708011643037),(1701,170977212579878),(1703,14351864157160289263626),(1704,32989308665882),(1706,66524816007216),(1708,53330676514872),(1709,1121521666641903776),(1712,16980320469),(1713,4722803382617142648891),(1714,139101174407344),(1716,19193585671),(1718,68916815340722098231640220),(1719,1139536064279019714),(1721,110025605586145804856688682),(1724,950361788171845811),(1725,576514084724989977),(1726,4722659249833927589905),(1727,9150404794861318774800),(1730,12765709907790813421594),(1735,123314123386407213708361757),(1737,70374851567638),(1741,11142108172536653406235),(1742,981902378725490711),(1747,20771215915288153484462613428554760226),(1748,1103507265045233832),(1749,9297978721614217019446),(1752,1139536062064197800),(1753,1121514517064655001),(1754,136903627448473),(1755,118477903405421912725274630),(1756,20267261987),(1757,65288783476248604570755222),(1758,13208337187767973240879),(1760,74960116241692341310070841),(1762,70375254458441),(1765,11437823592292419944470),(1769,108203104088588605979025455),(1772,106111194562666),(1773,9334921798841265389721),(1778,12953264273),(1782,981883686357368922),(1787,1139547609419407541),(1797,136903694672041),(1806,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac10881a10b05 0x236c264830d0622 0x18c435e813d13da 0x47c0f088ff0c5a) (w 0xc40687cd0f32 0x9d42f0410d910e 0x43208fc1690f8e 0x2254333811f092a)) (q (w 0x1fc445b88270dea 0x23dc413410d808a 0x4360868045110e 0x42208fc4ab0675) (w 0x154408f41098dea 0x1e640b088c918d2 0x1ddc47a860f163a 0x11441386f50212))) (q (q (w 0x47e0b789f28213 0x178209ec8a510c2 0x73643088a5086a 0x1ddc0e6866717f5) (w 0x4340848895027a 0x21da0e6c003101a 0x22f41fa86b5078e 0x22fc0aa87af18de)) (q (w 0x24b435983af0bd2 0x2c74316862f0c6a 0x1ddc0e681690f32 0x22940848895027a) (w 0x11441387f110c2 0xf640a54045821a 0x9b40fb842d070e 0x2b4c47288ed11d2)))) (q (q (q (w 0x217c3e6890910aa 0x20fc15d84df0026 0x114084c77708e2 0x2c4c1608608821b) (w 0x1f34215826b0a82 0x4c3f888a310be 0x63a09ec045107e 0x17045d686090a4e)) (q (w 0x1f3414e82b70562 0x1b40a8414b9146 0x32e41ad80bf0762 0x1e6409a8d6f071e) (w 0x2c4c4fe8261062e 0x22fc0a5890915a6 0x3b434488b7027a 0x11bc4ac868307b2))) (q (q (w 0x184c390845708d2 0x217c3e68a4d0e4a 0x1fc443088a51146 0x11441f87770026) (w 0x30c20a8c10d117a 0x1ddc0a8887708c2 0x22fa0a8c045107e 0x2c4c09e832f0296)) (q (w 0x217c3e680ed0d12 0x20fc00987f11146 0x11a422b88bd008a 0xef429c413d88de) (w 0x22dc0f0813d076a 0x1bac4ac8683161e 0x296c39286130e42 0x1fc40a88827149a))))) (q (q (q (q (w 0x11441f87770026 0x4c350413d821a 0x31542708877008a 0x4f609e84df08ae) (w 0x203414e819f01e5 0x20fc61f832f0926 0x11400985e90d0e 0xc9437d40f38fe2)) (q (w 0x54664b8c0a8297 0x52c2f788bf1bee 0x20fc451880d1c16 0x85410c88b10a86) (w 0xba430888bd01e6 0x17a434388b703c2 0x114009883f0fe2 0x17bc3d788be81e7))) (q (q (w 0xa9c0a5418f907e 0x228c10a8219031e 0x17a43088687107e 0x22dc0f080450026) (w 0x35bc45f414b8fe2 0x2dbc240814b16ee 0x20fc43088a508ee 0x11400985e90d0e)) (q (w 0x22fc61b85e0831f 0x2ddc406829d033e 0x20fc61f832f0926 0x11400985e90d0e) (w 0x26620e6c2e90fe2 0x166c2f742539ac2 0x52c12988bf0616 0x63c0e682150432)))) (q (q (q (w 0x22f445181e101e6 0x184434388b7107e 0x1fc402280130bd2 0x217c0d8832681e7) (w 0x1b3c41f80131146 0x86410a801311ea 0x52e022883f0fe2 0x2a6443b81430159)) (q (w 0x15740e8854907ea 0x2df464b8c0b0a4e 0x84c458814b117e 0x1adc45e8861114a) (w 0x4c47483d711ea 0x41c11540ad808a 0x30fc197880d053a 0x4f40798827015a))) (q (q (w 0x43445e8777107e 0x4c2f486570d0e 0xdca056c7f1008a 0xc8413282850412) (w 0x30fc48482150432 0x14f445b85e90cde 0x228c3e682e90bc6 0xa9c25f88bf0982)) (q (w 0x114009883f0fe2 0x1a240768dc481e7 0x8641828b130c12 0xa9c61f8909042a) (w 0x12ec25e80f3104e 0x1fc4451885f0f9a 0x3ce0228013107e 0x18240d482650509)))))) (q (q (q (q (q (w 0x85410c86951162 0x11a4237860b07b2 0x1c9c3908c3f1212 0x228c42f87cd149a) (w 0x20fc3bb87f1054e 0x1ddc07980450026 0x3b2079c0ad110e 0x1572083c0e11322)) (q (w 0x1002086c54b13de 0x25bc474859108ae 0x41c45f810d07ae 0x31b460582130432) (w 0xa7416282cf065e 0x2294451885f0f9a 0x1b3c41f87f110c2 0x4c309868311ea))) (q (q (w 0x8246284107808a 0x1b7c1b988770a46 0x1ebc31c853d0286 0x12ec1ed88b10aba) (w 0x164452688e912de 0x382c2de8457116e 0x2294451885f0a4e 0x6cc3938a0510c2)) (q (w 0x22f400988f50d9e 0x20fc3f882190426 0x27ac190410d808a 0x115c52688b70982) (w 0x5441308df70b06 0x1bac45187cd021a 0x42445e810714b6 0x4c47a86cf0366)))) (q (q (q (w 0x2b444380f3101a 0x86410a88bf0eee 0x436022883f0fe2 0x293447484bb16bd) (w 0xac4589860901da 0x85410c810d0656 0x1a0c451885f0f9a 0x23d436781b30c26)) (q (w 0x221c41f87770fe2 0x4360228013015a 0x7cc41380330415 0x11441f87f1060e) (w 0x12ec1ed86948067 0x6cc0768a4d11d2 0x233a09ec8f50d9e 0x20fc3f882150066))) (q (q (w 0x1140098a5b11b6 0x31b44c8810c8067 0x1f3430482b1065e 0x228c09e86130d06) (w 0x6cc083803310be 0x221c00988f50d9e 0x3cc4068109117a 0x11441f8777015a)) (q (w 0x86415b8ad28067 0x4c3f88033015b 0xce022883f0eee 0x23d407a861b0109) (w 0xf7c10d8a3b136a 0x11441f80130fe2 0xce3bb80330ea2 0x2b9415883171211))))) (q (q (q (q (w 0x59c3cc81190bf2 0x56406280c710ee 0x22944d387b104d2 0x14ac3a8863510c2) (w 0x17a43e6885f1146 0x1ddc01988950026 0xce3f88045107e 0x229410d816d0ea1)) (q (w 0x11441f87f110c2 0x217c3e682690066 0x17a441f87f11146 0x12ba042c0450026) (w 0x1b040918a6f013a 0x2f45cd40f391ea 0x302c01d82cd03aa 0xa404982c300e2))) (q (q (w 0xcc0af80850072 0xee0af86c28053 0x40c34780290121 0x534019815f0172) (w 0x21dc203803b00da 0x229438884790916 0x84c4d380c310c2 0x1f342f4885f04d2)) (q (w 0x1fc40ac81151146 0xf5c019815f0c1e 0x4c47a889511d2 0xa6022883f010a) (w 0xac03880411815 0x22c048809306ce 0x57c43088a50072 0x302c2a683ca8073)))) (q (q (q (w 0x17401f803d06ce 0x1a3c036808f0126 0x2e405e80bb0072 0x23a41eb8029029a) (w 0x84c44a8861114a 0x1f342f4885f04d2 0x1fc40ac81151146 0x23d4307883f010a)) (q (w 0xcc0af80450026 0xd9c03a8c0a8053 0x1b4049803f007a 0x2ec4b780390d1e) (w 0x218445280b9017a 0xa422b814d02be 0x9a4109803302be 0x228c3e685e910be))) (q (q (w 0x20fc3f88159022a 0x11400988f50c1e 0x2dc18b806a8053 0x1a546c78b130c32) (w 0xf6465a86050bf2 0xf541e8837f003e 0x1f6c08c8099042a 0xa43cc811d110e)) (q (w 0x269c1348159022a 0x17a4314860f0d46 0x228c42f87cd11ea 0x20fc44a80130fe2) (w 0xa603f8085008a 0x228c42f87cd0b4d 0x11441f80130fe2 0x178a014c0290ea2))))))) (q (q (q (q (q (q (w 0xb4414b403396aa 0xee068815c8073 0x242201ec3f701d9 0xc8c0098a6f14d6) (w 0x4c2d28908807f 0xe6c17840418646 0x45425a83f5096e 0x1dc43b38702808b)) (q (w 0x1d5c0b3873080bb 0x1dc40f084cb1afa 0x1de42f587750ece 0x1d5a035c30b08fa) (w 0x175a036c1690b92 0xafc429830b084e 0x10e42b2823d0472 0x28144db85a90e26))) (q (q (w 0x1c9c5c3870f0e36 0x17ac52585770c26 0xa427b87af0ef6 0xecc3b787650eb2) (w 0x7d2038c7790ee6 0xaa418586fb03c2 0x1d5a03ac5eb0e26 0x1dc426b8abb02d2)) (q (w 0x35243ab40858ece 0x1de42f585d7062a 0x21415188528117 0x1d8c001808b0ebe) (w 0x1c4c14e81c100ea 0x1d943ac88e50b52 0x1c42af83b30ede 0x115c3b88767141a)))) (q (q (q (w 0x1c6c38785e90c22 0x1dd43b085eb0c26 0x1d623e87790ee6 0x1b43b1806b03e9) (w 0x15d4658876b1576 0x1c4368877b00ea 0x1d9c50687750ec2 0x1ebc22b847d0ee2)) (q (w 0x1ae3b88767141a 0x3872038c6710fbd 0x13dc5c383f50b46 0x239414e80710052) (w 0x1dec2f587750ee6 0xe4c47240718ef2 0x1de43bd85eb00e2 0x84c5ff875c80e3))) (q (q (w 0xa7419a80030ebe 0x1dcc22b807111ca 0x1743bd85eb00d6 0xe4a038c47d0ef2) (w 0x1d7455d810500da 0x32c42b7876b0466 0x15d42bb802914d2 0x1743bd85eb00e2)) (q (w 0x1de43ba86d100d6 0x1763b3877108fa 0x85c0f180c10c01 0x1d943ac8bff0a86) (w 0x1cc4001875f0ede 0x17a431a875d1942 0x1dcc3ba877b0bd6 0x1d7c3bc82a3055a))))) (q (q (q (q (w 0xffa035c29d0006 0x6a414282330c82 0x17a4337806b0eba 0x1de42f580030ebe) (w 0x1cc2035c77b0ee6 0xfc4196806d8436 0x169a038c05d09da 0x1cc43b787650eb2)) (q (w 0x1c418e875702ce 0x1dc43ae86130d06 0x17ac03587630ece 0x17ba035c77b0ef2) (w 0x1d5a038c7630726 0x1c43968075963a 0x1742f486870c6a 0x1d843bc877b0bd6))) (q (q (w 0x1034098407180d6 0xa4042c4ed1866 0x13dc27185d48117 0x2e1c263871b0566) (w 0x233c484821d043e 0x1dac2bb86130e3a 0x102c014873107ea 0x30cc04283f10262)) (q (w 0xc3b1830b09da 0x17ac035876100e2 0x1d9c3b887590ef2 0x1ae3b9877b00ba) (w 0x1dc454a83eb0841 0x1ae035805d0ece 0x212038ca5d1839 0x21602e87670ee2)))) (q (q (q (w 0x1d9c3b8805d1865 0xe8c4fb824a811f 0xa43b5877509ee 0x13b43b983d7010a) (w 0x13e2035c05d00d6 0x13b41eb806b0816 0x242202ec05d011e 0x17ba035c0130726)) (q (w 0x56a047c30b165a 0x12f43db4091815e 0x7845fa40938976 0x2de5ea8028815f) (w 0x1dec2f88ad90ef1 0x2f63b680b98bda 0x2faa060c16f1279 0x30407acad91366))) (q (q (w 0x2e0438a40c18006 0x13142f8845f0b5a 0x8cc46c82fc8207 0xa7406080270206) (w 0x236418040c18006 0x30639180c1022a 0x18bc3058cfb1a01 0x30440780d902b6)) (q (w 0x7d4013829d05ba 0xc07a8beb0006 0x3d616a82788183 0x2b640138c431809) (w 0x182c6e541038006 0x56c5fc862f03ae 0x8cc1ff41058352 0x22cc3b982af0f96)))))) (q (q (q (q (q (w 0x2b640608103020a 0x40e0018ceb03ea 0x416144831f0cd9 0x3dc1ff82fb025d) (w 0x41e19a822d0aaa 0x42608180c1123a 0xbfc086c22d1b61 0x40c48e83350212)) (q (w 0x1732060c93f0182 0x1514053410395b2 0x356a084c11b055e 0x224c450885d002a) (w 0x182c084412f8b96 0x1e5c68180c90c5e 0x4c001880b02d2 0x172c449885b113e))) (q (q (w 0x22bc0d481048213 0x2aec22b8027019a 0x202c157810909de 0x228442e80130006) (w 0x1dd2082c5cb1126 0x4bc4eb8105023e 0x228442e8013104a 0x1dd2082c5cb1126)) (q (w 0x8cc08a816f014e 0xbf41808dd91576 0xc40585c50182 0x172c44988a110ba) (w 0x317c19b40a78026 0x22e400a88c90213 0x41405388bb0bd6 0x172c44981d70026)))) (q (q (q (w 0x20742f68048814f 0x29c0f080130206 0xa240d488228207 0x307c352866f020b) (w 0x12243b082af019a 0x13bc2788b0307ae 0x4c0018abb004e 0x205c410813b1036)) (q (w 0x4c0018cdb13ae 0x4c56c80a703c2 0x72c5e080f6823f 0xcdc19c88cd049e) (w 0x4c001811f05fa 0x17ac432411f83ae 0x65430f412f90d2 0x4bc55d813b8336))) (q (q (w 0x47c009847d1192 0x52e61580128287 0x5461eb863f1169 0x5442f5863f1165) (w 0x2ebc5298029040a 0x2c0c51583d7085e 0x187c16c86d109e2 0x115c09788c90276)) (q (w 0x5460098003004e 0xa240aec4190cd5 0x33467981a909ee 0x5544648ccb093a) (w 0xb6c24880130006 0x52c053829d02a2 0x4c0018143004e 0x4c19b81d7023e))))) (q (q (q (q (w 0x8dc4e2414389de 0x6840d3814b847e 0x1b6a0a8c289050e 0xd40d683770042) (w 0x8fc65089c50e7a 0xa2c14e82a10556 0x4c066815d0512 0x6a40f08815103e)) (q (w 0x1d8416e82e28043 0xdc0aa80130042 0x9a010c1e11046 0x55423d80211576) (w 0x336c40b8821006e 0x4c001811f0286 0x1f5a010c0a703c2 0x31cc01ac7bf0bda))) (q (q (w 0x4c4648ad90a52 0x305c0e580f6806f 0xdc4c283370672 0x8408180131192) (w 0x182c082402183ae 0x275c157815b0c5e 0x40c0b780150ec2 0x8405381e10026)) (q (w 0x3364dd87ca806f 0x167a082c03703ae 0x1b4467d828b0466 0x182c0eb8003176e) (w 0x4c01b815b0c5e 0x22cc27b8d32823f 0xa4009800319f6 0x56c3178a05023e)))) (q (q (q (w 0xa8430486e5055e 0x41415580a703b6 0x43419a411f82f2 0x75c454811f05fa) (w 0xdc14e8beb055e 0x22d2086c1050026 0x6a408fc8910bda 0xcd410989a30287)) (q (w 0xa740868ad9002a 0x4160098021020a 0x5443385ed1099 0xf52086c01315b2) (w 0x24940aec3410686 0xabc066418f8c62 0x22ac2f6888c819b 0x229c56c8015035b))) (q (q (w 0x75c0098105019a 0xa22066c0370042 0x416009800317e6 0x115c2b98295004d) (w 0x149c2ee82331236 0x22445f980350516 0x75c0018bb70da2 0x5456c86b30c16)) (q (w 0x4c16e8beb0042 0x1b7c13186148363 0x10e4699828b0397 0xa4448855b17e6) (w 0xc3b681050362 0x182c05381db02f2 0x540d685a1140a 0x4160098ad90042)))))))) (q (q (q (q (q (q (q (w 0xa2c0e081cb1a65 0x22d40d48dd309ee 0x76c0bc802902a2 0x540d685a1014e) (w 0x5460098ad90042 0x149c604891b004d 0x5445db88b5006a 0x17b405c82dd17d6)) (q (w 0xc56c8015020a 0x182c009802103ae 0x17ac3bc40b9940a 0x4c4c2816f0ef6) (w 0x6c60b7805c820b 0xa74083cbeb020d 0xbf4180823314aa 0x63c06680b9020a))) (q (q (w 0x56c3178631124a 0x4c01b802103ae 0x5bc2f887468173 0xcd4118844d0ea6) (w 0x18bc3058287053a 0x2b64119811502ae 0x33600982fd0602 0x54411885ed0e8d)) (q (w 0x4340098bc3066a 0x436502860b0042 0x185c32e82231345 0x1b440868035036a) (w 0x50c144828b04c6 0x5e4009832317d6 0x6b44c280a703b6 0x8401b80b9019a)))) (q (q (q (w 0xa1a086c60b03ae 0x182c086829d1376 0x56a086c1d7006e 0x12a086c10d0c5e) (w 0x3340868171002a 0x75c00980370172 0x283427640378042 0x1634512855d0a92)) (q (w 0xb940e988cd0097 0x1b440838331182e 0x17ac40880c10602 0x201c0b78015101e) (w 0x2e600980030ffa 0x200c4c485ed03b1 0x4c00187f70172 0x2f0c1ce80288173))) (q (q (w 0x33601a83f506d2 0x114422985750da2 0x2fac28d8527116a 0xb7448d848512b6) (w 0x4364c280130ef6 0x15d436880cd023d 0x146c293845108a6 0x246c242895b17d6)) (q (w 0x4342f6876d05ba 0xc02066c013130a 0x562083c013020e 0x267c0d482851296) (w 0x8cc08a8107053a 0x33417e830115b2 0x9c06480c30362 0x8405c803701b2))))) (q (q (q (q (w 0xc0eb80a703c2 0x5bc3b041078026 0xdc06481070206 0x78401080b90026) (w 0x12a010c1d7014e 0x233417281d30da2 0x5bc0018331182e 0xde00980c1002a)) (q (w 0x4a025c6dd1a65 0x172c44940a7817a 0x23c44658dd28173 0x200c2f68810817b) (w 0x2f2081c0130006 0x156403e40bd945a 0x47c08180bd0052 0x261401a82d504e6))) (q (q (w 0x4c113822d0426 0x8405c8c2700fb 0x3644c440bd84e6 0x1a02083c0130006) (w 0x2e403e8ad9017a 0x4c11682270042 0x309c2858da880fb 0x2f6009822d044e)) (q (w 0x9bc632866919e5 0x8cc0108003053a 0x4c113822d0426 0x20442f5880e821b) (w 0x4140ef80c90287 0x5460098003002a 0x1f405e810d066e 0x1f610980210026)))) (q (q (q (w 0x2f1205ec0c900b9 0x4c001825b01de 0x352c14240ef84de 0xc4c4899f0352) (w 0x8cc0108ad90026 0x1f40098335053a 0x21604286d6821b 0x1fdc40081150605)) (q (w 0x1e0c07f8bc902b2 0x63e009800302d2 0x1c07589ad0719 0xdc12b82fb03d6) (w 0x5544d9893f0182 0xc0b780ef0abe 0x46c17c40378026 0x18b449680370fee))) (q (q (w 0x1f2c3fe8783031e 0x3bc2af8155010a 0xa74086816f02d2 0x4c0018339066a) (w 0xde03e82330042 0xc08287cb0285 0x40a042c0150026 0x261416e80a70f96)) (q (w 0xce419a829d010a 0xdc03e82330026 0x32402e8cea806f 0x4c001814280fb) (w 0x20742f6882a810b 0x336066802681df 0xb74086c983014d 0x40c0d48335053a)))))) (q (q (q (q (q (w 0x3320a1c013130a 0x268c58880c30192 0x40c05c80130006 0x1e742f6878e819b) (w 0x29e3dd80a6835b 0x15d42c580b50051 0x6b405380bb01ea 0x183c06680ef0cfa)) (q (w 0x89c47880350caa 0x6a40a18213045a 0x2e401b80210026 0xd608f8103130a) (w 0x54082868d0109 0x22d42f588b2814f 0xce400a80a7016b 0x5601a80210026))) (q (q (w 0x89c1168c7319e5 0x8400a821302a2 0x3192053c013006a 0x54405381a918e6) (w 0xd401080150426 0x4a05dc0130006 0x2ed46f640cd8212 0x13dc00983ad18e6)) (q (w 0x82c32789ed02aa 0x8b405d80cd014e 0xd41098151044e 0x29e0108013002a) (w 0x2aec1eb8b85004d 0x2ee009800309e2 0x2ea066c5730051 0x2d447886550d46)))) (q (q (q (w 0x8401a821302a2 0x89c09d8085025e 0x560538013002a 0x152c2a485950d01) (w 0xd649f801315b2 0x21642785f110c9 0xcd414e82d90219 0x26244cf81a9045a)) (q (w 0x54009800315b2 0x2d61038538814f 0x13dc10886e70a6d 0x3be4cf80bb8352) (w 0x2b6404280350bc5 0x359400940358026 0xc0778988810b 0x4c56c80b90042))) (q (q (w 0xfd429740ef802a 0xa467f8573004e 0xd4368899f01de 0xf5c05a83a30daa) (w 0x262405c80370042 0x4c56c80a70006 0x41c2234035802a 0x1a042c7857107ea)) (q (w 0xdc46de851b0f42 0x281436a8bd5004e 0xa432883a30d66 0x6a405d82110e2e) (w 0xdc01086d1133e 0x29c00189890172 0xd400a801315b2 0xb9201ac01513ee))))) (q (q (q (q (w 0xc19c833502de 0xd40098ad90026 0x21400a40a7802a 0x52042c555014e) (w 0x63a042c0850bc6 0x33ac307805d121e 0xc1088bf90caa 0x29e009816f15b2)) (q (w 0x2d6487805d0a59 0x13b428784570b5d 0x15d42a985371012 0xa742f185e10a7a) (w 0x2b64407822d066a 0x27b446a80130006 0x29c0c7862d0c5e 0x202c19c801315b2))) (q (q (w 0x5401a80210006 0x2e60098085045a 0x14a05dca910025 0x8ec2e98067074e) (w 0x269410b8287046a 0x226c42b88230f2a 0xc4798ced115e 0x69c0d48177036a)) (q (w 0x182c316829d014e 0x18c446d820d0c5e 0x64419a83ff016a 0x5c40b7822d006e) (w 0x2e405d801302d2 0x8401a8015010a 0x561cf80288027 0x14ea010c0bd1615)))) (q (q (q (w 0xa201ac1e5074e 0x4c0fa40378b3e 0x2222029ca7f0027 0x19e00988b9154a) (w 0x454042c0130c65 0x2d600989a6814f 0x15a05cc01311e9 0x138a02bc19704ee)) (q (w 0x15dc5c340bb83f2 0xea05ec01307fa 0x1044014403b8246 0x3d62af825e81df) (w 0xa2081c5710051 0x4c19741059206 0x4260098328820f 0x13a2086c55f04b9))) (q (q (w 0x4c272411f8026 0x4ee2c38028825f 0x16c20a1c0130b59 0x4c2d441518026) (w 0x5c600985aa82ab 0xa20c7c55f0839 0x15ac0144191882e 0x6c600985d4835b)) (q (w 0x175a0e0c01309cd 0x162401441cb8026 0x74612b8028839b 0xcaa0e9c2550051) (w 0x157c4f141d58026 0x79600989c683bf 0x29320f9c55f144d 0x2af401442058026))))))) (q (q (q (q (q (q (w 0x82e009869a840f 0x29b2106c58d0051 0x4c309421d8026 0x89e00988e4843f) (w 0x1c9a118c0130bd1 0x4c39242358026 0x92e0098a5a8477 0x29ba127c0130f85)) (q (w 0x1c2401442538026 0x95e461802884ab 0x2b5a12dcb6b0051 0x4c298425d8abe) (w 0x9be5d7802884bf 0xa213ac0130c99 0x157c0e2427997b6 0xa1e5eb8028838b))) (q (q (w 0x23a214bc55f1631 0x2f0c01442a18026 0xade39580288557 0x2e1a15fc01311d5) (w 0x25c401442c18026 0xb3665980288587 0x1c8216accb10051 0x157c65242db8026)) (q (w 0xb96534802885c7 0xa2178ca030051 0x341401442fb99fa 0xc3600986fe8607) (w 0xa2188c013119d 0x4c6b1431595b6 0xca60098d26863f 0x7ea195c01317fd)))) (q (q (q (w 0x4c6bd41fb8026 0xcbe2af89a8865b 0xe82100c55f0401 0x4c47643318abe) (w 0xce60098d928667 0x7a219dc55f1271 0x4c0e741e98abe 0x2c60588028839f)) (q (w 0x1c7a1a0c0130a85 0x2cec01443438026 0xdde27a802886e7 0x1f3a1cbc55f0b8d) (w 0x4c0d9439d8abe 0x9a600982688367 0x2b4a1cfc55f1331 0x4c24b43a18026))) (q (q (w 0x2560098094875b 0xa20fec55f03f9 0x157c5e643af8ada 0xf2e2af859c877b) (w 0x112a1f5c0130f65 0x4c1b543f78026 0x10060098afa86d7 0xa2203c0131399)) (q (w 0x154014440d946e 0x104600988e680ab 0x176a20bc0130d71 0x157c66444198026) (w 0x107e00985b4883b 0x2e82210c55f0a9d 0xfbc014442b8abe 0x10ce0098ccc87df))))) (q (q (q (q (w 0x159a21ac9650051 0x4c38944478abe 0xf8e1f180288897 0x2422226c7e90051) (w 0x4c3c444698026 0x122600988f688df 0xa2193c013064d 0x4fc0144395872a)) (q (w 0xd76009835c827f 0x169a056c0130159 0x4c53e44938026 0xfee00983fa892b) (w 0x13ca24bc0131a85 0x4c01144ab8026 0x157c2cb40238abe 0x4f6009813c895f))) (q (q (w 0x14aa25dca390051 0x4c0e344c58026 0x43e0878028838f 0xa213ec01304f9) (w 0x4c07940ab8156 0x131e0098bfc81e7 0x23a038c01300e1 0x4c057408f8026)) (q (w 0xa660080288027 0x20ca057cd7f0e7d 0x11a2264c83b02fe 0x13dc69444cb854e) (w 0x117c44444d78496 0x121407544e590fa 0x13a610f868289cf 0x13ce41282bf1045)))) (q (q (q (w 0x8e42fd826d0865 0x1fda136c2310c22 0x13d641288231ba6 0x13e63fc823d0841) (w 0x20ec41e8dd30ff1 0x14a611e846e8a47 0x200a295c7051021 0x292c38287e108fe)) (q (w 0x14b6407878308ae 0x2df41c7810d15b9 0x14be40387fd16de 0x14bc40084c10409) (w 0x1e0c23e880308ae 0x115c23e88030a56 0x115c102452b8f06 0xe3c1a387a48a5f))) (q (q (w 0x29921a3c4011002 0x5642b28119022e 0xad430789b7093e 0x32bc52580b9046a) (w 0xd1c00d87af1022 0x1e8c506847f00ba 0x115c3fe88070ff6 0x14ac40782e90f06)) (q (w 0x1e0c22b838a822f 0x9cc28842b5901e 0xad440885e103be 0xad61c9891e84e7) (w 0x14ac08b82731005 0x9ce3d78810822f 0x201c5b7847900d5 0x1e0c18483230ffa)))))) (q (q (q (q (q (w 0x1c12035c1170fee 0x1ac139878308ae 0x200c23e852c868f 0x1ae0358273068e) (w 0x1ff440384751605 0x1fdc05c860f01fe 0x3fe03587f9022e 0x2d62032c35b00c9)) (q (w 0x14d40ee857b10a6 0x202424f84d716ce 0x8d44db8a050f46 0xd54354824b0dd6) (w 0xa8421d87fb100a 0x254c405837d08ae 0x133c2f1853d00ca 0x81440884c109a6))) (q (q (w 0x1ff4403880f0e0a 0x3c408b87f708ae 0x3c63c180ff1006 0x1fe422b870503b1) (w 0x1e0c07f880300d6 0x135457b406b81e2 0x11e4242880f04e6 0x3fc401806b0ebe)) (q (w 0x1ff440381170fee 0x1f74374406b8f06 0x18d43fd87a3100a 0x1ac013880f0462) (w 0x127c0dd40f18f06 0x201411a8a051012 0x1b8c2d0806b004e 0x1fec40283db0d12)))) (q (q (q (w 0x47c07884cf09a6 0x14a078c78308ae 0x1b3207fc80919d6 0x3c629780f1043e) (w 0x1ff440387af14bd 0x45e67580f11006 0x47e258842f04b9 0x45a0ddc49119d5)) (q (w 0x14c404411780d6 0x1ac0138457022e 0x12d408a8252822f 0x200422183f503b3) (w 0x115c05c86b71746 0x200a12ec06b004e 0x20443c184570e0a 0x1ac08b825d0376))) (q (q (w 0x84c29e8c9e8377 0x146c18e89970362 0x1ff440389f284bb 0x297c12e87f902de) (w 0x1e0c3fe880719d6 0x87c38781550e36 0x6ec407806b195e 0x2d422b81171022)) (q (w 0x632035c0f11006 0x1ac078c7fd100e 0x2b841d281b0822f 0x35241c941bb8aee) (w 0x1684525829d022e 0x2d208bc06b08ae 0x11f4248825d99d6 0x97208bc117101e))))) (q (q (q (q (w 0x764400434788fa 0x1adc1e38ba307ea 0x115c0138ceb0172 0x7661a3880f0ebe) (w 0x13c40b482b50ff1 0xd1c407845700f2 0x204440387fd03b2 0x351203cc06b022e)) (q (w 0x45c408807902c6 0x1e603587fd100e 0x2fc08bc27105fd 0x1ac09a814d0152) (w 0xe4c52541d9885e 0x30e2138c457101e 0x53a0ecc06b03b2 0x201c23c84b7078a))) (q (q (w 0x76403581350ffa 0x10bc5de818e829f 0x53c0ec806b1872 0x17e41d4880a829f) (w 0x2964102837f0126 0x1e8c4028c6b0ff2 0x200c03584570ff6 0x1b0410f86cd00f2)) (q (w 0x49c0ac41d98172 0xdfc04985f9056b 0x34406b8077040a 0x1de05c860f174e) (w 0x1adc1f081d9101e 0x2e9c05c80d701a2 0x1e8c402802707fa 0x1e440184570ff6)))) (q (q (q (w 0x2b0c13941d99002 0x1ff440381d908f2 0x200403c880308ae 0x1cc5be8b3883b3) (w 0x1782139c36100ca 0x54c21b80bf04ee 0x45a052c06b014a 0x2da40a640bf828e)) (q (w 0x8c431a80a5017e 0x2962f081df00d6 0x201c052827316dd 0xcb4013806b0ffa) (w 0x200c0a788010ebe 0xf2459c40a580f2 0x2dbc23b85e316fa 0x178402b81de817f))) (q (q (w 0x201c05280bf00ca 0xcb4013806b0ffa 0x200c0a788010ebe 0x20040ec8dab00f2) (w 0x1e44018457029e 0xa744f0822680af 0x2042052c457066e 0x115c3fc80a513be)) (q (w 0x11440040bf901e 0x2b5417981290ac2 0x202c5b081dd060e 0x55415982b90af2) (w 0x1fec3d1880502a2 0x26dc387880f0fee 0x1bac1188611046a 0x296410283bb0496))))))))) (q (q (q (q (q (q (q (q (w 0x200c10f86cd08ae 0x2b441d0411780f2 0x1042d28695060e 0xb02020c5790af6) (w 0x182434a8427093e 0x51e3fd87a3100a 0xc1c2f9821503e9 0x89c15982b9028e)) (q (w 0xeec08b83870082 0x1b3405f8a59040a 0x2014407821f0d06 0x200c22b87fb0f46) (w 0x15e02b87f700f2 0x1d7a05fc4e90211 0x9c05c860f0f62 0x201c3fe859902ce))) (q (q (w 0x3bc05384b4822f 0x294a0a7c079028f 0x126c586835b07ea 0x1ff400a814f004e) (w 0x53e03c880f0ebe 0x1fe40a8c4930fb1 0x33bc1eb84f102d2 0x1e8c40280b90d46)) (q (w 0x200408b873b0ff6 0x20140a8414f829e 0x1fe439d87fb0f46 0x1e4277811702d2) (w 0x54623e808a822f 0x201c3fe8abb04b9 0x201c04540f181e2 0x45c0a7825d0ffa)))) (q (q (q (w 0x9720a7c0f102c6 0x58c3fe880702a2 0x3c608b814f01e2 0x161208bc6d90495) (w 0x182438386e50326 0x53e14f82a50c6e 0xd3a0a8c219168d 0xb64008415392be)) (q (w 0x17145c8401185a6 0x9e405882fa8327 0x1cec114808c8163 0x178a046c80707be) (w 0x283410381d99726 0x77e13780ef08fa 0x77c1d7806518dd 0xadc07187fd04ae))) (q (q (w 0x201c05884b50272 0x1bf2103c0ef08aa 0x454103881108e6 0x30c61c84b50f06) (w 0x200c22b80ef08aa 0x201c058825703be 0x23410542078ffa 0x23bc1b38803078a)) (q (w 0x9422b826f03be 0xadc05582cd06f2 0x81c1cd813906d2 0xa1c0588373096a) (w 0x3bc40387fd016e 0x3fc01340258da2 0x201c2458b6f08ae 0x10b4160408d8ffa))))) (q (q (q (q (w 0x59458f40ab87f2 0xa8403580a501ff 0x2b0c408808d101e 0x115c40080791006) (w 0x1de03b83e0814b 0x7dc1c3804112e9 0x34841998227037e 0x11e43af83930686)) (q (w 0x2943fc8077004e 0x12f43598683101e 0x87c150808d1586 0x115c4008205046a) (w 0x1ff43fd87a3100a 0x200c0358141100e 0xe1c363404180f2 0x9c41c981e50666))) (q (q (w 0x1ac0a087fb100a 0xa841dd823511aa 0x115c03c8803040a 0x11e402b80ff101e) (w 0x128403588070ffa 0x200c150808d0082 0x15a020c45700f2 0x57c58f4077811a)) (q (w 0x1ac020849900ee 0x1e440184570542 0xa5425a4041811a 0x1ac0af805680ef) (w 0x2c7c020807900ca 0x1e440184570542 0x20443d7804080af 0x202c1e6880880cb)))) (q (q (q (w 0x26dc50280570b42 0x127c11d89ed046a 0xd543548d1f0dc6 0x20141508ac307b6) (w 0x200c22b8205099a 0x1041d9806500f2 0x30c1d640418ff6 0x19633c889680af)) (q (w 0x210a035c2a903a9 0x220203cc293140e 0x179c456408d974e 0x1424285830b014b) (w 0x2fe14e80be81ff 0x86c2ae83f10031 0x6640ca819b0426 0x208200cc5090a0e))) (q (q (w 0x1abc4688ba305ca 0x59628585050c56 0x3fc410808d05c9 0x32c0b2868303aa) (w 0x1dc422b829d0c06 0xf3c68989ab05ce 0x2204607850b0a0a 0x2360cd8199032a)) (q (w 0x228427b80bd0149 0x1424285850505ca 0x33cc04688a91102 0x6540cd81990c06) (w 0x42414e832e814b 0x3fc10f86830032 0x66c0ca8c0f1042 0x53205ec1f50332)))))) (q (q (q (q (q (w 0x2cbc059879302c6 0x1dc41fa841b0152 0x24fc52181030fae 0x2f44b9860f0466) (w 0x4a411d80b91aa2 0x180c052882101fe 0x303c1b2850b0a0a 0x66c0ca81991102)) (q (w 0x22042448820814b 0x6600c81f48153 0x6640cd8195181e 0x1dc423f8082817b) (w 0x2f4083829d0576 0x29405482310d0e 0x654607808d1152 0x3702041c1990336))) (q (q (w 0x6540cd829d1356 0x1244689408d8332 0x2f46aa40a585c2 0x6640cd8195181e) (w 0x20c05288a9100e 0x208407f84688107 0x324c20980f4814b 0xa7415d8771096a)) (q (w 0xb5417388a908d2 0x208407f85050a16 0x6640ca8083181e 0xa7420f40a98336) (w 0x2a423481150197 0x654607882101fe 0xc42054c1990336 0x66c60780f5817a)))) (q (q (q (w 0x10ca081c199032a 0x30e417f83f50466 0x40c18e8793026a 0x2a449f87d705c6) (w 0x6640cd8195181e 0x20c28582d505ce 0x646aa40a98a0a 0x201c1738c0f1152)) (q (w 0x6640ca819b0152 0x2a611984348033 0x303c13d808d0149 0x2960cc819b032a) (w 0x6640ca8469181d 0x2cd452a41038336 0xc743c9813501b2 0x29449f87d70206))) (q (q (w 0x20c607827b011a 0x66c0cc80190c06 0x2f41d0408d832a 0x6640ca819b181e) (w 0xd940ba818e814b 0x1e4c18e80f4817b 0x29414e80bd1872 0x1414172893f0fae)) (q (w 0x640418c0f0a16 0x201c0ca819b0332 0x3fc07a4019811a 0x66c0cc8c0f1042) (w 0x55200cc019032a 0xa74623408388ae 0x1acc0d48a99050a 0x8d40fa8cf30c16))))) (q (q (q (q (w 0x8cc1fa88070c06 0x10d44d082e505aa 0x142c0ca85050336 0xffa046c0190332) (w 0xfd463740a58332 0x26dc05282330ad2 0x228467984f7046a 0x6640ca808d06c6)) (q (w 0x13ec1fd408d8336 0x220425f88510f82 0x1f5c00c888f011a 0x22840cd8199032a) (w 0xa745f04019913a 0x8d43058285120e 0x303c0fa8cf30352 0x201c0cc819b032a))) (q (q (w 0x6421a82e50466 0xcba00cc50b0a0a 0x6540cc8c0f017e 0x8cc590408d8336) (w 0x201c04680a5886a 0x654607830b04fa 0x20840f081990336 0x294607408d83ea)) (q (w 0x7840cc819b032a 0x2f744e540a59042 0x195c04f8239009e 0x8c41868495080e) (w 0x23410a80a509ee 0x7d44508cf303c2 0x1f5c00c88210616 0x654607885109f6)))) (q (q (q (w 0x6649f81990336 0x23600c82dd1355 0x136427b83f50581 0x15dc5258457051a) (w 0x24fc3eb84df06be 0x6540cc8cf31142 0xa1204fc5a10336 0x8c4337809f0152)) (q (w 0x6540cc8cf30352 0x6400188070336 0x84c195409f83ea 0xd8c1af83f30aba) (w 0xc40385090a0e 0x65467984df0032 0x2963f5819b0332 0xcf4454829d013d))) (q (q (w 0x2360528019011a 0x6a414e84b90511 0x66467982310cde 0x201c3f5819b032a) (w 0x29604680190006 0x2945f082af013d 0xc403808d0ee2 0xb54438408d8032)) (q (w 0x142c2828dbd18ea 0x6400188070352 0xf4c1eb855c813f 0x92c49285090a0e) (w 0x7d4403832b0426 0x1592052c0190006 0x147c28682e30296 0x14140cd809f05aa))))))) (q (q (q (q (q (q (w 0x13ec0cc850b032a 0x26dc502880710a2 0xdd400c8003046a 0x23444782e71152) (w 0x28cc6a38792813f 0x3dc3eb809f1102 0x272c10988711042 0xcac2558341014a)) (q (w 0x6640ca88070352 0x25cc11886570336 0x23444781f50476 0x227445080190006) (w 0x23655188c08033 0x1e603c82931025 0xd0204fc9e504b1 0x641e140a583c2))) (q (q (w 0x2f606182528153 0x2f205fc01902cd 0x440378149022a 0x3ac0b0839101fa) (w 0x4600c8003000e 0x1be2037c01906cd 0x6450640bd8032 0x3d600c8a5e81d7)) (q (w 0x2dba005c0190015 0x6455d40f78032 0x3fe00c825a81fb 0x1ea081c0191605) (w 0x64619407b8032 0xb600c802c820f 0x35b2084c01912dd 0x640c641498032)))) (q (q (q (w 0x53600c816c8297 0x2462085c0190215 0x6435a41658032 0x5b600c83e282cf) (w 0x164a0bac0190595 0x644f9418d8032 0x65600c84c2831f 0x8aa00cc0190115)) (q (w 0xb60cb82c5005a 0x572045c2810741 0xd620aec0b90d46 0x23a0cbc00903a6) (w 0x11f400c419988ae 0x74e1848b528337 0x2d40ae80c5196d 0x1d8c09e82b5018b))) (q (q (w 0x18d441a87ab106e 0x2a0efc15d0462 0xf640e0400b8dde 0x85410c860883cb) (w 0x22c4028268840f 0x8c405a820f02ee 0x82e0ae824b11b6 0x574042804d1a9d)) (q (w 0x8a606c80b4844f 0x1474289838102a9 0x96619d84b284af 0x872005c02d0015) (w 0xb6231845b01f6 0x5dc0be8cc70f89 0x32e065846882fb 0xf6c15a8d4f0125))))) (q (q (q (q (w 0x2e415082050c1e 0xe04038425b82ba 0x1c60ae84e10126 0x1a8c24b84a711c5) (w 0x1a8c241426f8172 0x6f437d427187a6 0x1a1c30885f303aa 0x92c46d89ca84e7)) (q (w 0x57424981f484ef 0xe8c59e8bb484f3 0xa3606f845084fb 0x17fa149c15d1389) (w 0x574002429582ba 0xabe0ae8604800b 0x25da15bc15d0c0d 0x57436342c582ba))) (q (q (w 0xb860ae86888597 0x1a52171c15d0f6d 0x5742fc42e582ba 0xc760ae85fc85cf) (w 0x263a196c15d15d9 0x5745ee432f82ba 0xcde0ae88528667 0x347a19dc15d1969)) (q (w 0x574691433d82ba 0xd1e0ae836c8687 0x34c21a7c15d1a9d 0x5746c7435582ba) (w 0xd6e0ae862286b3 0x196a0fdc15d03f5 0x574134435f82ba 0x3b60ae80ec84d3)))) (q (q (q (w 0xb7a080c15d0201 0x57419342df82ba 0xd860ae8492864f 0x4f21b1c15d07f5) (w 0x574262413d82ba 0x71e0ae81c686cb 0x369a1b3c15d14c9 0x574049436d82ba)) (q (w 0xf60ae803c8127 0x6ea009c15d0025 0x3c008415d82ba 0x59e4a081668023) (w 0x1e1a0ddc003143d 0xd821b9c8130822 0xde639987910efa 0x5641becd9b0be5))) (q (q (w 0x8c430786870cae 0x4fc058437f8906 0x45e08b8c748703 0x18021c3c7b10ec1) (w 0x13417a438b869e 0x9fc12942f385e6 0xb9c300427f9aa2 0xdc42308652871f)) (q (w 0x117422c80fa874b 0xdc412f803b043a 0x3721d6c0b90c1e 0xdc410e40dd827a) (w 0x2014062813c843b 0x2e430782b50f46 0xf441db82da818b 0xede05c86a307b2)))))) (q (q (q (q (q (w 0x90c158826503a9 0x20cc09488128777 0xf1618e8db68787 0xd3c12d846705c5) (w 0xf2605c860f056a 0xc1418381b70441 0x8860358d55120e 0xda1e6c0c90169)) (q (w 0x1ba01bc1850306 0x9c20c2c96d1416 0x182417243cf86d2 0x94c5a08b9c87a3) (w 0x2dcc16e844887a7 0x4435543e1890a 0x46228802f01be 0xb6416988c9199d))) (q (q (w 0x2c743cb81610722 0xbe1188635104a 0x273c21989e11175 0x37e1fa823b1392) (w 0x37c119810b05f9 0xbc1f088b90022 0x11b423381fa8023 0x15dc382820309aa)) (q (w 0x37e10f871b113e 0x37c45d82bd05f9 0xbc1f088b90466 0x10ca085c0110f2e) (w 0x34242ba845107ea 0xbf417f805f1226 0xef41f6845080bf 0x309c6ed41fb8dc2)))) (q (q (q (w 0xc02f81fb192e 0x17c06f88ba80bf 0xbc00887970216 0x461f088b910ba) (w 0xbe14a86970755 0xa841ef8de50e9d 0xbea008c01108ae 0x1cdc3cb80b1026a)) (q (w 0xc45d82050e0a 0x333a02fc6d10022 0x17c64b844d0522 0x122444240118022) (w 0xedc11382e280bf 0x8c405a86570422 0x227c3e481f50352 0x11b445780031016))) (q (q (w 0xf8445c801108ce 0xce40d983c88023 0x21d206fc21f0d9a 0xc40580110452) (w 0xc1e6880a8023 0x101a008c0110eea 0x2c4a085c04d009e 0xc2c26541fb865a)) (q (w 0x102435382e28407 0x24945a684cd07b6 0x92c10282a10d66 0x444494291846a) (w 0xa561d482e68023 0x6040ac804f0439 0x24945a683db1532 0xa8406b86350d66))))) (q (q (q (q (w 0x8c411a824b040a 0x21f2029c37100a6 0xb5c6dd418191ae 0x18e06c8062857b) (w 0xada169cc090e75 0x146c63a42d781ae 0x3643d1805285b3 0xa5217ec0d9100a)) (q (w 0xc7c04980d101ae 0x234c45c87d107fa 0x117422f846b09ca 0xbf405a40938482) (w 0xbf617386dc852b 0x20aa18fc2af1625 0xe4644588111732 0x229a1d4c0f10f05))) (q (q (w 0x1f741e443298652 0x207c41487f70757 0xef605c86cf0366 0x1c612d834f00e1) (w 0x2092048c4570121 0x20721e4c81d1b0a 0x23f412743e1877a 0x20a44128417091e)) (q (w 0x6cc25f80e1103e 0x60409481230086 0x2fe05f824081c3 0x20a40e48a4b1055) (w 0x37c236825a87c7 0xfb60a6874481bf 0x70206fc0df0671 0xc9a0e0c3d909a2)))) (q (q (q (w 0xac430480ed81da 0xf419342b18382 0x18d4351809087e7 0x24611880b90542) (w 0x35c1aa82b315c9 0x2d4042837f08d2 0xfee080832687f3 0x203c3cd823d03a5)) (q (w 0xf7c04841d39052 0xb9423383268123 0xb2a1efc1c10fba 0x9fc1f542cb963a) (w 0x87c341811b0612 0xff617d824087d7 0x9ca13cc2790e79 0x33c15b440983c2))) (q (q (w 0x2b9220bc0b501aa 0x5641be8db906aa 0x47c09983c086fb 0x4ce27884ef02ca) (w 0x59640d8b311039 0xf0643e8ce31291 0x3cc00d82e70de1 0xe8c15a805904fa)) (q (w 0x20943fb847b0366 0x206c3d38829103a 0x2e4307821f0d9a 0x73c05981e88837) (w 0x114c10084508167 0x2ce059838c839f 0x242158a09052d 0x122443e40098166)))))))) (q (q (q (q (q (q (w 0x56c06181cf0012 0x220a004c0b90c1e 0x24c24487b900a6 0x12bc05c86c10c1e) (w 0x24e1208235136e 0x17c04981810781 0x2412080b90d82 0x241f380848013)) (q (w 0x17141cc89ed0836 0x17e08a84b68013 0x1c1d88093810a 0x20a440e87f700b2) (w 0x22e41368ae48167 0x7c02c82e7114e 0xe6c1d883d5000e 0x494090837f096e))) (q (q (w 0x1a8c05a8085022a 0x8d44db875b0172 0xdf2003cc6f07ea 0x224413689cb0356) (w 0x7d40038893111a 0x87c3418c6f07ea 0x8c432b80b90c1e 0x1e00487af0166)) (q (w 0x22605c860f0111 0x31bc1fa89e10ac5 0x8d44db8007093e 0x37a003c0090f5e) (w 0xfac0bc878d0f22 0x5940a981d307ee 0x87c341827b07ba 0x8c430880b90d82)))) (q (q (q (w 0x29540f8867e8013 0x3554035817f034a 0x724411847b07c2 0x207c3d38829104a) (w 0x87c341827b1036 0xe644f68235140a 0xb2a004c0090282 0x1f742bc8497076e)) (q (w 0x222444180690442 0x1a0c24487b910fe 0x2e4307821f0d9a 0x8f411a89b70c16) (w 0x220c05288848167 0x562059c4890166 0x183c00480b30302 0xd640f240098172))) (q (q (w 0xc5c0c5860905c2 0x15ec13285648167 0x7dc23380b30642 0x1ac3ee891f034a) (w 0x724411847b1aaa 0x207c3d38829103a 0x1b34341827b0b8a 0x8d44db8a05043e)) (q (w 0x31bc1fa822e8167 0x2cc11e8235136e 0x171400380090f5e 0x8f455a81f4800f) (w 0x1802004c2310c22 0x2ce094835510fe 0x37e25b839b0439 0x2ec0d84153822a))))) (q (q (q (q (w 0x59633283de8177 0x119c19b843105b5 0xf8c0b8831b06da 0x9ec154806b034a) (w 0x159405181650486 0x26dc4f68ac704ae 0x1a1c367870f140a 0xb0410f82350732)) (q (w 0x11ec11885770172 0x20a4412882b1046 0x151a0b2c81f0f4e 0xd541bf86f1042a) (w 0x101c1dc81c9810a 0x6c0fa8049187a 0x22ec27b87d500b2 0x73e1cc89ed116a))) (q (q (w 0x182400486ad0809 0xc1418380cf0852 0x295455585690aca 0x8f4154806b034a) (w 0x28144db81cf1022 0x13dc11a86870cde 0x22ac3ea88bb0462 0x1c0b288b51182)) (q (w 0x7742a085368013 0x8e41998276839f 0x125418681250242 0x74e45c88a703ea) (w 0x13dc1cc89ed039e 0xc2c45988b903cb 0x7a600381650012 0x134415982b90175)))) (q (q (q (w 0x1dfc1a284690e36 0x2ee3e4830b043e 0x494090817b071d 0x2ec0fa8495061a) (w 0xae40d8850103f2 0x1dfc234871b0566 0xc2c02c801b043e 0x1e8c12b83d08403)) (q (w 0x112c24f8809100a 0x133415482b30572 0x1c3c38d8a0509a2 0x8d41a284690176) (w 0x8042bb830b043e 0x59400481e90aee 0x109c1e84009800e 0x95c22581bd16da))) (q (q (w 0x27b4234871d158e 0x1a0c387871b140a 0xe64185877f0582 0x22642bb821f046a) (w 0x1ef444688971122 0x242ad8893103a 0xbac6b94007800e 0x182437b870b0b0a)) (q (w 0x8d44db8305060e 0x7740fc85368013 0x2418881d30177 0x13dc3e888a70872) (w 0x8d450288b31172 0x6dc08b41659052 0x11a41d08009037e 0x27b40b281b789ee)))))) (q (q (q (w 0x1f4445388b90732 0x1dca0b2c8291166 0x41a0e9c7950296 0x4543d78aff01ea) (w 0x183c0a5815902e6 0x31ba07ac8170172 0x9040b3c7af02ce 0xe1c05f838702e6)) (q (w 0x3d40fa83610e7a 0x207c40b80b90c1e 0x74a05fc0070f4e 0xdfc0fa40f590b2) (w 0x7844df4173864a 0x1df43c881dd89ee 0x7720f4c7970f2a 0x1d3c3a687350e92))) (q (q (w 0x86c10c81e91596 0xc1c0b983a103ea 0x27b40038309060a 0x7a20b9c0bf0732) (w 0x183c0fa8215163a 0xae415983110172 0x86c20141dd88d2 0xaec0ee8acb03ea)) (q (w 0x2fc0b984690622 0x594003839913da 0x30f41c2853a817f 0x1dec0fa8049015a) (w 0x1e418283070296 0x22ec43487d51056 0x56c39913da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1581239),(2,1805962143481282566),(3,9150593972442068049985),(4,4036603680928788252923396045226849947414233122),(5,1121499123834781831),(8,15033966698),(9,309517352276634317415055220770),(10,14698586226),(12,1013428677844156530),(16,123705259122711),(17,981848498159411250),(18,986406528108871734),(19,14362787926),(20,1121515066619011186),(22,2454419177556055505882184025260038),(23,262470491963684835303855570950),(24,972895728287670422),(25,16980205739),(26,1630361895557357579),(27,623996740358795194363834056818),(28,1121496924475826326),(29,157236270391315),(30,2028481147634191950828891317288966),(31,292766415130648598),(32,119309226369078),(33,1135026965348057115),(34,916185044938048404438043287579),(35,515043206896254627164032450700),(36,1135009369000632363),(37,117279012911864392695742502),(41,34760417793613067897724962),(42,12550840434),(43,15975704562301630013463),(44,100614307520609),(45,2312442299146564760276648040136722),(46,123709487775768),(47,14698496027),(48,981884784526180375),(49,11437499287489785290790),(50,9298276029017134923869),(51,136354072559696),(52,111833681617250121631350834),(53,1441218405574606903),(54,5608458752491461664792),(55,116561924391106),(56,2170465444918468441327608118042634),(58,1288115265535959064),(59,12618559319405035716695),(60,1135012671697158205),(61,98968060395688),(62,1013409981917487127),(64,12766281925970344509532),(65,1693472765024043112),(66,26),(67,136902151151792),(68,100066027593782),(69,292764215570391063),(70,9298276029016866521177),(71,940931153109909574209830920251),(72,14429200401),(73,1794250),(74,1360189354261479471),(75,183633073324112),(79,1139512972521398418),(80,2028471242300489109506482273075206),(82,481941788937347119),(83,155),(84,869297542957056153),(85,517967839459205205),(86,623989788961572443451692687421),(87,9150449851753615007760),(88,8338914727845095194738),(89,539759690702924679678257225734),(90,22),(91,1017933926738837618),(92,428),(93,13355924648405873598509),(94,1139534415347196098),(95,76473708540479246596726849),(96,139102583791803),(98,819708464602726425),(101,824194469963718682),(102,124258908258418),(105,11437373171306787553299),(110,67796266542517852348368487818916413446),(111,120406858850391),(112,7140032177226853760226993321500699),(115,12766281925972357775452),(117,1013429227600052418),(118,123323420671525002857250841),(119,120410953375858),(120,123707273224246),(121,6107512851),(122,123701903458328),(123,1121515618656944322),(124,9150422813657874776121),(125,247615514018863101733507317766),(126,123709488119968),(127,76473745555581632492617842),(128,15052993577442018517068),(129,123709286793376),(130,7158178972145177116786),(131,123709555376322),(132,116562259886225),(133,58830448975883),(134,819754100241612915),(135,76171477238713925323776114),(136,2312442300355490579888528234397719),(137,2312442301262406305528384630046738),(139,517972787999858726),(143,986407629768704115),(149,931005870987166365753912754266),(151,193520556802136),(152,118761685926097),(153,68010157991104159484715123),(155,30239925518358),(157,139104933027954),(158,1837523630058856473),(159,1017931725836279922),(161,1693419988130136120),(162,138553095848011),(163,14698602610),(164,8043622688235273388188),(165,123708078530713),(166,123708078497937),(167,33801217365467661710456948560858443338369357676578),(168,3991996743188942522144407684479892077878231074),(169,120403436167195),(170,1693419988130267224),(174,517249969361716922252418954640481151582236),(178,74960485203569021765443649),(179,139103322202327),(182,9335174016363585175666),(184,1693419988130267192),(186,9187523507529656582328),(190,24025686051),(191,13355960682153648021546),(192,1008926175781453851),(193,873796743799586950),(194,968390482211733654),(197,14905419600110310195234),(198,1121520015293784209),(199,123708078555289),(200,120410684416114),(201,9334921798840191492241),(202,106114885968032),(203,118209782112370),(204,940931153109499728501597020219),(205,1121520016703373426),(206,282280555386464868729455443986),(210,13208413748962376736809),(214,134704335839346),(215,10847144912192706764806),(216,1711436585663037500),(217,193520556793933),(219,492749472769627472280798683273747084279842),(221,63475468542804654927126617),(224,193522435891277),(225,9187577545778121031874),(226,6863013036624933077107),(227,53171148233307038469627069818600628230),(228,3894529685976896278070310618808326),(229,1711436585662906428),(230,136905641074802),(231,13356005718149585920045),(232,102816350888050),(233,1013416575631589400),(234,175926223011896),(236,139102919475405),(239,1008911879848550464),(242,5030512988464059450672119516987451),(243,10994736881380184383498),(245,11544125578),(246,792356586586802898517442912311),(249,9298280537014675341427),(250,46),(253,2028466285099280232428369197883398),(254,8043753310219270684787),(255,12618090917005437362198),(257,562985691509088281),(258,6510313560),(259,123616354697173141394153506),(261,100059920597039),(262,1139534964968824946),(270,6912925770),(271,413),(274,1116958686003912803),(275,1751930494502846487),(276,712759),(277,1121499123901980838),(280,432),(282,420),(285,416),(288,14362820694),(289,11289668611578937106450),(290,11289920813158069854226),(291,2312442300355490579888528234397714),(293,424),(294,12987070844371909402653),(295,58830046847058),(296,102816619380883),(297,213014),(298,1121520566459342962),(299,113652235457531251960594505),(300,542278794823900144600702173299),(301,30226724568591977314271255),(302,14362787992),(303,517970588104065111),(308,15975330763532558262306),(309,14020966716625669070901),(311,53332421074961),(312,12885557318),(313,8782565638935674197615565276020778),(314,292766964349526058),(316,6862837368746238492706),(318,110025605586145804857073740),(319,270248417060904986),(323,1017933926738862194),(326,972895731106128019),(327,1572886),(328,309519467896989799045954986054),(329,264949393471234821048244518918),(330,6715132813418783506519),(331,6863013045421294633075),(336,6510280784),(341,1121520564580032626),(343,1823976541990764550),(344,58488567363354081573105672748999655449),(346,19193880587),(347,1841990940500246534),(350,75263602079690012673384598),(351,517972787932479526),(352,63779392733266),(353,1139547610090455154),(354,1842129483596054538),(355,100062403944471),(356,120410953146515),(358,986407080079450226),(361,100952021201239344065208374),(362,1099002568590942322),(363,15089828484155235778570),(364,13208918158718316372006),(367,14315123814493300858897),(368,1824012830304206920),(369,1747451636638908488),(370,1837523629186318408),(371,1751918947952836614),(375,14698561675),(376,986406527370879090),(377,1414163272303001611),(381,120410952908914),(382,1625818158386462726),(385,1139534963089514610),(390,481918149437308975),(392,4362567728),(394,16980582514),(398,1769933346462318598),(399,2028401908288117789427740214116358),(400,2515266397298923014271456770277404),(403,15054128499942016950360),(404,206724829847640),(405,56628540211247),(406,1824007879146037254),(407,1842004685469474822),(408,139101174341747),(409,255045873156951779398740230154),(411,299613227610234533879222730786),(412,6107389974),(413,1841990941238583302),(414,14942425704640249831496),(415,14497276099),(416,56628540203050),(417,15053106169082507141192),(419,67797402372312751034157166825516400650),(423,1751930493898776586),(426,1751932692922064902),(427,15637995654),(428,15052993577442286829597),(429,222846737750257574251306500102),(430,7870515857365382719099762832277538),(431,1842129483596054557),(432,450395700019347473),(433,34760565381078105992159266),(434,15975330763532491046929),(435,143617366974359995321851920390),(437,563013182521303127),(441,105565599793216),(443,1042382087290659613793833115686),(444,702640711069458460),(445,13423403142),(446,6491118875394148649376302246518790),(447,864726866542854191),(448,8338914727844826472562),(451,1288131758210605114),(453,247604632505755320172889169930),(456,86447494243346121168486487),(457,1116998272919207993),(458,66195551420748845068066905),(459,136902151053427),(460,3408064),(462,963886882651332723),(463,986405980367061107),(464,4362534960),(466,56631359103001),(468,123707272380444),(469,7139707792201619619841338285244439),(470,284757342565278253867430330374),(471,1139547610090717298),(475,794701),(477,792374110366181863118170431506),(478,614074481251212438632392835095),(481,981890284365807643),(482,212942008510136900825406062598),(483,1540297598853333017),(484,104580348375748701766238234),(485,1135041810433212531),(486,450585),(487,13356236880),(489,972895723186774042),(494,119859250954267),(495,15054128499943426261089),(496,614085966194455536167555448855),(498,8043645190834743615543),(499,981886985562406939),(500,1288135056745488448),(502,8302016724550961283088),(503,9187464955233519591538),(505,555399311382334926454206189777778399854598),(508,3894522255616983300025917752336418),(509,123323420671525002857341004),(510,986390583311220822),(511,12550815916),(512,745501),(514,12470404365078758055954),(515,58830449360938),(516,71946777731502781862255609681201717292),(518,102816619380850),(519,1135044009792184435),(520,483357),(522,64473683330876377718920003313610309666),(523,224853819146250),(524,563003285842878523),(526,9298280537012527595635),(528,864754907847589938),(537,63779392602162),(540,1612345298024603689),(543,1504251209648308247),(547,1103501769634365555),(549,14020088509751536082989),(551,118761685803158),(562,563013732344275036),(564,4362567736),(567,481917599077490714),(573,102262299713594),(577,3506368),(580,745531),(582,2351296),(587,6510313489),(590,819754099772031030),(591,100063276458038),(593,972895730301067417),(596,12765849529274531012690),(598,7121285480150742540412),(599,1666451723256750181),(605,986407080079573106),(611,3154460710),(612,109415830320294435230318634),(619,517973337956999210),(620,118761685926088),(621,91277847448039477437923375),(625,32947139636544433371283490),(627,75263639126312641648279686),(629,1837534625711849512),(633,837732757307605030),(634,108205723864023092169228335),(636,7084369443216041705531),(656,1621353597059530792),(657,108205945224951976683896879),(658,14905446625006609326090),(660,4243233054552609906714),(683,1134992874849968189),(685,123153020641376),(703,14020088512500382261301),(704,9298140903428007329856),(705,37480722140563735033741346),(729,981853445089140795),(737,1121523865061097589),(740,68726658129949),(744,539769060099315557196938428422),(754,1139547061006000307),(759,1441220604597854264),(762,563016481593196636),(765,11585037196439035723823),(772,15089887040847405711394),(773,3449143),(775,3514655),(776,3547451),(786,3350811),(789,3383583),(794,3547423),(795,14794739135668052885538),(797,3186983),(798,3186987),(801,3357559653233391280150),(803,3350823),(804,3318099),(811,3547439),(815,3186995),(823,3547447),(829,183633543102538),(835,3547457),(840,963870382660976690),(849,3514703),(851,3187027),(859,3514711),(863,7969961796231957798986),(864,3514715),(869,11806479192865622130736),(871,3514721),(872,227),(876,3481959),(885,3481963),(896,9150449852302700060736),(898,68725987016733),(902,68725987041360),(910,563016481593065532),(959,68723839295536),(983,2072781),(984,19193847833),(991,1008905284121591904),(1001,136904298946776),(1006,193522167455817),(1011,1558304301117038618),(1014,11806461178466844139537),(1133,3481903),(1134,3383599),(1135,9150548933144977547322),(1144,11142297321521979711530),(1145,819734300173066256),(1149,7969961829223347151000),(1151,19193880635),(1154,282280554095039643588122443794),(1155,11437526296992653131814),(1162,37782510824073876493189162),(1167,1139477232084328504),(1168,123323642009937538569273382),(1170,3481935),(1174,3416379),(1181,11437665903633299292207),(1184,1794243),(1195,9150593984536427307062),(1196,3416445),(1206,14430003350),(1209,3416411),(1212,9335174021313803600056),(1213,1747464832456163372),(1224,123617277192009961460531234),(1230,1008926173768187931),(1239,1135030266030686301),(1243,3449203),(1244,981884780365078567),(1246,102816753819802),(1252,3416435),(1253,1360145915297783846),(1255,13651153631026661179442),(1260,120409074057373),(1266,16980025523),(1270,3416427),(1275,2072685),(1276,14698438810),(1280,129755257995328),(1282,3449191),(1284,118211594215559),(1291,105560834596928),(1294,233649442512938),(1296,100617260548230),(1317,563016481593032760),(1320,563003285842837578),(1322,30790016974870),(1340,779209057533894801),(1354,136904298914000),(1356,1540287703315832914),(1357,157236001693722),(1371,68725584175163),(1376,68725987049560),(1377,68725987041368),(1379,1441220608355999797),(1380,1121530461929537689),(1381,15100780689),(1386,32989308600346),(1388,16980582593),(1393,12953452601),(1394,117269494144196338226946082),(1397,183625354706951),(1401,1639378441399312428),(1416,19193847863),(1417,122105197422654854925770786),(1421,106114214731921),(1422,19193618461),(1424,562985691509047338),(1425,9187527987488173162550),(1441,183625354764362),(1442,13355960682703672369243),(1443,59485386955573298366970991795922845730),(1450,15906463915),(1451,12953297041),(1457,1378133375638200343),(1458,120409073991837),(1462,1630361895557636173),(1474,183625354764368),(1496,981904030141407378),(1500,106115020095641),(1501,106114483224721),(1508,19193880605),(1522,11437499272096421175334),(1524,29922832695026112912244742),(1525,12953518253),(1527,6369444173129812637842476311650351),(1529,1008906378531954727),(1543,864790096045736000),(1551,183625623232592),(1559,7969961829223346929810),(1560,53332488683585),(1564,120410617634973),(1566,13355929156955920621615),(1587,837769596718465051),(1594,13208386729564038815782),(1599,138546787311687),(1611,2072749),(1623,9150404784419448447030),(1628,120410080764061),(1637,810742502202212376),(1641,119857236893723),(1653,117659959230487),(1654,684577383084515351),(1657,98967590600806),(1659,1630433370859986986),(1661,1116992771199459367),(1682,123617129618052973334986786),(1687,12470512453119216607250),(1689,108816532174561988472799270),(1704,32989308665882),(1706,66524816007216),(1708,53330676514872),(1716,19193585671),(1724,950361788171845811),(1742,981902378725490711),(1753,1121514517064655001),(1754,136903627448473),(1756,20267261987),(1769,108203104088588605979025455),(1778,12953264273),(1782,981883686357368922),(1797,136903694672041),(1806,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dec0a584110f39 0x13dc05684690576 0x20ac45a88691176 0x2b60b28007017e) (w 0x20a445c830b03c9 0x18da05fc0ad1166 0x1e433081b10a82 0xaa415c814b0486)) (q (w 0x207c40b85c501f2 0x2db42fa41658f4e 0xc6c21283370a7e 0x5942348a4b02e2) (w 0x27b456385650146 0x1a0c387871b136e 0x87c11a83990582 0x1e9c411882508f6))) (q (q (w 0x2ac17241658aee 0x13dc304824104ae 0x1dd43ac877300ba 0x8d4502821f0e1e) (w 0x13b428d808280bb 0x2bac1e240838aba 0x3d43be8125170a 0x2d458e81590132)) (q (w 0xf5c05c86a30c1e 0x5ce23f82408157 0x58c07a84ef170a 0x20c1eb80ab0282) (w 0x14041df81f900ba 0xacc15d81b10a7a 0x1a8c10981bd0552 0x11a438e870f0e36)))) (q (q (q (w 0x15dc10f80b90efe 0x1c05f81650616 0x30f40fa4007815a 0x285c1cc89ed1026) (w 0x14f4500405d907a 0x128a02ec00700ba 0x6e43fc851706d2 0xd0c3b1818b1a4a)) (q (w 0x11b42388241067a 0x5c40aa845708be 0x13442668313066e 0x1eac2fa81b10afe) (w 0x1c3c2bb8813106e 0x8d4502821f0e36 0xbb4050871c8107 0x133419b40ab824a))) (q (q (w 0x30c0dd812f02aa 0x14fc00d80ab04a6 0x20dc3d5808300b2 0x112c38786cd1076) (w 0x8e410f871b0aee 0x572041c3f51026 0x46c176871d084e 0x13e404181590252)) (q (w 0x28143878257107a 0x285c160883b046a 0x87c38d85770842 0x20dc409884100ba) (w 0x1e00380b90c1e 0x56c5a1861d01b9 0x16400d831d056e 0x2e4351860f04f6))))) (q (q (q (q (w 0x1741f0815a80bb 0x20a43d3881f0746 0x206c09181271046 0x209426f80b90c1e) (w 0x115c00c88de80bb 0x205c0a580f9123e 0xf7402e881d1052 0x9ca02ec0070086)) (q (w 0x7841be8187060a 0x9ec02c801b03ea 0xedc17140838cae 0xfc48f834f08ce) (w 0x1f7404183e70552 0x8c443f87b9024a 0x183c10f86cd0d06 0x222409488850172))) (q (q (w 0x1d1201fc0430252 0x1ee456581f506c2 0x4a401f818110fe 0xfe00383dd00ba) (w 0xbec1cd8b430481 0x2e43518823096e 0x2d0c4594043800e 0xbec12080b90d46)) (q (w 0x17608a805f0736 0x247c19482b306f9 0x1640fa801b072a 0x183c10f870f0d06) (w 0x20e11886570172 0x1ac17682fb0d21 0x1a0c08a88090552 0x1b4405840ab843e)))) (q (q (q (w 0x90422f8076815b 0x45404180ab015a 0x2242041c0b90d6e 0x12dc1cd821d03a6) (w 0xfd40778241078e 0x1c4fc8083096a 0x2e435b811b022a 0x90404680768107)) (q (w 0x1adc08a84df05f6 0x90203bc8b50172 0x12d417d83f5078e 0x1dc44c814b0ef6) (w 0x46c4fc80830f3a 0x10c02e80b90d6e 0xfe003803f022a 0x212021c0d907f9))) (q (q (w 0x5343a6403f807e 0x60a03bc8910ee6 0x11a2041c0cd05de 0x9e2046c80f04fe) (w 0x3843d3881f1596 0xf742e2821f0d9a 0x1c01f80851036 0x212c0a583dc8157)) (q (w 0x6c18f81f4815b 0x1dac056818100b2 0x1dfc23482b30576 0x48444487b910fe) (w 0x32c1858129024a 0x2b601f80ab0616 0xf4a05fc3a30439 0x32e25f8ac308ae)))))) (q (q (q (q (q (w 0x3761f3812903d9 0x37413f88ff1001 0x183c055830b0bde 0xfc10f86830172) (w 0x54c12040ab815a 0x1c055811505f6 0x2e430781591046 0xed4027802e815b)) (q (w 0xbea017cb8507aa 0x14040d840dd822a 0xfe40fa40e18a06 0x38411a8a0502fa) (w 0x174185821f0e36 0x2ac00380dd0482 0x2da02ec03f015a 0x24b417a82330da2))) (q (q (w 0xa740618e1c81bb 0x1a1431685ef02ae 0x376077830b01ba 0x98c0f880e11209) (w 0x2b540de871b01a2 0x87c23482531aa2 0x17406e82410efe 0x1c13d80ad0616)) (q (w 0x16a055c0ab007e 0x2b5412982b30136 0x174046827f1aa2 0x11a40de871b01c2) (w 0x2b4185877f043e 0xfe003803f0156 0x16e40984891065 0x54c0ac405d807e)))) (q (q (q (w 0x183c41d81470482 0x1c01f805d0172 0x7fc06b802c800f 0x183c12f83710076) (w 0x9a2016c0b90d6e 0xf5201fc6571b72 0x1bc4173805d86ea 0x27b40d982b504fa)) (q (w 0x3cc366860f0d46 0x87c05c83a30732 0x1e9c411847b104a 0x3ea046c5c50912) (w 0x7f41bd84230036 0x2ae26c84530d7e 0x2ac12080d70759 0x103c09180b50186))) (q (q (w 0x183c1ed845702b2 0x12fc05c870d1586 0x207c3d388231056 0x236003808d0912) (w 0x93c0918b430339 0xf6c41283c90746 0x2b0c35186c107b2 0x20ac25f80b90e1a)) (q (w 0x122418a881f1046 0x160a046c007011a 0x17ec61e8239076e 0x2ec0fa82310c22) (w 0x6dc21c80090622 0x206c2d0888509ee 0x8d4502887f0f72 0x8e419940ab9106))))) (q (q (q (q (w 0xd409085fb1396 0x13dc0e7808503ea 0x27b4055830b110a 0x8c41cc86570c22) (w 0x21fc441881b000e 0x4841994035811a 0xc414c40ab824a 0x394018cdb3090a)) (q (w 0x1ee414e82b10ed6 0xcbc1f940ad90fe 0x26c09281ab078a 0x23740ad81591396) (w 0x17bc48a86830c56 0x9cc36981c1015a 0x78413a8219042a 0x220c13d843b03ea))) (q (q (w 0x222c185887f0f72 0xd4442881b062a 0x10fa056c08d000e 0x23e22b808f09c2) (w 0xa44341871b0d46 0x2d41b8821f0172 0xc5444580ad0482 0x206c441887f006a)) (q (w 0x212046c007011a 0x23604680ad8302 0xe4205dcd9d0169 0x106405c860f062a) (w 0x34bc52840dd8482 0x10ec18a882b1586 0x364080844481c3 0x1aa4070824106e2)))) (q (q (q (w 0xad46b48005056e 0x183c35b80f30366 0x87c05c83a30d9a 0x1e9c41187f7104a) (w 0xad403840e1903e 0x204445587d501ce 0x32c30786c11176 0x4a418a80b90672)) (q (w 0x1c607080dd01c2 0x36cc05981ef1bd9 0xa9414f84850052 0x17bc3b5829d04fe) (w 0xc54445830b0406 0x35a410f86830f72 0x200405d80b90c1e 0xd4014c0711036))) (q (q (w 0xd6056808d000e 0x15a429a82670b05 0x12dc1fa839b0ac6 0x1e9c412847b096a) (w 0x8542e28235136e 0x9a41db81150432 0x1e9c40f81f5010a 0xdd41b340718462)) (q (w 0x158c2b483d50afa 0x12d425b83f50736 0x264412847b0216 0x9ec04280b5022a) (w 0x26dc05c86a30f4e 0x1c4411882b046a 0x1372038c39913da 0x1b240e38c3106a6))))))) (q (q (q (q (q (q (w 0x114c15b83c508ae 0xe6c1ea8369003e 0x86410a8db9096e 0x46c09281210186) (w 0x1a0c3518657022a 0x21405a837f076e 0x10ec10f80b90462 0x1714038827b0942)) (q (w 0x6bc4e5408d83ea 0x12dc1cd821d115e 0x8640be831d0c8a 0x454092812101ae) (w 0x2d41bf8a050cae 0x90411a8231010a 0x1c413d81f5011a 0x102c23b84d8811b))) (q (q (w 0x2ce240840e815b 0xf144e5889f038d 0x71414b801b033e 0x30c10c82151b72) (w 0x1a0c32b81250242 0x8c404280b506fe 0x10ec16481f5043e 0x2ee01a807104f6)) (q (w 0x37644d83fb1169 0xafc1cd819f04b1 0x3741b8821d005e 0x34406b8115065e) (w 0xedc05a81590186 0x183c10f86cd0942 0x28140be80b90d46 0x40402940e5846a)))) (q (q (q (w 0x37e06f80dc80a7 0x23405d80e50481 0xa62038c03500e2 0xb340748a090b6e) (w 0x65c36882d50106 0xe6c02f408d81de 0x90402fc21d010a 0x236411808d0177)) (q (w 0x3bc09d80ff0385 0xbe4185804881cb 0x1b44066823305ea 0x18b449680ef01ca) (w 0x23417d811502b2 0xcbc18a80de819b 0x281408a80d702fa 0x21405a83b70d9a))) (q (q (w 0x334120821f046a 0x1c0fa8941011a 0x112038c03500e2 0x207404288930ab6) (w 0x27b401a8235136e 0x2ea022c0710732 0x224a046c84f01ca 0x18b449682f703c2)) (q (w 0xc2c17d811502b2 0x22440fa808d1132 0x20740038035008a 0x102401740bb80e2) (w 0x1a8c06880d7042a 0x8c405a877f010a 0x2ec12083710172 0x7d404688990616))))) (q (q (q (q (w 0x1ef440e827b0942 0xd40228891111a 0x1d3a022c071000e 0x3da038c8f31396) (w 0xf541b484530f5e 0x45406184b70736 0x2e43518085016a 0x2c443fb408d9282)) (q (w 0x72205dc0b90c1e 0x2d41db8c3d01ae 0x8a40fa880b093e 0x23412080bb02fa) (w 0x27b411a8a050b8a 0x1c01a80450732 0x864113804a811b 0x6a41a0820b016a))) (q (q (w 0x208c3fb847b03ea 0x8d450285a10f4e 0x25b4273833e8097 0x11a006c00d002e) (w 0x1cc29383570056 0x1043c181f308a6 0xc2c266835c802f 0x22bc44f88bb068e)) (q (w 0x11e59088b48057 0xd3c01581e10682 0x42400b823d082e 0x4940618db900e2) (w 0x21405a82130236 0x128404881f50416 0x1a8c10f871b0d06 0x12c11886570172)))) (q (q (q (w 0x2b4006806f0766 0xcbc0ac400d8166 0x70405a810101ae 0x20244028811052a) (w 0x87c366817d0452 0x8d450280b90c1e 0x23400682410176 0x360228035000e)) (q (w 0xebc1618191013d 0x20440478290802f 0x1fdc40284a1002e 0x1c6c34180250482) (w 0x1b4405c86a3043e 0x941208371016a 0x73456440179012 0x12e0b7818e8057))) (q (q (w 0x1be2f18cf7096d 0x15a42b284290809 0x220c06588b480e3 0x4c03788b480e7) (w 0x5dc4dc81a91136 0x8f408a81290422 0x195c0f080030a52 0x4e11d89ed0462)) (q (w 0x45402183411105 0x7840098129016a 0x7d2046c1f5010a 0xf41e2408f9396) (w 0x204405a832700a6 0x4841f3832f00de 0x1e8c4028115024a 0x135c1dc821f0d9a)))))) (q (q (q (q (q (w 0x8ec4f681e11012 0x23c0d580850006 0x127c11884070cae 0x23440481f503c2) (w 0x404150408f8006 0x72c26684d105be 0xd54187830d04ce 0xb1410b80d70156)) (q (w 0x1cec04a80b51396 0x1e8c402880903ea 0x183c10f871b024a 0x27e11886570172) (w 0x61c18982450619 0x68c32c86630446 0x2544e58355055e 0x1e8c404832301ae))) (q (q (w 0x941208121024a 0x1bc40882310cae 0x78408a823b13da 0x1fc0ad800307ce) (w 0x27b40378811013e 0x90405c823b0c1e 0xc08a83e7004a 0x23c04681f503c2)) (q (w 0x812037c011010a 0x4c0fa407f884e 0x1bc00188030022 0x60402180b48027) (w 0x1bc40181150026 0xef2009c0850006 0x2c440d87a701c2 0x1b443fb80d90482)))) (q (q (q (w 0x4c001881d0087 0x138460f406f816a 0x1e9c40f825b06c6 0x2e43518825103a) (w 0x1bc00188230fee 0xd6424b408d8026 0xd6c15b86590446 0x42c0ed8227037e)) (q (w 0x23404283410656 0x6a427a84f30706 0x208c3d3881f0646 0x8d45028825103a) (w 0x33c06a806f08f6 0x7d400180130fee 0xabc2924013816a 0xd04195804d03e2))) (q (q (w 0x52037c0cf01aa 0x5a407e81030266 0x319c0ac40158026 0x183c02580b50042) (w 0x5400980030172 0x8406c8172802b 0x52c01080b4811b 0x4c00180f10043)) (q (w 0x23c1ee8084811f 0x12cc4254015802a 0xd2c1a681150252 0x2342278240811f) (w 0x183c1298a9b0186 0x25640b808f0172 0xc00980150ffa 0x56209828c8027))))) (q (q (q (q (w 0x27e1618d79075d 0x1a055c4c10fcd 0x30c22a40ad8026 0x140c27e85648167) (w 0x10cc28d85c28177 0x11441b483f50a2e 0x19bc14580c308a6 0x121411a8a050462)) (q (w 0x9a068c027019b 0x30c06c808d0976 0x32a046c0b504f6 0x2b0a06fc8330786) (w 0x1c6c34184bf0332 0x70406e40e1843e 0x18445f786ca81bb 0x39618586870cde))) (q (q (w 0x52073cab710f9 0xc945f24015890a 0x8f418681a909b6 0x8f40f0804701d3) (w 0x4c05880de808f 0x86411b832081bf 0x11a41d0828503ee 0x23c2079c2310cde)) (q (w 0x54207ac1db042a 0x11a41d080f3062e 0x16842e2847b029e 0x28140d4881f0f4e) (w 0x195c07a8235136e 0x204c41180ad0462 0x27a079c8250026 0x3cc04fc2c313ca)))) (q (q (q (w 0x7d4056827b0da2 0x20f4052883a81e7 0x69c182837c814b 0x87c3418be508d2) (w 0x8c433786350cae 0x8d44db823d0176 0x4c07981f5014a 0x18c068877481ef)) (q (w 0x195c13d81a901d2 0x18e11e82310cde 0x69c3e28be90011 0x4840928211060e) (w 0x22bc0f0846f061a 0x8c432b85a100c6 0x8f405d823b13da 0xbca004c235136e))) (q (q (w 0x34c19582e7064a 0x1054066802701b6 0x3a414587c90eea 0x19bc32b827b0352) (w 0x8f405d82310c22 0xa9c14e8235136e 0xa9c152800880c7 0x29407b829d053e)) (q (w 0x2b407985c50026 0x9ec368809f03ea 0x8a40134009815a 0xe8418c8150813f) (w 0x281410f868303aa 0xa945a340cd846a 0x6a407a80cd053e 0x204c23d88231056)))))))) (q (q (q (q (q (q (q (w 0x4c3d3881f104a 0x8d450282310cae 0x18c07240d18012 0x29402388bb115e) (w 0x2b42d081f501a2 0x4c11886570cde 0x54c01340478012 0x10c01482530162)) (q (w 0x11c368827b000e 0x207441180131026 0x75401080788053 0x205c004821f0d06) (w 0x41a010c0131026 0xa9c3b084910056 0x11c0038021053a 0xa40098813102e))) (q (q (w 0xc6410c8110800f 0x7541d082850512 0x8c4337821f0d06 0x210c06f809e8043) (w 0x1b4413d8013106a 0x16a014c009008e 0xa40238013011a 0x1241a088b48053)) (q (w 0x27a004c1f50012 0x11c13d86d10162 0x6a44e588848057 0xac07385b301c2) (w 0x7d405682310cae 0x10e01480070012 0x9fc669814b07c9 0xc2c0098095156e)))) (q (q (q (w 0xac10f86830bde 0x1c01480090086 0x3bc0988a94800f 0x1ec403a400988fa) (w 0x200c00680168053 0x1c0098045006a 0x5e1688030801b 0x404172807f1531)) (q (w 0x9045c282c507b6 0x249435b8125002e 0x2141db80c30c6a 0x2d4118824b0172) (w 0x20dc3fc88351076 0x4c00688130f56 0x4c1b9402b800e 0x1c04487f68063))) (q (q (w 0x53439e40078296 0x2c740a68378806b 0xc4431a821b006a 0xb444bc80790462) (w 0x52c2488031000e 0x4c05681f50056 0x10b450b8562800f 0xc9c26e83db0142)) (q (w 0xbec36282a1040a 0xd5419789c9007a 0x454092811b0786 0xe641db86cf018e) (w 0x120c147808503be 0x20d441b87ab1026 0x3400380130ec6 0xe94120402b815a))))) (q (q (q (q (w 0x20d43b1883b0056 0x1c0568013001a 0x9c41eb8a94801b 0x30c22983690026) (w 0x2b4006847d016a 0xc600983e88057 0x1ec41bf818d00d9 0xe1c241860f0052)) (q (w 0x4c241860f0062 0x340fa8007015a 0x2c4a003c02b0482 0x31fc15f400d85c2) (w 0x212009c8b51176 0x1e0038817011e 0x2d542f2402985d2 0x4d465c89d9096a))) (q (q (w 0x2d94003402b800e 0xd618080068063 0x1a021c249000d 0x4e40034045820a) (w 0x12617f8006808f 0x90a02dc02903cd 0xa409640638052 0x1d60e8800680db)) (q (w 0x2d8a03cc2ab000d 0x30e4003407f8052 0x2364de80068113 0xc82047c303000d) (w 0xa42e840958052 0x2b61ce8006814b 0x1a058c149000d 0x12b400340d184a2)))) (q (q (q (w 0x36e1ff800681a7 0x1a06fc40d000d 0x2764003405580aa 0x396115800681c3) (w 0x1a073c029048d 0xa41b340e9827e 0x306060800681e7 0x1a054c0a9000d)) (q (w 0x2c00340f78326 0x1e65c80068017 0x1ba07cc0290775 0xa4089406f8052) (w 0x86014802081f7 0x15a2003c033000d 0x33c04d809d093e 0x204412687828053))) (q (q (w 0x43c01b4033901e 0xde0778381050e 0xda07ec1d90309 0x158a01bc0ef05de) (w 0x3fe24f8811195e 0x312080c2251165 0x140423241038192 0xb5c02941058a06)) (q (w 0x22bc43a81ff0076 0x1c018403b856a 0x4261198048800f 0x2c446ce811d0751) (w 0x183c01380b502b2 0x75c01a410f8172 0x44e1d382ae8223 0x1e0a019c0331005)))))) (q (q (q (q (q (w 0x202c40888010b92 0x115c08e83d28237 0x8d4305893a823b 0x2d403781588243) (w 0x8dc14f82848247 0x43400781ea824b 0x3e01a80490662 0xa4c11b857b0841)) (q (w 0x131c05a802901aa 0x20f429181a90a3e 0x20ec42087f9106e 0x8d44db824b0db2) (w 0x15ec2908170821b 0xd3c5f4846d0dba 0x14e403b804f123e 0x14f401480c90a6e))) (q (q (w 0x8242f180b502b2 0x1fb46aa88af042a 0x6a40d381a10552 0x2e4307817719f6) (w 0x1bac10f870f0d06 0x7d411a89b70496 0x45c27f829280ef 0x48c01480d50432)) (q (w 0x2e430780b50656 0x8d43058125136e 0x842094c34102f2 0x8fc06a812d8526) (w 0xaa448381b50512 0x226c45988af19e6 0x325c03b81250252 0x8d4305824b11b6)))) (q (q (q (w 0x27dc26b407783ea 0x4be104803e824b 0x15ec33080f90ac9 0x3e61498005078a) (w 0x2d4014801f06e2 0x8d44db821f0d06 0x146440581e30f46 0x201409785150a3e)) (q (w 0x92c36c849f0462 0x203c40581251012 0x4340fa80771012 0x1b7203bc1f5001e) (w 0x2d40f18d33069e 0x325c60784c7036a 0x1eac41e8a170352 0x92c36c883b0ff2))) (q (q (w 0x4be0d48128824b 0x3643b98db5004d 0x33cc06cc0b5079a 0x25ea097cc97025e) (w 0x101c0d583b905ce 0x92c46d821109ae 0x34cc1ba82fc8267 0x8540998209057e)) (q (w 0x82c04c810b0432 0x127c4058085016a 0x171409787a31012 0x49412586d90b42) (w 0x7d400780770b42 0x183c6dc8122801f 0x1de12588db0172 0x48e11b82a30509))))) (q (q (q (q (w 0xabc0d284ff0315 0x78c0ed84f71ba6 0xd0403b802901aa 0x1b6446d80b51b72) (w 0x6a409189b70496 0x4960fa82350c16 0x6fc0f182b71241 0xcac1a0802901aa)) (q (w 0x145411a89b7016a 0x4be12586d90352 0x4943e881011172 0xcb4202412583ea) (w 0x148436e86e30d4e 0x5c421984250712 0x68414082831496 0x3542bb821f0e1e))) (q (q (w 0xab40df8170826b 0x48c10782110526 0x56401480d5026a 0x2e430780b51622) (w 0x92c46d821f0e1e 0x1f1411a89b70c16 0x22d42bb88af1136 0x48e0fa81251166)) (q (w 0x1c740d883bf0141 0x28605180f304ca 0x2840d5801f057d 0x183c05a81590216) (w 0x26dc2b2871b0172 0x92c36c8257046a 0x202c050c21f0e1e 0x204424f880f195e)))) (q (q (q (w 0x1e8c402880901fe 0x7d411a89b70246 0x13dc09740a3801e 0x92c46d8db900ee) (w 0x155a03bc1f50b42 0xd84234874d14f2 0x146c14e82dd0a46 0x11441e585bb0b7e)) (q (w 0x3240138773090a 0x2d45888cf30186 0x1b6405c860f01b2 0x226c3e281f50496) (w 0x366051800f00ee 0xccc2be81090ac9 0x8d44db880503de 0x6fc15b84ea81ff))) (q (q (w 0x45c107801f0706 0xc642344109857e 0x1fe414e803f1626 0x127459183970b82) (w 0x4240d580ff055e 0x2d40ac80290216 0x204440287a30b42 0x2e430782310082)) (q (w 0x8d44db824b11b6 0x364405849f1012 0x3e0fa800f0146 0xcd2020ca1d0495) (w 0x6841c5408d811a 0x83c05a81db03c6 0x28e12588db0082 0x226c3e2826103ea))))))) (q (q (q (q (q (q (w 0x1e540af82bc81b3 0x9c3b98119090a 0x56406180c9069e 0x2e430780b51622) (w 0x2b943a680ff8f8a 0x84c043883b06c2 0x3c130812301b2 0x22bc44d87c503ea)) (q (w 0x1f1413080a2810f 0x25403540a39136 0x3fc1a788b30232 0x8543a680b502b2) (w 0x20ec1b08ae50432 0x17140518213011a 0x1f1444d88af010e 0x2e4307800f04c2))) (q (q (w 0x21e0fa821f0d06 0x23403b81290219 0x21c0d4832b0426 0xcca03bc1f5001e) (w 0x2d40f181db0052 0x92c46d8041041e 0x20141308235136e 0x1462020c80b1012)) (q (w 0x42c1578333003e 0x183c05a81590052 0x26dc12586d90172 0x1fe410a8b13046a) (w 0x202c0208213011a 0x1e8c4028809093e 0x3c13081f500ee 0x5ac07b400f814e)))) (q (q (q (w 0x106045820e8053 0x1de14f82810259 0xcb2043c4570d7d 0x1cea045c18b01aa) (w 0x2b1c103408d86c2 0x25611886870416 0x2d2015c02b0061 0x7ea02bc23100ae)) (q (w 0x264407640a3958e 0xf12053c2b11ab2 0x26409382b7027a 0xacc18b81d481b3) (w 0xf5c08f84ec81db 0x3de5a18b850736 0x75c00081af0421 0x9ec250803100da))) (q (q (w 0x1b605082c08003 0x1aa402981df00e1 0x1415b82d10466 0x67c0d580e50536) (w 0x30c04c810b0212 0x2141db8657136e 0x285c1188235016a 0x20dc41e88351076)) (q (w 0x162d080030f56 0xf41a384cf0409 0x1c3cb81190676 0xedc06380d9110a) (w 0x227c4498775115e 0xd62029c0b90d46 0xf4150820507b6 0x1c3ca81190676))))) (q (q (q (q (w 0xedc06380d91106 0x422003c8910ee6 0x13dc08581330412 0x8c432b8db90132) (w 0xf444d8006807b 0x9ec21d801700a6 0x30c04285c50b42 0x8c432b8db9016a)) (q (w 0x35c01d802e800f 0x21d445783b706e2 0x1adc351860f1126 0x84201dc0990172) (w 0xb44072819f0222 0xf443987b10ee6 0x2d42e285a10076 0x21408a80b90c1e))) (q (q (w 0x14e11886571b72 0x14c44d803d113d 0x2d40428215000e 0x142e285a100ae) (w 0x392003c1f5001e 0x10c03d819f059e 0x2640858a210212 0x2d404286570186)) (q (w 0x20f441d8a170462 0x2c2d080030f56 0x2f42a4855c80a7 0xb3c2938e0b02ea) (w 0x30c510804300f6 0x7d402b80b50426 0x325c0298c970016 0x1e007800703ea)))) (q (q (q (w 0x2e436781c1014d 0x220c00087948017 0xdac312864706be 0x1dcc00b887301ba) (w 0x22d445788910016 0x2e4367860f1136 0x21405a80990186 0x36e402b8219042a)) (q (w 0x1dd2000c2310cae 0x2e45d88930016 0xc64066810b0665 0x264005803d09ee) (w 0x195c6dc8219042a 0x3ca038c4690462 0x2ec3b7810b018e 0x26dc27e8189113e))) (q (q (w 0x422050c099046a 0xa7408580e5033e 0x284005807109ee 0x2d404c85a104f6) (w 0x15c10c8215010a 0x2e11886571b72 0x2ec20e82d90075 0x3941198043033e)) (q (w 0x2c00b82d10072 0x26dc0618db90002 0x2d40428657140a 0x4b2000c231046a) (w 0x864572863b035e 0x600080048017 0xa6c2be82330841 0x264084819f0666)))))) (q (q (q (q (q (w 0x21432b80c30216 0x14c0f78231016a 0x20f441d8a171086 0x168400187ab106e) (w 0x12d424380ac800b 0x172444187d3152a 0x1d341f8818d0f2a 0xf3a00bc8b5115e)) (q (w 0x11f454a845307ae 0xbc20087968073 0x1d3c1b880d7031a 0x26405c86a310ea) (w 0x195c6dc80b5010a 0x135a017c1f50462 0x159410484690b9e 0x39414d829d0466))) (q (q (w 0xf40858109033e 0x5c01c802f09ee 0x26410a821b1b72 0x195c4db80c3022a) (w 0x8d405a808500ae 0x142d080030462 0x7d4003800103ea 0x12fc0434001801e)) (q (w 0x210c41985810746 0x8442998564800b 0x7c00e806307aa 0x1e572800b0cbe) (w 0x1a005c05b0421 0x8d44db80b90d46 0x1e11886571b72 0x5e04d809d0865)))) (q (q (q (w 0x8cc17185790841 0x1f7400d804905ce 0x20dc3d58701076e 0xc05c86cf1082) (w 0x59c07b8830803b 0x7c08884c8803f 0x2644f6801d106a 0x8ec08586a3022a)) (q (w 0x285c05c80b5010a 0xc41d8843107a 0x20f450b806c803b 0x20ec420801d0aee) (w 0xc13d87ab106e 0x7600081f5001e 0x362bd85790019 0x22cc13482150079))) (q (q (w 0x21405a88a71172 0x7e11886571b72 0x2ec219800d00ad 0x12425a823307ea) (w 0x2e436783b70fba 0x195c6dc8235136e 0xbe04281150462 0xccc1498375057d)) (q (w 0x3b410a82190266 0x156c3c782690216 0xbc44688931122 0x195c6dc86870056) (w 0x2d404280990462 0x1a4441402b803e 0x9a4006802301b2 0x6c02482330176))))) (q (q (q (q (w 0x9ec02c83b70fba 0x8d44db80b90d9e 0x8c432b8db9016a 0x5fa006c085022a) (w 0x224c448887d0222 0x8ec4f6802b001a 0x3600f8085022a 0x12dc217839b0cf5)) (q (w 0x1ebc0b384b5073e 0x1d3456587948037 0x226c44183610802 0x8e11886571b72) (w 0x3ac22884470bc1 0xd8c25282c08057 0xbe43a886b09ee 0xbc01683ed0255))) (q (q (w 0x7d46dc821f0e1e 0x21aa017c2310cae 0x221201cc875168a 0xb45a180d70226) (w 0x182437b8af30072 0x864017857b1626 0x1a8c1b08269042a 0x36e411d89ed0172)) (q (w 0x21404c82310cae 0x25c25781f5016a 0x1ebc00d80230056 0x1a8c00180d1001a) (w 0x30c11a89b70172 0x7c0428115016a 0xdd407c400d83ea 0x4cc10482bf0026)))) (q (q (q (w 0x13dc10a82190216 0x22d445588bb04d2 0x36e404c801f001a 0x1a1c13d80b5010a) (w 0x8d44db82310cae 0x74000800f03ea 0x109c27185f4801b 0x18c4e7840506a2)) (q (w 0x2c4c57286490cbe 0x36e413482150432 0x4e3438ac70cae 0x2b94199863d0015) (w 0x195c6dc8269042a 0x10f428781548017 0x84403189cf0aca 0x49c026865f0026))) (q (q (w 0x564134800b15ca 0x1c3c32b80b90c1e 0x2b1c11a89b7043e 0x2d400b82310d0e) (w 0x159403f84688017 0xabc2be83190cc6 0x85408481ab0666 0x22cc08082690216)) (q (w 0x8d44db88a71172 0x26411886571b72 0x9a2009c0b5010a 0x36e444d88af000e) (w 0x21404c82310cae 0x13dc0364007816a 0x8c432b8db90016 0x6ac079400b8aee))))))))) (q (q (q (q (q (q (q (w 0x227c05d8c750216 0x1c00584ff09fa 0x2640098577158e 0x1a1c05a80851b72) (w 0x26dc50282310cae 0x400e800d046a 0x6007827b03ea 0x1e07081950061)) (q (w 0x1e0c40080ab1015 0x45406f400b9006 0x2002006c00102b2 0x3c401287830802) (w 0xe8410a8020801f 0x36246800c8027 0x5e3b183cd0ff1 0xa4a00dc0010629))) (q (q (w 0x11a41a0812104ca 0x1dcc3ba8ccb036a 0x33c06480d50ede 0x1b440478c97016a) (w 0x6c1c981f50002 0x40c05a401d802e 0x1d7c40180251002 0x76000801d003f)) (q (w 0x85410c80770041 0x1dd4118820b0cae 0x33b43b787590ef6 0x2d406780c901aa) (w 0x400f81f50002 0x5e12e8017003a 0x3c00ec07d0169 0x46a007c0170002)))) (q (q (q (w 0x97200bc02501e2 0x612007c00d001e 0x8cc0d68a550186 0x178c2f080db0a92) (w 0x7e0008c97041a 0x32a010c0010335 0xa9403b402380de 0x33ec00988c08057)) (q (w 0x40fa88a70fa2 0x4840a1880e805b 0x6b447d829d08ae 0x15d406d83350466) (w 0x178464b870f0aaa 0x7d456c821f0bc6 0x3c00080c10006 0xcd4116807a805f))) (q (q (w 0xb5461785b717d6 0x15400180ef016e 0x21c561403181d2 0x1dec3b684bf0746) (w 0x2d406180c900c2 0x401780030062 0x97400780110da2 0xc00e800f0006)) (q (w 0xc0624011801e 0x941d280268063 0xc40480311002 0x200c010825c8063) (w 0xc008875f0062 0xeaa008c001001e 0x1db40308031876e 0x36e401b876f0ef2))))) (q (q (q (q (w 0x1b3446d8ceb0192 0x410f824b016a 0x7d400780030da2 0x760078003003a) (w 0x5c40080c51005 0x1d7c05a8ceb004a 0x440178001003a 0x2b8a007c00f0006)) (q (w 0x462f1801f0aaa 0x1fe200bc3650e75 0x8c05a401d8452 0x20cc421801d004e) (w 0x1eac3fc88351076 0x5ec07d402383ea 0x6a41bb890709fe 0x25436783de805f))) (q (q (w 0x200c40788110906 0x6201cc7a3100a 0x66007800108fe 0x1cca01dc2a919f5) (w 0x1d1447980af0c86 0x3bc00a8082807b 0x56000800f07de 0x5201ac2f10069)) (q (w 0x2022021c09f0da2 0x96012802700be 0x2ec2021c0010086 0xebc0b68075090a) (w 0x1e40078c970586 0x30c00240498002 0x1641a8023016a 0x22144dc802b0025)))) (q (q (q (w 0x20408284a90f72 0x33c06a845107ea 0x236c00080b50186 0x3c24281f50496) (w 0xf4a011c6d10092 0x26bc011887d133a 0x3c24286d10092 0x1360a283d48047)) (q (w 0x220c05280510681 0x14625f808507aa 0x36e4572804f069d 0x236c042820b07aa) (w 0x414135824b124a 0x114c1b4804d00a2 0x2d406180cf01aa 0x87c341800f090a))) (q (q (w 0x1240fa824b124a 0x354015404d8da2 0x2fcc05a8013019e 0x22343de88991126) (w 0x236c0118141009a 0xe64125897312b2 0x1b440008049000a 0x1604f804303ea)) (q (w 0x127408d811514f1 0x20040078db50196 0x4e408800100f2 0x4c011c0bf004d) (w 0x20143d183610e76 0x1b4440481f51002 0x1fe4401801b1016 0xa3a002c043000a)))))) (q (q (q (q (q (w 0x1b3441b87ab0062 0x20d44208833043e 0xae06180fc8027 0x8cc00080ef026e) (w 0xc60fa883b0352 0x7d409b803b14a9 0x1b4400080b70466 0x410680ef0056)) (q (w 0x83405b80310da2 0x27c00286d10002 0xac00080248057 0x11041b7833c804b) (w 0x22401f83f51626 0x1adc3418783158e 0x87c1188ac10e0a 0x204440489570172))) (q (q (w 0x20143fc8803101e 0xdc01382290f46 0x7d43688001004a 0x140094025800a) (w 0x13840434013804a 0x222403383a304b6 0x30c45387d11172 0xac154801e8057)) (q (w 0x1ac0da80fa803f 0x225c3df80f5120e 0x1ef4449889117e6 0x33c64b801f111a) (w 0x182c10f8683016a 0x7d412588db046a 0x27c3688001011e 0x7e01280050026)))) (q (q (q (w 0x2d41d1805d01b1 0x249440287a302b2 0x2004405843b0496 0x120c30780231012) (w 0x200c40588011012 0x22a00fc025003e 0x3d4065826b054a 0x2224032802d016a)) (q (w 0x1f4444b88b91182 0x87c34188a71166 0x9c0fa824b11b6 0x28c45a40238452) (w 0x226c3e2888300e6 0x7d2015c21f0d06 0xb63058001005e 0x354016802b1121))) (q (q (w 0x85410c80b5019e 0x9c0118d5500d6 0xe644ac80130452 0x7c11a821f0d06) (w 0x4e00281f5004a 0x7c00980390ff1 0x16006800503ea 0x13b2009c14b001d)) (q (w 0x423f80ef0262 0x74013401f801e 0x1e8c402808c803b 0x1e8c40280168047) (w 0x9c00e8229002f 0x20ca012c23103ea 0x39a015c7871792 0x3d406789070432))))) (q (q (q (q (w 0x1d3c3998d5501da 0xf447987350e92 0x1a0c00087530e9a 0x236c11a860b043e) (w 0x120c307802b0496 0x1040ad402d83ea 0x92c46d802d0436 0x7d4241860f0056)) (q (w 0x9400f802b002e 0x6c24182310c1e 0x4c007814d03ea 0x5340074013800a) (w 0x6e0128017800a 0x1b4400e8255020d 0x400780050922 0x260008008803b))) (q (q (w 0x2401382290045 0x7400b81f5000a 0x43c01080048013 0x6a004c0050012) (w 0x1b440098001006e 0x6400240098012 0x340028009021e 0x40238034800b)) (q (w 0x112004c0050182 0x2405b80fd01c6 0x4106800f01de 0x2a004c0050182) (w 0x1cec40080d304de 0x4464b89731006 0xc36880090476 0x30400780290b8a)))) (q (q (q (w 0x4741024009800a 0x2e3a387450e66 0x360028de5001d 0x140078161000d) (w 0x200c1698808800f 0x2e430786a31622 0x340018015004e 0xca006c0050da2)) (q (w 0x1b34003860f1622 0xdc013821f0172 0x2400086d1001a 0x2c2000c0050006) (w 0x5ac58d8bbb1772 0x1e5ab800f000a 0x12006c99d0109 0x2a003c001000e))) (q (q (w 0x2a44d7800d0122 0x183c0038159022a 0x3c00480010172 0xb4c4014001800a) (w 0x40138b11058e 0x2e430786a3016a 0x600380050006 0x14000804b001d)) (q (w 0x2001c34d0003 0xd2c00040058692 0x2cc05a40078126 0x40028003108e) (w 0xe8c10e88588007 0x217400180071096 0x2 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h59 h61 h79 h94 h95 h110 h119 h120 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2576532 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4040,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1114 82),Z2080,Z3323⟩,⟨⟨Z366,Z4126,Z366,Z366⟩,Z1349,Z2257,Z3613⟩,⟨Z604,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3839⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2989,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R Z113 u7 7),Z4058,(R Z113 u7 7),(R Z113 u7 7)⟩,(R Z1205 u56 56),Z2116,Z3434⟩,⟨⟨(R u1 Z424 1),(R Z4144 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1397,Z2276,Z3684⟩,⟨(R u15 Z630 15),Z1525,(R Z2670 u56 56),Z3880⟩,⟨Z922,Z1860,Z3071,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,Z1254,(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨⟨(R Z510 u66 66),Z4167,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1421,Z2333,Z3739⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2762,Z3905⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),Z4002⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4098,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,Z2230,Z3559⟩,⟨Z546,Z1441,Z2446,Z3795⟩,⟨Z815,(R u98 Z1739 98),Z2921,Z3924⟩,⟨Z1038,Z2026,(R (R (R (R Z3226 u94 94) u110 110) u125 125) u128 128),(R Z4021 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,Z2089,Z3328⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,(R (R Z1366 u31 31) u59 59),Z2262,Z3620⟩,⟨Z612,Z1503,(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u18 Z898 18),(R u34 Z1813 34),Z2994,Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1224 120),(R u34 Z2125 34),Z3456⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1401,(R (R Z2297 u47 47) u61 61),Z3703⟩,⟨(R u15 Z634 15),(R Z1628 u31 31),(R u120 Z2692 120),Z3884⟩,⟨Z935,Z1872,(R Z3092 u59 59),Z3986⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4083,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1262,Z2198,Z3517⟩,⟨(R u15 Z518 15),Z1426,Z2338,Z3749⟩,⟨(R Z718 u94 94),(R u98 (R u65 Z1689 65) 98),(R u120 Z2793 120),Z3910⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z3191,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z261,Z4102,Z261,Z261⟩,(R u18 Z1299 18),Z2236,Z3575⟩,⟨Z558,Z1447,(R (R Z2460 u16 16) u47 47),Z3805⟩,⟨Z819,Z1746,(R (R Z2938 u59 59) u61 61),Z3929⟩,⟨Z1057,(R u120 Z2053 120),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4026 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4049,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2102,Z3339⟩,⟨⟨Z404,(R Z4135 u115 115),Z404,Z404⟩,Z1381,Z2268,Z3637⟩,⟨Z616,Z1508,Z2610,Z3860⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z3003,Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1228 120),(R u98 Z2151 98),Z3464⟩,⟨⟨(R u65 Z449 65),(R Z4155 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1406,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3718⟩,⟨Z652,Z1649,Z2710,Z3895⟩,⟨Z951,(R (R Z1901 u103 103) u117 117),(R Z3096 u59 59),Z3991⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4088,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3539⟩,⟨(R u15 Z525 15),Z1430,Z2343,Z3763⟩,⟨(R (R Z722 u94 94) u110 110),(R u34 Z1723 34),(R u120 (R u119 Z2886 119) 120),Z3915⟩,⟨(R u82 Z1010 82),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3196,Z4013⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R u82 Z1322 82),Z2242,Z3582⟩,⟨Z565,Z1464,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3810⟩,⟨Z823,(R u39 Z1763 39),(R Z2963 u125 125),Z3933⟩,⟨(R u18 Z1077 18),(R u120 Z2057 120),(R u63 Z3270 63),(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4054,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1187,Z2111,Z3372⟩,⟨⟨(R u1 Z417 1),Z4140,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1392 u95 95) u123 123),Z2272,Z3670⟩,⟨(R u15 Z620 15),Z1513,(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R u82 Z912 82),Z1850,Z3013,Z3958⟩⟩,⟨⟨⟨Z172,Z4072,Z172,Z172⟩,Z1242,(R u98 Z2163 98),Z3489⟩,⟨⟨Z486,(R Z4160 u117 117),Z486,Z486⟩,Z1412,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z664,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),(R Z3900 u87 87)⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z3117,Z3997⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4092 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1282,Z2224,Z3545⟩,⟨(R u15 Z531 15),Z1437,Z2349,Z3789⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1732 98),(R u120 (R u119 Z2892 119) 120),Z3920⟩,⟨Z1025,(R u39 Z2013 39),(R Z3201 u61 61),(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4122,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R Z1337 u94 94),Z2253,Z3594⟩,⟨(R Z588 u16 16),(R (R Z1473 u31 31) u61 61),(R (R Z2537 u115 115) u117 117),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,Z2968,Z3938⟩,⟨(R u18 Z1089 18),Z2067,Z3317,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4041,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1115 82),Z2083,Z3324⟩,⟨⟨(R (R Z374 u7 7) u16 16),(R Z4127 u115 115),(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,Z1355,Z2258,Z3614⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2990,Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4059 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1208 u56 56),Z2117,Z3445⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1398,Z2281,Z3686⟩,⟨(R u15 Z631 15),Z1606,(R Z2673 u56 56),Z3881⟩,⟨Z924,(R u39 Z1866 39),Z3085,Z3983⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4078,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1256,(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨Z512,Z1423,Z2335,Z3741⟩,⟨(R Z692 u16 16),(R u34 (R u1 Z1666 1) 34),Z2763,Z3907⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R Z3123 u128 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1290 18),Z2231,Z3560⟩,⟨Z547,Z1442,(R Z2456 u47 47),Z3799⟩,⟨Z816,(R u98 Z1740 98),(R (R Z2933 u59 59) u61 61),Z3925⟩,⟨Z1039,Z2029,(R (R (R (R Z3227 u94 94) u110 110) u125 125) u128 128),(R Z4023 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4045 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1151 u31 31) u55 55),Z2091,Z3333⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3632⟩,⟨Z613,Z1504,(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2995,Z3950⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,(R u34 Z2131 34),Z3460⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,(R (R Z2299 u47 47) u61 61),Z3704⟩,⟨Z637,(R (R Z1629 u16 16) u31 31),(R Z2697 u115 115),Z3885⟩,⟨Z936,Z1877,(R Z3093 u59 59),Z3987⟩⟩,⟨⟨⟨Z194,Z4084,Z194,Z194⟩,Z1265,Z2200,Z3524⟩,⟨(R u15 Z519 15),Z1427,Z2339,Z3756⟩,⟨(R Z719 u110 110),(R u98 (R u65 Z1692 65) 98),(R u120 Z2794 120),Z3911⟩,⟨(R u82 Z1007 82),(R Z1955 u110 110),Z3192,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4114,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1303 18),Z2239,Z3577⟩,⟨(R Z559 u79 79),Z1452,Z2479,Z3806⟩,⟨Z820,(R u39 Z1751 39),Z2948,Z3930⟩,⟨(R (R Z1072 u87 87) u117 117),(R u120 Z2054 120),(R u63 Z3265 63),(R Z4027 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4050,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,Z2103,Z3341⟩,⟨⟨Z405,(R Z4136 u117 117),Z405,Z405⟩,(R Z1388 u95 95),Z2269,Z3639⟩,⟨Z617,Z1509,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z3004,Z3954⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,Z1235,(R u98 Z2152 98),Z3465⟩,⟨⟨(R u65 Z450 65),(R Z4156 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1407,(R (R Z2324 u110 110) u111 111),Z3719⟩,⟨Z653,(R (R Z1653 u94 94) u95 95),Z2719,Z3896⟩,⟨(R (R Z966 u87 87) u115 115),Z1905,Z3111,Z3992⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4089,(R Z218 u7 7),(R Z218 u7 7)⟩,Z1274,(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨Z528,Z1432,Z2344,Z3764⟩,⟨(R (R Z723 u94 94) u110 110),(R u34 Z1726 34),(R u120 (R u119 Z2888 119) 120),Z3916⟩,⟨(R u82 Z1011 82),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R Z3198 u61 61),Z4014⟩⟩,⟨⟨⟨Z288,(R Z4118 u115 115),Z288,Z288⟩,(R u82 Z1323 82),Z2243,Z3589⟩,⟨Z573,(R (R Z1469 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3813⟩,⟨(R Z825 u79 79),(R u39 Z1764 39),(R (R Z2964 u123 123) u125 125),(R Z3934 u115 115)⟩,⟨(R u18 Z1081 18),(R Z2059 u103 103),(R u63 Z3271 63),(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4055,Z88,Z88⟩,Z1190,Z2112,Z3397⟩,⟨⟨(R u1 Z420 1),(R Z4141 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u95 95) u123 123),Z2273,Z3680⟩,⟨(R u15 Z621 15),Z1515,Z2647,Z3873⟩,⟨(R u82 Z914 82),Z1852,Z3015,Z3959⟩⟩,⟨⟨⟨Z175,(R Z4073 u115 115),Z175,Z175⟩,Z1247,Z2170,Z3491⟩,⟨⟨Z497,(R Z4161 u117 117),Z497,Z497⟩,Z1413,Z2330,Z3733⟩,⟨(R Z665 u79 79),(R (R Z1657 u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),(R (R Z3118 u123 123) u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4093 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1283,Z2226,Z3546⟩,⟨Z532,Z1438,Z2351,Z3792⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1735 98),(R u120 Z2897 120),Z3921⟩,⟨Z1027,(R u39 Z2016 39),(R Z3202 u61 61),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4123,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,Z1341,Z2254,Z3595⟩,⟨(R Z590 u16 16),Z1490,Z2541,Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u103 103) u115 115),Z2969,Z3939⟩,⟨(R u18 Z1094 18),Z2070,Z3318,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4042,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),Z2086,Z3325⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R Z4128 u117 117),(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,(R (R Z1363 u31 31) u59 59),Z2259,Z3615⟩,⟨Z607,Z1501,(R u98 (R u82 Z2577 82) 98),Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2991,Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4060 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,(R u34 Z2119 34),Z3449⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1399,Z2283,Z3688⟩,⟨(R u15 Z632 15),Z1617,(R u120 Z2690 120),Z3882⟩,⟨Z926,(R u39 Z1867 39),Z3086,Z3984⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4081,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1259,(R (R Z2195 u47 47) u59 59),Z3500⟩,⟨(R u15 Z513 15),Z1424,Z2336,Z3742⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1668 1) 34),(R Z2776 u56 56),Z3908⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z3177,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z244,Z4100,Z244,Z244⟩,(R u18 Z1293 18),Z2233,Z3561⟩,⟨Z548,Z1444,(R (R Z2458 u16 16) u47 47),Z3800⟩,⟨Z817,(R u98 Z1742 98),(R (R Z2934 u59 59) u61 61),Z3926⟩,⟨Z1043,(R u120 Z2051 120),(R (R (R Z3228 u94 94) u110 110) u125 125),(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2093,Z3335⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,Z1369,Z2266,Z3633⟩,⟨Z614,Z1506,Z2597,Z3854⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2997,Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1226 120),(R u34 Z2134 34),Z3462⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,(R (R Z2300 u47 47) u61 61),Z3706⟩,⟨Z643,(R (R Z1630 u16 16) u31 31),Z2706,Z3886⟩,⟨Z937,Z1887,(R Z3094 u59 59),Z3988⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1267,(R (R Z2217 u111 111) u123 123),Z3536⟩,⟨Z522,Z1428,Z2341,Z3758⟩,⟨(R (R Z720 u94 94) u110 110),(R u98 (R u65 Z1694 65) 98),(R u120 Z2795 120),(R Z3912 u115 115)⟩,⟨(R u82 Z1008 82),(R u39 Z1959 39),Z3194,Z4011⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,(R u18 Z1306 18),Z2240,Z3578⟩,⟨(R Z560 u79 79),Z1453,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3808⟩,⟨Z821,(R u39 Z1752 39),(R (R Z2959 u123 123) u125 125),Z3931⟩,⟨(R (R Z1075 u87 87) u117 117),Z2055,(R u63 Z3267 63),(R (R Z4028 u87 87) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1184,Z2106,Z3349⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R (R Z1389 u95 95) u123 123),Z2270,Z3641⟩,⟨Z618,Z1510,(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z3010,(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z146,Z4070,Z146,Z146⟩,Z1236,(R u98 Z2157 98),Z3467⟩,⟨⟨(R u65 Z452 65),(R Z4157 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1410,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3721⟩,⟨Z654,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3898⟩,⟨Z970,(R u34 Z1906 34),Z3112,Z3995⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4090,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨(R u15 Z529 15),Z1433,Z2345,Z3786⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u34 (R Z1729 u2 2) 34),(R u120 (R u119 Z2889 119) 120),Z3917⟩,⟨Z1021,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R Z3199 u61 61),Z4015⟩⟩,⟨⟨⟨Z293,(R Z4119 u117 117),Z293,Z293⟩,(R u82 Z1329 82),Z2250,Z3591⟩,⟨Z585,(R (R Z1470 u31 31) u61 61),Z2488,Z3816⟩,⟨Z830,(R u39 Z1765 39),Z2965,(R Z3935 u117 117)⟩,⟨(R u18 Z1083 18),Z2064,(R u63 Z3274 63),(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,Z2114,Z3424⟩,⟨⟨(R u1 Z421 1),(R Z4142 u115 115),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,Z2274,Z3682⟩,⟨(R u15 Z622 15),Z1516,Z2655,Z3874⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1854 39),Z3016,Z3960⟩⟩,⟨⟨⟨Z184,(R Z4074 u117 117),Z184,Z184⟩,Z1248,Z2174,Z3493⟩,⟨⟨Z498,Z4165,Z498,Z498⟩,Z1414,Z2331,Z3735⟩,⟨(R Z666 u79 79),(R (R Z1658 u94 94) u128 128),Z2753,Z3902⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4094 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1285,Z2228,Z3547⟩,⟨Z536,Z1439,Z2354,Z3793⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z1736 98),(R (R u120 Z2911 120) u128 128),(R Z3922 u87 87)⟩,⟨Z1032,(R u39 Z2018 39),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4124,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1343,Z2255,Z3596⟩,⟨Z594,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2972,Z3941⟩,⟨(R u82 Z1103 82),Z2076,Z3319,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4043,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1126 u94 94),Z2088,Z3327⟩,⟨⟨Z383,Z4130,Z383,Z383⟩,(R (R Z1364 u31 31) u59 59),Z2261,Z3619⟩,⟨Z611,Z1502,(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R u18 Z894 18),(R u34 Z1811 34),Z2992,Z3946⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u120 Z1223 120),(R u34 Z2122 34),Z3452⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1400,Z2285,Z3697⟩,⟨(R u15 Z633 15),Z1619,(R u120 Z2691 120),Z3883⟩,⟨Z934,(R u39 Z1868 39),Z3087,Z3985⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4082,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1260,(R (R Z2196 u47 47) u59 59),Z3506⟩,⟨(R u15 Z517 15),Z1425,Z2337,Z3745⟩,⟨Z702,(R u34 (R u1 Z1669 1) 34),(R Z2779 u56 56),Z3909⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z3188,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z249,Z4101,Z249,Z249⟩,(R u18 Z1297 18),Z2235,Z3574⟩,⟨Z554,Z1446,(R (R Z2459 u16 16) u47 47),Z3803⟩,⟨Z818,(R u98 (R Z1745 u66 66) 98),(R (R Z2935 u59 59) u61 61),Z3927⟩,⟨Z1048,Z2052,(R (R (R Z3229 u94 94) u110 110) u128 128),(R Z4025 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2096,Z3337⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,Z1370,Z2267,Z3635⟩,⟨Z615,Z1507,Z2598,Z3858⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2998,Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1227 120),(R u98 Z2145 98),Z3463⟩,⟨⟨(R u65 Z447 65),(R (R Z4153 u115 115) u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,(R (R Z2302 u47 47) u61 61),Z3716⟩,⟨Z650,(R (R Z1631 u16 16) u31 31),Z2707,Z3891⟩,⟨Z941,(R (R Z1899 u103 103) u117 117),(R Z3095 u59 59),Z3990⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4086,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,(R Z2218 u111 111),Z3538⟩,⟨(R u15 Z524 15),Z1429,Z2342,Z3762⟩,⟨(R (R Z721 u94 94) u110 110),(R u98 (R u65 Z1695 65) 98),Z2799,(R Z3913 u117 117)⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3195,Z4012⟩⟩,⟨⟨⟨Z281,Z4116,Z281,Z281⟩,(R u82 Z1316 82),Z2241,Z3579⟩,⟨(R Z564 u79 79),Z1455,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3809⟩,⟨Z822,Z1754,(R (R Z2960 u123 123) u125 125),Z3932⟩,⟨Z1076,(R u120 Z2056 120),(R u63 Z3268 63),(R (R Z4029 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1185,Z2109,Z3363⟩,⟨⟨(R u1 Z415 1),Z4139,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1390 u95 95) u123 123),Z2271,Z3665⟩,⟨(R u15 Z619 15),Z1512,(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z3012,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z158,Z4071,Z158,Z158⟩,Z1239,(R u98 Z2158 98),Z3488⟩,⟨⟨Z478,(R Z4159 u117 117),Z478,Z478⟩,Z1411,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3722⟩,⟨Z663,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3899⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3113,Z3996⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4091 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1280,Z2223,Z3543⟩,⟨(R u15 Z530 15),Z1436,Z2348,Z3787⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1730 98),(R u120 (R u119 Z2891 119) 120),Z3918⟩,⟨Z1023,Z2011,(R Z3200 u61 61),Z4016⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4121,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1334 82),Z2252,Z3593⟩,⟨(R Z587 u16 16),(R (R Z1471 u31 31) u61 61),Z2499,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),Z1766,Z2966,Z3937⟩,⟨(R u18 Z1087 18),Z2065,(R Z3290 u56 56),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1199,Z2115,Z3432⟩,⟨⟨(R u1 Z423 1),(R Z4143 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1395,Z2275,Z3683⟩,⟨Z628,Z1519,Z2656,Z3875⟩,⟨Z917,(R u39 Z1855 39),Z3017,(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z185,Z4076,Z185,Z185⟩,Z1251,Z2179,Z3495⟩,⟨⟨(R Z509 u66 66),Z4166,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1415,Z2332,Z3738⟩,⟨(R Z670 u79 79),Z1659,Z2761,Z3903⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1286,Z2229,Z3553⟩,⟨Z542,Z1440,Z2435,Z3794⟩,⟨Z814,(R u98 Z1737 98),Z2912,Z3923⟩,⟨Z1037,(R u39 Z2020 39),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z353,Z4125,Z353,Z353⟩,Z1344,Z2256,Z3602⟩,⟨Z598,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2978,Z3942⟩,⟨(R u82 Z1109 82),Z2077,Z3321,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
