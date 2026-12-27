import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133052584837166) (lf 90119) (lf 90119)) (lf 129204361715851) (lf 7852466261) (lf 1056881)) (node (node (lf 112160656171146) (lf 16242221170) (lf 112160656171146) (lf 112160656171146)) (lf 7852204085) (lf 6241738779) (lf 3326259)) (node (lf 47832447000599) (lf 11658617006051033448476) (lf 1612345298024710182) (lf 3211625)) (node (lf 990895282651873420) (lf 614411) (lf 132506990543024) (lf 100065759117336))) (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417102) (lf 1540279456911376406) (lf 3547567)) (node (lf 26940249612303) (lf 1396146674501730326) (lf 6510321693) (lf 3350935)) (node (lf 118209782145171) (lf 1630403) (lf 66528037642313) (lf 3391859)) (node (lf 1297089471455625232) (lf 15906480269) (lf 16309182643) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688721) (lf 66526426882121) (lf 3424537)) (node (lf 936845489248239752) (lf 66524279021593) (lf 12987084341976047943712) (lf 3539279)) (node (lf 828746454143238280) (lf 5839069255) (lf 58830516477995) (lf 3375485)) (node (lf 30239724216359) (lf 6510223377) (lf 2039929) (lf 12215148598))) (node (node (node (lf 5033385995) (lf 133055269191766) (lf 5033385995) (lf 5033385995)) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3162407)) (node (lf 14161240211) (lf 1414163272303001626) (lf 8929278099347788546210) (lf 3318163)) (node (lf 102814874558603) (lf 5973352521) (lf 130307833233612) (lf 100065222246416)) (node (lf 3825606697) (lf 63227757764691) (lf 1990891) (lf 16107044899)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 8633913991695749628042) (lf 14295916693) (lf 8657969249)) (node (node (lf 1140973575) (lf 131956831289446) (lf 1140973575) (lf 1140973575)) (lf 16443154611) (lf 190221015138330) (lf 3473719)) (node (lf 10256777027746147745798) (lf 12685058205) (lf 127008828350631) (lf 3457387)) (node (lf 10335993998) (lf 5436448843) (lf 64329148555347) (lf 117657945423896))) (node (node (node (lf 4764917767) (lf 126456320278586) (lf 4764917767) (lf 4764917767)) (lf 97318524477583) (lf 118761685926086) (lf 3211529)) (node (lf 82209907429036952849072136) (lf 828762948696850582) (lf 123160135106764) (lf 3227973)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3277173)) (node (lf 417827) (lf 183623811153990) (lf 8121131123) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 16174686383) (lf 66526426865689) (lf 3490077)) (node (lf 3422740499) (lf 12416639129) (lf 15101296856) (lf 3408215)) (node (lf 972878684850651272) (lf 5839052807) (lf 1630361895557480490) (lf 3473789)) (node (lf 56628540137479) (lf 62127843385361) (lf 13872528070710125199448) (lf 1597603))) (node (node (node (lf 11476770955) (lf 126458870415456) (lf 11476770955) (lf 11476770955)) (lf 102816485367955) (lf 123709622493337) (lf 3244331)) (node (lf 46731190542357) (lf 12685107379) (lf 893029) (lf 3473761)) (node (lf 1286173) (lf 14564270279) (lf 70926084186193) (lf 123154966773776)) (node (lf 32438747504683) (lf 63227757748243) (lf 8658002029) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 15369420854) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 16443482325) (lf 3260675)) (node (node (lf 9731956875) (lf 133056611369066) (lf 9731956875) (lf 9731956875)) (lf 12685058197) (lf 794717) (lf 3309881)) (node (lf 10268893319) (lf 12617973936) (lf 127558852591782) (lf 3375473)) (node (lf 1228942) (lf 7315628109) (lf 1666395641519816754) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 118211594469526) (lf 3375377)) (node (lf 114908697059465) (lf 100617260679318) (lf 1843297) (lf 3211591)) (node (lf 31338296188951) (lf 1679561) (lf 136904835915977) (lf 3375481)) (node (lf 1466531) (lf 1712209) (lf 8121131093) (lf 126454307012636))) (node (node (node (lf 109960827576454) (lf 16643981379) (lf 109960827576454) (lf 109960827576454)) (lf 1466419) (lf 66526426767385) (lf 3293473)) (node (lf 5570453523) (lf 136901614280857) (lf 1859683) (lf 3539287)) (node (lf 1946378251) (lf 127008023060679) (lf 1941613) (lf 3441023)) (node (lf 127005875364007) (lf 132505178579089) (lf 136905641238745) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (lf 8929061901273753084066) (lf 136904298930329) (lf 3408175)) (node (lf 99516339658901) (lf 12550758555) (lf 1941733) (lf 3260771)) (node (lf 85837127663781805736280076) (lf 15638077641) (lf 13577380161132188794928) (lf 128652524994576)) (node (lf 32438747488267) (lf 118211795902611) (lf 7852499005) (lf 13087653934)))) (node (node (node (node (lf 1597587) (lf 133053121708086) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 48934106587207) (lf 3350935)) (node (node (lf 11745222795) (lf 136355683172466) (lf 11745222795) (lf 11745222795)) (lf 31339772698647) (lf 761933) (lf 3473723)) (node (lf 118207768879239) (lf 581699) (lf 62129454243913) (lf 3482023)) (node (lf 53328528777233) (lf 15906513101) (lf 16443662547) (lf 136349643374616))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (lf 26941189365777) (lf 48934106603545) (lf 3293461)) (node (lf 792713258540826760) (lf 31339772715033) (lf 53332287299617) (lf 3408207)) (node (lf 84628054252196339615170568) (lf 1876173) (lf 1117024664621449416) (lf 3473785)) (node (lf 1482915) (lf 6510223433) (lf 136905641320629) (lf 136349911810076))) (node (node (node (lf 1812062219) (lf 15369683030) (lf 1812062219) (lf 1812062219)) (lf 32439284424723) (lf 119311441764505) (lf 3227941)) (node (lf 10403111059) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 10537361555) (lf 1646665) (lf 7584194637) (lf 83572547584016)) (node (lf 1035923583015338118) (lf 1008921229187940496) (lf 136905574121656) (lf 15435874339))) (node (node (node (lf 9887797121271134814221) (lf 15705350250) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 3825639475) (lf 9150562459341049888920) (lf 3522863)) (node (lf 30238247673875) (lf 4094124077) (lf 57731273482279) (lf 3424615)) (node (lf 121508719730837) (lf 1663051) (lf 132507057660081) (lf 85772107743256)) (node (lf 90067113590792198824411146) (lf 1744981) (lf 1711438234930348092) (lf 15369355310))))) (node (node (node (node (node (lf 286727) (lf 136351119769646) (lf 286727) (lf 286727)) (lf 837765199679471754) (lf 7852499029) (lf 1056865)) (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 190221686292554) (lf 3359031)) (node (lf 47832446984211) (lf 12685107381) (lf 128108608643271) (lf 3309929)) (node (lf 8117414155484147122316) (lf 7181262859) (lf 132506722107568) (lf 102264782405656))) (node (node (node (lf 2617368583) (lf 123157785346106) (lf 2617368583) (lf 2617368583)) (lf 1360113478899384334) (lf 1540278906820018198) (lf 3383707)) (node (lf 44532435656719) (lf 1396146124410372118) (lf 6241820701) (lf 3547567)) (node (lf 12282159239) (lf 1663171) (lf 66528037642281) (lf 3424627)) (node (lf 1335331) (lf 5436432455) (lf 133605898215603) (lf 102265050841116))) (node (node (node (lf 13745036271623) (lf 15436636262) (lf 13745036271623) (lf 13745036271623)) (lf 62125695672337) (lf 66526426882073) (lf 3490073)) (node (lf 1204243) (lf 11511025036863824265240) (lf 123709890961617) (lf 3162451)) (node (lf 972861642219094152) (lf 6912811079) (lf 1630362445917470794) (lf 3391869)) (node (lf 56628540153895) (lf 7583965201) (lf 66528306077785) (lf 12482723875))) (node (node (node (lf 80396297311661228071944203) (lf 136353804124246) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 102816619602099) (lf 119311441666201) (lf 3309863)) (node (lf 14161436819) (lf 1414163272302936090) (lf 1876069) (lf 3375457)) (node (lf 12550627475) (lf 7047094345) (lf 131957302001868) (lf 102264245534736)) (node (lf 7046832169) (lf 7718215763) (lf 1990843) (lf 16107462768)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 14832836821) (lf 3162371)) (node (node (lf 3154255887) (lf 133056342933606) (lf 3154255887) (lf 3154255887)) (lf 12685090997) (lf 1810525) (lf 3506487)) (node (lf 10268893331) (lf 103916332548252) (lf 127558852821190) (lf 3244397)) (node (lf 10335993998) (lf 6241755211) (lf 64329148555315) (lf 123155503644696))) (node (node (node (lf 79187223900077411688054791) (lf 128655343566906) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96218744414351) (lf 972895731106496662) (lf 3227913)) (node (lf 97316511015053) (lf 101167352135846) (lf 123160135106716) (lf 3260741)) (node (lf 7896026202252887867526) (lf 1646787) (lf 108807751488355205353373736) (lf 3309941)) (node (lf 811043) (lf 183623811153934) (lf 66528306159669) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 16107724912) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849681) (lf 66526963769417) (lf 3522845)) (node (lf 5570224147) (lf 16711622839) (lf 15101296848) (lf 3424599)) (node (lf 1269787) (lf 6912794631) (lf 15906726115) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 13872528070710125199416) (lf 14362001443))) (node (node (node (lf 10403045515) (lf 128657893703776) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 136903762026649) (lf 3309867)) (node (lf 10182981059645553156114) (lf 12685107371) (lf 958565) (lf 3490145)) (node (lf 33537319477275) (lf 15638012103) (lf 62129454063665) (lf 9664503824)) (node (lf 25841543503883) (lf 7718199315) (lf 8658002013) (lf 100067235512366)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 14832803989) (lf 3285391)) (node (node (lf 96216999387275) (lf 136355146301546) (lf 96216999387275) (lf 96216999387275)) (lf 16443220149) (lf 6510321693) (lf 3359035)) (node (lf 12282175639) (lf 1540280) (lf 127008761233574) (lf 3408241)) (node (lf 10335993998) (lf 14027432139) (lf 1666395641519685682) (lf 128653061865496))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 96768768655502) (lf 1777753) (lf 3522833)) (node (lf 114910844559503) (lf 1515577) (lf 53332555800657) (lf 3293511)) (node (lf 48930482233367) (lf 1745097) (lf 136905372803273) (lf 3408249)) (node (lf 1859747) (lf 6510223437) (lf 8121131061) (lf 128653330300956))) (node (node (node (lf 109961364447366) (lf 16644595832) (lf 109961364447366) (lf 109961364447366)) (lf 32439284441139) (lf 103972048137830297449857048) (lf 3326241)) (node (lf 10134659219) (lf 16711622809) (lf 63229100089443) (lf 3178841)) (node (lf 3959660571) (lf 127008023044231) (lf 7584194667) (lf 3473791)) (node (lf 127005338427527) (lf 132506252353737) (lf 136905641107641) (lf 1876003))) (node (node (node (lf 13624369291) (lf 15435874405) (lf 13624369291) (lf 13624369291)) (lf 8929043885775664726162) (lf 136903761928345) (lf 3440943)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 2007269) (lf 3309923)) (node (lf 103914386186389) (lf 14027399305) (lf 13577380161131920359472) (lf 131951059927056)) (node (lf 58827831894059) (lf 133605092909203) (lf 7315628093) (lf 117659421818926)))) (node (node (node (node (lf 873787397950750854) (lf 136351656640566) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189316623) (lf 47834326425623) (lf 3449251)) (node (lf 11745222791) (lf 30239992635415) (lf 761885) (lf 3506491)) (node (lf 118209782161559) (lf 614467) (lf 62129454243881) (lf 3506545)) (node (lf 53328528744465) (lf 14027432077) (lf 16443662515) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 1876035) (lf 11208417415) (lf 11208417415)) (lf 62125695688749) (lf 53332287348809) (lf 3162391)) (node (lf 936828446616682632) (lf 66524279136297) (lf 12987084341976316444752) (lf 3440975)) (node (lf 84628054252200188107210760) (lf 1876181) (lf 1925227) (lf 3506553)) (node (lf 1876149) (lf 7583965257) (lf 136905641074869) (lf 11677319203))) (node (node (node (lf 2885804043) (lf 126458199326806) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 123709622509769) (lf 3260709)) (node (lf 12013723795) (lf 33539064422427) (lf 133606435250403) (lf 3473755)) (node (lf 10537361547) (lf 5436416071) (lf 7584194605) (lf 85771570872336)) (node (lf 1035927981061849222) (lf 1080978823225868432) (lf 136905573990584) (lf 15436374118))) (node (node (node (lf 86321394720907) (lf 16107044965) (lf 86321394720907) (lf 86321394720907)) (lf 4094074931) (lf 9150593986187708924056) (lf 3162419)) (node (lf 47830433718291) (lf 4094124061) (lf 1612345848116297798) (lf 3457383)) (node (lf 846763051944411276) (lf 630859) (lf 132506789224625) (lf 10200834072)) (node (lf 90068884478223274941366282) (lf 5973385299) (lf 1711438234393477180) (lf 126455514972206))))) (node (node (node (node (node (lf 548871) (lf 102266795671606) (lf 548871) (lf 548871)) (lf 1053937981793255562) (lf 14564368595) (lf 8658034801)) (node (node (lf 1140973579) (lf 16644874360) (lf 1140973579) (lf 1140973579)) (lf 12685058227) (lf 190221686292506) (lf 3408183)) (node (lf 47832446984199) (lf 12685107357) (lf 128108608643239) (lf 3342697)) (node (lf 990895282651824268) (lf 112163810721930) (lf 1085497268139327664) (lf 10201096216))) (node (node (node (lf 4764852231) (lf 12483076154) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 119311441748119) (lf 3424519)) (node (lf 44533509529617) (lf 101717107957911) (lf 123709890928797) (lf 3178821)) (node (lf 14429642887) (lf 1728707) (lf 66527500509225) (lf 3506547)) (node (lf 319523) (lf 5436432399) (lf 1099011914909499570) (lf 10469531676))) (node (node (node (lf 40133852209159) (lf 15704342595) (lf 40133852209159) (lf 40133852209159)) (lf 62125695639569) (lf 66526963769429) (lf 3522841)) (node (lf 3422724115) (lf 12416639157) (lf 123709823844560) (lf 3342675)) (node (lf 972878684850667668) (lf 4899528711) (lf 1630362445917470762) (lf 3416479)) (node (lf 30239724199943) (lf 62128917192781) (lf 66528306077753) (lf 12483584058))) (node (node (node (lf 9597722763) (lf 15033213024) (lf 9597722763) (lf 9597722763)) (lf 100617462112403) (lf 136903762043033) (lf 3326247)) (node (lf 15944596496403) (lf 1414162721943142426) (lf 827491) (lf 3408225)) (node (lf 12550627467) (lf 99135754527527676485877768) (lf 1974385) (lf 13087408144)) (node (lf 7046897705) (lf 7718232147) (lf 1925307) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 16443449557) (lf 3187075)) (node (node (lf 3154239499) (lf 136354877866086) (lf 3154239499) (lf 3154239499)) (lf 12416622741) (lf 6510321749) (lf 3522871)) (node (lf 100615582834835) (lf 12685090993) (lf 127558852821158) (lf 3309933)) (node (lf 1261718) (lf 6241787981) (lf 64329148424243) (lf 10201374744))) (node (node (node (lf 9597689991) (lf 131953878499386) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 118761685926038) (lf 3490059)) (node (lf 114908697059469) (lf 101167352135830) (lf 123160135041180) (lf 3293509)) (node (lf 1253401) (lf 1679555) (lf 136905372803303) (lf 3342709)) (node (lf 1368227) (lf 183623811121166) (lf 7852679253) (lf 10469810204))) (node (node (node (lf 9740205152083120300038) (lf 16241279043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16174686353) (lf 53332287234073) (lf 3178785)) (node (lf 3422773267) (lf 12416622745) (lf 15101264080) (lf 3473751)) (node (lf 32437539397651) (lf 56630687883271) (lf 15772442795) (lf 3383707)) (node (lf 88859811120682653817520134) (lf 132506252353741) (lf 13872528070710125068344) (lf 14362632278))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 136904298930377) (lf 3326251)) (node (lf 86321931657363) (lf 12685107355) (lf 1876195) (lf 3514795)) (node (lf 33537051025421) (lf 13490512009) (lf 13577380161132188991568) (lf 15369109520)) (node (lf 58827026571307) (lf 102158438002440724053245970) (lf 8658001981) (lf 102266258800686)))) (node (node (node (node (lf 1597579) (lf 128655075131446) (lf 1597579) (lf 1597579)) (lf 4094009357) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 9731956871) (lf 133057014022256) (lf 9731956871) (lf 9731956871)) (lf 1499191) (lf 761941) (lf 3391803)) (node (lf 14429659287) (lf 1540272) (lf 1908841) (lf 3441009)) (node (lf 18143888220177) (lf 14832738507) (lf 1666395090623021106) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 53332287348821) (lf 3178773)) (node (lf 97316510998665) (lf 31339772813337) (lf 53332555800609) (lf 3424585)) (node (lf 48932092911641) (lf 1876169) (lf 1080992019110461640) (lf 3424633)) (node (lf 434221) (lf 7583965261) (lf 112434528969722038816768052) (lf 131951865233436))) (node (node (node (lf 109961364504713) (lf 123159664394326) (lf 109961364504713) (lf 109961364504713)) (lf 63225610018867) (lf 123709622509781) (lf 3178789)) (node (lf 10403094675) (lf 1116994424628740248) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 3959644179) (lf 963880284776317062) (lf 7315742797) (lf 3506559)) (node (lf 127005875298439) (lf 123709085524113) (lf 136904835801273) (lf 1335397))) (node (node (node (lf 15944059559947) (lf 15436914790) (lf 15944059559947) (lf 15944059559947)) (lf 8929061900174174208146) (lf 9150593986187843240136) (lf 3457327)) (node (lf 954862087519248530) (lf 1548349) (lf 1892455) (lf 3342691)) (node (lf 121506572230805) (lf 15638143177) (lf 132507057856721) (lf 133050571571216)) (node (lf 58827026554891) (lf 963886882651390098) (lf 1711438234930479196) (lf 123156980039726)))) (node (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 11142049619144025096206) (lf 1540279456911474758) (lf 3482023)) (node (lf 783705509597364358) (lf 1396146674501828646) (lf 6510321749) (lf 3522875)) (node (lf 12282159251) (lf 680003) (lf 66527500755017) (lf 3539313)) (node (lf 1297054836503805968) (lf 15906611405) (lf 16309313747) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 1597541) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 66526963769431) (lf 3277079)) (node (lf 936845489248256140) (lf 66524279136281) (lf 12987084341976316444704) (lf 3457359)) (node (lf 101715094462601) (lf 1026937276964864194) (lf 59930565173323) (lf 3187075)) (node (lf 15302295714) (lf 5436416017) (lf 1103514964915290292) (lf 11678277678))) (node (node (node (lf 5033287691) (lf 128657222615126) (lf 5033287691) (lf 5033287691)) (lf 63225610002451) (lf 136904298930391) (lf 3309861)) (node (lf 14161207443) (lf 32439015923739) (lf 8634112179769926238370) (lf 3490139)) (node (lf 12550643867) (lf 5973286983) (lf 110016382146554406048989228) (lf 10939924496)) (node (lf 3288670247) (lf 1728595) (lf 136904768684216) (lf 15704342563))) (node (node (node (lf 112710479093899) (lf 16108003440) (lf 112710479093899) (lf 112710479093899)) (lf 7852171315) (lf 6241804363) (lf 3277107)) (node (lf 30238247673863) (lf 4094074909) (lf 1612345848116297766) (lf 3506535)) (node (lf 990878240020267148) (lf 7181279307) (lf 132506990739664) (lf 10939990040)) (node (lf 102816082649227) (lf 7852433491) (lf 3129472) (lf 128654538260526))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1053944578863022218) (lf 14832804051) (lf 8658034785)) (node (node (lf 25839664226311) (lf 128658296356966) (lf 25839664226311) (lf 25839664226311)) (lf 12148170901) (lf 190221686226970) (lf 3424567)) (node (lf 10256632912558071889926) (lf 103916399665309) (lf 128108608413863) (lf 3391851)) (node (lf 10403111055) (lf 1679437) (lf 1990771) (lf 13087473688))) (node (node (node (lf 2617434119) (lf 15369453626) (lf 2617434119) (lf 2617434119)) (lf 97318524510351) (lf 119311441649815) (lf 3522823)) (node (lf 82209907429036952849072140) (lf 100617327796375) (lf 123709890863261) (lf 3195205)) (node (lf 14429905047) (lf 1859779) (lf 108807456308923179341512744) (lf 3178869)) (node (lf 352291) (lf 5436399631) (lf 2007157) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 15705071722) (lf 22541666230281) (lf 22541666230281)) (lf 11879702673) (lf 53332287332377) (lf 3375389)) (node (lf 1812127763) (lf 136901614297269) (lf 123709823844560) (lf 3359063)) (node (lf 972878684850667656) (lf 6912925767) (lf 1630362445917274154) (lf 3441021)) (node (lf 56628540203047) (lf 62128917192777) (lf 66528305946681) (lf 1597475))) (node (node (node (lf 10403029131) (lf 15369764960) (lf 10403029131) (lf 10403029131)) (lf 133602945179827) (lf 136904298930389) (lf 3162411)) (node (lf 29139004497941) (lf 103916399648923) (lf 860261) (lf 3440993)) (node (lf 837755303000948874) (lf 14027399367) (lf 62129722695761) (lf 117657408552976)) (node (lf 1400875) (lf 5839151123) (lf 16242262202) (lf 16241680498)))) (node (node (node (node (lf 1597575) (lf 12214640694) (lf 1597575) (lf 1597575)) (lf 7315234859) (lf 14564368533) (lf 3195139)) (node (node (lf 3154239495) (lf 131957099724906) (lf 3154239495) (lf 3154239495)) (lf 16443187381) (lf 6510321741) (lf 3211577)) (node (lf 118207768879251) (lf 12617973936) (lf 1044962122311188646) (lf 3285391)) (node (lf 1261710) (lf 7315529805) (lf 1666395641519816786) (lf 15369175064))) (node (node (node (lf 10134560903) (lf 133053390143546) (lf 10134560903) (lf 10134560903)) (lf 96768768688294) (lf 118761685827734) (lf 3326221)) (node (lf 97316511015049) (lf 101167352037526) (lf 121510263619740) (lf 3342661)) (node (lf 48929945346069) (lf 1745091) (lf 132506789404873) (lf 3252619)) (node (lf 1400995) (lf 183623408467982) (lf 7852679221) (lf 15369207836))) (node (node (node (lf 84122371432583) (lf 16241942642) (lf 84122371432583) (lf 84122371432583)) (lf 131953275027600) (lf 66526963769369) (lf 3244321)) (node (lf 5570256915) (lf 16711622837) (lf 123709823844560) (lf 3490135)) (node (lf 1946378259) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 3408255)) (node (lf 100617059360903) (lf 123709085556881) (lf 13872528070709319761976) (lf 15033172003))) (node (node (node (lf 13624270987) (lf 133055940280416) (lf 13624270987) (lf 13624270987)) (lf 6863008549520194945170) (lf 123709622395033) (lf 3359023)) (node (lf 99516339626131) (lf 12550824091) (lf 1908965) (lf 3162467)) (node (lf 85837127663781805736280084) (lf 14564335817) (lf 13577380161132188991536) (lf 126453501706256)) (node (lf 58827831877675) (lf 133605092925651) (lf 7852630109) (lf 11677491246)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 1761367) (lf 3326211)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 31339772796951) (lf 6241820701) (lf 3440955)) (node (lf 100615582834823) (lf 1507504) (lf 66528037642343) (lf 3457393)) (node (lf 53328528777241) (lf 14832771277) (lf 16443662563) (lf 133051108442136))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 66526426882133) (lf 3227925)) (node (lf 114910844559497) (lf 66524279136309) (lf 53332555735073) (lf 3359055)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 1117020816129425608) (lf 3449251)) (node (lf 10773348927599370633250) (lf 5436448785) (lf 136905641320661) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 63225878454323) (lf 136903762043093) (lf 3195173)) (node (lf 12013707411) (lf 1531963) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 3959644171) (lf 1035937878814244998) (lf 7315742765) (lf 3539327)) (node (lf 819750800901554310) (lf 132506252353681) (lf 136905574121688) (lf 1876131))) (node (node (node (lf 24740957921293) (lf 15704342629) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 8265118743802991411352) (lf 3506479)) (node (lf 1237015) (lf 4094124085) (lf 57731273482311) (lf 3408231)) (node (lf 121508719730843) (lf 14564270217) (lf 132507057856689) (lf 136349106503696)) (node (lf 58827831861259) (lf 1089987672217763986) (lf 1711438234930479164) (lf 11677769774)))) (node (node (node (node (lf 2617319431) (lf 13087752250) (lf 2617319431) (lf 2617319431)) (lf 1360113478899417126) (lf 1540279456911474710) (lf 3514795)) (node (lf 1187857) (lf 1396146674501828630) (lf 6510321741) (lf 3326269)) (node (lf 14429642899) (lf 811075) (lf 66527500754985) (lf 3359091)) (node (lf 1297089471455658000) (lf 14832738445) (lf 16309313715) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 1876163) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 53332287348761) (lf 3375385)) (node (lf 936845489248256136) (lf 66524279119897) (lf 12987084341976316379168) (lf 3490127)) (node (lf 119309428007049) (lf 1630279) (lf 59930564976683) (lf 3219847)) (node (lf 1368103) (lf 7584096337) (lf 1117027413064843444) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 131955757547606) (lf 2885902347) (lf 2885902347)) (lf 92487031301390908245950482) (lf 123709622509721) (lf 3326245)) (node (lf 12013756563) (lf 1414163272303001642) (lf 8929260084949279064226) (lf 3539291)) (node (lf 102814874558611) (lf 7047028807) (lf 132507057873101) (lf 95667175669776)) (node (lf 3825541159) (lf 5839167571) (lf 1121530463204868280) (lf 15704809578))) (node (node (node (lf 112159850864778) (lf 16241279077) (lf 112159850864778) (lf 112159850864778)) (lf 4094107701) (lf 6241804315) (lf 3309875)) (node (lf 47830433718279) (lf 4094009373) (lf 1612345848116068390) (lf 3539303)) (node (lf 990895282651873428) (lf 876619) (lf 132506990739632) (lf 95667712540696)) (node (lf 129205167055019) (lf 6241853525) (lf 1056889) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e3b482410fe9 0x13ea44ec3bf0751 0x13f244fc319063e 0xcf2450c1a50356) (w 0x1cdc33948a386de 0x21a428b8870914b 0x21b42278794914f 0x1cdc39a48a9912e)) (q (w 0x1cd439b87149157 0x1cd626d850a8e2b 0x1b9a337c74d0cdd 0x145c2e446e78e6e) (w 0x188c3a585fc915b 0x22c63a68730915f 0x1d2a459c74d0dc5 0x17f437188b58e9a))) (q (q (w 0x1a4a45cc4c1116f 0xf2c3b746938e9a 0x187437d48bb9112 0x1cc245ec5010df7) (w 0x22fe2fe88b5916a 0x228a458c8b10d05 0x1d3438848c18726 0x15cc462c74b1187)) (q (w 0x71c10f48c78bfa 0x19be33787109193 0x17f2465c4930f69 0x18843ab48cd8eaa) (w 0x66c26048cf8bfa 0x7cc11048d18796 0x19ee39e867a91a7 0x23560db825f0caa)))) (q (q (q (w 0x14da46bc1270325 0x16fa46cc36b0a0e 0xbdc2fb48db851e 0x15ba46ec5ff0b66) (w 0x10ba46fc23f0a46 0x15ba470c36706de 0x154c28b85cf0e2a 0xa0c13747158bfe)) (q (w 0x18de397863691c7 0x1332472c2cd0379 0x4540c848e788de 0x23ae08a818c91d3) (w 0x1f3400d48ed8fe6 0x188c3a048ef906a 0x1bae37686ea8c47 0x177a478c7190d79))) (q (q (w 0x13cc44282d308e2 0xf4c26648f389de 0x1afe37686be91eb 0x186c34348f78cee) (w 0x1b563a686d48c37 0x1a5247cc61f0d35 0x23e436e48fb8e8a 0x23f636a874091f3)) (q (w 0x23fe3e888390035 0x240640f87c50035 0xc4a481c15902b6 0x186435749058616) (w 0x242632f8329120f 0x1a323a8c7510bf9 0x187433a48cf919e 0x243615982a09217))))) (q (q (q (q (w 0xcf43ebc7d70035 0x1a0e3a68682921f 0x1b2a30fc61f0d15 0x1d3436349118e6e) (w 0x15cc310871c8d8f 0x20243e0801a8e3b 0x19d438c87529227 0x245611186758bfa)) (q (w 0x245e16481130281 0x88c48cc6210cf1 0x1d143a1491b8da2 0x247e23285da923b) (w 0x21643e683030379 0x2392491c8211243 0x23923e0c8110f82 0x19f2472c7c5104e))) (q (q (w 0x184e32d82610c26 0x196e42c87cd0379 0x6f23e6c6a50651 0x197a3e2c7c5104e) (w 0x63a30cc1b70c32 0x42c0c6465f8132 0xac2493c163124b 0x10c2494c1ad0362)) (q (w 0xc42495c321064a 0x23ec342492d8492 0xa8c498c2e1125f 0x188e31186b69267) (w 0x1b5a49ac74d0d6d 0x24e636489378e8a 0x17fc431493b890a 0x217c296885a927b)))) (q (q (q (w 0x180c2ff8870927f 0x1f4443381bc9283 0x250e37d86cc8fa3 0x6f2343c8a50d0d) (w 0x1e52452c5db0526 0x6c415549458c02 0x23cc4528947835a 0xb2418985c108e2)) (q (w 0x104c0bc80f4914b 0xa1415541798522 0x252e06981789293 0x25360a481470992) (w 0x251c0e889490379 0x3540b980f4928f 0x25340c6840f0522 0xb241898113122e))) (q (q (w 0x25361f2888a9293 0x253e19083270a25 0x6a4a8c51709fd 0x6a4a9c7bd0fe2) (w 0x3d2494c92b1252 0x5d606a841302ea 0x7624aac4d310d5 0xdc429b41d9835a)) (q (w 0x9d24abc5810afe 0x1d524acc2890b36 0x13cc2ec47558dda 0xdd42c1495b89de) (w 0x187438b495d86de 0x200a38bc5730c3b 0x1eaa4afc7f3087a 0xe642b149618936)))))) (q (q (q (q (q (w 0x7cc171496389e2 0x1cdc391496585f6 0x1a403680b88e47 0x1c7e3a6871e80d3) (w 0xc2a3a6c7450d09 0x1cc42e749678516 0x49408f801a92d3 0x25b6278856092d7)) (q (w 0x8924b7c6870539 0x1cf430549718d0e 0x6dc003865512e7 0x7d60f681f512eb) (w 0x1c824bbc44f0b99 0x7cc11249798e8a 0x1c843a286f692f7 0x1c8605781408def))) (q (q (w 0x1a4bec37700a1 0x1c4a305c60d0c16 0x16a42c9460d923a 0xa8445885ce8e27) (w 0x1a543a286709163 0x20c40f9880292ff 0x1886310869c9303 0x64a34ec2bd12ed)) (q (w 0x71c280497781ee 0x6cc27684de9307 0x2616349874089bf 0x1ada4c3c4a10be9) (w 0x24bc14e46b79186 0x24be12d85949187 0x2626038806d031d 0xb82384c7190e11)))) (q (q (q (w 0x7cc2a3498b84b6 0x1c1e3a28706931b 0x15f24c7c62105bd 0x19bc11049918a5e) (w 0x264e2a8857c8cdf 0x1a94361c73d0d85 0x265e1bb80c0932b 0x15c24ccc5530bf5)) (q (w 0x1cdc37c499b8aa6 0xec01f84308df3 0x267e205833c933b 0x26861cb88e1085a) (w 0xcf24d1c5370af9 0x87a4d2c45508b6 0x11b419e46878d0e 0x1b5e3a686d6934f))) (q (q (w 0x16f23a6c2510561 0xa3e2eb85dd051e 0x17324d4c0e10319 0x14d42eb49ab8886) (w 0x26be1008234935b 0x8824d8c7090a8d 0x19e24d9c6991216 0x76415846798e3a)) (q (w 0x1e1c3be801a8e3b 0xc5c14583148efb 0x2ea4dbc24f136b 0x26ee04889b980a6) (w 0xca400389730d49 0x394024804312e7 0x65409b813b01d2 0x26f614283128093))))) (q (q (q (q (w 0x25d24dfc8e304de 0x16fa4e0c25304b2 0xc1425749c38526 0x271e20384c8938b) (w 0xb5418949c9885a 0x27361e9833c9397 0x273e2eb84f3051d 0x13224e8c091031d)) (q (w 0x11e44e9c4cd072e 0x6424eac331066e 0x6da4ebc18f01b2 0xdbc26449099212) (w 0xdc426649d98996 0x27760a987a893b7 0xd5226ec4ed09b9 0xcdc25649df86d2))) (q (q (w 0x184c0db44ab8956 0x99613282ac895b 0x1732309c3cf0995 0x16a445ac5fd116a) (w 0x278e45b84bc93c3 0x120c4f2c9370e9d 0x180c24889e78bfa 0x11c160813a93d3)) (q (w 0x121436b829e93d7 0x25ca36bc3e504b6 0x14424f6c37b0702 0x10b24f7c37106ce) (w 0xe742b049f188ba 0x27ce2a985428ac3 0xdb6019836d00a5 0x25ca4fac52d0b05)))) (q (q (q (w 0xcf24fbc3e707be 0x160a4fcc46f08d2 0x119c4d349fb8a2a 0x27361e689cc934f) (w 0x153a4fec5610af9 0xdbc460833d0732 0x2f401680529183 0x124424349ff8182)) (q (w 0x163c37687249403 0xf1c2b64a038dba 0xefc25f45198a32 0x281e467829e940b) (w 0x1b3a504c0910311 0x282e14f861f8c3e 0x1c643a9c7530bf9 0x1c661d786bd8d7a))) (q (q (w 0x1b2e36586e70979 0x1b3a373c3b90981 0x17f23aac5fd0eaa 0x12844f14a0d8e9e) (w 0x284624889e2941f 0x1d0e3a187450e9d 0x284e2fa874f8bfa 0x17da357c6af0651)) (q (w 0x4f405c4a158e82 0x1d2c45984ba942f 0x1b3e37686ce8e97 0x1d0e2fe87430bf5) (w 0x1d5a459c3b10751 0x28662fe82e50c42 0x1a3250dc3570851 0xaf4503468d8d46))))))) (q (q (q (q (q (q (w 0xbec3cf4a1d8202 0x10a401e842c943f 0x288e17d82e09443 0x286a512c2b3062d) (w 0x11744d64a1b9442 0x28a645f88ac944f 0xaac156803b03b1 0x28b61a3841c9457)) (q (w 0x1a92462c8c50bf9 0x1a9619486ef0e7a 0xca2517c51709f5 0x18342fa46a98d52) (w 0xfc1aa4a318ada 0x1454519c50b0a1a 0x28de29c850a946b 0x1a5634a87451419))) (q (q (w 0x14b42eb474585c6 0x1fc43de896a9473 0x25ae22e8a1a8f7b 0x132a51dc5350bb9) (w 0xec42674a3d8762 0x10c408d847a947f 0x1ab41944a418852 0xca448386648d5b)) (q (w 0x1d2e3a585fc8ccb 0x1b72483c9950651 0x28a43ff46dd8dda 0x115450d49958ff6) (w 0x1a5634a82e09487 0x1212522c8b7097d 0x13324f2c5fd13ca 0xea2523c4cb0816)))) (q (q (q (w 0xd1c44e4a49868e 0x292e296857c913b 0x642526c14b0319 0x176a527c18d00d6) (w 0xc9c26f4a518596 0x13760d984dc89bf 0x75a13ac1b104e9 0xc941fa41d7835a)) (q (w 0x16f627985bc87eb 0xd52270c1b309c1 0x6c413943558642 0xfde19283f684e7) (w 0x81a101c1af0405 0x6bc1024207835e 0xe161918384840b 0x23620edc1ad03b5))) (q (q (w 0xc841ab48d989de 0x9c60d8827086af 0x236a137c1b104dd 0x13cc2df48db89e6) (w 0x8260d782088b7f 0x14e2529c4ef0a69 0x13c42b1453989de 0x14de27785368ac7)) (q (w 0x2562471c1b111c5 0xc844ef49598362 0x270e20889c293bf 0x22b20fdc1a703f5) (w 0x139c29348ad8c0a 0xd3e18c834e8a4f 0x14aa294c4e70a51 0x13ac2da452b89ce))))) (q (q (q (q (w 0x9860d482608b6b 0x72a12fc1a904bd 0x13a42ae41cb834a 0xfb618e83ec8abb) (w 0x7320fcc1a703f1 0x6ac26b41cd834a 0x13560d584d489af 0x1f0226cc1ab09b1)) (q (w 0x181c34e47c18592 0x26be04c89ae8d3b 0x237a468c60911a1 0x6c44df48df8c0a) (w 0x23560d488d4937f 0x26824a3c30d128d 0x129426449a19256 0x7d60d381f494ab))) (q (q (w 0x27da4f6c31b13d9 0x185400349f7863a 0x185e30b80068c2b 0x1a307c60f000d) (w 0x189401540078c22 0xae313802a8c23 0x6da031c62d00c5 0x195c0db46258caa)) (q (w 0x18b632c81b68c4f 0xca20dbc65d036d 0x1aac19446558d4e 0xd9635a83648653) (w 0x19022fec7570bf9 0x1cdc30846418e6e 0xd9639b83648c23 0x1922321c6ed0c85)))) (q (q (q (w 0x1bb403146498dda 0x18ce351863280c7 0x192a322c6a30c89 0x1a8c015464b8d46) (w 0x195e39e86ee8057 0x198231dc73d0c75 0x1cf433346598e7a 0x183e39f860e8cbb)) (q (w 0x1952313c73f0c4d 0x1cbc31546558e7e 0x18b6397862c8c57 0x1bc2330c72f0d51) (w 0x1c3c00346678e1e 0xca63878328800f 0x194231cc6e10c71 0x1b8435946518dc2))) (q (q (w 0x185637086148d47 0x18ba353c6e10d59 0x1a84329462f8d42 0x19b6350866c8ca7) (w 0x1a7a340c6a10d01 0x1a8430b469f8d42 0x6b60d6801a8c2f 0x6a0dcc1b90035)) (q (w 0x68c00d41b38366 0x6be0d7801a8347 0x6a0d8c1b10035 0x1f6c00d46a18faa) (w 0x1aae3f3801a8d53 0x6a356c7e30035 0x1fa400d46b38f3a 0x1b863ef801a8d6b)))))) (q (q (q (q (q (w 0x6f200dc75d0035 0x4c0de400d801a 0x5e00b81bc8027 0x135a0dec7c90379) (w 0xc7c26a44d7863e 0x136618f84d889ab 0x135226bc4e509ad 0x139426c44d589ca)) (q (w 0x1bb641f87d689b3 0x1382377c32709b9 0x13cc4e144e189da 0x6ce19381b28de3) (w 0x1a820d1c7c70345 0x20fc0de46a1907a 0x1aa642186a8837b 0x1ab2355c84f0d55))) (q (q (w 0x1e9c35946ad9096 0x1ad642986b48d67 0x6a370c8470dc1 0x180c508401b8eca) (w 0x110421b86a68e1f 0x1cde37984d88e5f 0x15b239ec37f1491 0x1ff428b873f8aa6)) (q (w 0x24dc35c47578bc2 0xdfc39e84870ebb 0x13342f087fd0762 0x102c252879f02a6) (w 0x340d8479d8916 0x1f5651e87568f93 0x268a3ebc3b10e79 0x1ffc3eb87db92da)))) (q (q (q (w 0x1d4c478861d0faa 0x1fe419e88030f3a 0x1fb42f087fd0fe2 0x288a3cec7fb0fe6) (w 0x12943cf87d582a6 0x23c447d87d7098a 0x1e742338753141a 0x1fe419e87fb0fe6)) (q (w 0x9442f087fd0fe2 0x1fe419e8a430fda 0x1fc426e85e30b4a 0x24c414f479d8bc2) (w 0x1e7c080815305f6 0x105421684a50fe6 0x238c3bf80d701b6 0xb2c16982b30fd6))) (q (q (w 0x17fc40184670bb6 0x178c12887ed0f3a 0x1fe419e84dd0b4a 0x132206bc5e10fe2) (w 0x35c20684158822 0x35e3f887f9067a 0xcf406b8405138d 0x26a206bc7f10ff2)) (q (w 0x4c3e4479d81ba 0x1e763ce83f48f93 0xec41e687570ffd 0x1e7c25384cb0eaf) (w 0x283430e88fb0faa 0x178c3f682510ea6 0x35c3f884dd0b4a 0x132a3efc7fb0bc2))))) (q (q (q (q (w 0xdfc24447e38916 0x12140a9879e8fcf 0x132c3f4c48b094e 0x233430e86dd0eae) (w 0x1fb41ee88030ea6 0x1fec40187df0bc6 0x1f5c265475781ae 0x1f543cf84a70faf)) (q (w 0x1d4c50688f111f6 0x1fb44e9845d0fe6 0x1fec2d285e304a2 0x1ff406b87f109ba) (w 0x28323efc7570bc2 0xdfc4f34931926e 0xf34262848b1387 0x35c3fc89ad07ba))) (q (q (w 0x1faa4e3c5e10ffa 0x1b3c20f81010e3a 0x2c06e80e3119a 0x11c43f983f50efe) (w 0xf744e3843308ba 0x35c19b87570fbe 0xc4c142830a81c7 0xf3425389fd0baa)) (q (w 0x200c1e689d30996 0x178c30085ff0ffe 0x35a38ec7f90b4a 0x11743ce475793a6) (w 0x1c742ff88030eae 0xcdc3f884dd01c6 0x2652071c5e101ae 0xa4c18944dd879a)))) (q (q (q (w 0xcdc2df88db0e3b 0x4aa3cec0e301ae 0x287c2fc47df806a 0x23c43eb848b094e) (w 0x1fcc45787530e82 0x178c3f6875708ba 0x1ff406b87fb0f3a 0x1d5e07185a70bc2)) (q (w 0x151a3cec8c50ae1 0x109415647d785b6 0x271e2ff8802932b 0x129c4e985d31209) (w 0x1ffc1e685e30996 0x35c4e385b90c02 0x1ffa06bc0e30eae 0x63a071c3cd0c02))) (q (q (w 0x1d5e04185d38296 0x23c436e83ab090e 0x271e1bf8753119a 0x1d4a4f3c96d0af9) (w 0x1ffc4f98a1f8e12 0xec42664a238ffa 0x292649884869487 0x12943cf8a5782a6)) (q (w 0x29661bf87ed0916 0x54c2fd88fd090d 0x64252dc2fb0936 0xcfc51b4a5d807a) (w 0x1afc26883a914bf 0x29863fc88cd1446 0x1e7c51e8a55134e 0x1fb43ff855314b6)))))))) (q (q (q (q (q (q (q (w 0xcf42f18a5906fe 0x1ff406b87f10ff2 0x16dc51c4a558bc2 0xd241a0897294c7) (w 0x63c032817c94cb 0x12644fb4a6782b6 0x63c0a584870912 0xd241a08083010a)) (q (w 0xf5c1d483ab0ebe 0x1eec3fb84cb0762 0x233449b86bf14d3 0x132422a87f3141a) (w 0x1ff41bf8a5914aa 0x1fc43fc833d0bc2 0x23142b64a558bc6 0x28d62688a34918b))) (q (q (w 0x3ca52cc0dd07e9 0x5f40c080d30522 0x185c37a4a6b831a 0x29be35e83aa94db) (w 0x17da538c4a70c25 0x344a94a738c1a 0x29de0098a75802e 0x29e63fc8313059a)) (q (w 0x29ee28a81bf0a21 0xd044fb4a7d867e 0x107c0a5897694ff 0x2141a089f70912) (w 0xeac1d48083004a 0xdfc49b86bf0d9e 0xf3c3af8a0d119a 0xe1c3dd87f70762)))) (q (q (q (w 0x59a540c4330ffa 0x20c0c84a838016 0x17841bf87fc950b 0x1ffc2a98742950f) (w 0x2a1c5244a898ffa 0x129c3cf81530916 0x292652a85e30fda 0xec41e6837f14c1)) (q (w 0x17843fe8a5501ae 0xab2524ca490996 0x1fca530c26d023a 0x29244e9845d1502) (w 0x27f2540c5e114aa 0xdfc52d4a878a5a 0x2a1c3ff85531517 0x1fe426584a70f3e))) (q (q (w 0x1fb45248a810ffa 0x295406b85e10bc6 0x1e762a9879c9493 0x10c252ac3dd083d) (w 0x119c5314a8186a6 0x17fc3ff8803151b 0x1fc43fc833d0c02 0x200a547c0d71492)) (q (w 0x18043ff85ff150e 0x38c06b85e10ff2 0x38c2658a49151e 0xc52071ca49151e) (w 0x2a3e11b8a4985ea 0xeb2548c11f035d 0x27b2549c0890696 0x23f42424a9587d6))))) (q (q (q (q (w 0x17d431183a8952f 0x17e2311c55306fe 0xacc1894a998e9e 0x120c36e871a9537) (w 0x1bf238dc37f0ada 0xd1c27d84830dba 0x1bf63fe84d306fe 0x2a763fc82cf14ed)) (q (w 0x289254fc5510b01 0x15cc2e58aa1846e 0x1d243a3861d1156 0x17943f682fb0bf2) (w 0x145c51885530ffa 0x1d263ff85a90ff6 0x1ff42708a5f0c45 0x200c2d487f90fe2))) (q (q (w 0x17e2311c7ff1002 0x2a5e17d8153152e 0x2a8e3f682fb1531 0xec43a486230bca) (w 0x200440185a90916 0x1e7c20584cd01c6 0x1fc43fc833d094a 0x122c1d889c68c47)) (q (w 0x163c29e85f48e93 0x1b5438f891d0906 0x14f62d487310e66 0x17943fe87490999) (w 0x1fcc1f28a970fda 0x12943cf840b0916 0x38c40088030b52 0x1d263f887f9067a)))) (q (q (q (w 0x29a4e3c5a91545 0x63c18a8083046e 0x52c0b5816d05ea 0x24dc48e84870bf2) (w 0xea436086b90c66 0x122c1d883d70ebe 0x17943fe84cd06fe 0x1d24214833f138e)) (q (w 0x1e7c203840b0916 0x200440185a9094a 0x1fc43fc833d01c6 0x54c4f2416d8c46) (w 0xf943a4c7ed0c47 0x122c1d8871a938f 0x17943fe84cd0aa6 0x1e7c24587ff138e))) (q (q (w 0x179437e471b87ca 0x1c6c51c87fb0e92 0x1e7c24587f307ca 0x14540718801094a) (w 0x102c208816d0bae 0x1bf63f887f9067a 0x17e43ea858d0909 0x1d0447d89370e37)) (q (w 0x54c17d88af141a 0xea24e3c7ed0e93 0xdfc521856d0d6e 0x271c2f287fd0aa6) (w 0x1e7c07188010ffe 0x10a419f85d70a2a 0x1adc51c896a8d6f 0x1294203848b0dfa)))))) (q (q (q (q (q (w 0xcf4205841102da 0x1fea0b6c7f10ff2 0x28cc3fd46b7946e 0x271e080841e8dfb) (w 0x6b2551c5150df9 0xd044f64aa5806e 0x1722554c349154f 0x1c3251ac58f146a)) (q (w 0x85c386c55d0d4e 0x189c38085269557 0x1c0653684d48a4f 0x10742a187090d99) (w 0xf941bf834709a6 0x2ab61ed84c494db 0x254a557c0950321 0x2ac62168a2101b2))) (q (q (w 0x1fe419f83470d6d 0x2ace0b684c88d6f 0x29d254bc49b152d 0x29d63fc83130612) (w 0x10742c784d10d6d 0x173439886c70e3e 0x1ade4018a750566 0xd241a080fb13d9)) (q (w 0x1b5420e841f14d2 0x173439889350d8e 0x299c35b8a750566 0x103c1fc87bb0fee) (w 0x11a43bf816d07ca 0x1fe419e84550fe6 0x16a455984330fe2 0x1ade40180e31002)))) (q (q (q (w 0x1c7e18982f50bf1 0x173436a82b30e82 0x1ff41bf853d0906 0x126c54b87ed0bca) (w 0x200c2d486b70f3e 0x11543f983e50866 0x1fc43fc833d1566 0x64235bc0e31002)) (q (w 0x29d60418a6981ee 0x2ace2ad85591211 0x171418b82370ae5 0x93c18b4ab58566) (w 0x1cc455a85ce956f 0x2ad639885c90e22 0x52c55cc0f70319 0x2af617a83129577))) (q (q (w 0x10b255fc57b062d 0x169c2ed4ac187ba 0x1322562c2b31587 0x1fe419e8ac788ce) (w 0x5b635b816d0fe2 0x1ade24d81530e35 0x1b6238dc9d302d9 0x280c2414ac98e46)) (q (w 0x2b2e16483129407 0x280c2e484d31545 0x1ff4270837f0a7a 0xf9454b87ed0bca) (w 0x20042d487f10fe6 0x280e32280488a7b 0x10c2551c2c9156d 0x14542be4acd8072))))) (q (q (q (q (w 0x2474159871e959f 0x1c7e2d48a0d13c2 0x1fc43f983e51469 0x22ac391843309ba) (w 0x38c400816d0ea2 0x129c29e879e89bb 0x5b426e84cb0916 0x38c40085a90866)) (q (w 0x14f6245871e89bb 0x17dc24a855b1211 0x148418982f50bf2 0x247415982c1057e) (w 0x283445789e1156a 0x132c1d883cd0ffe 0x137422f877f0a7a 0x1eec3f787f70b52))) (q (q (w 0x2004401816d070e 0x137638d843301c6 0x14f632a86b1069d 0x29da32ac3dd0851) (w 0x241c1f646b18ff2 0x120c1d184ba8e3f 0x244449b86eb083a 0x241e3a88a0d119a)) (q (w 0x1d2a012c025069d 0xf94483434f877e 0x28d608a842c9213 0x20c0c54a7787ba) (w 0x29dc4e14ad18296 0x107a53bc5e10ffa 0x172a569c4891576 0x786291857303c2)))) (q (q (q (w 0x16442e5851709a9 0x7840db827b04fe 0x156c2ac86a70de6 0x112c22285f50bf2) (w 0x1c8c455891d0c3a 0x1d445068753069e 0x17d256ac3bf0b52 0x16a456a8ad78aa6)) (q (w 0x200c506891d0922 0x2b563fb87ef0f76 0x1956241833f0ca9 0x10bc21480dd07ed) (w 0x17e417a8a7881bb 0x1dfc506891d0b52 0x157253cc803089e 0x14544c9455d8e16))) (q (q (w 0x22ac2d485c90bea 0xec4506891d0ea2 0x29e446686eb0976 0x1c2e56a87ff1006) (w 0x164253cc24d0629 0x12443854ad589aa 0x2b6612685808e17 0x29da56dc5e10ff9)) (q (w 0x1c2c400895f0866 0x257e401844f0efe 0x29de2c083710afd 0x961d580250751) (w 0x160a56ec95f069d 0x17844004adf849a 0x15441fe85f495c3 0x33c1dc83b30e3e))))))) (q (q (q (q (q (q (w 0x247437584870976 0x270c50688cd126e 0x1fdc57087fd06fe 0x2b82571c4170fde) (w 0x2b3c2e44ae58e16 0xee41d9871f07fa 0x121c25d80cf0762 0x233445589370dd6)) (q (w 0xdfc4e18751141a 0x105c5718ae50ffa 0x1c2c40187ef0fee 0x2b3e56e87ff12be) (w 0xd242108021075d 0x15241a384d695bb 0x182c02c805f075e 0x1a9c3e686f315ba))) (q (q (w 0x121c25d83b90766 0x24dc38386bf0dd6 0x1d4450688cd1222 0xf7c57087fd06fe) (w 0x241e3f9890707ce 0x1eec3f787f7159e 0x1c2e248895f0e16 0xea24afc2b31579)) (q (w 0x185a1c6c38d0716 0xeb41d4805d0042 0x2af618480128043 0x2a02567c24d062d) (w 0x186438241298252 0x2a062d48ad68e0b 0x2b86289836b0a19 0x2b7a2dfc2930b7d)))) (q (q (q (w 0xd4c2174ae38a2a 0x2b9e06f82ac95cb 0x17e2574c9cd0995 0x24742c9848505b2) (w 0x1d445068723126e 0xcdc5744aeb8916 0x279a576c7f90fe2 0x2bac4ec4aef86ea)) (q (w 0x20042d483e509ba 0x1fcc38587f51006 0x2bc62f08aeb8fda 0x27341988aef0999) (w 0x38c19987f90fe2 0x2bc438587f515d6 0x154c3eb848695df 0x2bc43fe8a8906fe))) (q (q (w 0x283438389370fda 0x27623ebcaef0ffe 0x2bac07187d70916 0x5b23ebc70b0fea) (w 0xf944e14a8995da 0x17943fe8a890916 0x20043f9870b0fea 0x2bae2f287d69513)) (q (w 0xf944e1848b15d1 0x2a241998aeb0ffa 0x1c2c3fa87f90fe2 0x2a2640087d70fe6) (w 0x2a24575c5e30fad 0x1c2c26e87f49513 0x2a042f287fc89bb 0x1fd426e89d90916))))) (q (q (q (q (w 0x283448e87d70e16 0x200c4008a890ffe 0x252c0a447d795d6 0x15b24a5c313028e) (w 0x2bae1da8a898ab2 0x2bb657484550991 0x13141e983cd02d9 0xccc1b380dc95df)) (q (w 0xccc1a880dc95e3 0x2bce57884cc86a3 0x2bd6198852f13cd 0x1f5c26e845b15e5) (w 0x1dfa26ec70b0fea 0x23b44f68ab50892 0x52c3dd87f702aa 0x1fb44e2831495e7))) (q (q (w 0x2a4c2b9823715e6 0x1afc30e84850906 0x23343a988af126e 0x2a4e2458517141a) (w 0x1fec39a89c30ff9 0x1d7c21483dd1526 0xec41b883d506ce 0x23d4266848b0ffe)) (q (w 0xcc420b88030992 0x38c22d83590666 0x1c2c3fa87d709ba 0x1c2e0a889f689bb) (w 0x1f5e316866903f5 0x1dfc048819b0ebd 0x634476818f0f7a 0xb2c18847bd8fe6)))) (q (q (q (w 0x1fcc21f877e91db 0x2444a9811f0216 0x254e0c6818f006a 0x63a204c40914d5) (w 0xfc0eb4a938106 0x9d2579c50d0a16 0x2bde15882af0506 0x176a57cc12303aa)) (q (w 0xcf257dc2b30866 0x28ca22bc46108ae 0xcf2230c50b06d2 0xc5a235c47308d6) (w 0x1044147447385a6 0x2bfe2968a3915fb 0x228e20583971145 0x2c061998533051d))) (q (q (w 0xa3a581c55f0af9 0x16f42ed4b058a62 0x14a63818528960f 0x1642381c507055d) (w 0x18640fc85af04ae 0x19b63dd87f70cda 0x1abc24e85ad0be9 0x15c4105851b0cda)) (q (w 0xdf428c85450ada 0x288c1df85530706 0x134c3f787f70ffe 0x1c8c45787410e22) (w 0x1ff450687070ea2 0x72c30a866286fb 0xccc1b8828e8397 0x1d44391858e8a33)))))) (q (q (q (q (q (w 0xefc01084228cc7 0x28e44f687ff0692 0x163c2ca85a7019a 0xf943dd84f509aa) (w 0xdec35386f30d5e 0x176a336c7ef0fee 0xa4c2de42c7858e 0x1c8c33684849613)) (q (w 0x27a435f86cf0dba 0x10ec21a88cd0ea2 0x200426e83e51212 0x19b63fa84910a76) (w 0xa3c585c5bb0d61 0x2c363fc852d1472 0x56c24283dd1561 0x1e7c25f87bd0296))) (q (q (w 0x23343a486e30dba 0x1d263f98491115e 0x2c343ff83bf1002 0x1fb43fa84dd0cda) (w 0x2aec211466d8bca 0x1b3c1f28347090a 0x1e7e40088cd0dba 0x52c3de89530e1d)) (q (w 0x2c0450d83dd090a 0xefc1e087ff0ebe 0x13743fc87f10e92 0x1fcc40088cd0dba) (w 0x19b424887fb0f3e 0x19b63fa85e50fda 0x17943f687e915dd 0x2c040b688cd0dba)))) (q (q (q (w 0xf9426e866d0ff2 0xcdc0b647499002 0x324010479f8666 0x1bd435383410846) (w 0xe040e540218de6 0x3240ee80270536 0xd1c21184ff0752 0x163c2c9802109aa)) (q (w 0x28fc2b9856d0bde 0x1fbc3fb848b092a 0x8657583e50f76 0x1e7c3fc8b050e35) (w 0x72e336802789ba 0x1fec1a38ab90845 0x84242814b0396 0x1b3c36e86f90e46))) (q (q (w 0x23343a887110d7e 0xa3c3ff8515115e 0x137429d87f90e92 0x20041f2866d0f3e) (w 0xa3c1b5871a8043 0x1fcc3cf80dd0ff2 0x8633684dd0042 0xefc2a985891461)) (q (w 0x270c1bf87ff1446 0x72e3fe88010922 0xd0c02f855512e5 0x13ec2a485430696) (w 0x72c29687fb09a6 0x1b7437c87071402 0x1d4450683e307d6 0x1fbc3fb89c3119a))))) (q (q (q (q (w 0xdfc40084dd0f76 0x72e28a84910ffa 0x1fe41478b0b0bad 0x843fa81cb09ba) (w 0xa3e2458a3e83bb 0x1fca013c02703b9 0x19b619f834701ba 0x19b427d8515139d)) (q (w 0x1fec26987510df2 0x843fe8801004e 0x860ee879f09ba 0x27b2013c3e31529) (w 0x163c2ca85ad019a 0xf4456f41dd804e 0x1dfc387819b0ebe 0x1fcc296845708ca))) (q (q (w 0x1fc41a789090ffe 0x10cc40084dd0ff2 0x10c21e8c4910042 0x40c4f6466d8e06) (w 0xf443fa47038682 0x1d7c2af8ad887a3 0x1fcc1d883c108ae 0xd3c48484bb0ffe)) (q (w 0x13743fc87f10922 0x1b8c3fa80210866 0x28b238dc801115e 0x1c6c0e5474987ca) (w 0x9342c241cb8fea 0x12ec0cd83b10ebe 0x1fd4248837d0e1e 0x11943bf88af0dc6)))) (q (q (q (w 0x233436787490fe6 0x72c01084dd0866 0x1c1c26985430aa2 0xf443fd8801141a) (w 0x72e38d87fd06fe 0x164c26a85ad0d49 0x1fac15682510b2a 0x107407b81010682)) (q (w 0x1b3c3918749083e 0x1fdc2ea88cd0ea2 0x269c1c384330fde 0x11c43bf87f10ff2) (w 0x72c22e87f307ca 0xdf6400802109ba 0x121407f834103b9 0x1c8c20f841d0906))) (q (q (w 0x23343a886cf0dba 0x273458141dd87ca 0x27b4526848887a3 0x3dc07d80ff0682) (w 0x1b7424a841f083a 0x134446681dd0d9e 0x10cc3dd87f708c2 0xf94238877f0fe2)) (q (w 0x13740e5845d0fe6 0x14ec1be88010042 0xdf63aa874883bb 0x1fea2c2c7230ea1) (w 0x11743f9837d03ba 0x200401084330396 0x1b7456941dd89ba 0x1ff41bf88cd0d9e))))))))) (q (q (q (q (q (q (q (q (w 0x11743f983e503ba 0x200401084330396 0x16e4163402189ba 0x7761b78af48397) (w 0x1ef2163c48b0bf5 0x1c3c36e8a010296 0x17843fe837f119a 0x10cc3fa8021082e)) (q (w 0x1c6e2f080208d4b 0x1fdc24886a5120d 0x842c387bb0fde 0x1cfa352c4330fea) (w 0xec44c9473f877e 0x1b8c3a084bb0bea 0x169c45787558922 0xd3c3ff852d1472))) (q (q (w 0x1fd424886a509ba 0x1cfe39f8ada8ebf 0x14b445787ff0e22 0x1fd401084dd0a2a) (w 0xee41ae83a88f3f 0x28041fd80cf0e3e 0x1ff41bf89c30aaa 0x175c2d385f50bc2)) (q (w 0x23343a086bf0dba 0x161c3f787f7115e 0x124435284dd0042 0xd763cf875f0fea) (w 0x1ff44e183dd1435 0x1fd439f87fe8ebf 0x8428a88af0e22 0x14cc2f0875e8e7f)))) (q (q (q (w 0x137401087f10e7e 0x1fcc3fa84910d4a 0x16e4358435d86ba 0x841ae873f8bae) (w 0x25ca1aec6a509ba 0xee41d980590046 0x28041d783df07ce 0x12441bf89c30e7a)) (q (w 0xd1c46686dd0d7e 0x1be41a384ff15b6 0x14543cf87510ff6 0x843dd87ef0fee) (w 0x175c26e475f8fea 0x106445946a58d4a 0x17d42a887550afa 0x154c3ff84910e82))) (q (q (w 0x1c6c3fe837f1386 0x1afc35285a70bea 0x124445788cd0e82 0xd761ae875f0fea) (w 0xd74071846d13b5 0x1ff220cc4dd0042 0x1d042fa85530e36 0x10642eb85a7115e)) (q (w 0xd7401080e308da 0x14cc39f441989ba 0x38c23684190ffe 0x106626e835d0042) (w 0x11b420c848b0991 0x1374010835d01c6 0xd7617d86b68043 0x176a20cc55f0679))))) (q (q (q (q (w 0x10fc4e344dd8b76 0x16bc12a85908b77 0x1a962d485f88b5f 0x147e28f81c309f9) (w 0x16d235bc2cb0625 0xc4a38dc6a70e56 0xe544cf472b85a6 0x1d5628a85108e7f)) (q (w 0x10b23afc0f714a9 0x11da090c3f30242 0xfcc216479f880a 0x1ce039818e8f77) (w 0x13ea260c43d0981 0x2bc028436386c6 0x1ef620283f689f7 0x1c923fbc7310b91))) (q (q (w 0xf9420f47258d9e 0x241e0ac818a9167 0x632484c3e50839 0x23e41714953823a) (w 0x267e12882aa9327 0x1fd24e3c4110679 0xc0c3f647f58c06 0x24dc26583130fd2)) (q (w 0x1fcc1f287490d92 0x1fc421989a708ba 0x35c40087fb0ff2 0x1ac454e85330a5a) (w 0x18043ff85ff1006 0x843fa84cd0042 0x138453686fc81af 0xf443f988010ffa)))) (q (q (q (w 0x269c22e84670b72 0x17742ec843308da 0x15f42a88a9d0d62 0x1fd43fc87f101ae) (w 0x17fc40186010ffe 0x2a7418b40d78042 0x35c2ff88030af6 0x1b2601086010ffe)) (q (w 0x200c23384150bad 0x273436480210bfe 0x1fc430087ff01ae 0x8601087f50ff2) (w 0x35e19e839d0af9 0x2c2220ac52d0a15 0x1b262ed83130822 0xc4237ec54f0bcd))) (q (q (w 0xdd429c4749846e 0x1fb620685bc8fd3 0xa4c2ec47f18bb2 0xabc08e82748feb) (w 0x16c455947f98556 0x54c24247fb8b66 0x273e0ac89128ffb 0x272511c45f085d)) (q (w 0x91c1194a318432 0x295617d85fa9473 0x12fa536c37f090d 0x148c5594a958782) (w 0x56c4e74a9d8a42 0x129c252833c939f 0x5c00989129563 0x16a42c74ad39022)))))) (q (q (q (q (q (w 0xdc11481d695b3 0x2b4e0068ad295b7 0x8c209cc0eb0271 0x10141fa424b8496) (w 0x24241f2893a95df 0x2c0e10382349277 0x269a582c207045d 0x63a585c46707a2)) (q (w 0x101452c4b0d82ba 0x2c3e1bf854894b3 0x2c460b281631225 0xc4a569c81115a5) (w 0x2c561848b13859a 0x2ea58bc3090625 0xc24569436d86da 0x2c6e45588ac9633))) (q (q (w 0x10ba2e1c5c30be9 0x2c7e0c88b1d8072 0x268a590c30315a5 0x178440c4b23873a) (w 0x54c4b24b25902a 0x25944c28998964f 0x2bf42eb4b2985f6 0x2cae12d859095fb)) (q (w 0x144c28a81bf1161 0x1bdc2c848b18a16 0x19e633c82228def 0x19be4cd81f30cdd) (w 0x23fa596c7bd085d 0x36c0d84b2f824a 0x2cce2ab85f69663 0x10b459ac36906ad)))) (q (q (q (w 0x7441574b378862 0x6bc0d682349673 0x2cf60eb85129677 0xb8259fc1250321) (w 0x47c0c648c39186 0x1e2408f877c9683 0x2d160e386a89687 0x2bda5a3c2750559)) (q (w 0x9043b14b4983b2 0x2d3612d85929697 0x164a5a7c95b1109 0x246410f4b5192f2) (w 0x2d5612d829c96a7 0x2d5e18f84e512e9 0x2cd25acc08b0445 0x2cd6218842d0072))) (q (q (w 0x2d265a4803715ed 0x2d6e01b80390a25 0x10b25aec3cb1129 0x23ba1f8c3f10816) (w 0x4aa5afc123023a 0x64a5b0c0090022 0x6fc4cf4b6396be 0x2464310821f05be)) (q (w 0xaac0918b30933f 0x71c4344b65855e 0x2da6296850c96cf 0xb7a4fdc3b113f5) (w 0x10625b5c25305ee 0x1dc4ba441992ba 0x3940b7407580ea 0xd1c1d64077829e))))) (q (q (q (q (w 0x2dbe1e1857296db 0x245233ac6750449 0x2d9c4064b71838e 0x2dce1e1876896cf) (w 0x12f25bac15d0319 0xefc1d54b778942 0x263e4c785fc96f3 0x19ae0fc86150cd5)) (q (w 0x1aaa5bdc2470ee9 0x2df64408013001a 0x4c00681af045d 0x4c00681ad037a) (w 0x26c0c84b7f837a 0xeaa5c1c1111703 0x2e1e2438b858eba 0x8c4117806b1549))) (q (q (w 0xbcc2f18272954b 0x2dfe00b8b7e9713 0xac25c5c40707ed 0x25b208bc1cf022e) (w 0x2e362bf85830732 0x6e25c7c2f10469 0x6325c8c0990136 0x2b841aa4b938226)) (q (w 0xac406f8952972b 0x2e661f28a96972f 0x8d25cdc09b0325 0x58c47f41cf839e) (w 0x2cd25cec82302ca 0x49c0c841298252 0xf6619b83d8973f 0x2e863dc844f0ef1)))) (q (q (q (w 0x1e8a5d1c9cd0b05 0xeaa5d2c8230926 0x10c03a4ba7926a 0x8bc04d81da9753) (w 0x3f40244bab8462 0x186437a84d68093 0x2ebe1bf83a8975b 0x276a5d8c37f0755)) (q (w 0x2d024edc5390fd2 0xe6c0c24bb382b2 0x5ea5dac4a70996 0x58c5a04bb782b2) (w 0x2ee609389289683 0x24a25ddc2cf0019 0x2ef60938091012a 0x24a401c8b2d0251))) (q (q (w 0x178c1fb4bbf82ca 0x2f06218842f080a 0x12ba5e1c5a90ee9 0xb525e2c4c913a6) (w 0xa0c1794bc78516 0xbcc06d8b889793 0x1b2e36588b29797 0x2025e6c3471025)) (q (w 0x20605c80bf0736 0xc4a05fc34914fd 0xdec4fb4bcf8606 0x5940c74bd18702) (w 0x5fc1cf807e97a7 0x10cc2664bd582f6 0x2f6604d823497af 0x2f6e1988333095d))))))) (q (q (q (q (q (q (w 0x25825eec2270629 0x2f6c4ec49618922 0x122c21984c897bf 0x2f8e1d88bd697c3) (w 0x14325f2c70713e5 0x2f9e2f285e309c2 0x2fa61e783d50679 0x2fae01a803b0465)) (q (w 0x2fb62a785e109bd 0x17642ed83750a69 0x10341998a3a8a6b 0xf622dec5350b7a) (w 0x145c2b743d98666 0xcac4e68af49477 0xdfc5374bef8666 0x2fc64e684c494df))) (q (q (w 0x29b25f9c7070a89 0x2f125faca0d126e 0xd5a5fbc4c90822 0x2fe61fb80dd0016) (w 0x231630085531189 0x15125fdc5d50fd1 0x23dc1114bfd83e6 0x30063888b6e97ff)) (q (w 0x1d4a601c2cb0555 0x1e0a45ec4d3117a 0x1e02602c8310886 0x1ad2603c81b0886) (w 0x1772604c77d0886 0x6b45b24c0b8596 0x6f40098017181b 0x10f45a74c0f801a)))) (q (q (q (w 0x110c3c54c1190ce 0x10fc4384c13887a 0x1e2260acc130f32 0x2e5a60bc855089e) (w 0xdc44e34b97823a 0x271e26689d30992 0xf6a60cc34709fd 0x218a60dc333066e)) (q (w 0x23ba60ecc15182e 0xdac50d4c1f9252 0x10fc3c9436b8852 0x10fc4374c2190d6) (w 0x1b41174c238f2e 0x309e1b98050984b 0x23d2612cc250465 0x1062614c33113f2))) (q (q (w 0x17745c685d9081a 0x22cc39285948833 0x5c370472587ca 0xb3c43c8bbb0026) (w 0x30b61df88169857 0x93a617c9a50999 0x522618c9cd17d2 0x4444894c3381e2)) (q (w 0xc9c2704c358216 0x29662128a5889c3 0x15825c5c0e11715 0x49c5af456189e2) (w 0x304e6098c1696bf 0x30d239fc3230e7d 0x18044cd4c178226 0x1f2600b87c89337))))) (q (q (q (q (w 0x2662352c5ff0d49 0x44455749998c02 0x2bc61b78af0986b 0x2d8a580c3351601) (w 0x6ac5ab48d791ae 0x28163048a0496af 0x2be238fc31d0e3d 0x13ac38d4af98016)) (q (w 0x2ca63008b288e37 0x271a335c1a70cd5 0x256c29a49c789de 0x4a601a81288a6b) (w 0x26ea514c6051451 0x17fc4f049bb8012 0xd3e304834e93c3 0x2aca0f0c60503c1))) (q (q (w 0x139c54e4ab389d2 0x1fee27487fa953b 0x1f2255ac6051569 0x180457547c9837a) (w 0x2a063028a8095d7 0xeb2337c6010cdd 0x2d8e1a383c10116 0x2dfa566c0351599)) (q (w 0x30de18b83150516 0xc5c61cc2cf16fd 0x3bc0ac8bd49877 0xc4a077c0110612) (w 0x13f25eac2cf0fea 0x245414c3d89a6 0x31061e0875a987f 0x25b2621c9a714a1)))) (q (q (q (w 0x269c2664c458662 0x312608e8264988f 0xab2625c3930709 0xb143584c4d850a) (w 0x13bc278857e8d63 0x31461658316989f 0xaba61bcc4f186d 0x311429b4c53806a)) (q (w 0x31560ac8952988b 0x6b262bc1d10a69 0x316e0098c59837a 0x14e262ec0711549) (w 0xb0a62fc50d15c2 0x28f2313c6270d1e 0x312400b468f8916 0x474573895298c3))) (q (q (w 0x318e0ad818e95cf 0x25c0c84c658132 0xcdc2038aac98cf 0x2f7c0b64aad8666) (w 0x10c04480a882db 0x31ae03389ba98d3 0x28aa636c52d0bb1 0x48c5a34c6f850a)) (q (w 0x2d1e3fc81d90016 0x31c62ec82890559 0x2262639c2fb0d49 0x224a63ac88b0a2e) (w 0x2cea63bc8870a2e 0x6f40068013002e 0x4c00b86a898f3 0x21d41628c7b801a)))))) (q (q (q (q (q (w 0x4c00b86b498fb 0xb2c63fc885001a 0x2e542894c81858a 0x17e43fd85fa972b) (w 0x32162d488609907 0x279a4dec9bd0555 0xab21d0c57d0742 0xf942c74c878236)) (q (w 0x322e25389a49913 0x6da1e4c3c91565 0x16a44404c8d85fe 0x16a45be4c8f910a) (w 0x3400980170d6a 0x5c0d94c91991e 0x324e276800d0026 0x6b264ac2630f91))) (q (q (w 0xf0c3ba4c97802e 0x326e2d488949933 0x1eda64ec49b0f71 0x16a440d4c9f8936) (w 0x301e603880a9943 0x1d2651c5170b95 0x5c40b780e501ce 0x2664306899a80eb)) (q (w 0x39e22188b281cb 0x17720b8c03718a5 0x13f2306c37106de 0xf0c07246f78dee) (w 0x31166228b8c98a7 0x28a2652c1d10555 0x1d3c3524ca78886 0x302a655c5ff1953)))) (q (q (q (w 0xd1c28047f18fe2 0x17643f685dc995b 0x32c612d829e995f 0x32ce2ec82cf1925) (w 0x2d0e20b81251685 0x32d608e81230ef9 0x1e3c00980170ef9 0x1b8265bc78f001a)) (q (w 0x21e400b8013001a 0x5c00681ae9973 0x32f604587629977 0x8ba65fc52d15e5) (w 0x892660c1bf03ce 0x7cc40a4cc38116 0x3dc2164cc5900a 0x1acc24988fe998f))) (q (q (w 0x1acc0cc801a9993 0x6640cb87589997 0x5fc033807e999b 0x81c1184ccf830a) (w 0x76c004803719a3 0x33565d8881499a7 0x1aea66bc0130035 0x21d463d46bb8c36)) (q (w 0x336600b8b7c98f7 0xeaa4d9c9b305c5 0x28aa47bc22111ee 0x1b745364cdb84a2) (w 0x2d4e5a985fc99bb 0x337e40d81c71119 0xa72670c6010ea5 0x103446d46878d0e))))) (q (q (q (q (w 0x339601a818c99c7 0xa8a343c1c70d0d 0xa040db4ce784b2 0x2d32140c4eb03be) (w 0x13e45aa4b4d87ca 0x17f4398868d0b96 0x1a043964ce9915e 0x1a0613e825f0b6a)) (q (w 0x11c42ed89c70bb9 0xdcc05880508e5b 0x13cc27785d68163 0xd1c1bf8886938f) (w 0x221a675c3ad0756 0x234c40a8ced838e 0x154c5fe4cef8446 0x33ce123831499e3))) (q (q (w 0x33d630083c30f39 0x172a4c9c993090d 0x12743534cf7917e 0x63c0ad88ee99f3) (w 0x2a261e28a8899f7 0x131e2458433098d 0x33e2373c44b0dcd 0x16cc5d6449f893e)) (q (w 0xd9c5194bad8b52 0x8c0e64cf98a16 0x12ea011c21f0442 0xadc30c41cd8b86) (w 0x32142e545c38576 0x57e0af88ee99fb 0x17162b785c50bed 0x2caa67fc1591249)))) (q (q (q (w 0x63a595c861190a 0x8041184d01812e 0x144c5ad83549a07 0x124425f4d0595c2) (w 0x34260ad89d09a0f 0x22e2685c4710bb5 0x18b42ae4d0d877e 0x343e1eb85808abb)) (q (w 0x344626484a517d1 0x29c44fc8d13899a 0x241e08589069a2b 0x1ea425083c11489) (w 0x17ec29f84869a2f 0x346658a865a8a7f 0x2c5c4ea828d199d 0x34764da865a9a37))) (q (q (w 0xc5a68fc3090cb5 0x2912690c31512ce 0x21541e58d238942 0x217424d8c529a4b) (w 0x2c543d482fb0bc2 0x92442f82371042 0x314e32d82470ece 0x176a693c61d19c1)) (q (w 0x2c0a694c5b9059e 0x56c0958d2b8076 0x3bc5c8818f0322 0x34b454587a89a5b) (w 0x314c2f0885d0aa6 0x196c1238821106a 0x2a2e124885f0c02 0x314e30083cb1a0d)))))))) (q (q (q (q (q (q (q (w 0x24ca692c6011a49 0xb3c58b4d2d81ee 0x64407b8a069a5f 0x2c5c07782b31722) (w 0x34c632d880b106a 0xbec30089dd0d29 0x218412d8d310f52 0x91c42f86011516)) (q (w 0x2a2e410880b0492 0x3472698cc1d13c5 0x2fa42664a8b9516 0xa14141892c9a67) (w 0x504018897c925b 0xc61458291028a 0x2ba269ac4930ff9 0x11a45f44d37958e))) (q (q (w 0x1a5269cc4c90996 0x18146514d3b84b6 0x34fe16783129a7b 0x2a345d14d418cb6) (w 0x20d442c885f127e 0x7c430b4a8d90b6 0xb7c0e280c70dea 0x2d54658898b09aa)) (q (w 0x20cc4308b2b04b6 0xe7419e40c78f96 0x2ff25d1c58112ba 0x8726a1c55709ae) (w 0x70414e421d92de 0x154c2b7496f8576 0xa061408ad49a8b 0x89411b81c71519)))) (q (q (q (w 0x7044e04a8d8442 0x2b560f481f1038a 0xd5401c803d0311 0x52c26d8ae10a26) (w 0xbd42ab85fa95c3 0x55430583150c4a 0x215c419849102ae 0x2b8442e86030f96)) (q (w 0xb8a570c23710aa 0x70442d8ae11492 0x8dc0df81c7038a 0x2b865b58221044a) (w 0x704500805d1381 0xc5411b821f038a 0xb9417182f505f2 0x215c4198ae10eae))) (q (q (w 0x23ec46686dd0f96 0x17f448c8a0d123a 0x2172570c8550c06 0x20846a3c1f30bc2) (w 0x202c5708a8b0fe6 0x2b864108a8b0fe6 0x87c50381c50211 0x189411b82b30c76)) (q (w 0xbd417c83150626 0x283447d8b6b05be 0x32aa084c5fd1232 0x33c08482db0922) (w 0x1a344b787cb10ae 0x96c42a86030bfa 0x195c67484d48213 0xbdc18986250566))))) (q (q (q (q (w 0x262c0f981e905ea 0x25bc34e81091432 0x1a343988b2b0b26 0x17f445788fb12f2) (w 0x2184642825b141a 0x1f2c42b886315c2 0x208454587f31016 0x3502084c8550c06)) (q (w 0xbd46a0463b9a3e 0x283447d82e30d3b 0x352613e85f899d3 0x2bca6a5c4910bf1) (w 0x26642d3893f1966 0x263a6a6c85b0bf2 0x18ec4ee498f83e6 0x215430186951a9f))) (q (q (w 0x2b8434e886104b6 0x42640588210212 0x185c4e086f51a85 0x8940e381c50382) (w 0x178442e81f3131e 0x28342fe87071232 0x161c3e588571066 0x218c2ff815502ae)) (q (w 0x2b860a5818f0106 0x3dc1118aa10541 0x350e0c7818d0106 0x283447d8d4705c5) (w 0x1fcc43185ff15c2 0x2b86410880b1516 0x1fea6a3c0830445 0x3dc4864d51847e)))) (q (q (q (w 0x8dc0c8890d862e 0x354e112821f0106 0xb640c780830439 0x152210ec14b05b6) (w 0xa7c26b89c100ba 0x64431280f70cae 0x20c0e381c50382 0x246434688d3043e)) (q (w 0x7cc50685fd0e0e 0xc5411b85e110ba 0xbd417c82f71536 0x20cc43185ff15c2) (w 0x208440587cb10ae 0xb6654587f30b0e 0x19c447d8d4f05c5 0x23ec0a582e295c3))) (q (q (w 0x354c0418685031e 0x2b846a7c1f3044a 0x71c2f0885d03e6 0x151c03089c09aa7) (w 0x154c11d898f0e12 0x884546860119c2 0x20cc0a5818f0106 0x7040e287cb10ae)) (q (w 0x21740f98ae11a9e 0x165c65940618bc2 0x33a4300893f0a1a 0x2b846a781bf00c2) (w 0x216c2f0885d03e6 0x18ec3d440619aa6 0x266a030c06105f6 0xf3c42f87670482)))))) (q (q (q (q (q (w 0x132c4d383b1079a 0x1d046a6848b0992 0x216434c86930c3a 0x269a349c7f3106a) (w 0x2a3626584cd094e 0x1fcc405806105b1 0x18608488211516 0x1a54346814b1a85)) (q (w 0x2b860e382d98bfa 0x32ce0c885d31a59 0x186c4c58abb0545 0x33a6338867311f6) (w 0x218412d81c715c2 0x96c16c4ae19016 0x351a16cc5ff10c2 0x3dc18b8191046e))) (q (q (w 0x230e46189330566 0x7a415b80cf16ad 0x31c595859303e2 0x23ec4bc868d05be) (w 0x263c50685fd0d2a 0x32142ff886104b6 0xb62063c1c1038a 0x31c430825b19d2)) (q (w 0x218c2ff880b15c2 0x71c4678b54818f 0x148c4e6885e85b3 0x13242668619094a) (w 0x7cc26a84330dea 0xb9459585cd0b96 0x1a0c47d89790e62 0x215c5aa821d0d0a)))) (q (q (q (w 0x96c41a87cb10b2 0x8dc16c82f705f2 0x2a6c17d87a9062a 0x21842ff8c8505ea) (w 0x281c55d8a18843b 0x161459584d503e6 0x1bd42ff886104b6 0xb6410e81c10c32)) (q (w 0xbd417c82f71536 0x215c43185ff018e 0x31e40588610f96 0x208210ec25b19d1) (w 0x874461863b13ba 0x202c430825b038e 0x20843f98061018e 0x347216cca8b0212))) (q (q (w 0x32cc0418223046e 0x281a10ec25b043a 0x3dc37981e90502 0x1c8c0c6861505be) (w 0x52c0aa81570c42 0x20cc34a85fd0ea2 0x8740e2825b0f96 0x2084030886105b2)) (q (w 0xa0654587f31016 0xa040f9869305bd 0xb64405886104b6 0x1fcc0848061018e) (w 0x1322140c8211516 0x14342708b0b15fa 0xa04300885f127e 0xb6442d821d037e))))) (q (q (q (q (w 0x202c430883510b2 0x20843f98061018e 0x31c34e8a8b0212 0x1fcc410810900c2) (w 0x16ac2c840619516 0x31e37981b709aa 0x132a084c2370629 0x102c5d1421d87ae)) (q (w 0xb66589865a8503 0xb7a2c2c2d31a15 0x1244502459383e6 0x18ee66d898e8b57) (w 0xa2629a82890b79 0x2c12341c4d30b29 0xdd45294685984a 0x1a7604587668d27))) (q (q (w 0xb92461c517118d 0x6fc0c4814b0e9a 0x7cc469821f0106 0xaaa0c4c9190c42) (w 0x28a23a6c2850516 0xfb2467ccab17c2 0x25c11846c58d8a 0x26361bf898c927f)) (q (w 0xf3c4eec9a70991 0x27345464a8b8996 0x7cc4d94a9b894a 0x239e1ea88e69367) (w 0xc614280310551 0x196a154c4190afd 0x2b860308419858a 0x2b865708d1f0625)))) (q (q (q (w 0xb2c29682491455 0x2c162d487b695fb 0x1c4a595c08b0441 0x2a7c44b4ba387ca) (w 0x30965028896953f 0x32ce18c831d0845 0x6fc10d82330041 0x260a10dc2370106)) (q (w 0x336e37c8983868e 0x2a5425e843d0eed 0x1ee462084c0952b 0x1dca260ca950942) (w 0x21b254ac3c1077e 0x124454c4ce98c02 0x3c0eb894e9533 0x6f40098cba9a5b))) (q (q (w 0x71c1a388bc9977 0x33664408cd89a87 0x2db26a3c08b0ee9 0x17725ffc1c717fe) (w 0xe3c55545dd8a5a 0x142a2fac5f50bf2 0x121a555c3270642 0x283452289370712)) (q (w 0x32545154d4d891e 0x57e0b0815e9a9f 0x586006801719ad 0x224a66bc0510291) (w 0x2a742b94d539302 0x355e1a38a2e9aab 0x9e24380270909 0x176a60cc1c71831))))))) (q (q (q (q (q (q (w 0x5c3594d598526 0x28226adc013001a 0x5c3564a0982b6 0x16526aec013001a) (w 0x149a6afc25b07ca 0x56c37045278382 0x358e0ab86149ac3 0x358a6b2c33f1679)) (q (w 0x16e42ec4d6382aa 0x35a61f089729acf 0x30f24bfc97f0449 0x345c3b34c3d838e) (w 0x221c5b187709a2f 0x2d8e5b187629ad7 0x145c60c4d6d9052 0x224c59387b89adf))) (q (q (w 0x283c6204d719062 0x7cc4474c419172 0x22c3374d73905a 0x17f26bac76916e6) (w 0x35e60f98d77933e 0x1d9a5a5cb4b1059 0x349642f87a91a4a 0x31fa6bdc7411331)) (q (w 0x35726bec313058a 0xd1c4444d5d90fa 0x1ddc22787589aff 0x360625e84bf0782) (w 0x360e3c4819b0ecd 0x1d6a0b0c76d02c1 0x333666687790336 0x361665b81971ab5)))) (q (q (q (w 0x278a45bc8b71b01 0x36262588d8792c2 0x12f26c5c4a10f71 0x12446c04d8d8922) (w 0x36461268d5c9b1f 0x12f425f83bf1151 0x12441a74d938962 0x365e248874a9b2b)) (q (w 0x36662588c1d152a 0x1ed26cdc9e119b1 0xd3c6cec795032e 0x32dc0cb87ae9b3f) (w 0x1d343fc4d859b0a 0x218c64285f89b43 0x60420980f2990b 0x2d3c3e440f382f6))) (q (q (w 0x284c2b385c88303 0x29426d1c7511156 0x26562cc85a1132a 0x36962ec85050b49) (w 0x369e21485d10a15 0x369c21385071815 0xab46018da50b2e 0x109c2894507932a)) (q (w 0x29442ec866d054e 0x2654283859f0b36 0x141e20685a4854f 0x165e189830918b5) (w 0x1fc22cdcd9b18fd 0x1dd2336c2cb18e2 0x313c00949958782 0xb140ea8c97049a))))) (q (q (q (q (w 0x316e1268c4f1256 0x307a638c9e11129 0x278257bcaf703aa 0x256c6a74d9b8566) (w 0x31c444b4d4f8596 0xccc1ba8b0698e3 0x28ac13187f114a6 0x2f0c4564b078596)) (q (w 0x22ee3bb88bb0ee6 0x2e9e37183c1174d 0x4c0de800d192d 0x25a64578968992f) (w 0xda423d4da78a2a 0x25a26d4c42d0862 0xb2c1534dab8a2e 0x1bac6d184ba854f))) (q (q (w 0x2c546ae4da3919a 0x5c0d68c029b5b 0x6f43e4800d1b5f 0x277a6d8cb150026) (w 0x1eda213c03d084e 0x1ada4efc7b91956 0x31b43f88db38526 0x362c4f14db58a5a)) (q (w 0x36c64ad8db09b6f 0x237412b8553018d 0x127c34882c3036a 0x25e42e485210a46) (w 0x28346d187310e82 0x1e642d489e1115e 0x1e143c187950f2e 0x9920dac78d0ef6)))) (q (q (q (w 0x35542b8410d821a 0xb0e2968c0a84cb 0x127e127829311d9 0x1a4665c8d790f89) (w 0x23122dec95b0b79 0x154c50948ed8a2e 0x35e66c58a049aab 0x22bc37184c11a2d)) (q (w 0x362e3d78d5a9a2f 0x22e445d83cb1195 0x22ee457873113c6 0x12c445d843d1a49) (w 0xc0c6ad48bb8b82 0x1a423d7c7af0626 0xc4c18b82f5046e 0x11da348c5e1162e))) (q (q (w 0x31b415381dd0b6e 0x36a2153c5e10586 0x99c2d087c90676 0x34c2692c127055a) (w 0x3334698c4b112c2 0x12c41538d250d22 0x1f1431d8cb8854f 0x86458b831305ea)) (q (w 0x99c2e081808c77 0x1a4615382191456 0x240b8816711ad 0x49c15781d911af) (w 0x1a4468b8a61082e 0xa9c31d8ccd0432 0x35b441042a78bc2 0x1db40cd86ca8c77)))))) (q (q (q (q (q (w 0x303468f80131822 0x6f424880f7024e 0x9d41568b7d196e 0x12c462a8b170626) (w 0x26442a584148d23 0x49c23b860d06d2 0x14b4636866d081a 0xd743d442c38586)) (q (w 0x22da1b4c82110c2 0x2be43488961199a 0x179c25882a70586 0x10cc6c442c3854e) (w 0x2c5c4ac8ccd14a2 0x8645a38a2b1892 0x2d1a206c2c3054e 0x312446b4415962e))) (q (q (w 0xabc20b8b4703b2 0x10546668d31024e 0xb0c1538219081a 0x36042508ba0854f) (w 0x22bc3718ccd1882 0x8641538ab68587 0x1e5421f885e854f 0x1d6c1e587b4881b)) (q (w 0x19b6610885c882b 0x1a463c1843f1041 0x105645c8a0f0829 0x2ada45bc9890405) (w 0x5c460648d78432 0x25660c6819102b6 0x262662a81271256 0x29844ac81231819)))) (q (q (q (w 0x264658b81bc92b3 0x11da4accd0912b2 0x17646d284050a62 0xd3a0e5c2670396) (w 0x34c46ce84b112c2 0x72c5bec4b1183a 0xa4c51582ad024e 0x93418582670e9a)) (q (w 0x12c410c8313062e 0x2d920e5c2a712b2 0x1ca608cc0d03aa 0x48c55740738122) (w 0x34244c88c0c9843 0x28a24c8cc551842 0x26441534c498b52 0x158c03986fc9323))) (q (q (w 0x11dc1978337181a 0x176409385310a0a 0xa4c6268a2b0bb6 0xc2c45b82850e9a) (w 0x308435b8317049a 0x65c4ef447795ce 0x258460e81b513c6 0x28ac09384f50962)) (q (w 0x9341858285189a 0xa54189831705ea 0xa9c0e5899108ee 0x2e7a0dac2190962) (w 0x367c4f141cb977a 0x11de0288146854f 0x11d435b8db10615 0x24a4195832f08ee))))) (q (q (q (q (w 0xab40b88c0d04ce 0x6340c8806b14c2 0x11d40a244778226 0x9d4143832b065e) (w 0xab40b88c0d1312 0x44c0c6819100d6 0xc2a13acdb118aa 0x11dc13a83130062)) (q (w 0x25640b344758226 0xbec34a447794c2 0x240435982510dfb 0x1ac0a58ae7055a) (w 0x11dc13a818d0322 0x6440358475186a 0x12c40da8113031a 0x9d60cd8a10836b))) (q (q (w 0x1df435a801b089e 0x31540da82cb0592 0x4c6278d9888ef 0x49c03280f3061a) (w 0xb140ad818d031e 0x256662a82cb0592 0x360a2cfc59f16b5 0xb946c781f31ad6)) (q (w 0x23c431086e30c76 0x167c3a985fd115e 0x52c16582c90bc2 0xdc1588251031a) (w 0x256423b81230322 0xcd400642e5836a 0x10bc56683ef08f6 0xb2416284b105ca)))) (q (q (q (w 0x48c0c880390596 0xb960da895908ee 0x10c46d485090a0d 0xb946668d8688ef) (w 0xb2416584b1183a 0x168c2874507836a 0x167e035809c8a1f 0x6340c8806b1506)) (q (w 0x86428381270b47 0x7645cb42e585ca 0x1ac0b345078016 0x31fc6d38b8c8c77) (w 0xacc2588c1d049a 0x256400b81ca92b3 0xb1412685e1189e 0xb940da82cb0592))) (q (q (w 0x6cc62c8c5e92b3 0xb2c1628c551a12 0xdcc02949899842 0x2df24c8c0b9017a) (w 0xb244ac82e51312 0x2e5a4c4c1b50596 0x9b41f9812108ee 0x12c44c481270396)) (q (w 0xb940da82cb0592 0x1ad46d586ac88ef 0x361438749898d52 0x30744ac89891a12) (w 0x308423b85070396 0xacc258821905ca 0x6d416582c9058a 0x6342cf819085cb)))))))))) (q (q (q (q (w 0x22d24acc12708ef 0x32dc63f8c91089e 0xb9416482c50566 0x6420dac1b50596) (w 0xb9609385071692 0x3dc35586cb16bd 0x22c3bb411d823a 0xac417781928d97)) (q (w 0x2c2177c1d516b6 0x4545a140b1805a 0x28460898cb493bf 0xf42530c33517dd) (w 0xcac61443d18672 0x2a263008a889687 0x28ea4c3c603130d 0x313c4ab4a3b8c0a))) (q (q (w 0x146619a851892af 0x2ab25a4c28b1899 0x13a43864405880a 0x2ab60d58bac8e1b) (w 0xc22aec4e90ab9 0x6a456a40318516 0x27060d489c095ab 0x1fc254cc6031531)) (q (w 0x256c14447f18596 0xaa662782a88513 0x9920e6c6070399 0x65403a42658bfe) (w 0xf4619683d080eb 0x1b9a5a1c3351685 0x180c6a546e78c0e 0x14661b7851896fb)))) (q (q (q (w 0x1e72556c4eb1559 0x313c140479d8c02 0xb2c6da8d4e8503 0xbbc0b28928973f) (w 0xbbe0938b41031a 0x32a25d6c3c10755 0x336463f8d8b0942 0xc4c17a83050606)) (q (w 0x362c6c28b7697df 0x1940d782f296ef 0x6340798035054a 0x5741828c55031e) (w 0x173439d86eb16ee 0x6f463f8c91183a 0x2fbc15982c50f82 0x12c42f18b9f052a))) (q (w 0x64239dc1b50432 0x2e7e5a0818d177e 0x6d42f1873b024e 0x362c2a989868e77) (w 0x261e65c8d5d1922 0x15bc1e585530ee1 0xbbf8ae6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,15302295687),(9,15302295691),(11,15302295699),(13,657604719695413264),(16,1425454),(17,747804643539490373091471999016),(18,100957333674372041076719688),(19,856689267492560256311295688710),(21,130868802688602808906743815),(24,6973693518110090510480),(36,25577393810342749760629556947743772732714110763015),(48,117660227911766),(49,129660024460957366941220875),(52,792727552393306248),(57,13624287371),(58,3166841946425577600608726120151796729356886022),(59,85837127663781805736271891),(64,6493956555211755569288),(88,14026924169),(95,30226355597675110108250122),(99,549957784193497929607120731413282958934050),(107,596757225045801650684908077250),(110,1089989871509602502),(113,1094498417932353582),(114,4169446096401391386672),(115,12618117945200002408470),(119,99516339609744),(121,56826155056903920744022156),(132,1540145),(134,828762948898070675),(139,824256600088977543),(142,40212858927350778160293219485480583200),(144,1094493471136735379),(148,968389380887666823),(156,381162111102365694651421744963710412275720),(175,7896048723000072126550),(176,12080775184),(182,8301953663161263456302),(184,101167351849095),(186,121508115734677),(188,121508719665298),(192,101167150817400),(196,130872972157213357795311663),(209,80273610948643),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,837770144595583023),(219,14905419600110310195234),(220,873797843311214726),(222,1597620),(229,118209782104209),(230,940940819793613608619046830160),(231,824254950485901447),(235,100067236438150),(236,126455515504774),(237,126456052375686),(238,1085496168560664777),(240,113652604392412726822567977),(250,2170465435547780508135207559380998),(252,10994520702001000833034),(253,10994736874783114616842),(257,102266259726474),(258,128654538793098),(259,128655344099466),(260,1053944579064422538),(269,3288653839),(270,132506252443793),(293,1085463728873414798),(303,11289920813158069854226),(304,11289920815357093109778),(306,7464226349788575595481029014847522),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,576514084523155473),(320,8892326058356624605360),(324,9187568551774012244147),(327,123709554401361),(339,72541305245646266477281368),(340,9187564043773922443440),(353,9150287705674355834977),(355,1711489363026477116),(364,117660361891926),(370,8929260077799701930158),(375,1040455773166461111),(404,14794739153262386675778),(423,62128917282904),(424,1089998117913944265),(426,117661167575174),(427,126457260597382),(430,114860719424489438063321117),(433,13208332681419164295238),(434,127243279833567804797796360),(436,7708172398804426272002836628766806),(437,8597218685024632193218),(438,7674741834561635860620),(446,576523981134954583),(450,13691871370),(454,183624683593798),(464,1085496168627699853),(484,2292182181531633852519286414000145),(488,8892389116998885998797),(492,123159598211216),(502,12470512451469814947858),(504,995413729444282515),(506,117661972979858),(507,133055135768722),(514,1080987619922960528),(516,66498705311953524133896332),(518,8855401009271242760281),(522,72541305209617469458284576),(524,117660160811094),(531,14564253847),(555,9187505488733838868674),(560,8560329705974532849858),(565,9187505488733100589209),(569,16711549081),(570,8264979115719921967248),(571,95667579125894),(591,75264672256571311836741776),(597,15034196124),(598,2312442300355490579888528234397714),(608,871584746813756560256791142432),(611,123709017530457),(618,194620672491619),(619,194621209362531),(620,194621209395299),(622,1121515068766748853),(623,16242229475),(624,16242262243),(637,900817241850847366),(643,126456119541907),(647,73450803871286449283686566),(652,136905439715529),(655,13208413748962376736809),(659,152463948567078497995445275019153089290274),(660,14905509701243808317480),(661,13282196226605859799080),(666,1121530463741853880),(667,136355080093896),(668,136355549880520),(670,2069053393575331976329668780900358),(671,940939006663134092958282113050),(686,277331515939561726010775109666),(688,15906717917),(689,16108069068),(706,136905574064281),(713,11585037196439035723823),(715,8412544051762749915270),(717,1117025760575160376),(719,783711556978466950),(721,837765198672740496),(725,193521630584864),(727,1666395090622799925),(730,13724918087124272185396),(733,12618009843415447429145),(734,9187568551774012244148),(735,136355885252797),(737,123617129618052973334986786),(738,7708226811946639649682388093968432),(745,1163291),(750,1121528813870317752),(762,517250467720795867750913541548476402827330),(766,3539072),(773,14351864145614343323654),(774,136903225057464),(775,14499438098204019736582),(776,127242025229758921382625287),(777,123709823754385),(778,14942159955973048975366),(779,15089733908562725388294),(780,15089887040847405711394),(781,3449143),(782,3481969),(783,2810167),(784,3547451),(785,576511335341711389),(786,14315123789751604543522),(787,247605237042488134778759692312),(789,3252489),(790,14647165183078376472610),(791,3350797),(793,3547409),(795,3252501),(796,3318037),(797,837755303000948879),(800,3449113),(801,3514649),(802,3547417),(804,3514653),(805,3547421),(808,3318049),(809,3350817),(810,12766119794730196353095),(811,3187043),(812,3186983),(813,14362771542),(814,3186987),(815,11745312907),(816,14647165200672710262850),(817,576524531696156754),(818,10884029409635961733186),(819,3285347),(821,163425616307353245215308726278),(822,8634085150470546735193),(823,34156102367665457033764878),(826,576486593645559822),(828,316946806048744545341571121166),(829,3186995),(832,36272091640008663909163026),(833,13651108587333000773682),(834,1053944579198673062),(835,31131906138138427236147242),(838,3547447),(839,15100256337),(840,7896044216647773003834),(841,131957033582809),(842,576493741612089370),(846,963849490866233359),(847,3350845),(848,80273610948709),(849,3318087),(850,1711434386572542012),(851,14942313105852063088706),(852,1035908187906162790),(853,1089951383434608754),(854,1080944184179867760),(855,15052993570294320398402),(856,101717107916846),(857,702641815480746012),(858,1116972981198831736),(859,16711647415),(861,2744631),(862,2744448),(863,3514703),(865,3187027),(866,15053056621789152174098),(867,3383639),(868,1121529362955043000),(869,1116971880478531599),(871,3514711),(874,3383643),(875,284754017539487811691310432278),(878,3514715),(880,1053922586415644778),(883,1585333595798052896),(885,3514721),(886,125903880405126),(887,15705358563),(888,136355885326525),(891,35063091988392191935791142),(892,3449191),(893,3481959),(894,576493191252123674),(896,262474119589653374185372729350),(897,2028456387322212241866639072747526),(898,13318999609771288756258),(899,3416427),(900,3481963),(901,2028456387020017684943183617941510),(902,277331515939597768003812868140),(903,6510280736),(905,1666398390298755122),(906,36574175489444981777039408),(907,15680308985534809243696),(908,70373710807054),(909,297140974714950986839901093940),(910,16443179189),(911,282280555275775397087943393298),(912,55617118538808251510825103),(913,3449203),(914,4243192538101029683222),(917,16711647385),(918,1121520015294005401),(919,122408203798455938494070850),(922,1094503917638443206),(923,222109000089699),(925,1085468124100960303),(926,1504261106326757456),(927,1026942225639629000),(929,70375992688700),(930,576493741612023834),(932,12617973809),(933,576514084792107088),(934,103916131229862),(935,3121280),(936,3440768),(937,3473536),(938,127006881923177),(939,221199),(942,2842959),(943,1540347081171599447),(958,684627416971264024),(974,62129588273200),(975,8265118743802924302488),(983,102816686506012),(989,1094493471136465043),(990,133055471313042),(992,12416393270),(994,12483723322),(996,15302295731),(998,14315123807345938333762),(1000,15033860192),(1002,172627285393437),(1003,2150183021712667094620374800023562),(1005,614091105900292577526392914120),(1007,7896026202252887867535),(1009,15101198429),(1011,190222692925466),(1012,136355549880537),(1014,134706416525492),(1016,1121529363692970164),(1018,1121523863249158325),(1019,15200693644017212915800),(1020,8929061902373466046630),(1021,299616854756740847033538379810),(1022,1558296054108479517),(1101,8264925050529462878257),(1102,12322934004627232448586),(1103,196819561537603),(1104,196819561537571),(1105,1026942225639678146),(1106,136904298651801),(1107,9150621011627119288416),(1108,9150666047626010296409),(1109,3449209),(1110,13872496542763753201752),(1111,3383424),(1112,4685796227187843842207020426387478),(1113,1540294300385599510),(1114,576527280542253112),(1115,12483674283),(1116,576514084523606048),(1117,40214015220315682914898959748819591200),(1118,4722884455657577693222),(1119,3088512),(1120,581900735574752482063663251626),(1121,4722911480553876881456),(1122,62129588469840),(1123,576522881690370096),(1124,11142297321521979711530),(1125,1080949679992873053),(1126,3506304),(1127,68006541987869515066433596),(1128,12987016787981636935697),(1129,11142315338119512449038),(1130,282280554095039643588122443794),(1131,131953744543791),(1132,136355079839911),(1133,136355885252793),(1134,1711434386102509621),(1135,13577348635934796931113),(1136,118211527385238),(1137,837771247731761298),(1138,102266997776442),(1139,123708548259985),(1140,14429659278),(1141,14429667481),(1142,544997684500291664),(1143,963850593868234838),(1144,3481935),(1145,125909182128248),(1146,132506252411081),(1147,2951812344557387202574),(1148,2842939),(1149,3416379),(1150,3121499),(1151,1008886590141939808),(1152,837749804301860922),(1153,837755852756664378),(1154,102266930888860),(1155,86321931640974),(1156,1540294300385599558),(1157,3481903),(1158,1396212651641987110),(1159,64080595611984007657504902),(1160,3449175),(1161,819735405792378934),(1162,576487143736918030),(1163,100615582810248),(1164,3547439),(1165,1544761063621574670),(1166,3416445),(1167,1121530462063755417),(1168,117660429279318),(1169,117660428451898),(1170,10336018579),(1171,12550611091),(1172,7932924192900087103622),(1173,14430003350),(1174,132503299317935),(1175,13651108582383788974135),(1176,2842752),(1177,18136064257745605194104854),(1178,3383631),(1179,3416411),(1180,2842967),(1181,4243165516503265624090),(1182,136353804197974),(1183,96768768688273),(1184,16644833409),(1185,2941271),(1186,131951596937240),(1187,8523422686684984516783),(1188,123707340300424),(1189,995414277253963912),(1190,1089997560506671187),(1191,15503745190),(1192,13208413754460270542886),(1193,12282183827),(1194,8634085096041432768608),(1195,1117025214578606256),(1196,968374536876720262),(1197,16711983288),(1198,132505715417264),(1199,499769),(1200,15033663581),(1201,16108069073),(1202,11585037195888474431514),(1203,103916332589212),(1204,576527279736946744),(1205,75264118786712700272050370),(1206,15906717900),(1207,11437526291494759424041),(1208,1400645325454360590),(1209,2028448957264014187361744988487686),(1210,2028404384168011861222355525255174),(1211,10335928343),(1212,3416435),(1213,11142315338119445266446),(1214,119306676412550),(1215,1418659723963842574),(1216,9150422825756194070571),(1217,13208332681419566800943),(1218,3121467),(1219,940909392187010240173099417697),(1220,5030631862443092946351995080081464),(1221,11585073225236054728730),(1222,1630362445917151279),(1223,4722848401019082522671),(1224,6493938540813246103686),(1225,3394534208924291514394),(1226,1089950282312065105),(1227,8006823787225169404044),(1228,1711429987989159996),(1229,1657386792460615728),(1230,118211594215559),(1231,1072111691360620170398830813226),(1232,8412710711340798976150),(1233,74962293209726508034818248),(1234,8412728726839155589314),(1235,9187505493132019597506),(1236,14161199251),(1237,113643749955257344492765209),(1238,75264635363109006095352008),(1239,129204361674891),(1240,1914089222441615402),(1241,32340979549718945017839630),(1242,1482928),(1243,131953543463056),(1244,62871522002217068389302406),(1245,7674746338161263214731),(1246,101167352160422),(1247,102266796662930),(1248,2028404386284037923462673126735878),(1249,70375925579858),(1250,995412079573180603),(1251,16711983320),(1252,1013428677844312214),(1253,1116996073896181912),(1254,8892357587952331268290),(1255,819741454247182390),(1256,10335953035),(1257,15101264077),(1258,1117016417008984216),(1259,1204366),(1260,15101296841),(1261,136355549880545),(1262,9187505493132220924098),(1263,118207634554904),(1264,66528171720760),(1265,576514084792107040),(1266,70374918864922),(1267,1085496168627699916),(1268,6510231626),(1269,693282995252667918627511648273),(1270,30226244881179669325561862),(1271,127007620407462),(1272,1121520016703504534),(1273,1630365194696540234),(1274,1121528813870252208),(1275,247614305056154502556540813318),(1276,8412728726838417309849),(1277,132502963167313),(1278,8892384613399460028624),(1279,7674746351355872551052),(1280,190222021771290),(1281,4828247463051697865716831886419456869456289802),(1282,1585329197751697440),(1283,576491542320398358),(1284,86321730297995),(1285,1544765462205054998),(1286,3408000),(1287,576514084523212829),(1288,100615448510488),(1289,70376529690716),(1290,1855553423006335036),(1291,55919313100224310939861132),(1292,576493191252230170),(1293,8486475169637500256450),(1294,4722911466257004249113),(1295,2973824),(1296,118761685926023),(1297,1013428126947156118),(1298,1441849),(1299,616567892894588977933727752392),(1300,544999334170386520),(1301,1035929081647349934),(1302,1540287703315832914),(1303,13208413754460270772294),(1304,648596970684858415),(1305,8560329705974331408578),(1306,118761685926041),(1307,74962256293719262832951494),(1308,96218408689806),(1309,13577348635934797389872),(1310,15101296721),(1311,123709823844433),(1312,614085967264501865862003212471),(1313,15101263953),(1314,576514084792041504),(1315,15101239504),(1316,1441853),(1317,1121528814205984976),(1318,1228827),(1319,1228939),(1320,136905573990583),(1321,131957033582792),(1322,14020102016151365050397),(1323,576511334804840477),(1324,14564352151),(1325,576520130897862685),(1326,13355827335),(1327,74962256293719262832951367),(1328,1085496168560730313),(1329,9187573055923462799573),(1330,2028456387322249135360833805762570),(1331,120956816359563),(1332,1163287),(1333,8117522241875204046988),(1334,190222693007386),(1335,70375925481486),(1336,123708816728209),(1337,1661898639029403708),(1338,188431),(1339,132506990485680),(1340,16174776465),(1341,127006881423399),(1342,127000640020519),(1343,247614305056154502006784999430),(1344,14020070494803673833564),(1345,837755303000883335),(1346,1228815),(1347,75264524655623515829674192),(1348,1657386792259428429),(1349,9187505493132220842129),(1350,9187505493131415535773),(1351,499761),(1352,7932973744041195815046),(1353,1261583),(1354,131951059804241),(1355,576524529481244701),(1356,7785422908),(1357,75264524628598619060584605),(1358,299615645683329272013247643682),(1359,9150521906047507890285),(1360,466993),(1361,1080964527561056400),(1362,7158129430352400441490),(1363,247614305093043486554576797702),(1364,30226355602178159979806738),(1365,15571148995),(1366,4464639043075850993704),(1367,10067517575),(1368,8412728729037172129949),(1369,279807395206457740615961870370),(1370,15200662114420969373776),(1371,131953744789648),(1372,1261591),(1373,221207),(1374,125357010428043),(1375,132506789224632),(1376,118761685434451),(1377,136903694680181),(1378,136903694131257),(1379,136904298954965),(1380,3039579),(1381,12617965721),(1382,118211594018951),(1383,16174743697),(1384,10066550799),(1385,12215287862),(1386,247607957310063223079140941863),(1387,14020102020550821240924),(1388,1666398390298886226),(1389,100067437764751),(1390,12619077197077225750535),(1391,132506722107537),(1392,117660227706966),(1393,132505110978665),(1394,1040450275608019079),(1395,12349530259),(1396,8892357587952868163778),(1397,202317723664461),(1398,8892357587952868188354),(1399,119311374639250),(1400,133055337078985),(1401,1044962122311057582),(1402,1085496168560591049),(1403,599232801343219834510948515926),(1404,1089998115900416135),(1405,136905572950073),(1406,9187564044322940010673),(1407,75264561580636860640370904),(1408,1121529364297220297),(1409,8633913992245169733770),(1410,1089956879851757596),(1411,75264561576132708505411758),(1412,134706416484541),(1413,616566986015765833424005963970),(1414,12550643854),(1415,199018786078762),(1416,842273196279382070),(1417,12617949337),(1418,12147990681),(1419,12349513885),(1420,103916063924278),(1421,15532703509397612847192),(1422,972895727079514247),(1423,118761685434503),(1424,103916399673398),(1425,614091105752709613889171071176),(1426,100063209406518),(1427,1414189110826229789),(1428,34156102421708652494954522),(1429,1360113478899417105),(1430,8929192521607073153170),(1431,8265109701964690702432),(1432,873796744135131270),(1433,14020102020550418202669),(1434,1035946125889290383),(1435,1035946125889290374),(1436,1040432681274695830),(1437,7158124910807975280774),(1438,8523413684433464967302),(1439,14429569159),(1440,14429937811),(1441,132506252288153),(1442,69518621698681120282239015),(1443,73148498426729669506531502),(1444,103916131229846),(1445,8855274904080005603375),(1446,13651113095329600725047),(1447,15369437304),(1448,1878064824006098994),(1449,576487143736950822),(1450,11437499272096421175334),(1451,29922832695026112912244742),(1452,1360113478899384337),(1453,127008760782983),(1454,8929305058264664907793),(1455,100615448510550),(1456,963870386017198219),(1457,827000166606372321211361738799),(1458,873799495061913738),(1459,8486511180284925698087),(1460,1121528813870399654),(1461,1414162722278776874),(1462,1504258906229702670),(1463,13577380161131920097297),(1464,4722830383871055749134),(1465,1008885488952279121),(1466,12550643862),(1467,106392113656599016156962904),(1468,1504264404458881038),(1469,1089968428347703312),(1470,208914994700348),(1471,125356406603951),(1472,11745280135),(1473,11745304711),(1474,190770636734478),(1475,414375151149465614),(1476,56826413423925238221193362),(1477,133055739748507),(1478,132506856521904),(1479,842269348727054478),(1480,873797845257437327),(1481,12282183833),(1482,1040455773099180166),(1483,12282282131),(1484,4722888963654177742877),(1485,96217603424391),(1486,1008891537675518010),(1487,1089989319874502806),(1488,9150287705671201398812),(1489,1666398390298796082),(1490,1008908581582118970),(1491,1589823999741927438),(1492,136123913954124955811270482328714163101705),(1493,1035927981665935530),(1494,1504255606821888014),(1495,183625623142470),(1496,183625623142414),(1497,14429692051),(1498,1013422628717961364),(1499,846763051541749900),(1500,968374534997622918),(1501,136904499994759),(1502,968374534997680271),(1503,911194596387726154242517114928),(1504,968382784086392978),(1505,1089950282781990928),(1506,123709555376284),(1507,1116996623853338776),(1508,6936818046562083356826),(1509,56826413423925238221193367),(1510,1035927975692394550),(1511,12550865077),(1512,30226355597674560419545094),(1513,12550520971),(1514,16712007861),(1515,15101198425),(1516,96218677297287),(1517,14832705692),(1518,103365838463119),(1519,15101141148),(1520,15100256345),(1521,15100223569),(1522,1878063174201917514),(1523,1044962120163614886),(1524,8412728724089973784721),(1525,96768768532615),(1526,1062978720112394410),(1528,72846193360509896266252482),(1529,1878060425422848042),(1530,70375925579802),(1531,134705275666588),(1532,73148498561854702704287944),(1533,131957033476281),(1534,13355929156955920621615),(1535,31133049948863736691679246),(1536,15200693639618360639505),(1537,136901480038566),(1538,9150422813659485626426),(1539,9150548930945954291766),(1540,74959009283906837427200087),(1541,136904768684215),(1543,125356675096756),(1544,8523269561548874596490),(1545,1008923974476701785),(1546,1117015863091470423),(1547,84122774093878),(1548,13208337187767973240879),(1549,131955691233424),(1550,1117015867252736089),(1551,6752183951195412414550),(1552,12282110087),(1553,8929233021562488823895),(1554,106394622792077815088644128),(1555,114908629901446),(1557,136904902647914),(1558,1080963972637270070),(1559,8412728725739174199490),(1560,68917073707745065244696750),(1561,7969822201690302128264),(1562,10268844167),(1563,16174678191),(1564,1121521663957401775),(1565,136904499921071),(1566,108203104088588605979025455),(1567,102265051635847),(1568,5756032739718975914016),(1569,75264635309063060177043639),(1570,9150670558377967141040),(1571,9187505493131415617730),(1572,544998784414572632),(1573,14027415690),(1575,16175112368),(1576,16711606448),(1577,1585329197751205905),(1578,12282208403),(1579,75264635363083714307678375),(1581,596756922334569255578910245009),(1582,7158129430351393734795),(1583,1117024664487215270),(1584,125356675096723),(1585,10537255051),(1586,11745337483),(1587,11745280145),(1588,82209907429036953385967623),(1589,7674746339811000459403),(1590,1121530463808970936),(1591,8486353555403318927534),(1592,9150675063618673508408),(1593,14020070494802264154141),(1594,9150675058121249792105),(1595,9150639029324163661929),(1596,125356406595726),(1597,15436513382),(1598,126456253833318),(1599,16644472952),(1600,12416639096),(1601,63140926247828416432736445434893238306),(1602,940909392186893088302765359164),(1603,968375087236792473),(1604,1666395641519816791),(1605,68917073748281861346967709),(1606,122105197404640455812202525),(1607,136355684065397),(1608,136355683663989),(1609,1859764),(1610,125356876423347),(1611,15302295719),(1612,1089950282312196177),(1613,1090003059340124272),(1614,136349911810141),(1615,133051376877661),(1616,1116992770998689846),(1617,113643749955257346237980728),(1618,1040432681274720431),(1619,4464634545523806363673),(1621,66528171753532),(1622,1612345298024849446),(1623,1121529363692978356),(1624,11437499272096421175318),(1625,188022327369750),(1627,12080840728),(1628,15704948842),(1629,15302295723),(1630,837748699420811279),(1631,9187564043226314096814),(1632,96768767647783),(1633,1360112928808026129),(1634,8633913996085943459883),(1635,118761685925911),(1636,8264843986837359870045),(1637,47153494062834282639663137),(1638,702645114417979425),(1639,8117486230120816607376),(1640,8633913992795529527434),(1641,70730646787499311175688359),(1642,12323478983611712454670),(1643,65289373785565913263767686),(1644,16241819762),(1645,15532622434706970304559),(1646,235852425560090),(1647,9150620988537844391975),(1648,3473521),(1649,136355885293753),(1650,10335936647),(1651,11437247068317056942099),(1652,131956428775520),(1653,12323479010000461496334),(1654,8634112112688173015079),(1655,747786514375139103323181146126),(1656,13355951674954057474095),(1657,12617900177),(1658,62129588011025),(1659,576527280542384184),(1660,8560329705974331482306),(1661,7895913608963064643670),(1662,931004057450475642616636162104),(1663,10537345171),(1664,11745312913),(1665,1058442681200525451),(1666,1040455773099180175),(1667,1585337444088807456),(1668,10537279627),(1669,1121530462734844057),(1670,576522881220673568),(1671,1085497267669303441),(1672,68917073725759463754014865),(1673,8412728726287990104209),(1674,8412728714190879137937),(1676,117658281517142),(1677,5030594721222108818307021507068048),(1678,14362738774),(1679,117660429033558),(1680,12483690652),(1681,576514083986341917),(1683,3022961),(1684,136905506881717),(1685,70729023424464184121835655),(1686,127006680727726),(1687,16711590045),(1689,8412728726289198366865),(1690,1558298802887548957),(1691,9187564041576979857602),(1692,8412728728487013326993),(1693,4722884429816101527578),(1694,13872496542763753201720),(1695,16711647413),(1696,136903560495190),(1697,38689869460746877603864623),(1698,13577380161132121882672),(1699,1089950282311655439),(1700,14020102007353124495411),(1702,576514083785015322),(1704,2454461274167221018898747011489826),(1705,9150639005139001606187),(1706,576524531562012764),(1707,13208413754460270772311),(1708,1121515067156136117),(1710,16107602032),(1711,13651108582384124518455),(1712,8633783376859517468778),(1713,14942159969718018203654),(1714,8523413675636834746439),(1715,1121529913448792245),(1716,156546505898354161178027518096747805097990),(1719,108203325476538537428312111),(1720,94909827478753528008081455),(1721,8855491099955487432747),(1722,554640663098802588404102332463),(1723,455617247535904041733722595370),(1724,106394622413775447463305248),(1725,1855545176065015868),(1726,136352059809912),(1727,1080990361923018823),(1729,7895891089862395871265),(1730,810733705034997793),(1733,12080873500),(1734,1585337444088872992),(1735,106394622395774244099989536),(1736,98967925956720),(1737,871584749912845593437014818848),(1738,7584096344),(1739,70375254458448),(1741,101712946683992),(1742,8855139800492855271457),(1744,8929075414271926919334),(1749,4722911480553876947000),(1750,131951932678256),(1751,616563055493998369061829951622),(1753,136905640829109),(1755,74959156776784735723257888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4725f7c73b11ad 0x6340488113183a 0x47661084b1031e 0x154c606c5a91425) (w 0x1ad437086ad0d56 0x308408e816502c6 0x28440cb86b29853 0x63c0c689530122)) (q (w 0x258408e4a119842 0xc4c17683051422 0x4c608411d8962 0x2b9c1818b07037a) (w 0x2fbc08e895b0d6e 0x178c39d81b50432 0x333420a411d836a 0xc5220ac4b1183a))) (q (q (w 0x10541828b07849e 0xb24165873b0432 0x1df220ac1b5023a 0x5940b186b3032e) (w 0x12c44b08c291422 0x2ac18a4a119842 0x63c614c0f317df 0x28440ae830518aa)) (q (w 0xb1439d81b5082a 0x179408e82c90596 0x4760da85e3036a 0x105656680391659) (w 0x4740938b9f0369 0x1e0a08ec1b50bc6 0x234a0dac7630336 0x1eca39dc14b1526)))) (q (q (q (w 0x263c34a8a1182a6 0x2b9c0b889289527 0x49c0c6819100d6 0x2cb62a9886a9253) (w 0x128c2e48a9d0bed 0x32ac15f88ab123a 0xbec4f08751141a 0xb041e44b9f8b52)) (q (w 0x15bc2b985b30b62 0x21aa160c5c90b9e 0x188459343c99aea 0x17844354c4d8bfa) (w 0x32a628a8d4498b3 0x7cc6b982410ee1 0x11d61648474996b 0x23fa608cae71821))) (q (q (w 0x30840c789530122 0x345e68488fe92a7 0xf9454b87ab18aa 0x254e6108953173a) (w 0x2a5e3e882c5179d 0x1f4458b8b990f55 0x47454b88230b52 0x2a5c23a8c1d1b36)) (q (w 0x215443785a912a6 0x278223ac11d10e2 0x254e65b8c7f0886 0x2a5e2668a4708f1) (w 0x20aa692c9d507b6 0x2f7c6924d319336 0x347a6a5caa31a8b 0x2a8c6a58b0712a6))))) (q (q (q (q (w 0xb14159821908ea 0x30144104d4b91ae 0x30145cc87789a9f 0x8645834b998886) (w 0x2e662d48b98960f 0x1ea46adc49b1955 0xbd44318d1f1ad7 0x2264221859a9adb)) (q (w 0xb146a5879710c2 0x8645518ab70566 0x33646ad8c7e9547 0xbd418283030f5e) (w 0x254c32d47af8626 0x1ebc15982c519b2 0x64405783168f5f 0x254e08982c91292))) (q (q (w 0x8640ec874d168d 0x254c18987af1842 0x30420ecc4751546 0x352e18581bd1a12) (w 0x9926adc49b0f45 0x33843ce861d108a 0x16a41f286629aeb 0x20c41f286229b03)) (q (w 0x3604311c7b9193a 0x35b66b6850b09a2 0x33846c3c61d04c9 0x1f9444c88951b13) (w 0xcf41fc8d6d109a 0x63c1aa8167002a 0x14e454b83b10166 0x6ec13b8b1717be)))) (q (q (q (w 0x30840ec8ae71a96 0x2a8c4a987af13aa 0x11d41898317046e 0x196c22188b483b3) (w 0x14e665b8c9118fe 0x14e23d7cc091311 0x764604c2b3058a 0x76623a8aa312a6)) (q (w 0x574242849b1b15 0x39c07b818d0296 0xf9439886c70daa 0x324463f865b1356) (w 0xacc1628cd9196e 0x39c55d84849547 0x1a943a086c70daa 0x31fc32d849b07ca))) (q (q (w 0xc0c6c58cd9196e 0x2a8c18982f5060a 0xb44a980508d8f 0x44c5a189490322) (w 0xc4a363c6c71547 0x11d40ec8aa31812 0x6340b8859e9a97 0x1b3c07380f70322)) (q (w 0x32dc63f865b119a 0x22ca073caa30432 0x2e6407b87511222 0x218a5ccc6231692) (w 0x39c58b8b991ad6 0x1b1c6a582f51546 0x2952073c47503b2 0x1d041bd89eb0aba)))))) (q (q (q (q (q (w 0x22bc52b81e90c7e 0x6546a389b30e8a 0x1edc07b81530936 0x110c13b8b171692) (w 0x22643ba882f19b2 0x39c3f2879710c2 0x2a8c2b28317046e 0xbd423a81d90d8e)) (q (w 0x2a8c60440e79a96 0x39a23ac47503b2 0x76423a8317049a 0x766159853881cf) (w 0x11d63ba8c7516dd 0x336229cc30318fd 0xc2463f46c78606 0x2e664fc84cc9693))) (q (q (w 0x352e264846915d1 0x1eaa6b5c3030fa1 0x1f426b6c82306ba 0x23ec49b8d6d0612) (w 0x35ac4578a0d0e82 0x39c35b811d10de 0x340098dae9ad7 0x170418181bd0302)) (q (w 0x165a6b6c2cb12b6 0xc2c3fc800d002e 0x24dc45983688ff3 0x28343a0891111f6) (w 0x3dc18488af0ea2 0xa4c2ed8433055a 0x256c6b687f9050a 0xda607382cb0d6e)))) (q (q (q (w 0x1aac5f48c6b13a1 0x119c5738369109e 0x17642ed81d50a62 0xa14149874d1456) (w 0x35ac4528ab70ff2 0x1adc6b6895b0432 0x17621b4c0e70596 0xb2c142829315fa)) (q (w 0x1fc42968b468a63 0xc5c6b683690a62 0x86407382cb0d6e 0xe2418f866481cf) (w 0x266c67885470046 0x32e21b4c55303e6 0x14842d883690bc2 0x1c2427385230a2e))) (q (q (w 0x25a445a861d1216 0x32dc3e2844319c2 0xa5463f865b1aba 0xb2416282b301ce) (w 0x139e2a98a3a86d3 0x19ba332c3c316d9 0x1d7c158466f8786 0xa940c8475f8b4a)) (q (w 0x6fc46980830ebe 0x2d4c2d389111216 0x7cc45a87510ea6 0x196c3e28cb90886) (w 0x8dc65b8c7f1926 0xc5415982c50592 0x39c2f085e30626 0x313418487aa8ebf))))) (q (q (q (q (w 0x1fc643588230fa2 0x2f7c07283b1152d 0x20ac18489531ab6 0x178c11b82f50f8a) (w 0x35d2072c0e70ebe 0x121c2fc85b1074a 0x6fc111849b02a6 0x9dc184874d0f66)) (q (w 0x69c6a981f31972 0x1d0449b890b133e 0x22bc50687530bfa 0x2adc11b82f501ca) (w 0x86418685e30fe2 0x39608e80e70ebe 0x3944168d731aed 0xc342f1823705ea))) (q (q (w 0x20ca072c0e70ebe 0x178407247f19966 0x26d43e240e581ce 0x1fe607380e50bc6) (w 0xc5c07385e306d1 0x139446a436981ca 0xb8c67888dd019a 0x32e42a9898f03e6)) (q (w 0x1c1c47d88af0e82 0x8fc11d8c7f141a 0x26d417a8587052a 0xda46ae80e70ebe) (w 0x39607289b50ff2 0x8fe60988a712d1 0xda6266899713fd 0x39607385e101c9)))) (q (q (q (w 0x29c4f580771751 0x18cc322864b0152 0x22c1bf83ab0d82 0x301454b81950762) (w 0x209441888210f06 0x356c55187c3103a 0x28ac3d180f714c2 0x9dc1338309055a)) (q (w 0x8dc12687c50ec6 0x208c3af82f5062e 0x178c2f0882b023a 0x1de10c80e701ca) (w 0x178c03b82c50f89 0x6fc5ac407781ce 0x7cc65c87710e9a 0x1d4c2fe890b133e))) (q (q (w 0x93418b823705ea 0x3942f0875f062e 0x255a03bc07701ce 0x39c2f089d512da) (w 0x1dc18682c901ca 0xb1408e87d10ebe 0x6b45ca40a780ee 0x6f40068013002e)) (q (w 0x110c3c940e79926 0x313c073474d90ba 0xc3416280e5014e 0x1eba03bc75f00ee) (w 0x196c0068013002e 0x3960a987b0814f 0x21a2073c1d118bd 0x1d7e437886d1892))))))) (q (q (q (q (q (q (w 0x1ebe410843d1045 0x31d23fcc4e718f5 0x1e4246ac96913c2 0x2f0a46ec85b0886) (w 0x145c51488af1802 0x1de4639879692a7 0x1ea417d8c8492db 0x1314245896d0886)) (q (w 0x1c443a085730762 0x25b62198517115e 0x22bc3718d79112d 0x22ac4568c7a932f) (w 0x154c22185f70e8e 0x196c6488d5d196e 0x22b617a83031972 0x1de24abcc4512ad))) (q (q (w 0x267e602844305f6 0x267c3d482fb1041 0x17dc24d8b049043 0xb142cd499f8bf6) (w 0x14e24ffc3130566 0x27fc57ec5e5115a 0x10f458d49ff983a 0x31fc6488c7b0e8e)) (q (w 0x248c6ae87d1130e 0xb2418983030bca 0x317a3a3c2d713fe 0x248e2f281d109c2) (w 0x17946ae87151971 0x320411b8c7d183a 0xc5456582b3058a 0x248c3a383050626)))) (q (q (q (w 0x22ea3a3c0770042 0x265a3afc75f199a 0x91c3af8871199a 0xb14189475f983a) (w 0x13b464989471177 0x44c018494781ce 0xc4c4c3c30b0063 0x91c4a3875f0592)) (q (w 0x28a463d475f9a42 0xc246ae8c7f1922 0x1d7c60e8c090626 0x10f45144997928e) (w 0x1f4463f8c9118f6 0x265c68c8b151b5a 0x7623afc75f128e 0x7664da83170592))) (q (q (w 0x1dc01087470ebe 0x196c22187148e8f 0x31f465c8cb71aba 0x179415982c51902) (w 0x2bf43afc2370626 0x265c491816c932f 0x5b63a3807713aa 0x28ea4cbc0770041)) (q (w 0x179465c855314e6 0x357417a823718f6 0x14e464889230606 0xb241898303132e) (w 0x248c3af416d82da 0xc141898acb0d62 0x22b20b6c07702da 0x1ac463f89230bca))))) (q (q (q (q (w 0x26d418a83170592 0x1a920b6c07702da 0x25b426488950916 0xd7441646b18866) (w 0x24dc4a988950f6a 0x22bc506874111f6 0x1dc0108237048e 0x2e7c414475f82da)) (q (w 0x222c44487910f62 0x251c3af87d91082 0x1d7e0b680770042 0x122c3588c051909) (w 0x23743a784330992 0xbd411b87470ebe 0x844a38c090626 0x218a358c07702da))) (q (q (w 0x5b435888990c46 0x31fc6488ca68c47 0x347c63d8cb71aba 0x302418986230612) (w 0x188e03b8021128e 0x1ac62668c270291 0xb241898247130d 0x32444678cd88e9f)) (q (w 0x1d3c1848dad18f6 0x5b401089470e8e 0xb2418982f500ee 0xc463f416d8c46) (w 0x188c164831302da 0xc603b8021048e 0x7620b6c8d518e1 0x92461b40318062)))) (q (q (q (w 0xc4311c02103b3 0x229c160403180ee 0x1da43c587110e62 0x22bc41b87cf10da) (w 0x84123896113c6 0xb0611b8077183a 0x2084462828f1331 0x36ac28b874d0866)) (q (w 0x2664347856c851f 0xc5448e861d05ea 0x173c11b87330e72 0x1a3e28b85530e2a) (w 0x1ec2160c2c1062d 0xacc6d5823f141e 0x21c2160cc1d0582 0xb0660e82c11b6e))) (q (q (w 0x1f4463d8517177d 0xc4c11b82470612 0x21d40534715862e 0xacc1628dab0e67) (w 0x22bc38887150e73 0x34344384715983a 0x842f082c10e2a 0xb0660e803100ee)) (q (w 0x3074160870f10d9 0x91c4da8b768583 0xacc11f4747999a 0x15bc11b831710e2) (w 0x1c4443588a70aa6 0x2d246be423f915e 0x8fc3a387150e9f 0x22bc37180770042)))))) (q (q (q (q (q (w 0xb0401885e1183a 0x91c4da8d5c847f 0x1e54436819b0ee6 0x1dc01082c1047e) (w 0x169420283f4847f 0xc2c573829304ce 0x1bbc18b8313048e 0x1dc2f180210bc2)) (q (w 0x1ce4160c23f0062 0x1ce664e8a548e2b 0x20c444987b90aa6 0xacc14788dc8e8f) (w 0x17843a382c10e2a 0xc42f188af0e82 0x1fe465c428f847e 0xc5c18982370612))) (q (q (w 0xb1415987328e2b 0x13341d888c48e67 0x145c6d584330e9a 0x1c4438a82b30e66) (w 0x2d241894733915e 0xacc16280a68e8f 0x1ccc4428747014f 0x8fc01885e1051e)) (q (w 0x21f405382c0847f 0xc246ae428f847e 0x21f414780a70626 0x74434240a7847e) (w 0x335a147c947047f 0x16941fa8aef0666 0x99c148810d022e 0xc5c12383130526)))) (q (q (q (w 0x187438a410d8592 0x357463f830b19c2 0x29c1648313021a 0x842f0828f0dde) (w 0x29e01880770bc6 0x1dc010824912ad 0x43601880a70bc2 0x178c0108249047d)) (q (w 0x29c2f08077021a 0x1de49480318062 0x33da053c89b10d9 0x21b443885a9114e) (w 0x10141fb410d90de 0x6445a08bbd166a 0xacc0188127021a 0x2224120876e821b))) (q (q (w 0x574161810c822f 0x24a45a0818d0396 0x3572086c031024e 0x8dc63d8cb909ce) (w 0x172c28b8c7a847f 0x432160cd5d1922 0x134c37b410d8bc6 0x324464a88750a2e)) (q (w 0x31fc65c8cd91aba 0xabc0df826304a2 0xb24643826b0236 0x4362f28031021a) (w 0xb146ae8d27047d 0x1cc4160411b80ee 0x1dc16282b3115e 0x8fe03b82c518fe))))) (q (q (q (q (w 0x1f42131c237062d 0x133417a89990966 0x1d0421983b1062a 0xacc4578dab118a) (w 0x145c08d8077058a 0x31ec03b82c51972 0xb146ae8077058a 0x1ce43dc411b80ee)) (q (w 0x20c445787410e9e 0x46c44b88930aa6 0xf6c266410d821a 0x15cc6a8856c8237) (w 0x145c44f88a10b96 0x4342f0823e84d7 0x8fe120866e821b 0x2b92160c3c91045))) (q (q (w 0x72c2cf81290f7a 0x49c5a0818d0322 0x2722094c031021a 0xf3c4958be9134a) (w 0xf2652487448587 0x38421684330b35 0x6340c88959177a 0xb141598af9024e)) (q (w 0xc4086812900ee 0x4a60358a8280ef 0x1424259cce30b49 0x2e5c090826d0862) (w 0x1ac0948c1f07e6 0x105c093818d0322 0x1dc2f189290243 0x259a094c10d0062)))) (q (q (q (w 0xc5c18a822f05d6 0x43409481d1128e 0x2fec28782b08253 0x2b3457281d506a6) (w 0x6340ad8191183e 0x105c093892918aa 0x4a4086803100ee 0x15344a3822e80ef)) (q (w 0x4340e880e709c2 0x178c147412980ee 0x1dc073812909b6 0x2be44ac4077821a) (w 0x4362198ac081cf 0x166c60f84331639 0x64415982c502ca 0x49c4948b41031a))) (q (q (w 0x2c5a094c031082e 0x4a4172426d858a 0x126c63941298062 0x179427082ee851f) (w 0x2bdc62d8b9685cb 0x64403582e501ce 0x105c0938929031a 0xb26164831681cf)) (q (w 0x1dc01880e70251 0x644283863a81cf 0x39c2f18127031a 0x8dc1e441298062) (w 0x49c0c681890296 0x1f1465c85fd03e6 0x178c010812904da 0x4a601880e70bc2)))))))) (q (q (q (q (q (q (q (w 0x1ac60f8c9316b5 0x644162812102b2 0x105c0938929031a 0x39c09485e30243) (w 0xc603b81d90062 0x1f4203bc4d31aad 0x39e32d8c7f087a 0x225c42f843d10d9)) (q (w 0x6263d788308253 0x340a172cb9118c5 0xefc5b642eb8126 0xf2604c8bd285df) (w 0x1ab2273c27f1565 0x57435945079a12 0x1ab2284c16502c6 0x502287c16502c6))) (q (q (w 0x2eba2cdc14512fa 0x10cc663459f8eba 0x58c0b286b48cdf 0x1bde68486b48d0b) (w 0x1c560d481ab0b29 0x1f0a341c3e50d05 0x1cce0d381a91432 0x286a39cc0e1166d)) (q (w 0x134c58747478816 0xfa61f48d688e9f 0x289a20ac00b0829 0x11744e3475d8b6e) (w 0xc9419084288ebf 0x279c27787da8ff3 0x13bc278857c8fb7 0x20de2b085809043)))) (q (q (q (w 0x227e07b82b31961 0x116c44288530679 0x22c11f48a788ba 0x200c4188897115b) (w 0x122401c8930eee 0x49455740498002 0x2356092818c919f 0x248e54e89990fb9)) (q (w 0x1eea28dc51b03e9 0x6b462f47bb823e 0x1bc446d8312928f 0x176c47185a48de3) (w 0x20124a9c5b707de 0x255e40a87a112ca 0x26ca4acc52d08c1 0xb5418b496d8116))) (q (q (w 0x261e11b897d936a 0xd9c2eb85990851 0xfbc4b5499786e2 0x16924b5c45d14c6) (w 0x13224e4c4070822 0x4ac0c849e79562 0x49458f49ff93ae 0x289e1b38428941f)) (q (w 0x292643e884b0679 0x2742539c1110321 0xc7c3804a8382ca 0x59c08f83f08e03) (w 0xe448743f1978a 0x4940dc89ca955f 0x2bde0c888e9024e 0x61c4708aaf085d))))) (q (q (q (q (w 0x12940ac817715ee 0x2a920bbc39707e2 0x238603880110492 0x2abe44986cb1365) (w 0xa84422887715a9 0x1d14549861b03e6 0x25b43b04a938ea2 0x17fc549496d902a)) (q (w 0x121257bcaaf12da 0x71418d86170d8a 0x24dc12c82a1090e 0x1d445068a070c36) (w 0x23ec4ab46c58e66 0x1b162458a0d0d8a 0x1b142ff82fb0f71 0x29b2362c3d715ee))) (q (q (w 0x1b122cfc82b0b3e 0x52c4708021130e 0x1e4a399c15b00ae 0x17fc15e874503e6) (w 0xbd40108aaf12da 0xc5c18982370492 0x52c1eb87330566 0x23861238aa48e67)) (q (w 0x224c44b8b290f71 0x1e84594881692af 0x1e944e04987902a 0x70417d82f90f5a) (w 0x186c5498a070542 0x2ca43bc4a938ea2 0x2a4c15e87930f2a 0x1d4c47883ad011e)))) (q (q (q (w 0x844ab89870bfe 0x167c39983db11c2 0x3dc0938429067e 0x64447483f9080e) (w 0x1c40358bdb178a 0x5dc008805702b6 0x17842c3848b082e 0xe5c1d8814b0bc6)) (q (w 0x49c4a94177899a 0x444d084290a06 0x101c4b5875d0bae 0x2ac419e8bf707e2) (w 0xe5c0bb89c7132e 0x27220bbc5e3099a 0x4941f8cb310366 0x5dc0c68bc5023e))) (q (q (w 0x1aa447686b48b3f 0x27344f78d5d132e 0x6b40dc86e1121e 0xec408f81250dda) (w 0x129425384cd031a 0x167e0bb85e10b3e 0x1b0448c88d31421 0xaf43c946ed875a)) (q (w 0x25b455789b30e67 0x1b14159831305ea 0x1af2362c3b10dda 0x1b1441883ad0bfe) (w 0x27242818b8d046e 0x286c214833f137e 0xfe420380e312d6 0x3dc09381150106)))))) (q (q (q (q (q (w 0x2f1432f83b107b6 0x13344e9818d031e 0x17842c3841717b6 0x274402b80110bc6) (w 0x23da071c1770b3e 0x8dc362c37f03e6 0x27346278879104e 0x270c44746ed8762)) (q (w 0x45c18b82b304d6 0x35ca08bc5ff046e 0x45c1108cef1a62 0x22ac37c861d1216) (w 0x200c2ff87510ea6 0x167428589970042 0xdc41b3842907ba 0x8437683db06b2))) (q (q (w 0x197c04183b1024e 0x318c25384cd031a 0x167c4e880e3094a 0x178c2f0848b02ee) (w 0xe401a842e81c7 0x168446c82b0822f 0x225a0bbc42d085e 0xc4135c5ff0c02)) (q (w 0x5de09381768563 0x45c0ad89c30dc1 0x6440c683dd07e6 0x16762f08115146a) (w 0x26fc4e486f10b49 0x10b41b58503023e 0x5de0bb85e30852 0x1e4c1e0819b1489)))) (q (q (q (w 0x16744e1886b0ee2 0x122c4a0817707ba 0x5de07184ab0bc2 0x30ac3e886031385) (w 0xf742cc85db059e 0x122c0bb8a8706d6 0x178441089fd01c6 0xdae126883682ef)) (q (w 0xfc20bbc5e102ee 0x101c684842d023e 0x5dc1cb84a907b2 0x5de07184ab141e) (w 0x24d436a8655175d 0x272448743d986fe 0x4c53b87c9072e 0xdac00b800d1926))) (q (q (w 0x93462789b50ac2 0x20c11f436b8bc2 0x197c63187690042 0x21ac47f815b1a12) (w 0x141c54a423f90da 0x180c52283f1877e 0x17843dd8a0f047e 0x1e52283c4ab0916)) (q (w 0x6343b981150336 0x1676356815b1a12 0x15c42cfca8f1331 0x16862a987110e82) (w 0x66c3c943d987b2 0x34240c68771022a 0x16741ec86e102b6 0x283c11f860307e2))))) (q (q (q (q (w 0x122c28385e10f76 0xfc607181770956 0x5dc41683bf07b1 0xfc4411882b0c06) (w 0x178c2f0848b01c6 0xeac3ab8a6c81c7 0x5de1bf89350daa 0x197c08f81250d65)) (q (w 0xf660a58153031a 0xfc60a982fb1325 0x1e84283c2bd12d1 0xfc22cec7b90ef2) (w 0x16762ce83f186fe 0x16742ff83f10f71 0x17fc283459d83e6 0x224c3c988150cab))) (q (q (w 0x14dc01081210b3a 0xa0455885150492 0x117c22d882113fa 0x178424584c308ba) (w 0x14de07184330bc6 0x2c5c58a85d508f5 0xe5c4fe87d10b3b 0x12ac25488670662)) (q (w 0x38c20585e10a6e 0x1bb613589308a6f 0x33821ecc3d914d9 0x1ed40f985531362) (w 0x29b41ec81530042 0x17ea1ecc6ed06fe 0x1d0412985b11246 0x22bc34a8969116a)))) (q (q (q (w 0xbec0a98815057a 0x1e4c3d9826b0562 0xf64422888f1126 0x22bc17a8d7a87b3) (w 0x180415882d50626 0x2ac452481bb10f2 0x117c22d83d9094e 0x102c219848b08ba)) (q (w 0x29b416d899887b3 0x1c2436e87410a8e 0x180467088cd115e 0xbd467946ed8aa6) (w 0x26344cc8b730042 0x1b5438487410b42 0x1b562a986010db6 0x63408f8125047d))) (q (q (w 0x21b436a8a6d0296 0x14dc1ec84ab10d6 0x8fe07185e10916 0x16d21ecc37f0dd9) (w 0x22c47b45378e52 0xdfc0f9801b0782 0x32e400680170026 0x8dc12480210b3a)) (q (w 0x17841b589fd0502 0x12a41cb83390662 0xdae25884ab0816 0x11ec36acd2f1ab9) (w 0x1d2c25883bf1b5a 0x122c1b586030866 0x12c425483310956 0x8fe071840b047e))))))) (q (q (q (q (q (q (w 0x24741b5c59f1335 0x11ee37486e50c3a 0x17fc09085071009 0x117c41889a30f06) (w 0xdd428a843308ba 0x17842f1882713fa 0x4842ce84aa8243 0xa041ba85770f8a)) (q (w 0x228c20585e113fa 0x1682090c5e3104e 0x2f92283c60102ee 0x91c5798a0d09a2) (w 0x1d8c69087e90c02 0x1a3c41485070786 0xac43c18805057a 0x117c22d8ab11062))) (q (q (w 0x209c219848b08ba 0x1676416860106fe 0x167441183bf0a0d 0x20ac2458121105a) (w 0x38c11f85e10bc6 0x48615e88b081c7 0xaf409087db1311 0x17fc3c381271226)) (q (w 0x3dc261845d08be 0x24ac25488a70866 0x5400c832d0ff2 0x3c1958321065e) (w 0x38e2f080e3064e 0xfc2090c8f51561 0x2e9c25f412783e6 0x19d211fc3c10116)))) (q (q (q (w 0x2fd443544a9838e 0x2c6453c87608a0f 0x167e1cb8b228b3b 0x133233acd2f0fa1) (w 0x70c150468f87aa 0x342437041c38576 0x1b964e389ac8db7 0x1ba64cc88fd14d9)) (q (w 0x72a376cb2d10d9 0x22c00d46f198aa 0x1f6e2a9898c8ebb 0x324a3f4cd2f18f5) (w 0xa0c1894803962a 0x22c61bf89f2906f 0x236627684ef15e5 0x1d82470c4d11161))) (q (q (w 0x2b92476c76f038e 0xd4c02048fd97d6 0x248e03d82048083 0x223a498c15d11d5) (w 0x74c2894953877e 0xdfc4a9495786a6 0x6ba4a9c3af075a 0x101c3a3496b83fa)) (q (w 0x22240e388168e8f 0x26263018ce892db 0xd3a372c4110dc9 0x26dc4e549938866) (w 0x26863258074932f 0x26b61bf8b850905 0x2fe24dbca590559 0x283e0718a1b0e8e))))) (q (q (q (q (w 0x261614789850fa9 0x28465588c8b06a1 0x2fb20e7c035039d 0xc4c18185e7116e) (w 0x15f45258cd90baa 0xa0439f839d0492 0x133426589a708da 0x336239fc84f1102)) (q (w 0x8c40104a779a5e 0x2a4e041808b151f 0x336426ec2cf09b9 0x220439f89cd08ce) (w 0x1b3c210473f909e 0xa7c35d83ac954b 0x204404583470202 0x1db443a88590f1e))) (q (q (w 0x1aee1d883d7139a 0x602505ca0b083d 0x26dc2d2418184ce 0x17041658181136f) (w 0x2bbc52c89a8955f 0x178437785a51353 0x9240104ae588ba 0x2ba435d8c4f15ef)) (q (w 0xacc47180190996 0x1aee128847108ba 0x1aec2ec8abf0995 0x1bbc55785e315ca) (w 0x6f44ac46bb8bc2 0x1aec63682cf1926 0x6f457446bb88ba 0x1aee35d85b909e6)))) (q (q (q (w 0x4040e3891b0841 0x2b1c35d84c891c7 0x17844fe46bb8e7e 0x192403a491b8a66) (w 0x1aec1e9891a8c93 0x2f1248dc73f138e 0x1f240de89c91562 0x34a448d89c71926)) (q (w 0x11da48dc73f0d76 0x16945778a590016 0x25661898905050a 0x256455883090379) (w 0xc5c189824d0492 0x27f437785d10baa 0x17842f18821150e 0x130c236845d0e7e))) (q (q (w 0x238a2e8c6bb1236 0x21722eac3470116 0x1f5235dc37f19d6 0x357239fc6df0c42) (w 0x246e16788e38c02 0x11ca4acc0350829 0x23a40a38ab7015e 0x2be1698465022a)) (q (w 0x272642788811421 0x2a1e223844d0d5d 0x1aaa557c33f0759 0x6440928abf823e) (w 0x2abc2884ac798c6 0x310c1e789ba95cb 0xa042664aef97be 0x12fc1c8857095f3)))))) (q (q (q (q (q (w 0xe461e286e30e22 0x2bf61d9848f097d 0x2c160c681590d55 0x1aaa504ca09186a) (w 0x1d2a58dc0950122 0x2262303c607087a 0x2184248860714ee 0x66c4ca8797022a)) (q (w 0x1aaa3a5cd090eea 0x225258ec1110216 0x21846118a79069e 0x336258fc4b1158e) (w 0x124458f8b238612 0x1e5c0cd87751636 0x5ea58fc74b163a 0x3640c78b2317de))) (q (q (w 0x66c3ba8b1f01a6 0x1d2e3a58b1d0f2e 0x285e1268a17159d 0x11cc1d886071131) (w 0x10ec38d40bd817a 0x17e41a785c70ab2 0x1d1456a82a10bf6 0x213443f82f50d2a)) (q (w 0x1d042fe868d04ee 0xf7c5898609115e 0x20043048cd913ca 0x285c44a80bd048e) (w 0x5940338493105e 0x2064430818f0296 0x44c08a8b1d0122 0x65c0cc87970eea)))) (q (q (q (w 0x2f607b874b0f6e 0x6322e3c2cd19b1 0x180c6cb474b817a 0x26542e381470866) (w 0x56450486ab005a 0x22520a3c19100d6 0x171c56781451326 0x1dd458d80d50926)) (q (w 0x6440a387b70332 0x6420a3c0bd0e96 0x1d2e0c681591636 0x66c0cb87750f6e) (w 0x2f605e81470f2e 0x5ea0a3cb1719b1 0x3362055c0ab061a 0x34c0558a09936a))) (q (q (w 0x34e0a381871636 0x107c02683df0271 0x1b3c12c85230a42 0x233450389690c86) (w 0x110c44a82770c0a 0x2c8c44c8a791396 0x740918bbb1032 0x2c3443086ab105e)) (q (w 0xacc0698ac713ae 0x18dc3a580f7028e 0x67c684864f0c56 0x5a43cb80bd1102) (w 0xc2416a40d3813e 0x1b745e884868273 0x52c00e88cd13ca 0x2e44172818f0d56))))) (q (q (q (q (w 0xc544e5824f01de 0x51c3f2887f0272 0x17fc55883590062 0x213c54688990aca) (w 0x34c265848b1102 0x322c43080bd10de 0x21bc42788810996 0x10543554139817a)) (q (w 0x51e0ac815b030e 0x269422a839b14d6 0x228c05e886f158e 0xb96440884f0272) (w 0x159405e8d2510dd 0xb94069813906de 0x2c8c667413994ee 0x2bb457489d5081e))) (q (q (w 0x225453b884f1102 0x34c05e886f0272 0x17ec106852685cb 0x24643a082210446) (w 0x2dc42fe88af12d2 0x17fc3f2887f1a8e 0x924400857d0aa2 0x336413b89b5046e)) (q (w 0x17fc0188819057a 0x130c558835906ea 0x29dc44c82e50916 0x22042198139112a) (w 0x34c05e886f109e 0x26ac43041398f2e 0x148c63a87fb1392 0x1f94426857116de)))) (q (q (q (w 0x213c4408ab106b2 0x320a106c8990c02 0x8dc122831505ea 0xc440c82bd041a) (w 0x1cc43a08a771132 0x1f9442688af0e22 0x2ac41ac848b0eea 0x21bc300884f1102)) (q (w 0x4841d88895017a 0x34c09c84c9099a 0x2f4437884f1102 0xd1430840d38f2e) (w 0x4140e2808f008a 0x1b0c30581fb07da 0x1c6c1c087270cba 0x9f42ac855b0b6a))) (q (q (w 0x17e4243874501a2 0x54c3fe87d514aa 0x1794417404585f6 0x1d041b58891008a) (w 0x1d4436e86210e22 0x206446685fd115e 0x1f9442685c11886 0x122c1fc83cf0762)) (q (w 0x213c5f484c90822 0x34c3db81950eea 0x2f443788810f2e 0x11440e187fa8273) (w 0x5b42e5856d0266 0x1f94426888b18ea 0x1a3444c82bd0aca 0x22bc39887110bfa))))))))) (q (q (q (q (q (q (q (q (w 0x267c0b584868387 0xd041a48a9d17a2 0x108455a841f04fa 0x110c0808a1d1356) (w 0x1edc3f2884d10fe 0x233436e86cf057a 0x5ae45787410e62 0x20bc129821b04c9)) (q (w 0x179414f82a1075a 0xb0c21480f7067e 0xdac448816b10c2 0x1afc34687110e82) (w 0xaf446685fd115e 0x4e444c80311032 0x2134264848b080e 0x2fa41fc83b10fca))) (q (q (w 0x1edc0ca8775109e 0x2f4437879701a6 0x2f9c69041399102 0x2acc0df8571046e) (w 0x148c29085b30542 0x22d434687110a2a 0x17f445781c312d2 0x34c3f2884d109e)) (q (w 0x1e5c0188819057a 0x218440c81011132 0x10cc23384550062 0xec45f483f90272) (w 0x2f4437884f1102 0x34c3db81950eea 0xed42b841398f2e 0xc540db82370d4e)))) (q (q (q (w 0x2acc2fd82f505fe 0x148c29085b30b62 0x25a445a87110e82 0xc440c82bd115e) (w 0x1f94426887f1132 0x17e4022868082d7 0x18843a083df01a2 0x1d4434a89e50dba)) (q (w 0x54c46685fd115e 0xbd4181882f07b2 0x1f9442682cf0626 0x11744308cd90b82) (w 0x132c219848b02d6 0x2f44378139099a 0x180406987970f6e 0x22541268a08808b))) (q (q (w 0x1edc0ca8775008a 0x88a022c79701a6 0x1a543a2891915aa 0x213443f8d470bfa) (w 0xbd4363882f02a6 0x9242e388010626 0x20642c08237049a 0xe743db85ff0062)) (q (w 0x11c44fc8ab11132 0x213c44084cd0996 0x11405e886f1686 0x51408886b081a3) (w 0x132420985c701a7 0x3441eb89cd08d2 0x2f4437884f1102 0x5d40a140d1808a))))) (q (q (q (q (w 0x197c12741398992 0x19440db414393a2 0x27c15081a10576 0x200412781e915aa) (w 0x94c3f2884d10fe 0x1f5c107874282d7 0x8d40df82a10576 0xb84129816b0432)) (q (w 0x21fc346862105c6 0x3dc09680bd0fca 0x181402b81131032 0x11458e80d1112a) (w 0x1edc24d85fd0a76 0x52c035815b00e2 0xc5c2f2882f0286 0x18142e3831305ea))) (q (q (w 0x11458e80d1112a 0x1d0416384ca8227 0x1e742a988af0762 0x8dc08988910287) (w 0x171c18982f5062e 0x181402280bd10de 0x34644c80d1112a 0x252c0bc80b701a5)) (q (w 0x34423884c9099a 0x171c18983170216 0x34605e886f008a 0x132426680b11295) (w 0x50401684fa81a7 0x34c2378cd90522 0xc5c18980d10322 0x11405e886f0b8e)))) (q (q (q (w 0x2f60088c5c808b 0x14a068c1c51381 0x7cc50c405386ee 0x44e557842a81a7) (w 0x144a0b5c8a50061 0x2e3c0c9417583a2 0x7ee26b8b0e8387 0x1222106c3e513c9)) (q (w 0xe840c2421b87ca 0xa7e0fb89f6848b 0x177a163c25b1059 0x250c20f42d185a2) (w 0xb960e3810109fa 0xb8a17fc52d1555 0x11821d0c217041e 0xfb619e89a506ea))) (q (q (w 0x282a20ac48b0905 0x2fa4265446184b6 0x134412d872488df 0x18463fc88348b8f) (w 0x28ca315c0590c15 0x6400d46379556 0x2dc44024651802a 0x121232eccef1052)) (q (w 0xf9421146c387ca 0x1d0e36784228e4b 0x283235dc6bb0755 0x1144013494396a2) (w 0x26ae1828cf2933f 0x1e224e4c5e510b9 0x182505c1951626 0x93468e42c98592)))))) (q (q (q (q (q (w 0xf5c57c821c9467 0x1e2412382c894ef 0x18408e81970042 0x217c3008ae10f52) (w 0x19c57742c99466 0x2414477829313a2 0x308435b82cb15ce 0xb2442a803102d6)) (q (w 0x20d40308ae10c02 0xb26519885f10b2 0x1d4c1d883f91b0d 0x20d45ef8a97067a) (w 0x181442c88330f96 0x28cc42f89d510c6 0xb344da823704ee 0xb241818313059e))) (q (q (w 0x2c340ae80aa8f97 0xc4c14689b50f96 0x248a055c2c90606 0xa0c0bd82f30bca) (w 0x65c3d4815d051a 0xb343c480ab10aa 0x26d418182470626 0x1d4a055c65b0592)) (q (w 0x241c67d42c99362 0x360c3b381990f52 0x2e223e5c0ab10aa 0x2e4c0308923860a) (w 0x1f2c477806b00da 0x6643d48cff162a 0x2ac42a8d830ece 0x245c0b98aca8f97)))) (q (q (q (w 0x6440ae802d00c2 0x1ea43e58111031a 0x1d9c42a81991b06 0x248416c47cb8156) (w 0xb44a482d980c2 0x245e3e581110322 0x25260ae8ce51619 0x1e240ca87a915c2)) (q (w 0x245e0558767122e 0x5aa4d8cc1b14d5 0x1e2455188a504d6 0x1d9c68f87a9032a) (w 0xc4a0b5c7cb0156 0x6320b5c16b0832 0x1ea40ae84199796 0xb3c3c48cbb032a))) (q (q (w 0x2ac3b3885905a6 0x1f2e189816b00c2 0x249c47781651711 0x272c65d8061122e) (w 0x1f2e3e5816b10b2 0x57c0c680ef0255 0x1f2c1668a0b0f52 0x245c05587670626)) (q (w 0x184490816b00c2 0x2ac46a540ab82d6 0x2c545c4415f9686 0x1f2e1bf8bac82d7) (w 0x359a3fac28b0fe9 0x126c3744917859e 0x282e16783108dd3 0x154c30088af1429))))) (q (q (q (q (w 0x28ce2f18060942b 0x2abe03089210625 0x2b1e2f284e115e5 0x18043f9810916a5) (w 0x2b860458b709597 0x17945638ca910b9 0x18043a9861d00c2 0x216c519810915df)) (q (w 0x28ce3f9880b038e 0x3f428d4acb9596 0xa842b7825504ba 0x18742a9885b053a) (w 0x21744308aef0d1a 0x17942f185fd0ea6 0x20cc42b80611596 0x2abc15987f31016))) (q (q (w 0x28cc16c87890c02 0xb6603089210212 0x22f228dc5e500c1 0x346c4e54789867e) (w 0x21543d48d191356 0x2a0424584910936 0x218442e82d910c6 0x180428d88af0e82)) (q (w 0x24846a080610bc6 0x248418a42d980c2 0xb6442f824900c2 0x28ce1248baa9357) (w 0x22d2557c51b09c1 0x12445224acb857a 0x2ac1eb885515df 0x2c7e1d882d910be)))) (q (q (q (w 0x22c1d5837f1391 0xec446686bf0ece 0x26ac3f98061163e 0x93434e82209393) (w 0x33f4431469d846e 0x248418882b3059e 0x2c7e2bb85150cb6 0x97443183eb0e25)) (q (w 0x71442d81f5197e 0x9dc1118b710382 0x1a743b3865b0116 0x20cc42b8237049a) (w 0x218416c885f1016 0x1c8c2fe8919155e 0x1a764d587f30ea2 0x1a742c18b1f0b01))) (q (q (w 0x21744e482d910be 0x18428d88af0e62 0x146e0a5848685b3 0x17fc43189211a81) (w 0x1842f1806105b2 0xb261bf82c880c3 0xb6620380e107e9 0x20541fac3e50fcd)) (q (w 0x32d45a545839032 0x1cf234ec223044a 0xed4357473d8d7a 0x180c69147678776) (w 0x1fce0ed82348fcf 0xd1c405caa51199 0x216e04d8b3e9067 0x217c36c89110841))))))) (q (q (q (q (q (q (w 0x122c135845d090e 0xe9c1d289218866 0x132c26680f70296 0x20c1d88191031e) (w 0x212c546826a9357 0x117413549c990fa 0x178c5634aa5899a 0x7dc50186de955f)) (q (w 0x178444783f114da 0x1f8442486d7112a 0x1b5e080815310f6 0x248436f83491341) (w 0x1f84424837f14da 0x1082490c48b10f6 0x192c48880750692 0x22524d0c6df0db2))) (q (q (w 0x268424283e50bc2 0x1b5c15c8921111e 0x1f8442482470ee6 0xe1c219848b10f6) (w 0x54c43e884b134e 0x1b5e23887950202 0x17842a785c71129 0x1ffc45b89b3111e)) (q (w 0x2a9442f81010dae 0xe5423887950866 0x21f442589a7073a 0x54c17a89b5046e) (w 0xb3c1898303105a 0x1ed426684cb1aba 0x26ec55b45c79392 0xab401d8c57035a)))) (q (q (q (w 0x171c40b8c610556 0xb3c1898293050a 0x269c236839f1aba 0x132c43e884b08e2) (w 0xec413581ad899a 0x1212155c86d1356 0x126c3d945c79582 0x1ffe50f85488daf)) (q (w 0x2862490c6fb1305 0xaf43bb49a184b6 0x35b435b49ab8eb2 0x22542e888989367) (w 0x312a4e4c6010bfe 0x228c140406f80de 0x25564aa88688503 0x27765588a7113b9))) (q (q (w 0x107a501c3470e49 0x325250cc833129a 0x21b2152c2a512b6 0x2dcc436440d881a) (w 0x83442a495b952a 0x924627485590de 0x2a961238316943f 0x2c3a560c3bf0819)) (q (w 0x2d3c6074ac78e0e 0x1eaa58fc5c10596 0x2584411886b024e 0x2c8e4e38d32824f) (w 0x1082596c3c30759 0x2cde21f8b358202 0x170435b81811b41 0x245a5a1cc030596))))) (q (q (q (q (w 0x26f2349cd290d26 0x17fc63f49bd858a 0x2d264a08030968f 0xb2c60182a5055d) (w 0xabe2ff8538854b 0x12f229ccb471176 0xcdc1e848bb887a 0x229e22a88a687a3)) (q (w 0x363205ec0150179 0x126c1f84b518c06 0xe46304839087e3 0x2d0a140cc4f0501) (w 0x20844fe4b439366 0x208641089a293fb 0x1d1a4d1c7f91435 0xcc42cf47478666))) (q (q (w 0x286e5558cf88b3f 0x35523ebc1a70fad 0x18144614aab8c02 0x283e3fc8a0e9187) (w 0x26da1f4c31d07d1 0x18042d0426784ce 0xe00180488b43 0x9aa024c5ff02d9)) (q (w 0x18146d5416d9236 0x1d1e19787469237 0x30322cfc3390b3d 0x182468649b78bfe) (w 0x99e2dc82668c13 0x122001c0050005 0xb3400640058b82 0xaa629682a88093)))) (q (q (q (w 0x32ea5bbc1111735 0xbe45994b85962a 0x2e3e0a987aa9667 0x24125c9c08b16d9) (w 0xb145a34b9798de 0x17fc3bb4b9b8626 0x2e9e4da8b46973f 0x2e7a5d4c26b049a)) (q (w 0x9ac5d486230116 0x26041f84ba98062 0x8642ff87b91126 0x2ef62ff88309303) (w 0x2efe0a985ff0f71 0x2ef2551caa31691 0x286c5cb49819302 0x24a454b857b0432))) (q (q (w 0x2d245ef8aa3058a 0x14e45cd8b47136a 0x163a5cbc6230062 0x24f22f5c47d0bd6) (w 0xeac2f5848507ca 0x19dc49b89790d7e 0x26f40df82230ce2 0x17844e48b9709a2)) (q (w 0x2f7c54b83b11302 0x8dc5df8aa31252 0x14e416289b5177a 0x2ea45a48031168e) (w 0x2d1c01842c58c46 0x3ca018c2c504da 0xc415840f380ca 0x11ba158cb1f0063)))))) (q (q (q (q (q (w 0x6b404180bb073e 0x119c0298ab71862 0x29446218c570076 0x26f41428293055a) (w 0xc5c4c48905114a 0x180442589b30d6e 0xb2c2e08b4f02d2 0x18043da40538062)) (q (w 0x14c158826d035b 0x9b61f4841e80a7 0x202c3a983a70e2d 0x30446188c6a858b) (w 0x20c1628835031e 0x229402985c1169e 0x3dc1ba8515046e 0x11742198285055a))) (q (q (w 0x14d462b8ab708ce 0xa4c52887f5137a 0x1adc16583170562 0x315c01089150062) (w 0xac44de81bf0526 0xb2c18b82370d6e 0x9b2162c0530062 0xd241a086cf03e2)) (q (w 0xe1c40588cd16a6 0x20b444a8a4910be 0x99c162887b0fc2 0x117423385050042) (w 0x315c1ba80f70866 0x6fc1568a510a6a 0x26f414282930fea 0x8dc4d980530562)))) (q (q (q (w 0xc435b82cb062e 0x144c2a68b0284db 0x314401841cf839e 0x1da444d8b58855b) (w 0x28ac0c08288858b 0x60601882cb0b82 0x20e401882cb16c9 0x9b40298021023a)) (q (w 0x75457388fe8513 0x8408e81810512 0x9b402980310596 0x5c401e81ce8303) (w 0x2ce4152894f1662 0xc416581d1194a 0xc434982b082e3 0x16f20e7c18102e2))) (q (q (w 0xb2c29a81cf1b66 0x5c60c0803102e2 0x21b441183d918b1 0x1af4332418192c2) (w 0x7564d98030839f 0x2d3c29a82930025 0xc416586b70b82 0x2d0c018428982e2)) (q (w 0x127c39a87ec854b 0xeb42ec8c0b067e 0x19dc33c86bf0a2a 0x2dcc16082c50116) (w 0xc4165889b0ed2 0x8408e886d037e 0x14c14482a503a2 0x178465742c184da))))) (q (q (q (q (w 0x17646d980310596 0x21521f4c0310596 0x99c0e5896102a6 0x4400485970f56) (w 0xb2c2e08b4f02e2 0x14c08e88230582 0xa9414481d10042 0xa4c528803104da)) (q (w 0xfa428286b7120a 0x5c400880090b2e 0xc416585c1169e 0x1a020e5c289054a) (w 0x17dc0a684a30b16 0x25942c98cf11332 0xbec47d8707123a 0x19c4131821e829b))) (q (q (w 0x1bb443581f3029a 0x208c2cb87ab0396 0xb2c2e08b4f052a 0x5c400880090062) (w 0x8408e886d037e 0x14c14482a503a2 0x1ada029c1d504da 0xc415682b10a62)) (q (w 0xbfc154405380a6 0x1be0378bec823b 0xb220a6c3bf1489 0x5c64c4886b0dda) (w 0x33c0e5c3fb0e3d 0xeac5bc8b7283a3 0x99e13f8c8c83ab 0x111422584e716f9)))) (q (q (q (w 0x208422d84c484db 0xa8c30f84228513 0x102c45180d6854b 0xaa6029806081af) (w 0x107c40981010f21 0x20c1d742ad945a 0xb0620586e48563 0x642165c3bf1059)) (q (w 0x1f5a1f4c111005a 0xb8416f805f0416 0x2a341ea89dc8417 0xbcc143817a893f) (w 0x30bc4d28d1089cf 0x35c57f450594e2 0x23e44c540d78a5a 0x96c4c245318ffa))) (q (q (w 0x14e622e8a0e8a6b 0x1536045824117fd 0x108a06ec0dd10c1 0x162e1f287fd1272) (w 0x1d122cbc4710bb9 0x135433145bd83e6 0x286452f880a8bd7 0x150a30fc8cd0d9e)) (q (w 0x1a0c44446798e12 0x1a0642f8895111e 0x1402349c9a506a1 0x1ff20e4c34d0392) (w 0x1ade1f288b31272 0x12a2372c2cf179d 0x339a38bc1f1011a 0xe3c2a147d78206)))))))) (q (q (q (q (q (q (w 0x77c27e43898712 0x116421641df83ca 0xa2c3e8445987de 0x20ac269882889fb) (w 0x21560f988c88fdb 0x336a44dcab10995 0xebc25487510a82 0x27b22a0c3470d7a)) (q (w 0xd2c4b948a58686 0xfac1f18b0f00be 0x29b41d7838906b6 0xdfc5d889c309a6) (w 0x1b743a9870911e2 0x2b543a24389919a 0x16e463d48f98d2a 0x11b458085330bae))) (q (q (w 0x245624886068b73 0x139443f8c8910ad 0x2e8c3bb485789d6 0x79c11b8b529253) (w 0x24f6367841e9273 0x1b8c25d8567136d 0x9e40634567915e 0x14c2e187a084f3)) (q (w 0x1e6c3d687a305f2 0x260624887aa92cb 0x148c54e827b018d 0x16a430285cb1946) (w 0xb5c18040c78ab6 0x1a7c063827f12ca 0x156c2ac86af0d4e 0x1d4465589b70e46)))) (q (q (q (w 0x18143d2879b0f5a 0x1cc4063c5a91556 0x1814222844b115e 0xc064c087ab0f72) (w 0xc0445785670fed 0x16a430287ab1302 0xf8c33143018f72 0x2a7430c86f509aa)) (q (w 0x32ac4db827f0ab6 0x18143d2879b0f5a 0x17240f285a91556 0x16a451486050b9a) (w 0x9fe3dc8605117e 0x18662b982b30e91 0x181429083610b96 0x1864651469f85ea))) (q (q (w 0x189432b84d50a2e 0x1eb426683b103c2 0x198c13d86050f36 0x1a7c06383fb1286) (w 0x1c4439882f50ab6 0x10cc4578cab136e 0x16a43028aab04fe 0x2a72063c3010f72)) (q (w 0x7863d2879b092a 0x17dc2b882f50e91 0x172415982b703c2 0x132c21983b113c2) (w 0x1cc4388848b0992 0x16a430288af0e82 0x31c18080530f42 0xf9423040c78f72))))) (q (q (q (q (w 0x9ee0a588ea83c3 0x4944ef819b0035 0x324c5b4427f823e 0x11742664301992e) (w 0x186651389a288c3 0xdaa34fc08b0ee1 0x37c2d247498922 0x644035816707e6)) (q (w 0x16b42f540df831a 0xdfc30a89ed0de6 0x2a445ca43f38702 0x144c11a803d03fa) (w 0x5bc097842283fb 0x1b7c36c864b1222 0x4be1f2893b090a 0x8ca2d6cd2f0f89))) (q (q (w 0x14c123809703b6 0x9245c645eb8016 0x1b663018aee8c97 0x1b7e18b8c4f1871) (w 0x4943d2c1650d55 0x1aaa3fbc191031e 0x1fdc0c6816512b2 0xe7441049659682)) (q (w 0x225459e845d08b6 0xcfc2668c2f0996 0x2ec41d783b11932 0x27241bf88cd0d7e) (w 0x179404c84e11122 0x2c6c4b280350d56 0x22045a087f70106 0xeba4b2c053109e)))) (q (q (q (w 0xdfc35f888b1aca 0x224440088cd0a82 0x20642f2809909c2 0x1eda4c0c08300a6) (w 0xe1c4e18a6d0e16 0x222c1f6848b094e 0xd2426684cb148e 0xebc1d88341068e)) (q (w 0x233435f86dd1762 0x220443f87e506fe 0x272444884e1109e 0x259443080830bca) (w 0x272464f8bf487db 0x34245d986aa894f 0xff438f470b919e 0x129c4e18aab029e))) (q (q (w 0x105c38587b7193e 0x270a253c9c910fe 0x29b238fc49507be 0x52c50c84c7898e) (w 0x20c0c8818f01ee 0x135c27a8347075e 0x218438f86a70de6 0xed41dd8c99094e)) (q (w 0x21fc426837f1162 0x1b7436786bf0762 0x27243a98709119a 0x26160e98bd8894f) (w 0x26ce04d80990d55 0x26f61828b8505e5 0x2c6c61a87a5031d 0x260443047a5924e)))))) (q (q (q (q (w 0x44458e81150bfe 0x8fa4c0c18d031e 0xfb464f886f1282 0x6442f2889106fe) (w 0x26040ae8165163a 0x226402287a50eea 0x1b1c189423f9002 0x1a11fc23f05a6)) (q (w 0x8ec33e822103d6 0x31400f84ad04c2 0x148c09b813b0542 0x2464322868d04fa) (w 0x17f450e8acb12d2 0x1f944b288610886 0x200416b887f109a 0x14c40c8899057a))) (q (q (w 0x182a003c23f0f2e 0x31400f81b703d6 0xa8435387cd0442 0x9f429181370276) (w 0x100c1e383c50ad6 0x25a448c86450d1a 0x278c45c8a071596 0x21bc22782bd0bfa)) (q (w 0x21343f28899000e 0x1e5c029881910fe 0x1fda003c801047e 0x182200fcb411636) (w 0x12c400f88611846 0x1a9c0238528818b 0xe440548b710ae6 0x9041e5844d07fe)))) (q (q (w 0x3143ba404791a2 0x1bac30e814d008e 0x23343a988af0c66 0x206443f884d0bfa) (w 0x11e2e0879700a6 0x179444884a71761 0x11c43788cd0d7e 0x200411f8895000e)) (q (w 0x6340ae8c40800f 0x11c44c844f003e 0x404430896510de 0x14c40c800701ee) (w 0x200444a823f0f2e 0xf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,46525008311332839289758298351077564423),(2,8929305122037949988920),(3,599235521463166911080588115982),(6,15302295687),(9,15302295691),(11,15302295699),(13,657604719695413264),(16,1425454),(17,747804643539490373091471999016),(18,100957333674372041076719688),(19,856689267492560256311295688710),(21,130868802688602808906743815),(24,2031799),(32,69823398930376540992635015),(34,16241279009),(36,125356741959815),(41,183),(48,14362787926),(49,129660024460957366941220875),(52,792727552393306248),(55,8707921675161204768911),(57,13624287371),(58,3166841946425577600608726120151796729356886022),(59,108203325485551235583762519),(64,6493956555211755569288),(83,8855446057364291846193),(85,14362001441),(87,1121528263040417945),(88,14026924169),(94,96768768565387),(95,30226355597675110108250122),(99,1116978477213294620),(104,16616688732438838669019731254139215882),(105,4722848400468722704410),(107,616567288468577162365918314690),(110,8929197025756456042582),(111,73753441132043928268406934),(113,16309264599),(114,1035913683047768091),(115,1117015867252965465),(119,99516339609744),(121,465519862226156918735029526667),(132,1540145),(134,118207567044691),(137,100953275899650757286821902),(139,118761685377159),(141,8855450584057690783888),(142,1121528813870055600),(144,72846193360510446021918877),(147,8634085135077652299823),(148,9150666047630171045977),(151,2332704911683889999746590998478873),(156,68010047157495888950247560),(161,8301611356051189760048),(163,8929192491917373464690),(166,576522881220706336),(175,8892357587951122882713),(176,12080775184),(181,465521978768750508364916793490),(182,16107643009),(184,1080992568462540842),(186,1040455772025577647),(187,227056332537936),(188,121508719665298),(192,8966198606891196842080),(196,9150593984536695742522),(209,80273610948643),(214,131951865372700),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,6862873421734660751393),(219,14905419600110310195234),(220,873797843311214726),(222,1597620),(225,842269348727013518),(228,13208332681419566800903),(229,282280555386464868729455443986),(230,940940819793613608619046830160),(231,4722875446258225520654),(232,282280555386464868729455443995),(234,12323433926726932578318),(235,100067236438150),(236,1974447),(237,126456052375686),(238,1085496168560664777),(239,1612345298024603689),(240,34759864332723168586686486),(250,2170465435547780508135207559380998),(252,10994520702001000833034),(253,13357037046313148792874),(254,571996609616832883499799339150),(257,102266259726474),(258,128654538793098),(259,128655344099466),(260,1053944579064422538),(261,52174349017582079009859655311515041832),(262,576523980396748826),(269,1558308698827866138),(270,132506252443793),(287,1089973925839052914),(290,596757829656280904789178687636),(293,1085463728873414798),(303,11289920813158069854226),(304,11289920815357093109778),(305,1507377),(306,7464226349788575595481029014847522),(307,122105197404643204591271965),(309,16644964481),(310,517249304646302032736186992203681981857826),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,576514084523155473),(316,4505254168113135039341533031769144145050140706),(317,14429659163),(319,7932780074412939157537),(320,1085489020795371696),(324,614091105974079552172769075408),(327,1711434386572271645),(335,17780452900010269817773376359702478854),(338,26297162157928486757777430),(339,72541305245646266477281368),(340,1753174),(341,1080934836585889873),(342,103371643899063401802555474),(343,136352126951553),(344,183628039012422),(352,9187559539076595622088),(353,8412728725739240865937),(354,747783489994383623398969696294),(355,8855274888140710928435),(356,70375992811562),(357,1080966171660525626),(360,9187577554574280925337),(364,121510397894811),(370,2109625644049796111800782264066073),(373,1058442681200550027),(375,12322934004627232448526),(383,136905372786883),(384,1121528813870416052),(404,14794739153262386675778),(423,62128917282904),(424,1089998117913944265),(426,117661167575174),(427,126457260597382),(430,114860719424489438063321117),(433,13208332681419164295238),(434,127243279833567804797796360),(436,8301971678659016269964),(437,14021182882811719942224),(438,7674741834561635860620),(446,576523981134954583),(450,13691871370),(452,2596433187819015606109534255595534),(454,183624683593798),(464,1414190210337841178),(484,12550791307),(488,1085496718383653069),(492,62129588371515),(500,10268778631),(504,58827831853085),(505,174243681585013293824994888535570160697350),(506,1558308700170149914),(507,133055135768722),(514,1080987619922960528),(516,66498705311953524133896332),(518,8855446079355061403737),(522,190230343336010),(524,6936818044912748806298),(531,14564253847),(555,9187505488733838868674),(556,1094492921246458006),(560,136904298914000),(565,9187505488733100589209),(567,8412728728488221622417),(569,16711549081),(570,7464540825551798502176632639201328),(571,95667579125894),(573,1589832798050156624),(591,9187505493130475708561),(596,4722830383870988599310),(597,15034196124),(601,74962366951659658565591218),(608,871584746813756560256791142432),(611,12766160323279558746138),(618,194620672491619),(619,194621209362531),(620,194621209395299),(622,136903694917813),(623,16242229475),(624,16242262243),(627,56826413419416140163268748),(637,900817241850847366),(638,123157987401824),(642,8412728725738234290321),(643,8634085103187788529690),(644,102814740168732),(647,1080966725309087856),(652,136905439715529),(653,190225914232906),(655,13208413748962376736809),(659,152463948567078497995445275019153089290274),(661,13282196226605859799080),(664,284754017355024876203109752858),(666,544998780790300701),(667,14757935755252007075892),(668,9187514500331542864072),(670,2069053393575331976329668780900358),(671,940939006663134092958282113050),(672,38689574294818501500985358),(678,34155954825249610090799121),(686,277331515939561726010775109666),(688,15906717917),(689,16108069068),(691,316949224306360794348671172696),(705,104581012674739473236803610),(706,136905574064281),(709,34760011906681805778165782),(713,11585037196439035723823),(715,9187564043226247004313),(717,6789090952341408055430),(718,1085467576290951184),(719,1117025214175879373),(720,1855545176065015888),(721,837765198672740496),(725,193521630584864),(726,136901681193018),(727,1666395090622799925),(730,13724918087124272185396),(732,9187564042676491329638),(733,12618009843415447429145),(734,4722848401019082498074),(735,136355885252797),(737,123617129618052973334986786),(738,7708226811946639649682388093968432),(739,12766119794734088814618),(744,136905372737650),(745,1163291),(746,255042247670801051667463872529),(750,1121528813870317752),(757,126455582449809),(762,517250467720795867750913541548476402827330),(766,3539072),(771,544988887400505424),(773,14351864145614343323654),(774,136903225057464),(775,14499438098204019736582),(776,14497112150),(777,123709823754385),(778,14942159955973048975366),(779,15089733908562725388294),(780,1035946675981140177),(781,3449143),(782,3481969),(783,41210976806736611731790291534881677334),(784,3547451),(785,1974318),(786,14315123789751604543522),(787,247605237042488134778759692312),(789,117570471080877648846643206),(790,14647165183078376472610),(791,3350797),(795,1044962122311319752),(796,3318037),(797,837755303000948879),(800,3449113),(801,3514649),(804,4783645973319047778370065694918802938540466182),(805,132506856521903),(808,107212048482320),(809,3350817),(810,544992735422504985),(811,3187043),(812,3186983),(813,14362771542),(814,6125867125761287662362824324538382),(815,11745312907),(816,14647165200672710262850),(817,576524531696156754),(818,12322934004626560786446),(819,3285347),(821,163425616307353245215308726278),(822,8634085150470546735193),(823,118211593576471),(826,136904231329888),(828,1914089222441812042),(829,3186995),(832,916148777938759212642010529842),(833,13651108587333000814642),(834,1116995522328051832),(835,31131906138138427236147242),(838,3547447),(839,123709555286161),(840,7896044216647773003834),(841,599232802892935523624921145538),(842,576493741612089370),(846,747788327911460538984306098190),(847,1053921484755820559),(848,80273610948709),(849,3318087),(850,1711434386572542012),(851,14942313105852063088706),(852,1035908187906162790),(853,1089951383434608754),(854,1080944184179867760),(855,15052993570294320398402),(856,68010047175509187612508294),(857,702641815480746012),(858,1116972981198831736),(859,34760011911194751254372374),(861,12323479010008984322062),(862,2744448),(863,3514703),(865,1558308699163516954),(866,3947963552182848315406),(867,133053592068210),(868,1121529362955043000),(869,1116971880478531599),(871,3514711),(874,136905305071728),(875,128653330301021),(876,6510215200),(877,8633783371911648034922),(878,3514715),(879,136905372336303),(880,1053922586415644778),(882,16711639221),(883,1585333595798052896),(884,508965585791721498),(885,3514721),(886,1080992568462647392),(887,15705358563),(888,118209782194321),(891,9150292205975515480184),(892,3449191),(893,3481959),(894,576493191252123674),(896,32040297801453765893636102),(897,2028456387322212241866639072747526),(898,13318999609771288756258),(899,3416427),(900,3481963),(901,1089989317860925554),(902,277331515939597768003812868140),(903,6510280736),(905,1666398390298755122),(906,203417369329699),(907,4722830386070548766731),(908,70373710807054),(909,297140974714950986839901093940),(910,16443179189),(911,70375925538901),(912,55617118538808251510825103),(913,3449203),(914,1540294300318351382),(917,16711647385),(918,1121520015294005401),(919,122408203798455938494070850),(921,8633760840166997958711),(922,1094503917638443206),(923,222109000089699),(924,8486470633048497086598),(925,11142315338119512449051),(926,576519583088435280),(927,190769227251741),(929,1932092074401251350),(930,576493741612023834),(931,126458670014677),(932,14021182882811719983184),(933,1089957431553958002),(934,8634040080387332194393),(935,1630366294208208938),(936,3440768),(937,3473536),(938,127006881923177),(939,221199),(942,5387097863744825712655),(943,136904567431383),(947,15053052125886106181698),(958,684627416971264024),(964,7342380665317805056038),(974,62129588273200),(975,8265118743802924302488),(983,8265105217604838694970),(989,133605160050835),(990,133055471313042),(992,12416393270),(994,12483723322),(996,15302295731),(997,1504261105923530766),(998,14315123807345938333762),(1000,15033860192),(1002,172627285393437),(1003,11437373171306787553299),(1005,1630365194696220719),(1007,7896026202252887867535),(1009,15101198429),(1011,53331682918429),(1012,136904633983078),(1014,8634112156672665083962),(1016,188030850195478),(1017,8486322025257252274310),(1018,136904768463029),(1020,14497276099),(1021,299616854756740847033538379810),(1022,1558296054108479517),(1023,576519582752784426),(1025,15234998425),(1029,576509136654090262),(1040,9150670557827942711496),(1049,576517383058546710),(1051,12617949363),(1066,91277847448039477437923375),(1067,203425893236837),(1069,14429839495),(1101,8412728721890346549405),(1102,12322934004627232448586),(1103,11437814574651831443511),(1104,196819561537571),(1105,1026942225639678146),(1106,255045874337669515748789338118),(1107,1013429227600052344),(1108,9150666047626010296409),(1109,3449209),(1110,508965585724760081),(1111,3383424),(1112,199019188805730),(1113,1540294300385599510),(1114,576527280542253112),(1115,12483674283),(1116,576514084523606048),(1117,106390195037559124419862560),(1118,4722884455657577693222),(1119,3088512),(1120,581900735574752482063663251626),(1121,544997684231667760),(1122,62129588469840),(1123,576522881690370096),(1124,11142297321521979711530),(1125,1080949679992873053),(1126,3506304),(1127,14429593735),(1129,11142315338119512449038),(1130,14429667463),(1131,131953744543791),(1132,127008962429102),(1133,136355885252793),(1134,8486466127797655748697),(1135,13577348635934796931113),(1136,199026839265387),(1137,16107602049),(1138,102266997776442),(1139,123708548259985),(1140,14429659278),(1141,14429667481),(1142,8486322008206566809616),(1143,963850593868234838),(1144,3481935),(1145,125909182128248),(1146,132506252411081),(1147,2951812344557387202574),(1148,2596396037224760788993072257359898),(1149,3416379),(1150,8523368657782637453447),(1151,1008886590141939808),(1152,837749804301860922),(1153,837755852756664378),(1154,102266930888860),(1155,86321931640974),(1156,1540294300385599558),(1157,3481903),(1158,1396212651641987110),(1159,64080595611984007657504902),(1160,3449175),(1161,819735405792378934),(1162,66526963753040),(1163,136905507012789),(1164,3547439),(1165,544997684231733304),(1166,3416445),(1167,1121530462063755417),(1168,15680196387296646717487),(1169,56523997492568146146705554),(1170,10336018579),(1171,12550611091),(1172,111834788547995332696752144),(1173,14430003350),(1174,132503299317935),(1175,13651108582383788974135),(1176,118210050629785),(1177,18136064257745605194104854),(1178,3383631),(1179,3416411),(1180,797231150879072294),(1181,4243165516503265624090),(1182,1932092624492707862),(1183,96768768688273),(1184,16644833409),(1185,576524531696025650),(1186,131951596937240),(1187,614090803558139176332473483398),(1188,12550643847),(1189,995414277253963912),(1190,1089997560506671187),(1191,15503745190),(1192,13208413754460270542886),(1193,12323506033797919981582),(1194,8634112177563386011744),(1195,1040455773166362759),(1196,133055336538247),(1197,131956428898385),(1198,132505715417264),(1199,499769),(1200,15033663581),(1201,16108069073),(1202,1089994819311722610),(1203,103916332589212),(1204,576527279736946744),(1205,7158178969948368552070),(1206,8855473083357954695207),(1207,11437526291494759424041),(1208,1400645325454360590),(1209,2028448957264014187361744988487686),(1210,2028404384168011861222355525255174),(1211,10335928343),(1212,3416435),(1213,11142315338119445266446),(1214,136351657099416),(1215,1418659723963842574),(1217,13208332681419566800943),(1218,127005338452103),(1219,4868357715826667050696222863384602),(1220,16107962497),(1221,11585073225236054728730),(1222,1630362445917151279),(1223,4722848401019082522671),(1224,6493938540813246103686),(1225,119304595710044),(1226,1089950282312065105),(1227,74962256100039186598527120),(1228,1711429987989159996),(1229,1657386792460615728),(1230,118211594215559),(1231,57491565274016088930940530553532915718),(1232,4722884429266077171738),(1233,1035946675981140168),(1234,8412728726839155589314),(1235,9187505493132019597506),(1236,14564376787),(1237,9150269686871960772624),(1238,481935743167102990),(1239,129204361674891),(1240,594277717488507509180875276428),(1241,1089967326890156146),(1242,1482928),(1243,66528171884636),(1244,62871522002217068389302406),(1245,7674746338161263214731),(1246,8412557568608946045081),(1247,102266796662930),(1248,2028404386284037923462673126735878),(1249,70375925579858),(1250,995412079573180603),(1251,16711983320),(1252,133056007512178),(1253,1116996073896181912),(1254,8892357587952331268290),(1255,819741454247182390),(1256,10335953035),(1257,15101264077),(1258,1117016417008984216),(1259,1204366),(1260,15101296841),(1261,136355549880545),(1263,118207634554904),(1264,66528171720760),(1265,576514084792107040),(1266,70374918864922),(1267,8412728726288393060509),(1268,6510231626),(1269,693282995252667918627511648273),(1270,30226244881179669325561862),(1271,127007620407462),(1272,1121520016703504534),(1273,1630365194696540234),(1274,1121528813870252208),(1275,247614305056154502556540813318),(1276,8412728726838417309849),(1277,132502963167313),(1278,1085496168627806416),(1279,963870386017124486),(1280,190222021771290),(1281,1540294301392232470),(1282,1585329197751697440),(1283,576491542320398358),(1284,16241786994),(1285,136901815607472),(1286,3408000),(1287,1035949424827359432),(1288,599232802892935526924194168989),(1289,70376529690716),(1290,63779258589244),(1291,8892019777293851410572),(1293,1044962122311319761),(1294,4722911466257004249113),(1295,16175112367),(1296,118761685926023),(1297,1013428126947156118),(1298,1441849),(1300,544999334170386520),(1302,1540287703315832914),(1303,13208413754460270772294),(1304,648596970684858415),(1305,1085493966248730794),(1306,118761685926041),(1307,74962256293719262832951494),(1308,96218408689806),(1309,13577348635934797389872),(1310,15101296721),(1311,123709823844433),(1312,614085967264501865862003212471),(1313,15101263953),(1314,576514084792041504),(1315,15101239504),(1317,1121528814205984976),(1318,1228827),(1319,1228939),(1321,131957033582792),(1322,14020102016151365050397),(1323,576511334804840477),(1324,14564352151),(1325,576520130897862685),(1326,13355827335),(1328,1085496168560730313),(1329,9187573055923462799573),(1330,2028456387322249135360833805762570),(1331,120956816359563),(1332,1163287),(1333,8117522241875204046988),(1334,190222693007386),(1335,70375925481486),(1336,123708816728209),(1337,10268819591),(1338,188431),(1339,1085491218274975889),(1340,16174776465),(1341,127006881423399),(1342,127000640020519),(1343,247614305056154502006784999430),(1344,14020070494803673833564),(1345,12550545547),(1346,1228815),(1347,123314123386405014953541657),(1348,1657386792259428429),(1349,9187505493132220842129),(1350,9187505493131415535773),(1351,96768432914478),(1353,96768431890447),(1354,131951059804241),(1355,9150598488137800417432),(1356,7785422908),(1357,75264524628598619060584605),(1358,299615645683329272013247643682),(1359,9150521906047507890285),(1360,466993),(1362,12349464721),(1363,247614305093043486554576797702),(1364,30226355602178159979806738),(1365,63779258589276),(1366,4464639043075850993704),(1367,1044962119693811886),(1368,8412728729037172129949),(1369,279807395206457740615961870370),(1370,15200662114420969373776),(1371,131953744789648),(1372,1261591),(1373,221207),(1374,125357010428043),(1375,8929192488617697656946),(1376,72543814282076662012780625),(1377,136903694680181),(1378,136903694131257),(1379,229255355842602),(1380,3039579),(1381,4722911482202137485337),(1382,118211594018951),(1383,16174743697),(1384,10066550799),(1385,12215287862),(1386,247607957310063223079140941863),(1387,14020102020550821240924),(1388,1666398390298886226),(1389,100067437764751),(1390,12619077197077225750535),(1391,132506722107537),(1392,4722830383871055749137),(1393,132505110978665),(1394,12323470003356264169486),(1396,8892357587952868163778),(1397,202317723664461),(1398,8892357587952868188354),(1399,70375254392864),(1400,133055337078985),(1401,1044962122311057582),(1402,1085496168560591049),(1403,16174686254),(1404,8892344074954157342896),(1405,136905572950073),(1406,1585337444088782880),(1407,75264561580636860640370904),(1408,1121529364297220297),(1409,8633913992245169733770),(1410,8928931279289554354290),(1411,131954012979247),(1412,134706416484541),(1413,616566986015765833424005963970),(1414,12550643854),(1415,199018786078762),(1416,842273196279382070),(1417,12617949337),(1418,12147990681),(1419,12349513885),(1420,103916063924278),(1421,1089951383904444530),(1422,1089955232597753970),(1424,103916399673398),(1425,9187491977384999534737),(1426,100063209406518),(1427,1414189110826229789),(1428,34156102421708652494954522),(1429,1360113478899417105),(1430,1504264402646474766),(1431,8265109701964690702432),(1432,873796744135131270),(1433,14020102020550418194477),(1434,12617969311017995788313),(1435,12618009843414642122777),(1437,7158124910807975280774),(1438,8523413684433464967302),(1439,14429569159),(1440,14429937811),(1442,69518621698681120282239015),(1443,16644472961),(1445,8855274904080005603375),(1446,13651113095329600725047),(1447,15369437304),(1448,193520556769312),(1449,576487143736950822),(1450,11437499272096421175334),(1451,29922832695026112912244742),(1452,1360113478899384337),(1453,127008760782983),(1454,8929305058264664907793),(1455,100615448510550),(1456,963870386017198219),(1457,827000166606372321211361738799),(1459,8486511180284925698087),(1461,1414162722278776874),(1462,1504258906229702670),(1463,13577380161131920097297),(1464,4722830383871055749134),(1466,12550643862),(1467,96217603448967),(1468,1504264404458881038),(1469,1089968428347703312),(1470,208914994700348),(1471,125356406603951),(1472,11745280135),(1473,11745304711),(1474,125355802468505),(1475,414375151149465614),(1476,56826413423925238221193362),(1477,133055739748507),(1478,132506856521904),(1479,1008892084880891931),(1480,873797845257437327),(1481,12322888959833724542993),(1482,1040455773099180166),(1484,8412728721890614984857),(1486,1008891537675518010),(1487,136349106577424),(1488,9150287705671201398812),(1490,1008908581582118970),(1491,16644440193),(1493,1035927981665935530),(1494,1504255606821888014),(1495,183625623142470),(1496,183625623142414),(1497,14429692051),(1498,1013422628717961364),(1499,846763051541749900),(1500,968374534997622918),(1501,136904499994759),(1502,136351925149754),(1503,1116978478152376347),(1504,968382784086392978),(1505,1089950282781990928),(1506,123709555376284),(1507,1116996623853338776),(1508,6936818046562083356826),(1510,1035927975692394550),(1511,12550865077),(1512,30226355597674560419545094),(1514,16712007861),(1515,15101198425),(1517,14832705692),(1518,103365838463119),(1519,15101141148),(1520,15100256345),(1521,15100223569),(1523,1044962120163614886),(1524,8412728724089973784721),(1526,1062978720112394410),(1528,72846193360509896266252482),(1529,1878060425422848042),(1530,70375925579802),(1534,13355929156955920621615),(1535,31133049948863736691679246),(1538,9150422813659485626426),(1539,9150548930945954291766),(1546,1117015863091470423),(1547,84122774093878),(1548,13208337187767973240879),(1550,1117015867252736089),(1553,8929233021562488823895),(1554,106394622792077815088644128),(1556,465519862226156918735029543055),(1557,136904902647914),(1558,1080963972637270070),(1559,8412728725739174199490),(1560,68917073707745065244696750),(1561,7969822201690302128264),(1562,10268844167),(1564,1121521663957401775),(1565,136904499921071),(1566,108203104088588605979025455),(1567,102265051635847),(1571,9187505493131415617730),(1572,544998784414572632),(1575,16175112368),(1577,1585329197751205905),(1578,12282208403),(1583,1117024664487215270),(1585,10537255051),(1586,11745337483),(1587,11745280145),(1588,82209907429036953385967623),(1590,1121530463808970936),(1592,9150675063618673508408),(1595,9150639029324163661929),(1596,125356406595726),(1597,15436513382),(1599,16644472952),(1605,68917073748281861346967709),(1607,136355684065397),(1608,136355683663989),(1609,1859764),(1611,15302295719),(1612,1089950282312196177),(1613,1090003059340124272),(1614,136349911810141),(1615,133051376877661),(1616,1116992770998689846),(1621,66528171753532),(1622,1612345298024849446),(1624,11437499272096421175318),(1627,12080840728),(1628,15704948842),(1629,15302295723),(1630,837748699420811279),(1631,9187564043226314096814),(1632,96768767647783),(1633,1360112928808026129),(1634,8633913996085943459883),(1636,8264843986837359870045),(1637,47153494062834282639663137),(1638,702645114417979425),(1639,8117486230120816607376),(1640,8633913992795529527434),(1641,70730646787499311175688359),(1642,12323478983611712454670),(1644,16241819762),(1646,235852425560090),(1647,9150620988537844391975),(1648,3473521),(1654,8634112112688173015079),(1655,747786514375139103323181146126),(1656,13355951674954057474095),(1657,12617900177),(1658,62129588011025),(1663,10537345171),(1664,11745312913),(1666,1040455773099180175),(1667,1585337444088807456),(1668,10537279627),(1669,1121530462734844057),(1671,1085497267669303441),(1673,8412728726287990104209),(1674,8412728714190879137937),(1675,8264848490437457002592),(1680,12483690652),(1681,576514083986341917),(1682,74962256266689966742110352),(1684,136905506881717),(1685,70729023424464184121835655),(1686,127006680727726),(1687,16711590045),(1690,1558298802887548957),(1691,9187564041576979857602),(1692,8412728728487013326993),(1693,4722884429816101527578),(1694,13872496542763753201720),(1695,16711647413),(1697,38689869460746877603864623),(1698,74962256266689963789320336),(1699,1089950282311655439),(1700,14020102007353124495411),(1701,8892357587952868016281),(1702,576514083785015322),(1703,9150548933144977547322),(1705,9150639005139001606187),(1708,1121515067156136117),(1709,102265051127866),(1710,16107602032),(1711,13651108582384124518455),(1712,8633783376859517468778),(1713,14942159969718018203654),(1719,108203325476538537428312111),(1720,94909827478753528008081455),(1727,1080990361923018823),(1728,576527280475226199),(1730,810733705034997793),(1732,299615644760879468440541593634),(1733,12080873500),(1735,106394622395774244099989536),(1736,98967925956720),(1737,871584749912845593437014818848),(1738,7584096344),(1742,8855139800492855271457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a00fcd3f1975 0x1e02288950c02 0x5342508b0d0f6d 0x11e0418603008a) (w 0x2a613082fd1a91 0xae413385b50bf1 0x2a45038a1d056a 0x182c30a87270cfe)) (q (w 0x121c1ef83e700ba 0x283436e891d090a 0x21fc42687e5119a 0x218400e8c9f1392) (w 0x59435580f70f6e 0x64458689650296 0x11c437818f13ae 0x1e5c16b80531032))) (q (q (w 0x1c0418895047e 0x25a428a8be6800f 0x226444581bf0886 0xacc1678b710446) (w 0xc54189823719b2 0x24640298819109e 0x1b1c53c8d470bfa 0x341a023c96510c2)) (q (w 0x1b1c18a405d932a 0x11c437805d049a 0x200446686eb008a 0x1e003823f0f2e) (w 0x11e30189c910dd 0xb3c66c4007800e 0x22643fd85cc80bb 0x11c40e082990682)))) (q (q (q (w 0x88c59685710866 0xb41208c990272 0x57c58a86ab112a 0x6443cb815902b6) (w 0x1f9407b8101031a 0x20644278881109a 0x281a054c77500a6 0x2b5447c80c592be)) (q (w 0x17f448c82210446 0xacc47c82a0829b 0x7ae18a831705ea 0x17f4346814d046e) (w 0x6440a38860829b 0x53407b80a9031a 0x14c40c887f109a 0x17f448c88cd0d7e))) (q (q (w 0x1d4c30e87511156 0x6da054c82f1a8e 0x7045038d63056a 0x88c0f482dd038a) (w 0x51e2fe89190442 0x88c19f8a7b1115 0x326459686650ae6 0x2d840af88950482)) (q (w 0x1dd44278881082e 0x281c06882a08477 0x8f411c83170566 0x4543cb8147046e) (w 0xd404e823b10c2 0x174c0c6808301ee 0x1874054814b02ae 0x1d4c35f89190d1a))))) (q (q (q (q (w 0x21343f288cd0bfa 0x1dd4029881910fe 0x2004003882f008e 0x53407b85a28153) (w 0x2a43db81531a8e 0x14c40c887f109a 0x20040038047105e 0x70413b89748153)) (q (w 0x33640f881e9038a 0x1f9411b82210446 0x14c40c887f109a 0x20c0618a0901a3) (w 0x6340c8806b02ce 0x20bc2fe891901ee 0x17f434681ea828f 0x1e5c396889883d7))) (q (q (w 0xa8415982b90576 0x1a5447c81e91382 0x17f4346884f0e8a 0x213443f80531032) (w 0x534047808d05f6 0x206443f884d028e 0x20bc3db815300a6 0x8ee07b874a828f)) (q (w 0xf9c026860f0c51 0x107c09d85210a46 0x1e5c159886112d2 0x11438584331132) (w 0x344c6978b15162e 0x234126889519b2 0x1f940a681eb011e 0x213c440887f109a)))) (q (q (q (w 0x190c04f80531032 0x136466823b0d9e 0x34467f849f12f9 0x5542e980831636) (w 0x17f448c8147009a 0x20bc029884f1102 0x11c00388010152 0x1c6c13b8cd8809b)) (q (w 0xbd45be85fb071e 0x10d444c82d30626 0x247421d8c23087a 0x2134506870f148a) (w 0x72a046c86f0922 0x348c69a89e30772 0x2bf436e887f0926 0x2bba054c8cd0dd6))) (q (q (w 0x346022870b132a 0x2a41d280cb0299 0x124c52b8d231a6a 0x11406887b702a6) (w 0x14c40c887f109a 0x2a643088cd0dba 0x21bc05480450119 0x20bc4008047009a)) (q (w 0xee43574007800e 0x2a1c4f188b9091a 0x13646686eb15fa 0x2c12046caf90995) (w 0x1c5c18c65163a 0x32e15e82a08153 0x2792068c4491595 0x2a44308c9f07be)))))) (q (q (q (q (q (w 0x52c068879711d2 0x148454e87fb031e 0x2dbc13b85710a46 0x1f945bd8c790786) (w 0x20640038881109a 0x289415040d180a6 0x20640688233037e 0x338430e80f700a6)) (q (w 0x34600385fd0d1a 0x24340a3c0531031 0x34411b8233037e 0x34600385fd0d1a) (w 0xd041a48bd1083d 0x218459683ab0886 0x47c3ba8c990f2e 0x25c04c89b3163a))) (q (q (w 0x23c436780d10106 0x21fc3f28ce1119a 0x34644c80f7000e 0x1f9a0aac8990c0a) (w 0x110c59a41cb877e 0x8f602387448477 0x3bc0aa89b30321 0x33641678155800e)) (q (w 0x33cc3db8249112a 0xbd417d83150626 0x1a11ec007047a 0x924504423f8492) (w 0x9245ae4261800e 0x20ba133c00716f6 0x1c0f381ff047a 0x11602286d88533)))) (q (q (q (w 0x28221c7c2611129 0x333a022c04504ce 0xa345da86931562 0x141466c83090626) (w 0x114437884f1102 0xf6c617426790c2 0x148c00180748723 0x22bc55a86410c8e)) (q (w 0x21343f28c990ea2 0x14c40c82bd10fe 0x117c22e87971132 0xe441c389d30866) (w 0x213c440824716f6 0x2184003804510de 0xbec5ef823f112a 0x99c3db8c9f02a6))) (q (q (w 0x20bc023804510de 0x1e741238c988007 0x8dc00385e51122 0xe11f8003112a) (w 0x1d602284c910dd 0xf6c1758abf0585 0x228c1cb88fd06a2 0x21bc003884f1102)) (q (w 0x9840018861008a 0x13346458d20847f 0x114437884f1102 0x179411f800310c2) (w 0xbec4b2882e847f 0x24744cc8a110f6e 0x122c11f8891141a 0x114437884f1102))))) (q (q (q (q (w 0x98444a804710c2 0x14c4be407580ea 0x117c22e8003047f 0x114437886100ea) (w 0x9f41ef8a9c8007 0x1f544f28a550bf2 0x327c0a58ab505f6 0x2a40c68c990f6e)) (q (w 0x22bc47d891d18ce 0x11e430280d1141a 0x1c42687e51132 0x105c19b8331105e) (w 0x226a03ac4330006 0x16c64f83ab0762 0x27dc0ab823d090e 0xd041ef83e713da))) (q (q (w 0x404405841f0692 0x213c440887f0fca 0x1d44488804510de 0x283449b875311e2) (w 0x1e5c0018147008e 0x20bc219807508e2 0x11443783870662 0x1d6022886f13a6)) (q (w 0x269c264805d0d91 0x114437884f1102 0xf6a02ec89500ea 0x2824114824713de) (w 0x1334003889500ea 0x2f7a054c04510de 0x22541ed80d182aa 0x8c4123804510de)))) (q (q (q (w 0x2a42e9829919b2 0x17444a8075000e 0x2a6022886f099a 0x26d412380d11a49) (w 0xc20b800719b2 0x220405489f900ba 0x21bc427889500ea 0xe13085e5008a)) (q (w 0x8dc0018cf51121 0x2824124889516f6 0x1e7444a4003800e 0x224400382370492) (w 0x132a02eca090762 0x114437884f0502 0x1d602e80070492 0x160403a85610989))) (q (q (w 0x11443780070492 0x32641b5407580ba 0x1d044cc82f519e6 0x122c02388af0e22) (w 0x1d444a8891000e 0x174022886f0996 0x1d6124895c80bb 0x63c5e8814b13c9)) (q (w 0x1afc04180890752 0x3744668347039e 0xc445887f0fca 0xdbc1d883590666) (w 0x1dd41e9889506ce 0x2764245804707aa 0x23d2023c04510de 0x1c022886f00ea))))))) (q (q (q (q (q (q (w 0x22615e891a80eb 0x2e6426687970866 0x1d444a8c471132 0x213c4408331008e) (w 0xc445804510de 0x1d611b8d20808f 0xec455885730bca 0x213c44084cd0992)) (q (w 0x11c02e804510de 0x246c45784330e22 0xc44586050a2e 0x187423a4045871e) (w 0x92444a860519c2 0xacc5528317046e 0x1142e08003000e 0x294c5ea8cd8808b))) (q (q (w 0x11c00180070492 0x30ea001c0451132 0x226400180071102 0x63a001c147008a) (w 0x3124001400781e6 0x1e4421985e10f32 0x157c144404588ba 0x1143ca89cd0b3e)) (q (w 0x1e3c3c389a508ba 0x22fc2e4404588aa 0x178400185a90bfe 0x145422e87990866) (w 0x1e3c3c389a507a2 0x2a743538278808f 0x17e42fb84950ab6 0x1e343c2877b12be)))) (q (q (q (w 0x1c8c45787410b52 0x14840f286050ea2 0x278445787310b92 0xe1c21980030b52) (w 0x14ec3c78787134a 0x1e64302804509ea 0x1784023879508ba 0x11e2f28782808b)) (q (w 0xcfc2138a850e31 0x1cc42e485150a16 0x16a42ff837f115e 0x10cc2f1800309c2) (w 0x1143c9845d0f32 0xcfc4788bae80bb 0x18141e18a370ea6 0x1e1c57640a98aca))) (q (q (w 0xbec65540d18f1e 0x38c3bc800301bb 0x1e3c068848b1562 0x11743cc845b0f0e) (w 0x2382068c05d0f06 0x17fc3a980a90e12 0x296c3bc85050eb2 0x17fc06887950aa6)) (q (w 0x1e3c02e878306fe 0x11743cc845b0f0e 0x285202ec0450f26 0x38c30940a98b52) (w 0x269446283c30eb2 0x1143c9878f0f0e 0x1e4422e87990a2e 0x3122068c79500ba))))) (q (q (q (q (w 0x11743cc87950866 0x1743c880d10006 0x96c12b862681a3 0x1c8c59981df0b22) (w 0x22bc3a887410df2 0x134c2ff89e10b52 0x1e443c6877b0006 0x38c57640f38f32)) (q (w 0x3443c180f3028f 0x1e1c022879300ba 0x3ce219845d0f1e 0x1544269837f0cf1) (w 0x178c41080030ea6 0x1e642ff87930f22 0x924570877e82ab 0x77e0298781046e))) (q (q (w 0x273402e845b02a9 0x1e3c3c3845501a2 0x11622e804501e6 0x16a402ec5e30005) (w 0x77c18b40d18f32 0x1e442ff8acf0eb2 0xa079c2b30f32 0x3dc2f1842f0f12)) (q (w 0x192c3bf81c70542 0x1cc407985cb0a2a 0x1e042fe88af0d1a 0x1e642ff804500a6) (w 0x179406887910f26 0xbec090877881a3 0x1e1c3c7848b0bf2 0x22bc3a084c9008a)))) (q (q (q (w 0x1e0c3cc85ff008a 0xfbc30c40d181a2 0xc07184c517e2 0x1e1c3c780d10b52) (w 0x1322068c799008a 0x38c58040f3808a 0x34402280f3141e 0x48602284cc81a3)) (q (w 0x11a0aac6bd175d 0x5543c98cab05f6 0x101c3bc8429067e 0x17fc576848b094a) (w 0x27341d880450f32 0xc090878f0f0e 0x11c57f84c8808f 0x11e02280d10f1e))) (q (q (w 0x17842ff81550f25 0xfbc3cc8429067e 0xec44e6804714c6 0x1e1c3c780d10242) (w 0x134c4584047808a 0x4862f2879281a3 0x1e5400185a91556 0x1324245804701c6)) (q (w 0x32da0efc0450f32 0x11407186c9059e 0x77e02284c903be 0x79602280e30991) (w 0x8f61cb8af107b5 0x180417d81531a75 0x3cc11e85050ef2 0x1e1c3c781e50006)))))) (q (q (q (q (q (w 0x77c3c180530f02 0x11426680470f2a 0x11e30086fc808b 0x32ac69d847f1285) (w 0xb7a079c5a904b6 0xea20efcb551982 0x108c21d84b917a2 0x1b3c35f83471066)) (q (w 0x2ecc3be41e5919a 0x12ea12bc8cf1a12 0xa130c48f0766 0x2a740e642678bc2) (w 0x172c25c84b5088a 0x1cc437185a913c2 0x73630188af0e82 0x9e62f08bf50f25))) (q (q (w 0xc12d80c51a75 0x1e0c029878104f2 0x6440a5816501ee 0x180c3be8091031e) (w 0x316467878b0926 0xdfc69d82670f25 0x1e0453c8a5705ea 0x44a13cc15300a6)) (q (w 0x233415386bf0866 0x38413c8795077e 0x1e0c0c8818d0106 0x124c0628b41023e) (w 0x3163c586030ef2 0x265a089c6030f15 0x40440b427980a6 0x245ca427d8f2a)))) (q (q (q (w 0xa662c386c88503 0x21ac23882d30ba2 0x21ac23884c90c06 0x40403042c38c06) (w 0x54c17d85391266 0x34dc54d87b317be 0x32fc3c98887038e 0x161c12d84e10586)) (q (w 0x14c40a82190ba2 0x180c4358879108e 0x17fc6a942c3911e 0xcce10c882b0586) (w 0x224c65c8c2b179d 0xcce30083330bfe 0x7cc1a8c6031045 0xd404e438f8666))) (q (q (w 0x14c0c6818f16c2 0x11dc06c812a8723 0xe960298391187e 0x214a1e2c3e51359) (w 0x6ec5a343d18bfe 0x2674566804087ab 0x2e2c2ff8685024a 0xc4c14182f31042)) (q (w 0x9345a382af00aa 0x2734576839d0b02 0x178c1e883d5134a 0x117c22d845504d6) (w 0x27f2020c1e708ba 0xc0c589847906ea 0x9ac5a384c30816 0x14541f282e480ab))))) (q (q (q (q (w 0x32dc63d84d313fa 0x14c2e88ad31496 0x10cc199856111c6 0x11c4261805300c2) (w 0x154372804100aa 0x2ffc44640558082 0x2abc2ff881b0d96 0x5b41d883d70af6)) (q (w 0xc4c11b84cb059e 0x8640298303136a 0xfb6490868885cb 0x71c26983ef8542) (w 0x2b4c65f810118f6 0x14c2e88c93196e 0x2d1c47184710432 0x15417283330566))) (q (q (w 0xffe029804100c2 0x58465f85d518f5 0x2b3c5698c93196e 0x10cc10c847111c6) (w 0x104030805505ca 0xffc18b823700a6 0x18402a82e5168e 0xa020c0530082)) (q (w 0xec42f1808b078a 0x29e4266848b173e 0x1565a382af05ca 0x134c0e3810107dd) (w 0xb4c5698c7b196e 0xb9602982b3059e 0x22c3648a3f17fd 0xc0c590816118f6)))) (q (q (q (w 0xc5c1898acf046e 0x17442c3805305ca 0x17442c384e1197e 0xccc10c805300aa) (w 0x38c06b40558082 0xf1630889c7141e 0x26d42bd8aaf0c31 0x27342038053168e)) (q (w 0x23d41e283d107aa 0x15403084cd0992 0x156020821900a6 0x9ac1f7c16d0d91) (w 0x101e300877287ff 0x102e0298601102d 0x1542f183ff0991 0xac37f40418082))) (q (q (w 0x21c02181c9069a 0x97456781f50ec6 0xa8c15982b50572 0x209408083ed0542) (w 0xae0e381f3103a 0x133c04583b117fd 0x2b3c11b86c90ec6 0x1e0c23982d308e2)) (q (w 0x2ef42e885870056 0xf12015c1f31052 0x18422e8aed11ea 0x138465f87ed0056) (w 0x180441685d10b0e 0x331440f8827177a 0x7cc10c80530082 0x180c3e8402b8666)))))))) (q (q (q (q (q (q (q (w 0xe3c4a086e50083 0x1804425402b8056 0x21e301886880ab 0x1e620e4c60310c9) (w 0x180c3b442b58bfe 0xcce18180408573 0xd3602986031019 0x2d1c65f868718f5)) (q (w 0xacc1418ad31926 0x944015821900a6 0x17fc40d4283846e 0xa0e1418312871f) (w 0xc4a1f6c0530831 0xa0e18a828302da 0x2c8c5f4847106d1 0xa0c14288e286d3))) (q (q (w 0xb9c06d818c87ff 0x17442c3827104e6 0xffc141828500a6 0xa0c1428b4681b7) (w 0x14c1c740db81b6 0xa1406d804084e3 0x1e7c2ed40db8506 0x2a845aa42838b32)) (q (w 0x1a5c485861b1192 0x71c12d82df0d32 0x89453a82a0850b 0x1a6434b890b0c36) (w 0x20c4b882a0844b 0x52c0c6818f01ee 0xc5c159822505c6 0xbd41998351038e)))) (q (q (q (w 0x37a112c02b069a 0x1694299828314b2 0xa4c18487f51a52 0xc112830d0082) (w 0x250406d802b050a 0x13d437782f5069a 0x26a206fc33306a2 0xa4c69485a5123e)) (q (w 0xb4c14280410006 0x1bbc199835101be 0x250406d802b09ea 0x10206fc2f5069a) (w 0x37c043852d0fea 0x34fc4a040df9282 0x1eaa06fc04101be 0x11cc5d342258c06))) (q (q (w 0xb9e02982d48507 0x2c64199c3f10f41 0xb9c2e882c3050a 0x37c2b2802b00a6) (w 0x179a142c28b05ea 0x2ef42e882e78b0e 0xc5c14180df050a 0x1841ee89f0850b)) (q (w 0x17a407b81010b1e 0x25e430d85450542 0x14c33886730e0e 0x32dc26981c71986) (w 0xb4c6158b2102c2 0xacc18180530ba2 0xac06f8285062e 0x2232142c285055e))))) (q (q (q (q (w 0x324c65f438f8bfe 0x14c18182af18f6 0x32fc4da8c7a87ff 0x14c2e8858709c2) (w 0x2e9c10c80df050a 0xb942308060850b 0x32e42e889f5062e 0x37c1eb8053168e)) (q (w 0xa1618a8285136a 0x1ec20a3c14700c1 0x20a4189830907e2 0xac63d82cf110e) (w 0x17442c384e1197e 0xb9610c805301be 0x32fc63d82cf179e 0x37c2e8858709c2))) (q (q (w 0x201220cc21900a6 0xc4c18183090666 0x71c40a8ad3059e 0xcce029802b0832) (w 0x30ac1618bcf1055 0x1d3c2e842c39972 0x87e10f86710e0e 0xb3c17283ff0625)) (q (w 0xccc161821f18f6 0x17442c384e1197e 0x8dc2b2821900a6 0x87e015828501be) (w 0xcfc10280091679 0xdfc0a583af05e6 0x224a161c05314da 0x1afc16142e58bfe)))) (q (q (q (w 0x8843388677126e 0x15ec265848b0116 0xb945cf8053155e 0x37c015824d046e) (w 0xa1415785e309c2 0x36e10f80db0432 0x23242698ac70ce1 0x178c00180db071e)) (q (w 0x9c414282370056 0xa06dc21f05ca 0xebc2698347028e 0x22c029837f161e) (w 0x19c433b87070d7e 0x37c11b838f1192 0xf5413883d10056 0xb94142824d173e))) (q (q (w 0x2efc5364147843e 0xb0e1e8848b1562 0x24dc1618a3d0d89 0x8dc04582210ce2) (w 0x9345cf83d50056 0x36c5de82e5050a 0x37c0a38a61043e 0x37e0b3818e81b7)) (q (w 0xdfc0a3c601111d 0xa162b482aa843f 0xb0e029860104f9 0x176c22e8c3f13fd) (w 0x34bc14983031a16 0x14c0b688e30626 0x86412742e5831e 0x36c04f88d68667)))))) (q (q (q (q (q (w 0x46a1ffc0db02da 0x6ec471411b93a6 0x36c2ec826a8833 0xa142688bf2884f) (w 0x88447b8b950ce2 0xb940418adb012a 0x11b410f842714a6 0x180c015805308ba)) (q (w 0x8dc4c4826b028e 0xa4c1ff8407062e 0x36c471816d0626 0x238c18982930bb6) (w 0xae06d826b02da 0x20b206dc9d701bd 0xf9415240df8c02 0x268a0a3c101068e))) (q (q (w 0xa16192832b08ba 0x71c142814700c1 0x207c001884304b6 0x1e1c2f285e1167a) (w 0xc9c00783211012 0xa16015821900a6 0x178400181c7028d 0x51e02980610056)) (q (w 0x1ec4072873f0909 0x16e469b8ab10916 0x96c0a38875129a 0x18401585e10006) (w 0x4cc097414780a6 0x54c2c582fb1276 0xd1c2458a9b0f42 0x51c40888131a6e)))) (q (q (q (w 0x18401585e10006 0xf5c56f412f80a6 0x1bec60c83a50a2a 0xd1c54d84230d9a) (w 0x20a469b810107ca 0x8640978827100a 0x178400185e5050a 0x4be02980610056)) (q (w 0x23645858aff1a6d 0x178410c80530a5a 0xa1409781478056 0x23d450784c8825f) (w 0xa140a3812f08ba 0x51e1f784c8825f 0x54c0d642a588ba 0x188424f82f505c2))) (q (q (w 0xacc3688ab70626 0x96c20c81e11166 0xb0c0a384330816 0x4bc06f82a500c2) (w 0x14c2f285e10006 0x4be142802b0432 0x14c20a3c3c30555 0x1e0c3bc815305f6)) (q (w 0x34dc2f2848b1536 0x1843c783e50f02 0xac2e88053008a 0x4bc4a2812f050a) (w 0x306411b89fa825f 0x23c437d822316da 0x71c36886cd1232 0x2ef412d826683c3))))) (q (q (q (q (w 0xa8415983130606 0x4bc138802b0546 0x256423b42858c36 0x4040c880610bc2) (w 0x14c339828501ee 0x9ac126802b0432 0x4bc13882b5136a 0x8dc1268b9f16b2)) (q (w 0xa16097826b136a 0x29da152c24d1a1d 0x15dc04642ab849a 0x14c57942c38aea) (w 0xf4410c82c30a96 0x9c40e3838f0056 0x1a6a161c12f050a 0x2efc3ea82fb0c92))) (q (q (w 0x132c44d848b0f72 0xf4412d89b50af6 0x214415a82710376 0x17945de812f1106) (w 0x7140e081a50a5e 0x71c1c785e10006 0xac1528b9f04e2 0x33c17042b5825e)) (q (w 0x7c42f681b70c2a 0x8842ca859103d2 0x1ae448c862112f2 0x96c2688ae50d82) (w 0x2bcc1388003177a 0x6940df827700a6 0x220c42881c50382 0x9c40e3838f0bc2)))) (q (q (q (w 0xec42bf82370432 0xa1415a857d0d96 0x4bc01582c3054a 0x9ac01585e50bfe) (w 0x33e0978b47025e 0x4be1e8826b1a96 0xa161578b13168d 0x18422f8a210d61)) (q (w 0x1b7424283dd07ca 0x1784001898b0d36 0x2c5417a8291177e 0xa9413880531626) (w 0xac1358285177a 0x33c166812f0916 0x15e45d3412f968e 0x4bc2af83d51732))) (q (q (w 0x33c01583d107aa 0x5e40a2412f84d6 0xdcc028800b005e 0x1324266894b016e) (w 0xb4c238872b08e6 0x20e2017c0cf025e 0xb3c02040cf8c06 0x104017871d025f)) (q (w 0x4bc2ec4179805e 0x9a138c02f02f2 0x34bc112896102a6 0x1b740e4834b0686) (w 0x71c12d82a30d16 0x13fc450802f069a 0x96c15186890df6 0x21c0e385e506a2))))))) (q (q (q (q (q (q (w 0x10428a834d18da 0x5e4017812f04e2 0x9e01582670056 0x28b415c808b03c1) (w 0x14c03083e5159e 0xc2198087069a 0x5e40978c6d0bc2 0xb820f0c02f0056)) (q (w 0x230417a81e712fe 0xa1601585810622 0x13fc45083e31149 0x24dc37c87fd090e) (w 0x8dc11186710ce6 0x33c0e48a85050a 0xbc1a6825b038e 0x25842f2835102a6))) (q (q (w 0x3f407c8d2f044a 0x137c0f0891f0226 0xcdc2af85e10006 0x31b4043834d0056) (w 0x13bc28a8179025e 0x3dc138802f0082 0x404089402b804e 0xac22b846b00c2)) (q (w 0x33c1a68053004e 0x176c13884ef005e 0x26240bc802f025e 0x9e0178941005e) (w 0x10cc22e88b300c1 0x7dc1c185488057 0x9ac1248ba6805f 0x1ac2020c0270042)))) (q (q (q (w 0x11c439582911706 0x924123898911c6 0x9c01082d30506 0x176c02040878082) (w 0x51a067c3130526 0x92412384070c06 0x2e1a089c0270042 0x262c001412f8936)) (q (w 0x1b445f684db0c42 0x132c20f89631182 0x102c02a848b08fa 0x18423384330832) (w 0x14c020898908ba 0x1adc133405586f2 0x54c097821f00aa 0x117403081010866))) (q (q (w 0x102c02980411312 0x2c5c0d680830226 0xc4c18180df05ea 0x924471816d019e) (w 0x8d202ac0270042 0x1540c889ff0076 0x238c0b680cf08ba 0x14c1248989128a)) (q (w 0x21c02080270042 0x1560b683168077 0x30ec02040878076 0x21c01d80cf989e) (w 0x32ea01dc0270042 0x5b420c80411ab2 0x106400f40878076 0x7e02080870076))))) (q (q (q (q (w 0x9c0108249019d 0x15200fc01f010f 0x2d8406d4055810e 0xc2418180878322) (w 0x7c4c4847100a6 0x32ec11383130082 0x117420c816d0076 0x924020801f1312)) (q (w 0x7e013802100aa 0x35742f281431971 0x7c11b82f50606 0x179467a8cb8804f) (w 0x351201dcd5d02c2 0x9c189803b059e 0x337a013c237048e 0x187c2c182a10886))) (q (q (w 0x1d4426f86dd0c36 0x14c55785e3119a 0x8416782b30376 0x3dc0a585e5003e) (w 0x2a5c0598191031e 0xc4c16789db17be 0x9c030824f0606 0x2b4a020c053025a)) (q (w 0x144c63d405580a6 0x6fc0e3812b007a 0x186c1f682a102c6 0x17943a884e1040a) (w 0xc3415980210bc6 0x7c0298b6101ee 0x1b845ad8886807b 0x8840e081c503ea)))) (q (q (q (w 0x9743f882a110ae 0x186c391890b04aa 0x2dc400184e10d9e 0x281c46687510ea6) (w 0x58c04185e30bca 0x4040c6819102ca 0x18411b8055007a 0x10415980270042)) (q (w 0x7c029812d02d2 0x271419c8016807b 0x2542658a470256 0xe440c6818f0166) (w 0x7c419405580a6 0x37e1e1854c819f 0x10418982ed00a9 0x5a401e812d004e))) (q (q (w 0x7c5378892804f 0x270c2f78662807b 0xdfc3a987090a86 0xd8c0aa4041803e) (w 0x19ac334834b0cc2 0x1be41bf87ff03f2 0xa2202ac01f0ea2 0xf424588710762)) (q (w 0x17c02d8a6d1402 0xf941f1886300aa 0x15542ab804107d6 0x3442a188970aa2) (w 0x1d4c3ff86dd0e12 0x224c269837f119a 0x22342f180030bca 0x86416b888310a2)))))) (q (q (q (q (q (w 0xd6c29e4055803e 0x402d803d075e 0xdfc29d888310a2 0x20c12587768003) (w 0xd140aa83af077a 0x7e433586690cc2 0x22c42aa88970002 0x1afc10c888310a2)) (q (w 0xdfc2a1820f119a 0x7c3a98709161e 0x32741838c7e8003 0x16e00f82f50bf2) (w 0x17e2a9892d112d 0x32740c180651619 0x1ad402f8a130916 0xbcc63f8269050e))) (q (q (w 0x255c000858900b6 0x161c16b853b09c2 0xf8c1f588af0e82 0x15427a83e510c6) (w 0x26c3424001803e 0xec41e18a9e80b7 0x7c449803d0592 0x1794041822703ce)) (q (w 0x327202fc0970eee 0x225c4388af51136 0x270c1d883c30782 0x178c0018001007a) (w 0x2214041805f00aa 0x179402d889310a6 0x600f80970eee 0x1df201ec0e31a71)))) (q (q (q (w 0x91c23940558336 0x17e04186ba80b7 0x231a089c01f1199 0xe6c667412f803e) (w 0x50e146828b030a 0x223a0a3c5bf0625 0x7c6c0416d98ee 0x12642ac8a1282f3)) (q (w 0x2aa41d54183803e 0x13743088b22835b 0xa0e4c41708ba 0x136c00141e18b4a) (w 0x83e2c384e083f3 0xfda10fc58704e5 0x7c25e42258b0e 0x92e00f85ce844f))) (q (q (w 0x172a134c01f0b91 0x7c2b8426b803e 0x9ce00f856c84e3 0x15ba141c01f0bf5) (w 0x7c2fb4285803e 0xa2600f84be850f 0x17e2145c01f0975 0x16dc00142a5803e)) (q (w 0xad600f8572855f 0x278a15cc58709bd 0x7c50342c3803e 0xb9600f8a1c85c3) (w 0x22ba176c7350005 0x7c45a4307803e 0xc4600f85fc861b 0x28321a1c01f0ea1))))) (q (q (q (q (w 0x7c3a94345803e 0xd4600f89c2869b 0x14621adc01f06b9 0x161c578435d8b0e) (w 0xde600f837c86c7 0x2c221bec01f1171 0x161c5c5438f8b0e 0xf4600f8a56874b)) (q (w 0x22f21eac01f14dd 0x7c33143e3803e 0xfbe00f8b6e87db 0x29121fbc5871785) (w 0x161c64743ff803e 0x102e2c38c9a880f 0x284a20cc5871921 0x7c34a4427803e))) (q (q (w 0x113600f87188877 0x263a22bc01f0a7d 0x7c5a9446b803e 0x11d600f8b7088db) (w 0x353223cc01f0be9 0x7c3a2447d803e 0x123600f84c088ff 0x364a247c01f1a85)) (q (w 0x7c69d44a7803e 0x162c38004895b 0x363a25dc58718e1 0x7c4b444bd803e) (w 0x130600f8a54897f 0xa153c01f054d 0x161c4ac44b38966 0x38e07180028987)))) (q (q (q (w 0x2792254c01f0951 0x1eec00144c5803e 0x83600f820c899f 0xa26dc01f0cb9) (w 0x7c4d044df9a52 0x13fe48b800289c3 0xb2228cc01f0ffd 0x7c39e42c9803e)) (q (w 0x14be00f88ba8a53 0x1ef2298c01f1a0d 0x60400145338b0e 0x14f600f89428303) (w 0x1a020e7c01f039d 0x7c069453f8b0e 0x150e00f8ad681a7 0x1c5a2a4c01f1595))) (q (q (w 0x161c06b454b803e 0x7ae00f81ea81af 0x23e22a6c01f0b79 0x7c2834551803e) (w 0x155600f85668a0f 0x15021c4c01f0711 0x161c42b4541803e 0x13600f804c8ab3)) (q (w 0xa2adc01f1271 0x7c1f9445988b2 0x53600f814c87e7 0x1c7a13ac01f04e9) (w 0x161c508455f803e 0x55600f81548ac3 0x8f22b3c01f0b89 0x7c079423d8b0e))))))))) (q (q (q (q (q (q (q (q (w 0x79600f81e481e7 0xa00fc01f04c1 0x92408e4003807a 0x5a41ad8180807b) (w 0x247449b88fb1046 0x141a08ec7ab068a 0xfc5e0418192c2 0x70e092800b0386)) (q (w 0x70a112c4050449 0x1afc5d841c38136 0x1b8435681130786 0x20c04c8b410036) (w 0x17940e1818f1a02 0xc1c3a0426183b2 0x126c66e8112880b 0x1b84284814b0ad3))) (q (q (w 0x58c0e181650bca 0x24dc1a241c384c2 0x17942b486e084c3 0x15be5dc89128adb) (w 0x126c17d845705c5 0x8043f942e382a6 0x4ba100c0090132 0x96c1704457877e)) (q (w 0x106c21882a88ae3 0x106e07b83dd067e 0x20ac4148c3d1009 0x15d64678d168ae7) (w 0x15de4118ba50585 0x244a069c25b01a5 0x15e65d98d09119e 0x32aa2bfc1970585)))) (q (q (q (w 0x160640d89e112be 0x20322c1c1530419 0x119422e87810afe 0x16043d084330916) (w 0xb0a232c4330916 0x1e842bfc4a10866 0x233c58888ea8b0f 0x65c0cc87810ec2)) (q (w 0x20522c3c7a10b0e 0x20c1d885e507aa 0xf56588818f0996 0x162609284c30321) (w 0x11942c3880d07aa 0x128c15f8a9c87ab 0x3744f0828704d2 0x201c3df82fb1942))) (q (q (w 0x1cc440d87a10866 0x205c40283070e82 0x117c022845515d2 0x204423283d508ba) (w 0x124c16142bf9012 0x20340cb857e87ab 0x205a232c7a1057e 0x1d843e083bf159e)) (q (w 0x124c113828b0332 0x11943c083070dc6 0x1e8421982bf101a 0x1b3c21988b2857f) (w 0x119615f80610226 0x126c251ca4d0419 0x1843d0846501ee 0x125419442bf857e))))) (q (q (q (q (w 0x41c1f9863d0906 0x242438980290192 0x1efc40783e51166 0x117c030812d100e) (w 0x1b7436789f9070e 0x28a41a187230226 0x1cc465082690a42 0x57c40b8433060e)) (q (w 0x206c4088809057e 0xe6c53540c988e2 0x2b403f4107867a 0x1fe0be818b00ca) (w 0x1fc0a58aa70435 0x107c01480f701f6 0xf9436786dd083a 0x115420780610226))) (q (q (w 0x1efc407833707f2 0x132c06487810866 0x24441a14029857e 0x184056c8b300ff) (w 0x204a0bec0f7024a 0x1841bc812f0eaa 0xe401082410986 0xec40c8809b006e)) (q (w 0x2ba440b846f0ec2 0x273c0be84cb0052 0x10cc15f88111012 0x27642658029020e) (w 0x32415f88091022 0x228c54685808053 0x202440880290916 0x9a2014c2bf0866)))) (q (q (q (w 0x2c6418a40378aaa 0x228c1b3842e8193 0x5f608a88111012 0x99c40a849b06d5) (w 0x205c18387110e82 0x132c57480290762 0xcdc404881113a6 0xd6c133418b8f42)) (q (w 0x266440288150653 0xc4c40b82f51642 0x1b7431087c1159e 0xc1c08983110e82) (w 0x1d840cb87810942 0x1e840c5880d0332 0x103e3e083168317 0x107640a820d04cd))) (q (q (w 0x261a232c6e30515 0x1b7431081530652 0x44c18888050e82 0x1fac1898b21060e) (w 0x103c12682470f82 0x34e43d0880d0942 0xa0a194c8091022 0x12fc2d98741153a)) (q (w 0xbd424d830d060e 0x1efc18b83150566 0x87440b83f9100e 0x1324237881b0866) (w 0x203440488111516 0x1e841948781032e 0x2b4c13b8d888943 0xec440d84a1046e)))))) (q (q (q (q (q (w 0x132c54583f9102e 0x65c406846f043a 0x201c3df83290f02 0xca63d088091022) (w 0x1e0440689f90991 0xca43b081950332 0x62c3d088091022 0x522194c4ab0317)) (q (w 0x104c20780b70f82 0x239c5cc89f9067a 0x30205bc8111012 0x3622060c317027e) (w 0xbd415285b10ece 0x2b4c40b82771626 0x1d040608237049a 0x274c23883071036))) (q (q (w 0x194c05b8397073e 0x1efc407812d0342 0x12c40c5848b100e 0x261a05bc09f0652) (w 0x1fac402815304ce 0x122c1268247004e 0x274c01480e30f02 0x1e8419480b70316)) (q (w 0xa407189d506d2 0x204419b839f13a6 0x2dc194818b1012 0x3064da8ad2804f) (w 0xfe452383b11b11 0x62c40387bf095e 0x205c11b80270652 0x3045698277049a)))) (q (q (q (w 0x2cc043413f9036 0x4fc62381c90dca 0x2dc01380c115a6 0x9e19488091022) (w 0xdcc02880b114e5 0x11c416984cd1296 0x122c2b4841c80a3 0x1e040a588e900c2)) (q (w 0x63c0138761032a 0x1082043c7a10316 0x11dc07b841f017e 0x203c00480570132) (w 0x29b459240578f7e 0x305c0c6814b0916 0x44c36786dd00ae 0x10cc014845f00c2))) (q (q (w 0x20445cc84cd070e 0x1d840ca87811012 0x1e840c58329004e 0x1f044a54057810e) (w 0x15c45180870162 0x6543c088111012 0x1e840c580270ec2 0x24404a8912804f)) (q (w 0x21e58c831280af 0x9a058c7c1004e 0x17440240b78192 0x3061ae89e6817f) (w 0x2782064c3090629 0x13345588363180e 0x2c440488110992 0xc4c167881b0566))))) (q (q (q (q (w 0xa456980270612 0x203422789e0827f 0xacc167881b027e 0x1e0401383090626) (w 0x365209fcad30162 0x2b4c6978579183a 0x1d841268817004e 0x2dc05887810336)) (q (w 0x7b440a40b7901a 0x246401182670c5a 0x12fc18886590a46 0x301c326864f1236) (w 0x15e40cf87eb102e 0x203c04f8247049a 0x9dc05881690f7e 0x206c11b84b1027e))) (q (q (w 0x2b4c58b82b31a5e 0x34aa011c0b7004e 0x244c586819104ce 0x4fc4048c651722) (w 0x27f20c5cad3004e 0x30c447a837504ce 0x2ac4252818b04f2 0x2ed401180ef199e)) (q (w 0xc246978b17051a 0x2c401388091022 0x32405b813f15a6 0x2ad2011cad3004e) (w 0xc1c40d88130a2e 0xcfc2688a36804f 0x2054058c1551162 0x3384384802704ce)))) (q (q (q (w 0xf5c40b80291022 0x345460383b106de 0x20246898505093e 0x2b4424340b79022) (w 0x3dc07f89ed075e 0xd1c06783df07ce 0x1e043df880f055a 0x44c36e86cf0d7e)) (q (w 0x77440b40c99026 0x18460380c907b2 0x2a5c1ac8267102a 0xa405b84cb0916) (w 0x3454282849f1a26 0xa405f88111012 0x2de40888091a26 0x182c12f81570875))) (q (q (w 0x10c07586350cf6 0xc3409d81370b66 0x18fc01188070f7e 0xacc0434043860e) (w 0x4da021c1690086 0x6dc159863901d6 0xbd417b82f90626 0x107c1ef83e70086)) (q (w 0x1efc40780ad13d6 0xc1c31f81690046 0x99a021c1130d9e 0x2f3403040878052) (w 0x226c40b8c8b14c2 0xebc1d883c30996 0xdfc08986bf19aa 0x20244088087102a))))))) (q (q (q (q (q (q (w 0x273a05fc0b70ec2 0x318c58680871a56 0x22c3f58191031e 0x2dc3b080bf0106) (w 0x1846038042810f 0x63c07b89cf024a 0x20c58688050322 0x1e0440d80b70ec2)) (q (w 0x107c07d83f28087 0x73c0138bd105da 0x203c0308c070692 0x1b3c3c088070f7e) (w 0x44c35f83ad0756 0x9c1b180e2804f 0x1d8408986bf19aa 0xd641b383b1016e))) (q (q (w 0x12944e6881706e2 0x204440484c91562 0x204a013c043099a 0x10e66a81cf05da) (w 0x2e0c63289071225 0x2fe041808b0fd6 0x83438980cd07e5 0x73c021834907ca)) (q (w 0x18405f83ab075a 0x9c35f872302fa 0xdc440b81130686 0xec41b389cd06b2) (w 0x13342458ab1094a 0x201c3df880f0992 0x2dc3b088091022 0x99c66a40279036)))) (q (q (q (w 0x9e04380268087 0x3dc20f8a7f0841 0x10c04180850322 0x203c08986bf0d9e) (w 0x1844e7801d0f7e 0x228c1c3839b14d6 0x11c422e89a708ce 0xec405b87610866)) (q (w 0x20444048027151a 0x150c0bb87408087 0x122c1d88267102a 0x175c2d38a9b102e) (w 0x2a342648ab106e2 0x9c02188111012 0x10c01480c08087 0x20244088027151a))) (q (q (w 0x10e37d834c804f 0x21a2042c08b08e9 0xec40aa408790aa 0x2fe1f2853c816f) (w 0x30641887af0aed 0x522064c1530f71 0x75a027c049009e 0x28c46940cd80a6)) (q (w 0x3ee0da882281d7 0x10a207fc1350159 0x2ee05d836d06ee 0x2cfc0c8827f11fd) (w 0x1e3c0cd876c826b 0x47c597413790ce 0x40407f82e08277 0x5840cc8d8a81ff))))) (q (q (q (q (w 0x1e8c0cc8762827f 0x5de22f8a348293 0x89c502844708f1 0x5f637187410512) (w 0x203421980230e1d 0x100c1f640298052 0xf041be418b87c2 0xcd427786368343)) (q (w 0x367428a8456836b 0xc4c11b824d0fea 0x72a0e4c2cf136a 0x7763d1882d0292) (w 0x2b212fc2bd13c1 0xa5c29e42898202 0xf9405685a913c2 0xd0a176c7810f32))) (q (q (w 0x96c0ef430d8e46 0xca664981b483bf 0x21c20dac4ed0369 0xdfc37043598922) (w 0x9840a581630436 0x3c0e981fc84c3 0x1841e4820f04c2 0x17940c7819100a6)) (q (w 0xc0c1948b7e83a7 0x7f411b803a83fb 0x74c0ec80970606 0x7f62f2820e8077) (w 0x7f45ca82290629 0x840e9803b0136 0xc4c14989048077 0x8a624d86c283a7)))) (q (q (q (w 0x12b410685f10a79 0x27d2130c25b07ca 0x10144cc43298492 0xdb61838ab486d3) (w 0x6ec0f0805d04dd 0x82137c4f309da 0x58411b8cf310aa 0x204414583cb062a)) (q (w 0x246418386e3104e 0x12441b482f50622 0x6ec133887900a6 0x22140848a3a86df) (w 0x1c441b78433138e 0xda417a8553060e 0x42613388790922 0x33cc3b683cb0b41))) (q (q (w 0xbd4084887515e6 0x124427784ed06d2 0x14c1338879060e 0x2bcc42a8c7a8213) (w 0x313c11b82490042 0xc4448c810910fa 0x209c40884ef09da 0x99c43c81bb00a6)) (q (w 0x127454e82b48213 0x2a4143820b0796 0x2a9417a876d1956 0x16a415d82b70626) (w 0x1f4c27182b3169e 0x1c44408825b1076 0x42441383070e82 0x86402983110c42)))))) (q (q (q (q (q (w 0x82e4c989c68153 0x101c69e436f8922 0x143463d836f110a 0x13b40548b55037e) (w 0xc1c398881109de 0xc443468109104e 0x1c4a054c1bb00a6 0xacc5a789510836)) (q (w 0x31ec0e38b550546 0x13b4054802115e6 0x2044084825b09de 0x1be4188868d104e) (w 0x6ec02983430e46 0x11d453a82a28153 0x845798c7b038e 0x21f46278a1f046e))) (q (q (w 0x96c188868d0152 0x13bc27688270212 0x2a60dd80531022 0x574493855b1711) (w 0x4fc09b81c7060a 0x8457986d918f6 0x313c50f83b1049a 0x13c427784ed0afa)) (q (w 0x2a425880531022 0x82c20c41098376 0x1244084887d1556 0x2a402e85e510f2) (w 0xbd40ef40a98376 0x40432d41098566 0xacc16a82a10ebe 0x2a443388110376)))) (q (q (q (w 0x11d209bc78f00a6 0x145c4a8812f074e 0x1be40e38b4f04c6 0x14c01088110686) (w 0xcfc511885883bf 0x3dc28b89511832 0xacc09b82a111e6 0xd0c34686f903be)) (q (w 0x8440881c70622 0x4de02980a910ce 0xf5c11b80850ed9 0x13c4277857d189e) (w 0x2a443380531022 0x216010813710fa 0x13bc0428af310e9 0xc52042c05309da))) (q (q (w 0x117c16a4137860a 0xec40b084cd154a 0xcfc47883ad165a 0x287c285834d10fa) (w 0x14c27784ed0376 0x2a4433875f010a 0x204182820683bf 0x2141238cf3045a)) (q (w 0x24d42198ab48103 0xf6c1e18b2d099a 0xe401980810eda 0xcfc1ab8009007e) (w 0x159429d8339066a 0x219c3af88850a2e 0x6ec0ef8c7b0152 0x1334219836c8067))))) (q (q (q (q (w 0xcd43b683db0786 0x219c3af88850672 0x8c201fc5650152 0x4f4487809300d2) (w 0xb54511810f0232 0xcc01f8aa5048e 0xcec19c83350a2e 0x22140428053107e)) (q (w 0x31ec05488670ebe 0x212019c1bb03be 0xcc43e403f943e 0x117c4d14033807e) (w 0xbd41ee89cb03be 0x96c20c80f30a7a 0x21e42f2882704ce 0x204419a81bb0066))) (q (q (w 0x219c3af888500a6 0x20c47440338152 0x12b413740698066 0x275c413814b084a) (w 0x13340e1818f0322 0x272c55282f507b6 0xcd40dd806905aa 0x21402988110672)) (q (w 0x2a4433803f0ebe 0x6d4019c0330106 0x108407b8c6680d3 0x19940b084cd0866) (w 0x2444042803f10fa 0x2db41d883470686 0x6ec32d806918f6 0x2a4433834d11e2)))) (q (q (q (w 0x334c11940818066 0x14c123826700ba 0x2040418069010a 0x132c16c826e8127) (w 0x24c1ed818f13ae 0x219c0298339066a 0x20c01f80330152 0x10cc06740938102)) (q (w 0xf6c0c884cd01ee 0x2a44338339066a 0x1a463d80330cb6 0x204041803f0376) (w 0x319c07b8a02807f 0xcc1a189110cb6 0x24c0dd806918f6 0x44a019c085007e))) (q (q (w 0x2e140b5403f8e86 0x2af2034c033060a 0xcc28240818066 0x24e0198b7e810b) (w 0xa24011870f1019 0x50c12240a985da 0xcc19e410f851a 0x50e01989a48233)) (q (w 0x27320b5c033146d 0xcc00b41b58066 0x4e0198012802f 0x2bb2006c0330019) (w 0xcc57441bb8066 0x82e01987c883bf 0x2eea116c03317d1 0xcc63c42338066)))))))) (q (q (q (q (q (w 0x98e0198d38848b 0x3452137c0331519 0xcc65d428d8066 0xbb60198c8a85b3) (w 0x30e219ac0331561 0xcc0af43398066 0xcee0198c2e82bf 0x12219ec033192d)) (q (w 0xcc24f40498066 0x35e01980d686af 0xc021b6c0331379 0xcc44d43018066) (w 0xdc60198a8a86df 0x352a1b9c0331a6d 0xcc00143758066 0xdde01985608007))) (q (q (w 0x2a6a1bec033188d 0xcc5cc43878066 0x41e0198106872f 0x13a058c0330161) (w 0xcd40ef40338066 0x13e19683370662 0x7cc18889191655 0x92412680210ed2)) (q (w 0x77e411886b046e 0x1532065c1010195 0x1f42198c2f50296 0x7520efc1df136a) (w 0x20c04b81d586fe 0xcde43581130d7e 0x1da21cfc0bd19a1 0xe7c11b824719ea)))) (q (q (q (w 0xe7e43581df10da 0x6060a5815d0301 0x77c1cf833710d9 0x1afc0ea41818302) (w 0x25c0ec811310da 0x6040c7886b0106 0x8dc17a85668303 0x75615983170626)) (q (w 0x2f441d181050841 0x12dc1dc84c5090e 0xcde08986dd0d9e 0x2b620d6c1ad0759) (w 0x207402e831d063e 0xd0c28c872303e6 0x1fba1cfc31f0636 0xca21cfc39f03b2))) (q (q (w 0x1741078cbf016e 0x214429d82950632 0x7cc28c40b7873e 0x207418f831b0042) (w 0x79c15882308653 0x92408985190d7e 0xc6c18c80b70652 0x2c5404940b7863e)) (q (w 0xce401e40938492 0xc7c497403d8492 0x99c4224231863a 0xc3411842b1816e) (w 0x2072158c2b10463 0x2114158830d8bca 0x8c413340b7816e 0x10c2804231861a))))) (q (q (q (q (w 0x21040ec87ef038e 0x10e18f8319016e 0x21141a6870913e5 0x212418f831b0462) (w 0x14c40340438086 0x169c57d40438086 0x2de29e82e1015a 0x102a0fec1fd00b9)) (q (w 0x8c62278549069e 0x8c611880530045 0x73415d826d006d 0x26dc02982f70046) (w 0x1dec3ca85a91956 0x1cc43a082310f06 0x1bda01bc043060e 0xaa40e6cbb3119e))) (q (q (w 0x14c011825b01fe 0x20c43cc819b0eee 0x184c0a14037806e 0x8c60e1802081ff) (w 0x122402c838d12e5 0x10dc4f6844d0906 0x16602183e50882 0xebc244862b0da5)) (q (w 0x9b602189ed08a6 0x6940d58cad0fb1 0xbde0218a648563 0xa6e1f1829b0845) (w 0x1e54436840d04e9 0xc3604e818e84eb 0xc6608986bf0359 0x117c1d8885f150a)))) (q (w 0x125c43684c90996 0x1f84061848b1196 0x5643da810b10f6 0x99c447431b924a) (w 0x160c08986dd14da 0x3840a5817710be 0x1ed4005850f105a 0xc7618d892502b2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116995523670302840),(1,8302003213752079622258),(2,8855473049823051710520),(3,56826155056903920744022155),(6,1474695),(9,1474699),(11,1474707),(13,657604719695413264),(15,193520556769357),(16,1425454),(17,12214255649),(18,100957333674372041076719688),(19,123707273224246),(20,119309226369078),(21,103372345069028727178813462),(23,1630361895557357579),(24,2031799),(25,972861642084851847),(27,5030631849145314822000643110830113),(29,1040449174217056302),(30,136905372786863),(31,47834259308566),(32,63229100048466),(33,67),(34,123709487775768),(35,508939196841566234),(36,12416393351),(38,15052993577440474562585),(39,132506252320925),(40,1121520017105690768),(41,183),(42,45944568216195854193926161),(43,819735406262214710),(44,471006293541859172148321352053680551116806),(45,136900942962833),(46,1532018),(47,12323479010008984838224),(48,14362787926),(49,129660024460957366941220875),(52,6899902025021552533650),(55,8707921675161204768911),(57,13624287371),(58,12483526705),(59,108203325485551235583762519),(63,343),(64,12684861579),(66,1013428126678753425),(67,6125857220424669676987534625079343),(68,4464621029226359218201),(70,1085491219214647472),(73,132502896484505),(83,8855446057364291846193),(84,74961665777190733494288471),(85,14362001441),(86,63227824889878),(87,1121528263040417945),(88,896343550698909022889052037200),(91,75259875414005870571700246),(93,532377693172994127999186092172),(94,96768768565387),(95,63779392643122),(96,74961665921324616019034144),(98,8265109704713872482328),(99,1116978477213294620),(100,1116978477548396571),(101,11437526309087280939033),(102,11678310534),(103,56630755123222),(104,1630366294610894951),(105,4243233054552609906714),(107,75264524642107217510154355),(109,102265051529354),(110,544998783004925981),(111,4169428079252425007121),(113,14832820338),(114,1035913683047768091),(115,1117015867252965465),(117,747748125482682656079890096145),(119,99516339609744),(121,544998780857442359),(125,8264979098125117898785),(127,8302025744398761345169),(131,544757698065646745701106008216),(132,6369444195499552513718124802433079),(134,118207567044691),(135,4888640140544253081959311604949136),(137,428),(139,118761685377159),(140,116561924391106),(141,1080987620124197008),(142,1080987068354756704),(144,102814538612760),(147,8634085135077652299823),(148,9150666047630171045977),(151,62129386946608),(154,67707778655975648854622241),(155,12550799517),(156,68010047157495888950247560),(157,1008924524165546080),(159,810733704498126881),(161,1013429227600052418),(163,136355885252792),(164,6862891436133170233377),(166,247607957310063220878708228110),(170,7181303878),(175,1085491218274820249),(176,12080775184),(181,9150666051479267770566),(182,9150666053128802877545),(184,1080992568462540842),(186,1040455772025577647),(187,123709488251033),(188,66528171802711),(190,68457594804910706101388946545788059673),(192,128657894269024),(193,7785553997),(196,9150593984536695742522),(197,517967839459205205),(208,53332219789329),(209,80273610948643),(214,826974172598236204538890698766),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,1085491219483205826),(219,14905419600110310195234),(220,873797843311214726),(221,1085491220020125890),(222,1597620),(225,14429937839),(228,75262310695010463468232737),(229,62128916791325),(230,1117010915625148536),(231,508963388580306958),(232,282280555386464868729455443995),(233,134702658158748),(234,14021182887210169237561),(235,100067236438150),(236,1974447),(237,126456052375686),(238,8855274910682847125562),(239,1085496168090648672),(240,1099002567986659442),(242,255045874817338884519733936134),(245,435785119409180182841259147286),(250,2170465435547780508135207559380998),(252,129208120270962),(253,13357037046313148792874),(254,1859771),(256,1058472368484507787),(257,102266259726474),(258,128654538793098),(259,128655344099466),(260,1053944579064422538),(261,1474739),(262,63228093325338),(263,15705333875),(269,1558308698827866138),(270,132506252443793),(271,819754100241612915),(274,8855450581305018941555),(275,1585320401323098144),(276,1558308698827497498),(278,1013426478418247825),(280,14429937710),(281,16711622791),(285,12618117929805699014681),(286,8855432569109760573555),(287,16644440216),(290,12081029262),(293,1693419987324829752),(299,968360241749172248),(303,544998782736457753),(304,517961789863288858),(305,1013430875457790097),(306,7464226349788575595481029014847522),(307,1925234),(308,1693419988130267224),(309,1693419988130267192),(310,258938448241304237175183733156194077513816868351262726),(311,1121520016233611421),(312,1657386792527724592),(313,1657386792527921232),(314,8855446079355061403665),(316,9150666027836277719184),(317,14429659163),(318,8855256894083166822423),(319,7932780074412939157537),(320,1040455773099180171),(321,208914457788476),(322,1657386792527921200),(323,208914994790460),(324,517962341498150937),(325,1585320401323098192),(326,1013416579323601041),(327,1711434386572271645),(332,1121517817747144819),(333,6936868843000473018281953585455155),(335,17780452900010269817773376359702478854),(338,208914994659388),(339,8855139800491848597592),(340,1753174),(341,132506252230801),(342,103371643899063401802555474),(343,136905641074802),(344,196828017123363),(346,1657386792259289136),(348,15436898419),(351,977381185167450166),(352,9187559539076595622088),(353,53332488683552),(354,747783489994383623398969696294),(355,8855274888140710928435),(356,7248633898),(357,1080966171660525626),(360,9187577554574280925337),(364,1474731),(368,30790016974870),(369,14021083914120836112413),(370,544983387359035417),(371,15704998003),(373,1058442681200550027),(374,8302030247998388715677),(375,12322934004627232448526),(379,247614305093047990154204168202),(383,136905372786883),(384,136905372786868),(387,413),(390,783711007222612102),(392,432),(396,30226355602180906275717134),(397,1080948033074364509),(398,1080987615895904368),(408,851265548905308207),(409,131953274781743),(410,1013431425616593053),(411,2028481147332366535980531532963866),(413,1013428127618662594),(414,1474727),(417,420),(418,416),(422,424),(423,62128917282904),(424,7181402194),(426,117661167575174),(427,1121520015293784209),(428,136354475212893),(429,14021083914121372983325),(430,136903225057395),(433,118211527385203),(434,127243279833567804797796360),(436,62129588371516),(437,14021182882811719942224),(438,842270997390508185),(439,1013424278791012509),(440,1121520017038917777),(441,1121528813467697346),(442,1085491220019953817),(443,69823768112991732306780275),(444,63228831531095),(446,1121520016233693378),(450,13691871370),(451,9187564039927443767453),(452,284758551601791844286090985486),(455,134704403030131),(456,963865988104913040),(459,1013424279059447961),(464,1414190210337841178),(466,121510196109427),(482,75264524597068473464062038),(484,12550791307),(488,50582501416989),(490,53332219789341),(492,62129588371515),(497,517972787932479526),(500,10268778631),(503,1657386792259026961),(504,58827831853085),(506,1558308700170149914),(507,648584874647511056),(511,53332488618016),(516,66498705311953524133896332),(518,8855446079355061403737),(522,190230343336010),(524,136351522398323),(531,7785513052),(550,4966629390),(556,968391028141899890),(560,136904298914000),(562,1855536378965327952),(565,481918149437308975),(566,26391433527334),(569,16711549081),(570,463901001410535438),(571,95667579125894),(572,63140682836628136580608174587552268354),(573,1589832798050156624),(574,53331481591834),(575,32989308600346),(582,106394622413788640529014816),(583,4243233078744013266991),(593,82471090356311),(595,106394622792095407274688544),(596,463901001343385614),(598,517946946456313882),(601,74961739721824905826025586),(605,9150665987699942031416),(606,12987624804171660402720),(607,66527433523256),(608,1711427238203187229),(609,118207097659507),(610,6174687258),(611,12766160323279558746138),(615,118761685409906),(618,194620672491619),(619,194621209362531),(620,194621209395299),(621,747786514375157185341655736334),(622,136903694917813),(623,136903694655602),(624,517946396431958042),(627,56826413419416140163268748),(637,900817241850847366),(638,123157987401824),(639,136904768397426),(643,1053965464550211610),(644,102814740168732),(647,1080966725309087856),(653,190225914232906),(655,13208413748962376736809),(659,152463948567078497995445275019153089290274),(660,58830785011792),(661,13282196226605859799080),(663,12987052816778924843040),(664,193520556703776),(665,119311172780147),(666,544998780790300701),(667,14757935755252007075892),(668,9187514500331542864072),(671,916148173254470453241662275634),(672,3948067150367910387726),(673,1711431637659377756),(676,544999332492271641),(677,463903200903553035),(678,481918149437284378),(680,247607957346974727824092749850),(684,203424013377637),(686,277331515939561726010775109666),(687,7181361237),(689,16108069068),(692,7180886042),(694,6899739884988263538714),(695,968354193495605302),(696,517946396499173398),(697,7261682063565781206096727329161263),(698,8265109705263225643104),(706,136905574064281),(708,14429511795),(713,11585037196439035723823),(715,9187564043226247004313),(717,6789090952341408055430),(718,1085467576290951184),(719,1117025214175879373),(725,193521630584864),(726,136901681193018),(727,1666395090622799925),(730,13724918087124272185396),(733,12618009843415447429145),(737,123617129618052973334986786),(739,12766119794734088814618),(745,1163291),(750,1121528813870317752),(757,126455582449809),(771,544988887400505424),(773,14351864145614343323654),(774,136903225057464),(776,14497112150),(779,15089733908562725388294),(781,3449143),(782,3481969),(784,3547451),(785,1974318),(786,14315123789751604543522),(790,14647165183078376472610),(791,3350797),(795,1044962122311319752),(797,837755303000948879),(808,107212048482320),(810,544992735422504985),(811,3187043),(815,11745312907),(818,12322934004626560786446),(819,3285347),(822,8634085150470546735193),(823,118211593576471),(826,136904231329888),(833,13651108587333000814642),(834,1116995522328051832),(838,3547447),(839,123709555286161),(840,7896044216647773003834),(846,747788327911460538984306098190),(847,1053921484755820559),(848,80273610948709),(849,3318087),(850,1711434386572542012),(851,14942313105852063088706),(852,1035908187906162790),(854,1080944184179867760),(857,702641815480746012),(858,1116972981198831736),(863,3514703),(866,3947963552182848315406),(871,3514711),(874,136905305071728),(875,128653330301021),(876,6510215200),(877,8633783371911648034922),(878,3514715),(879,136905372336303),(880,1053922586415644778),(882,16711639221),(883,1585333595798052896),(884,508965585791721498),(885,3514721),(886,1080992568462647392),(888,118209782194321),(892,3449191),(893,3481959),(896,32040297801453765893636102),(897,2028456387322212241866639072747526),(898,13318999609771288756258),(899,3416427),(900,3481963),(902,277331515939597768003812868140),(903,6510280736),(905,1666398390298755122),(906,203417369329699),(909,297140974714950986839901093940),(912,55617118538808251510825103),(913,3449203),(914,1540294300318351382),(917,16711647385),(918,1121520015294005401),(919,122408203798455938494070850),(921,8633760840166997958711),(923,222109000089699),(924,8486470633048497086598),(925,11142315338119512449051),(931,126458670014677),(932,14021182882811719983184),(934,8634040080387332194393),(935,1630366294208208938),(938,127006881923177),(939,221199),(942,5387097863744825712655),(974,62129588273200),(994,12483723322),(997,1504261105923530766),(998,14315123807345938333762),(1002,172627285393437),(1003,11437373171306787553299),(1005,1630365194696220719),(1007,7896026202252887867535),(1009,15101198429),(1012,136904633983078),(1017,8486322025257252274310),(1020,14497276099),(1021,299616854756740847033538379810),(1022,1558296054108479517),(1025,15234998425),(1051,12617949363),(1069,14429839495),(1102,12322934004627232448586),(1103,11437814574651831443511),(1107,1013429227600052344),(1108,9150666047626010296409),(1110,508965585724760081),(1112,199019188805730),(1113,1540294300385599510),(1115,12483674283),(1121,544997684231667760),(1122,62129588469840),(1125,1080949679992873053),(1127,14429593735),(1129,11142315338119512449038),(1130,14429667463),(1131,131953744543791),(1133,136355885252793),(1134,8486466127797655748697),(1135,13577348635934796931113),(1138,102266997776442),(1139,123708548259985),(1140,14429659278),(1141,14429667481),(1142,8486322008206566809616),(1143,963850593868234838),(1146,132506252411081),(1149,3416379),(1151,1008886590141939808),(1152,837749804301860922),(1153,837755852756664378),(1156,1540294300385599558),(1160,3449175),(1161,819735405792378934),(1162,66526963753040),(1164,3547439),(1165,544997684231733304),(1166,3416445),(1169,56523997492568146146705554),(1170,10336018579),(1171,12550611091),(1172,111834788547995332696752144),(1173,14430003350),(1176,118210050629785),(1179,3416411),(1182,1932092624492707862),(1183,96768768688273),(1187,614090803558139176332473483398),(1188,12550643847),(1191,15503745190),(1192,13208413754460270542886),(1193,12323506033797919981582),(1194,8634112177563386011744),(1197,131956428898385),(1199,499769),(1200,15033663581),(1201,16108069073),(1203,103916332589212),(1205,7158178969948368552070),(1206,8855473083357954695207),(1207,11437526291494759424041),(1211,10335928343),(1212,3416435),(1213,11142315338119445266446),(1214,136351657099416),(1217,13208332681419566800943),(1218,127005338452103),(1221,11585073225236054728730),(1222,1630362445917151279),(1224,6493938540813246103686),(1225,119304595710044),(1228,1711429987989159996),(1229,1657386792460615728),(1231,57491565274016088930940530553532915718),(1237,9150269686871960772624),(1239,129204361674891),(1240,594277717488507509180875276428),(1242,1482928),(1243,66528171884636),(1244,62871522002217068389302406),(1245,7674746338161263214731),(1247,102266796662930),(1248,2028404386284037923462673126735878),(1253,1116996073896181912),(1256,10335953035),(1257,15101264077),(1258,1117016417008984216),(1259,1204366),(1260,15101296841),(1261,136355549880545),(1263,118207634554904),(1264,66528171720760),(1268,6510231626),(1270,30226244881179669325561862),(1272,1121520016703504534),(1279,963870386017124486),(1280,190222021771290),(1281,1540294301392232470),(1282,1585329197751697440),(1285,136901815607472),(1287,1035949424827359432),(1291,8892019777293851410572),(1293,1044962122311319761),(1303,13208413754460270772294),(1304,648596970684858415),(1305,1085493966248730794),(1306,118761685926041),(1308,96218408689806),(1310,15101296721),(1312,614085967264501865862003212471),(1313,15101263953),(1319,1228939),(1321,131957033582792),(1326,13355827335),(1328,1085496168560730313),(1331,120956816359563),(1332,1163287),(1333,8117522241875204046988),(1334,190222693007386),(1336,123708816728209),(1340,16174776465),(1341,127006881423399),(1342,127000640020519),(1344,14020070494803673833564),(1345,12550545547),(1346,1228815),(1348,1657386792259428429),(1351,96768432914478),(1353,96768431890447),(1354,131951059804241),(1355,9150598488137800417432),(1356,7785422908),(1358,299615645683329272013247643682),(1362,12349464721),(1363,247614305093043486554576797702),(1365,63779258589276),(1366,4464639043075850993704),(1369,279807395206457740615961870370),(1370,15200662114420969373776),(1371,131953744789648),(1372,1261591),(1373,221207),(1376,72543814282076662012780625),(1377,136903694680181),(1378,136903694131257),(1380,3039579),(1383,16174743697),(1385,12215287862),(1390,12619077197077225750535),(1393,132505110978665),(1394,12323470003356264169486),(1397,202317723664461),(1401,1044962122311057582),(1403,16174686254),(1409,8633913992245169733770),(1411,131954012979247),(1414,12550643854),(1415,199018786078762),(1417,12617949337),(1418,12147990681),(1419,12349513885),(1425,9187491977384999534737),(1427,1414189110826229789),(1428,34156102421708652494954522),(1432,873796744135131270),(1435,12618009843414642122777),(1437,7158124910807975280774),(1438,8523413684433464967302),(1440,14429937811),(1442,69518621698681120282239015),(1445,8855274904080005603375),(1446,13651113095329600725047),(1448,193520556769312),(1450,11437499272096421175334),(1451,29922832695026112912244742),(1455,100615448510550),(1456,963870386017198219),(1457,827000166606372321211361738799),(1459,8486511180284925698087),(1461,1414162722278776874),(1462,1504258906229702670),(1466,12550643862),(1467,96217603448967),(1468,1504264404458881038),(1472,11745280135),(1473,11745304711),(1476,56826413423925238221193362),(1478,132506856521904),(1479,1008892084880891931),(1481,12322888959833724542993),(1482,1040455773099180166),(1486,1008891537675518010),(1488,9150287705671201398812),(1490,1008908581582118970),(1493,1035927981665935530),(1494,1504255606821888014),(1496,183625623142414),(1497,14429692051),(1499,846763051541749900),(1500,968374534997622918),(1506,123709555376284),(1507,1116996623853338776),(1508,6936818046562083356826),(1512,30226355597674560419545094),(1514,16712007861),(1515,15101198425),(1517,14832705692),(1518,103365838463119),(1519,15101141148),(1520,15100256345),(1521,15100223569),(1526,1062978720112394410),(1534,13355929156955920621615),(1538,9150422813659485626426),(1546,1117015863091470423),(1548,13208337187767973240879),(1550,1117015867252736089),(1554,106394622792077815088644128),(1556,465519862226156918735029543055),(1557,136904902647914),(1558,1080963972637270070),(1561,7969822201690302128264),(1562,10268844167),(1566,108203104088588605979025455),(1567,102265051635847),(1577,1585329197751205905),(1578,12282208403),(1583,1117024664487215270),(1585,10537255051),(1586,11745337483),(1587,11745280145),(1588,82209907429036953385967623),(1597,15436513382),(1609,1859764),(1621,66528171753532),(1624,11437499272096421175318),(1627,12080840728),(1628,15704948842),(1630,837748699420811279),(1631,9187564043226314096814),(1636,8264843986837359870045),(1637,47153494062834282639663137),(1638,702645114417979425),(1647,9150620988537844391975),(1654,8634112112688173015079),(1655,747786514375139103323181146126),(1656,13355951674954057474095),(1657,12617900177),(1658,62129588011025),(1663,10537345171),(1664,11745312913),(1666,1040455773099180175),(1668,10537279627),(1680,12483690652),(1682,74962256266689966742110352),(1686,127006680727726),(1687,16711590045),(1690,1558298802887548957),(1703,9150548933144977547322),(1709,102265051127866),(1710,16107602032),(1711,13651108582384124518455),(1712,8633783376859517468778),(1713,14942159969718018203654),(1719,108203325476538537428312111),(1720,94909827478753528008081455),(1727,1080990361923018823),(1730,810733705034997793),(1732,299615644760879468440541593634),(1733,12080873500),(1736,98967925956720),(1742,8855139800492855271457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc09482d30289 0xc1c19b84648253 0x105c09483d5063f 0x1ed40a5887b0fc2) (w 0x1afc4a9412990da 0x10c41338113067e 0xbec256432981c2 0x4a442f83290673)) (q (w 0x52c08581910106 0x2c287882d01aa 0x205c49281590f6a 0xc74436831b00a6) (w 0x232c6ce82268017 0x4a6436840d01ab 0xbdc4f681571401 0x7c1ef83410692))) (q (q (w 0x21b420685bb166e 0x1b8c3ca887b0fc2 0x44c36e86cf060e 0x29ec6bf401f90be) (w 0x8ec12580cb067e 0xd5c44b8443057a 0x1e540618019003e 0xc4434683070e62)) (q (w 0x2ecc42f81130d9e 0x195c0fd401f8016 0xedc17b87cd03ee 0xf7c1338319111e) (w 0x108420f80cf0682 0x1b3c43d87e11166 0x10c1a687090226 0xc641d8826e83ef)))) (q (q (q (w 0x7dc2218439112e 0x1dcc13a818f0106 0x2ecc42f827d003e 0x21ec3f080c30032) (w 0xa540ac800b0f2a 0x7c62a8816803f 0x3540868d34803f 0x3563da886d0252)) (q (w 0xec426584bb01c5 0xcfc44b83ad057a 0x10b421889f10866 0x63406d80e10106) (w 0x4408f81130d7e 0x7c16b800b0f2a 0xc62086c053102e 0x10cc21c84cd0762))) (q (q (w 0x8404b877303ee 0x9f406d8083029a 0x30c008810d10be 0x2c3ca887b0fc2) (w 0x7c3da815305ae 0x4360218053102e 0x7de436840d07a9 0x44c37186dd01a9)) (q (w 0x36740fb811f060e 0x7c3da810d10da 0x2d04416401f8016 0x2b402e40d5803e) (w 0x217c206805304fa 0x7c416800b01aa 0x4360e380ca81ab 0x7de00f805d1059))))) (q (q (q (q (w 0x10e426683b10359 0x1b3c0fb88b30866 0x3dc42f81130d7e 0x63c0c680831682) (w 0x1e5443d87e10186 0x7c41681630016 0x38c264400b81aa 0xabc11683da803f)) (q (w 0x161426689d30c1a 0x7d206ac47105a6 0x10c39741f58086 0x7ee021861683ef) (w 0x182a113c0430d4d 0x10c38d42758086 0xabe0218ab284fb 0x1fea18cc0431539))) (q (q (w 0x10c386431b8086 0xca602189c0863b 0x358a1c6c04308f1 0x10c132439f8086) (w 0x7ae02181ea84cb 0xe221d1c0430aa1 0x10c6c443898086 0x136021804c8797)) (q (w 0x5f20a6c0430299 0x117c00f40438086 0xf5602989be82fb 0x16721f0c0531395) (w 0x14c4ff43e780a6 0xe1e1c3837287db 0x208a003c011000d 0x4637687ab0982)))) (q (q (q (w 0x1dc447683e30edd 0x44c2c6893c87e7 0xaf4080854905c2 0xbe41d082828807) (w 0x15602a801a880b 0x2452203c3c10c0d 0x9344be4337866e 0xa2c1e087590817)) (q (w 0xd3c3ca81130dd6 0x9244be440d8922 0x104e1848160881f 0xa8a20dc267040d) (w 0xd0c0a5861b12ee 0x240412d81e709c2 0xc84289822b037e 0xa5459e81b3035e))) (q (q (w 0x8ae0d783210366 0x8ac20ec0531011 0x1794115c41b035e 0x6cc1908175040a) (w 0x70c01d4175835e 0x6cc02e8b3d0432 0x5d411581af0642 0x17943a786e082eb)) (q (w 0x79c1a687090406 0x822101c1750d52 0x80e101826700ba 0x2c0a104c43513d9) (w 0x80c14a826703b6 0x20c0d7841d02ea 0x29a4501422b80ba 0x1b3c0418bb911de)))))) (q (q (q (q (q (w 0x174c270441b8226 0x7fc480841b1226 0xd34384874f108e 0x5d435481e70456) (w 0x6be0d782030106 0x23ba0ffc3470899 0x1aa41bf81ff0386 0x179437081af02ea)) (q (w 0x99c42341758406 0x63c17a8bdc835f 0x138412d814b05be 0x81c133822b83ce) (w 0x244c48083110c42 0x5d6101817500a6 0xb7e3ca8d7f0475 0x5d2163c2c7102d))) (q (q (w 0xe2c1ff441b8032 0x44c35f83b30756 0x107624889b68717 0x104a210c2f50959) (w 0x108e1338b8d049a 0x333421ac24d1a41 0xf8408783128877 0x43e133842314f2)) (q (w 0x1ddc4d5844f097d 0x73422786548847 0x10ec08785150846 0x17402980230336) (w 0x2584153410f81c6 0x1ab2153c4b11742 0x2a5468488cf069e 0x1dda211cbb30516)))) (q (q (q (w 0x1244211844f039a 0x65c0cd810f054e 0x1522087c3070dc6 0xa9e3bb83f7089e) (w 0xa9c0e6844f04bd 0x43c0cd80530046 0x2e8412f87b8839b 0x8c0cb810f039a)) (q (w 0x4c4151410f80a6 0x82098c25b16aa 0x257c17041cd954a 0x3612153c25b095a) (w 0x248a1fbc7a30dca 0x2ecc16c87c502ba 0x65c02983f71a5e 0x145409743f7821e))) (q (q (w 0x11d41df87e915e6 0x324c02982371b22 0xca221dc0211a5e 0x8840e281c10426) (w 0x55c16e82830542 0x5343a089190d1a 0x1244183831105c2 0xbd421d83170566)) (q (w 0x3dc04180211852 0x34bc0c6818f1a02 0x233c5d98d090d42 0x4cc53c842282af) (w 0x99c25682a705ea 0x14c0118a6d0dc2 0x1b8c6848bb3119e 0x124408986dd060e))))) (q (q (q (q (w 0x14c01181570296 0x362a099c10f07ee 0x4cc0cb810f0392 0x644631827e8267) (w 0x333469781608393 0x43e0cd810f0266 0x3332099c3dd0989 0xda062c4b1018a)) (q (w 0x1d042b28a810242 0x149a01bc799060e 0x84225822308ea 0x92413b89e104d6) (w 0xc541f082b3046e 0x85c01b87950626 0x16a4655841d05ea 0x1dec3c687990922))) (q (q (w 0xc4448c83070e62 0x1a01bc0530046 0x130c02a806b0102 0x20c5d980371a5e) (w 0x43c06282570392 0x3146978cb6806f 0x10242144121821e 0xcfc032806b14ce)) (q (w 0x1afc08b83ad00aa 0x48420681130866 0x20c01b80e30782 0x2ecc12b87590392) (w 0xde029810f018a 0x15d202ac0450f15 0x22b443640c59766 0x43e411886b03be)))) (q (q (q (w 0x8408784c304cd 0x56c47f81350136 0x3143b48bb302ba 0x19d44384121806e) (w 0x99c2b882bd026b 0x14c0118823021e 0x3dc062876900aa 0x63409d8c650042)) (q (w 0x2e22087c0370242 0x194087830509ce 0x6340c7813b00da 0xdc0298bb30242) (w 0x2e744e888fe821f 0x48646782d71682 0x12b4594826710d5 0x2e3c3d582fb0936))) (q (q (w 0xbac0c041619046 0x58443641c9848e 0x7240108991049a 0x8c048818f00ce) (w 0x1da409088cf00a6 0x15408787ab032a 0x99c0934161806e 0x64404b80210672)) (q (w 0x208c5c781610276 0x1eac0ca87690242 0x1540298023021e 0x13ac312410f806e) (w 0x7a40f8859104ea 0x20c20b0c1a704b6 0x2d5c0b041a784be 0x7040d381e903e2))))))) (q (q (q (q (q (q (w 0x1c8c1108223038a 0x9dc07184331232 0x132c26683110686 0x348411b80b3002e) (w 0x61c06180e113e2 0x58606d81670106 0x7c407e80f904e9 0x229a0e4c4e1054e)) (q (w 0x13242d384330a92 0x19340e480e303c2 0x68c0d983d5064a 0x2145388903033e) (w 0x52c0b081691766 0xdc02a80530046 0x586467809f021e 0x117425980b3062d))) (q (q (w 0x38c26484cb084a 0x2c5c0de80848167 0xb840a982b30d66 0x3dc059825b054e) (w 0xf5446789010366 0x5840c6818f023e 0x58608780530046 0x1741748837043d)) (q (w 0x1ad20cfcb4100a6 0x1a9435486ad197e 0x126c3a0838906d2 0x179435983070dc2) (w 0xbcc05982f5060a 0x6340c78083033e 0x6cc0d186a100a6 0x233c5a082190406)))) (q (q (q (w 0x52c5a0856c8167 0x58446780b30a12 0x23c4cf40b3821e 0x175c1d681a71062) (w 0x10a43a38503067e 0x1b741b5882b0a9e 0x1f0c38887410d7e 0xc1c089882d104a)) (q (w 0x38c1d28411054e 0x8b40a184c90916 0xec41eb83cf12c6 0x19c5ef80f71376) (w 0x6440a5816500e2 0x1cc0488d0913a2 0x14c01180b3002a 0x1c6087803700aa))) (q (q (w 0x2ce3b181950f45 0x1d6c0b0c08b0299 0x67e0c880f70f5a 0x8640dd824f03d5) (w 0x38c0dec76b01ee 0x2cc153819f032a 0x56c035819101ee 0x15402980230296)) (q (w 0x43c00a8071006e 0x38c0a981bc833f 0x63400a80530046 0x2cc0ca819f021e) (w 0xdc02a807102d2 0x6f40a982a6837b 0x14c01181690166 0x3dc038803700aa))))) (q (q (q (q (w 0xc4a0dec19f031a 0x29aa0e4c2b30826 0x15c407184c908aa 0x3dc3b1875b0392) (w 0x99c3d941c9831a 0x2cc3da82410d8a 0x6ec22a83b1020e 0x38c26489d90996)) (q (w 0x20c00a803700aa 0x63c03281bd0392 0x8c0878071033e 0x177455b410780a6) (w 0x1ee40e3845d0f62 0x1a3415982bd0262 0x2cc12d831105c2 0x4c602980230432))) (q (q (w 0x72622a82ed14d5 0x13340f4c3630669 0x41c09881c90992 0x1c401b8055037a) (w 0x43c0c680f7002a 0x1960cf818f00ca 0x41e3b981950f69 0x36c04e8c3f11a9)) (q (w 0x19603280710432 0x4c63b281950f4d 0x2784259814703c1 0x10cc22e88a7057a) (w 0xc94197832d0ff2 0x1540298023064e 0x43c5d983d5006e 0x14c16a88d6828f)))) (q (q (q (w 0x50c02782790612 0x8f20cfc21908ba 0x133425280e3036a 0x1940a3819f0992) (w 0x31a032c071021e 0x67e2e08cab0936 0x9042a485b30795 0x13243cd875b0866)) (q (w 0x6d624584950936 0x1e6c3ad824104c9 0x6541338770837b 0xa942d985b1037a) (w 0x1d0438881b506d2 0x67c0298023060e 0xec407184ca836b 0x41c17a819f036a))) (q (q (w 0x17040878279060a 0x15403880650432 0xbd4655419f806e 0x1b4170825105e6) (w 0x38c0c780f70916 0x540b284770376 0x8c15e82190012 0x235418641b580a6)) (q (w 0x7ae21989e0837b 0x2740c380390856 0x65428440398432 0xe40c881250036) (w 0x2d0410c81bd074a 0x38c0298023057a 0x6f40ae81310376 0xdc02a819f036a)))))) (q (q (q (q (q (w 0x43c03280710432 0x1ee40ca87768073 0x2f6c1e283da830f 0x117426489d3099a) (w 0xdc02a8417030e 0xe601c810f00e2 0x2740368bc9000d 0x57418289490626)) (q (w 0x1c410c8039161a 0x229c308403980ca 0x4c2032c32d082e 0x91c49f4071828e) (w 0x5400c800f02ea 0xdc02a80710263 0x1c601c80210386 0x32e418b823719e9))) (q (q (w 0x6e400d854f05aa 0x216c35681b302ea 0xdbc02783990726 0x14c22d845d0286) (w 0x38a027cc651766 0x1324266814783d2 0xf1411e404f809e 0x31a0cfc41706ba)) (q (w 0x3484124810701ba 0x2cc071819f030e 0x840e18071009e 0x133401b80550072) (w 0x67e08784c90916 0x38c0dac535018d 0x2cc265840f020e 0x13c22e81870386)))) (q (q (q (w 0xdc02a80530046 0xe40108071033e 0x6543d941b9821e 0x6d413341958ee2) (w 0x348411b879d032a 0x6e41d883cd020e 0x67c22e8143030e 0x14c011804f0166)) (q (w 0x70c087803700aa 0xde03880390042 0x2a94679808512cd 0x70c03880370167) (w 0xde08780390042 0xe6264868f141d 0x1ed2038c0ff0991 0x19bc65840c7818e))) (q (q (w 0x99c37040ff93c2 0x41e08986dd14da 0x1ac00b88ff0922 0xc46788eb0296) (w 0x43e08a88e91256 0x166a0c3cb670589 0x7820cfc31302e6 0x67c16988db0266)) (q (w 0x6c447f813f0922 0x23a403580170366 0x5f422c88eb0296 0x3408a892b021e) (w 0xfa427d4133806e 0xa440a2814108c6 0x45447489b50626 0x4cc09fc037059a))))) (q (q (q (q (w 0x1a1418080ae8267 0x126c23a8cab0d52 0x1acc18581c30042 0x1c82057c2f511d6) (w 0x20c057819f02e6 0x5c11b88e900d6 0x23ac08a8313062e 0x51609f8016815f)) (q (w 0x1acc0a5856d02cd 0x5dc0af822482e7 0x5f608a892b010a 0x67e2428ac90e25) (w 0x67c1ee81eb0859 0x96c0be88ff0922 0x52c0b989311202 0x2bc16986b50566))) (q (q (w 0x14c0118133027e 0x23ac474806b028a 0x4ca057c037022a 0xdc47480af0986) (w 0x10bc2998430806f 0x4ce1d2818c815f 0x4fe0a181470991 0x117c0ad807d0391)) (q (w 0x23ac0dd89b080fb 0x59c0708176828b 0x454474818d00d6 0x4ce099842c828f) (w 0x10820b9c00b0d59 0x4fc19d41778296 0x30a45e48312827f 0x34240c78175060a)))) (q (q (q (w 0x2d04498815d024a 0x113c387417d96ea 0x244c01b81570d6a 0x233c5d989010de2) (w 0x55e68489df022a 0x34245d9814b020d 0x244c1538491119e 0x233c5d989010de2)) (q (w 0x55c0a58d0901ee 0x11fc10a8078820f 0x7ec0f8838100c6 0x13407e80f90c5e) (w 0x1b62026c1130716 0x1e66c88063877e 0xc5417a84ad021d 0x13412b8b1500f2))) (q (q (w 0x27c0b48037029a 0x68c35086f11226 0x844678bb31a12 0x6440a58083012e) (w 0x34244808107031a 0x314026c8cf1766 0x2ec4dc407982fa 0x12dc1088282813f)) (q (w 0x89c1398285036e 0x2ee2d88a890636 0xf1c30385ef04e5 0xaec15b82690176) (w 0x12fc48e87110e62 0x2ee21e8345060e 0x3160c6810b0db5 0x3140ad81590dc1)))))))) (q (q (q (q (q (q (q (w 0xc2465c40c5986a 0x5fc245834e81f3 0x504126888f01b2 0x2d4619843301e2) (w 0x3e465c82cd061e 0x3f408886e081fb 0x3c418780b50282 0x3e403d8cb9059a)) (q (w 0x264c0198d6080f7 0x223c0bd81850916 0xc3c65c824d01e2 0x32e2019c07b01f2) (w 0xce01980b5859a 0x1ec01980ed176d 0xd3c447403381f2 0x12fa076c49100f7))) (q (q (w 0x224c078c1bf0eaa 0x4041598c2b0542 0x14c188868d102a 0x3f456780ec81fb) (w 0x2cdc19f80cf110e 0x19b408081130d9e 0x2ac25880330f26 0xce01b8053102a)) (q (w 0x1e4c05a80f90625 0xce01987710336 0xcc3d9849300f5 0x63c0c88067142e) (w 0x1e4c0cc87710122 0x1ee01987b3032e 0x42c0c6814b063d 0x1f7461a807b0dc2)))) (q (q (q (w 0x14c40a80ab10ee 0x65c3c98493006e 0xcc3d981990ee2 0x145414982d080f7) (w 0xc4c447812f1972 0xb4c2398acf046e 0x10cc25c843d1126 0x65c3b8879300f6)) (q (w 0x2ac01987b30332 0x124c1ff8033806e 0x249c54186e080f7 0xc7426040b5986a) (w 0x54c24983bf080a 0x11f41fd80b51056 0x1d0436e88fb1a6a 0xd841838113068a))) (q (q (w 0x20ac0a9803300f6 0xb0c06287b3016a 0xcc06287b30926 0x1dc401981a0816b) (w 0xa4c65c40b5816a 0x1b82062c3130bb6 0x312035c06b01c2 0x45c03540c585a6)) (q (w 0x21744748a3511d6 0x10cc0628893087a 0xefc1ff406b816a 0x16e02d8020816b) (w 0x1a062c2490dbd 0xe32003c08102b6 0xd8421984471586 0x124c03d82c3140a))))) (q (q (q (q (w 0x21dc1678d2f0f66 0x1e4c18387410dc6 0x1ee65c803300d6 0x224c22780330e1d) (w 0x1ae035879300f6 0x204a03dc43f196d 0xc1c371408186f2 0x206144808081c3)) (q (w 0x3b6649833d1a09 0x14fa07cc1890e1d 0x3f61a28979058e 0x2e52083c33d1729) (w 0x145c05d410f801a 0x224c1df85288177 0x1bd208bc897111a 0x30920abc4d903f6))) (q (q (w 0xb7415141598a5e 0x224c678889682b7 0x1b9c222838c82f7 0x16a424886d90e1e) (w 0x1d0437188251062 0x112c1c6417d860e 0x124436c870f088a 0x15120bfc3070e82)) (q (w 0x1e420c2c1ef0426 0x223a0cfc7b102be 0x21a20d0c16d056a 0x10cc48d41a3833e) (w 0x6d60fb87368363 0x6de27584e9050d 0x32e20dcca031119 0x60401041bd82aa)))) (q (q (q (w 0xb4c2cb80d48387 0x726399889281ab 0xc9c195832102d5 0x786220831c82d7) (w 0xf6a0f4c4030f05 0x21aa0f5c4cb13b2 0x3408340338066 0x21aa083cb151006)) (q (w 0x2c5463d41ef80d6 0x55e0d5815683f7 0x56e0e3815b0951 0x2ee01b80bb0155) (w 0x20a2101c2bd0495 0x1fe03f82119406 0x71c3c180cb1061 0x20a406f87628427))) (q (q (w 0x8561248d2081bf 0x20b43c180891061 0x14c20540899052 0x87e1c3815f042f) (w 0x89608287011abd 0x1f1458b8ba51331 0xc4c12682f5105a 0x29c043422d862e)) (q (w 0xc4a043c82303be 0x52c17a818d113e 0x34e12d80d30b26 0x25b20bfc5a902fd) (w 0x632125c8ed18a6 0xacc07b831302ee 0x5de12d8b550546 0x7ba0f0c43703c1)))))) (q (q (q (q (q (w 0x31ea043c021010e 0x93e5a8843309be 0x2d4421984df0f89 0x63c198831484a3) (w 0x25ec2368083046e 0x95e0f983111232 0x1e8440d8d2f15a5 0x1b74310835b02fe)) (q (w 0xc1c08983110e82 0x14ec2b28805101e 0x1cec1d0425f80a6 0x71c0bb4185830a) (w 0x9a6354890104cb 0x9a408f87390319 0x9ce188868d0b12 0x8213ac0971471))) (q (q (w 0xb2c36c427384e6 0x9d44ad853084ef 0x44c3758177037e 0x9fe13b83110d1a) (w 0x1bac0bb85ab12d9 0x9dc188868d0226 0x9fc010428380a6 0x216c47f427f8506)) (q (w 0x82141c0530402 0x1e45d98283030e 0x1b74029835b0f56 0xc4431089190226) (w 0x2db20c3c3070e82 0x164041826d06c2 0x41408081030322 0xd1c1bc840101ee)))) (q (q (q (w 0xaa41f28b4d1406 0x1f3c4368869030e 0x1c8c13f88651046 0xd0c35f86cf0dba) (w 0x4240be41878226 0x9240628317062a 0x188434685650a76 0x71c07241098622)) (q (w 0x12f40bb82a7009a 0x1a3408986eb02fa 0xa8213fc0210622 0x71c0218433158a) (w 0x1e0c1dc84910e1e 0xc1c41286d91052 0x1a021c3110d1a 0xa9c0e380e51a5e))) (q (q (w 0x45413f804302ee 0x841398a4f01ee 0x14ec188868d0212 0xa0c01040078aca) (w 0x5dc3d58b671766 0x1b74346862106b6 0xc1c08983110e82 0x1e02980071046)) (q (w 0x3e40bb817f19bd 0x1564188868d00a6 0x822021c3430e46 0x1c3c4f481050206) (w 0x1b3c36c82110772 0x1c8c1f287150226 0x1fa43d840f98686 0x5dc69a81c704ff))))) (q (q (q (q (w 0x15641f2804301f2 0x1b7434687230042 0x44c18883430212 0x1c15485650a76) (w 0x98455d803e8087 0x208c43483e5068e 0x61c00382a90086 0x45424884a6800f)) (q (w 0xb0c21985c68087 0x10c0c6814b0922 0x10e08986dd0dd6 0x5641ac843d16a1) (w 0x10c15480e101f3 0x1ab40e586b28087 0x384502800a81c3 0x12441ff895b00f2))) (q (q (w 0x2ada070c1130dd6 0xa9c159814b13a2 0x293c4d780f705c2 0x1a340bb81bf01c2) (w 0x162413b831104b6 0x3dc682819081c3 0xf946af80b709a2 0x1a343918177037e)) (q (w 0x9dc188834304b6 0x1c02180e10552 0x1bd42e180fe8087 0xbe41ee82a909aa) (w 0x3cc38980bf0b22 0x1a3412d84f50b52 0x3861a187230622 0x18843ea87ab026a)))) (q (q (q (w 0x208c3e7825b0622 0x1c29d804310ca 0x1ad4350817e8087 0x6340a585c681ff) (w 0xb0c21980ff023e 0x3fe08986dd0922 0xb8425e82b3159d 0x3fc52780f7022a)) (q (w 0x96c08986eb0b12 0x3fe29d856502fa 0x34145ca8a5d0a25 0xaa46af84d10213) (w 0x1c8c0bb81bf01fe 0xc441a1817d0d1a 0x1c02185650a76 0x14b45ea830081ff))) (q (q (w 0x1f3c0708870826b 0x4d407f88651046 0x1e003853b0086 0xb62021c0531465) (w 0x3fe1248043136a 0x99c003c00705cd 0x22a413d8a0082b3 0xaa4031870f06fe)) (q (w 0x44c36e86eb01f2 0xb8c3da406383de 0x12441ff8a050596 0x188408986eb0dba) (w 0x5f618387410622 0x34bc29883bf1ab9 0x7bc08986eb02fa 0x5c2031c15900c6))))))) (q (q (q (q (q (q (w 0x208c0c0802103e6 0x18e0ac81ef00c6 0x840bec1c704ad 0x24c009809c82ff) (w 0x12f44748b15001a 0x18ec474404d809a 0x10d425e409391d6 0xb0c21984cf0126)) (q (w 0x44c375804d0922 0x2c54073870e809b 0x24c20584bc8127 0x77c02981130dd6) (w 0x10f417187b88127 0xb0c36e86210e82 0x44c18883070182 0x13404984910552))) (q (q (w 0x9fa026c1df03de 0x71c1274093964e 0x1bac010825104ae 0x13409a811301fe) (w 0x5640f7806303be 0x30b436c4007800e 0x1360038053101a 0x99c029825f1019)) (q (w 0x2812026c007009a 0x205c616849108f6 0x18e0f78053101a 0xb8c1e083e70f41) (w 0x1b7431087410db2 0x20140898311060e 0x13403181ef101a 0x20c2003c053000e)))) (q (q (q (w 0x1d6a026c7830406 0x10c010406385c6 0x3060f381f3013b 0x1a340698ced02ed) (w 0x221a0acc3110c42 0x15ca072c0e514da 0x20b441488310a2e 0xd0c37c805302b2)) (q (w 0x61e1e185288303 0x246412b869f0d39 0x353c04441cb8622 0x224c11d87928407) (w 0x11c402884c88493 0x9460a5820c849f 0x404108425f8722 0x35bc41842778f06))) (q (q (w 0x1d6213dc82d1052 0xb7c28b83ef0476 0x16a45a64283868e 0x10bc1b383da850b) (w 0x45422f89d3099a 0xad45f184be850f 0xc1c3888517057a 0xa4e1ad88308523)) (q (w 0xa4c148828f1051 0x13c0638d21046e 0x5cc059828700aa 0x12c4029820110b6) (w 0xc4431081130dba 0x153a147c3070e82 0xe94033809f12c6 0x1c44e8809100e6))))) (q (q (q (q (w 0x1ce52781150012 0x5dc15082bd1061 0x337c0798828813f 0x9e417a809f038e) (w 0x3dc08a805500e6 0x8413988b7149e 0x1a342588053051e 0x162039c2b90622)) (q (w 0xde41a38103020a 0x1b7436786bf0422 0x20c0e740598226 0x96c1158929046a) (w 0x164418409f84ea 0xc44310809f0f86 0xd0c39185590552 0x20a4142888c80b3))) (q (q (w 0x76c02c8172813f 0xaa404f80531706 0x2fb202cc3430e46 0x27541158563070a) (w 0x14c10080590406 0x9ea02cc3110c42 0x27c02c802104ca 0xc4434680730552)) (q (w 0x99c1a187230df2 0x153a039c00700b3 0xc8c19681750ac6 0xc9c00780150032) (w 0x2312039c07301e7 0x73e28b81158786 0x1dda0edc1c70395 0x846141889719ea)))) (q (q (q (w 0x28d2132c2470041 0x23ac0388003074a 0x2e2001c28708be 0x42c09e816700ce) (w 0x340404b828d048e 0x224a033cc67154a 0x20c205cc82b050a 0x2e426980771abe)) (q (w 0x1de154805301fa 0xd1c55a81b5145d 0x5b43b88aeb0786 0x1c4443b8893111e) (w 0x3f608a87628173 0x7541d88bd71235 0x45628b8553118a 0x4f618387410e22))) (q (q (w 0x1ab41718c650f69 0x1dda005c00b105a 0x2e4005813d030e 0x44c36e8b8300ce) (w 0xc1c3a083110c42 0xc15483430df2 0x95c0b68c1880cf 0x19c010827b038e)) (q (w 0xd0c39186f900ee 0x1ec2033c0030552 0x20a444382e303f6 0x188408986dd00ce) (w 0x19e18387410622 0xaf400284330235 0x13c5ef80c70526 0x1b7425880550166)))))) (q (q (q (q (q (w 0x1d0418886210226 0x1dc04f4005860e 0x60401080050552 0x19c1a187230df2) (w 0x6844cd800a800b 0x216c0278d21046e 0xc4431081130dba 0x19c18387410e22)) (q (w 0x38c26583b100e2 0x76c010404f800a 0x10cc0448071009e 0x19c00280e30992) (w 0x148c1218aac809f 0x2ad42a488b10f3a 0x222444688870ede 0x132c21983b1009e))) (q (q (w 0x15407184c900e2 0xd1438383070962 0x33ca002c00500ce 0x13e0298aa5178e) (w 0x8dc63282071755 0x13c692821117be 0xc1c1a382490e22 0x1b3c00282a900ce)) (q (w 0x9240bf80530226 0x80c08986cf068e 0x13e03380050552 0x151c56e8341053d) (w 0x154c11d82ad0932 0x1e4446e83d906fe 0x2224439888d110e 0xaa410182b1009e)))) (q (q (q (w 0x1b3c35f8067000a 0x1c1c1a186f90226 0x211a002c053068a 0x212c4298843022a) (w 0xc1c3888741000a 0x582027c00700e6 0x8408080678296 0x36a038c2a90722)) (q (w 0x1322039c357012e 0x1de22e8461047a 0x153a037c96300dd 0xdf4265839d072a) (w 0x8ac0df823500de 0x1dc154827702ee 0x14c1008073049e 0x188434681130d9e))) (q (q (w 0x177a037c2b90622 0x22623882d303a6 0x9dc154845d0071 0xd5c5ef8a530112) (w 0xaa201cc1130d9e 0x20b401c807701be 0x1bc01081c702ee 0x7a05cc3110d1a)) (q (w 0x2e4133401f88ba 0xe440a582608173 0xd5c12780770552 0x1b74037835b0f62) (w 0x1d0418886210226 0x99c05c8829060e 0xbf413e406f81e6 0xda41fe83bb076a))))) (q (q (q (q (w 0x1e8c555835106d6 0x1704416882b0072 0xd5c18387410e22 0xe61b8848b00de) (w 0x1cc63380b316c1 0x13fc65c407380a6 0x840e3815904ae 0x294c044803900e6)) (q (w 0xe6037835717be 0x22c427b83c30751 0x20ac07e876306fe 0xec40de4089905a) (w 0x1eca059cd2f04de 0x2cc34180b98faa 0x1dc12d82a9068e 0xd0c39183110c42))) (q (q (w 0xd1438380390112 0x36e03781130d7e 0xfb2059c3470165 0x2a06fc18f187e) (w 0x37c041809b0cca 0x294c27f8cb900c6 0x76c01080b317be 0x22406d801f0552)) (q (w 0x1b7435f8039049e 0x1d0418886210226 0x1bc1a28707060e 0x221c171827e8073) (w 0x44c36e80391052 0xc1c3a083110c42 0xf0c1b5403980de 0x2260f587650916)))) (q (q (q (w 0x211c0be80210262 0xcb440f884b1086 0xc1c38887410072 0x13e003804f00de) (w 0x2ce449810d0f25 0xcec0a183d3141d 0x99a06dc1bb0b3e 0x71c109810d82ee)) (q (w 0x1d8a08dc021022b 0xe5c1d8810d1726 0xaa408d83750b3e 0xc4406d86bf0d1a) (w 0x840e382ab0226 0x27c133410d81fe 0xd0c39180db0552 0x36e0278007021a))) (q (q (w 0x20ac53687570a81 0xdec1ef831c8237 0xf443fe84c1080a 0x46c12b87b302a6) (w 0x51c1548c190a3a 0x3fc0108d71038e 0x15941ba815f0916 0xc4431081130dba)) (q (w 0xd0c37c83070e82 0xbb447a8334827b 0x32f426d41438376 0x10d4010823702b2) (w 0x38c0a182151a42 0x14c18889190376 0x84c12b80b282c3 0x2ce188868d038e))))))))) (q (q (q (q (q (q (q (q (w 0x2cc0b6c0ff0041 0x2ce09e81610552 0x50c3b781d900e1 0x67c3d8812d043e) (w 0x20a4439888705c6 0x1b7431087410166 0x36c0898311060e 0x6ba038c04f000e)) (q (w 0x84346826902fa 0x210c0ba80430622 0x3c00a8019103e 0x1c602780710087) (w 0x2f6c29c825f0551 0xaac133848b00a2 0x14607f838706e6 0x14da06dc11b1051))) (q (q (w 0x94c33382a507be 0x2e426c82fb0ffa 0x5f40ac89830f66 0x1d0437c80db01ca) (w 0x1b7401082a90c42 0x14e418883070686 0x122c5ed811301fe 0x1704028838706e6)) (q (w 0x13c038804300a3 0x7a44184043800e 0xaba027c2a91a9e 0x109c15280c705fa) (w 0x1324291848b06ee 0x10cc224845104d6 0x20c40d385a9057a 0x1d0439887c3105a)))) (q (q (q (w 0xc02a8267060e 0x6cc4a340718962 0x4fc264807d01b7 0x27b203ec3771766) (w 0x11c0b940e58a42 0x3dc0c68a4f0296 0x31c14982bd1962 0x154038825b00fa)) (q (w 0x1b7425880030b12 0xc44310868d0226 0x11e13383070e82 0x7dc4f082971165) (w 0x60c05f84d50de6 0x20b441885a902f2 0xe7a02ac1130d9e 0x38413086b5003a))) (q (q (w 0x135437981ab0ab2 0x6fc14084f50a76 0x1344188868d02ee 0xd0c39182a91abe) (w 0x8ac45b407184ce 0x13440df810880fb 0x156402a8d5f02ee 0x1a3439180470552)) (q (w 0x14ec27a83110686 0x8640eb404784ce 0x26e04d802080ab 0x812063c22f0041) (w 0x26401040ff8432 0x25e04b80208133 0x82084c9af0041 0x86459e412d9676))))) (q (q (q (q (w 0x5665c18020827b 0x32fa0b0cc670041 0x86423b41798432 0x60632f802082ff) (w 0x820c3ccf30041 0x3404010419f9756 0x6ae12280208343 0xb1205ec0bd0041)) (q (w 0x2ddc01041af8432 0x6d62f580208367 0x820dec7f30041 0x86413c41d398ca) (w 0x6000802083af 0x3320ecc2190721 0x25ac01040cd8432 0x7a6100802083b7))) (q (q (w 0x820f5c9850041 0xf401041f78792 0x29e10c80a6807b 0x820fdcb810041) (w 0x85401041318262 0x80e42d80208403 0x21a102c2191a59 0x31401040878432)) (q (w 0x2e0058020818b 0x106a010c0730041 0x2aa039c00f002a 0x28c11140ab806e) (w 0x71c04f4211814a 0x2ec416409f82ee 0x20943e188231062 0x33c0888c148177)))) (q (q (q (w 0x64407b80d9025a 0x2ac5b68083031e 0x59c18481aa825b 0x6840da8097030e) (w 0x5320b3c05303d2 0x55c082808f02b6 0x1be42a5898309ca 0x1a340e387d70686)) (q (w 0x1a3404f81578622 0x27e1a187230622 0x20c00780730379 0x59c4ad8b6d025a) (w 0x14c05d809f03d2 0x2ac08986bf0a76 0xefc48a412d800e 0x56e434888d1112))) (q (q (w 0x4b600380ab025a 0x208a0c3c1990f71 0x55e00380ab02ae 0x1ad435080e7066d) (w 0x293c27e814b002e 0x30d40d480f7031a 0x1a3408a829d0542 0x26d40e382b30622)) (q (w 0x93453c8167062e 0x4b400380ab006e 0x456108891481cf 0x44c35f809f16c5) (w 0x27c41141998156 0x2ac073816d0332 0x39e096853b000e 0x245425f83b115c5)))))) (q (q (q (q (q (w 0x10f412683170566 0x1dbc1e089148333 0x39c434888d0332 0x39e00380ab025a) (w 0x2da096c5ad03b9 0x63407b80b787ca 0xc4c17a898b0296 0x96c188862105a6)) (q (w 0xa2c697807a8333 0x1ee0cc8491199a 0x2ac18386e3025a 0x28427c812e825b) (w 0x357c43480ab0cca 0x208c436876902ee 0x1a3439186bf025a 0x256c18883430226))) (q (q (w 0x2ac062816704ce 0x982050c0e7000e 0x71426a86f3073e 0x5dc6af81c701cf) (w 0x3dc24884a2825b 0xf9438a812d00fe 0xd0c39183110d1a 0x5dc0ab407f84ce)) (q (w 0x14c411886916ce 0x284188868d0a76 0x2ac29d80a100fe 0x25c547407f800e) (w 0x9944da82d904ca 0x2844ad89148143 0x5b405581c3022e 0x4aa08bc00700fe)))) (q (q (q (w 0x7340c880d90466 0x14c02d81a1012e 0x266c005405b806e 0x11cc0ac8237012f) (w 0x33341b586d481b3 0x16c4ad80d90922 0x70c0f7816d022e 0x188418387410e22)) (q (w 0x1fc1a289370622 0x5f405d405b800e 0x1fc0f7805b000e 0x2ee00380ab02b6) (w 0x24dc0be84910235 0x155c5564117868a 0x263454c81c1161e 0x20a4446825703e6))) (q (q (w 0x77c53c82f5022e 0x16c1a287070176 0x1c055807f03de 0x20c408a87628177) (w 0xc4448c81c702fa 0x28c67741158156 0x22343b78915014a 0x2ec04381151052)) (q (w 0x2ac02983111232 0x1fc0f7805b000e 0x24e0498828810f 0x24c0be81171045) (w 0x16c04383110c42 0x1c055807f03de 0x33fc0e9890080b7 0x208c07d814902b2))))) (q (q (q (q (w 0x21e0ac8b9480ff 0x13440438c1d0819 0x14c4948d5f0336 0xd0c391825b006e) (w 0xc443468177037e 0x28403f82670156 0x1eaa043c00700b6 0x23fc67f8b8f0452)) (q (w 0x21c4172878b02b2 0x5dc0df8109010e 0xc441a2868d126e 0x28403f825b0156) (w 0x1ea043c267000e 0x99c05583070dc6 0x19d408e407b8142 0x21c01e895b00f6))) (q (q (w 0x16c00380a100fe 0x36c0778016807b 0x5ac050820703d6 0x18c48a818680f7) (w 0xc1c3a08a9500f6 0xd1449b83110c42 0x70c050807f0156 0x16c003803d03de)) (q (w 0xf0404b40878c46 0x2f4031823715ee 0x21c00481d30302 0xc1c3a0871103de) (w 0xd1449b83110c42 0xf40e180a100fe 0x3b40d5407f800e 0x36466640879a5e)))) (q (q (q (w 0x1fc09a8a95010e 0x1c443a08621126e 0x2841838311068a 0xdc01e81ef0386) (w 0x101a01ec05b000e 0x67426b8bfd0be6 0x18b4312864f0cae 0x1a3423582e512de)) (q (w 0x18845b583450e0e 0x1fe0f980ab0622 0x3aa049c49314d9 0xa5c05f4097814a) (w 0x20c42d489e11166 0x28e1a189110312 0x39a052c43f0511 0x2ee0bb8d5f034a))) (q (q (w 0xd0c34687230146 0x13d405580370622 0x99c29d8007007a 0x24448040a380b6) (w 0xb4c088810b11ae 0x52c3c1818d031e 0x12441f2820d0b76 0x99c09a803d1046)) (q (w 0x2ac1a1891100b6 0x1c8c05d80a3000e 0x2ac18883430d1a 0x1c29d803d09ea) (w 0xfd2051c05b04ce 0x2b407b818d0296 0x24dc06981890156 0xc441a2868d0c42))))))) (q (q (q (q (q (q (w 0xf405181ef006e 0xb2c41140bb800e 0x2c5412680fa817b 0x245405e87c5136a) (w 0x20c441180070156 0x65c4728782817b 0x2f40a487a3045a 0x7bc18387411046)) (q (w 0x63a05ec0070146 0x2fe01b818d0fbe 0x13a40c2832900fd 0x24640bd8bfd005e) (w 0xd1438383110c42 0xbc2688c5e805f 0x6fc05d805b09ea 0x95c0e081c5034a))) (q (q (w 0x1c05181ef017a 0x7cc0b88169007a 0xf405181ef017a 0x1fe649810e805f) (w 0x124459b83a70515 0x8dc60e840d11a6 0x77c03f89b5162a 0x16c01b8053005e)) (q (w 0xc4448c83070dc6 0x95c0df83431222 0x28c0f780ab017a 0x1ed2017c007007a) (w 0x10f41a78a6d02a6 0x24dc18387410022 0x18846b880bd068a 0x2ac05181ef0622)))) (q (q (q (w 0xbc4b0803d000e 0x25c21a80628023 0x258400881df0c0e 0x24dc05e802f1ae2) (w 0xd143a089190c42 0x7bc05583070622 0x46003803d0146 0x208c41682cb0e91)) (q (w 0x234c3ab854c805f 0x11cc189823705ea 0x25e188891905a6 0xbc12b81bf00fd) (w 0x4d40f780371a5e 0xc1c3a0871100b6 0x1c01e80a30022 0xd3c1698690805f))) (q (q (w 0x20b40a48ba5045a 0x4d40f780371046 0x44183874100b6 0x1fe01780070146) (w 0x49c4b083bf06d5 0xbc03f80970252 0xc1c37187110e82 0x28c0f78011026a)) (q (w 0x16c0038037007a 0x13446af81f88023 0x440118006805f 0x29f4065400780a6) (w 0x1e0c602804d0476 0xcfc07840119062 0x1360ca8792807b 0x99a02cc059000d))))) (q (q (q (q (w 0xd0c3468723025a 0x43441487d90622 0x10c055805902da 0x1f1202cc0070a76) (w 0x20c465582f51626 0x6fc68289d680b7 0x16c0bb802f00e2 0xdd4245814700c2)) (q (w 0xc44346805302be 0x99c02383430e46 0x2b9202dc059000e 0x22c1c6851500aa) (w 0x804224845104d6 0x16240d382bd0916 0x1d8c2d481bb0286 0x2094418804f0f06))) (q (q (w 0xaac2b2853b00a6 0x1afc18387410e62 0x1c13380470226 0x31a027c05b00b2) (w 0xaf4064407195ee 0x5fc07b82a71962 0x1c0a180450b12 0x341453482a6808b)) (q (w 0x1840ec802f0296 0x5dc0df8071008a 0x1c8c02d804f00fa 0xc441a1868d0c42) (w 0x16402382670556 0x1ba022c00700a6 0x1cb2023c00700a2 0x13743e2404f85a6)))) (q (q (q (w 0x1c22e80771646 0x1324553841480b3 0xac1a4843904ba 0x40401f841f016e) (w 0x1e0c02c806107ca 0x1c02987c3104a 0xae08986dd0d9e 0x1324099889f0531)) (q (w 0xbc5ca405988ba 0x16e029806103d6 0xd5c06f802f1a09 0x1840038047009e) (w 0x7c4112402f80a6 0x52c65884e10206 0xbc46b81d90566 0x69402c806100b6))) (q (q (w 0xac03e8177037e 0x1a343108723009e 0x99c09a83110686 0x14c022804709ea) (w 0x3cc017c53b000e 0x11404f809c808b 0x14ec02188430156 0x116017881f00e6)) (q (w 0x214c02280e104cd 0x207c41e87c70a76 0x9a41334045805e 0x54007806f018a) (w 0x1c188868d0032 0x5da022c045005e 0x114133894f037e 0xbc40f83110d1a)))))) (q (q (q (q (q (w 0x116041814c805f 0x155c2218aad0a91 0x263458781c10346 0x221c0f9825705c6) (w 0x2cc0b68829111a 0xc1c3a084b1000a 0xc4431081130dba 0x1c01783450e0e)) (q (w 0x212a002c0430156 0x4c404e8651039e 0x211c429884302fa 0x140078073103e) (w 0x83c62f8005805e 0x1a340bb81bf005e 0x2f844f040438622 0x2d2c67a4047936e))) (q (q (w 0x18da02cc82d0ec6 0x1c08389db17be 0x1c1c45884d10006 0x20ac4168007068a) (w 0xf0c290802480b7 0x2843b180fd0022 0x44c36786bf0e62 0xc1c27a83110d1a)) (q (w 0x14418802f1056 0x11242288226804b 0x7b455685490306 0x16c3c1802511be) (w 0x22c426b86f30d46 0x75402382c906fe 0x20ac418882d0aa6 0xc1c3a08711104a)))) (q (q (q (w 0x1427a83450e0e 0x10c012c007005e 0x11e1c183288087 0x79c15a82371525) (w 0xf7c23f8319035a 0x1ff4260815305f6 0x1b5c3d9825904a6 0xc03081070172)) (q (w 0x1afc18387410e22 0xc4431081130dba 0x1f7443b802500a6 0x2843b883c31126) (w 0xbc4478007000a 0x1be0e9807a80b7 0xfbc24380e901c9 0x54c17d816f18d2))) (q (q (w 0x1ecc0268259046e 0x1e4c05c86d7047e 0x223c3b883c300b6 0x18c443b87dd1126) (w 0x1b7418387110c8e 0x9418886210226 0xbc002806f0142 0x2c1e180b0809b)) (q (w 0x18c5ef870702b2 0xc4431083070e82 0xd1405081130dba 0x33d4005405b800e) (w 0x8fc69282370406 0x2f7c026806300b6 0xc1c3a080a100de 0xc4431081130dba))))) (q (q (q (q (w 0x140128007005e 0x131416d82a4809b 0xe8a02dc3070e82 0xc6c02d85f30902) (w 0xeac138852117a2 0x22c1e1812f0442 0x1dc40e281c10482 0x1afc18387110396)) (q (w 0x21dc18889190226 0x16e017888f0fba 0xd544ed80550a21 0x18402d8c3511ce) (w 0x9400380530006 0xbc449804d000a 0x8ec01e80ca8007 0x44c36780610e9a))) (q (q (w 0xf63c983110d1a 0x51417a814b0745 0x2141cd81cb03ae 0x21dc0268025027e) (w 0x72401e80e30996 0x10c02988930006 0x16e003802f000a 0x1ecc36b831b0981)) (q (w 0x152402d85210a46 0x38c2648433097e 0xc3c981c9007a 0x1d043ee8893111e) (w 0x140038053060e 0xe0218025005e 0x7cc62f84d1161d 0x1340018257037e)))) (q (q (q (w 0xd143838005004a 0xebc1db82f68007 0x53c0c780831762 0x157c2b4814b02a2) (w 0x51c3d1806106fe 0x44c35f805302be 0x9600388250f86 0x184021c0e30375)) (q (w 0x1d8c01282e70022 0xc1c398882b0556 0xc4434681130d9e 0xbc003800300a6) (w 0x12c1b24011800a 0xc740f08525077a 0xe041bd855d05ee 0x1304202848707be))) (q (q (w 0x96412981530ffa 0x224c05c87b30ee2 0x1c2012c8770fba 0x1f40bb80d3037e) (w 0x12e18886210d1a 0xeac23581b7008d 0x23418a83b105ea 0x7140e082370472)) (q (w 0x7cc12b808b0442 0x18401280630c46 0xdd4155848b028e 0xc1c3a0834302be) (w 0x246408986dd0d7e 0x159402983110c42 0x4401780070006 0x384021803c804b)))))))) (q (q (q (q (q (w 0x21dc3ee88930392 0xc0028011004a 0xf6003802f00a6 0x14440418a5d06a9) (w 0xc5411b857b11a6 0x6fc0a5854d05ea 0x2a5c311825703b2 0xaac01e804b0086)) (q (w 0xc5308011004a 0x1c01783111232 0x4f43114003800a 0xc9c007832102d6) (w 0xe02980050006 0x1f8a002c1eb1729 0x1d0428a836b1436 0x1dc18388c50e22))) (q (q (w 0x20ac0038003041e 0x20b43b183c3005e 0x1cac208838e8023 0x4401583710b0a) (w 0x4600380030072 0xda42a182fd0b69 0xdc41ab848b0f46 0xdaa012c5c1000e)) (q (w 0x1641e180871ab6 0x199c39480250ec6 0x1d0438388b109ae 0x157c18383450e22) (w 0x20b4008801f00c2 0x13d4029802f1056 0x4600380030072 0x34c03e81bf0009)))) (q (q (q (w 0xc44346862102ee 0xc017820f00ee 0xbc1734005800e 0x37c0a98044804b) (w 0x4401083570f66 0x3543c9810110ee 0x7c030802f0072 0x14c0038003004a)) (q (w 0x20c1ef81ac8043 0x2e406f87fd04b2 0x1f7443b87b30dae 0x44c36e86bf00c2) (w 0x14c01783110c42 0x21c03381d88057 0x843b883c30056 0x7c3c980610202))) (q (q (w 0x21dc447802501aa 0xc01c8053005e 0x34a010c011000e 0x96188868d0c42) (w 0xc4448c807511a5 0x35400f80df0106 0xe41ab80a1004a 0x8400880070006)) (q (w 0x2c1e18bb0804b 0x37c03180830136 0xc1c3a0824f010e 0x188408986dd0d7e) (w 0x2c1a005c0070622 0x7640a5847f05ea 0x1400f800b03e6 0x440108025049e))))) (q (q (w 0x1600180070072 0x2e29684ff0601 0x298400580d706e5 0x1c017800500a2) (w 0xcb404440058006 0x1f6c098400b9096 0x211c40f884b0016 0x1c1c18387410e22)) (w 0x1c0178005068a 0x17 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116995521522630702),(1,16644522039),(2,13020643383),(3,1835194),(5,16107651127),(6,1474695),(9,1474699),(11,1474707),(13,657604719695413264),(17,12214255649),(19,123707273224246),(20,119309226369078),(23,15772106807),(24,2031799),(25,128657893703713),(27,1761313),(29,1040449174217056302),(31,47834259308566),(32,63229100048466),(36,12416393351),(39,136904298741913),(41,183),(42,100066766405679),(43,819735406262214710),(46,1532018),(47,12323479010008984838224),(48,14362787926),(50,123709488128120),(52,6899902025021552533650),(53,15704342625),(57,1597611),(60,123159732002961),(64,8486321992266400063513),(73,1558304301452075034),(76,9597706286),(77,9597673518),(78,132506587578414),(80,1187886),(82,517967289300475929),(83,8855446040868395819055),(84,74961665777190733494288471),(85,704545),(86,63227824889878),(87,968382781603332211),(90,62128917282848),(95,819739804778512417),(96,1085493961214615595),(102,11208278063),(103,56630755123222),(104,1630366294610894951),(110,544998783004925981),(124,106394622792134989693247520),(127,128654337196079),(137,428),(140,116561924391106),(144,1008924526581522528),(154,16712081639),(155,12550799517),(156,68010047157495888950247560),(157,1008924524165546080),(158,8523413684433464639535),(170,7181303878),(172,10268762158),(176,10067517486),(182,16175120430),(185,131950657454192),(186,94018043199622),(188,9187564043226314096687),(190,481941788937347119),(197,517967839459205205),(207,1035927981665894446),(208,10335952942),(215,91282164170829999760597030),(216,977347647177023544),(217,84672664100910),(220,103372308198005247086092310),(222,8486322022506594091054),(232,282280555386464868729455443995),(235,9150666027834801258543),(237,7158178967747667476526),(242,255045874817338884519733936134),(247,15705309290),(250,264949393471234821048244518918),(251,12550496302),(253,10067435566),(254,1859771),(255,56630687907854),(258,127006680727599),(260,2028481147634597963871936911130630),(261,1474739),(262,63228093325338),(263,15705333875),(267,136355616325777),(269,1558308698827866138),(270,132506252443793),(280,14429937710),(293,7140002461224194863017067664433184),(296,85219869425751),(305,1013430875457790097),(307,1925234),(310,258938448241304237175183733156194077513816868351262726),(333,6936868843000473018281953585455155),(341,132506252230801),(351,977381185167450166),(352,9187559539076595622088),(353,53332488683552),(369,14021083914120836112413),(375,12322934004627232448526),(383,136905372786883),(387,413),(392,432),(409,131953274781743),(417,420),(418,416),(422,424),(424,7181402194),(426,117661167575174),(429,14021083914121372983325),(436,62129588371516),(438,842270997390508185),(444,63228831531095),(452,34760565381078105991692302),(497,517972787932479526),(504,58827831853085),(505,579425458335449234233570484240),(511,53332488618016),(518,9150404799261513023512),(524,136351522398323),(570,463901001410535438),(582,106394622413788640529014816),(583,4243233078744013266991),(596,463901001343385614),(606,12987624804171660402720),(611,12766160323279558746138),(643,1053965464550211610),(644,102814740168732),(653,190225914232906),(655,13208413748962376736809),(660,58830785011792),(661,13282196226605859799080),(664,193520556703776),(672,3948067150367910387726),(684,203424013377637),(692,7180886042),(695,968354193495605302),(708,14429511795),(725,193521630584864),(727,1666395090622799925),(745,1163291),(782,3481969),(784,3547451),(785,1974318),(808,107212048482320),(833,13651108587333000814642),(838,3547447),(852,1035908187906162790),(854,1080944184179867760),(857,702641815480746012),(863,3514703),(871,3514711),(876,6510215200),(878,3514715),(880,1053922586415644778),(882,16711639221),(884,508965585791721498),(885,3514721),(892,3449191),(893,3481959),(897,2028456387322212241866639072747526),(898,13318999609771288756258),(899,3416427),(900,3481963),(903,6510280736),(906,203417369329699),(913,3449203),(914,1540294300318351382),(935,1630366294208208938),(942,5387097863744825712655),(997,1504261105923530766),(1009,15101198429),(1051,12617949363),(1102,12322934004627232448586),(1113,1540294300385599510),(1121,544997684231667760),(1127,14429593735),(1134,8486466127797655748697),(1141,14429667481),(1151,1008886590141939808),(1156,1540294300385599558),(1160,3449175),(1161,819735405792378934),(1164,3547439),(1171,12550611091),(1192,13208413754460270542886),(1194,8634112177563386011744),(1197,131956428898385),(1200,15033663581),(1229,1657386792460615728),(1256,10335953035),(1257,15101264077),(1258,1117016417008984216),(1281,1540294301392232470),(1285,136901815607472),(1304,648596970684858415),(1310,15101296721),(1312,614085967264501865862003212471),(1313,15101263953),(1334,190222693007386),(1346,1228815),(1353,96768431890447),(1365,63779258589276),(1372,1261591),(1376,72543814282076662012780625),(1403,16174686254),(1417,12617949337),(1418,12147990681),(1432,873796744135131270),(1440,14429937811),(1442,69518621698681120282239015),(1448,193520556769312),(1455,100615448510550),(1459,8486511180284925698087),(1462,1504258906229702670),(1468,1504264404458881038),(1482,1040455773099180166),(1486,1008891537675518010),(1494,1504255606821888014),(1496,183625623142414),(1500,968374534997622918),(1506,123709555376284),(1519,15101141148),(1548,13208337187767973240879),(1550,1117015867252736089),(1566,108203104088588605979025455),(1597,15436513382),(1628,15704948842),(1636,8264843986837359870045),(1637,47153494062834282639663137),(1666,1040455773099180175),(1710,16107602032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577046 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xbfc421817d0139 0x1cc40f88470016 0xe0178003000a 0xafc264848b01b9) (w 0x99c02980270f42 0xc40d8007100a 0x1884171400580a6 0x44c18887410dba)) (q (w 0x20140028815060e 0xc00380270f42 0x18841ad400580a6 0x44c18887410dba) (w 0x9c3d08805060e 0x99c0298003000e 0xbec0a986e88017 0x9c3d088050023))) (q (q (w 0xc0058815102e 0xfc200fc00700a6 0x2c40a801f0182 0xc01387a1100a) (w 0xda200fc00700a6 0x4440a40218936 0x1409a88170016 0x201401387a1003e)) (q (w 0xe02980070006 0xd42002c48b04a1 0x1c14295400787ca 0x6e446e88b28017) (w 0x642008c725068e 0xd1c46e401f8132 0x1e42012c7251166 0xb5c00140279406)))) (q (q (q (w 0xbe18180028057 0xa01cc5e50005 0x574001403d82ca 0x11617880028087) (w 0xa023c1630005 0xbcc001404b860a 0x14602e8002809b 0x2e7202cc9270005)) (q (w 0x2d04001402b8056 0x176284800280b7 0xa031c36d0005 0x400140678dca) (w 0x1be0ed80028003 0xa034c0690005 0x7dc00140718462 0xee01d800280e7))) (q (q (w 0xa03ac1370005 0x484001407783fa 0x18431180f88007 0x1ee03883070dc6) (w 0xd1c34183e50535 0x2034434886b00fb 0xd0c488872300f6 0x1ee038803900c2)) (q (w 0x7c0c680431995 0x3dc0b0815900b2 0x8c05280ad081a 0x1a00fc07100c2) (w 0xcc030801f096a 0x1e038803900f6 0x1c8c003807d10d1 0xcc01183431222))))) (q (q (q (q (w 0x1c4030803900f6 0x15a402e400780a2 0x24c3d4401f8296 0xc4003402390ba) (w 0xc621f8080800f 0x264019ca030d51 0x9c085806f037a 0x184018818d01ee)) (q (w 0x14403881130d9e 0x9e018802680bb 0x6cc0c980f700a2 0x44c02e86cf0136) (w 0x83202ec07100c2 0x52c030806f92c2 0x144038805d0086 0xd840c5826c80bb))) (q (q (w 0x1b7408281010206 0xfc0aa83510d7e 0xde4435811312aa 0x2194406803907ca) (w 0x14443483470f9e 0x18400385c100ba 0x2c4a003c05300e2 0x2c54105403f805e)) (q (w 0x45ef802500c6 0x6340c783db01ee 0x13344e980710342 0x1b82000c4c9000a) (w 0x6340fd801f008e 0x4219841f01ee 0x1b3c030807307ca 0x603880390226)))) (q (q (q (w 0x13340c783b100bd 0xe408986bf00e2 0x60008006800b 0x960228af7033d) (w 0x142198ab90159 0x1840038001004a 0x3572000c05100e2 0x14463d8cb901a2)) (q (w 0x19c0b6834d0e12 0x2d7a000c0010072 0x1607b81230066 0xea000c0530001) (w 0x6028800100e2 0xa72003c24b16cd 0x2a012c255056e 0x11d425481e303da))) (q (q (w 0xee0178a0a8017 0xbe01788370099 0x147c2c8825d03e9 0x16bc254800b0b52) (w 0xf8c1af83430e46 0xd3437d8c3d038e 0x63401a8a308017 0xd4c0574045831e)) (q (w 0x15602a8b9480bb 0x28c40c986d90275 0x16ac47f405f8002 0x2b045a840638d5a) (w 0x21aa039c6eb0a62 0x2540c7407b891e 0x1fe0bc800080fb 0x2063ac83c10a61)))))) (q (q (q (q (q (w 0xf9424882090905 0x1e4408283b906f2 0x9c298877b0f02 0x1bac36e86cf0062) (w 0x1ec43440278226 0x3074054407b901a 0x11c02e408580c2 0x834011405d824a)) (q (w 0x8e08986dd0a0e 0x21e43680a71335 0x258404880b50d59 0xe03c8003031e) (w 0x4a044c0670025 0x21a01dc3330076 0xc1c3758711097a 0x256c02f803b0226))) (q (q (w 0xe40f780010006 0x22c1d7403b91d6 0x85c25e876906fe 0xcfc08986bf0dd6) (w 0x14c01d813d00fe 0xe40f78001041e 0x6bc436403b91d6 0x1bac4b083ff000e)) (q (w 0x256c18889190226 0x12c04481d6800f 0xc4ad805f000e 0x14c01d88eb0002) (w 0x2445a282a08007 0x63c15980f700ae 0x14c1268317031a 0x1d743e5801a800f)))) (q (q (q (w 0x1afc0f7808911fe 0x1a3400180070226 0x401d80390622 0xd2c1f581f48037) (w 0x943a7851f0082 0x21a44aa887107c6 0x12f4432880d16ce 0x1c1c00180070036)) (q (w 0xd14375868d0df2 0xec08983110686 0xe40f7800100a6 0x18a001c05b11d6) (w 0x6e18386e313a2 0x6c4ad86d9010d 0x6e0f783070e22 0x1a341078055000d))) (q (q (w 0x1e00080530622 0x83c02980550001 0x1d742a086a8804b 0x224246403b9226) (w 0x1ec018808100d2 0x6c00380250076 0xc03083070dc6 0xe40f7800100a6)) (q (w 0x83c02a807a8037 0x96000805300c2 0x94039807f004d 0x30c02c80850ab2) (w 0x44c1a187230036 0xe4107800300c2 0x1f4022400380a6 0xe00080030012))))) (q (q (q (q (w 0xac00f803900d5 0xf041f940098006 0x141c1ff80af067e 0x494467803912c2) (w 0x52c029800100ba 0x2400180470086 0x258401c80228013 0xc0a580430012)) (q (w 0x21403380168007 0x2601b8053017e 0x6340c780350199 0x22421e81b8802f) (w 0x341403d8033015a 0x1b3c004810b002e 0x401c820f0226 0x3dc055803700a6))) (q (q (w 0xc0c6818f006a 0x52c021806e8013 0xe00180ab0012 0x2f1426483d70581) (w 0x440568433099a 0x1b3c5ef8355027a 0x1aca004c0610226 0x5cc08f86e10042)) (q (w 0xbd402582ab0012 0x274459880ff009a 0xd407b80530002 0x83c001818d031e) (w 0xbc00940098072 0x63401a8a3100da 0x260048001031e 0x1b8420c8aab02e5)))) (q (q (q (w 0x98c4e880070916 0x16401c804f007e 0xc0c7818d006a 0x28c2003c00911d6) (w 0x24003803f0026 0x40c6818f006a 0xf400f86e08003 0x19c0064007808e)) (q (w 0x260008039000e 0xa405687031211 0x1c5424584c90866 0x15641f2821b041a) (w 0xd0c36786dd0e46 0xfe402980610226 0x2f7c0a589d50232 0x7400480430006))) (q (q (w 0x16240008039000e 0x260008039000e 0x11a407a80490281 0x4440c8802d0272) (w 0x2401f8039000e 0x402380430006 0xe007800180a2 0x2003c32b0001)) (q (w 0xc840004009864a 0x3e1978000801b 0x2008c0150001 0x1f1c00040138032) (w 0x5e41e8000802b 0x44001801302e9 0xc14a813c8033 0x20e200dc077001a))))))) (q (q (q (q (q (w 0x122c5bc8bb1147a 0xf9408983510d7e 0x6c2b7883500a2 0xe4423837f0d5a) (w 0x4400980030002 0x44c3758062803b 0x7e00980030022 0x44c36e85d30435)) (q (w 0x6c2b7883500a2 0x211c1bf801d0106 0x4c00180010072 0x8dc4cd401b8022) (w 0x19441e18bb11526 0xd3435f861d0142 0xe4423801b0226 0xc00c80010d5a))) (q (q (w 0x79200cc0130022 0x20c047819101ee 0x1afc00f80ab05de 0x210c35688390226) (w 0x400b80150032 0x6e00980030022 0x1d415981b11789 0x230a00ec00f062e)) (q (w 0x7411b8475074e 0x1ab441a806512a2 0x71c1a186f90036 0xc00080191086) (w 0x11d200ec0130022 0x14200fcb6d0ad6 0x20c0c880f71406 0x1ab400e8c19003e)))) (q (q (q (w 0x1be408986cf0d7e 0x4c00c88430686 0x7600080030022 0x10cc5428a4316d9) (w 0x20d4028800506f2 0x1b3c00e856f1012 0x210c00d81130d7e 0x4c00180110032)) (q (w 0x131c06740058002 0x5840d080f70296 0xec41e188390ca2 0x14a435f86dd113a) (w 0x211c41a811306fe 0x210c002803900e2 0x400186ad0032 0x812002c0110026))) (q (q (w 0x3400082ff1482 0x1e004800f000e 0xd4424381d10585 0x1e44218cc90712) (w 0x1b740558835000e 0x19445d883b30772 0xdfc08986bf175a 0x20e40028039108e)) (q (w 0xc0088015002e 0x1c3a003c0010026 0x260008839087a 0x12dc1a883e500a1) (w 0x210c17f88530012 0x1afc5d8800703fe 0xe4423837f0226 0x1e0008839000a))))) (q (q (q (w 0x52c0218cc914d9 0x1b740038083031e 0x4401c88470226 0x1e00080130006) (w 0x3403b80030279 0x1594269800a8013 0x1afc1bf83af0696 0x2ee400488430226)) (q (w 0x1401c88470ade 0x440008017002a 0x2602880030026 0x1441f287e306a1) (w 0x2ec41d88009106a 0xe442381130d7e 0x146a004c001000e 0x1d7410e818f0916))) (q (w 0x1b7400380090106 0xe4423837f0226 0x4c0018011000a 0x286230002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h31 h39 h45 h55 h59 h61 h62 h79 h80 h84 h86 h95 h96 h109 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4031,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1065,(R u34 Z2131 34),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z4148,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u18 Z1303 18),(R u45 Z2285 45),Z3561⟩,⟨Z522,(R Z1521 u32 32),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R Z721 u80 80),(R u45 (R u39 Z1867 39) 45),(R (R Z2909 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨Z361,(R (R Z1366 u31 31) u59 59),(R u62 Z2345 62),Z3613⟩,⟨Z554,(R u98 (R u65 Z1689 65) 98),Z2664,Z3835⟩,⟨(R (R Z802 u15 15) u32 32),(R u98 Z1950 98),(R u125 Z2957 125),Z3944⟩⟩,⟨⟨⟨Z139,Z4091,Z139,Z139⟩,Z1192,Z2231,Z3434⟩,⟨(R Z405 u80 80),Z1414,(R Z2460 u47 47),Z3688⟩,⟨(R Z612 u80 80),(R u39 Z1751 39),Z2719,Z3873⟩,⟨Z922,(R u39 Z2020 39),Z3071,Z3984⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4121,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1260,Z2257,Z3498⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),Z2539,Z3756⟩,⟨Z652,(R u34 Z1810 34),(R (R Z2804 u86 86) u126 126),Z3901⟩,⟨(R u18 Z981 18),Z2067,(R u127 (R u125 Z3161 125) 127),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1075,(R u98 Z2152 98),(R u63 Z3272 63)⟩,⟨⟨(R u39 Z307 39),Z4154,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1323 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3577⟩,⟨(R Z534 u15 15),(R u96 Z1538 96),Z2636,Z3806⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1906 34),Z2920,Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1161,(R (R Z2217 u111 111) u123 123),Z3352⟩,⟨Z378,(R Z1388 u95 95),(R (R Z2376 u109 109) u126 126),Z3635⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),Z2671,Z3847⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u62 Z2966 62),Z3950⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,(R u96 Z1217 96),Z2239,Z3456⟩,⟨(R u1 Z420 1),(R u96 Z1426 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3718⟩,⟨(R Z617 u80 80),(R u39 Z1764 39),(R (R Z2726 u55 55) u61 61),Z3877⟩,⟨Z937,Z2030,(R Z3092 u59 59),Z3992⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4135,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1267,Z2262,Z3521⟩,⟨Z472,(R u125 Z1480 125),(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨Z671,(R u98 Z1827 98),Z2873,Z3909⟩,⟨Z1025,Z2080,(R u62 Z3188 62),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),(R u98 Z2160 98),Z3323⟩,⟨⟨(R u79 Z328 79),Z4159,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1331 82),(R u62 (R u45 Z2332 45) 62),Z3586⟩,⟨(R u79 Z543 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3392⟩,⟨Z386,(R (R Z1393 u95 95) u123 123),Z2435,Z3644⟩,⟨Z571,(R u98 Z1735 98),Z2681,Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,(R u62 Z2977 62),Z3955⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4099,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1235,Z2243,Z3473⟩,⟨(R u1 Z426 1),Z1436,Z2488,Z3724⟩,⟨(R u45 Z627 45),Z1780,Z2753,Z3883⟩,⟨Z961,Z2053,Z3111,Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4139,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1283,Z2268,Z3538⟩,⟨Z497,(R u125 Z1493 125),(R u98 (R u82 Z2586 82) 98),Z3771⟩,⟨Z695,(R u98 Z1837 98),(R Z2883 u55 55),Z3913⟩,⟨Z1037,Z2094,(R u62 Z3196 62),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2172,Z3328⟩,⟨⟨(R u79 Z340 79),Z4165,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1349,(R u62 (R u45 Z2337 45) 62),Z3594⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),Z2653,Z3830⟩,⟨Z792,(R u98 Z1943 98),(R u125 Z2944 125),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1185,Z2227,Z3418⟩,⟨(R Z400 u80 80),Z1402,Z2453,Z3682⟩,⟨Z589,(R u98 Z1740 98),(R Z2699 u84 84),Z3862⟩,⟨(R u82 Z903 82),(R u39 Z2016 39),Z2995,Z3959⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4117,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1247,Z2253,Z3491⟩,⟨(R u65 Z443 65),Z1453,Z2513,Z3737⟩,⟨(R u79 Z645 79),Z1799,(R u62 Z2767 62),Z3895⟩,⟨(R Z966 u84 84),(R Z2059 u103 103),(R (R Z3119 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4144,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u18 Z1290 18),Z2273,Z3543⟩,⟨Z515,(R u62 Z1509 62),Z2598,Z3787⟩,⟨Z716,Z1852,Z2901,Z3918⟩,⟨Z1044,Z2117,(R u62 (R Z3200 u61 61) 62),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4032,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1070 u86 86),(R u34 Z2134 34),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z300,Z4149,Z300,Z300⟩,(R u82 Z1316 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3572⟩,⟨Z528,(R u96 Z1527 96),Z2623,Z3799⟩,⟨Z722,(R u39 Z1868 39),(R (R Z2910 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨Z362,(R (R Z1367 u31 31) u59 59),(R u62 Z2348 62),Z3620⟩,⟨(R u79 Z555 79),(R u98 (R u65 Z1692 65) 98),Z2665,Z3837⟩,⟨Z830,(R u39 Z1959 39),Z2958,Z3945⟩⟩,⟨⟨⟨Z146,Z4092,Z146,Z146⟩,Z1198,Z2233,Z3437⟩,⟨Z406,(R Z1415 u32 32),Z2472,Z3697⟩,⟨(R Z613 u80 80),(R u39 Z1752 39),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z926,(R u39 Z2021 39),Z3085,Z3985⟩⟩,⟨⟨⟨Z218,Z4122,Z218,Z218⟩,Z1262,Z2258,Z3505⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),Z2541,Z3758⟩,⟨(R u79 Z656 79),(R u34 Z1811 34),(R (R Z2805 u86 86) u126 126),Z3902⟩,⟨(R u18 Z983 18),(R u45 Z2070 45),(R u127 (R u125 Z3163 125) 127),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R u98 Z2154 98),Z3317⟩,⟨⟨(R u39 Z310 39),Z4155,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1325 82),Z2329,Z3578⟩,⟨(R u79 Z539 79),(R (R Z1551 u86 86) u126 126),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1910 34),Z2921,Z3931⟩⟩,⟨⟨⟨Z113,Z4060,Z113,Z113⟩,Z1167,(R Z2218 u111 111),Z3353⟩,⟨Z382,(R (R Z1389 u95 95) u123 123),(R (R Z2378 u109 109) u126 126),Z3637⟩,⟨Z562,(R u98 Z1730 98),Z2673,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2969,Z3952⟩⟩,⟨⟨⟨Z160,Z4096,Z160,Z160⟩,Z1218,Z2240,Z3458⟩,⟨(R u1 Z421 1),(R u96 Z1427 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3719⟩,⟨Z618,(R u39 Z1765 39),(R u125 Z2731 125),Z3880⟩,⟨Z938,Z2031,(R Z3093 u59 59),Z3995⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4136,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,Z2265,Z3524⟩,⟨(R Z484 u2 2),(R u125 Z1482 125),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨Z674,(R u98 Z1828 98),Z2878,Z3910⟩,⟨Z1026,(R u45 Z2083 45),(R u62 Z3189 62),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),(R u98 Z2161 98),Z3324⟩,⟨⟨Z329,Z4160,Z329,Z329⟩,(R u82 Z1332 82),(R u45 Z2333 45),Z3589⟩,⟨(R u79 Z544 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2646 u119 119) u123 123),Z3827⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1180 u95 95) u119 119),Z2223,Z3399⟩,⟨Z389,Z1394,Z2446,Z3649⟩,⟨Z572,(R u98 Z1736 98),Z2690,Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2013 39),(R u62 Z2978 62),Z3956⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4100,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1236,Z2249,Z3475⟩,⟨(R u65 Z434 65),(R u96 Z1439 96),Z2499,Z3725⟩,⟨(R u45 Z628 45),Z1792,(R u62 Z2755 62),Z3884⟩,⟨Z962,Z2054,Z3113,Z4002⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4141,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1285,Z2269,Z3539⟩,⟨(R Z509 u66 66),(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨Z703,(R u98 Z1838 98),(R Z2884 u55 55),Z3914⟩,⟨Z1038,Z2106,(R u62 Z3197 62),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4048,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1135,Z2185,Z3333⟩,⟨(R u79 Z343 79),Z1355,(R u62 (R u45 Z2339 45) 62),Z3595⟩,⟨Z548,(R u34 (R u1 Z1666 1) 34),Z2654,Z3831⟩,⟨Z795,(R u98 Z1944 98),(R u125 Z2945 125),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1186,Z2228,Z3422⟩,⟨(R Z401 u80 80),Z1403,(R Z2456 u47 47),Z3683⟩,⟨Z590,(R u98 Z1742 98),Z2700,Z3863⟩,⟨(R u82 Z914 82),(R u39 Z2017 39),Z3007,Z3981⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4118,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,Z2254,Z3493⟩,⟨(R u65 Z446 65),Z1455,Z2525,Z3738⟩,⟨(R u79 Z646 79),(R u34 Z1800 34),(R u62 Z2768 62),Z3896⟩,⟨(R Z967 u84 84),(R Z2060 u103 103),(R (R Z3120 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨Z275,Z4145,Z275,Z275⟩,(R u18 Z1293 18),Z2275,Z3553⟩,⟨Z516,(R u62 Z1510 62),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R Z718 u80 80),(R u45 (R u39 Z1854 39) 45),Z2904,Z3920⟩,⟨Z1046,(R u34 Z2119 34),(R u62 (R Z3201 u61 61) 62),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4034,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1072 u86 86),(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨(R u39 Z304 39),Z4150,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u82 Z1319 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3574⟩,⟨Z532,(R u96 Z1529 96),Z2624,Z3800⟩,⟨(R Z723 u80 80),(R (R Z1900 u103 103) u109 109),(R Z2911 u128 128),Z3926⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4057,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),Z2200,Z3343⟩,⟨Z373,Z1370,Z2368,Z3632⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1694 65) 98),Z2667,Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1962 39),(R Z2962 u123 123),Z3947⟩⟩,⟨⟨⟨Z150,Z4093,Z150,Z150⟩,Z1201,Z2235,Z3439⟩,⟨(R u1 Z414 1),(R u96 Z1421 96),(R (R Z2482 u111 111) u128 128),Z3706⟩,⟨(R Z614 u80 80),(R u39 Z1753 39),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z934,Z2025,Z3086,Z3986⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4133,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1264,Z2259,Z3506⟩,⟨Z460,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u79 Z658 79),Z1824,Z2859,Z3905⟩,⟨(R u18 Z985 18),(R u45 Z2076 45),(R u127 (R u125 Z3165 125) 127),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),(R u98 Z2157 98),Z3318⟩,⟨⟨(R u39 Z316 39),Z4156,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u82 Z1328 82),(R u45 Z2330 45),Z3579⟩,⟨Z541,(R u96 Z1643 96),(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1916 34),Z2922,Z3932⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4061,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3368⟩,⟨Z383,(R (R Z1390 u95 95) u123 123),(R (R Z2379 u109 109) u126 126),Z3639⟩,⟨Z565,(R u98 Z1731 98),Z2678,Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u62 Z2971 62),Z3953⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4097,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u96 Z1228 96),Z2241,Z3469⟩,⟨(R u1 Z423 1),(R u96 Z1432 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3721⟩,⟨Z624,Z1766,(R u125 Z2744 125),Z3881⟩,⟨Z941,Z2051,(R Z3094 u59 59),Z3996⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,Z2266,Z3525⟩,⟨Z486,(R u125 Z1483 125),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨Z679,(R u98 Z1829 98),(R Z2880 u55 55),Z3911⟩,⟨Z1027,Z2088,(R u62 Z3190 62),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4045,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1093 18),Z2166,Z3325⟩,⟨⟨(R u79 Z331 79),Z4162,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1341,(R u62 (R u45 Z2335 45) 62),Z3591⟩,⟨(R u79 Z545 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2647,Z3828⟩,⟨Z788,(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),Z2224,Z3412⟩,⟨Z391,Z1397,Z2448,Z3654⟩,⟨Z584,(R u98 Z1737 98),(R Z2696 u84 84),Z3860⟩,⟨(R u18 Z894 18),(R u39 Z2014 39),Z2989,Z3957⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4115,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1239,Z2250,Z3488⟩,⟨(R u65 Z437 65),(R Z1444 u84 84),Z2511,Z3733⟩,⟨(R u45 Z637 45),(R Z1794 u103 103),(R u62 Z2761 62),Z3885⟩,⟨Z963,Z2055,Z3117,Z4003⟩⟩,⟨⟨⟨Z249,Z4142,Z249,Z249⟩,Z1286,Z2270,Z3540⟩,⟨(R Z510 u66 66),Z1500,Z2594,Z3774⟩,⟨Z704,(R u98 Z1839 98),Z2897,Z3915⟩,⟨Z1039,(R Z2112 u109 109),(R u62 (R Z3198 u61 61) 62),Z4025⟩⟩⟩,⟨⟨⟨⟨Z88,Z4051,Z88,Z88⟩,(R Z1150 u31 31),(R (R Z2191 u47 47) u59 59),Z3335⟩,⟨(R Z349 u103 103),(R (R Z1363 u31 31) u59 59),(R u62 Z2341 62),Z3596⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1668 1) 34),Z2655,Z3832⟩,⟨(R (R Z798 u15 15) u32 32),(R u98 Z1948 98),(R u125 Z2955 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2229,Z3427⟩,⟨(R Z403 u80 80),Z1404,(R Z2458 u47 47),Z3684⟩,⟨Z599,(R u98 (R Z1745 u66 66) 98),Z2706,Z3866⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R u39 Z2018 39),(R Z3016 u126 126),Z3982⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4119,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1251,Z2255,Z3495⟩,⟨(R u65 Z447 65),Z1464,Z2537,Z3739⟩,⟨(R u79 Z647 79),(R u34 Z1801 34),Z2776,Z3899⟩,⟨(R u18 Z971 18),Z2064,(R (R Z3122 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨Z282,Z4146,Z282,Z282⟩,(R u18 Z1297 18),(R u45 Z2281 45),Z3559⟩,⟨Z520,(R u62 Z1519 62),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨(R Z719 u80 80),(R u39 Z1855 39),(R (R Z2906 u119 119) u128 128),Z3921⟩,⟨Z1063,(R u34 Z2125 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1074 u86 86),(R u98 Z2148 98),(R u63 Z3270 63)⟩,⟨⟨Z306,Z4153,Z306,Z306⟩,(R u82 Z1322 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3575⟩,⟨(R Z533 u15 15),Z1532,Z2630,Z3803⟩,⟨(R u79 Z761 79),Z1905,Z2912,Z3927⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1158,Z2205,Z3349⟩,⟨Z377,Z1381,Z2370,Z3633⟩,⟨(R u79 Z557 79),(R u98 (R u65 Z1695 65) 98),Z2670,Z3842⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1965 39),Z2965,Z3948⟩⟩,⟨⟨⟨Z158,Z4094,Z158,Z158⟩,(R u96 Z1216 96),Z2236,Z3451⟩,⟨(R u1 Z417 1),Z1424,(R (R Z2483 u80 80) u111 111),Z3716⟩,⟨(R Z616 u80 80),(R u39 Z1763 39),(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨Z935,Z2028,Z3087,Z3990⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4134,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1265,Z2261,Z3517⟩,⟨Z471,Z1479,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R Z669 u109 109),(R u98 Z1826 98),Z2871,Z3907⟩,⟨Z1023,(R u45 Z2077 45),(R (R u125 (R Z3175 u109 109) 125) u126 126),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1083 18),(R u98 Z2158 98),Z3319⟩,⟨⟨(R u39 Z319 39),Z4158,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1329 82),(R u45 Z2331 45),Z3582⟩,⟨Z542,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z2644 u123 123),Z3823⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3380⟩,⟨Z385,(R (R Z1392 u95 95) u123 123),(R (R Z2380 u109 109) u126 126),Z3641⟩,⟨Z569,(R u98 Z1732 98),Z2679,Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u62 Z2972 62),Z3954⟩⟩,⟨⟨⟨Z172,Z4098,Z172,Z172⟩,(R (R Z1231 u84 84) u86 86),Z2242,Z3471⟩,⟨(R u1 Z424 1),(R u96 Z1433 96),(R (R Z2487 u80 80) u128 128),Z3722⟩,⟨(R u45 Z625 45),Z1770,(R Z2749 u119 119),Z3882⟩,⟨Z960,Z2052,(R Z3096 u59 59),Z3999⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1282,Z2267,Z3536⟩,⟨Z491,(R u125 Z1492 125),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨Z694,(R u98 Z1836 98),(R Z2881 u55 55),Z3912⟩,⟨Z1032,Z2093,(R u62 Z3194 62),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),Z2170,Z3327⟩,⟨⟨(R u79 Z334 79),Z4163,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1344,(R u45 Z2336 45),Z3593⟩,⟨Z546,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2652,Z3829⟩,⟨Z790,(R u98 Z1942 98),(R u125 Z2943 125),Z3937⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2226,Z3415⟩,⟨Z398,Z1398,Z2450,Z3680⟩,⟨Z588,(R u98 Z1739 98),(R Z2697 u84 84),Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2015 39),Z2994,Z3958⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,Z1242,Z2252,Z3489⟩,⟨(R u65 Z440 65),Z1447,Z2512,Z3735⟩,⟨(R u45 Z638 45),(R Z1795 u103 103),(R u62 Z2762 62),Z3886⟩,⟨(R Z964 u84 84),Z2057,(R (R Z3118 u123 123) u128 128),Z4004⟩⟩,⟨⟨⟨Z261,Z4143,Z261,Z261⟩,Z1288,Z2271,Z3542⟩,⟨Z512,(R u62 Z1507 62),Z2597,Z3786⟩,⟨Z707,(R u98 Z1840 98),Z2898,Z3916⟩,⟨Z1043,(R Z2115 u109 109),(R u62 (R Z3199 u61 61) 62),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨Z353,(R (R Z1364 u31 31) u59 59),(R u62 Z2343 62),Z3604⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1669 1) 34),Z2656,Z3833⟩,⟨(R (R Z801 u15 15) u32 32),(R u98 Z1949 98),(R u125 Z2956 125),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2230,Z3432⟩,⟨(R Z404 u80 80),Z1410,(R Z2459 u47 47),Z3686⟩,⟨Z611,Z1746,Z2710,Z3868⟩,⟨Z917,(R u39 Z2019 39),(R Z3017 u126 126),Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4120,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1259,Z2256,Z3496⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),Z2538,Z3741⟩,⟨Z650,(R u34 Z1802 34),Z2782,Z3900⟩,⟨(R u18 Z972 18),(R u45 Z2065 45),(R Z3123 u128 128),Z4008⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4147,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u18 Z1299 18),(R u45 Z2283 45),Z3560⟩,⟨Z521,(R u62 Z1520 62),(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨(R Z720 u80 80),(R u45 (R u39 Z1866 39) 45),(R (R Z2907 u119 119) u128 128),Z3922⟩,⟨Z1064,(R u34 Z2128 34),(R u63 (R u62 Z3265 62) 63),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
