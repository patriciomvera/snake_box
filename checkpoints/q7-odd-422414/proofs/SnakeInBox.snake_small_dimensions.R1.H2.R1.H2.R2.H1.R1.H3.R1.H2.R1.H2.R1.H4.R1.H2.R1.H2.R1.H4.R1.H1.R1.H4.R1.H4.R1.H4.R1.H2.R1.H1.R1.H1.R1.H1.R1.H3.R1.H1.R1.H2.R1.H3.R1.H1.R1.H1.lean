import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816283967642) (lf 1135041812513849524) (lf 141838208024582)) (node (lf 118209782145159) (lf 120410416455883) (lf 3424567) (lf 118209782145159)) (node (lf 12416524455) (lf 66526426882073) (lf 3424633) (lf 12416524455)) (node (lf 11289920813158069854226) (lf 136905372803303) (lf 133054732320846) (lf 11289920813158069854226))) (node (node (lf 110511187435657) (lf 851282596235411612) (lf 2072701) (lf 110511187435657)) (node (lf 120409073868939) (lf 12322848423038629232654) (lf 3293509) (lf 120409073868939)) (node (lf 102816082649227) (lf 12765570287955624935450) (lf 113259361976336) (lf 102816082649227)) (node (lf 12416622771) (lf 7584194637) (lf 133056342933606) (lf 12416622771))) (node (node (lf 43433863553039) (lf 56630151028807) (lf 8658067569) (lf 43433863553039)) (node (lf 2214797329) (lf 119861130461395) (lf 3514795) (lf 2214797329)) (node (lf 8707709976289488486540) (lf 139103053652125) (lf 1277980) (lf 8707709976289488486540)) (node (lf 101167352135830) (lf 13577380161132188991536) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 5570224147) (lf 729161) (lf 3178785) (lf 5570224147)) (node (lf 100616656707719) (lf 48934106587159) (lf 3244397) (lf 100616656707719)) (node (lf 3288670225) (lf 1612345848116297766) (lf 126456051843126) (lf 3288670225)) (node (lf 833265998702641304) (lf 1099011914909499570) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 4764852231) (lf 4094124061) (lf 13872528070710125199448) (lf 4764852231)) (node (lf 7969822186296669536392) (lf 1679437) (lf 3473723) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 136903762043081) (lf 3391869) (lf 15637881001)) (node (lf 133603213615283) (lf 136905372803241) (lf 126458199326806) (lf 133603213615283))) (node (node (lf 2885902347) (lf 4094042145) (lf 14020102025498287898684) (lf 2885902347)) (node (lf 846763051944411276) (lf 1728595) (lf 3490127) (lf 846763051944411276)) (node (lf 1417261) (lf 120410684874907) (lf 126453501706256) (lf 1417261)) (node (lf 16443187381) (lf 139104396091565) (lf 138555109113976) (lf 16443187381))) (node (node (lf 9731956871) (lf 12027736546106405347334) (lf 1056881) (lf 9731956871)) (node (lf 1482921) (lf 6241820755) (lf 3424615) (lf 1482921)) (node (lf 25841409253391) (lf 1135028616763637916) (lf 138548935098396) (lf 25841409253391)) (node (lf 3825655861) (lf 132506990739632) (lf 3825655861) (lf 3825655861))) (node (node (lf 116560313417877) (lf 15638143177) (lf 3260709) (lf 116560313417877)) (node (lf 127005875364007) (lf 12617996333166656798742) (lf 3457393) (lf 127005875364007)) (node (lf 132503030833297) (lf 128108608643271) (lf 113262180548666) (lf 132503030833297)) (node (lf 32439015923739) (lf 13724918087124272185396) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 11208302727) (lf 8389107757) (lf 136905641238745) (lf 11208302727)) (node (lf 50031738707979) (lf 893005) (lf 3350935) (lf 50031738707979)) (node (lf 32438747504683) (lf 136903761928345) (lf 3408255) (lf 32438747504683)) (node (lf 133053122248883) (lf 7315480619) (lf 133055537627226) (lf 133053122248883))) (node (node (lf 13624270987) (lf 1441222253529661472) (lf 139104597410012) (lf 13624270987)) (node (lf 10335993998) (lf 63227623530515) (lf 3539287) (lf 10335993998)) (node (lf 11879686315) (lf 120960977551514) (lf 100065759117336) (lf 11879686315)) (node (lf 30239992635415) (lf 1974447) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 13892706443) (lf 127008023044231) (lf 3293443) (lf 13892706443)) (node (lf 30239724216359) (lf 14564368595) (lf 3342697) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 1859683) (lf 126455514972206) (lf 1360112928808026126)) (node (lf 66524279136281) (lf 1666395641519816754) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 47832446984199) (lf 1663051) (lf 3408175) (lf 47832446984199)) (node (lf 1384489) (lf 118211661586583) (lf 3473779) (lf 1384489)) (node (lf 32439284441139) (lf 1044962122311188646) (lf 131953878499386) (lf 32439284441139)) (node (lf 1414162721943142426) (lf 136905641320661) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 13355835527) (lf 103916399599773) (lf 136905574121656) (lf 13355835527)) (node (lf 102814874558603) (lf 14832738445) (lf 3522881) (lf 102814874558603)) (node (lf 3959808043) (lf 51133398212635) (lf 3539327) (lf 3959808043)) (node (lf 7852171315) (lf 199018852991018) (lf 1982578) (lf 7852171315))) (node (node (lf 95117487743115) (lf 1745097) (lf 1139544861982818492) (lf 95117487743115)) (node (lf 1228942) (lf 63228026183699) (lf 3473755) (lf 1228942)) (node (lf 12685025453) (lf 139103053766869) (lf 136349643374616) (lf 12685025453)) (node (lf 1396146124410372118) (lf 131956832059566) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 792713258540826760) (lf 1646665) (lf 3482023) (lf 792713258540826760)) (node (lf 56628003266567) (lf 16443449557) (lf 3457387) (lf 56628003266567)) (node (lf 3288719377) (lf 1982691) (lf 102266795671606) (lf 3288719377)) (node (lf 136901614297257) (lf 133605898215603) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 118207768879239) (lf 50033081278475) (lf 3162419) (lf 118207768879239)) (node (lf 3825606697) (lf 118211594469526) (lf 3309941) (lf 3825606697)) (node (lf 32439284424723) (lf 66527500755017) (lf 119860592590926) (lf 32439284424723)) (node (lf 103366643826858) (lf 139104933028053) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 1135043461982617780) (lf 1138823)) (node (lf 963870386017198214) (lf 120410282221707) (lf 3473719) (lf 963870386017198214)) (node (lf 15637749927) (lf 12691900403601361141784) (lf 3449251) (lf 15637749927)) (node (lf 11289920815357093109778) (lf 136904835915977) (lf 136353267253326) (lf 11289920815357093109778))) (node (node (lf 900812294652502150) (lf 1135011022027194524) (lf 14020102025498824900700) (lf 900812294652502150)) (node (lf 981886983818403978) (lf 13893197967) (lf 3342663) (lf 981886983818403978)) (node (lf 102266259734699) (lf 12765570287405265141786) (lf 117657408552976) (lf 102266259734699)) (node (lf 12685058227) (lf 7584194605) (lf 136354877866086) (lf 12685058227))) (node (node (lf 43433863536651) (lf 56630687948871) (lf 1056893) (lf 43433863536651)) (node (lf 1297054836503805968) (lf 133055269994707) (lf 3162467) (lf 1297054836503805968)) (node (lf 1433647) (lf 1135028616763703500) (lf 126454307012636) (lf 1433647)) (node (lf 101167352037526) (lf 16175177961) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3422773267) (lf 860233) (lf 3244321) (lf 3422773267)) (node (lf 127005875314855) (lf 47834326425623) (lf 3342701) (lf 127005875314855)) (node (lf 7583703081) (lf 1612345848116068390) (lf 131953610063926) (lf 7583703081)) (node (lf 1116994424494424216) (lf 133605831098546) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 2617434119) (lf 8389107771) (lf 13872528070710125199416) (lf 2617434119)) (node (lf 1269787) (lf 630859) (lf 3506491) (lf 1269787)) (node (lf 15637749897) (lf 119311441666201) (lf 3416479) (lf 15637749897)) (node (lf 133603213631667) (lf 136904835670185) (lf 1785946) (lf 133603213631667))) (node (node (lf 5033385995) (lf 3825606689) (lf 139104664527069) (lf 5033385995)) (node (lf 990895282651873420) (lf 50033618231379) (lf 3424599) (lf 990895282651873420)) (node (lf 4094009387) (lf 120960977617098) (lf 131951059927056) (lf 4094009387)) (node (lf 16443220149) (lf 131957301805228) (lf 16443220149) (lf 16443220149))) (node (node (lf 11745239183) (lf 127008023060679) (lf 3162371) (lf 11745239183)) (node (lf 1482925) (lf 7852433491) (lf 3457383) (lf 1482925)) (node (lf 1360113478899417126) (lf 6376087639) (lf 117659421818926) (lf 1360113478899417126)) (node (lf 3825655849) (lf 1990771) (lf 3825655849) (lf 3825655849))) (node (node (lf 1237015) (lf 14564270217) (lf 3309861) (lf 1237015)) (node (lf 127005875298439) (lf 12617996332616565440534) (lf 3482023) (lf 127005875298439)) (node (lf 132503030800529) (lf 15638257863) (lf 119859250413626) (lf 132503030800529)) (node (lf 1414163272303001642) (lf 13724936101522781667380) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 13355786375) (lf 8389107741) (lf 136905641238713) (lf 13355786375)) (node (lf 10537361547) (lf 14832738507) (lf 3375425) (lf 10537361547)) (node (lf 3154485291) (lf 977398781112287384) (lf 3441023) (lf 3154485291)) (node (lf 133053390684339) (lf 6644391979) (lf 138553095848026) (lf 133053390684339))) (node (node (lf 11476885643) (lf 1441222253261226016) (lf 139104597409980) (lf 11476885643)) (node (lf 10335993998) (lf 63228026216531) (lf 3178841) (lf 10335993998)) (node (lf 12684992683) (lf 120410617757850) (lf 102264782405656) (lf 12684992683)) (node (lf 1396146674501828646) (lf 1892559) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 11745222791) (lf 963883583378350214) (lf 3326211) (lf 11745222791)) (node (lf 56628003282983) (lf 14832804051) (lf 3359083) (lf 56628003282983)) (node (lf 1450033) (lf 7718363235) (lf 131953073193006) (lf 1450033)) (node (lf 8120639541) (lf 1666395641519685682) (lf 8120639541) (lf 8120639541))) (node (node (lf 10268893319) (lf 50033081294923) (lf 3440943) (lf 10268893319)) (node (lf 3288670247) (lf 118761685926086) (lf 3506547) (lf 3288670247)) (node (lf 63225610018867) (lf 1908841) (lf 136351925076026) (lf 63225610018867)) (node (lf 103916399648939) (lf 136905641320629) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 11208417415) (lf 139100906021037) (lf 136905573990584) (lf 11208417415)) (node (lf 12550627467) (lf 15906480269) (lf 3547567) (lf 12550627467)) (node (lf 3154468875) (lf 50033349713947) (lf 85771570872336) (lf 3154468875)) (node (lf 4094107701) (lf 199018181902378) (lf 2031736) (lf 4094107701))) (node (node (lf 95118293049483) (lf 1745101) (lf 1139544861982818492) (lf 95118293049483)) (node (lf 10335993998) (lf 133605092925651) (lf 3490139) (lf 10335993998)) (node (lf 12684992653) (lf 139103053766861) (lf 100066027552796) (lf 12684992653)) (node (lf 101717107957911) (lf 1974385) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 96766755192972) (lf 598087) (lf 3514795) (lf 96766755192972)) (node (lf 56628540137479) (lf 16443482325) (lf 3506539) (lf 56628540137479)) (node (lf 7583703087) (lf 1892455) (lf 113261912113206) (lf 7583703087)) (node (lf 136901614297241) (lf 134156727894226) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12282159239) (lf 5302214667) (lf 3277107) (lf 12282159239)) (node (lf 7046832169) (lf 1777753) (lf 3342709) (lf 7046832169)) (node (lf 63225878470707) (lf 66528037642313) (lf 1687630) (lf 63225878470707)) (node (lf 103366643826842) (lf 139104933028021) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1130630) (lf 4094124085) (lf 2039929) (lf 1130630)) (node (lf 101715094462613) (lf 113263389532298) (lf 3522871) (lf 101715094462613)) (node (lf 12416589993) (lf 136903762043093) (lf 3187075) (lf 12416589993)) (node (lf 102816619602099) (lf 136904835915945) (lf 138552290541646) (lf 102816619602099))) (node (node (lf 1812062219) (lf 4094107697) (lf 14020102025498824900668) (lf 1812062219)) (node (lf 1286173) (lf 113813011087502) (lf 3244363) (lf 1286173)) (node (lf 95669055742090) (lf 121510733439131) (lf 119856431841296) (lf 95669055742090)) (node (lf 16443154611) (lf 13429788193594314162220) (lf 138553901154406) (lf 16443154611))) (node (node (lf 43433863536647) (lf 56630151012359) (lf 8658034801) (lf 43433863536647)) (node (lf 160532187676712) (lf 133055538430163) (lf 3342691) (lf 160532187676712)) (node (lf 26941189349415) (lf 995415378645057692) (lf 131951865233436) (lf 26941189349415)) (node (lf 100617260679318) (lf 16175177905) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5570256915) (lf 14564270279) (lf 3178789) (lf 5570256915)) (node (lf 127004935774343) (lf 12617996333166656897094) (lf 3285391) (lf 127004935774343)) (node (lf 7583703057) (lf 1612345298024710182) (lf 136351656640566) (lf 7583703057)) (node (lf 1531963) (lf 2007157) (lf 1531963) (lf 1531963)))) (node (node (node (lf 4764917767) (lf 68723570860085) (lf 13872528070710125068344) (lf 4764917767)) (node (lf 50031738724379) (lf 7315497035) (lf 3522875) (lf 50031738724379)) (node (lf 8560118009301034123400) (lf 136903762043033) (lf 3359103) (lf 8560118009301034123400)) (node (lf 102266796671155) (lf 1080992019110232232) (lf 126458467762266) (lf 102266796671155))) (node (node (lf 10403045515) (lf 1441222253529727024) (lf 139104664395965) (lf 10403045515)) (node (lf 8117414155484147122316) (lf 63227757764691) (lf 3473751) (lf 8117414155484147122316)) (node (lf 7315267629) (lf 990912328639266970) (lf 136349106503696) (lf 7315267629)) (node (lf 1499191) (lf 1974503) (lf 1499191) (lf 1499191))) (node (node (lf 13892722831) (lf 118210990497927) (lf 3187075) (lf 13892722831)) (node (lf 12081004712) (lf 7852466261) (lf 3506535) (lf 12081004712)) (node (lf 1360113478899417102) (lf 6376087631) (lf 119858445107246) (lf 1360113478899417102)) (node (lf 3825655833) (lf 64329148555315) (lf 3825655833) (lf 3825655833))) (node (node (lf 47832447000599) (lf 15638012041) (lf 3326245) (lf 47832447000599)) (node (lf 1035923583082487942) (lf 119311441748119) (lf 3391859) (lf 1035923583082487942)) (node (lf 1080961229026328744) (lf 15504007367) (lf 1523770) (lf 1080961229026328744)) (node (lf 1414163272303001626) (lf 13724936103172250435636) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 10134610055) (lf 95509714816837451367415836) (lf 136905641107641) (lf 10134610055)) (node (lf 12550643867) (lf 15906480331) (lf 3408193) (lf 12550643867)) (node (lf 3959791659) (lf 1794139) (lf 3473791) (lf 3959791659)) (node (lf 1482805) (lf 199018853187658) (lf 1884262) (lf 1482805))) (node (node (lf 13624369291) (lf 178126521466952) (lf 139104597278908) (lf 13624369291)) (node (lf 1261718) (lf 50033618214931) (lf 3359067) (lf 1261718)) (node (lf 11611234445) (lf 1810525) (lf 1245208) (lf 11611234445)) (node (lf 1396146674501828630) (lf 1892527) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 13892706439) (lf 1035941177416278150) (lf 3350935) (lf 13892706439)) (node (lf 30239724199943) (lf 16443416787) (lf 3391851) (lf 30239724199943)) (node (lf 3288719405) (lf 194621209362531) (lf 133052584837166) (lf 3288719405)) (node (lf 8120639513) (lf 1666395090623021106) (lf 8120639513) (lf 8120639513))) (node (node (lf 12282175639) (lf 5302231115) (lf 3457327) (lf 12282175639)) (node (lf 3825541159) (lf 118761685926038) (lf 3539315) (lf 3825541159)) (node (lf 63225878454323) (lf 66528037642343) (lf 138550948364346) (lf 63225878454323)) (node (lf 103916399648923) (lf 139104664576213) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 13355901063) (lf 139100906021021) (lf 136904768684216) (lf 13355901063)) (node (lf 14698111115) (lf 1695823) (lf 3178821) (lf 14698111115)) (node (lf 3959775243) (lf 12765570287955625001034) (lf 100065222246416) (lf 3959775243)) (node (lf 7852204085) (lf 1941613) (lf 2064508) (lf 7852204085))) (node (node (lf 95118293082253) (lf 14228750536) (lf 1056863) (lf 95118293082253)) (node (lf 2214830105) (lf 133605361361107) (lf 3539291) (lf 2214830105)) (node (lf 15906349229) (lf 139103053766813) (lf 102265050841116) (lf 15906349229)) (node (lf 100617327796375) (lf 62129722695729) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 96766755176584) (lf 5973286983) (lf 3547567) (lf 96766755176584)) (node (lf 10847144907794660253702) (lf 14832803989) (lf 3539307) (lf 10847144907794660253702)) (node (lf 62125695688721) (lf 57731273252903) (lf 119858981978166) (lf 62125695688721)) (node (lf 136901614280857) (lf 134156727894194) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 14429642887) (lf 6107521035) (lf 3359031) (lf 14429642887)) (node (lf 7046897705) (lf 66526426882133) (lf 3252619) (lf 7046897705)) (node (lf 63225610002451) (lf 13282196222757367775272) (lf 126457662455886) (lf 63225610002451)) (node (lf 103366643761306) (lf 1135043461982863540) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 2617368583) (lf 4094124077) (lf 66528306077785) (lf 2617368583)) (node (lf 119307280507017) (lf 119860459298954) (lf 3359035) (lf 119307280507017)) (node (lf 12416524425) (lf 119311441764505) (lf 3375485) (lf 12416524425)) (node (lf 133602945179827) (lf 136905372803273) (lf 1753174) (lf 133602945179827))) (node (node (lf 5033287691) (lf 4094107681) (lf 14020102025498824769596) (lf 5033287691)) (node (lf 121508719730843) (lf 7583948817) (lf 3457359) (lf 121508719730843)) (node (lf 102266259726474) (lf 121510733373595) (lf 1179664) (lf 102266259726474)) (node (lf 12685090997) (lf 139104396091597) (lf 136355548954736) (lf 12685090997))) (node (node (lf 9731956875) (lf 56630687883271) (lf 1056889) (lf 9731956875)) (node (lf 1417385) (lf 1744981) (lf 3408231) (lf 1417385)) (node (lf 26941189349391) (lf 1135028616763703452) (lf 136349911810076) (lf 26941189349391)) (node (lf 1515577) (lf 16175145137) (lf 1515577) (lf 1515577))) (node (node (lf 116560313385109) (lf 15638012103) (lf 3227941) (lf 116560313385109)) (node (lf 100617059360903) (lf 12617996333166656897046) (lf 3375473) (lf 100617059360903)) (node (lf 132503030849709) (lf 15638257891) (lf 138550679928886) (lf 132503030849709)) (node (lf 33539064487979) (lf 68727597867123) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 9597689991) (lf 8389107765) (lf 13872528070709319761976) (lf 9597689991)) (node (lf 50031738707987) (lf 761933) (lf 3277117) (lf 50031738707987)) (node (lf 1400875) (lf 136903762026649) (lf 3383707) (lf 1400875)) (node (lf 1089973376620331187) (lf 1117020816129196200) (lf 131956025983066) (lf 1089973376620331187))) (node (node (lf 11476787339) (lf 1441222253529727008) (lf 139104127525053) (lf 11476787339)) (node (lf 10403111055) (lf 63228026200147) (lf 3490135) (lf 10403111055)) (node (lf 7315365933) (lf 120960977617050) (lf 138548129792016) (lf 7315365933)) (node (lf 31339772796967) (lf 1974479) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 11745222795) (lf 118211393151111) (lf 3285391) (lf 11745222795)) (node (lf 1368103) (lf 7852499029) (lf 3309929) (lf 1368103)) (node (lf 1360113478899384334) (lf 6376054863) (lf 1425454) (lf 1360113478899384334)) (node (lf 8120639543) (lf 1666395641519816786) (lf 8120639543) (lf 8120639543))) (node (node (lf 47832446984211) (lf 1044953874296258696) (lf 3162407) (lf 47832446984211)) (node (lf 1035927981531652230) (lf 119311441649815) (lf 3424627) (lf 1035927981531652230)) (node (lf 1466419) (lf 15504007335) (lf 126456320278586) (lf 1466419)) (node (lf 1414163272302936090) (lf 139104933028083) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 11208351879) (lf 139100906021045) (lf 136905574121688) (lf 11208351879)) (node (lf 14698127515) (lf 15906611405) (lf 3440961) (lf 14698127515)) (node (lf 32438747488267) (lf 51133398278171) (lf 3506559) (lf 32438747488267)) (node (lf 3825639475) (lf 199018853187626) (lf 1966192) (lf 3825639475))) (node (node (lf 13624500363) (lf 1679561) (lf 139104060407996) (lf 13624500363)) (node (lf 1261710) (lf 63227757748243) (lf 3391835) (lf 1261710)) (node (lf 15906218155) (lf 68725718605853) (lf 126454038577176) (lf 15906218155)) (node (lf 1396146674501730326) (lf 1695919) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 7600842263877932630150) (lf 1035945575462789254) (lf 3449251) (lf 7600842263877932630150)) (node (lf 56628540203047) (lf 14832836821) (lf 3441003) (lf 56628540203047)) (node (lf 3288719401) (lf 1884387) (lf 136351119769646) (lf 3288719401)) (node (lf 136901614297269) (lf 134706483585203) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 14429659287) (lf 6107553867) (lf 3522863) (lf 14429659287)) (node (lf 7046766631) (lf 118761685827734) (lf 3277173) (lf 7046766631)) (node (lf 63225475784723) (lf 62129454243881) (lf 117661569302606) (lf 63225475784723)) (node (lf 102816351084699) (lf 139104664576181) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13356032135) (lf 139100905906333) (lf 1121530463204868280) (lf 13356032135)) (node (lf 14698373275) (lf 43435743043599) (lf 3227973) (lf 14698373275)) (node (lf 102815948431499) (lf 12765570287955625000986) (lf 102264245534736) (lf 102815948431499)) (node (lf 7852236853) (lf 8389533805) (lf 131956831289446) (lf 7852236853))) (node (node (lf 1171471) (lf 1630279) (lf 25636634718) (lf 1171471)) (node (lf 2214830097) (lf 133605361377491) (lf 3318163) (lf 2214830097)) (node (lf 15906218125) (lf 139103053717661) (lf 119857237147676) (lf 15906218125)) (node (lf 101167352135846) (lf 7584161841) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 3422740499) (lf 7047028807) (lf 3383707) (lf 3422740499)) (node (lf 10847144912192706764806) (lf 16443416725) (lf 3178861) (lf 10847144912192706764806)) (node (lf 7583703085) (lf 1612345848116297798) (lf 1490998) (lf 7583703085)) (node (lf 136901614182553) (lf 134156727763122) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 14429905047) (lf 12175256455500821782538) (lf 3408183) (lf 14429905047)) (node (lf 11879653543) (lf 66526426882121) (lf 3375481) (lf 11879653543)) (node (lf 63225878437907) (lf 13282196226605859799080) (lf 131955220676686) (lf 63225878437907)) (node (lf 846779546229620890) (lf 1117027414004367540) (lf 846779546229620890) (lf 846779546229620890))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x153a2d5c2bf05e5 0x166a0aec52702ba 0x124a2d6c59506ea 0x117424c45af8a1e) (w 0x140628185008933 0xc2c11e4497892e 0x117c286843e8617 0x16c6287850c88bf)) (q (w 0x11aa243c50f090d 0x8d406284a1097e 0x16d622c84ca8b67 0x4040e045b786ca) (w 0x16c62d884fe8b73 0x8ca2ddc0d70295 0x145c21f45bd82b6 0x170603980b88b7f))) (q (q (w 0x162a03cc07905ed 0x5322e1c5870696 0x141423c45c58232 0x606062818108ca) (w 0x6ca23cc07f0175 0x82c11645c7839e 0x172e0d484028b93 0x10ca2e6c1a10319)) (q (w 0x105a2e7c133026e 0x1dc05a45d1870e 0x129e27584a68ba7 0x1202254c4c10951) (w 0x142c24a445788ae 0x143c25a44818a12 0x12ec22d848a892b 0x122e221859c88b7)))) (q (q (q (w 0x1225ac4950a0d 0x144c21f45d58126 0xc1e183830a8a27 0x15ea185c45908e9) (w 0x161a2ebc00500a2 0x143c23e45d9869e 0x176e24b840c88fb 0x6dc23ec47d0925)) (q (w 0x12ae28184aa8bbb 0x10fc23a84eb0a29 0x11da2efc14f08eb 0xcec11e447788ba) (w 0x178e28585088bc3 0x157c2f2c1cf0b35 0x17a602880b68bcf 0x113c23d45eb8136))) (q (q (w 0x11b20c1c4690306 0x2da227c0c508aa 0xfbc20d4455809e 0x11ee017820088db) (w 0x2ea2f6c09b016e 0x26c00245ef813e 0x17ce02780ba8be3 0x12da2fac3ef07b9)) (q (w 0xfbc20b44b78a16 0x1116222859a8bef 0x16322fcc4470b35 0x16862d085fb8566) (w 0x17f610582090a91 0x10fc11885af0a19 0x15bc10485428a1b 0x145e26085168b5f))))) (q (q (q (q (w 0x13a2222c4450b2d 0xcdc2c544e988b2 0x134a19bc5410b3a 0x4640f744d38a1e) (w 0x17fe0ac82328a1f 0x1632300c50309dd 0x141a301c55d01ae 0x69c0fd460589a6)) (q (w 0xd342c546078342 0x141422546098af6 0x31400084650c17 0x183e089811b0c1b) (w 0x13b2308c0550bad 0x4640a846138a16 0x13b428584c68c2b 0x11342258000898f))) (q (q (w 0x1136185814a8897 0x14e230bc50b08e1 0xcba29cc1cd039e 0x11742464619813e) (w 0x123606b836488bb 0x15b222cc4590905 0x186e0b7817b0402 0x178230ec02f016d)) (q (w 0x187e19585e18672 0xffa2ecc5d90af5 0x185c276462185b2 0x185e27584d889db) (w 0x10c2311c39b0912 0x132a312c4370356 0x4641cc445988b2 0x135628584d48997)))) (q (q (q (w 0xb54161462788fe 0x13bc28184d68c53 0x18ae1e7839509df 0x1842316c45d03d5) (w 0x18c6304862f853a 0x10da319c0d70365 0x1542e0463585b6 0x154c0ac852a8b83)) (q (w 0x18de0a1815b0aa7 0x10a22a9c15d0aa5 0xafc1994639873e 0x132628184c88c77) (w 0x3b2281c07f0169 0x7c17c45b98b72 0xb5c11e463d8036 0xb64135823c8c7f))) (q (q (w 0x190612782f884d7 0x105a321c0c703c5 0x6840f0464587ca 0x106c084838c8c8f) (w 0x185c1cc4649882e 0x16e62dc81c48c97 0x8d4000860b0939 0x182e1da8356893b)) (q (w 0x19360b881790c19 0x193e21681ab0805 0xf72328c047016d 0x62c0e2465386a2) (w 0x195e0c582008cab 0x88a32cc2d90861 0x94a32dc42d0356 0x8ec1a4425384ca)))))) (q (q (q (q (q (w 0xc1c03c4347868e 0xd2616d83da80f3 0x42620b81090835 0x11f60da847d0465) (w 0xcba0c1c1830189 0xf8a32ec3330526 0x16c4206465f8316 0x12dc288440d887e)) (q (w 0x198621f831d0b63 0x9ce13982790939 0xcbc19580350509 0x111c2ed822e84f3) (w 0x198e04f81fa8bb7 0x1272332c39f0729 0x12e2155c2b50556 0xe6c18e84d909d6))) (q (q (w 0x3c01142b584ee 0x13ca007c05d00b6 0x8e25d83cf0982 0x2c225cc18b07b9) (w 0x3fc07644d9808e 0x10fc28b84ae89d7 0x1446288843e8a2f 0x108e21185090a16)) (q (w 0x12ba284c0510175 0x117428c44af8982 0x199e21f81f10a17 0x1464242c49b0909) (w 0x74424dc43f036a 0x7417a41d180da 0x954179466985e6 0x6c07646698cd2)))) (q (q (q (w 0x70a335c1bf0382 0x61c1ee466d820a 0x127c11a466f87e6 0x19c61c08416893f) (w 0x702339c3ef0861 0x40c1c64675882a 0x8d625082348207 0x100a250c35107b5)) (q (w 0x100e1ed83e3034a 0xdfa28ac515087d 0x3de1af836501ee 0x12ea33bc30f0835) (w 0x28419944bb8982 0x7b4285843e8983 0x10fc2d8831e8a17 0x19e604580b48b63))) (q (q (w 0x19ee05a802d0171 0x8ca2edc1d50bb5 0xb6c327467d839a 0x114622880008c9f) (w 0x312000c4530001 0x119c062445388ca 0x119e23480c488cb 0x10fa062c46b0189)) (q (w 0x1414261443f8a32 0x11ae282846e88d3 0x127a232c4fd08c9 0x1394233446f89fa) (w 0x114625f845088cf 0x211ac4bf0469 0x110c2e440018922 0xbfc17e82348923))))) (q (q (q (q (w 0xbfe0dd85cc85fb 0x71224fc01904a9 0x82411744bf802e 0x139625b85108987) (w 0x20a27ec2770cc1 0x20e05b80b5002a 0x7040df807b09d5 0x7ec099812489d7)) (q (w 0x117c24945058402 0x27c14183308a33 0xd2616983488507 0x17261ee82d507c5) (w 0xbca330c08b016d 0x4f41d5436d86da 0x2540fd467f886a 0x128615484a08d03))) (q (q (w 0x492341c35107c5 0x14641194685805e 0x8cc24b840e8a33 0x5bc1548682892f) (w 0x16ce08a85b28d07 0xbe2329c16f0ca5 0x1332343c07d04a2 0x90c1af831d0976)) (q (w 0x8d426744cd84ee 0x600084d0899f 0xb941ca86170959 0xacc13b824306a6) (w 0x1a2602480b8895b 0x2d2345c07b0171 0x1a3e045868d80d6 0x10c233fc67f0861)))) (q (q (q (w 0x6ac1ff469187f2 0x22c0b781fa8357 0x8e011831c8d27 0x10da34ac01905f1) (w 0xbd20d5c4310356 0xd0411e469780ee 0x127c05c4699867e 0x113c271449f85ee)) (q (w 0x196616b86588d37 0x1a7612582c505e5 0x1a7e1fa82bb07b5 0x13421fbc3f707b9) (w 0x92c17946a1889e 0x1a8e0b7849a8497 0x492352c0eb0389 0x7ea353c2010436))) (q (q (w 0x642354c3df085a 0x1aae10081fd0346 0x1432356c4930465 0x90c17246af8416) (w 0x1a7611c869c8d63 0x9e2359c2850661 0x62c0df46b58586 0x1ae612682f68d6f)) (q (w 0x10c235dc03f016d 0x6840c946bd874e 0x3ac35fc1c50386 0xc1411e46c180f6) (w 0xc3c11e46c38612 0x82c117430f8622 0xfec0eb84188d8b 0xfec10b84348d8f))))))) (q (q (q (q (q (q (w 0x1b2e0c881f88d93 0x1b362898601079d 0x1072367c1d70835 0x1b4e1c286d183b2) (w 0x19a236ac1050839 0xacc35846d7875a 0x19d41ee45178a2e 0x1ac61f986ce8ceb)) (q (w 0x10d2367c1690791 0xa5419546d9827a 0xcec3394295852e 0xafc14a86c28db7) (w 0x1b7e0c581fa8dbb 0x1b861f9818907bd 0x1b6e36186dd0db5 0x19cc219821d0689))) (q (q (w 0xea421946dd87de 0x8f41d386728dc7 0xaf615e85e10dcb 0x1922373c2c107b5) (w 0x3b2374c23907f2 0x113a375c3890702 0x1a4411e46ed82c6 0x8e41a246918bc2)) (q (w 0x1bb60af86ec8ddf 0xfa20c0c1970301 0xf6a0cbc23509f2 0x702378c2bb07e2) (w 0x4741cd46f380ea 0x1bd616882c4823b 0xb9a279c4af09e5 0x116c0f746f78566)))) (q (q (q (w 0x1bee0b781be8df3 0x7ba37ec42b082d 0xb6420046ff88ba 0x1c0e0c981be8e03) (w 0xc7a382c0750171 0x179c205431f811a 0x1c2600d80048e0f 0x1592385c24f05ed)) (q (w 0x55c229470d83aa 0xa441d2470f82aa 0x5540ab80c48e23 0xb6416883da8e27) (w 0x1c5616882c085b3 0x2da38bc1a30869 0xdd424b4719812a 0x9b4007449782b6))) (q (q (w 0xf72007c05d0216 0x492085c18907e6 0x19920c4c1f90136 0xc3429a426d8942) (w 0xcba250c1cd0bce 0x131c1e7471b8bc2 0x1c760d28190898f 0xbda252c4650949)) (q (w 0x5400247098e12 0x6dc22c83648e3f 0x1c86332859c88b3 0x802391c0530009) (w 0x73423e4725837a 0x1c9e37a82f688fb 0x12127c24f0c82 0x26c2e1864180fa))))) (q (q (q (q (w 0x15b405c80b7013e 0xf6c0d2818c8e53 0x1774117472b87c6 0x177621e8209039a) (w 0x1f4396c09d0009 0x176430480b9016e 0x13e02787228e5f 0x99412a47318e5e)) (q (w 0x149a399c2f905ea 0x6941f14735854e 0xf8a39bc2bf07b6 0x1cde15f8737031a) (w 0x1aaa398c3b70e61 0x10f423e47398242 0x1cee396860888fb 0x153a304c3b30c11))) (q (q (w 0x2e239ec7310a1e 0x2f42ee473f80fa 0x157c04980d70a82 0x1dc03f80050a6a) (w 0x2dc394806b00fa 0x153c2e186310172 0x170e30485950e62 0x177610480bf0461)) (q (w 0x2da250c4a10abd 0x1a2a304c29d0c22 0x1824396861180aa 0xe6a394c5c30c63) (w 0xecc2ca474186a2 0x157c398854f01ae 0x56c22647298e52 0x1cf42cb84890232)))) (q (q (q (w 0x824398854f075e 0x27c04b856d0a82 0x182439485c30116 0x5ec0e2855e889b) (w 0x124c24381ed02de 0x56415f85dd0b32 0x64104852705f2 0x15b42a08049002e)) (q (w 0x27c04b873b015e 0x1cc42a7843d0116 0x186c23e40af8bb2 0x18ec0ac80c10b32) (w 0x11c018802f0a4e 0x1dc2af8535000a 0x2d4035807f00fa 0x11342ec872f015e))) (q (q (w 0x2be398854f0b86 0x70221ec09d016d 0x3b406481010326 0x34c306444d8d7e) (w 0xa5c1a2447d81b2 0x7d4244c4350866 0xca415245c387ba 0x177630983d28bb3)) (q (w 0x6ca30dc4770295 0x56c33e463b82f6 0x188e1a986228cfb 0x1ca6134826705ed) (w 0x1afa397c041029d 0xcc2398c44d002e 0x1239dc097067a 0x1a9c0fd473d80f6)))))) (q (q (q (q (q (w 0xb0c16983308d4f 0x33c37d44c18982 0x11dc22e814b03d6 0x1d0e39e81c28df7) (w 0x16523a2c2d30585 0x8340f5474781ae 0xfc05c474982e2 0x1d361a983d08e97)) (q (w 0xcc23a7c3ef0971 0x11d40a8475183ea 0x177e06b85de88eb 0x15023a3c7470abd) (w 0x1d562ce87538426 0x2d2319c6330a9d 0x41420c4757812a 0x1d6e03b81e08eb3))) (q (q (w 0x7f23aec15b0781 0x18b421f475f813e 0x8023b0c20b0c5b 0x14c05c4763813e) (w 0x26c0fe476580e6 0xc9416982c48ecf 0xf742e485ca8ed3 0x1dae00b80b88b97)) (q (w 0x7e23b6c0750169 0x86c365476f834e 0x1dce16982c08ee3 0xeaa1ffc63507fd) (w 0x10cc09282970762 0x10c231ac5cf086a 0x14c05d46d98db2 0x1dbe0d0876e8eeb)))) (q (q (q (w 0x7121fec3ff07f9 0xcc0fb80050ed6 0x1fc05c41f780ea 0xbd420a83da87ff) (w 0xccc32e82848ed7 0x1dd603e87748eef 0x123bcc0e70389 0x7ea3bdc0470092)) (q (w 0x7f23bec6070322 0x1dfe04d80b7005e 0x8023c0c3ad06ad 0x1c7c05b47838322) (w 0x1e161f784328e3f 0x1c7a3c3c3530ac1 0xa5c1d5471f8efe 0x15ec39a85968757))) (q (q (w 0x10cc1d584348e6b 0x106c13481028757 0xe1c1e441038832 0xf241d6838e8eff) (w 0xfec10b84328f13 0x1e3613b83208f17 0xe5a263c4c706bd 0x87c21d478f8232)) (q (w 0x16dc28a443b8d32 0xc0429a45b786a6 0x64a3c9c59b0f23 0x161a3cac1a507ae) (w 0x99c33447978f26 0x13cc1ea479985e6 0x11e2279c2b30dee 0x484002479b8be2))))) (q (q (q (q (w 0xbb438a479d83fa 0x1e463c8858685db 0x1bda31cc4410c71 0x1cc34446f78696) (w 0x1de6040877880e7 0xad228bc34d0a2d 0xd3c26642b5869a 0x19f6224867c899b)) (q (w 0x1aba27ec34d09f9 0x110c3b046af8886 0xd3e1a784ac8ec3 0xa1a24bc449092d) (w 0x1a52256c035064e 0x39c35f4695802a 0x1e861a983608f3f 0xd8a196c2a90659))) (q (q (w 0x95417b43638486 0x1e9600a81c28f47 0x64a3d3c0e90205 0x70a3d4c1c1034a) (w 0x11543a147a78f4e 0x2e433d87228f57 0x1eb602580b88cf7 0x10621bec6a106f9)) (q (w 0x39c00247af8702 0x88421a47b18e86 0x162c37b85868f67 0xe6a3dbc5990f6b) (w 0x62c2e547b984ee 0x1ef61d484368f77 0x1efe1d483fd0dc5 0x3323e0c3730791)))) (q (q (q (w 0xb5420047c3830a 0x123e233848e85ab 0x7e23e2c2bf07b5 0x6c0e041f98316) (w 0x7023e3c18b0d6e 0x6e00d80e10f86 0x18fa1fec3fd0865 0x99617a82f904ca)) (q (w 0x100231fc0170f49 0xcca200c18b030a 0x1c0420e47a584e2 0x5ec0da47018832) (w 0x1f2e0ec80cc8f93 0x85c0fd47cd83ae 0x7860f0841a8f9f 0xd4c3c784ef07a1))) (q (q (w 0x52a3e8c17b09df 0x1062276c3d109da 0x9dc2c547d387de 0x189c0d947d58af6) (w 0x5ec1a980d70f1e 0xa3416584ce8c4f 0xf4412f80fb06fe 0xd841b2839b07aa)) (q (w 0xd4c08c86270296 0x120c30b85b50616 0x5ec0d9847f0c26 0x4642ac447f81ae) (w 0x133e30d843e8907 0x15962b280d70b45 0x16ae13382690b55 0x194a30dc4410a29)))))))) (q (q (q (q (q (q (q (w 0x102c2e3836107ca 0x189e28084570992 0x6e2329c15b0461 0xfec2fc47d782f2) (w 0x4140b647d98916 0x14660e7851882db 0xc82321c0cb0c85 0x1c7c05a43218df2)) (q (w 0x1bb427d46f9812a 0x1c0a0cec19d07d2 0x1c06f471f8796 0x37206fc14b029a) (w 0x11ac06f400b8016 0x185c1cb40dd88a6 0x1f6e049865081bf 0x1f761cf80df0c35))) (q (q (w 0x117a37fc6ff087d 0x1f8628387df815e 0x172416047e3884a 0xb2c1f645c987c6) (w 0x11ae23584528597 0x124a21fc0af087d 0x142a3f2c22f0fbe 0xfbc21a47e7815e)) (q (w 0x142e0bd850a8fd3 0xdfa3f5c15b0d5d 0x1fb61b0836504be 0x18b2007c00f0791) (w 0xb2c1ea462d8232 0xe8c3c742cb87a2 0x1fc6088814a8fdf 0x7aa3f9c35906e1)))) (q (q (q (w 0x5a406647f58232 0x2bc35747f782d6 0x7ac03181808d5f 0x69c219418183de) (w 0xd4c1ea47f98352 0x79c38883968ff7 0x1fa413486988ffb 0x106a3ffc46d0fa6)) (q (w 0x1b1c1fd838d04d2 0x20060c383f6871b 0x102c20782cd07d5 0xfae34d83a4859b) (w 0xb2a34dc15b0a19 0x1d2c2e2480389f6 0x13541cd474b88ee 0x1fb2402c3530a22))) (q (q (w 0x6fa403c44f09a2 0x132a404c1a3034e 0x4cc11144cb84ee 0x8ca111c1fb0402) (w 0x8520b0c1cb02c2 0x90c2464215891e 0x202e16d8400891f 0x117e22f84930bfd)) (q (w 0xc4a406c4410b2d 0x106c20c82d704d2 0x14e43868530901f 0x14e61f786e68a63) (w 0x1a6411e83a7086d 0x204610d87bc8e1b 0x56429681cf0a39 0x107228ec231045e))))) (q (q (q (q (w 0xd442474813838e 0x1ef610f87bc902b 0x8cc06781c70385 0x1f0c3e74817829e) (w 0xc12a47c3819a 0x65e13181968f9f 0x2066223815b0a31 0x1a8a34dc4490d35)) (q (w 0x3ac00246a380d6 0x35c1b1481b86ae 0x2076121836486c7 0x160a058c0490161) (w 0x136240fc55b039e 0xcf421b48218126 0x209608c87b89047 0xf72413c0450c19))) (q (q (w 0xfcc3d748298b9a 0xe40b4805a8f5f 0x2442284039808e 0x86c066405b811e) (w 0x24609880cc811f 0x15ca415c0d70f41 0x4642b8482d8232 0x1bce0b786f2905f)) (q (w 0x20c61fd880f0869 0x1c0a419c09503f9 0xb7403348099012 0x1b9a033c0a90156) (w 0xe2c18940ab85b2 0xb763e9846d05b2 0x1cca1c5c0150ca9 0x20d60e182f9003e)))) (q (q (q (w 0x94a41bc1190ae9 0x19aa41cc01d05de 0xe7c21141938326 0x20ee04985e88847) (w 0x24c31fc63f0009 0x20f639e80b50172 0x1d0a21ec0470879 0x1a223a1c00501d6)) (q (w 0x1dec1ff483f80f6 0x2106016800487ff 0x2e2421c0930169 0x210603f80b51082) (w 0x16f2149c2930959 0x32c3df44ad8892 0xd361a6878c8b7b 0x14621a5c34b09e5))) (q (q (w 0xc426044f3888e 0x1e3614b83c88a33 0x1aca3dfc2a50771 0x1ddc16182d30476) (w 0x1a5400c87268d67 0x1aee35d85c48d2b 0x18fa393c1310249 0x1fc05a80b9005a)) (q (w 0x21163ed80048c7f 0x15221a5c3530695 0x90c2c64847811a 0x1632424c2e90dee) (w 0x64a425c543011a 0x8f2381c70301fe 0x2341a6424b8496 0x125e0ea8496909b)))))) (q (q (q (q (q (w 0x1f0a427c04d0e09 0x1f0a428c1fd0436 0x10e23e1c851023e 0x87437c4439873a) (w 0x214e0c585c890a3 0xcba42ac2bb07bd 0xb7c0564857867a 0x8e416887a2815b)) (q (w 0xacc3fd42df858a 0xb7e16f87328f47 0x1d7c00280370981 0x7f401784788e67) (w 0x1c5e0d287168ff7 0x11f23fdc7fb0e65 0x1b643d9485982ea 0x216e03d80b48f67))) (q (q (w 0x17a23ddc7bb0f8d 0x48410045e9813a 0xfd61fa885490bb 0x12260c0a10981) (w 0x2ec42ac3310062 0x2da42fc07f0e5a 0x99c12a40318062 0x62c04d847a84cf)) (q (w 0x1f4344447b8f36 0x1e6e0b985c68d13 0x9e2430c3250169 0x191c1ee486385a2) (w 0x1942323c41b0212 0x2f429e48658136 0x211c2c948678a66 0x1396272834c908f)))) (q (q (q (w 0x21a600c801505ed 0x1fc23c82f704aa 0x8dc11c834284ab 0xe6c341831c90d7) (w 0x121c13b81190fea 0x121e05784d3092a 0x149a24ac86900ad 0x1252060c5350182)) (q (w 0x1dc05a80b90126 0x35c23a44958182 0x13942bd4475815e 0xe2436844d3815e) (w 0x1a0e1cf859689cb 0x14442f1820b0852 0x141a368c335015e 0x127a434c639090e))) (q (q (w 0x12d41a6449f80fe 0xda41ed44b58c72 0x165a436c2f3082e 0x1982434c20b10d2) (w 0x165c39a84b50096 0x162c10588690a9e 0x12d619a83ad0af6 0x5bc18e845b0fe9)) (q (w 0xf941ed83dd0552 0x9dc2438507084e 0x153c1ab80af0416 0x1b442bd848b0762) (w 0x162c19a84b50916 0x12d613b8664890f 0x1caa243c4870b39 0x1e2330c2f500fe))))) (q (q (q (q (w 0x1f3c17b4079849a 0x93612a807f0146 0x162c12ac33509f9 0x1b46154857b0bf2) (w 0x1502330c3570cc2 0x144425b87cf909a 0xc82426c5f9015e 0x1f5408c808d0412)) (q (w 0x15ea434c0af0a82 0x1502426c58b109a 0xcd4426486f811a 0xaa42fc8254909b) (w 0x15ec1a0833f0496 0x1984243884d0b16 0x8dc377424b83ca 0x198604086b884ab))) (q (q (w 0xbda35cc15b0459 0x1d6a1b5c07f06d6 0xda424482f7034e 0xdac2e685f507ea) (w 0xfbc084841708da 0xd5c126882886d3 0x95423683ef06d2 0x936243824b03ca)) (q (w 0x1ca41ab82ff07b9 0x79412686990706 0x92c1f7841708da 0x21a42a7424b890e) (w 0x9362c583350762 0x153c1ed81190e81 0x13541d882a907ca 0x15ec28884fd081a)))) (q (q (q (w 0x14d40ea80af0faa 0xbec19a859b060e 0x9342fc83410496 0x15ea126c58b090e) (w 0xcd428884b70f9e 0x162c1268445015e 0x5bc24d855e85ff 0x9941ef806b00fe)) (q (w 0x13f420682a907ca 0x754057857b066a 0xbec183859b0a6a 0xd0412684450496) (w 0x9362c5848705fe 0x7b40b7860b0be9 0x12f408c845d0a9e 0x1f54046834d0642))) (q (q (w 0x80c057857b0a82 0x9341f782d70912 0x162c19a84870496 0x93418484870d32) (w 0x2bc286424b8496 0x110c22385a8849b 0x210403f86a484cb 0xf9413642ff8316)) (q (w 0x144421184fd09aa 0x194a136c0af04ee 0x20432a43078902 0x1b44201432181d6) (w 0xda61d683570692 0x13f21b5c24b0ad9 0x117c29343df8916 0xf243fb80af0942))))))) (q (q (q (q (q (q (w 0xaa433483db0822 0x122c1ab810b07be 0xec419a854f0af6 0xd241a1829710d6) (w 0xda41b583ad06ae 0x62c03f8674852f 0x1f6c0604343893e 0xa5c05a807d000a)) (q (w 0x21ac04a85d30686 0xeb41ab836906d6 0x2542e94297868e 0xa5e14b858a8687) (w 0x15ec2ce826d0b2d 0x99614b833504ca 0x165c25a86050c71 0x264033426d8b3a))) (q (q (w 0xa6418686e1000a 0x15b41b686870d86 0x19e125834704ca 0xad21b4c6830b39) (w 0x15ec04a81ff021e 0x15b403382a907b2 0xcd4125834706a2 0x15ec1a8826c80cf)) (q (w 0x38c0df41ff866a 0x7fa136c18b0f9a 0x19e14b80670406 0x15b20ffc3070c71) (w 0x12540ff42b58df2 0x1f6c245859d0b2e 0xc1e101854f000a 0x334384838506e1)))) (q (q (q (w 0x864183800304a2 0xcd42b6810b056a 0xc1e213859c856b 0x33c0a784710bc6) (w 0x18dc1c283e506e2 0xbb43ed80cd07b6 0x2d4002803f05de 0x153c085848b016e)) (q (w 0xe14072837085df 0x8641778251019a 0xad437c8203014e 0xed4033856d0216) (w 0xd1c125833504ca 0x1c8a033c58b052e 0xee404a871908aa 0xa5c033824b0ada))) (q (q (w 0xb5c3344067868e 0x73c31340a785a6 0x92e406859c81cb 0xb6c370810903c1) (w 0x2bc28941e185a6 0x9960b783e284a3 0x165a14bc0af09e5 0x153a15ac0af1032)) (q (w 0xbbe15a82db876a 0x22c35486a30169 0xaa428884b7069a 0x73c057833509fa) (w 0x19c2cd858b0bf2 0xd1e2af836b0af6 0x2d21b6c0af0b61 0x170c32483d985da))))) (q (q (q (q (w 0xed41ab869f07b6 0x9541f7836b0762 0x191a1dac067068e 0xf661ed85c307b2) (w 0xfbc1d68781014e 0x19c1a3836b04aa 0x78616b81e087bf 0x5b4083877b00b1)) (q (w 0x1cd41b380cd0fa6 0xed41ef83d90772 0xfbc244821b042e 0xdac0f083450532) (w 0x12220b6c067068e 0xdac05381e1811e 0x954033834707de 0x21b416981e0814f))) (q (q (w 0x11b408481dd014e 0xfbc1b5816d061a 0x2a2053c067068e 0x1e404280050132) (w 0xd5c09f86470e52 0xe0c1c387ff0756 0xfbc10e86c3082e 0xcfc36e86990682)) (q (w 0xdac1a380a70682 0x7dc321407980ce 0xcc00281250f8e 0x12e432786df03f2) (w 0x7e2042c3b10f02 0xdaa019c6df0066 0x1204cc07905fe 0x1de432780a78066)))) (q (q (q (w 0x2641ab83b90972 0x1e41b580850316 0x86c13680cc810b 0xc840028033042e) (w 0x2a617681c08133 0xdac3a7809906ad 0x19e0338079010a 0xc7203cc0af05c9)) (q (w 0x2bc1744085815e 0x4fe05782ea8133 0xc8a0b6c0af05cd 0x2bc15041dd815e) (w 0x9b6057849a83c3 0x10320e8c0af03a1 0x2bc2884299815e 0xb9605785be8543))) (q (q (w 0x8a173c0af0a29 0x2bc3334023815e 0xbae057876085d3 0x16da176c0af063d) (w 0x2bc36642ff815e 0xc7e057861a863b 0x18b2190c0af0fb9 0x2bc3f54323815e)) (q (w 0xd1e0578804867f 0x177a1b3c0af099d 0x2bc37f436b815e 0xf660578818876b) (w 0x142a1efc0af0d35 0x2bc42443e3815e 0x2be057845e87eb 0xf82201c4af0131)))))) (q (q (q (q (q (w 0x174437240a98152 0x116c17643e187de 0x5434a440d83de 0x1b4c12983708847) (w 0x2043854253870a 0x116e07a814a86e3 0x3721bec0fd06f9 0x11dc40b40dd88b6)) (q (w 0x814116445b8932 0x45c22880c50392 0x53406880d50222 0x117e24c8477029e) (w 0xba2214c7e10851 0x27c19844818232 0x125625f85b8890f 0x1224dc13b00b9))) (q (q (w 0x70224fc09f0a32 0xa4c15244b583b2 0xdb6159836c8527 0x126a25bc2b303b9) (w 0xd4c266449b8272 0x12fe2248596897b 0x11fc2af44cd875e 0x10ca23fc5950b32)) (q (w 0x23e245878b011e 0xacc104808d0819 0x23a206c5990a82 0xd4c2cc44cf8712) (w 0x15b408c8595072e 0x142e10d81fc89e7 0x21a2286c7cd08fd 0x133424586c30682)))) (q (q (q (w 0x144619a858b0bf2 0x2289c4cd0af5 0x3dc0218007056e 0x13242e2814b00f2) (w 0x137426b84770956 0x17e4202811909e6 0xd4c0f284bf0776 0x144c2ca82430b32)) (q (w 0x16641f780aa8003 0xbec245858b069e 0x2ae2c385130bf2 0x49407bc0370981) (w 0xfbc21586b4856f 0x3340ec85cc869f 0x17e424585f50342 0x10640e3850d0983))) (q (q (w 0xeb41dd85f9080a 0x12fc1d8854f0f02 0x3dc31a44f38ada 0x1dbc3e586ca81ef) (w 0xea435a842f01ee 0x13342fc84bf069e 0x18cc2af40f78916 0xaa403c84b1090a)) (q (w 0x17d41ed84b902de 0x106427981c701ee 0x133424583a9069e 0xec43c085f905f6) (w 0xeb42ca85870486 0x23a07bc513097e 0x1d7a047c5f90eb2 0x12fc1d880c7056e))))) (q (q (q (q (w 0x334098875e869f 0x1ad4216834f0963 0x122c3c5808f07de 0xd3e07b85f9099a) (w 0x1e14286c13909e5 0xd3c2b6800107de 0x2ac07b83c902a6 0x96413483090b0e)) (q (w 0xbec24582370472 0xeb42ca87810bf2 0x625f83b10a9e 0x10c436c83c309e5) (w 0x3de25f848b0bc2 0x2ac36185110d79 0x1e042fc848b01ee 0xec42a783ad0b2a))) (q (q (w 0x157a07bc56d097e 0x13bc1e4816f09d6 0x8f42cc83a70fa2 0xfe41f78411082a) (w 0x122c2b680f707ca 0x153c1d685950bf2 0x3de00084bf0762 0x46c02282410939)) (q (w 0x13240a5814f06ca 0x137426b82af08ee 0xd4c13b83950c56 0xa0c04f85048483) (w 0x5f4120858b0bc2 0x54c24582890a26 0x153c1d6859501ae 0xe52120c4bf0762)))) (q (q (q (w 0x185c0a78365053e 0x13d427884770b6a 0x157c06b824107a2 0xec42a7851309d6) (w 0x12fc1d6859506a6 0x1d4421b424182a6 0x9c413b858b0bc2 0xf442788617072a)) (q (w 0xd4c1e4824102de 0x105411e8599074e 0xf941fc83ef0822 0x165428985f90916) (w 0x3dc00084bf075a 0xf1c1e2808e8483 0x133c1e4408f897e 0x218a12cc4bf0bf2))) (q (q (w 0x1b0c11e80ab05ae 0x9040478259074e 0x1334245800101ee 0xeb42ca87810bf2) (w 0x14e42064001897e 0x162c08c85110b0e 0xcd41a0833b0ada 0x9a42188259047a)) (q (w 0x1e042fc83c90822 0x196425f83b10a9e 0x2ae2458001073a 0x122c047850d0865) (w 0x13b2047c4bf078e 0x157a07bc0d702f6 0x15b408c80f70e06 0x16641a981530a9e))))))))) (q (q (q (q (q (q (q (q (w 0x10429340f78b2a 0x13d423b814d0483 0x12fc0b787f707a2 0x187a12cc1530a26) (w 0x162c15485870612 0x1ee41e7848f04e2 0x135430984c90736 0x35c0a5847108e6)) (q (w 0x144c12c84eb0abe 0xf940a983b10a9e 0x16641a9841507f6 0xe74055808f07de) (w 0x16542fc848b0002 0xfaa12cc4bf075a 0x10841e881730522 0x16542cc83530776))) (q (q (w 0x3c42af854f0226 0x9640878771019a 0xf941f7841501ee 0xfec25f83ad0762) (w 0x41ce80ab011e 0x53a078c48b0bf2 0x3c427a84770482 0x1dc406b80cd02d6)) (q (w 0x153c2ca85130abe 0xfbc20a80f702a6 0xf9424585f907f6 0x2ac000839d011e) (w 0x43c25f83ad0762 0x90428940f184b2 0x70c03f858681ef 0x53c0f080cf0486)))) (q (q (q (w 0x13c423b84a701ee 0x5bc3fb83d109ea 0x9641c880f109d6 0xfbc20a859906a6) (w 0x54c04783e507f6 0x153c000839d0156 0x122c1d683b10b2a 0x628984bf0bf2)) (q (w 0x23e2b682030a1d 0x7341a980d708b1 0x2ae29a855f0b2a 0x19c4078c799082d) (w 0x1b5c34e80aa81ef 0x8fc1e583b10a9e 0x1a5c266806b05e6 0x2ae00082f500fe))) (q (q (w 0xaa425f82b30b0e 0x1e041ed4241862a 0x966245859907de 0x12fc15482410bf2) (w 0x1664311808e8483 0xe9c08c83e1086e 0xeb413c85950476 0xcac1388001099a)) (q (w 0x15b4245832f0116 0x9a630c83b10a9e 0xc619380310509 0x1afc00f801104dd) (w 0xccc04e800500f6 0x153c0e3847f0062 0x13341d683b1083a 0x17dc19d84050776))))) (q (q (q (q (w 0x413485e1070e 0x107a008c56d0916 0x424587d90ff2 0x17e4008858a8063) (w 0x27625f82a90482 0x86c3af80370eed 0x1e0a137c09f0666 0x13943bb8279806e)) (q (w 0x27c199826f019a 0x17dc2668031013a 0x162c13485e1070e 0xaa412085f90002) (w 0xe1c37e848b097e 0x17e42c582690bc2 0x424582a90482 0x4425f409d897e))) (q (q (w 0xccc04f80118bf2 0x9e427280cc8483 0xe1c2fb84cd04de 0xc9c24580010bc2) (w 0xc400885f904d2 0xcec14285e1070e 0x122c25f85f904d2 0xe1c37e8241099a)) (q (w 0x424582690bc2 0x18aa008c5f9097e 0x105c2ca83e506a6 0x17dc2cc839d075a) (w 0x122c13885f90002 0x17e400084168483 0x157c3e8854e84d3 0x13942b683b10b2a)))) (q (q (q (w 0x10ac0668487075a 0x90413483e507f6 0x17e400085f70b32 0xf0c24583a9073a) (w 0x2162120c09d097e 0xd841cd80630056 0x16d430b808f03d6 0x46427a84f108ba)) (q (w 0x4a42b6854f079e 0x80c10d83b106a6 0x10dc2cc83e5019a 0xaf42ca86bd0c4a) (w 0xe241c086910bc2 0x122c2fc8373070e 0x10dc09c83c88057 0x23e245833b00c7))) (q (q (w 0x105a031c0630915 0x1fc24a4269885a 0x71c23f82c308f2 0xeb41d8841d0a9e) (w 0x42fb84050776 0x1e54137c48b0bf2 0x18c3b482690866 0x17dc04786910472)) (q (w 0x15b424585f90002 0xce43b4826e811f 0x334272818f0ada 0xc400085f7011e) (w 0x9ba134c5f90916 0x10dc1fc8221012e 0x13940c782690862 0xc42b6808f019a)))))) (q (q (q (q (q (w 0x44120802b0bee 0x17e400084bf013a 0x1c74282408f8916 0x33427282790762) (w 0x17dc2188063090e 0x4401580310002 0x122c12084bf013a 0xc6047809f0bf2)) (q (w 0x13943e186610009 0x1074161842d0efa 0x178419c85f7082e 0xac047809f0062) (w 0x424580110482 0x462fc809d097e 0x10c4015c3f90589 0x17e4008848b0ce6))) (q (q (w 0x19c3c085388063 0x122c01882d3058a 0x442fc84bf099a 0x122c260846c8063) (w 0x16a031c5f90002 0x13e41af81dd048a 0x136c1f684c90976 0xd4c1ca862b09ae)) (q (w 0x1b242b680630b32 0xd5c16382d3032a 0xe0411e80cd0b2a 0x10841b983870712) (w 0x17e420284bf0916 0x1914315406384ee 0x17dc2cc827706a6 0x23e24585f90002)))) (q (q (q (w 0x18c04783ad0b29 0xc41ce83a9074e 0x162c04e84bf0916 0xeb425f40318022) (w 0x4e43e084c680c7 0x161c1f280cd0486 0x2ac21b84310c4a 0x16541a9809d0916)) (q (w 0x17e4018825900c6 0xf220c7c4bf0022 0x40c783890daa 0x105a0c7c4bf0bf2) (w 0x161c1f284bd06e6 0x63c19a80ab0046 0x274000827706a6 0x96403185950b16))) (q (q (w 0x12fc00885f90062 0x90c07b85868047 0xf9426b84c906be 0x23c315839506e6) (w 0x8c1ce827706a6 0xc412c80630b2a 0x13342fc80110b16 0x604e84bf0002)) (q (w 0x48a008c0250895 0x42894023856e 0xc63ef86ac8003 0x10d2031c09b0f85) (w 0xacc09f408f8bc2 0x15b42618540813b 0x1ec35f40ab8002 0x63e1d7857a8247))))) (q (q (q (q (w 0xc20cac4af027d 0x1774150424182b6 0x9a6000824c84b3 0xb9a137c8650009) (w 0x185c17342798c96 0xe7c22087e28507 0x11b4187880e8513 0x3be00b80ee856f)) (q (w 0x902162c00106d5 0x17c0c142418892 0x60e00087de80bf 0xb1e06583fb0755) (w 0x9e2169c1af0fd9 0x6240fd427984ee 0x7ee1d8854e8313 0x772179c001087d))) (q (q (w 0x15742ad82b304ee 0x23410483b485eb 0xc5610482688613 0xc9e121840305c9) (w 0x10a2195c0530e7d 0xaac03c43398416 0xd3e0a980308557 0x1ec00285f110b9)) (q (w 0x19ec0dd83658cf6 0x19ec0de87ab06d7 0x1ec20fac36503ea 0x7d61b581f50ece) (w 0x19ec0fa81210e79 0x7d6141839a8243 0xba2141c1cf0ae5 0x56c0a542e982f6)))) (q (q (q (w 0x109416783e88297 0x1f7c283820b0672 0xdae10e883286cb 0x15da10ec21d0d01) (w 0x15e42c0857d0f46 0xe461a985948703 0xb5416182d10835 0x43ef84e685ab)) (q (w 0x276121809c8757 0x16602c81350249 0x43413583a70791 0x9ae3a68590826b) (w 0x2b640580ad0801 0xcbc12884ab0f6d 0x26c03582d70002 0x61439e807f05aa))) (q (q (w 0xb5617d818b0376 0x152c2a8834b0a99 0xc9c29142d78aaa 0x16840b6434b8a52) (w 0xb5418943a7864e 0x1c0403f838700ea 0xb560c581bb030a 0x80c3ef8507060d)) (q (w 0x2dc24f833703fa 0x403f80030136 0xe24066873d023e 0xf940c581850e02) (w 0xc1e0dd82d50836 0xc1c10c803b0159 0xe2406682d50836 0x6ec0c2818b0e02))))))) (q (q (q (q (q (q (w 0x161a01dc73d0136 0x12ac3008381074e 0x1fcc30c800104a2 0xdac32d83af1072) (w 0xbec03f806b03fa 0xb56020834a815b 0x53416a83af0701 0x94421f860108ee)) (q (w 0x7cc1d6873305ae 0x54c0b580ad021e 0x106417d81350c52 0x31c1c484e50002) (w 0x1fc04d803b00c6 0x1ac0c5816f0762 0x1cf400181bd0376 0x2b600082e48077))) (q (q (w 0x42cb83690eb9 0x5ae2f5873c826b 0x153c1b983ab0269 0xee412980630e02) (w 0x5ac1ac807f0006 0x6ec0de873d0076 0x26c22a818b030a 0xacc135403b8e7a)) (q (w 0xfd42bc413587a6 0x6162a9824c82d7 0xdf20dec2130a35 0x181c06641f384c6) (w 0x75c3d7424d8202 0xfcc05486b084a7 0x262054c1d7030e 0xec0e1409980da)))) (q (q (q (w 0x7c00e8654830f 0xb5600b838a84d7 0x1b7c32b81330499 0x9360c581c1038a) (w 0x62c0e2836f06ad 0x172419487be85af 0x86c3dd841505ee 0xb54135865f049a)) (q (w 0xf740d480cd01d6 0x62c0e281c10202 0x197c2ec85c8860f 0xc4e16a826b0316) (w 0xdc420a81f703c5 0xc1c0fc83b90626 0x714080824d01d6 0x62c0e083dd0352))) (q (q (w 0xb5c126818f0be2 0x7dc07385f083ef 0x39e0c581c5049a 0x17c4002861d0cad) (w 0x23a073c0e700f6 0x6fa047c23907f2 0x15405d4187830e 0x3840ec8186837f)) (q (w 0x7de0ad882e838b 0x1b120fcc3ef07b5 0x112432942d78886 0xc4e001847a860f) (w 0x1fea0ffc44103fd 0x111c072434b8136 0x8c6000823081cb 0xe3219cc4430671))))) (q (q (q (q (w 0x28428c435983ae 0xae1f7802a86d7 0x153a1b7c38506ad 0x85c0664371876e) (w 0xd74124437d8436 0xd7612a87888493 0x3a0f7c83703dd 0x1cba007c13b027a)) (q (w 0x149a09dc52702ba 0x4d42d0415d82b2 0x15ca09ac2590c26 0x19b21c5c53303aa) (w 0xda413c40ff81fe 0x92e125858b0af6 0x1fa4339813d0199 0x166c2d6870684f3))) (q (q (w 0x15621c6c4450b2e 0x4f433942838506 0x84c2ba413d8fd2 0x1e21d3c5fd0a7a) (w 0x1d1419940798486 0x2fc29343338662 0x1ac13640bf8a82 0xede00080308757)) (q (w 0xed2084c3ef0211 0x42406643c58232 0xf6e25382e6878f 0xacc1b6869304b1) (w 0xaa413287e687c3 0x12ec04682ed0412 0x1fc4229408d85ca 0x9960e481cb0e1e)))) (q (q (q (w 0xbb608b804308e9 0xe521f4c06f0fad 0xd82145c28b0522 0x33207ac0fd01ea) (w 0x1fa42368109034e 0x124c0d784908213 0x4643ef832306ce 0x20a420d41a78416)) (q (w 0x14d405e85408523 0x1fa43a7822086c3 0x15ba110c801027a 0x4642dd439586a6) (w 0xe4c264848e87db 0xf6c0f0847504a2 0x4f408443938486 0xa4122849c8213))) (q (q (w 0x96c15c82af0f72 0xd4c1a681e10516 0x185c253827709fa 0xa617284bb05ce) (w 0x9fa122c3ef056d 0x4be146812f094a 0x96e2cb83910e41 0xa8202cc72700b1)) (q (w 0x154c0184135826a 0x9fe24b85348063 0x15b42cb833f0b39 0xabe05785268517) (w 0x1a5a15bc7910bb5 0xaec33442b9861a 0xd9215dc239060a 0x1bb41e682e589f6)))))) (q (q (q (q (q (w 0xe7c3a4839705d6 0x10fc22e831f0c2e 0xb92182c20b0512 0x65c1e042e58dda) (w 0xe5c1758305079a 0xc7c30b84e90e92 0xa24167843f08ba 0xe7c19c828f0416)) (q (w 0x65c13185b2832f 0x12441e081cb051e 0x10fc24c831f09d2 0xce41058289059e) (w 0x25c2e94197873e 0xf2420986e284c7 0x75416b428f8752 0x2661808098860b))) (q (q (w 0xf52180c6370b89 0x112c23781770562 0xe941f584df09c2 0x2409680fb077a) (w 0x5441b3825f004e 0x16d421f84770f42 0xa34150861305ce 0x132a0bbc35303ea)) (q (w 0x415042b1873a 0xc7e34488448543 0x1eda19fc83f1089 0x161a1a6c53500da) (w 0xacc04243658566 0xe9632681ea810b 0x1ae21dec0670ce5 0x41d543cd8002)))) (q (q (q (w 0xafe15f85988757 0x8ca1edc3dd0b31 0x411642338002 0x6461e58190845b) (w 0x103a1eec3ef0b31 0x420443ef8002 0xfd6000840a87e7 0x1662161c3cb0585)) (q (w 0x41e043d787ae 0xfe600084268783 0x16620c5c18b0b31 0x411743f187e2) (w 0xfee1e58620845f 0x1662136c00104d9 0x40e844018caa 0x6ae1e581aa83a3))) (q (q (w 0x94214cc0010531 0x417342518002 0x100e00084fc85cf 0x16621a4c3490b31) (w 0xf2c34e44098de2 0x10361e586c08817 0x1662207c6db0b31 0x1b9c2cc42bd857a)) (q (w 0x107e00085168827 0x166216cc2d90b31 0xf2c22644258e6e 0x10a61e586be884f) (w 0x1662215c74f0b31 0xf2c39c410b8216 0x10d61e58730885b 0xbfa21fc76b0b31))))) (q (q (q (q (w 0x418e42ff8002 0x11062e58598863b 0x1662221c5f50b31 0xf2c2de44458f8a) (w 0x11263e38598888f 0x1662226c4b90b31 0x1e142cc44598d6e 0x11be1e587a888db)) (q (w 0xff21fbc3f70b31 0x1f4c2cc43fd8796 0x11ce395859888e3 0x166223dc0010fcd) (w 0x4191447f8b56 0x121e3ff85988647 0xb32245c66f0b31 0x41a342cd8002))) (q (q (w 0xd9e0008366868f 0xed224ac0010bfd 0x40b043b58002 0xf8e00083e282c3) (w 0x20220c9c3cb0325 0xb742cc44978796 0xdae1e5836a85bb 0x108a057c001015d)) (q (w 0xf2c12744238796 0xb7e1e582de849f 0x16621a5c3cb0695 0x19c2cc43138626) (w 0x11d6000847480cf 0x1662019c0330b31 0xf2c09140e581ca 0xdb6000836c8247)))) (q (q (q (w 0x1aca011c3cb0045 0xf2c365449d8796 0x116e000845a893f 0x166222fc00108bd) (w 0x7e42cc44a58a72 0x129e2fb859883f3 0x130a174c00105d1 0x428e44b98002)) (q (w 0xc9e0008326897b 0x16620fac00103e9 0x94c2cc40e781ce 0x12fe1e5870084a7) (w 0x16621c0c3cb0701 0x29c2cc424d849a 0x13061e586aa814f 0x962261c3cb0de9))) (q (q (w 0xb542cc42598002 0x2a6054859885ab 0xcca135c26b0b31 0x4f42cc43338796) (w 0xf1e1e38598827b 0x61213cc2790b31 0x418441858002 0x131e00087e48613)) (q (w 0xf82240c0010901 0x2342cc43e18002 0x4176408d8002 0xd3e000834e85db) (w 0xf12122c2450b31 0x415743c58002 0x133600084d2855f 0xa2018c0010061)))))))) (q (q (q (q (q (q (q (w 0x41c940298002 0x65e00081968727 0x4d61e580010269 0x1662267c3cb0f3d) (w 0xa442cc41098212 0x69e00081a68523 0xb92110c2210b31 0xaec2cc42e58002)) (q (w 0x134e42985988577 0xd32000c00102ed 0xef42cc41778796 0xef63ea825a869b) (w 0x121e5c32b0be1 0x734263432b8656 0xf2c22a832a89af 0x1dd42f980048657))) (q (q (w 0x136e0bd826c8797 0x37e173835301bd 0x2a226ec47705e5 0x124a054c25306ae) (w 0xbfc2a142538306 0x13a617f856e89c3 0x5d43fa819f04b1 0xf020cfc2f308ba)) (q (w 0x1bb440141f383e6 0xd6606483588783 0x13ae2b7882b0ab1 0x1202276c4f70595) (w 0x12ac12844ef82f6 0x1d7c2b944f18dee 0x2fc14b8547062a 0x54c0b480910272)))) (q (q (q (w 0x24619e80c70196 0xd8c279c5b505cd 0x168c2c183c906e6 0xec41d785870aae) (w 0x39227ac3a9075a 0x1d1c2ca82510f82 0x13d42a780e5835a 0xea404883b1075a)) (q (w 0x193c25884728123 0xafc23f84450792 0x6b42f087810122 0x2461d480c70196) (w 0xbb40b88157104d 0xc8c116861507d2 0x179c2bd87470b2a 0x12640d685870ada))) (q (q (w 0x4a4179848508ee 0x11cc15f83b10a9e 0x204410183af0f02 0xea40488437035a) (w 0x1dfc3484091875a 0x4f4236833b0272 0xd3a048c3a90122 0xe1c1d483c91026)) (q (w 0x153c02082c4888b 0x17820b3c15302ce 0x7341a74473888a 0x11cc18783c90a6a) (w 0xea42f083870676 0x17841c386cf017e 0x1c6a239c33d0752 0xf8c1e9808b0552))))) (q (q (q (q (w 0xec42a784eb02f6 0xf940d68373070e 0xeb412886010992 0xea421b82030db2) (w 0xf2404884731022 0xea423984370272 0x11ce0bd832287a7 0x80c1d8854f0ada)) (q (w 0x2441e984470436 0x9b40bd856c8123 0x6ac10f825487a7 0x6ae11c83a9088e) (w 0x10ec05f81690f11 0xb840bd82588877 0x166c14c83d30ada 0x31c21d42998b0e))) (q (q (w 0x6ac14c83e50752 0x87c22341ab8122 0x32c10d83fc8533 0x6ae1d481ab05c3) (w 0x15ec29381670b29 0x3921e9c3af075a 0x166c2a783a9075a 0x3960d583d30762)) (q (w 0x8743ab816f0755 0xf40a087db024e 0xd740b483a90762 0xea4048843702d2) (w 0x1e2201ec0e5018e 0x31c007849b0042 0x3e10f80bf0272 0x3a010c3a9007a)))) (q (q (q (w 0xebc033400f8752 0x3c1d48447086e 0x6b42f380910042 0x165440a808c801f) (w 0xcd42c3858b0a82 0x944264813d069a 0x153c2b684730af6 0x2441d483af0762)) (q (w 0x86c10f83ad0406 0x1cc0024021801e 0xe605f83610072 0x1ef201ec3870d9d) (w 0xf61d4803d0d32 0x165412c840b06c9 0x105c1f2877f02ce 0x1a641878387031e))) (q (q (w 0x3040bd87bd0682 0x2144293858b0ada 0x842368039007a 0x3e048800f0752) (w 0x1ef400784450d31 0x94425581768043 0xbec361830f0b0e 0x11b43de83410042)) (q (w 0x8610f80910752 0xe62b983ed0b45 0x1f0201ec0210531 0x14040e783f5069e) (w 0x10cc1f2800f04a2 0x161a046c3a9043e 0x160c033837306c6 0x852072c3af0d9e)))))) (q (q (q (q (q (w 0x5640b081c907da 0x39425e852d092a 0x94424c84770992 0x153c04685a305e6) (w 0x4a40d684210762 0x84052800f0122 0x87c1d4803d086e 0x8241f14021875a)) (q (w 0x134416982ca807b 0x72c233844f09ee 0x51c014408d8392 0xec42b4854f0f72) (w 0x80c21b8335075e 0x15ac04683b7098e 0xea409484210776 0x94430084c9001e))) (q (q (w 0xa604882e70c2e 0x153c06b8157100d 0x4a41dd83b70762 0x5cc04682510992) (w 0x86c21983e507a2 0x4a421083bb0052 0x1804264800f0752 0xac3cc402984a2)) (q (w 0xd4c014402b8822 0x80c2634029880a 0xea422382e10506 0xf24015858681cb) (w 0x16341a783af07c2 0x10cc1f28437066a 0x161a015c21b0752 0x100c15485fb0572)))) (q (q (q (w 0xebc2be41278b1a 0xac0e68537024e 0x15bc10d8437066a 0xea40d680e50052) (w 0x150a014c091001e 0x232015c84b007a 0x1d3201ec1cf06a6 0x3961d4843307ca)) (q (w 0x394101803d098d 0x94426486010056 0x10841dd802902f6 0x244010800f0252) (w 0xae2f380aa8053 0xa201ec86f0b15 0x24401e4029875a 0xf142a740e58042))) (q (q (w 0x9a2072c0e50762 0xd143c6812782a6 0x4a612a8349071e 0x4a44088283098d) (w 0x31c0d683ad0f02 0xa4010800f0122 0x86c2b6412981ca 0xea4072812908da)) (q (w 0x11b42f240e58052 0xa41d480e50406 0x9543c48153076e 0x394101843708da) (w 0x24400780210052 0x6ca007c0c70752 0xc72005c1b50016 0xfea010c2ad059e))))) (q (q (q (q (w 0x26c2164029882a 0x31e0e7822e8123 0x8b2072c1950159 0x178c150412984a6) (w 0xe7c06f41398c72 0x20604084ce8283 0x3920a9c2410ae1 0xb020b0c2a900d6)) (q (w 0x2da0b3c23b0502 0x179c15741698652 0xbc4072858682ef 0x144002418f847e) (w 0xa1c320816680a3 0xd615180b7006a 0x7412b82390581 0x542eb401d85e2))) (q (q (w 0xd400e82a5053a 0x63c152401d8766 0xd6154806b0c5e 0x7401a82a302d1) (w 0xd619d8244803b 0x131c13482cf0339 0x61a09cc2890272 0x6e06581d70036)) (q (w 0xf7408486bd0d85 0x6c0e280cc82cf 0x59e03381668037 0x5a616e836f08e1) (w 0x4b40ad815707d5 0x2f605e84b8831f 0x157c0cac3d90b35 0x114021844a833b)))) (q (q (q (w 0xd7c12e83f28357 0x4425941b586f2 0x9cc18181e103ba 0x7160a185b88023) (w 0x8c411780f90301 0x4fa07cc49908ba 0x171209fc2ff0362 0xfdc0f1418189ba)) (q (w 0x12140db41b18886 0x6a401441dd85e6 0xce1a580328053 0x10a20bfc17f0901) (w 0xafc19740eb81d6 0x564020814c8353 0x78e27987a083c3 0x12053c449014d))) (q (q (w 0x8760c584490bda 0x1cf401787190445 0x62c100824d0c0e 0xb54345421d843a) (w 0x87610e809b000a 0x23208ec27b0239 0xd4c10385b50c02 0x9a41738251076e)) (q (w 0x7aa10fc2970d5e 0x115c22e87c9044e 0x7ae0bd825105e6 0xeda000c00101bd) (w 0x12140dc4231838e 0x8ee32880048473 0x1932129c68904dd 0x7b41da8111022e))))))) (q (q (q (q (q (q (w 0xbca088c2f308ba 0x1d1c1b341178472 0x6060c0856c83db 0x8e62938159007e) (w 0x1d9405f83430a9e 0x130c17c42558092 0x95405c425785ee 0x124060425580fa)) (q (w 0x12603e82550172 0x10f40604255800a 0x1212ec25504c6 0x2fc03b80b3008e) (w 0x1cb4024825d06c2 0xf8a024c0a30092 0x12405a40a3874e 0x2e2024c36100ee))) (q (q (w 0x2fc03b8049008e 0x97618f804986c2 0x30403b884304a9 0x69a024c04904ba) (w 0x89c26d425582b6 0x94c05f425d87c6 0xc7c06042638092 0x12602482630686)) (q (w 0xbfa0eec1cd03b9 0x1f0a004c0070012 0xe0c2f040a18142 0x2aa131c109094e) (w 0x81c06e426f838e 0x9ce19e854081bb 0x4e20b5c4f102d5 0x65a13dc59d0416)))) (q (q (q (w 0x11ac005419785ca 0xa060aa80f88017 0x82c357811905e6 0x5440fb814e8507) (w 0x2f60ea80bc82a3 0x81c10281630015 0x13342c5400b818e 0x162c3ea84b6818f)) (q (w 0x73c1ec800a83ef 0x167c2b0817b052e 0x94422b81830926 0x13ec3fe82ca8017) (w 0x814103844f09c6 0xe5a143c2510c02 0x78a08ac115025a 0xedc14380fb01e6))) (q (q (w 0xb32079c353098e 0x8ca096c44f09f6 0x98a0f1c1cb02c6 0x23c3864233881e) (w 0x7e2131c2030b5e 0x103c07b428986ae 0x23207bc2bf07ba 0x2361a980f3022a)) (q (w 0x87a08ac2eb0b49 0xa54218408d811a 0xf541f282a90cfe 0xfc433b421f87a2) (w 0xa661f28258852b 0x158c24183210acd 0x83419142a38f0e 0x504000420d82ea))))) (q (q (q (q (w 0x504123860e8283 0x13a41bb817d02e6 0x15bc06b84eb0372 0x94426484570ab2) (w 0xe641f284388283 0xcd418b831904b2 0x7c2123c2a109aa 0x11740ba819f0636)) (q (w 0x16c0bf417585e6 0x9f40ba80c508fa 0x1e1c06f839b0746 0x36406982a109aa) (w 0x63422140d38ac2 0xaa43d281f481b3 0x5fe128860107aa 0x153a0c6c17b043d))) (q (q (w 0x50c02b405380a6 0x4960a1812480af 0x153a074c0e90a9d 0x50c1dc404b8096) (w 0x3b60a180ec833f 0x109a0f8c60b0a9d 0x50c353421f8286 0x9f60a1843484b3)) (q (w 0x153a156c7650a9d 0x50c375404f809e 0xb063d3854e8573 0x19aa165c7ad0a9d) (w 0x50c0c942cf8286 0xb4e0a186848327 0x153a170c4550a9d 0x50c28242e58f3a)))) (q (q (q (w 0x8e0a1802285d7 0x153a0c4c1430311 0x50c07741218242 0x4ee0a1813a81df) (w 0xc20c2c1430309 0x50c02c40318286 0x50e1e5854e80b3 0x153a178c32b0a9d)) (q (w 0x2042a740918122 0xbe602485868103 0x20a11ec3870479 0x12c39a40838092) (w 0x57c102812c8097 0xa5c26384ff02c6 0x4b62d681cf0306 0x7a4059803f08e9))) (q (q (w 0x1c4088c1110116 0x35c2e381b700d6 0x4a40ab82f3090a 0x55c0884163839e) (w 0x4a40d9806b00e2 0x4461798485036e 0x80c0e384870911 0x4a61ee83df0482)) (q (w 0x10720f4c04f016d 0x8f61878295047a 0xc0e2b7848f0ad1 0x117a187c165076d) (w 0x11ec17482290292 0x1bc31d80b50116 0xbcc136848500d6 0x6e20a4c17b05f2)))))) (q (q (q (q (q (w 0x165a0dcc07101aa 0x18040c643178482 0x2c2d1418d84a2 0x63419e802a8633) (w 0x124c0d6831906a6 0xf02015c56d0306 0x9cc05583150392 0x165c1c8818d067a)) (q (w 0x60c249802b080a 0x1084128860102f6 0x814306402b8ada 0x131c06d806102be) (w 0x121431d87c9076e 0x60c24981e305e6 0x165c2bd811d00c3 0xc641a983d50bce))) (q (q (w 0x13541288601035a 0x167a06dc17b0542 0xa8426a84c9011a 0x3c2046c2510c02) (w 0xaa41f280610942 0xf541e8811d0b0e 0x15ec2c583910f46 0x36c202808d0b2a)) (q (w 0x6b421083710056 0xa8426a82510c02 0x28a015c56d02f6 0xcb2030c08b012e) (w 0xce41ea8271066a 0xda42ce839104b6 0x1354128860100c2 0xac2b6817b0542)))) (q (q (q (w 0x1841b883bc80c3 0xae15084d50056 0x2dc045806b04b9 0xdc402580618172) (w 0x167a015c02b0ada 0x5f4276404b86a6 0x24046c60f08ce 0x7240a8814b0256)) (q (w 0x35c1ba8377060e 0xe54275857102a6 0x60c24981ad0ade 0x180426482f308ee) (w 0x18ea051c02b04a2 0xc8c06b83ed044a 0x208c30140db82f6 0x31406a839d00b6))) (q (q (w 0x9040f1814b03e6 0x167c00585af02b6 0x80c102820701b6 0x5ec08c84ef0646) (w 0x139c24981ad0146 0xbcc24284770306 0xc72005c4210056 0xb8c30783d50332)) (q (w 0xddc038806f0296 0x15c40a080d7091a 0x6b42b7839509d6 0x180426482f308ee) (w 0x7aa051c02b04a2 0x464078c4ef0d1e 0xac00582f90146 0xfc15285688017))))) (q (q (q (q (w 0x54411f8271053e 0x15d406b848d0cca 0x11dc2b783950ae2 0x135412884c905e6) (w 0x28e005802b0542 0x5ec08c80db0229 0xac00580a3022b 0x2e1798477090a)) (q (w 0xb2c293402b85b6 0x18602780608147 0x4761cf821103e5 0xbcc23b815b0d75) (w 0x4ac15a85a68257 0x10ca095c4ef0116 0xe7422580650532 0x114c0f980d5004a))) (q (q (w 0x78c256814b0b8a 0x60c273849302b6 0x13bc08c82f308ee 0xc8c10382050406) (w 0xb0c42b406582f6 0x91c042408f811e 0x161c047858f04ee 0x15fc0f0852b063e)) (q (w 0x82403285450766 0x13bc191808b0406 0xd6c09584050232 0x2b425d82f308ee) (w 0x15b4015800b02f6 0x1832005c02b0516 0x814103806f01a2 0xc8c01281eb0296)))) (q (q (q (w 0x11dc2e2811909de 0xbcc242817b0372 0x3c2012c15b05f2 0xac2b68025105e) (w 0x68c163400b8016 0x2c0d6844301b2 0x166a015c1f1004b 0x2c210856d025a)) (q (w 0xf941c640658b2e 0x73c136816f07b6 0x60c27f83570016 0x6b402780b900d6) (w 0x56c0f640858b36 0x15b40428119035a 0x58c11483ec81e3 0x214078859f0b4e))) (q (q (w 0xbcc23b806505f2 0x3c616d80658ada 0xbbc2d3412b832a 0x1fba095c0650256) (w 0x118c234846506aa 0x1bc0d5412d88c2 0xbf4155812e8283 0xdec12483a1004e)) (q (w 0xd54166878f0736 0x31426284a309f6 0x2b425784ff089e 0x56c2e282a109aa) (w 0x4640a580d501a2 0x81c10282f308ee 0x60c24981cf079a 0x19340e880c2804f)))))))))) (q (q (q (q (w 0x9c1538043025a 0x3541048205040e 0x52c1e685c501a2 0xd6c21081cf02b6) (w 0x11dc0c1849305f2 0x46415084d505e6 0x1942b680f10b36 0x9b2013c12b0016)) (q (w 0x19632684530282 0xac013c0270b2d 0x82424385408057 0x9041ef81c70406) (w 0x8b40d783668187 0x80c3fa8171031e 0x1e3c1ce828d08da 0x7d4249845d09aa))) (q (q (w 0x4640c182f30542 0x9c01283510056 0x962b6800b0842 0x1672013c2db0109) (w 0x9c015c59704aa 0x28a013c0250ada 0x1244136816500d6 0x16740cb81c902e2)) (q (w 0x60c249859706d2 0x9401384050056 0x7ec005c56d0016 0x85406b879a804b) (w 0x19e417440278ade 0x1f2431d806b028a 0x73c2638421004e 0x55c0aa82f3090a)))) (w 0xeb40528025052e 0x124c0e780ab0016 0x278306 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,37480943623100255049170982),(4,63228830932999),(5,16107651127),(7,139104395567159),(8,31608697295079588116064290290408068527680766754822),(13,1121499123834781831),(14,14161666199),(16,517967839459205205),(17,8080637769174517440559),(18,12482699310),(19,9334890237355895480352),(20,134704738541683),(24,1080943079164600352),(25,8080520683831348519046),(26,76473745564589931191795826),(28,747790745615525802459376517167),(29,1121499123834839191),(30,119857236893723),(36,1761313),(37,1080990362124550243),(39,1171502),(40,13892706438),(41,9597673518),(43,7600707155339020124207),(44,6309439573229223084079),(45,1824007880823758854),(47,34456525915544702910005271),(48,517946396431990817),(49,1139513522344231051),(50,970189955168221543251939318684414001620795398),(51,995415378846400626),(57,10268844167),(60,12618036865563303231567),(64,7932937721840172687406),(65,100065894137889),(70,4125806661722910723193016098528404945544478726),(71,626472923591311207734753575027),(72,842273195205484590),(76,12618117929805699014681),(78,103367400792108542871592982),(80,9335038892432046751883),(83,846779546632380530),(84,9187564036076602826866),(85,1441254145809383456),(86,428),(87,30789479956497),(88,84672462856327),(94,1441218405171699737),(95,10470162465),(96,10201727009),(97,76473745082646486543884320),(98,222104838832168),(99,119860592607258),(105,38218996562124560497616351366899646503),(108,76473745587089785239273586),(109,93702893371524867565215791),(110,50180425797706665224329715836525076522),(111,63229167198250),(114,47834259308566),(115,102816619053134),(116,127005875298350),(117,8523233532199885135987),(118,1035920284480225327),(119,1035927981061693487),(121,7342539321923665311812695460610080),(122,1612345298024603689),(123,76473745654661923806494834),(124,1072090530620873365907048841248),(127,100617193595030),(129,9187577558973266985127),(132,1139547609688113266),(133,1121520564580032626),(136,255041944443239986826947452966),(138,767614107554511579229935034415),(139,30239925518358),(142,7464236255425580073081547776229424),(144,12550856750),(145,837770147146031219),(146,94569476735023),(147,11878760480),(148,626472923554408671703195836448),(154,8486484122404553154610),(156,4612226513062418939936),(157,11142482000994619482150),(158,1139547609687761010),(159,846785747288935166056197447731),(161,118207835979822),(164,4243016880121228681249),(165,1360149213027319846),(174,9664077871),(176,116008610881606),(177,36573806464467873592434735),(179,76473745654661374050680946),(180,76473745533045489326555250),(181,846820508149536170096974290966),(182,1540279456911474710),(186,34759974959144415114158122),(187,1116992772810072096),(191,8080367521855894339626),(192,102257802993678),(193,413),(194,1080943079433035808),(195,1121499123901980838),(196,846779546229637167),(197,102816619585650),(199,4575283464424284102703),(200,100067639189619),(201,569508639911113083534466506799),(206,1116992770729697312),(207,131956832059439),(211,562982392705712175),(212,990912328974418034),(213,1751943688910684175),(216,76472896852210410891444338),(218,113652235457531251960594505),(222,702640715096104976),(223,113809789468807),(226,8486326530504804843567),(238,30239120105494),(244,1261614),(247,777502513860601809037712285722),(250,6577274922),(251,12766128796983192379418),(252,1139547610090717298),(253,1974318),(255,4612194975766842564640),(262,563013179299766319),(270,138551015956594),(271,69520097640877801673220143),(272,76473745587108477003858034),(273,9298001285247925452954),(279,175925887434784),(280,12415533088),(281,9335174024612539981938),(282,222656742391880),(284,102264246231087),(285,10335953030),(286,9187564028380088311922),(288,62126165450784),(290,76473745564587181741637746),(293,1135039062124118058),(294,842273745968218226),(295,8043748803866770071667),(296,420),(297,14429937809),(299,981902929555538035),(300,9334894772294222168111),(305,5132066196709703857089150549016637),(306,117276946601783268303298598),(307,1049465170840576134),(308,4026925088),(309,896319142465953906),(311,1441254147756359712),(316,9335174018562608398450),(317,9297699507784645042208),(318,69520097640877802277199919),(319,45943645766385134997987360),(320,8782565626846194613513293222199328),(321,4612199461224125423648),(323,7342539321923665311809946815782952),(324,1139547610359152754),(325,1135039059975331872),(327,76473745654644879362752685),(328,75264635300050911911919730),(329,995409330391179406),(330,1121513417552896114),(331,66524144861216),(336,416),(337,623994323835348579800001724463),(342,10268762158),(343,79168595681312),(344,13356510112510483324975),(347,64683139704580399163506713),(348,9187564044321865908271),(349,9187514494833447780466),(350,76473745654661923538010226),(351,120410953375858),(352,75264635363083714307473454),(354,463901001410535438),(355,1139547611030061237),(357,10067517486),(359,8486331036855090610223),(361,94569476775983),(362,842273745229897842),(363,1441220604195176480),(364,124259378307186),(365,1892398),(366,626472923849565622568469332082),(367,69521278376644494559854707),(368,10335903790),(370,846779544618713134),(371,424),(372,517946396431958042),(373,842270997189050415),(374,3800385095994014294027),(376,14429937710),(377,432),(378,856720401243530424248489656346),(380,704545),(383,63228831383590),(384,11142914363599935102990),(385,7261672152791911627048988138987567),(386,11806479223651947511833),(388,50031738830877),(389,3481903),(391,62126165327889),(393,968376736503914610),(394,32438814507037),(395,131945153814560),(398,63779392733266),(399,14429692049),(401,32989308665903),(403,463919145969901590),(409,986405979695562867),(411,138553096110173),(415,12282208401),(417,118210050629785),(419,63228831416362),(420,124259646742642),(422,76473745632143375913828466),(428,9335174029561080242357),(432,10470228001),(435,26391433527334),(437,8080637777418975797363),(438,517964540790104090),(440,1695790),(446,139100906021032),(448,916145150349553544317935140914),(453,1116994972370288697),(456,15435980899),(457,3800421135786149535758),(458,1035930176594927674),(466,6368825186185023938097789209231366),(467,138550948626493),(475,3758489632),(482,32989308641306),(483,9335174016363585175666),(491,134704335839346),(493,134155586650226),(494,139104933027954),(495,62126433886240),(500,11437373171306787553299),(502,11142297323721472737327),(503,1693419987324829752),(508,1711436585662906428),(511,14429905041),(512,842273746773524594),(513,50583642456143),(516,1121520566459342962),(518,1040433780785995891),(521,9003029041347177382002),(527,4243215057748501389391),(529,981902925864427635),(530,8338914727845095194738),(532,837770147146154099),(533,9335174021861613166706),(543,75263971167721363864731762),(544,9298276030114432434290),(545,1139547610090455154),(550,1099002566443196530),(552,222652312666118),(556,842274297670320242),(557,130872972157180921396854798),(558,3547451),(566,1139547610761625714),(567,9039742366815723110515),(568,1139547610493157490),(570,463901001343385614),(571,3547439),(572,118209782169742),(573,32989308665882),(576,32438948847642),(577,837769589873303595),(578,3547447),(581,1121520564311597170),(587,6973707030560253460595),(588,3547457),(590,8080637787865074450547),(591,6936818044912748806259),(594,76473745587107379573063794),(595,1139547610493419634),(596,3514703),(597,3449175),(598,1441214006924009504),(599,3514711),(602,1121496924475957398),(604,1441184320109936669),(605,3514715),(607,9298280537012527595635),(608,842273197286178931),(611,4026990624),(612,3449191),(613,13355929148158552530991),(617,8338910223695779127410),(618,3416427),(619,32989040082969),(620,84672462856331),(624,8486204898674880069660),(626,1121528812863414441),(628,8486340006663701348390),(641,14429905050),(644,113809789468811),(645,1139513521673158810),(664,136351656902713),(690,9150620988537844391975),(726,136354877808745),(727,1035930179346415677),(730,3481959),(733,11142297321521979711530),(736,13892788359),(738,1360119526280519694),(739,1396182408629731366),(743,139104596893867),(746,10537361542),(752,139103053766856),(753,3416445),(756,14698537099),(757,13893066891),(759,120409073827982),(760,12550627462),(768,3449203),(772,1695898),(776,13893034119),(778,1360119526213337102),(779,3481963),(782,11476877451),(792,14698537143),(795,131951059410991),(797,11437499272096421175334),(798,118211594215559),(799,14429913271),(806,17833685210871661313736710),(807,136355885326525),(808,10335953035),(814,120410617782426),(817,120409141239986),(830,11806425144171730042905),(831,1139544862251253964),(838,1261591),(848,198465338834984),(855,68723436552224),(862,1139544862318362829),(865,136903762043084),(867,1139547610493149365),(884,9335174029561080512725),(889,101167351930931),(892,12617998493),(893,1072111691360620170398830813226),(898,12282175630),(900,972895730300936330),(903,213308745850927),(904,1639378441600868396),(905,222104838873135),(906,119861331804371),(907,139102986346675),(911,6863017558368784269427),(914,6899906535768877908119),(916,128107534688406),(918,14698111110),(922,16107815056),(925,139102919409821),(926,12282159242),(929,127005942538378),(931,126456051392551),(933,1950141105983324207),(937,10470006845),(938,16912711741),(945,120409074057386),(950,12282183833),(953,121510666354899),(955,986403780940742794),(957,1187983),(960,1974499),(963,1035927977571672118),(967,1630362445313171503),(969,136349643120727),(971,136353804386393),(985,9335151500564874297500),(986,12618554848791562485782),(996,11437499272096421175318),(1005,10537279627),(1018,1414163272303001647),(1031,9187577548526832779416),(1037,124806852042890),(1038,13208332681419566997542),(1039,1117005969499996217),(1040,86321730297995),(1042,13355884112162278826031),(1045,13208386727914703872047),(1046,1116994970222714923),(1047,1080966172666880043),(1048,76473745533047689356681368),(1050,69521167673662056447795350),(1051,1135009369000632363),(1053,13892821131),(1054,101167351963786),(1055,12282110087),(1056,14429905030),(1059,9298140883638609731611),(1063,113811735650449),(1064,16980074653),(1066,990912324880687238),(1067,1139531116342124698),(1069,12282183815),(1071,990912328974655622),(1072,121510733439126),(1075,837755302798901281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x10da015c3af0015 0x19c29085250562 0x940d6831f084a 0x18541f481aa810b) (w 0x161c3a3857b0e1e 0x6b41ab802b010a 0xbcc2428477052e 0x81410182a109aa)) (q (w 0x9405780270ada 0x2c1d681cf098e 0xae0d58614804f 0x60c24980270155) (w 0x8141d24027839e 0x6ac17680450e1e 0x161c1d783e90b06 0x168c0d68565063e))) (q (q (w 0x564296815702aa 0x6ac1d7881e810b 0x12e4191826502f2 0x185404285470412) (w 0x15cc0d680390aca 0x60c2498025105a 0xbcc22e848508ee 0xaa013c00b004e)) (q (w 0xc8c3878179035e 0x724179847704d2 0x2c1d680268057 0xe541d78302804f) (w 0xe617c800b0292 0x21617c81630b29 0x1c02180d100c9 0xfb42e283670afa)))) (q (q (q (w 0x2141148207040a 0xbcc23b81cf05f2 0x2c2b683af0232 0x2a013c025004e) (w 0x9e2cd8027075a 0x16ea021c6a106fd 0x59a032c11302aa 0x8dc142408581ee)) (q (w 0x2084131873b075e 0x1c4c174805b0b1a 0x14a42a18205028a 0xedc06b80d500d6) (w 0x1f2405784b9098e 0x12140c184930c76 0x15b4005802505e6 0x11dc06d40a3804e))) (q (q (w 0x1632052c2f3090a 0x2cc02d8077011e 0x17141b3803f000e 0x81c11285af018a) (w 0x1204191808b0406 0x72c05285370232 0x5ec05181c9039a 0x9c2b682f308ee)) (q (w 0xf0c2384007804a 0x3640d181a108da 0x6b41ab80070886 0x2c1d680270016) (w 0x132401c8060800f 0xe62b6800704a2 0xe4113832300c1 0xe6003856d02f6))))) (q (q (q (q (w 0x68438b80350949 0x110c06c829105a2 0xd5c01c83dd03f2 0x1c0248027035a) (w 0x15b2003c00b075a 0x121423b8025022a 0x17a013c00705e6 0x6cc0db820f02ae)) (q (w 0x60c249822f076e 0x6ca01ac2f3090a 0x1140d5864d04ca 0xebc1f4858505da) (w 0xd5c0d684250b0e 0x35c0058485004e 0x15b41f6815700ca 0x169423a82f308ee))) (q (q (w 0x9e0128007106e 0x132c0d584df0e21 0xebc2c3858507d2 0x164c1848549063e) (w 0x11d40ac852f004e 0x16941f680d700ca 0x121423b83bb106e 0x1c15084d505e6)) (q (w 0x9e00580250ada 0x2c1d7802b0af5 0x9c16b80250416 0x9e2b681830926) (w 0xae17c80d70221 0x35c114822b0221 0xe617c85a507da 0x69c115802b0b29)))) (q (q (q (w 0x15b401280390416 0x9c00382f308ee 0xc3a003c00b075a 0x2e2b8851f0716) (w 0x157a012c07f043d 0x5bc2404027800e 0x11e4015c1c50116 0xac05d403980fe)) (q (w 0xfc02683008057 0x2e403a838a808b 0x9fa02dc5710482 0x17e2cb85950f2e) (w 0x16c01580750072 0xae2cd802706e2 0x18dc005807508b5 0xac01f804d008a))) (q (q (w 0xdc401382f308ee 0x219a005c0270c22 0x1f6c2a0402b8baa 0xf1410480c1000a) (w 0x1c1405b808b0056 0x144013800b06e2 0x116a005c0270c22 0x5740c0402b82b2)) (q (w 0x2e1d7800a8073 0x90423b820501b9 0x4640ad82f307be 0xd82022c0070b2e) (w 0x213c1b0404d8e0a 0xecc0054051817e 0x16e16c86e88017 0x422030c19b0239)))))) (q (q (q (q (q (w 0x12032c7150ee6 0x16c252408f8bd2 0x1cec2ae405b8c62 0x7d429d80d304e2) (w 0x120c0ad831506ce 0x1c2b187870546 0x29631880a386e2 0x79c09a80250b0d)) (q (w 0x33c081814b07ca 0x9041ef81c70e3e 0x11dc05183590c22 0x294005837105e6) (w 0xa1c0c786fa804b 0x3d41468175038e 0x12c06f81f501e6 0x942cf858f105e))) (q (q (w 0xa8426484d5014a 0xdc420282f304a2 0x1084005856d0146 0x12e1458370804b) (w 0x210402d4025804a 0x9c025800b0c22 0x2e1d9802506ae 0x2a012c0450ad9)) (q (w 0x20ec002400b875e 0x1c2af861100a2 0x1cb40a1400b8016 0xb2a025c2df00fe) (w 0x3a4025405180ea 0x2c040807f0852 0xfba025c0070abe 0x1443c9853503aa)))) (q (q (q (w 0x166c15385ad0a4e 0x1c2af82db00a3 0x161c0c184ff0af6 0x16e00585970096) (w 0x20642b826f0839 0x2042ce83bf0d5d 0x162c17d82a90e5a 0x1ac04e832701ca)) (q (w 0x33c1b984290246 0x90c1c882ff06be 0x2c2bd856d0b2a 0x2b425781830926) (w 0x1c2af82510992 0x12c2c3805b05b6 0x178442a404b8b2e 0x2061ff873480b7))) (q (q (w 0x116a04ec27d0171 0x1fc01f877b0c6e 0x14d403a874a8147 0xbcc0ad855f03aa) (w 0x1f6c09d40a58482 0x1c7c0708005019e 0x15ec2cb83590326 0x2ce003855f0016)) (q (w 0x166c059835b0089 0x71c1048541014a 0xbcc12083df08ee 0x12c2b685970516) (w 0x218413c4045800e 0x12e1ee82c103b2 0x2960b4880f04f1 0x19402580750376))))) (q (q (q (q (w 0xd64144835707b6 0x2c39a404b87ba 0x149c1ff85868167 0x60c27f82a700a2) (w 0x2c2bd80070abe 0x15b4025827a80a3 0x157c0228051080a 0x2c0408597000e)) (q (w 0xbca025c0070abe 0x12c0ad856d0e96 0x1d402f40518b2e 0x157c2cd805100fe) (w 0xa2a028c04b000e 0x165c2b680450186 0xb6c022c0510096 0x1141ad80248097))) (q (q (w 0x1fc16f40258096 0xb7c00f8428808b 0x12e005807f04ae 0x1402387db0099) (w 0x942af804d907e 0x20f2012c0b3000e 0x3043b6809303b6 0x1c2af804d017e)) (q (w 0x1460fd8024809b 0x14d202fc3e7056d 0x15b42cd859d060a 0xc540e9818e8103) (w 0x108439d85410156 0xb2411a40b38ada 0xfe41e781b50e26 0x8341f386af0416)))) (q (q (q (w 0x9c413a80b30b3a 0xe443c781190736 0x15b42bd859b0b2a 0x60c28384ff0926) (w 0x180417386170b6a 0x2ce028800b04a2 0x15ec2c583911049 0x2c17386170ada)) (q (w 0x1d413e87048187 0x14405980c2818b 0xe2059c025075a 0x3142af40398082) (w 0xcfc06040c3800e 0x157c0758004818b 0x1db404980c3000e 0x157c02880c500ea))) (q (q (w 0x12049c0070166 0x1c1401680bf107e 0x157c016c3610eda 0x24e04980b3000e) (w 0x2ce05684af02d5 0x143ed80390a4d 0x30e028800b0af6 0xae29380410055)) (q (w 0x30c206807b0139 0x15ea020c051004e 0x6940c9409d8016 0x94272841b059e) (w 0xa6014846e8187 0x5bc23d839507a9 0xe9c26381c70382 0xc9436180290d7a))))))) (q (q (q (q (q (q (w 0x18f404582f70552 0x87c2148479003e 0x104012807f04fa 0x24c1288601004e) (w 0x5141a3401f80a2 0xccc0e38271076e 0x48c363872d0e3e 0x13a41af80cf06e6)) (q (w 0x16d42b783950486 0x20c2014c58705ce 0x70c38f849700ea 0x12e4079854281a3) (w 0xb9c30b81830926 0x16541c8881c81a7 0x71c06880d5819e 0x108404e802901a6))) (q (q (w 0xb9c2da84050776 0x1652014c587004a 0x71c0e1806b064e 0x150c12184e081a3) (w 0x15ec06a80d081b3 0x131c0e380c305f6 0x7c2c38029074e 0x9c00582e70b6a)) (q (w 0x7e049804100a2 0x70c17d806b0165 0x15b2014c00b0186 0x941dd81c701a6) (w 0x5bc3fa40d1880a 0x36403582090382 0xbec067856d0166 0xbcc22e80c30052)))) (q (q (q (w 0x10841d340298016 0xa40e380d1098e 0x7c0258587013a 0x9c04980510082) (w 0x941d68093009a 0x12bc346816c803f 0xaa43cb8587015a 0x7c19e88570352)) (q (w 0xa601380970eda 0x1db40c184930101 0xa60148027012e 0x82408c82810629) (w 0x1c0fd856d0a82 0x7c1798029004a 0x149c01c80508053 0x2c2bd8027067e))) (q (q (w 0x11ec37985348073 0xf410480bd038e 0x15b401c85410156 0x9c0c184930b36) (w 0x211c0f740298052 0x8e4382403d874e 0x1c2af833f0182 0x157c016802900a2)) (q (w 0x20d2014c0070052 0xb603f82bf087e 0xcf413c81d905b9 0xa0c2ce40418916) (w 0x25c3b6856d0082 0xb40fd804d000e 0x9c01283ad0f02 0x106005801f0052))))) (q (q (q (q (w 0x88419d826f0489 0xeb43c0802d009a 0x9c0c184930016 0x1040148025003e) (w 0x1c41b80f8805b 0xa0c014804d003e 0xb41d3826902aa 0x1c17980410ada)) (q (w 0xa400f81fb009a 0x1940fc402d804a 0x1e041a484a48083 0x2c04283dd0f66) (w 0x94014801f0152 0xa0c01e400b804e 0xbcc22e856d0016 0x7c003803900a2))) (q (q (w 0x1e0168029009a 0x1304003400b83ca 0x9610b8006803f 0x1a013c09f000d) (w 0x25400340298136 0xe60fe8006805b 0x1a01ec201000d 0x47c003404b8316)) (q (w 0x14610d8006809b 0x1a032c219000d 0x100400340818be2 0x2562f780068127) (w 0x1a04bc42b000d 0x964003409b8216 0x27e2268006813b 0x1a054c459000d)))) (q (q (q (w 0xb9400340ab86d6 0x30637c8006817b 0x1a061c223000d 0xbac00340d18686) (w 0x35624f800681a7 0x1a031c063000d 0x48400340d98312 0x376073800681b7)) (q (w 0x1a06fc37d000d 0xec00340e1830e 0x39e12680068077 0x1a074c663000d) (w 0x9ac00340eb85aa 0x3ce269800681e3 0x1a07ac313000d 0x1d8c00340f790a2))) (q (q (w 0xce019800681f3 0x1a081c2f1000d 0x17ac00340918122 0x6e00d80068213) (w 0x1a085c725000d 0x87400341118a16 0x29e0538006822b 0x1a050c0a1000d)) (q (w 0x2c01a400784a6 0xd6087824a8017 0x20208cc02703d1 0x13c1b080b7055a) (w 0xb84002404f81ee 0x26429a82ad0102 0x15ec0568243095e 0x157c2ca859b06e2)))))) (q (q (q (q (q (w 0x26606d81030b0e 0x107c1af84070639 0x3cc1a985b50566 0x90c2c5835705ce) (w 0x15ec07bc5870b2a 0x3141b0411d8b36 0x1ddc154813e818b 0xe44048810f02fe)) (q (w 0x90c2af8027003e 0x12bc2ca85870af6 0x1e2048c103015a 0x14415483c705f6) (w 0x167208fc09b03f2 0x165c101811f0272 0x12bc04881fb017a 0x161c04c8405015a))) (q (q (w 0xd5c2bd8595004e 0x252048c10306e2 0xc029877702c2 0xdc42bd82430122) (w 0x40c2c380270b2a 0x2461ab804080a7 0x1bc13080210021 0x12a425d807100da)) (q (w 0x2b41c880e50806 0x162c2af82b3083e 0x462ca857b0486 0x161c02983710122) (w 0x8604c84050206 0x165c01c82030271 0x161c00881fb006a 0xdc404c84050206)))) (q (q (q (w 0x4602980210b3a 0xb401ac337018d 0x8400880398116 0x7a2008c05306e2) (w 0x13c08c83710072 0x4616d80db0022 0x860b981c90365 0x11d407d81130085)) (q (w 0xc2c0a64039858a 0x417f404385ce 0xedc07e808c8003 0x18040048147052e) (w 0x44c12884c91056 0x121406b80210002 0x34228400985e6 0x73c2e381b702fa))) (q (q (w 0x53c0ad87130072 0x121423b80210012 0x97c000811b05e6 0xbfc12884c91056) (w 0x38c070400981ae 0x139c030400d83b2 0x860c1824107be 0x12fa012c025058d)) (q (w 0x38415c80ed0192 0x2d400a80568073 0x19f429a4015816e 0x1e0038586809f) (w 0x13e1798499009d 0x14e00181910139 0x8ea003c0070e69 0x165a029c01100a6))))) (q (q (q (q (w 0xbd40408073009e 0x44029808b004e 0x13e39a80ad0976 0x1d0c0e384ad0b2d) (w 0x13c00680630022 0x1c01282f30932 0x492003c011033e 0x34c00f81910196)) (q (w 0x1cd40088651001b 0x165c3aa83de809f 0x440278053805a 0x28c23c404f800e) (w 0x14328873480af 0x18dc01f845a80c3 0x18403d80b10176 0x13e027801105e6))) (q (q (w 0x13a030c0b10e69 0x1e008800700a6 0x12010c0210b39 0x2da027c0070212) (w 0x14e003804f00aa 0xa4a037c07d049d 0x4dc21b80590026 0xf7c10180d901aa)) (q (w 0x15401480110b2e 0x157a02ac0250322 0xf941b38135035e 0x36406a85cf021e) (w 0x18dc0c280310406 0x941d9819100aa 0x44040806f0b0e 0xc60038053004e)))) (q (q (q (w 0xf7c2c982130a7d 0xc419b859706da 0x22c003806f0b0e 0x14c0408027005a) (w 0x184402740318022 0x7a003c0070062 0xfc0ad8043021e 0xc60088597016e)) (q (w 0x2fc1b080730101 0x1d40624043805a 0xc602180b50062 0x6742cb4007800e) (w 0x1362027c0070022 0xa9c29a852700ea 0x142bd859b03aa 0x13c00380110482))) (q (q (w 0x1e5c3da40538b2e 0x142402ac06b00ea 0xbcc2578057000a 0x23c0038011015a) (w 0x182003c04f00a6 0x13c003807b037e 0x14e118863e800f 0x2b425d81f70b0d)) (q (w 0x440ad805300af 0x1c013804f0116 0xa400286110b2e 0x312003c04f000e) (w 0xc4003404f8eda 0x7c30e8004800f 0xc61d68006803f 0x7c001800d0021)))))))) (q (q (q (q (q (q (w 0x10bc39483c8801b 0x11e442f805b01fe 0x7542cd401f80fe 0x1d401d8535098e) (w 0x2ac01180bb01f2 0x2841018051003e 0x216c00880050066 0x14d200fc00d000e)) (q (w 0xec2cd859d00be 0x2ec10180f900ea 0xccc0558033006e 0x7c42d8503093a) (w 0x42c4401f801a 0x1ac08580b3021e 0x4d42c34001819e 0xf9400084b502de))) (q (q (w 0x76417d80e10832 0x18c210838909ca 0x3dc2cd4001875a 0x114000811c8047) (w 0x61d68011000a 0x1440888131051d 0xe04011801b01c2 0x5c12b82510c02)) (q (w 0x34c05d816f0032 0xeb4000800300f6 0x140c00640018022 0x334026803c8007) (w 0xe0200dc03b0e7a 0x5bc00280470056 0x180400d81c50176 0x75c0ec82f304a2)))) (q (q (q (w 0x400883ad0072 0xc003800d003e 0x2b425780548003 0x7c0018001016a) (w 0x71c1574001801a 0xeb408e400381c2 0x6400b82570006 0x403d80b10176)) (q (w 0x1c008800d003e 0x41d780068003 0x16541a980088003 0xb401a855f0842) (w 0x44018808b004e 0x108c05c40038002 0x1fc0148005004e 0x22c02b80030002))) (q (q (w 0x1c1d78001004e 0x15ec1c985948003 0x2dc01f855f05f2 0x40088031009e) (w 0x1822001c0010086 0x600080030086 0x2bc26381bd0a5d 0x292003c1c70007)) (q (w 0x4119400987ba 0x135c108800a801b 0xd8401680828017 0x9c39e80e6802f) (w 0x41402e40198002 0xe1439a8471020e 0x4f433f80cd0536 0x94006834d00ce))))) (q (q (q (q (w 0x6a2006c00107ba 0x7fc19a8337004e 0xa9c293831f0ea6 0x165c02480110b3a) (w 0x67c2bd800d0002 0x71c18b400d8022 0x400880250012 0x82004c00d002e)) (q (w 0xd6c0cf400d82b6 0x5c0048597001a 0xc5a004c011080a 0x440048531002e) (w 0x16740e6800a8013 0x4429a855f0e8e 0x124042800b8002 0x772006c001075a))) (q (q (w 0x14d42af874700da 0x441d6800d0b0e 0x1d1c0d9400d8012 0x121410180d902de) (w 0xeb400782f3098e 0xeb4005400f8022 0x14c400b855f001e 0x42004c009001a)) (q (w 0xb4c05b400d862e 0x9c07c80e90266 0x4004804b0022 0x206c08081b0801f) (w 0x3d403f80930382 0x5e00080090096 0x2a405380e301bd 0x3cc1ab8317038e)))) (q (q (q (w 0x40048011002e 0x408a401b801e 0x2406280090036 0xdc32783308037) (w 0x9c00c80f901d2 0xd5c04f80f3012e 0x2402583ad002e 0x105438440178002)) (q (w 0x206c078809f0882 0x1fc04981c1000a 0x66000804b01ea 0x64007878101e5) (w 0x4004801b002e 0x12007c3b30013 0x5e01385e9037e 0x1042cb84090251))) (q (q (w 0x440fc801d002e 0x5e00083af06ae 0x414e80dd0015 0x2e004800f002e) (w 0x37400585310019 0xebc0008009053a 0xb41b0400b8012 0x26004800b0c12)) (q (w 0xaf41888387094d 0x2e004800103f2 0x2403980810475 0x202007c735001b) (w 0x3a00bc6090b82 0x660048017075a 0x3e0048017001d 0x214000800b0081)))))) (q (q (q (q (w 0x4c133400b8002 0x1a4003841d0112 0x34418682bb05ee 0x44006800900ee) (w 0xd5c00580010136 0x1652003c00f0032 0x106c17d857b00f2 0x30c32e82a907ae)) (q (w 0x4e12884ab004e 0x104c1f2875307f1 0x8f40098295066e 0xc15081c70bc6) (w 0x404d80110012 0x2c003859d0b0e 0x3400c800f06ae 0x21c093810c8007))) (q (q (w 0x3340ef8389083a 0x2dc101806501de 0xc01680c1016a 0x3c00480010136) (w 0xe00c83570022 0xc008800d02ed 0x45a001c00f075e 0x1ac017803d02de)) (q (w 0x35c05a8015016e 0x2fc2af8017005a 0x6400680030b2a 0x1c12001c0090022) (w 0x39c014800501d6 0x24000800300ea 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h40 h48 h55 h59 h61 h73 h79 h80 h95 h96 h111 h112 h117 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1499 u95 95) u125 125),(R Z3016 u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z558,Z1880,Z3575,Z558⟩,⟨(R u82 Z998 82),Z2233,Z3860,(R u82 Z998 82)⟩,⟨(R Z1259 u17 17),Z2678,Z4111,(R Z1259 u17 17)⟩⟩,⟨⟨Z185,(R Z1547 u96 96),Z3177,Z185⟩,⟨Z664,(R Z1984 u55 55),Z3639,Z664⟩,⟨Z1063,(R Z2300 u61 61),Z3906,Z1063⟩,⟨(R u82 Z1316 82),(R u53 Z2756 53),Z4155,(R u82 Z1316 82)⟩⟩,⟨⟨Z310,Z1752,(R u63 Z3266 63),Z310⟩,⟨(R u32 Z794 32),(R (R Z2112 u73 73) u97 97),Z3763,(R u32 Z794 32)⟩,⟨Z1126,Z2375,(R (R Z3952 u48 48) u112 112),Z1126⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2881 u55 55),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),(R u40 (R u34 Z1810 34) 40),Z3469,(R u1 Z421 1)⟩,⟨Z951,Z2174,Z3813,Z951⟩,⟨(R u32 Z1199 32),(R (R Z2616 u55 55) u59 59),Z4044,(R u32 Z1199 32)⟩,⟨(R Z1441 u96 96),(R Z2962 u123 123),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1503 32),(R Z3092 u59 59),(R u1 Z101 1)⟩,⟨Z615,Z1905,Z3594,Z615⟩,⟨(R u82 Z1011 82),Z2257,Z3874,(R u82 Z1011 82)⟩,⟨Z1268,Z2691,Z4118,Z1268⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1620 32),(R Z3201 u61 61),(R u1 Z211 1)⟩,⟨(R Z718 u80 80),Z2064,Z3686,(R Z718 u80 80)⟩,⟨Z1076,Z2320,Z3912,Z1076⟩,⟨(R u82 Z1329 82),Z2794,Z4167,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1769 u33 33),(R u63 (R u32 Z3273 32) 63),(R u79 Z331 79)⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3787,(R u82 Z907 82)⟩,⟨Z1141,(R Z2379 u112 112),Z3960,Z1141⟩,⟨(R u32 Z1395 32),(R (R Z2911 u104 104) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1839 98),Z3493,(R (R Z510 u66 66) u73 73)⟩,⟨Z961,(R Z2195 u59 59),Z3829,Z961⟩,⟨Z1224,Z2623,Z4053,Z1224⟩,⟨Z1464,(R Z2989 u50 50),Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1515 32),Z3111,(R u65 Z117 65)⟩,⟨Z638,(R u40 (R u34 Z1917 34) 40),Z3613,Z638⟩,⟨Z1025,Z2269,Z3882,Z1025⟩,⟨(R (R Z1285 u73 73) u81 81),(R u53 Z2710 53),Z4130,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R Z1630 u31 31) 32),(R (R Z3224 u125 125) u128 128),(R u65 Z233 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2074,Z3724,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3923,(R u82 Z1103 82)⟩,⟨Z1355,(R u127 (R u119 Z2841 119) 127),Z1355,Z1355⟩⟩,⟨⟨(R u79 Z341 79),Z1792,Z3325,(R u79 Z341 79)⟩,⟨Z922,(R u98 Z2145 98),Z3800,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),Z2488,Z4028,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1404,(R (R Z2934 u59 59) u61 61),Z1404,Z1404⟩⟩,⟨⟨Z532,Z1852,Z3538,Z532⟩,⟨Z970,Z2211,Z3839,Z970⟩,⟨Z1236,(R Z2644 u123 123),Z4061,Z1236⟩,⟨(R (R Z1473 u31 31) u61 61),Z2994,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1534,(R (R Z3119 u123 123) u128 128),(R u65 Z127 65)⟩,⟨Z652,(R u98 Z1949 98),Z3619,Z652⟩,⟨(R u53 Z1038 53),Z2285,Z3886,(R u53 Z1038 53)⟩,⟨(R u18 Z1297 18),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z4138 u48 48) u112 112),(R u18 Z1297 18)⟩⟩,⟨⟨Z276,(R u98 Z1736 98),(R Z3228 u125 125),Z276⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2083,Z3738,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2361,Z3938,(R u82 Z1113 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u119 (R Z2855 u117 117) 119),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z402 u104 104),Z1799,Z3335,(R Z402 u104 104)⟩,⟨Z936,(R u98 Z2157 98),Z3806,Z936⟩,⟨(R u32 Z1190 32),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4034,(R u32 Z1190 32)⟩,⟨Z1429,Z2958,Z1429,Z1429⟩⟩,⟨⟨Z547,Z1867,Z3553,Z547⟩,⟨(R u18 Z981 18),(R (R Z2222 u111 111) u123 123),Z3848,(R u18 Z981 18)⟩,⟨Z1247,Z2655,Z4104,Z1247⟩,⟨(R (R Z1495 u95 95) u125 125),Z3003,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,(R Z3017 u114 114),(R u65 Z24 65)⟩,⟨(R Z562 u73 73),Z1887,Z3577,(R Z562 u73 73)⟩,⟨(R u82 Z1000 82),(R Z2249 u48 48),Z3861,(R u82 Z1000 82)⟩,⟨(R Z1260 u17 17),Z2681,Z4112,(R Z1260 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1552 u96 96),(R Z3198 u61 61),(R Z191 u66 66)⟩,⟨(R Z669 u73 73),(R u119 Z2000 119),Z3651,(R Z669 u73 73)⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z2302 u61 61),Z3907,(R (R Z1071 u81 81) u117 117)⟩,⟨(R u82 Z1319 82),(R u53 Z2757 53),Z4156,(R u82 Z1319 82)⟩⟩,⟨⟨Z316,Z1763,(R u63 (R u32 Z3268 32) 63),Z316⟩,⟨(R (R Z799 u15 15) u48 48),(R (R Z2114 u73 73) u97 97),Z3765,(R (R Z799 u15 15) u48 48)⟩,⟨Z1129,(R Z2376 u112 112),Z3955,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),(R u119 Z2886 119),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u40 (R u34 Z1811 34) 40),Z3471,(R u1 Z423 1)⟩,⟨Z952,Z2185,Z3817,Z952⟩,⟨(R u32 Z1200 32),(R (R Z2619 u55 55) u59 59),Z4046,(R u32 Z1200 32)⟩,⟨(R Z1446 u96 96),(R (R Z2964 u123 123) u125 125),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1504 32),(R Z3093 u59 59),(R u1 Z102 1)⟩,⟨Z618,(R u40 (R u34 Z1906 34) 40),Z3595,Z618⟩,⟨(R u82 Z1012 82),Z2258,Z3875,(R u82 Z1012 82)⟩,⟨Z1274,Z2693,(R (R Z4124 u48 48) u112 112),Z1274⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1623 32),Z3220,(R u1 Z212 1)⟩,⟨(R Z721 u80 80),Z2065,Z3719,(R Z721 u80 80)⟩,⟨(R u18 Z1081 18),(R (R Z2323 u111 111) u125 125),Z3914,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R (R Z2802 u114 114) u117 117),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1780,Z3317,(R u79 Z334 79)⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z3789,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2394 63),Z4023,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1399 32),Z2912,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z512,(R u98 Z1840 98),Z3495,Z512⟩,⟨Z963,(R Z2196 u59 59),Z3830,Z963⟩,⟨Z1227,(R u119 Z2626 119),Z4055,Z1227⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2990 u50 50),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1516 32),Z3112,(R u65 Z118 65)⟩,⟨(R u79 Z646 79),(R u98 Z1936 98),Z3614,(R u79 Z646 79)⟩,⟨(R u53 Z1027 53),(R Z2271 u112 112),Z3883,(R u53 Z1027 53)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u53 Z2719 53),Z4132,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 (R Z1631 u31 31) 32),(R (R Z3225 u125 125) u128 128),(R u65 Z237 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2076,Z3725,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1107 82),(R (R Z2328 u111 111) u125 125),Z3924,(R u82 Z1107 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u127 (R u119 Z2849 119) 127),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1794 u97 97),Z3327,(R u79 Z343 79)⟩,⟨Z924,(R u98 Z2148 98),Z3801,Z924⟩,⟨Z1182,(R u53 Z2499 53),Z4030,Z1182⟩,⟨(R u32 Z1407 32),(R (R Z2935 u59 59) u61 61),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u79 Z543 79),Z1854,Z3539,(R u79 Z543 79)⟩,⟨(R u18 Z971 18),(R (R Z2217 u111 111) u123 123),Z3840,(R u18 Z971 18)⟩,⟨Z1239,Z2647,Z4063,Z1239⟩,⟨Z1478,Z2995,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1535,(R (R Z3120 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R u79 Z658 79),(R u98 Z1950 98),Z3620,(R u79 Z658 79)⟩,⟨(R u53 Z1039 53),Z2294,Z3896,(R u53 Z1039 53)⟩,⟨(R u18 Z1299 18),(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z4139 u48 48) u112 112),(R u18 Z1299 18)⟩⟩,⟨⟨Z281,(R u98 Z1739 98),(R Z3229 u128 128),Z281⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2093,Z3739,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2363,Z3944,(R u82 Z1119 82)⟩,⟨Z1370,Z2859,Z1370,Z1370⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u40 (R u34 Z1800 34) 40),Z3337,(R (R Z403 u80 80) u104 104)⟩,⟨Z937,(R u98 Z2160 98),Z3808,Z937⟩,⟨(R u32 Z1191 32),Z2594,Z4038,(R u32 Z1191 32)⟩,⟨Z1430,(R (R Z2959 u123 123) u125 125),Z1430,Z1430⟩⟩,⟨⟨(R u79 Z555 79),(R u53 Z1868 53),Z3559,(R u79 Z555 79)⟩,⟨(R u18 Z983 18),Z2223,Z3849,(R u18 Z983 18)⟩,⟨Z1248,Z2664,(R (R Z4105 u48 48) u112 112),Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),Z3004,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R u32 Z1501 32),Z3071,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z594,(R (R Z1901 u97 97) u117 117),Z3579,Z594⟩,⟨(R u82 Z1007 82),Z2252,Z3866,(R u82 Z1007 82)⟩,⟨Z1262,Z2682,Z4113,Z1262⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1617 32),(R Z3199 u61 61),(R u1 Z205 1)⟩,⟨Z671,(R (R Z2006 u104 104) u111 111),Z3665,Z671⟩,⟨(R (R Z1072 u81 81) u117 117),Z2309,Z3908,(R (R Z1072 u81 81) u117 117)⟩,⟨(R u82 Z1323 82),(R Z2779 u50 50),Z4157,(R u82 Z1323 82)⟩⟩,⟨⟨Z319,Z1765,(R u63 Z3269 63),Z319⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2115 u73 73) u97 97),Z3774,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1130,(R Z2377 u112 112),Z3957,Z1130⟩,⟨(R (R Z1393 u95 95) u123 123),(R u119 Z2889 119),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1827 98),Z3488,(R u1 Z424 1)⟩,⟨Z953,(R Z2191 u59 59),Z3823,Z953⟩,⟨(R u32 Z1202 32),(R (R Z2620 u55 55) u59 59),Z4048,(R u32 Z1202 32)⟩,⟨Z1447,Z2965,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1507,(R Z3094 u59 59),(R u1 Z103 1)⟩,⟨Z628,(R u34 Z1911 34),Z3596,Z628⟩,⟨Z1021,Z2259,Z3880,Z1021⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2696 u114 114),Z4127,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 (R Z1628 u31 31) 32),Z3222,(R u65 Z231 65)⟩,⟨Z722,Z2067,Z3721,Z722⟩,⟨(R u18 Z1089 18),(R Z2324 u111 111),Z3916,(R u18 Z1089 18)⟩,⟨Z1341,(R u127 (R u119 Z2837 119) 127),Z1341,Z1341⟩⟩,⟨⟨(R u79 Z335 79),Z1781,Z3318,(R u79 Z335 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2131 34),Z3791,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2396 63),Z4024,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 Z1400 32),Z2921,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z522,(R u98 Z1841 98),Z3496,Z522⟩,⟨(R Z966 u81 81),Z2200,Z3835,(R Z966 u81 81)⟩,⟨(R Z1230 u96 96),(R u119 Z2632 119),(R (R Z4056 u48 48) u112 112),(R Z1230 u96 96)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2991 u50 50),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1525,Z3113,(R u65 Z125 65)⟩,⟨(R u79 Z647 79),(R u98 Z1937 98),Z3615,(R u79 Z647 79)⟩,⟨(R u53 Z1032 53),Z2276,Z3884,(R u53 Z1032 53)⟩,⟨Z1288,(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z4135 u48 48) u112 112),Z1288⟩⟩,⟨⟨(R u65 Z238 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3226 u125 125) u128 128),(R u65 Z238 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2077,Z3733,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1108 82),Z2329,(R (R Z3931 u48 48) u112 112),(R u82 Z1108 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 (R u119 Z2850 119) 127),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1795 u97 97),Z3328,(R u79 Z344 79)⟩,⟨Z934,(R u98 Z2151 98),Z3803,Z934⟩,⟨(R u32 Z1184 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4031,(R u32 Z1184 32)⟩,⟨(R u32 Z1413 32),(R (R Z2938 u59 59) u61 61),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u79 Z544 79),(R u53 Z1855 53),Z3540,(R u79 Z544 79)⟩,⟨(R u18 Z972 18),(R (R Z2219 u111 111) u123 123),Z3841,(R u18 Z972 18)⟩,⟨Z1242,Z2652,Z4064,Z1242⟩,⟨Z1479,Z2997,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1536,(R (R Z3122 u123 123) u128 128),(R u65 Z129 65)⟩,⟨(R u79 Z659 79),Z1958,Z3632,(R u79 Z659 79)⟩,⟨(R u53 Z1043 53),(R Z2297 u61 61),Z3901,(R u53 Z1043 53)⟩,⟨(R u18 Z1303 18),Z2753,(R (R Z4140 u48 48) u112 112),(R u18 Z1303 18)⟩⟩,⟨⟨Z287,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3235 63),Z287⟩,⟨(R u32 Z789 32),Z2096,Z3741,(R u32 Z789 32)⟩,⟨(R u82 Z1120 82),Z2365,Z3945,(R u82 Z1120 82)⟩,⟨Z1381,Z2872,Z1381,Z1381⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u34 Z1801 34),Z3339,(R (R Z405 u80 80) u104 104)⟩,⟨(R Z940 u17 17),(R u98 Z2161 98),Z3809,(R Z940 u17 17)⟩,⟨Z1192,Z2604,Z4040,Z1192⟩,⟨Z1436,(R (R Z2960 u123 123) u125 125),Z1436,Z1436⟩⟩,⟨⟨(R u79 Z556 79),(R u53 Z1872 53),Z3572,(R u79 Z556 79)⟩,⟨(R u18 Z985 18),Z2226,Z3854,(R u18 Z985 18)⟩,⟨Z1251,(R Z2671 u50 50),Z4108,Z1251⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3013 u114 114),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1502 32),Z3085,(R u1 Z100 1)⟩,⟨Z600,(R (R Z1903 u97 97) u117 117),Z3589,Z600⟩,⟨(R u82 Z1010 82),Z2253,Z3873,(R u82 Z1010 82)⟩,⟨Z1265,Z2690,(R (R Z4115 u48 48) u112 112),Z1265⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1618 32),(R Z3200 u61 61),(R u1 Z207 1)⟩,⟨Z707,(R u40 Z2021 40),Z3684,Z707⟩,⟨(R (R Z1075 u81 81) u117 117),Z2311,(R (R Z3909 u48 48) u112 112),(R (R Z1075 u81 81) u117 117)⟩,⟨(R u82 Z1325 82),Z2793,Z4163,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1766,(R u63 (R u32 Z3271 32) 63),(R u79 Z328 79)⟩,⟨(R u82 Z906 82),Z2117,Z3786,(R u82 Z906 82)⟩,⟨Z1132,(R Z2378 u112 112),Z3959,Z1132⟩,⟨Z1394,(R u119 Z2892 119),Z1394,Z1394⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1828 98),Z3491,(R (R Z509 u66 66) u73 73)⟩,⟨Z960,(R Z2193 u59 59),Z3826,Z960⟩,⟨Z1212,(R u119 Z2621 119),Z4049,Z1212⟩,⟨Z1452,Z2966,Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1513 32),(R Z3096 u59 59),(R u65 Z115 65)⟩,⟨Z637,(R u40 (R u34 Z1916 34) 40),Z3602,Z637⟩,⟨Z1023,Z2265,Z3881,Z1023⟩,⟨(R Z1283 u81 81),(R Z2697 u114 114),Z4129,(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 (R Z1629 u31 31) 32),Z3223,(R u65 Z232 65)⟩,⟨(R u79 Z761 79),Z2070,Z3722,(R u79 Z761 79)⟩,⟨(R u18 Z1094 18),(R (R Z2325 u111 111) u125 125),Z3917,(R u18 Z1094 18)⟩,⟨Z1343,(R u127 (R u119 Z2840 119) 127),Z1343,Z1343⟩⟩,⟨⟨(R u79 Z340 79),Z1790,Z3324,(R u79 Z340 79)⟩,⟨Z917,(R u34 Z2134 34),Z3799,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2399 63),(R (R Z4025 u48 48) u112 112),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1401 32),(R (R Z2933 u59 59) u61 61),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z528,(R Z1850 u104 104),Z3498,Z528⟩,⟨(R Z969 u81 81),Z2205,Z3837,(R Z969 u81 81)⟩,⟨Z1235,(R u119 Z2633 119),Z4059,Z1235⟩,⟨(R (R Z1471 u31 31) u61 61),Z2992,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1533,(R (R Z3118 u123 123) u128 128),(R u65 Z126 65)⟩,⟨(R u79 Z648 79),(R u98 Z1948 98),Z3616,(R u79 Z648 79)⟩,⟨Z1037,Z2283,Z3885,Z1037⟩,⟨(R u18 Z1290 18),(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z4137 u48 48) u112 112),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1735 98),(R (R Z3227 u125 125) u128 128),(R u65 Z239 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2080,Z3735,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2339,Z3934,(R u82 Z1109 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 (R u119 Z2852 119) 127),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z349,(R Z1796 u97 97),Z3333,Z349⟩,⟨Z935,(R u98 Z2154 98),Z3805,Z935⟩,⟨(R u32 Z1187 32),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4032,(R u32 Z1187 32)⟩,⟨Z1424,Z2948,Z1424,Z1424⟩⟩,⟨⟨(R u79 Z545 79),(R u53 Z1866 53),Z3543,(R u79 Z545 79)⟩,⟨(R u18 Z974 18),(R (R Z2221 u111 111) u123 123),Z3847,(R u18 Z974 18)⟩,⟨Z1245,Z2654,Z4103,Z1245⟩,⟨Z1490,Z2998,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1546,(R Z3123 u128 128),(R u65 Z130 65)⟩,⟨(R u79 Z660 79),Z1971,Z3635,(R u79 Z660 79)⟩,⟨Z1057,(R Z2299 u61 61),Z3902,Z1057⟩,⟨(R u18 Z1306 18),(R u53 Z2755 53),Z4154,(R u18 Z1306 18)⟩⟩,⟨⟨Z300,Z1746,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z300⟩,⟨(R u32 Z791 32),Z2102,Z3756,(R u32 Z791 32)⟩,⟨(R u82 Z1121 82),Z2374,Z3951,(R u82 Z1121 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u40 Z2878 40),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1802 34),Z3341,(R u1 Z420 1)⟩,⟨(R Z941 u17 17),(R u98 Z2163 98),Z3810,(R Z941 u17 17)⟩,⟨(R u32 Z1197 32),(R (R Z2615 u55 55) u59 59),(R (R Z4041 u48 48) u112 112),(R u32 Z1197 32)⟩,⟨Z1440,(R (R Z2961 u123 123) u125 125),Z1440,Z1440⟩⟩,⟨⟨(R u79 Z557 79),(R Z1874 u33 33),Z3574,(R u79 Z557 79)⟩,⟨(R u82 Z997 82),Z2231,Z3858,(R u82 Z997 82)⟩,⟨Z1254,(R Z2673 u50 50),Z4110,Z1254⟩,⟨(R Z1498 u125 125),(R Z3015 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
