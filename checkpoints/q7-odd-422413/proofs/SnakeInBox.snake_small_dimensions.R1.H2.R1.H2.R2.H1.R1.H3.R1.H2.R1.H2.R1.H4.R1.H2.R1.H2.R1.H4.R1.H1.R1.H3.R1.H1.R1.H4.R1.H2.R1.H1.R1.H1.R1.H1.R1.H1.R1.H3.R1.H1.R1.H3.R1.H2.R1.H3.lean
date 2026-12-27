import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 92487031319405306755432466) (lf 193520556802128) (lf 3375481)) (node (lf 114909770817679) (lf 103366643761306) (lf 1974385) (lf 548894)) (node (lf 10537361555) (lf 860233) (lf 1958111) (lf 15435874371)) (node (lf 1515697) (lf 1089988771796639890) (lf 3350935) (lf 1515697))) (node (node (lf 13355786375) (lf 31339772796951) (lf 8781695141208057757862) (lf 9663963152)) (node (lf 12013707411) (lf 106115557187741) (lf 63228563054643) (lf 16107044899)) (node (lf 86322065875085) (lf 5436448843) (lf 3260681) (lf 16643981408)) (node (lf 3288703019) (lf 999917328870719638) (lf 3342663) (lf 3288703019))) (node (node (lf 1138699) (lf 66524279136309) (lf 16712016073) (lf 10200834072)) (node (lf 47830836371475) (lf 106115288670369) (lf 139104933028053) (lf 102266795671606)) (node (lf 106113677893785) (lf 183623811153990) (lf 3178789) (lf 138555109113976)) (node (lf 96218744414351) (lf 14967087315) (lf 3318163) (lf 96218744414351))) (node (node (lf 86321394720907) (lf 136902151184537) (lf 130857051963562) (lf 102265050841116)) (node (lf 101715094462613) (lf 6912811079) (lf 207816020082746) (lf 126456320278586)) (node (lf 10846928735012479320070) (lf 132505178546321) (lf 3506479) (lf 10846928735012479320070)) (node (lf 62126769446929) (lf 68725987057749) (lf 3506535) (lf 62126769446929)))) (node (node (node (lf 1204359) (lf 102266796662930) (lf 16242229475) (lf 3539321)) (node (lf 7674566190327676371080) (lf 35738222026805) (lf 13577312604388730732592) (lf 15435874334)) (node (lf 12550627475) (lf 15638012103) (lf 3227907) (lf 16912449603)) (node (lf 1908873) (lf 696341) (lf 3473729) (lf 1908873))) (node (node (lf 11208417415) (lf 1396146674501730326) (lf 66528037642343) (lf 105562780467216)) (node (lf 12013756563) (lf 105565801365660) (lf 133605898215603) (lf 100067235512366)) (node (lf 103914386137229) (lf 5436448781) (lf 3522833) (lf 16241279077)) (node (lf 4094042157) (lf 6510272597) (lf 3359055) (lf 4094042157))) (node (node (lf 5033385995) (lf 35737953542169) (lf 16040960171) (lf 105563317338136)) (node (lf 84023517438318590189256710) (lf 106115221553312) (lf 2039929) (lf 12214599734)) (node (lf 105563922071704) (lf 1712209) (lf 3309861) (lf 105563922071704)) (node (lf 1071953480082866318) (lf 14832787611) (lf 3490145) (lf 1071953480082866318))) (node (node (lf 96216999387275) (lf 4094124075) (lf 13429788191944442740780) (lf 10469769244)) (node (lf 828750302635278484) (lf 98531217821732469624815622) (lf 8389500989) (lf 138550948364346)) (node (lf 15503581351) (lf 131955422724240) (lf 3359031) (lf 15503581351)) (node (lf 132504104607919) (lf 68725987057693) (lf 3244397) (lf 132504104607919)))) (node (node (node (lf 1543577607) (lf 3825639475) (lf 958565) (lf 3309947)) (node (lf 7674638256168252833928) (lf 33539064438813) (lf 1085498367919587536) (lf 16912449566)) (node (lf 51129237069837) (lf 1044949476249747592) (lf 3350935) (lf 131955757547606)) (node (lf 32438747488267) (lf 14832803989) (lf 3178821) (lf 32438747488267))) (node (node (lf 1188989885655097350) (lf 828762948696850582) (lf 136905372803303) (lf 9664503824)) (node (lf 117108525703317) (lf 1581121) (lf 133605831098546) (lf 117659421818926)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 3391773) (lf 133056342933606)) (node (lf 7315365933) (lf 8120885273) (lf 3539279) (lf 7315365933))) (node (node (lf 10403045515) (lf 12953526455) (lf 16040878283) (lf 126454038577176)) (node (lf 118207768879239) (lf 811075) (lf 16712106216) (lf 133053121708086)) (node (lf 352291) (lf 6510223433) (lf 3326247) (lf 352291)) (node (lf 35737416622125) (lf 14966939803) (lf 3228003) (lf 35737416622125))) (node (node (lf 95667176464518) (lf 3959775259) (lf 139104396091597) (lf 133051376877596)) (node (lf 1269787) (lf 127008023044231) (lf 139104664527037) (lf 12885729344)) (node (lf 100617059360903) (lf 14430150867) (lf 3506487) (lf 100617059360903)) (node (lf 16174686353) (lf 16980353229) (lf 3457393) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 1612345848116068390) (lf 3383707)) (node (lf 5570453523) (lf 35738221912093) (lf 1990771) (lf 12885426211)) (node (lf 10478164998020038606860) (lf 1679563) (lf 3547567) (lf 827488)) (node (lf 12550791339) (lf 5839151127) (lf 3293509) (lf 12550791339))) (node (node (lf 110511187370119) (lf 100617260679318) (lf 16712016103) (lf 136349106503696)) (node (lf 30238650343447) (lf 175926223011888) (lf 112434676543674628493180980) (lf 131953073193006)) (node (lf 19193389082) (lf 15906611405) (lf 3440927) (lf 136355548954736)) (node (lf 166029477404714) (lf 6510157849) (lf 3473751) (lf 166029477404714))) (node (node (lf 13624369291) (lf 16711622839) (lf 130857723248842) (lf 138548666662936)) (node (lf 819738705199775878) (lf 1745101) (lf 16712007864) (lf 12482797626)) (node (lf 1368103) (lf 7583965201) (lf 3359023) (lf 1368103)) (node (lf 62126769446959) (lf 122060556288154) (lf 3359079) (lf 62126769446959))) (node (node (lf 1225023082331250700) (lf 103916399583387) (lf 16175194287) (lf 11677319198)) (node (lf 32437673615379) (lf 1646665) (lf 139104597409980) (lf 136352327729216)) (node (lf 1450151) (lf 16309215443) (lf 3277113) (lf 1450151)) (node (lf 63225610018867) (lf 139103053652125) (lf 3277173) (lf 63225610018867))))) (node (node (node (node (lf 155659) (lf 102816619585683) (lf 1859683) (lf 3424633)) (node (lf 114909770817677) (lf 846779546229620890) (lf 62129722499121) (lf 14362001438)) (node (lf 102814874558603) (lf 598025) (lf 1949918) (lf 16107044931)) (node (lf 1450121) (lf 1744981) (lf 3375425) (lf 1450121))) (node (node (lf 10134610055) (lf 31339772698647) (lf 1071984270166769830) (lf 95667175669776)) (node (lf 10403111059) (lf 139101174472891) (lf 134706483716307) (lf 16241279011)) (node (lf 103914386186389) (lf 6241755211) (lf 3326217) (lf 16912449632)) (node (lf 4094009387) (lf 122060220809366) (lf 3162443) (lf 4094009387))) (node (node (lf 1812045835) (lf 35737953558553) (lf 1117024664621465800) (lf 95667712540696)) (node (lf 30238650327047) (lf 106115490054320) (lf 136355885498580) (lf 105565330604086)) (node (lf 106113677893777) (lf 22415016010) (lf 3195173) (lf 106113677893777)) (node (lf 792729753094504590) (lf 14967087307) (lf 3375457) (lf 792729753094504590))) (node (node (lf 112710479126669) (lf 16711622809) (lf 1941613) (lf 105563585773596)) (node (lf 88520954929289) (lf 6912925767) (lf 2072701) (lf 131953878499386)) (node (lf 10847144907794593103878) (lf 131955422757064) (lf 3522863) (lf 10847144907794593103878)) (node (lf 12953460911) (lf 53332555767837) (lf 3539303) (lf 12953460911)))) (node (node (node (lf 1204363) (lf 133053390700723) (lf 827491) (lf 3187075)) (node (lf 7674638247921714299016) (lf 35738222026797) (lf 1657386792527724592) (lf 16107044894)) (node (lf 12550627467) (lf 13490512009) (lf 3285391) (lf 14362083414)) (node (lf 1044936280432230536) (lf 14832804051) (lf 3506497) (lf 1044936280432230536))) (node (node (lf 13355901063) (lf 1396146124410372118) (lf 66528037642313) (lf 9664225296)) (node (lf 14161240211) (lf 138551351550138) (lf 134156727894226) (lf 102266258800686)) (node (lf 121508719730837) (lf 7315628109) (lf 3391763) (lf 16643981413)) (node (lf 3288702989) (lf 6510272585) (lf 3440975) (lf 3288702989))) (node (node (lf 5033517067) (lf 66524816023605) (lf 15906660555) (lf 10201096216)) (node (lf 100615582834835) (lf 581699) (lf 8121131113) (lf 12214640694)) (node (lf 105563922071696) (lf 6510223437) (lf 3326245) (lf 105563922071696)) (node (lf 1071953480082833550) (lf 14832722075) (lf 3514795) (lf 1071953480082833550))) (node (node (lf 96216999387271) (lf 4094124059) (lf 16980517101) (lf 10469810204)) (node (lf 828746454143238280) (lf 127008023060679) (lf 8389369917) (lf 12885450816)) (node (lf 12282290311) (lf 1728595) (lf 3408183) (lf 12282290311)) (node (lf 132503030849681) (lf 12839492372788570325020) (lf 3309933) (lf 132503030849681)))) (node (node (node (lf 2617319431) (lf 4094074931) (lf 1892455) (lf 3342715)) (node (lf 1204243) (lf 68723570860061) (lf 1085498367919587504) (lf 11677319203)) (node (lf 51131384569883) (lf 1663051) (lf 3449251) (lf 133055269191766)) (node (lf 10994466657705893576714) (lf 16443416725) (lf 3195205) (lf 10994466657705893576714))) (node (node (lf 84122371432583) (lf 101167352135846) (lf 132506789404873) (lf 126453501706256)) (node (lf 116558434312338) (lf 35738222010417) (lf 2007157) (lf 11677728814)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 3522845) (lf 136354877866086)) (node (lf 90673421238059478307651596) (lf 8120967253) (lf 3277139) (lf 90673421238059478307651596))) (node (node (lf 11476787339) (lf 106115288719513) (lf 16040878251) (lf 131951596797976)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 136905574121656) (lf 136351656640566)) (node (lf 417827) (lf 5436416017) (lf 3162411) (lf 417827)) (node (lf 26941189365777) (lf 14161633435) (lf 3260771) (lf 26941189365777))) (node (node (lf 95667109314694) (lf 11584825526706189451290) (lf 138554573168844) (lf 136349911810076)) (node (lf 17044376608787) (lf 117661167575174) (lf 139104664395965) (lf 126456722931776)) (node (lf 127005875364007) (lf 133605092925651) (lf 3522871) (lf 127005875364007)) (node (lf 132504104607889) (lf 14832738461) (lf 3482023) (lf 132504104607889)))) (node (node (node (lf 4765048839) (lf 7852236853) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 82814444134824463330082835) (lf 68723839311917) (lf 7852679267) (lf 14362001443)) (node (lf 88521223397525) (lf 13758980235) (lf 3383707) (lf 15435874400)) (node (lf 11745452171) (lf 5839052823) (lf 3342661) (lf 11745452171))) (node (node (lf 10268844169) (lf 1515577) (lf 136905372803273) (lf 138548129792016)) (node (lf 47830836387863) (lf 175926222979120) (lf 139104933028083) (lf 133052584837166)) (node (lf 19193389078) (lf 14832738445) (lf 3473695) (lf 138554572243056)) (node (lf 166029477404710) (lf 8120967193) (lf 3539287) (lf 166029477404710))) (node (node (lf 13624500363) (lf 136901614297241) (lf 130857723248810) (lf 10469228572)) (node (lf 963853893275631750) (lf 14228750536) (lf 1024115) (lf 117660227125306)) (node (lf 30239724199943) (lf 62128917192781) (lf 3408175) (lf 30239724199943)) (node (lf 62125695688721) (lf 120960373571738) (lf 3408231) (lf 62125695688721))) (node (node (lf 1225023082331250696) (lf 102816351084699) (lf 1958119) (lf 12214255646)) (node (lf 32437673615371) (lf 598087) (lf 139104597278908) (lf 138551351017536)) (node (lf 1515687) (lf 14430134419) (lf 3359035) (lf 1515687)) (node (lf 32439284424723) (lf 1135028616360984732) (lf 3309941) (lf 32439284424723))))) (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 13060808269526108487714) (lf 3449251)) (node (lf 114910844559501) (lf 102816283967642) (lf 1657386792527921232) (lf 786462)) (node (lf 10537361547) (lf 7047028745) (lf 3162371) (lf 16241279043)) (node (lf 1908913) (lf 696403) (lf 3408193) (lf 1908913))) (node (node (lf 11208351879) (lf 1396146674501828646) (lf 1071983720075411622) (lf 100065222246416)) (node (lf 12013723795) (lf 139100906021021) (lf 134706483716275) (lf 16643981347)) (node (lf 121506572230805) (lf 7315497035) (lf 3457297) (lf 15435874405)) (node (lf 3020251149) (lf 122060220711062) (lf 3244363) (lf 3020251149))) (node (node (lf 2885787659) (lf 66524816023607) (lf 16040960227) (lf 100065759117336)) (node (lf 47830836371463) (lf 106115490054304) (lf 138554908754132) (lf 12214362166)) (node (lf 106113677861009) (lf 22415016006) (lf 3227941) (lf 106113677861009)) (node (lf 1071953480082866342) (lf 14967087259) (lf 3408225) (lf 1071953480082866342))) (node (node (lf 112159850864778) (lf 1531963) (lf 68727060930637) (lf 10469531676)) (node (lf 6789122479188201341064) (lf 5839052807) (lf 8389566525) (lf 133053390143546)) (node (lf 12282355879) (lf 114912656949392) (lf 3162419) (lf 12282355879)) (node (lf 11879702673) (lf 68725987057741) (lf 3309929) (lf 11879702673)))) (node (node (node (lf 9799024774) (lf 133053122240658) (lf 860261) (lf 3219847)) (node (lf 7674638256168252850316) (lf 35738222026781) (lf 1657386792259289136) (lf 16241279006)) (node (lf 837755303000948874) (lf 15638077641) (lf 3293443) (lf 14362124374)) (node (lf 1400875) (lf 16443416787) (lf 3522881) (lf 1400875))) (node (node (lf 13356032135) (lf 101717107957911) (lf 13282196222757368004680) (lf 117657408552976)) (node (lf 14161436819) (lf 138551150198940) (lf 134156727894194) (lf 105564793733166)) (node (lf 6936696433977169445004) (lf 6241755149) (lf 3293463) (lf 16912449637)) (node (lf 7315267629) (lf 8120967255) (lf 3457359) (lf 7315267629))) (node (node (lf 10403029131) (lf 66524816023577) (lf 15906660523) (lf 117657945423896)) (node (lf 118207768879251) (lf 614467) (lf 8121032761) (lf 126456051843126)) (node (lf 105563922038928) (lf 7583965261) (lf 3162407) (lf 105563922038928)) (node (lf 1071952929991475342) (lf 14967005387) (lf 3539297) (lf 1071952929991475342))) (node (node (lf 79174434898054) (lf 3959840811) (lf 16175177933) (lf 126454307012636)) (node (lf 828750302635278472) (lf 118210990497927) (lf 14020088509751603462204) (lf 117660629778496)) (node (lf 15503646887) (lf 12470512451469814947906) (lf 3424567) (lf 15503646887)) (node (lf 12953460881) (lf 16980353237) (lf 3285391) (lf 12953460881)))) (node (node (node (lf 4764803079) (lf 4094107701) (lf 1612345848116297798) (lf 3391869)) (node (lf 1812127763) (lf 35738221977629) (lf 1085498367919390896) (lf 12214255651)) (node (lf 51131384569869) (lf 5167996939) (lf 3482023) (lf 136353804124246)) (node (lf 10994520700901422022666) (lf 1098999269653364884) (lf 3227973) (lf 10994520700901422022666))) (node (node (lf 9731907719) (lf 101167352135830) (lf 16175145191) (lf 131951059927056)) (node (lf 116558702747794) (lf 1441187618913452080) (lf 68727597867061) (lf 11677769774)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 3359007) (lf 138553901154406)) (node (lf 1433647) (lf 6510256153) (lf 3293523) (lf 1433647))) (node (node (lf 13624270987) (lf 136902151184567) (lf 16040681643) (lf 133051108442136)) (node (lf 118209782145171) (lf 1679561) (lf 16712106168) (lf 138550679928886)) (node (lf 811043) (lf 7584096337) (lf 3309867) (lf 811043)) (node (lf 62125695688749) (lf 122060556353738) (lf 3309923) (lf 62125695688749))) (node (node (lf 1187857) (lf 103916399648939) (lf 1974511) (lf 138548935098396)) (node (lf 17044376608779) (lf 126457260597382) (lf 139104127525053) (lf 131954281152576)) (node (lf 127005338427527) (lf 16309199059) (lf 3178809) (lf 127005338427527)) (node (lf 1466419) (lf 16980353181) (lf 3506545) (lf 1466419)))) (node (node (node (lf 10134560903) (lf 7852171285) (lf 1071984270166999238) (lf 85771570872336)) (node (lf 10134659219) (lf 68723839311901) (lf 7718330419) (lf 786467)) (node (lf 103914654638235) (lf 1663115) (lf 3178761) (lf 16107044960)) (node (lf 12550758539) (lf 1540278906820018198) (lf 3162439) (lf 12550758539))) (node (node (lf 110511187435657) (lf 35737953558581) (lf 16712081641) (lf 85772107743256)) (node (lf 47832447000599) (lf 106115557171361) (lf 136905641320661) (lf 136351119769646)) (node (lf 157232243359766) (lf 15906480269) (lf 3490079) (lf 136355683172466)) (node (lf 166029410254886) (lf 12691900401952093700120) (lf 3211609) (lf 166029410254886))) (node (node (lf 7453250302387237781643) (lf 12953526425) (lf 130857723052202) (lf 95667980976156)) (node (lf 963870385950048390) (lf 1630279) (lf 1024059) (lf 12483035194)) (node (lf 56628540203047) (lf 62128917192721) (lf 3440943) (lf 56628540203047)) (node (lf 35737416605713) (lf 122059885199514) (lf 3424615) (lf 35737416605713))) (node (node (lf 79724190736521) (lf 103366643826858) (lf 1958063) (lf 12482723870)) (node (lf 10404224881745549475850) (lf 7047028807) (lf 139104060407996) (lf 14362001475)) (node (lf 1368201) (lf 133605092909203) (lf 3391803) (lf 1368201)) (node (lf 63225878470707) (lf 1827031) (lf 3342709) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 16309346531) (lf 3473785)) (node (lf 6493974569610265067656) (lf 1548349) (lf 1657386792527921200) (lf 827422)) (node (lf 12550643867) (lf 14027399367) (lf 3187075) (lf 16643981379)) (node (lf 1908921) (lf 761941) (lf 3440961) (lf 1908921))) (node (node (lf 13355835527) (lf 1396146674501828630) (lf 1908841) (lf 102264245534736)) (node (lf 14161207443) (lf 139101174472861) (lf 134706483585203) (lf 16912449571)) (node (lf 121508719763613) (lf 7315529805) (lf 3490065) (lf 16107044965)) (node (lf 7315234859) (lf 999917328870719638) (lf 3342667) (lf 7315234859))) (node (node (lf 2885902347) (lf 66524279136281) (lf 16040960203) (lf 102264782405656)) (node (lf 47832447049751) (lf 106115489988768) (lf 138555110105300) (lf 117659958689846)) (node (lf 88521156264080) (lf 22414966854) (lf 3260709) (lf 88521156264080)) (node (lf 8781442908838841073806) (lf 14832787659) (lf 3473761) (lf 8781442908838841073806))) (node (node (lf 112160656171146) (lf 4094124083) (lf 13429734148748914294828) (lf 117658213859356)) (node (lf 720660063086346376) (lf 6912794631) (lf 8389501021) (lf 136351925076026)) (node (lf 11745419399) (lf 131955422757008) (lf 3277107) (lf 11745419399)) (node (lf 16174686383) (lf 53332555702301) (lf 3342697) (lf 16174686383)))) (node (node (node (lf 1105927) (lf 133053390676114) (lf 893029) (lf 3244411)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 132507057856721) (lf 16643981342)) (node (lf 1286173) (lf 15638012041) (lf 3326211) (lf 126458199326806)) (node (lf 32438747504683) (lf 16443482325) (lf 3547567) (lf 32438747504683))) (node (node (lf 7305658333200028598407) (lf 100617327796375) (lf 13282196226605860028488) (lf 9664462864)) (node (lf 86321931657363) (lf 138551351550108) (lf 134156727763122) (lf 11677491246)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 3244315) (lf 131956831289446)) (node (lf 4094009357) (lf 6510272537) (lf 3490127) (lf 4094009357))) (node (node (lf 11476770955) (lf 11511308765289750364184) (lf 15906463915) (lf 10201333784)) (node (lf 100615582834823) (lf 680003) (lf 1693419988130267192) (lf 131953610063926)) (node (lf 319523) (lf 5436448785) (lf 3211559) (lf 319523)) (node (lf 1450033) (lf 14967005339) (lf 3162467) (lf 1450033))) (node (node (lf 95667176464522) (lf 3959840795) (lf 16980484301) (lf 131951865233436)) (node (lf 828750302635262088) (lf 127007083520135) (lf 139104664527069) (lf 12885688384)) (node (lf 15503515783) (lf 12470512450370236071954) (lf 3473719) (lf 15503515783)) (node (lf 16174817457) (lf 14832803997) (lf 3375473) (lf 16174817457)))) (node (node (node (lf 2617434119) (lf 3825639445) (lf 1612345848116297766) (lf 3416479)) (node (lf 3422740499) (lf 68723839311925) (lf 1085498367650955440) (lf 12482723875)) (node (lf 10478164998020038606868) (lf 1486229663507824650) (lf 3514795) (lf 138552827412566)) (node (lf 102816082649227) (lf 1761367) (lf 3260741) (lf 102816082649227))) (node (node (lf 10268778631) (lf 101167352037526) (lf 136904835915977) (lf 133050571571216)) (node (lf 1237015) (lf 175926223011896) (lf 112434528969722038816768052) (lf 126455514972206)) (node (lf 157232243359766) (lf 15906513101) (lf 3408159) (lf 133057014022256)) (node (lf 1360113478899417126) (lf 8120967241) (lf 3424599) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 12416639129) (lf 15235375275) (lf 136349643374616)) (node (lf 118209782145159) (lf 1745097) (lf 136905574121656) (lf 105565599039546)) (node (lf 1315106070263595042) (lf 6510223377) (lf 3375405) (lf 1315106070263595042)) (node (lf 35737416622097) (lf 122060556353690) (lf 3342691) (lf 35737416622097))) (node (node (lf 1225023080250834952) (lf 103916399648923) (lf 16175194343) (lf 286750)) (node (lf 32437673631771) (lf 126458200121478) (lf 139104597410012) (lf 133053792796736)) (node (lf 127005875298439) (lf 14295916691) (lf 3211577) (lf 127005875298439)) (node (lf 32439284441139) (lf 139103053717661) (lf 3539313) (lf 32439284441139)))) (node (node (node (lf 11208302727) (lf 1499191) (lf 1071984270166999206) (lf 9663922192)) (node (lf 10403094675) (lf 95509714816837451367415836) (lf 7718199347) (lf 15435874339)) (node (lf 121506840682651) (lf 1679437) (lf 3211529) (lf 16241279072)) (node (lf 102266259726474) (lf 122060220809414) (lf 3211591) (lf 102266259726474))) (node (node (lf 13490069641) (lf 31339772813337) (lf 16175145161) (lf 10200793112)) (node (lf 30238650327059) (lf 106115557105825) (lf 139104664576213) (lf 138550143057966)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 3522847) (lf 138554706460786)) (node (lf 97318524477583) (lf 12691900407449651839000) (lf 3244381) (lf 97318524477583))) (node (node (lf 1155085) (lf 16711688377) (lf 129757540335786) (lf 100066027552796)) (node (lf 1253401) (lf 5839069255) (lf 942139) (lf 12483076154)) (node (lf 56628003266567) (lf 132505178579089) (lf 3457327) (lf 56628003266567)) (node (lf 62126769446957) (lf 1810525) (lf 3457383) (lf 62126769446957))) (node (node (lf 88520417992841) (lf 103366643826842) (lf 16040911023) (lf 12885426206)) (node (lf 102814874558611) (lf 663625) (lf 1139544861982818492) (lf 786499)) (node (lf 1908903) (lf 16309182611) (lf 3277117) (lf 1908903)) (node (lf 63225610002451) (lf 6510321745) (lf 3252619) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca3a1c379073d 0x11a23a2c62f03b6 0x7843564747881e 0x764314474983b6) (w 0xd02311c7490c46 0x78431c474986aa 0x1d3630c85d88e97 0x1d4620d874f8b06)) (q (w 0x160c3a9c6190a69 0x15723abc1370eab 0x1d6e2ee87598c0a 0x1d7638d84290e41) (w 0x194a3afc6190b05 0x1ce438e87618776 0x133c28a86068ec7 0x14642c647658bbe))) (q (q (w 0x177430285388b1b 0xaec28b858a8ecf 0x181430147698a7a 0x10723b5c5870c07) (w 0x18642ac476d880e 0x1dc63a985c28edf 0x18642e147738276 0x15ee30c857a8eeb)) (q (w 0x8d23bbc5150bbd 0x1dee11c877982f6 0x17ba3afc75f0ab1 0x146429f477d8c32) (w 0x17a23c0c1390eff 0x11a42a287838bfe 0x11a43c185948f0b 0x172c293446985a6)))) (q (q (q (w 0x1e0e0cc81cc8a4f 0xa023c3c15d036d 0x6e40788789831a 0x146c29a85590272) (w 0x33c0b882368a37 0x1e2e25184588ab3 0xaea3c6c20504f9 0x17cc29d478f83b2)) (q (w 0xa3433747918abe 0x19e40cc867c8f27 0x1e5e06883a48f2b 0x17bc15d84cd0919) (w 0x81c00647998b06 0x159630585648f37 0x17623cec2450449 0x15422e479f8efa))) (q (q (w 0x1e4409c47a18392 0x9ac3d2c1bd0f47 0x2e409d47a784d2 0x1eae0a086ee8f53) (w 0x107a3d6c46b0921 0x12ec25747af82e6 0x1ece23584588f63 0xae43dac7550275)) (q (w 0x1bec15086e88f6f 0xa9c15286d68f73 0x95c07247b98f72 0x1ef62e585c88f77) (w 0x1f0620087bf8b16 0xb223e1c5f30b59 0x172c2d747c583de 0x15b23e3c5610b5f))))) (q (q (q (q (w 0x1dc420045138a26 0x404082800c8f93 0x15f630b857c8f97 0x1f3636e82a50e45) (w 0x166a3e0c7c10571 0x1f3e2a582d30a22 0x157a3e8c1730389 0x16240dd855f8a2a)) (q (w 0x15a630c85688fa7 0x1f5e11487d58b06 0xb4c2de860d0b25 0x1f6e28b85708fb3) (w 0x16da3eec53d0452 0x1f7e29c85b78c0a 0x14e229ac77d0a69 0x14642fb47e18a26))) (q (q (w 0x1f6c11547e3891a 0x28c06e47db8a7a 0x146628c85628fcb 0x1bb436382450e29) (w 0x1fa61f882da8fcf 0x1b1c3f5c3ad0da5 0x18523f7c6c90fdb 0x145c29e46158c2e)) (q (w 0x1bbc12287208fe3 0x18342a147f38d92 0x15822bbc1570aee 0x145e29e81bb0a2e) (w 0x151c100850b0acd 0x14f62c882d28a17 0x14460ab85110a95 0x85e16982170b36)))) (q (q (q (w 0x13522a5c0510399 0x42c14047f58976 0x1fe60bf84d88fef 0x9f23fdc2a304fd) (w 0x170a3fec27f00ae 0x20060dd87ff8ede 0x200e35981970019 0x712402c37b0745)) (q (w 0x66422e48078332 0x202e0f482c29013 0x116a3c2c78502ad 0x1f4c15c480d880e) (w 0x204630c85a8901f 0x10c439d48138b86 0x12ec26848158e6a 0x20663e1853a902f))) (q (q (w 0x15b240dc4710929 0x4ac05a456d8eb2 0x27604e812b8722 0x19f23acc6050b55) (w 0x136c26e868d040a 0xa3433a481d8d22 0xa34372481f851e 0x10a420c48218ce2)) (q (w 0x20963b4813a9047 0x1cac2bbc577049d 0x65c2a58280904f 0x49405a454b8a02) (w 0x722092c09f0722 0x1e4409d4829832e 0x3dc336482b8376 0x8d2416c6e10d12)))))) (q (q (q (q (q (w 0x17c2417c0cb0406 0xeb435e48318a2a 0xcdc23948338d62 0x20de0eb82ba906b) (w 0xaba41cc107028d 0x160c15b483b820e 0x20fe2b681bc907b 0x1504420c60b0a09)) (q (w 0x133a421c157000a 0x160c15c4845884e 0x6e43af82b8908f 0x141c28280049093) (w 0x141e1c583fa8a0b 0x212e12182450cad 0x106a3c4c2870f11 0x14542b7484d82ba))) (q (q (w 0x15c02c8460909f 0x1254186836490a3 0x15423048538926 0x91415d485580a6) (w 0x2166235845a90af 0x16222d4c77d0b51 0x13da28ac5f10a2a 0x91433f45f188d6)) (q (w 0x1fa61f687e88efb 0xdec1ee485b87aa 0x1f54113485d8212 0xe8242fc2b70fab) (w 0xf241404861819a 0x219608483d690c7 0xe022efc84f0bbd 0x10cc248484f871a)))) (q (q (q (w 0x168e30585a290cf 0x18d2434c2a309f5 0x764435c6b903ae 0x188c435486d836a) (w 0x21be12386f890d7 0x1772438c37907b9 0xa4c33146058c0a 0x12440c284948527)) (q (w 0x15b62b681b690e7 0xa1243ac4c509a1 0x15a42f7487783ea 0x10642ef822890f3) (w 0x21ee21384d88bbf 0x21f6268818709a9 0xf7243fc18509b1 0x157c0dc4881863a))) (q (q (w 0x158e3f185629107 0x16423f1c513044d 0x210616980051082 0xb12442c4f3098d) (w 0xb6a443c2c70302 0x100c2564889861a 0x223610282389117 0x55a447c2050509)) (q (w 0xa1c27e47cf8f9e 0x224e22084d09123 0x17d244ac4f3055d 0xde41d145cb8b96) (w 0xfc418c83d8912f 0xf5c1c784aa9133 0x142c0ab489b86ea 0xcd419d808a8a17))))) (q (q (q (q (w 0x203623d880c8677 0xcc61ee833107ad 0x227605482770219 0x4ea44fc2050961) (w 0xada450c2270fc2 0x129c26148a3853a 0x229e0f78492914b 0x22a62808431092d)) (q (w 0x4da455c1410589 0x11bc22c48ad81ee 0x17262e585c8915f 0xa022e5c31d08c1) (w 0x1f8411348b1850e 0x21f2459c1370fc3 0x20cc35948b5897a 0x22d445cc3fd116f))) (q (q (w 0x22f61aa84849177 0x107a45fc19d111d 0x7b416448c1886a 0x5ac12b82369187) (w 0xa8445548c5819e 0x166e2cd82d2918f 0x3c409b48c98696 0x233615388aa9197)) (q (w 0x5be239816f1181 0x1182467c4ab097e 0x1e7c20a48d18806 0x10a41aa879f890a) (w 0x23560ce879a91a7 0x235e104800b033d 0x15ca46cc2f5073d 0xac1d145738b1e)))) (q (q (q (w 0x111428148db873e 0x22ec1ea838f0956 0x2374223850291bb 0x9ec0cf48bb9176) (w 0x1d242d4848491bb 0x236c46c48df86aa 0x23861aa848a91b3 0x2372471c7f90465)) (q (w 0x2376258846100ae 0x1e7a472c1070cb9 0x98c26c879f884e 0x234c35e83af0c86) (w 0xb8c1aa88dd0806 0x14041fe86b10d66 0xccc23183d507b6 0x11b435b86b90672))) (q (q (w 0x235a469c8bb05b6 0x107c016816d11aa 0x11842638439083a 0x101c23d84ab0962) (w 0xb6c199846f11a6 0x10143cf48bb9176 0x170413185d509b2 0xea432182d30b32)) (q (w 0xd5417183ab075e 0x126435a86930d5e 0xc7c35c86b708c6 0x1ac41ba82db08da) (w 0x1a4e35988bb06f2 0x20ca3cfc0c7026d 0x22ec35983790d26 0x173c30585908d27))))))) (q (q (q (q (q (q (w 0xdd416d459185a6 0x235e214841491a7 0x8ca46ec181046d 0x5ec26c48e784a2) (w 0x23a62038439083e 0x165416948eb88f6 0x1a4e47586928b2b 0x23b620f802d05e5)) (q (w 0x5fc21248ef883a 0x20ca479c41d11e3 0x1acc34988bb06f2 0x22ee21884d08d27) (w 0x236247ac4bb09ed 0x1f2446548f787fa 0xf7c1aa8679018e 0xb6c198831907aa))) (q (q (w 0x1acc35486b10d72 0x1fa447a48cb91ee 0x8d247dc6bf11f3 0xebc321825b019e) (w 0x42c0848205001a 0xcc435884dd0d56 0x1acc46588f705b6 0x1002198c69311f6)) (q (w 0x10542ec86190b86 0x190c13184d9084e 0xf6a30cc6b7075e 0x18641ef83e911ca) (w 0x1ae41aa84dd0d56 0x116420186b705c6 0x1ac416d83190d66 0xcc4280869311ee)))) (q (q (q (w 0xb4a198c69311f6 0x131c25545998b32 0xcc446c88b68c33 0x11a60d684689197) (w 0xcc619888b91195 0x190a45cc42f0829 0x232e1dd83a3019a 0x4ea472c43d0921)) (q (w 0x14fe2c780b70a7e 0xd0c47bc8130801 0x17cc29d813891f7 0x23f61a285ad8b5a) (w 0xd2419a83db01e2 0x1ac433c82e311ca 0x11d418c850307fa 0x23fe23a850291cb))) (q (q (w 0xeb435949018662 0x1af448083fd0d62 0x1a4c16d833111ca 0xae435643318d6e) (w 0x240608583dc91cb 0x89a198c8b50661 0x236441948b5818e 0x13da481c6b30662)) (q (w 0x235c35c490587da 0x1dac15b49078d6e 0x17763ac85dc8ed7 0x1d6635c89070e92) (w 0x22da2ecc7750bb1 0xcc648183fd0662 0xf523bac2a104fd 0xb8c3a448b7866a))))) (q (q (q (q (w 0x241e052800c9207 0x20cc1fe83a311b6 0x12ac35984bd00b6 0x101c22c880d0962) (w 0x2426198847b0d26 0x2424485c31905b5 0xcc4203847b08b2 0x3c414243318d26)) (q (w 0x243612182ba9213 0x243e11a80290465 0x2d2488c25509a9 0xff443849138142) (w 0x21ae158886a90e3 0x64a442c38f1109 0x104425c419382a2 0xba616582e88973))) (q (q (w 0x65218bc2cd062d 0x1034216419582a2 0x10be206842e885b 0x80225bc411096d) (w 0x53c0b0420182a6 0x119e207846682c3 0xdb21b7c2cf06dd 0x53c0b1436d859e)) (q (w 0x5560aa840482c7 0x12202c6a5104d 0x143c002450d8a1a 0x1628480048a1f) (w 0x55a04dc52b0135 0x150c0ab45098a82 0x15062a281568a57 0x55a2a1c54702ad)))) (q (q (q (w 0x155c0d941578a92 0x15162c982d28367 0x1382169c59705a5 0x184427045478c1e) (w 0x138630984e08a93 0x26a298c6170a61 0x17cc292409b8c2e 0x14a62c785288a4b)) (q (w 0x173a299c58f0a65 0x182c2ce45578c16 0x1536305854c8b1f 0x14aa2a9c60b0aa5) (w 0x18342a2452b8c1a 0x164e2ff85d08a8b 0x1502002c5ff0009 0x17fc2ca45418bfe))) (q (q (w 0x165e2f685d28b2b 0x150a290c5ed0a41 0x17b416945438bda 0x14b62e0852c85a7) (w 0x14322cec5c10b69 0x17042cc450d8b82 0x148e2c085228b33 0x143a2a8c5810aa1)) (q (w 0xb440aa450f8b02 0xe3445241558816 0x160614682b68817 0x122a2dac0a70ef5) (w 0x12c22e0c2b90a2a 0xd1a2e7c4ad071a 0x11dc28145d18b5a 0x17b614d85108ba7)))))) (q (q (q (q (q (w 0x122a2f9c4bd1175 0x143c2eb45ff9062 0x18363bf813a8c17 0xd642d6c5ad0685) (w 0x18460fa888a8c1f 0xd12309c2a309f9 0x214163461785ce 0x4c2042c2a10266)) (q (w 0x118c22c48278162 0x22961c684fa9117 0x121248ac0b70749 0x94006491788c6) (w 0x246e2cc85e49233 0x247623385990bd5 0x236c48fc0a30019 0x16400649218746))) (q (q (w 0x236c1ea83d70146 0x24961b889238746 0x2184493c0d10019 0x24a6260887c90c3) (w 0xf62495c23b1145 0x130427b492d81e2 0xdac18983d4925f 0x24ce13c819e9263)) (q (w 0x145615d85150919 0x9fa2dac0ad0b69 0x9c1d3493583ea 0x24e626184f6926f) (w 0xfde1fb83f905b5 0x12421fcc5e908cd 0x124a233c309060e 0x1db22f4c495061a)))) (q (q (q (w 0x101c30c476d88f6 0x24f620384589277 0xdcc255493f88f6 0x5b411b4373897e) (w 0xb6c1ba83309283 0x16542df83ea9287 0x16fe1fe892287d7 0x2516236831908b1)) (q (w 0xff423589251271 0x25260f982c8928f 0xba23d6c4750f59 0xcac234494b8002) (w 0x10a4234c485091a 0xc7449983d6929b 0x13f422c845b071a 0x11d423585f11272))) (q (q (w 0x1abc35a894d0d72 0x102435f83df0d7a 0xde449149338826 0x14442f3492387fa) (w 0x250e18c8942929f 0x2546438810507f5 0x254e19882eb073d 0x25424aac3fd0a05)) (q (w 0xcc418e82d505ae 0x21841d0495186f2 0x255e020850490c3 0xe7c2df82eb0fd1) (w 0x41443845bf87fa 0x256e069889692b3 0x22023c0c7810b99 0x137c35588818216))))) (q (q (q (q (w 0x257e23d850292bb 0x2586085831d07b1 0x258e085831d07b5 0x3aa4b2c2dd0689) (w 0xc4c1a149679226 0x1a4c16a847292d3 0x107a349c47b127a 0xa024b5c4250612)) (q (w 0x3c409c496d8546 0x25c623584fc92df 0x20441a249738546 0x25de189834692eb) (w 0x11d4235878b0be1 0x25e61aa83448f17 0x171c2f789330801 0xb741a087c31022))) (q (q (w 0x1adc00680d10742 0xf542df81090626 0x251c35c835507ae 0xe8635f83fd12c2) (w 0xa122dfc2f10749 0xbb41d24933841a 0x1afc23782db128f 0x1aac4b0800d09b6)) (q (w 0x24e435d83fd09be 0xdec1b8800d01a2 0xecc1dd86430742 0x1afc3558961076e) (w 0x1af435d84db09be 0x20cc491883307fa 0x11ac233839e8743 0x137435f846788ea)))) (q (q (q (w 0x1f263e4813692f7 0xe8c05b867901ee 0x19744bd86b906aa 0x1afc1bc87e907ea) (w 0xff426f84dd0d76 0xff447f465d87be 0x1d224bec83312f7 0x4241ee831311ee)) (q (w 0x218416e82ed001a 0xff44ae83bb0c86 0x32430c6b906aa 0x118c22f819d0f2e) (w 0x1adc2048429090a 0x10042e3883112be 0x245c22f48f787be 0x1adc204819d0852))) (q (q (w 0x23dc17682eb001a 0x190c20085c71062 0x21841bd83c70776 0x1fa44be86b906aa) (w 0xff435d84db0d7e 0xe8432e86ab07be 0xa12430c6bd1066 0xe7c47bc2ed0f36)) (q (w 0xfec083887108ae 0x254416a82d70c32 0x245e1bc83fd0662 0xff448b84670fd1) (w 0xb741cf491786f2 0x41c43883130eb2 0xb5c30c83fb0806 0x1af4198895305aa)))))))) (q (q (q (q (q (q (q (w 0x21c23acc37907fa 0x340858953863a 0x1fa41cf82ed1196 0x21841bc89170eb2) (w 0xff41d0865d0d56 0xa021d0c8330d7a 0x19760ce81038206 0x1d661ec80ab0701)) (q (w 0xb14076809d01dd 0xd342328484813b 0x20ce18983d888cb 0x1aca430c2050465) (w 0xfa420043a18742 0x245e11d82b69197 0x25761f983ef05b5 0x11644bec33908e5))) (q (q (w 0x229c0e788e492ff 0xc6416d843b0bd2 0x13f422c84c1050e 0x239623584750be2) (w 0xd124c0c5a30a79 0x26161aa898385c6 0xd5435c843b0f59 0x246c21649878692)) (q (w 0x262e2d4848a9313 0x8e24c6c2550585 0x13d4140498f841e 0x264e17183469323) (w 0x26562308057033d 0xe7a4cbc0d70b7d 0xb6c00682eb06f6 0xb224ccc319063a)))) (q (q (q (w 0xe3c43a499b84c2 0x136243ac4311176 0xf5245dc4930302 0xa421147598eb2) (w 0xb6c2df82f1086e 0x266623d83191332 0x109c4cec26309b1 0xebc1d5864308d2)) (q (w 0x1abc35a8401070e 0xff44af446989c6 0x11bc16d499f8d62 0x13624d1c4fd1343) (w 0x4041eb49a584c2 0x26a62d78992934f 0x22e24d5c2a709f9 0x22ba2f2c5990bca))) (q (q (w 0x42400648af8632 0xbc44b083d91173 0xebc35883fd1332 0x98c0bd86430846) (w 0x11ec494843909b2 0x98c1d786429333 0x13644cf83a1135b 0xe844cc87e9086e)) (q (w 0x162c18989a89333 0x11ac23a88e508b2 0x171c23448e58742 0x240c4d487c30bea) (w 0x1404457446986aa 0xc4c220875905b6 0x26b4494846909b2 0x102447286b90d62))))) (q (q (q (q (w 0x1acc35889990d6e 0x11a635f86ab0742 0x11bc27e827908bd 0x832472c3191132) (w 0x267e13e82810152 0x26b622489a989e2 0xa1c4d7c7b5056d 0x25544d684fd1363)) (q (w 0x1ab432186a90172 0x8ec12f826304b2 0x239416d844109b2 0x11a41fe892510fa) (w 0x1aac4cc84090742 0x1aec26d86bf09be 0x260c35b44698d66 0x10042e188111332))) (q (q (w 0xf7c1d087e9130e 0xe9405b813a924b 0x1ea435449998612 0x136413182590c86) (w 0x249435883fd1332 0x261c20085cd0efe 0x1acc23483df0fd2 0x1afc26f86ab0cf2)) (q (w 0x11a61d086bb09b6 0x1aa6457850111c9 0x140c472c47b0811 0x8e24c3c6a9124b) (w 0xd2445449998406 0x26ce12c84d8935b 0x11ac23a843d1175 0x26d601d80ec9177)))) (q (q (q (w 0xff41988309073d 0x250c34949b786f2 0x2e409b4693886e 0x33c0bb82369287) (w 0x26ee12d84d49373 0x5524dec20504fd 0x105423285918b22 0x16ac40886050bde)) (q (w 0xb8c1d583a9068a 0x12041aa86930d6e 0x1afc24c86af0d6a 0x1a4e4db86b1084e) (w 0x1ad624289750bdd 0x1a4e21e86930d71 0x21c4258845711ed 0xcc41cf89210f36))) (q (q (w 0xde41fe895111b6 0x267432143319246 0x1aac19886b1075e 0x1acc34986bf09ba) (w 0x21f2198c3a108d2 0xcc423486438976 0x155c28443318742 0x130416d43a182aa)) (q (w 0x1fa449782da88d3 0x1aae0ef85108d27 0x12da35bc0c70275 0xb122fdc5990bf6) (w 0x42c45f46b984ba 0xdf406a83a28d7f 0x248625e84aa91ef 0x229a497c3750955)))))) (q (q (q (q (q (w 0x81c14248a7886a 0x269e1bf89a692a3 0x11c616c84711271 0x133a4dbc4391339) (w 0x172424649bf8436 0x270e05d813a9383 0x22824e2c2e311f9 0x2b41c049c78172)) (q (w 0x272e20384ac9393 0x133a479c40711e5 0x29c00649cd8fe6 0x154c0ca49cf8052) (w 0x67414049d18a12 0x27560cb828093a7 0x6ac1948389042d 0x6e208bc119022e))) (q (q (w 0x9343694217831a 0x275e2e684008713 0x324ecc1990509 0x101c23049db80ae) (w 0x277e26e86c093bb 0x14224f0c75f0371 0xd7c40d49e383a2 0x27960e881569037)) (q (w 0x72a4f3c1070501 0x66414049e980d6 0xf6405583d493d7 0x27be12e82c893db) (w 0x3fc09849f183da 0x11cc49e49f3854a 0x27d60b481c4927b 0x27de14080a904f9)))) (q (q (q (w 0x136c36e82050e3d 0x1fa41eb49f989ba 0x27f60ac81ba93f7 0x6ea4ffc4630915) (w 0xcbc1b245638ac6 0x280e11782849403 0x12c23ebc7d70575 0xde42584a058412)) (q (w 0x28260d18842940f 0x24ca505c3791409 0x5cc11b4a0d832e 0x1f5e12187d6941f) (w 0x199a508c19f08c1 0x28561468a1387ea 0x8d2175c2eb05b5 0x285e4c7817b041e))) (q (q (w 0x21da50cc1db0c4d 0x243243bc22b031a 0x1d7c0db490d83b2 0x160c2b482248ebf) (w 0x287623a8a109437 0x117a50fc4f30989 0x288618c83d90672 0x288e01280270849)) (q (w 0xf62512c1d91091 0x240648083810716 0x289e0c781911085 0x1c6a1c5c38b0701) (w 0xdd44fd4a2982ba 0x22944fd4a2b85b6 0x107a452c2d707da 0x5640db4a2d8862))))) (q (q (q (q (w 0x28c621d8490945f 0x13e41e3827508bd 0x13d443143c789ee 0x118428083d890c7) (w 0x111c1e685029467 0x13ec13b8a32946b 0xf0427d486390c6 0x218c22482750a06)) (q (w 0x2b410483c7146a 0xf1e25d84ad0956 0xcce22d833308c1 0x19f4431c35911f9) (w 0xd642464a338c4e 0x4bc16482ae946b 0x28de51486c8825f 0x28e62dc87c3068d))) (q (q (w 0x1b8c34580f70cdd 0x28f626e87229477 0xb8c46f4a3f8dba 0x1a0c34586890d0a) (w 0x290606388a091bf 0x116a521c3550685 0x1d22522c33308e6 0x116c18984631316)) (q (w 0x15524c5c35508c2 0xf7c30945558a1a 0x14448c4a4788c6 0x27dc48cc1c9038a) (w 0x42448c4a498502 0x29361fe86829497 0x13f427c838f0985 0x5c40678238949f)))) (q (q (q (w 0x294e23c81c494a3 0x109252ac96b05e5 0xb8c3764a57880e 0x101c20f4a598de6) (w 0x6040bd81c494b7 0x297e16e842494bb 0x9f2530c74d082d 0x20441a14a63841a)) (q (w 0x299e235849294cb 0x8e2534c37d0745 0x11ec2114a6b82e2 0x29be25d84f894db) (w 0x11823c1c47d0f05 0x2b413f4a718332 0x2972539c10907ba 0x97c1644a758332))) (q (q (w 0xe8c46d80d894ef 0x27a60b389e894f3 0x70a53dc2af0501 0x29f60f2816700d6) (w 0xd8a50dca1b0569 0x123e19b830d091e 0x29fe01180290395 0x8dc11989070a02)) (q (w 0x2a0e3f484fc9503 0xf62542c17f09a5 0xc2543c31d020a 0xd92009c3030026) (w 0xda2544c2d705b2 0x10021b3c36705aa 0x10a4243436986aa 0x279a546c1d91517))))))) (q (q (q (q (q (q (w 0xa8c16149e7854a 0xc0c00a8030951f 0x561ab807b068a 0x124a181c47710cd) (w 0x51a433c43108ee 0x97c5474a9187ea 0x2a561d7863e9527 0x1a3254bc1ef151d)) (q (w 0x1fa427d4a9989be 0x2a761b082da9537 0x107a54fc10707ad 0x2c50e4aa18872) (w 0x107c0b681690412 0x118449e88d5086a 0xe8a46ac40708f6 0x2876179893d87fa))) (q (q (w 0x11ec0cf816912d6 0x2b4052805b080e 0x20741044aa38012 0xb6c1ba84ab097e) (w 0x2a8c00682ef0632 0x2a52551c05b080e 0x12ac1c9868501d6 0x101c18c82db06ea)) (q (w 0xac47781870d06 0x1e6c17882ef0042 0x16c203847b1546 0xbc41be800c952b) (w 0xbbc1bf800c86fb 0x2a5425885cf1216 0x3254ac40700b6 0x2a961bf8aa3863a)))) (q (q (q (w 0x262a553c7c70375 0xb0c342867f03b2 0x5ec0bc81690cf2 0x186423584f10d16) (w 0xbbc4b58aa50956 0x2a5422d82dd05ae 0x28724c5c40708f6 0x3250ec009014a)) (q (w 0x12ac25f8a1d02de 0x173c22d831d06ea 0x2a54199898b05b6 0x23520b7c40708f6) (w 0x101c16c85cf06e6 0xccc4d086188667 0x24fc20382f106fa 0xdd4467433382de))) (q (q (w 0xd6435a437385b2 0x1a2c0c2808b0c3e 0xb6c4a2833d066e 0x109c511802106e6) (w 0x118c16e88ef05e6 0x101c23d816f127e 0x21c402b833286e7 0x11ec0b7846106e6)) (q (w 0xd5c3424333880e 0xdce045861f068a 0xdca1bec4dd0d21 0x6f42b085af02f2) (w 0x21540cd804f0cf2 0x5bc230818d05ba 0x25ac0ac830b060e 0xdce203847b0666))))) (q (q (q (q (w 0x186405484ef07b5 0x341bf84ab0962 0xccc16b82ef06e6 0x23ac203816f127e) (w 0xbbe1ef84fc82df 0x1db4203847b11e1 0x19f20b7c16f0667 0x1364347437386fa)) (q (w 0x95426c4619875a 0xeb41d8864e8d6b 0x195c1d78720919f 0xeec32648cf919e) (w 0xeec31f48d58e16 0xb224c5c68511e3 0x2b410749a184a2 0x235438a4a1d894e))) (q (q (w 0x236254ac8cf11ab 0x1c7a552c39f0612 0x712554c655075e 0x2941074aab80a6) (w 0x140a556c2370466 0xeb437c4aaf88fa 0x2ace1fe83a49563 0x72a3d0c19b0f41)) (q (w 0xcf40324aab9556 0x2ade0b7868c956b 0x2ae60c2817f0395 0x2aee1cf830909b1) (w 0x241a55ec4d91529 0x2afe13f8281032e 0x2622560c47f0a05 0xb7e20682cb05be)))) (q (q (q (w 0x262613082a10589 0x11b6236831908b9 0x197a561c3550d9d 0xa343e04ac581ee) (w 0x287e1c78a1e8f83 0x25123a1c3fd0e85 0x11f4404494588ea 0x2b1e0a289f09013)) (q (w 0x2622453c477114d 0x12fc48249898282 0x27d623f89f4920b 0x29aa533c47514cd) (w 0x11f43d04a6b81ae 0x104620885fa8f43 0x1c216fc2e305bd 0x1aa2037c06f000e))) (q (q (w 0x2c506407187e2 0x2160a180848bf7 0xd12354c3f1130d 0x131a4c3c2e306ae) (w 0x8c49b44c78546 0x1db420388ec926f 0x6e00d816091db 0x18720b0c3570c75)) (q (w 0xb8c20c4a0d86ae 0x2b2e2eb81549593 0x1cd2566c4dd0e2d 0x8c11b4acf85c6) (w 0x2b4e1ab863495a3 0x1d0256ac0571231 0x67a56bc7350852 0x2b6622c805b80b6)))))) (q (q (q (q (q (w 0x16c49f4adb88b6 0x253c216405b901a 0x20361ac862e885b 0x253e39884290e79) (w 0x292252aca550849 0xfd427d4add8332 0x2b8605180d895bf 0x170c4bac2e312e9)) (q (w 0x2b9619e806695c7 0x8d2573c0a304fd 0x11342494ae981a6 0x2bb61f4868495d7) (w 0x13f2460c4771181 0x63413e4aef8792 0x2bce1c684c495e3 0x15fa57ac3590c6d))) (q (q (w 0x78c161457f8a86 0x66423e8a4895ef 0x2bee1bc88da95f3 0x2bf607a80f30a1d) (w 0xa1257fc10707b1 0x1ac0e64b018216 0x1174472845e9607 0x2c16051828491cb)) (q (w 0xac11b4b07846a 0x218401482349613 0xff41d34b0b840a 0x102c1e484fa961b) (w 0x2c462138a34961f 0x1352589c10b0019 0xfd432d4b158982 0x2b460128ad0962f)))) (q (q (q (w 0x1312186c30d09b1 0x5c40e64b19840a 0x2c1e1018b069637 0x215258ec47d08c1) (w 0x187a58fc78308fa 0x35411a4b2183b6 0x2c960b982329647 0x1ad2593c16d14a9)) (q (w 0x136c3464b2982fe 0x34065898a9657 0x1a3c26d868d117e 0x5ac15186911652) (w 0x262e13c8251046a 0x262c14280a31625 0x8cc0b58251046a 0x35c11b498b84a2))) (q (q (w 0x262c151881c965b 0x2cbe0f189f49317 0x2cc64aa89830d05 0x136c346816f0d12) (w 0xd2420085c31022 0xa8c348868507d2 0x1a0a599c2a10cb6 0x10f43478955075a)) (q (w 0x1a140f78b33092e 0x1d0c3414b3388ea 0x109c20c82dd05c6 0x1a3412f8b3589b2) (w 0x11f433c815d09b6 0x19ec1b485c30e9a 0xfa4599868b1316 0xa8432d82a30d22))))) (q (q (q (q (w 0xecc2c84b378d0a 0x10a42328417076e 0x1d344188b370d1e 0x5741b485c30b8e) (w 0x1a0426d847d0cf2 0x1a4434283e90d0e 0x1a2c150865b0546 0x11964c5867b1666)) (q (w 0xda42e188111661 0x1a4434283e906aa 0x1a2c150865b0546 0x119634484651666) (w 0x11942c8c4db156d 0x1362232c2a30d22 0x2cba2e3c25f0872 0x1f4c15a498b8332))) (q (q (w 0xcb40d787ce856b 0x170c03c82b90802 0xeac1d485250b06 0x4e4597c53b0ea6) (w 0x59411b4b3186ae 0x1d6c0dd4b3384ae 0x8dc06781468eb7 0x2ce621e84d8966f)) (q (w 0x10ba59dc4bb09a5 0xd7c16d491b9236 0x2cfe151827c967b 0x2ce25a0c47510b1) (w 0x2e43264b4384be 0x5742ef4b45818e 0x191405d86c68bbf 0x2e43284b45968a)))) (q (q (q (w 0x1ffc0dc4b4782ba 0x2d2e0ae882a9693 0x2d360dc87c70685 0x2d3e369815d0e65) (w 0x225a5a8c477083d 0xc1c3a14b5387fa 0x2d5e3b9836896ab 0x1bbc31781d70571)) (q (w 0x2d6e063822896b3 0x2d76267849b082d 0x1e7420b84b30c21 0x180c2898605099e) (w 0x106c18988d08c23 0xae25afc2e31326 0x90c15b4b6183b2 0x2d960b5823696c7))) (q (q (w 0x7ee04a81fb0455 0x8ca5b3c33d08e5 0x136c38f4b6984aa 0x2d6a5b6c72316d7) (w 0x157c10b4b6f8ae6 0x2dc61fe870a842f 0x1c2a5b9c1d71049 0x2dd61fe8685018e)) (q (w 0x2dde38b8adf0ccd 0x21b643686230de9 0x23604681830111 0x16625bcc4b50741) (w 0xa5c2f64b7b87c2 0x20c41aa848c8bdb 0x6644f34b7d8b12 0x137c14583a096ff))))))))) (q (q (q (q (q (q (q (q (w 0xd6c4a684008743 0xecc1db859b06b7 0x17541ad85989703 0xecc1db849b02aa) (w 0x180c41887bd099e 0xadc2c385890b16 0xd6e12582890852 0x86c25c86ab0bf9)) (q (w 0x86e15b84cf0766 0x126e1f283e10b35 0x2ab25bdc3e516f5 0xf7c57f4b838932) (w 0x1ebe0c287ae970b 0x1d1a5c3c0b10701 0x2ae420f4747834e 0x2e2e12085109713))) (q (q (w 0x10025c6c96b05b5 0x1624418848b09ce 0x6e25c7c58b0f7a 0xcac2cc85eb0e8e) (w 0x122c200842b0766 0x162c41887bd091a 0x6743fb442b8b12 0x1d1e1bf88648bd7)) (q (w 0x10a446b801b082d 0x1fde0cd81c88037 0x1ef400d85511701 0x16242c5874d1062) (w 0x153400d48d78b06 0xa2430085090e9a 0x77c46b82b70436 0x2e0210dc42903b2)))) (q (q (q (w 0x17843a687bd0bde 0x1aac284854d0036 0x7640ef821b0496 0x109451182f28437) (w 0x1a4414454d92d6 0x235e1f486669053 0x247428884b509d9 0x10041a583b30b36)) (q (w 0x1ef41db85850c2a 0x101c4604a238b16 0x23060ac815d0e1e 0x134a5c0c0fb0a09) (w 0x137436d4b918862 0x101c0b48aa09727 0x15041fc4b9588fa 0x150607b866687f3))) (q (q (w 0x8aa5cbc1e11469 0x5044f74b9982b2 0x2e7623c85029737 0x2d8a5cfc1e31735) (w 0x19345a282430faa 0x30c28247d58d8e 0xd842f982da9743 0x1c422f9c8a906be)) (q (w 0x78459d88a9887a 0xadc15c823b0fce 0x10d45334ba38dda 0xedc19583ea974b) (w 0x1c54200848b070e 0x2cec41887bd06ba 0x6042c4858b0e22 0xa1c15c81e7030a))))) (q (q (q (q (w 0x43c38b870d0dfa 0x118c1774ba7839e 0x20c43de848b0802 0x1f9a177c5890b16) (w 0xbbc15d823b0fea 0x79c3888ba986ba 0x2e4c38b81cf174e 0x12cc4224bab8dda)) (q (w 0x13dc24987150fce 0x11e42358bad91ea 0xfaa5d7cb930e2e 0x10041958301070e) (w 0x7841ae848b091a 0x20c43de8baf0e22 0x161c2c4858b0c06 0x1bf414381271746))) (q (q (w 0x43c5c987170e1a 0x25c438b4baf8dda 0x2e4c38b83f51726 0x18b45d58baf1763) (w 0x2ea25d9c70b027e 0x2ebc5d9871103c2 0x4fc385862d1756 0x2ea65c987170dda)) (q (w 0x2bc211802b01b9 0x1c3c07680ef08fe 0x1c2a5d5c4cf0852 0x132c2464baf86ba) (w 0x180c4188bab175e 0x1f9c5d185870b12 0x1c4459d862d0e2a 0x6040f281790306)))) (q (q (q (w 0x73c14381e7030a 0x20c45d7848a8997 0xaec0f285890c5a 0x13f425d84630fce) (w 0xfd437681cf09f6 0x1c5c26581e70e22 0x29fc03644cb9726 0x2aac16d835f01da)) (q (w 0x5fc55c8189097e 0x124c2f484f7030e 0x1c5c2358479092a 0x13d42f44ba39726) (w 0x1c5c23c8ba307ee 0x5a452d4ba39726 0x109c214870f08fe 0xadc2c38603099e))) (q (q (w 0x23d425987150fce 0x1bb45c9871709ee 0x10a44e5870e9757 0x16244188355090a) (w 0x1bb438a87e7056e 0x118c278887d0e16 0x2e4c38b82871756 0x2ea42658ba30e22)) (q (w 0x12165c9871707ea 0x1c3c0b4840712d5 0x181c41888bc8997 0xb6c2658429099e) (w 0x132e385846308de 0x12cc25d8715097e 0x1c5c27d871109fa 0x12ec3f3847d1726)))))) (q (q (q (q (q (w 0x181e5c9871709f6 0x181a4e5c3b30b35 0x1c5c2428bb107ea 0x1d4c09c44859726) (w 0x3dc5d1c5830c0f 0xaa25d4c28d0572 0x73c5d44bab890a 0x1a0c24286670dda)) (q (w 0x17a43f44ba98db6 0x2ece1aa87c09763 0x11e44b8846b1761 0x1f9c23e84ca976b) (w 0x12cc25d84bf0e2a 0x12ba265c4fb09fa 0x2ede26585030782 0xadc2c587bd06d1))) (q (q (w 0x1c2c5db84bb0fce 0x199c14684cb07be 0x2ed4388847d0dda 0x1b6c2428ba91756) (w 0x18b2242cb930e2e 0x2e9e38581e5174e 0x1bb25d4c7530275 0x132c38849b19362)) (q (w 0x26c41fa84cb92e2 0x90c5a28b930e2e 0x26c636386ed0c9a 0x2eae3a9826f026d) (w 0x4dc29c82670fc5 0x1a0a5dac26b0fc7 0x2d8a4d8c4851362 0x250e4a187530b06)))) (q (q (q (w 0x26c4333828d01ee 0x1b1c36d84850c9a 0x160a242c6830dda 0x1f545b189b19756) (w 0x19341218b45176a 0x137c38947d58d8e 0x2ee62358866976f 0x2ce25ddcbb70db5)) (q (w 0x12145dd4bbd84c6 0x1c5c5d384ca977f 0x4e2265cbb70dda 0x132c3338ba781ee) (w 0x1bb415c85830ea6 0x1c42265c1cf0d06 0x1c2c2278a43175a 0x2a41ed8313038a))) (q (q (w 0x11f40ac8209015a 0x15a440886030f3a 0x1f9c15b85830b0e 0x7d437686c70e2a) (w 0x2eec3218b930e2e 0x2e4c5df84cb0e2e 0x4fc55a44cb8db6 0x2a40508131026a)) (q (w 0x129450e8a050016 0x199c10584fb09fa 0x2efc2658287051a 0x1bb45c987170db6) (w 0x7f424287128417 0x121636386db03ea 0x82c37687d50d05 0x30c2aa420b8db6))))) (q (q (q (q (w 0x1144568193017e 0x14c41398119034a 0x160c2c287530af6 0x1fd45db419381ee) (w 0xadc11d87e7034b 0xfd433381930dda 0x6d4363869b0dfa 0x1bb450a83df0d06)) (q (w 0x1c5c36d84850416 0x12cc2f841939726 0x121625d84fa8417 0x2a52265c18714cd) (w 0x2a522bdc193173e 0x16160c982c304ba 0x1da3eac4791761 0x545c580310356))) (q (q (w 0x109c38784cf0c2e 0x12cc2788493114e 0xd5c34d870d0be2 0x149429c8603076e) (w 0x1de09c853b0f86 0x23f44a6894b062d 0x169403b87110c1e 0x16542cd859f0a3e)) (q (w 0x170c20083e70a8a 0xecc29d87531062 0x18b41ab8139076e 0x37c12e82c9028a) (w 0x3dc280870d0dfa 0x199c54a87170db6 0x78c363857b0b0a 0x1c2c5c98193155e)))) (q (q (q (w 0x100203bc6830e2a 0x18b41ae81ab8f02 0x97438882c9028a 0x3dc1ef84f50faa) (w 0x147e36d8b9f0cce 0x2a5428f825d0585 0x1c5c0c9807703c6 0x1de341870b1726)) (q (w 0x1dc0d2c25f0349 0x1b6c5c987170326 0x64e56686da80ef 0x105c20d82fd085d) (w 0x147e21b84d8885f 0x4ea2bdc6031089 0x5740de45858446 0x3e607c8b808c2f))) (q (q (w 0x105a3c0c0bf1741 0x55421747d582aa 0x252e0aa841a908b 0x15a43ce826d0c2d) (w 0x57415b85830ede 0x1b1c37687150fce 0x1ac43d28682942b 0x1e96137826d00ee)) (q (w 0x1dc35886c702ba 0x10ec47c4ab58db6 0x764388846b14ce 0x8ec3fa48f9839e) (w 0x1c4c55a88f91436 0x1b6c0ae8a1509be 0x64c03b86b10d8e 0x1e9436d48f98dda))))))) (q (q (q (q (q (q (w 0x160c2b486c70f3a 0x1bb43f38715056e 0xb6c25f892e8f4b 0x1e94497c15912d6) (w 0x1c4c23d8407115e 0x1c3c0c986db09be 0x101c1e347a591f2 0x1e9426f8713142b)) (q (w 0x64c36d88f90e1e 0x2a3443c879c8f4b 0x15b43ce487982ba 0x11ec203896b02b2) (w 0xb6c0ec88790e1e 0x118c235846f0e22 0xfd427d84fd097e 0x137c13382690e26))) (q (q (w 0x1dc35886c70e2a 0xa3433382870326 0x15b637686db0f4a 0x137c5bb84bb0e25) (w 0x1e94143828d0ada 0x64c27186db0dda 0x1e963c086828adb 0x2cf243cc4870e21)) (q (w 0x23e624a85e9120a 0x1c44316846b08ea 0x286e0e781d503a6 0x10a438881ef14cd) (w 0x643054ab5884e 0x182e20b841902aa 0xecc2cb85f90971 0x12e620b84cf02aa)))) (q (q (q (w 0x185a2fcc6030c0a 0x1c5427185f90aba 0x1a0a0fbc1f702ba 0x6f42b087f1027a) (w 0x7dc110826f02ba 0x15b426f8ab504da 0x1dc35881930e16 0x7de36387150db6)) (q (w 0x1bf430580bf0d05 0x1ac4363815d0d36 0x26c28645f980ee 0x64413885f905ce) (w 0x17542ce836d037a 0x12e40aa83b3043a 0x180420b8419099e 0x15ac2b4855f0eee))) (q (q (w 0x1a6c37e82250ade 0x1b1c0ae870b09c6 0x137c55a80770d62 0x64c2b687150db6) (w 0x14b4064409b83ee 0x55430585d501f6 0x105c20c81fb0032 0x144c30282730456)) (q (w 0x185c2ad855d0afa 0x91c0ae869b0dfa 0x15cc3d2822a8033 0x175c0aa84170bc6) (w 0x6440c78b8b0a12 0x7dc04d82410032 0x1c3437e815d156a 0x1dc35886c70d36))))) (q (q (q (q (w 0x137c38a856d0326 0x6f435840198db6 0x3ac0a080b48137 0x1db4185825d01da) (w 0x8a4213864d016e 0x180c28984cf0776 0xb6c363809b0aba 0x1c3c203847b115e)) (q (w 0x26e03b809a8193 0x26c2b087f10279 0x12cc1bf80c90442 0x9b425684b10b9e) (w 0x1dc36381f504de 0x1a0c203870b0326 0x1b6c26f87130e1e 0x904284409b8ada))) (q (q (w 0x15cc09e82250f02 0x1c4452185b10efe 0x9c44ee88590626 0x6f450d818d0322) (w 0x1a6c38686fd0376 0x1c4c203847b0e16 0x17c0d940c989be 0x286c27e813308c6)) (q (w 0x142415383f50282 0x3c407b80f90cce 0x1a6c38686fd04e6 0x30c5a280bf144e) (w 0x144c112822b0482 0x156c2ae876f0afa 0x1c3437e809b0192 0x64c35886c70d36)))) (q (q (q (w 0x1c3c2b686830e2a 0x1b6c26f87130032 0x101c457892f00ee 0x1c4c00c870f08f6) (w 0x660c986db09be 0x6202fc25f0fe9 0x15b40c986db034a 0x6a40c781b68033)) (q (w 0x126455a87d48137 0x3e605682088193 0x1fa416d84bf09f5 0x17bc4b8887881f7) (w 0x26c333876f07ea 0xa1c0d481b10522 0x18044df84b88137 0x8942b785690eee))) (q (q (w 0x178c28c81bc831f 0x63c5c585d70192 0x1c340ae8ab50136 0x1c4c27186c70d36) (w 0x5644b580fa8137 0x101c45786830f4e 0x1ac404d870f08f6 0x15b4385819300ee)) (q (w 0x641348267050e 0x6636d84df0e26 0x1c4c00c805f0e29 0x64c36d856d09be) (w 0x11ac23a84948033 0x101c25f8b8c80bf 0x2d14341407788f6 0x3260eb82b48137)))))) (q (q (q (q (q (w 0xef207dc7910371 0x2a720c7c5450b7a 0x27f411b419186be 0x1edc2c180b70ede) (w 0x29fc48341a58572 0x5cc50782331556 0x5943d08a808367 0x7ee0f384ca83ef)) (q (w 0x23fc23581e703ed 0x2aac54041f78032 0x1c440fd81f6843b 0x8862f48a8283ef) (w 0x620fbc1f70325 0x95c326429184b2 0x1c5438580190776 0xb9e2038bb6856b))) (q (q (w 0x6a185c0cb0019 0xa2c29583a10a9e 0x163415d82b90496 0x1e64246874d0bee) (w 0x1b6c34d870d06aa 0x6e2148019043e 0x5542eb835b0d55 0x1c3c00d84df0436)) (q (w 0x1b6c34d870d0dfa 0x6e38a8019043e 0x6c0d982e70f5d 0x64358870b0db6) (w 0x64c37682b509c6 0x2cea00dc6b103ee 0x1b6c5db81f7830a 0xa2e0b281ca8437)))) (q (q (q (w 0x140c42a81651501 0x2a1410e428b8516 0x86c14584090976 0x86e14880190a06) (w 0x86c0b98b951559 0x1ac400d80190522 0x2b6442c401b8326 0xc8c1a1421b8812)) (q (w 0x10041db83b307d6 0x160c2c588110f7a 0xa1c15482b9021e 0x1bb4385870d0dfa) (w 0xa2e1a4819309c6 0x13f41ef87c11425 0x6143d683490516 0x11ac376870b0db6))) (q (q (w 0xa2a148c1cf0326 0xb6c1af862d03ae 0xaa41fb85f1097e 0xa4402f85e91506) (w 0x64c23586ed0e2a 0x6c0da821b0036 0xc0a10dc19308d6 0x11ac02d428b86c2)) (q (w 0x6d436d821b176e 0xae202dc1930036 0x764385828716fa 0x86e214801b0dda) (w 0xf7c1fa8bb30ccd 0x6e2148c70b09fa 0xb9e15c82b584d2 0x2a342fb858d0a32))))) (q (q (q (q (w 0x76410d829108c6 0x1c4438a870f0db6 0x16c00d86ed0326 0xa460ac84188437) (w 0x160c3b783550855 0x1da181c70d0dfa 0xfdc27e84fb08de 0xae4143828d0cce)) (q (w 0x1b6c0b6896b0606 0x6420381d909c6 0x86c5db87110e2a 0x1bb438586db00b6) (w 0x125a00dc01b0326 0xb6a02dc43306c2 0x9643fa4077920a 0x86e36d8bb70032))) (q (q (w 0x64a181c35f0d25 0xb6a00dc01b0436 0x96c28f435b904e 0x17dc2c682e686db) (w 0x10a43cc848d0ede 0x76423d870f0e2a 0x1c441aa847d0d62 0x1c2c36d821b08ea)) (q (w 0x6e00d81930dda 0x8da10dc1651559 0xb9e09d8159016e 0xe8626084470eb1) (w 0xef637d81d70371 0x1b54215c245056d 0x91432f44338df6 0x14ae0cc81c88973)))) (q (q (q (w 0xae411e81dd02ad 0x126c5bd85ed056e 0x1d4c2e185830802 0x1a3c1ab81dd8d6e) (w 0x1cac35286f90e82 0xeb41d587ef0e0e 0x75c42b452d872e 0xae43c481b88a9f)) (q (w 0x8dc0c68a2e8ab7 0xa1c07880b70502 0x1dfc15c81390276 0x40a2b5c58d0a32) (w 0x2dc3db4103832e 0x40c1438b330adb 0x16760b2821c8207 0xd141cd84eb0f6d))) (q (q (w 0x16c42e683570802 0x167419881d70ad6 0x322cec3ad0d1e 0x73c41785590206) (w 0x1ccc16e84228207 0x5e41ab8983068a 0xcc42b585b1030a 0x1a3c2ce81cf0206)) (q (w 0x14b41d686f90e82 0xeb431c41038296 0x1d02081c1030ab3 0x14b42ac459d875a) (w 0x16f61ab84008a5b 0x40e08182570a59 0x27dc53e80690019 0xabc0f281990392)))))))) (q (q (q (q (q (q (q (w 0x17e6157827e8a5b 0x182e2c187530d6d 0x14b6081813f0a59 0x185e2e6877f0d6d) (w 0x3f6002852f01f9 0x89c07881f50bf1 0x13b426d84b68a5f 0x14442cc85fd064e)) (q (w 0x228c0e8823d13ca 0x160c2e182b90802 0x1adc29b87530c2a 0xfa414e83ab0752) (w 0x1d0433986d30d1e 0xeb4383872b0d4a 0x4fc558852d0662 0x1e440de44b78206))) (q (q (w 0x6342fec13b0a5b 0xa140ac80b70f13 0x323c8c233046a 0x1e9615787a193a6) (w 0x1ebe41787a7918a 0x42c3eacb0b0019 0x215e0ce8a7a904f 0x118243cc8c50019)) (q (w 0x8dc13d81770812 0x3458580cf046a 0x20bc3d7810b07a2 0x1ebe26d873c82ef) (w 0x40c25b813f02ed 0x12de35b86d282ef 0x1ebc102896f0bf1 0x228c2c18753096e)))) (q (q (q (w 0x1be43a086730d1e 0x4fc0bb823b075a 0x290434241038206 0xa1c30582b682ef) (w 0x5dc0fa868504fe 0x1bbc36487f3020e 0x5640eb882a82ef 0x8d41198803016e)) (q (w 0xa1412b88c5105e 0x1bbc342862f13f2 0x40c3918177020e 0x136c10044b78296) (w 0x15a4297879e925f 0x31c45185830ea6 0x19a434286c90fe6 0x17e2297c7230dde))) (q (q (w 0x2c4a4b7c72313f2 0x26fe4178235019e 0x25bc12b872313f2 0x40c25b813f0a5e) (w 0x12de21e86ce8207 0x12da4fec3570c49 0xe72509c62503c2 0x8aa167c2cb059e)) (q (w 0xcc20a9c153029e 0x2e3c15c4a1b8332 0x284e4fe8a13096e 0xcc4513c1d71091) (w 0x29fe0c686250332 0x75c1984a818d6e 0x2472318c6310332 0x10040d68483064e))))) (q (q (q (q (w 0x74450d41ad89da 0x120c0a985108907 0x135425981ad0936 0x8f431883ab0752) (w 0x170c16782b9056e 0x185428985b70b06 0x2a0429b85390ea6 0x9fc1438a7f018e)) (q (w 0x10f424b4153850a 0x10f4403886a8907 0xae40ac81cf09b2 0x1d4c28985830456) (w 0x7d435b80c70a72 0x18c450984d88c63 0x121c569463182a6 0xacc26c8427087a))) (q (q (w 0x20c42e182270802 0x14e429d87530a26 0x20da48ec0c70d6e 0x1734198824f0b1a) (w 0x150c20081990af2 0x1b2c34a862513fa 0x1ada2a1c4c9123a 0x284e0eb891d81f6)) (q (w 0x13ac27485430501 0x18c4143829b052e 0x54e0a981f501be 0x286e0838103027e) (w 0x10ec2f78b970d15 0xc641a082db1022 0x12f425383db0626 0xd5c30c84d5084e)))) (q (q (q (w 0x29fe1438a268683 0xa1413f818d0f2a 0x1a2408382e30682 0x187c26d85910d1a) (w 0x4fc08182651436 0x31c3f0879e8683 0x40c13183408fc3 0xa7e2bf829e8683)) (q (w 0x1364252843d1489 0x2e5c40a457f89aa 0x1f0c4c184d9084e 0x58435b853b1062) (w 0x1a4409f863b0206 0x40c13183410daa 0x286e0bf82368683 0x13e140804f0269))) (q (q (w 0x2dc0e2886b0f6d 0x5fc0c2843d046e 0x34027828704ea 0x2c6405884d9118a) (w 0x96c417813f1376 0x96c08388e3009f 0x238a540c3410206 0xd0412d8a81103a)) (q (w 0x12f448943418206 0x2792540c4d501d6 0x9ec2bf4a8d847a 0x40c54ec0a9041a) (w 0x2ad6157827c9557 0xa7427488bd0cdd 0x13b420781ac959b 0x10f456682b915a7)))))) (q (q (q (q (q (w 0xeac1d484d9084e 0x20c42c185c3059e 0x14ec3a986150b6e 0x31c3cf85370a72) (w 0x76425b84d8959b 0x664198884915b3 0x634566865f053a 0x2cf6171884c959b)) (q (w 0x14e4198866d0c0a 0x197c3cf8199080e 0x12cc2018acd07d2 0x1cda566c4b1095e) (w 0x31c3e483551672 0x136c33886d107d2 0x3c455a83cf159a 0xd040818aab159b))) (q (q (w 0x2dde01d80ea9557 0x2df61b4881509b1 0x1294212802b1501 0xcc40ae873509aa) (w 0x9ec11581591606 0x17925c0c03303ea 0xd441a583a905c6 0x13243e4836916fa)) (q (w 0x15222f2c72d0e12 0x9941d585498b32 0xf8c1f3872d0e12 0x2e0425884030bca) (w 0x144c06386750932 0x1d4c2e185390c0a 0x62a2f2c0f10f3e 0x5740e781d9102a)))) (q (q (q (w 0xcc40de81b902b2 0x157c55a818d0332 0x3c436a879f0a76 0xcc2f2c5e5041a) (w 0x42c1e78109001a 0x52c0818aab0daa 0x2aae08182630682 0x11845bec4a509a9)) (q (w 0xca41fc4b8184f6 0xda4276823d03a2 0x228c15c81190802 0x163429987bd0c2a) (w 0x106c2f185e10bb6 0x12cc55a879502ba 0x2e0425884af0806 0x9942c8868905c6))) (q (q (w 0x2bb4343867701e2 0x2cac348865b053a 0xca634883d1079e 0x40c555867b04c6) (w 0xacc44143f98682 0x4ec45085338a76 0xa040c681990662 0x10440d645db850e)) (q (w 0x10041a8834b0752 0x18542c185c30572 0x29ea0d6c5370ea6 0x6b435b44118332) (w 0x176c42f8883847a 0x7d406386650cd6 0x12cc5694aab8bf2 0xae41d583a909aa))))) (q (q (q (q (w 0x16dc2c185c3059e 0x14dc29c87530c2a 0x2bb614e86b715a7 0x132424c8aab9556) (w 0x2bb43384b2b818e 0x2bb60638b2b09b6 0x19ba581c1991605 0x5740ec866d0be6)) (q (w 0x5640e78b030662 0x144c2c1822b0572 0x3435b85390ea6 0x17e442b81f5040e) (w 0x136c2758671018e 0x52c1fc8aed07d2 0x4ea576c1030682 0x2dc5404b2b95a6))) (q (q (w 0x340198b2b1503 0x17e4595c857040e 0x1b4432f829d07d2 0xfe40818aed09b6) (w 0x40c13183410296 0x2e0622084d895db 0xf6c18c8b8b85b6 0x13545c6c4bd094e)) (q (w 0x40c26d868d0bf2 0x2e4e57683f90682 0x5740068b030661 0x1a2442b820702b2) (w 0x15a42c8868d044a 0x196c451814b0b06 0x8ec2fc81f509b6 0x2bb41fc83411726)))) (q (q (q (w 0x2e561f4865a9727 0x2bb65768b930cf5 0x31c45085330d6d 0x2e4e0f289e88a67) (w 0x2e860fa80c70bb5 0x2d5c5d6cb390e75 0x24d42ed4bb1818e 0x27943db45db850e)) (q (w 0xabc14081990662 0x7d45d0885f047a 0x31c353872d0bf2 0xf8c1f383ab0b32) (w 0x19d439687091762 0x2bb436a82630b33 0x1a44081834107f2 0x8142fc43f995da))) (q (q (w 0x96c4178878926b 0x2e86067800c95db 0x1e9c576c10b15d9 0x21e23d3c25b105e) (w 0xfe25d9c82f0216 0xd0608183410f4e 0xfe61ab86170801 0x260c30bc9b70de5)) (q (w 0xd5c35b853b0f86 0x1b0c09f867f0c52 0x2df25dfc14b0f4f 0xf443f084610476) (w 0x2df60fa80f104f6 0x2d5c269843d0de9 0x1bec33183e9171a 0x19fc0638b7d04c6))))))) (q (q (q (q (q (q (w 0x2964426833096fb 0x101c30281990de6 0x12c429c8ab50806 0x17e407883cf026e) (w 0x31c26d86f716fa 0xe5c36187a70cfe 0xd061a086fb0206 0x323d3c25b11c5)) (q (w 0x26ec42788c512c6 0x1e9c102825b105e 0xd043d3c103072e 0x2df62898b988683) (w 0x2e625c6c1d70f6d 0x66414281c503ea 0x14e40e783310a26 0x176c35b87b7171a))) (q (q (w 0x2dd4342814b020e 0xd0436486ef0c5e 0xb8c2ab894a8bb7 0x8f438d89e302ba) (w 0x160c38e88a30be6 0x1d4c0e781d90c0a 0x1c6435b87b70a72 0x1c7c063829d0d3a)) (q (w 0x42c53e879a9297 0x66426d871f14f6 0x66455a8a7d8e46 0x1a1426d894b0662) (w 0x1b242ed813f0cd2 0xd0439186ef0206 0x2df429c41038f4e 0x2e44252841e8683)))) (q (q (q (w 0x1e9e2de85588bb7 0x16725bec3ad0ce5 0x2e463d38b7d07d2 0x2e661ab83550c69) (w 0x2e6421883570c65 0x297a5e0c401134a 0x19c43368345080e 0x5745e083e9141a)) (q (w 0x1f0c2e1822b02b2 0x14e429d87530a26 0x1db252fc0c70d6e 0x261c16e86cd0872) (w 0x10042e18811068a 0x27f436883e91787 0x7d452f865f0c4a 0x2e6421e89a494bf))) (q (q (w 0xc4c4ee4bc58802 0x260c0cc83430d9a 0x204435b89fd0da2 0x27762e685c30efe) (w 0xfa433881990afd 0x297c19889dd178a 0x20522bfc26109b6 0x54211816303b6)) (q (w 0x56439a82dd05ca 0x1f0c1158983068a 0x148c2a885130a4a 0xf9c2cd85390a76) (w 0xfe41d586b707c6 0x1b5431d8161018e 0x15fc384872d0cea 0x2b220b1c0df03ea))))) (q (q (q (q (w 0x2f040ae89a5084e 0x14e43a986050b86 0x2f0c36842e58d6e 0xb96172862513fa) (w 0x4e42a8c1991211 0xcc45e285cd0efe 0x18ea172c4db05ca 0xb942bfc6d507f2)) (q (w 0x101c3fc842485cb 0x260c1a2866d05ba 0x19c435b853b0f86 0x136c1f4865f141a) (w 0x260c2e387349213 0x58435b853b0f86 0x58c17289090daa 0x58e13081450282))) (q (q (w 0x1a241ab8ae30801 0x1a445ca861f0b22 0x58e0a2814102c6 0xd1436682dd11e5) (w 0x1adc4fe86d11306 0x1adc36a42e589b6 0x1dfc40882e511e7 0xb965c885cd0b86)) (q (w 0xb94484c3ad0d1d 0x58e0a2814102c6 0x1cc2172c39b0689 0x4ec4c180b71282) (w 0x17342e1877f1022 0x2dc4a087348737 0x1dfc408813b1306 0x2cda4eec5cd0b86)))) (q (q (q (w 0x213c4b1800d0ff2 0x5041cb82051222 0x58c129882f028a 0x58c12988e30206) (w 0xd5c1cd48e38206 0x81426d86371722 0x2e440b089dc8737 0x1dcc5c8439b8736)) (q (w 0xe6c4eec235016e 0x94c0a2814111c6 0x276a471c10302c6 0x8d413f827d019e) (w 0x20bc4718465103a 0x238e081816304a6 0x201a2edc4310bb5 0x1d145884a0d83c6))) (q (q (w 0x176c203871d083e 0x18bc359815d0e36 0x2dac0ac8a0d02b2 0x202c13a8a528bb7) (w 0x176c115480b83d2 0x14e429d85131062 0x1b2406387230d6e 0x12aa2edc1f50d0a)) (q (w 0xdac075893b0726 0xb740158021073a 0xe5c2038a55084a 0x2034405871c9277) (w 0x5640ae89830662 0x1c6c49d8b6a9017 0x1f0c11581591016 0x14e429d85130b6e)))))) (q (q (q (q (w 0x31c39185db0d6e 0x9740fa86850d92 0x202e2038aa08bb7 0x106c189818d11a1) (w 0x5741718993037a 0x202e3fc880a91a3 0xe741c287d9077d 0x260c1718353069e)) (q (w 0x1c6c405871e869f 0x16dc3e1834f09b6 0x132435b85390a76 0x1c8c37f871901be) (w 0xf6a1a7c6c9018e 0xdac0cc81e91496 0xe74198871d0626 0xb8c468880d068e))) (q (q (w 0x9fa1a9c0c71306 0x12b42e783cf098e 0xd4c38d84070962 0x16dc302855f0f86) (w 0x2dac35b85390a76 0x1b243178723069e 0x238c2ed868506a7 0x40c12e8103028a)) (q (w 0xefe4fc8722870b 0xa14263c7911005 0x20bc11a80cf137e 0x1a141c283bf04a6) (w 0x108a081c10311c6 0x13a42a143858872 0x37c318829b052e 0x2efc2bf83df03ea)))) (q (q (w 0x49c08f828107be 0x1fba2a1c1030296 0x16f42e6877f0d6e 0x40c1ef8543072e) (w 0x2aaa2a1c5430ab2 0x136c26483c507be 0x2ce437a457f818e 0xf7c063857f16ae)) (w 0x1b4414e8b2a8aff 0x136c2bf86c30cbe 0x150c09f83c507be 0x57f8206)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(9,145138152308745),(10,100955342155601265245224977),(12,117660227911766),(13,117660630597718),(39,23021427554724308896170395758455688204742753263647),(45,8892402627246401388689),(47,139104395854000),(55,11678122127),(56,139103389196475),(59,1139544312226873544),(66,66498631687124958158471313),(70,936836693155233932),(77,963870386016665623),(78,8154330176473512747144),(100,2398346976349363945489),(124,116010960470195),(125,157783140196394),(126,163425615864559321056148537350),(129,623993719114337480592678133847),(139,3166841946425881866471200815241582892791603226),(146,14832328853),(149,121508719665298),(151,5111711970866040685487522242003084),(169,22747273274202588201243591338732333408912253919263),(170,23757471843),(171,1819509228529090594),(176,1134986279256858705),(177,5111756537916491486278637495001175),(183,16309346334),(187,74960485208104509712891991),(199,297135835747199956538173702168),(200,132505379938449),(201,138552827920470),(202,1342104577746755594),(210,55617339503370884081901599),(213,436899746758778906),(214,3200327097113337269127989346208660406762176564),(217,8781690611767021273263),(238,1393932703973586538351159781845928571465621521),(251,1139547611231355057),(253,139104395665583),(256,11289920815357093109778),(261,139104395952245),(267,233657696911407),(269,1089973376754573487),(270,71939314343690258917744806),(272,9335137999664952344752),(325,1085497268072161425),(328,1612380482799722566),(329,7084252354570109820987),(335,307039355139028688265558638620),(346,1360120626530353199),(359,188022327369750),(361,14794739153262386675778),(367,4427691503485559865415),(370,183624280965143),(371,1288130660778958879),(372,12027736550504451858438),(373,1040449725651321031),(375,97025631923314147166126128),(385,76473745654671269252628625),(389,824242854582894726),(390,136903225057464),(395,181424519471114),(404,188591534528305622696679572696706747050683722675707934),(408,1425454),(409,16309346502),(413,8154384215269987958920),(416,1292624905967648790),(423,41875732776531235265252715414082019345),(425,188590529578670285489694082321278157808887096813477919),(429,544755279881912061228758548633),(435,16107839632),(436,193521630584924),(438,1121523314298642585),(439,1522279351851835410),(441,16912957470),(446,16911917086),(450,1121527164602728614),(452,9150404751430072582169),(453,1089992620221554834),(461,343045835717441516695421895917775895584799),(464,5132066197919072488653884682371286),(478,91283197404676953634848785),(479,138550747488352),(483,1139547611231699126),(501,307039356319737415769300418588),(507,139103053611165),(508,3579082729297818148881),(514,74957828291419568188260376),(517,136355885244595),(520,9298023807094151676058),(533,1441218405574606903),(534,297137347494842340577020051490),(535,108816532174566936611143718),(537,96723363592974675926261820),(562,106115557187614),(563,9335137990867450216649),(564,1139547611365736648),(566,132507124736170),(568,9335169527061703000269),(577,1121528814340014256),(578,1139547611231649980),(583,15906709713),(589,123315045737123898500644930),(603,1121524412534620214),(604,6715317470896962609180),(611,31074436817979338323386635764267483167),(613,139104395665584),(624,224308694499386),(642,14351864145614343323654),(643,1135028616293875868),(644,1747451634491162658),(645,282280554242613596177798807570),(646,14942159955973048975366),(647,15089733908562725388294),(648,1842027226665943074),(649,3449143),(650,4169432579004432842800),(651,157783140196390),(652,3547439),(653,15237857384421594095647),(655,136904701452472),(656,3285257),(657,3350793),(658,3481873),(659,3514641),(660,3547409),(661,1071959527463968910),(662,157783073046566),(663,623996740285039763058804392023),(664,3416349),(665,215421214130975408019552419871),(666,3023135),(670,14315123807345938333762),(671,29059375135),(672,7895909072372517560347),(673,188590529578632172867617088193204921468197024274505759),(674,14499591248083033849922),(675,217711624732730),(676,307043587818360484003345612858),(677,8228094636420488282251),(678,8781690634858845749391),(679,11806461178466844139537),(680,102816284008475),(681,3186987),(682,11031450212346624032774),(683,3187043),(684,1116971878935355408),(685,96725208244848651621761071),(687,3481903),(689,4169432579003291918374),(690,3186995),(692,3383607),(693,1072112598092432315570832400415),(694,680079281887772703),(697,3547447),(699,297135834677153679078179749912),(701,1896143544348737592),(702,3416379),(703,1544941850855879661131199059595801809798439030227599024159),(704,1441187618846343197),(706,1288060833200660511),(710,3547457),(711,3187015),(712,15503171614),(713,3252579),(714,14647165200672710262850),(715,3285347),(716,23021427492106870256321020572990908520783403212831),(717,15052993570294320398402),(718,1135043453861503063),(721,3187019),(724,3023183),(726,43985431420954),(727,3514703),(730,14161469587),(731,3449175),(735,1040453574142902407),(736,4169450593402942357552),(739,16711999681),(740,3023201),(741,130857051701387),(744,40686628102170),(745,16175128798),(748,2941281),(749,41875509558611898255675663155496484951),(750,2941263),(751,31435871654542306642878486),(754,466930023325677816351430544012420307895025247039993351654547270667714239396241439),(756,1085498367919333552),(757,12617998475),(758,15089999657227778498594),(760,139104597450972),(761,75264598474125007723561105),(764,9298023807094353002650),(765,8929066404873044705419),(766,211692274780987414),(767,1914091971287842864),(769,3449209),(770,3449191),(771,27716214810),(773,176477455179807),(774,29058392086),(775,508947441903681553),(776,8539496118570289373311757392994342),(777,1139540462862344379),(778,3416445),(779,1121501870600011840),(780,1044936275129983006),(785,864786795631353905),(792,22747273274202588201243588617948136894907046920223),(801,16980582643),(814,103366643654795),(841,1139547610761756872),(852,1139543761531543739),(853,123616834470152191827386402),(858,136904768495799),(859,157236001693727),(860,106115489857689),(863,133603213631627),(929,16309215430),(930,783705507583754289),(931,1094496770007195795),(932,1504264404458881094),(933,9150233644884560453681),(934,3383655),(935,2941249),(936,1445712111812001830),(937,3383583),(938,2629919),(939,176473696845846),(940,8929224051753341321418),(941,197365558796326),(942,1117019159009239136),(943,1445681871819456550),(944,1080947481573720161),(945,136355549216880),(946,1616858794464968760),(947,2941215),(948,157784281120816),(949,207262304403512),(950,133606233923782),(951,3383599),(952,2892063),(953,23689682966),(954,869297544366366874),(955,3481959),(956,100617260687510),(957,12282380438),(958,864757652734271518),(959,3547423),(960,117570471175457090184601610),(961,102816082608270),(962,37480722248663320767070242),(963,11142297321521979711530),(964,770141377353998358),(965,9335147008512400974026),(966,1094478076094898346),(967,1441214007528063023),(968,56524071293059637711331359),(969,8855139778499468304443),(970,94012136865822),(971,999917328065044615),(972,15200662114419358572592),(973,1094477525801844870),(974,11437526296992653131814),(975,1288077325875011610),(976,846779544618811526),(977,20334239770),(978,76169411027704845035520134),(979,12987624799770459734103),(980,157233854013465),(981,725165861937872960),(982,139104396050640),(983,136355683213432),(984,1139547611231568050),(985,1139543212849643722),(986,21542199318),(987,292766964349394966),(988,851266649557827642),(989,6752228991040782237832),(990,3514721),(991,2892097),(992,29319845686888028321480733),(993,3481935),(994,132504104665248),(995,2744623),(996,3579082725447916797974),(997,10537361542),(998,851266649558089786),(999,247613398103517356856889933858),(1000,8781690611216795689130),(1001,176474837868582),(1002,8965959894120512241802),(1003,2398324453952576495638),(1005,1292563332980850710),(1006,1292563883072208918),(1007,2810143),(1008,3209985700644520189978),(1009,18438295717155610424459286),(1010,963870386218524806),(1011,9150548936445525671993),(1012,16980353224),(1013,1116992769656283190),(1014,1117010367546662966),(1015,136353804632118),(1016,3514655),(1017,1116998272918749241),(1018,139104933011640),(1019,1071953480082636939),(1020,16711614631),(1021,1139516821147631770),(1022,103366643826827),(1023,2892079),(1024,194067023912998),(1026,122060220317843),(1027,1071959527463968934),(1028,129755929600175),(1030,79172421288017),(1031,292766964349526054),(1032,3383631),(1033,2892111),(1034,9298280537558256320614),(1035,139104933011688),(1036,2744607),(1037,9335137999662871871633),(1038,138550747488286),(1039,1134992872366907451),(1040,8929061886975671803965),(1041,13208413754460270542886),(1042,292764765326139414),(1043,8965959894120512315538),(1044,8781492448984833335435),(1045,216198623187427350),(1046,1035930179346415643),(1047,842274297670213779),(1048,3481969),(1049,122060555894859),(1050,138554573168849),(1051,1441187618644942865),(1052,842261651407437968),(1053,1135012671898738843),(1054,226503757889592),(1055,170977212579878),(1056,2028448957264014187361744988487686),(1057,247607957051759257103510880262),(1058,891425040207164606059832467494),(1059,226503757889584),(1060,292766964349526058),(1061,1116976274834137143),(1062,13208332681418425950255),(1063,1103514963975757970),(1064,130857051578507),(1065,8892402629995381784720),(1066,130857051480203),(1067,9298023807092876591243),(1068,1139543212849643690),(1069,1139532765609935048),(1070,999917328333758611),(1071,2398346976349900914710),(1072,1094477526137757862),(1073,508945242880426001),(1074,999920077649698963),(1075,1121528814205984944),(1076,1139544860908855483),(1077,1080959577744744497),(1078,8855301942176215605295),(1079,9150449786876590481433),(1080,133605092835482),(1081,132507124990160),(1082,9298280542513911357661),(1083,93698650796001910482845718),(1084,100615582793866),(1085,16711614569),(1086,2040052),(1087,16711614641),(1088,122059885076619),(1089,11419319741544967519371569504414819266236118392863),(1090,136355885326525),(1091,12953551008),(1092,128107333427404),(1093,130857051963501),(1094,1094477526070509718),(1095,1094477526070542490),(1096,139104060407869),(1097,16712106185),(1098,1103503417627091100),(1099,133605562704022),(1100,139103120760986),(1101,1094498969164882074),(1102,851278746333962378),(1103,1094498968359362743),(1104,252231819058208790),(1105,1441220604597829661),(1106,1139532765811146906),(1107,132506990731457),(1108,1121524414682103894),(1109,869298094524833945),(1110,1288061931101593622),(1111,139104194674893),(1112,102815746965565),(1113,2066283061724846440470),(1114,11437373169657520209951),(1115,999914580024598730),(1116,102814740201606),(1117,16980582641),(1118,1657386792527921249),(1119,1094477526070411403),(1120,73451135836049853315932199),(1121,106115221422225),(1122,12282175623),(1123,869297544769020057),(1124,123314123386402266510065730),(1125,1585335794821365789),(1126,1139516820946133145),(1127,16644243543),(1128,886466024577175432226432016431),(1129,133604824416456),(1130,136353804386390),(1131,7895909093815544946774),(1132,1035949974516023496),(1133,122060220809351),(1134,100617193570454),(1135,72544035642981357741228062),(1136,1657386792527863856),(1138,133056746307754),(1139,106115154460838),(1140,136905507061991),(1141,16712098023),(1142,8966189604093008986312),(1143,8781695141208057888968),(1144,83571004678174),(1145,10552672617331841228831),(1146,1139547611231781084),(1147,1094496769671618707),(1148,76473524293743486061379729),(1149,53332488618058),(1150,43985162985498),(1151,1974494),(1152,599230082293228958457462407307),(1153,12322934004627232448586),(1154,139104530301141),(1155,98416425255046),(1156,136345952116766),(1157,14228742344),(1158,11806425149669825175577),(1159,101167352135815),(1160,136905573802167),(1161,116560246309013),(1162,122060220710935),(1163,175934276116540),(1164,8781442908838840983698),(1165,297139463225707137219013705794),(1166,3209981193196400885791),(1167,85222285721734),(1168,1121529913046376658),(1169,16309256407),(1170,16242204894),(1171,968358042658816138),(1172,16980582613),(1173,1441253593973268509),(1174,122060556288027),(1175,11289970354952994185234),(1176,122060555313227),(1177,8929066404872709161106),(1178,76171292618135405923106970),(1179,999917328870269063),(1180,9335169527061367455956),(1182,14430126230),(1183,133606502359242),(1184,127005942538390),(1185,2398346975798534291481),(1186,16175087821),(1187,999917328266346631),(1188,1085473625417711761),(1189,2776746333183149065312009297042733336889647133),(1190,500916249596007452038377671161135122415682),(1191,9150675058121249792105),(1192,1094477525197996179),(1193,133605092442251),(1194,1949911),(1195,14352192925980401221638),(1196,1094492920508293259),(1197,1094496769671618713),(1198,14832697501),(1199,1892574),(1200,122060556165259),(1201,120960373448843),(1202,22415990864),(1203,64079857647624576849592456),(1204,22416023632),(1205,1071983720075436198),(1206,1139516821147566234),(1207,76169411027719688576778336),(1208,139104395952316),(1209,1139543211641413819),(1210,227056064061520),(1211,22416023622),(1212,183626025934918),(1213,1974487),(1214,138554573168861),(1215,9298240007917235052746),(1216,12212194982943049449538),(1217,183625354764368),(1218,1504264404861722711),(1219,1504258906900848657),(1220,1121502422637977753),(1221,127006546550959),(1222,1121502422705299632),(1223,8929061901822569136274),(1224,9335119975917305544858),(1225,183625354764362),(1226,8781668103664690380955),(1227,1040453574143172743),(1228,842273746773524627),(1229,1121502421899804825),(1230,16712007833),(1231,1089974476467519658),(1232,106115154444448),(1233,1139531666232508604),(1234,136904768495769),(1235,1094496770006950035),(1236,76473598085222827482857642),(1237,1139540462862344349),(1238,9187564043226112720977),(1239,292766964886265878),(1240,1445687919401754646),(1241,16712007863),(1242,828750302635278481),(1243,16711999641),(1244,1040432681274515591),(1245,136905573720217),(1246,1094478076094898330),(1248,1589832797848731696),(1249,157236001497113),(1250,463918595743932442),(1251,252231819058208793),(1252,1089988771796639923),(1253,123314898163171307683381314),(1254,931005870027791519697861410912),(1255,116009685147786),(1256,30225285546889652440678410),(1257,103366643630219),(1258,846779546028163211),(1259,237501021913168),(1260,102816284008602),(1261,94018647244934),(1262,41875712360423804991745902718587953183),(1263,102266796220470),(1264,176474837868586),(1265,117269494144196338226946082),(1266,122105197422654854925770786),(1267,139100771664029),(1268,1071953480082661511),(1269,103366643802266),(1270,122060556288147),(1271,106114684551321),(1272,106113610752145),(1273,76472675500278829288685715),(1274,127005405601962),(1275,103366643761299),(1276,100617327452256),(1277,1139532765609918618),(1278,819734303528853558),(1279,1657454962584191024),(1280,114912589840528),(1281,6899906535768877908119),(1282,8966135548799832473746),(1283,133605831139506),(1284,2028404386888390116771249403281414),(1285,8966135551548611543186),(1287,1040432681274695830),(1288,8781668103664690380938),(1289,26296534901071587639025681),(1290,1139547611231740086),(1291,1089973376687194258),(1292,6862837375892594237487),(1293,128105454166166),(1294,134704335896755),(1295,134706416558269),(1296,1017935575335125146),(1297,436943330768368017234863737490384722690082),(1298,508942496047685674),(1299,292766964282376209),(1300,1035880694544719911),(1301,9335146998065966678170),(1302,9187564047074940698790),(1303,1360178899908419626),(1304,9187564047075276095689),(1305,6862837375893399617562),(1306,1657386792259026961),(1307,1035927976296177703),(1308,23018946630),(1309,1080966175620202523),(1310,16912220219),(1311,16912957536),(1312,391843957598208031),(1313,183626025934922),(1314,1135039063466459306),(1315,1139516821147066461),(1316,8781496958631842013354),(1317,8781492448984833540251),(1318,14965981214),(1319,1139547061408858300),(1320,824256600088977543),(1321,1085464278964977830),(1322,8781690634858845749382),(1323,1094505566838505638),(1324,1035945574924869696),(1325,1094505566905884838),(1326,130854300278954),(1328,1860043827621675046),(1329,8929070911221921038482),(1330,27716616266),(1331,139104396050608),(1332,1094496769671348371),(1333,968374537145409671),(1334,127558852591782),(1335,1139547611231781052),(1336,1071980969685639343),(1337,999910180568653971),(1338,130854434578607),(1339,136902151110816),(1340,8191322758107861549202),(1341,9298023807093816131738),(1342,623979815139061684867953729632),(1343,851216066855387153),(1344,616567588596869014852717314071),(1345,139104060244156),(1346,136905573728423),(1347,122060555919499),(1348,14295900304),(1349,13577348635934797389872),(1350,1000285777286411092848720338978),(1351,1139516821147680944),(1352,1139532212565377168),(1353,1139547607875936432),(1354,16644751512),(1355,1139543209829425336),(1356,16240828446),(1357,139104597115068),(1358,623997044213595122598633955483),(1359,999920077649698973),(1361,13624295558),(1362,1049465171914449106),(1363,184171419263014),(1364,133051108442199),(1366,1089973376754573478),(1367,1818799),(1368,1116998267214422080),(1369,14430027926),(1370,9298023807094353117340),(1371,15503081502),(1372,130857521504398),(1373,9187478466036227449016),(1374,127557711626392),(1375,6936818041062713122950),(1376,15503966383),(1377,1080963972637270070),(1378,6715317436811363737627),(1379,12953264273),(1380,1612345848116207654),(1381,27381350499),(1382,1544941849485376207776754509629235183611292854134485032991),(1383,1135033558256771143),(1384,101167351849095),(1385,47691105124374883174325268776204337174),(1386,8781442908837834277003),(1387,9298276032309361516649),(1388,75262421492520661174067247),(1389,1071986468854382766),(1390,1071960077957988527),(1391,139104597016733),(1392,819740354534367366),(1394,130302598029450),(1395,846779546229465235),(1396,968375087236792473),(1397,8892402627797902033067),(1398,1121499123834642585),(1399,1139540462258323611),(1400,103366643826731),(1401,138554908754131),(1402,1089950282312196177),(1403,106115490054319),(1404,103366643810479),(1405,133605562704007),(1406,123615100178952994481725446),(1407,999920077112828061),(1408,102816283967627),(1409,8781492448434473541767),(1410,842270998262898835),(1411,842274297670353043),(1412,896317493198766215),(1413,1094477526137757831),(1414,118211594469526),(1415,9335169510015715664027),(1417,102814740267142),(1418,139104932765880),(1419,139103052218396),(1420,9298262511619103187123),(1421,8781474434036232470663),(1422,124258371362986),(1423,1017916331868340363),(1424,648580472037040158),(1425,968375087236792467),(1426,1040432681274720431),(1427,8781690634858845888646),(1428,136902151168167),(1430,968375087236694151),(1431,390660774542793824806364689483518691262481),(1432,136129065422557340740153045025876504428561),(1433,100617059246230),(1434,108208048428533889926217758),(1436,16712081592),(1437,1139547611231748280),(1438,13208332681419566800943),(1439,1139516821147631786),(1440,139104396001450),(1441,16712081601),(1442,963870386016215063),(1443,69518842685763405895426071),(1444,194067023913002),(1445,3800277003555106447382),(1446,360328655341477930),(1447,9150620988537844391975),(1448,1085495069049110694),(1449,16309215382),(1450,133605092892873),(1451,508960090381082646),(1452,11806780977473848311855),(1453,11437373169657520111647),(1454,931039112868091513011654033446),(1455,108211184352500725832146982),(1456,1441214007528095791),(1457,1441187618913443865),(1458,101167351906439),(1459,138554573168781),(1460,1121502422369714342),(1461,16241369184),(1462,16913416288),(1463,15975272211790069809183),(1464,14966063190),(1465,2398328957001978265617),(1466,122601989398551),(1467,828746454143238289),(1468,309521584144439989845096759330),(1469,122408351372412926619615298),(1470,1116978476005122076),(1471,139100771704989),(1472,16711753912),(1473,837770698042949747),(1474,999910180501299293),(1475,73147908243494456064647314),(1476,8781690634856228503694),(1477,136903426408632),(1478,2398346971400487747601),(1479,11843372707403870634032),(1480,106394770402078996147478615),(1481,130853628944519),(1483,1657386792259166225),(1484,131951059804241),(1485,106114684526745),(1486,16175055023),(1487,106114617417881),(1488,824242854582960266),(1489,21542199322),(1490,139104396042416),(1491,157234122448925),(1492,27716214806),(1493,1860019085119840278),(1494,1135044007644070000),(1495,963832448436281361),(1496,5111783769874947997914576321962015),(1497,842274297670230169),(1498,2250768520160596975638),(1499,133055268962363),(1500,1139547611097522352),(1501,133055269781590),(1502,16712081561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c2bf8bb10da9 0x136c441457f8206 0x1b4c14e80c710be 0xeb4383872b0ce6) (w 0x4fc2bf8ab10b3a 0x7d408183df0a86 0x52c5c0895c8a87 0x15bc3bb8b348aff)) (q (w 0xcc0ae8a810456 0x29ec42b800d0f2a 0x16443468689040e 0x15fc09f832909b6) (w 0x1a440fa810304ca 0x24242a1867b0cfe 0x47c13f43298a86 0xf142fc4543824e))) (q (q (w 0x40c194857f8a86 0x16f626d86908653 0x98c19445cf8d1a 0xe5c52087ee8f2b) (w 0xca43ca81f50476 0x1e5413189088f2b 0xca608183290afe 0x26ec3cac38f1631)) (q (w 0x1d023ecc1030652 0x8141d688038f5e 0x15fc3ec83291017 0x94c26a43298206) (w 0x15fc1cd881c8aff 0x40c0a081450f2a 0xe6e194816304a6 0x9fc23287f913b9)))) (q (q (q (w 0x94c1e2839b0466 0xca40a0814502c6 0x284c35941638206 0xa04317818d0332) (w 0x1bbc093813f023e 0x47e08181630d0a 0x136c53e894b0d65 0x1bbc391814b0cd2)) (q (w 0x47e08f81630d0a 0x1c8c08f89f90d91 0x5dc297411f82c6 0x1c8c08f89f902c6) (w 0x12bc5b5411f82c6 0xf1413f889502ef 0x1c8c08f85430782 0x176a08fc10302c6))) (q (q (w 0x22140bb4329877e 0x1a141e08723069e 0x131a0bbc3c504fe 0xaf40bb882f118a) (w 0xf14194828504fe 0x1a1408f81450c5e 0x217a081c10302c6 0xb6a08fc243017a)) (q (w 0x7c424b41638882 0xb6a1a7c43d057b 0xe24322439b80c6 0x21bc32443899096) (w 0x2f431f43c19096 0x195205ec397168a 0x150e32c84c789b6 0x2bc09a846f00c9))))) (q (q (q (q (w 0x121427e820d0016 0x244c05280ea80cb 0x21f43fa84c1041a 0x3aa09ac03b04c6) (w 0x170a2bfc03b04c6 0x8ec41b45db94c2 0x1f660eb858d0ad6 0x1c72425c46b0e71)) (q (w 0x19413f485783b2 0xfd4152810700cb 0x4fc09a486f8296 0x225618c83da9107) (w 0x1404081888310dd 0x162441888e091c7 0x22a49dc1d90572 0x1f94011848f030a))) (q (q (w 0x98c01d857f09b2 0x2b9427d84c1016a 0x9fc3fe83c50212 0x8ec26a448f872e) (w 0x1d4c2c182b70ffb 0x13c449d86cf0d6e 0x118c235848f050e 0x40c198886f027e)) (q (w 0x9fa4dfc8e30a02 0x124a4eec4fd078a 0x2836280843d03e2 0x20441aa82e50275) (w 0x76415c85830ea6 0x23444db872e9427 0x14ec302855f0f86 0x140436786b70a72)))) (q (q (q (w 0x27741438a13141a 0xcc443788e3137e 0x185a471c5010206 0x18142af87c311a2) (w 0x1b0c35b85390a76 0x185e280833111c6 0x181446889b70e35 0x14ec3e1855f0a72)) (q (w 0x185c28086c90d6e 0xf9c3e746178662 0x8f414c83ab0752 0x1ef43c782b906d2) (w 0x122c2fb85f50b1a 0x22ec34581d906aa 0x1a1c340867708c6 0x123421386188f9f))) (q (q (w 0xae42c4883111c7 0x1a2c13181d906aa 0x1f3c4ee82871176 0x19fc33d865b1106) (w 0x21bc09f86170d0a 0x185e19885010206 0x634441cb490801 0x26fe27e828107be)) (q (w 0x102c52fc44f07b5 0x41c27d827f09fa 0x102e4f383f5054a 0x298636986b70d1d) (w 0xd542ffc5ff0a75 0x29ee39c8a6103b2 0x7641aa82ef0f1d 0x2a06520868a94fb)))))) (q (q (q (q (q (w 0x11ac23183ad14f5 0x2242550c33114f7 0x7645ab87b707be 0x1b4c3478739018e) (w 0xa2c5a74891875a 0x13f40fa87e90456 0x1cca145c6d313ba 0x124c1a484351306)) (q (w 0xa1c3db81cf092a 0x14ec28987c30516 0x1a3c53080c70a72 0x22441d685010da6) (w 0x2ac4198828b9542 0x298623589dc9123 0x1c742c182b7050e 0x1adc0fa81d90ea6))) (q (q (w 0x1fcc06388a1104a 0x224434286ef0d92 0x40c30b840b0296 0x297a30bc3310a02) (w 0x13ec24284fd109e 0x279c1fa82a5020e 0x23860ec88e09123 0x764470856b0bed)) (q (w 0x2aae0ce800c9543 0x2bb4571c281118a 0x11a2576c25b105e 0x11a626c84d50882) (w 0x2e2a588c25b08de 0x13e41f8838f04b6 0xc7422e4b2b89fa 0x20c443d848c966b)))) (q (q (q (w 0x7641aa82b90b12 0x9dc487800c966f 0x140459a4b498216 0x9d4462800d16d7) (w 0x20bc3458b490f22 0xa1c59b8a0d04b6 0x96c506cb111656 0x33c5b24b118662)) (q (w 0x17ac0064b6584b6 0x2ec627884d4972b 0x2daa5dfc25b15da 0x34085879104ea) (w 0x19fc5df8b2b16ca 0xcc412d882f1622 0x1c740ec81a49623 0x1bbc5768287177a))) (q (q (w 0x22440a58b110d0a 0xe5c30b825b105e 0x2bb628081030662 0x2b8e4178bb315c5) (w 0x2c4610287911211 0x5b42048aa308c1 0x20bc2808237118a 0x216439c4b2b84ea)) (q (w 0x1ce242cc409075a 0x62c42c8435075a 0x21663db81cf03b2 0x2dc071822f1212) (w 0x40c14382751656 0x2aac1424b658a02 0x2d245888b65121e 0x2ac4417833115c6))))) (q (q (q (q (w 0x172a555c61715da 0x2bb628089410812 0x76438e846b16d5 0x9d457680b70f6e) (w 0x1e440068aed840a 0x2b8c1438b49118a 0x20bc55586850dde 0x140408186170662)) (q (w 0xda230bc61704ae 0xda22e4c8e10b92 0x1eda4e0c3551382 0x12942304aab853a) (w 0x2d960ec89c09623 0x17321c9c3931225 0x21b4441453f8a7e 0x1e3a441c3311732))) (q (q (w 0x6ea3dfc3690f7e 0x14643bf88370b0a 0x63a2c2c1d70b1a 0xc8c1f0818f85f6) (w 0x17341a183450802 0xf861ab85850b62 0x1b1c38b86830c5a 0xff437e870d0dda)) (q (w 0xcc4264861701be 0x1c4a5dfc61716e2 0x2d944544bc189b6 0x1c5c1f484d9084e) (w 0xff4376866704c6 0x2efc09f8b711153 0x143a5dfc3310c2e 0x13ac24d8a270096)))) (q (q (q (w 0x30c1a183b70802 0x2dcc2d885cd017e 0x1c543f3858506ae 0x1b1c38b86830c5a) (w 0x1c3434d870b0dda 0x21025e1c3fd0dfa 0x3cc07a80c30696 0x1ef409c813b0802)) (q (w 0x162c1d983b70ea6 0x199c45183e90b06 0x1c5c34187150fce 0x1c3434d86ed0d8e) (w 0x2dc41fe88418dfa 0x185c5df8bc3027e 0x21be4378bbf8662 0x275e1ab858513ad))) (q (q (w 0x52a032c2a500c9 0x2efc4378bc38816 0x2f161fe86ec90df 0x6ea28dc51b0b05) (w 0x2d5c2e682230a32 0x17fa5e3c3550802 0x44c27e813908c6 0xbbc15c8bc707be)) (q (w 0x2f1e0ec835514fa 0xb7421384230e1d 0xd14246815902ba 0x1dbc40888310376) (w 0xa1c15c85830b12 0x1c441aa81d9178e 0x1b1c3418667177a 0xff45e4c5010dda))))))) (q (q (q (q (q (q (w 0xaea5e5cb71027e 0xd2c4e5451b8a36 0xedc2008afd1397 0x162c3a987bd0272) (w 0x14041104bcd8b06 0x1c440f8822188d6 0x2f3e19886c7178e 0x290c1b4832b062d)) (q (w 0xf8c2cd4bd191c2 0x272c2004bd387ce 0x30c57e8bd31397 0x1ef409d8139076e) (w 0xadc2c1858b0ea6 0x1a0c3338bcf050e 0x1bb436387150fce 0x1bf4386869b0e16))) (q (q (w 0x4fc5e583fd179f 0x185c1988bbf10de 0x13640698a1a90df 0xf7c2004a1b84b6) (w 0x1e4402785cd177f 0x140434181070fb2 0x52c385835704b6 0x185c50d86ed0c5a)) (q (w 0x52a027c33110de 0xff412d882f1122 0x24d2027c86f009e 0x20bc38b8bc1104e) (w 0x26fa49ac13f04b6 0xa1c23184fd078a 0xd5459b8aa103b2 0x1a0c49a8bbd0e22)))) (q (q (q (w 0x185c198870b0dda 0xff4027886f04b6 0x6342f68a26809f 0x149400a49358502) (w 0x24d414382b90b12 0xedc200849b0a46 0x41c3ec85b10b9a 0x1c3437e80df0d06)) (q (w 0x75c38583570d36 0x24d631686ed0296 0x21bc49a8bc30e2d 0x185c198804f0e2a) (w 0x286e3bc888c926b 0x2aae1028aab016e 0x8ec41788270f21 0x7640e88a231146))) (q (q (w 0x136c38982051556 0x1bf438b829d07d2 0xcc438a869b0e1a 0x17341db89ca904f) (w 0x146c11d856b0a22 0x272e14382950532 0x2f343b780170375 0x272c15c87b70b06)) (q (w 0x1c440e782209397 0x172110c33103b2 0x17c0418081063a 0x34085879104ea) (w 0x20e12b88c5105e 0x73c0ec87110442 0x1a6c38686fd1396 0xcc4341813f0cce))))) (q (q (q (q (w 0x14441db8bd28443 0x2f4a511c2950532 0x25407a80170a1e 0x1dbc09c81bb076e) (w 0xae43db85830ea6 0x20c4b84a239446 0x288c0e781d90e22 0x1a0c413822107be)) (q (w 0x1c5449a813f0cce 0x1c3434d870b0dda 0x185c198886f0dfa 0x2e32027c3fd009e) (w 0x8861478083818e 0x1b7230bc23b09b1 0x1c8c364862f0442 0x21be11e8b2e8443))) (q (q (w 0x1ba41ab83ab03b9 0x1a5c36c86df0c4e 0x9a45c641dd8d82 0x13742af863b077a) (w 0xef606386b70a76 0xef449ac4dd0da9 0x77600d822103ba 0x21bc5b9422186e6)) (q (w 0x31c35b835703ae 0x1a5c36c86df0c4e 0x2e321dec6c10dba 0x18ca437c1d7056a) (w 0x21bc31b88d1142a 0x137c302855f0f86 0x31c35b85390a76 0x24ec36749718a02)))) (q (q (q (w 0x23d42f8828708c6 0x137c36884bb090a 0x1b22555c3f512e2 0x25c61de8aab12e2) (w 0x2aae110801b0296 0xa1c231893b0d15 0x1a3424288f51176 0x19f40a583f509be)) (q (w 0x13c19882211556 0x13c1988aab0d0a 0x57455389828443 0x2b4c2c1892a954f) (w 0xfa414e813b0ea6 0x19f43748661018e 0x16c476492b8d82 0x1cec46888150e6a))) (q (q (w 0x1cfc302855f0f86 0x14e429d81cf03b2 0x1adc3db84dd09be 0xdf402dc501018e) (w 0x24ae4958935103e 0x8ec370843109b1 0x2aae415882502ba 0x57420089ad0dc1)) (q (w 0xacc2888b5b17a6 0x2f1c3718aab039e 0x1a5c14382950532 0x31c1d586df0db2) (w 0x1d4c2e185390a26 0xea446449ad8d6e 0x8f42888bd30802 0x26b43db82b703a2)))))) (q (q (q (q (q (w 0xeac3a985830b86 0x1b7c33080c70d6e 0x1b0433e86970db2 0x9a413385329193) (w 0x26b628088d084cf 0x1f0c2af85390c0a 0x1cc2555c6b70a76 0x2ee439b4bc38fea)) (q (w 0x2aac5e1cbc3142a 0xadc0e781d90476 0x1d4c2c182670f6e 0x2aae06386b709be) (w 0x2f1e0ec88bb0d15 0xf1c34484031679 0x160c346874d142a 0xa345e382b909be))) (q (q (w 0x260a555caab0cb6 0x2f0c02f8bcb8692 0x76411d86cf09be 0xae45e1c2b7039e) (w 0x14ec3a987c30b06 0x197c14680f70272 0x24ac4648aab0cf6 0x16a5e6c13f0662)) (q (w 0x1b743348aab051a 0xcc45e686c90d0a 0x13c00d8221027e 0x18e4133842a80b7) (w 0x1d4c2af858310de 0x88606386b70a76 0xef600d83bd0fde 0x21be34783ad0d09)))) (q (q (q (w 0x13c00d8331077a 0xeb437343bd80b6 0x1d042c18432979b 0x207c35b84dd0ea6) (w 0x23e439e4bd5979a 0x9145ebc7391096 0x160c0e781d9056e 0x137c13387530f6e)) (q (w 0x14045e68bd50d6e 0x2eac41e4bd5818e 0x1fcc36e8a41176a 0x6c3f780c717aa) (w 0x16c1de813f10de 0x16e027801b0662 0x1f0c50a88d10de5 0x1bec37b86050abe))) (q (q (w 0x137426f85390a76 0x19fc36185010d6e 0x6c36b83311562 0x16e027805b0dde) (w 0xef659b84eb16c9 0x109c1de843d0dc5 0x2ab21dec33109b2 0x1ba425d883d82fe)) (q (w 0x96c26c84d5077a 0x6521dec04f00b6 0x1fd441e45558aaa 0x2eae12d8a1589b2) (w 0xaec14a82990aed 0x2ce25eac58b0572 0x9ac5984bd984b6 0x1cb4353863b1663))))) (q (q (q (q (w 0x69414782890e12 0x137431d428f84b6 0xa3e14781d717b7 0x120a5eec81f0349) (w 0x120e28089830692 0x1cd440a836d11d9 0x4e429d87c30906 0x19d439d873f01ee)) (q (w 0x73c0ec84dd09be 0x1404147813f17ba 0x2cc2147c33104b6 0x18dc35187050e52) (w 0x137c1438289090a 0x2f644354289834a 0x96c0a583f50512 0x16c1de828f0662))) (q (q (w 0x2082144c04f0036 0x96c0d284df0fea 0x96c3fa87368907 0x2f7612d87f49663) (w 0x219c1a489830e61 0x1f0c5ee846b00be 0x1fd43384bdd8a76 0x2cc45ee813901ee)) (q (w 0x120c0e781d909be 0xcc41478289027e 0x16c12d804f0036 0x1fd43464289877a) (w 0xa2412d837d09be 0x1c7a144c05b077a 0x137439184df0fea 0xa2436e805b04b6)))) (q (q (q (w 0x9c43034289809e 0xa3e15c88490b06 0xad21decbcd0035 0x4e215ac53b0abe) (w 0xad615a848384d6 0x75c2ac428f851e 0xef400d828f0ab3 0x181e02783310512)) (q (w 0x23e2598c28d16f9 0x241448548f988d6 0x1cf4425845d0bd2 0x9cc3a084df031a) (w 0xadc202821109ba 0x14dc3a9857d0b06 0x19cc39c80f70272 0x74459883ad0a02))) (q (q (w 0x4fc14781cf03b2 0xcc406f83bd0c0e 0x16c10f804f0036 0x1e8c0dc42738512) (w 0x1c8c47c871e877b 0x1c7431784dd09be 0xa3c0e781d903ae 0xcc428082730dba)) (q (w 0xa244848273809e 0x9cc342804f0036 0x1bec3fa86f684e7 0x16c12d84dd09be) (w 0x2ac402782730dae 0x13c13986ef0036 0x17c2f48a00809f 0x16e280846b08ba)))))))) (q (q (q (q (q (q (q (w 0xaec0ac823b046d 0x157c2c182738376 0x13a144c53b0ea6 0x1b2c2bb404f87fa) (w 0x15de0eb81a4880b 0x1b522bec18d0379 0x21b43db8631018e 0x41c59c83310a02)) (q (w 0x14cc0a986d48c0f 0x9fc14081f5031a 0xcc42808607050e 0x63c1a24153820e) (w 0x1b1c1f08716831f 0x54c37e870d0c5a 0x54e19880df0992 0x20e36980830c71))) (q (q (w 0x275a1f0c2451481 0x18e43a0808309d6 0x1c4a303c3ad0da6 0x136c38880c91182) (w 0x275c2a78b8f09d6 0x32638b81d706ae 0x18b436387150fce 0x54e19881530c0e)) (q (w 0x41c20583f500c9 0x1b1c064871480cb 0x8ec13186070c5a 0x196198806502a6) (w 0x62c21c843d0e5d 0x6f2064c15902ba 0x73c0ec80c910ee 0x144c2af85830ab6)))) (q (q (q (w 0x1adc29c853b0ea6 0xa6c2024153818e 0x63428d8849042a 0x3f2303c6950502) (w 0x1d4c09c8631808e 0x212e06087a38b06 0x1b542648ad90c0d 0xae4062884a8c0f)) (q (w 0xa1c56c88490f6e 0x54c34a86c50c0e 0x43c13280df0076 0x10bc174484b820e) (w 0x2d341a38a4306a2 0x25407e82230092 0x16bc0aa81390276 0x16842f386050fe2))) (q (q (w 0x17b42ae85610bae 0x99428d88490372 0x76459c871086a3 0x63424c8350885f) (w 0xcc413f8281041a 0x1e8a1a8c00f0012 0x21243db82b9017e 0x9940078351050e)) (q (w 0x2bc00643518662 0x2dc3c080e50082 0x158428487f10276 0x8f442481b90536) (w 0x1bf4140851b031a 0x1e8a2d0c69b0e1a 0x1edc15c80bf0186 0xd442d082871092))))) (q (q (q (q (w 0x1b1c38b803b085e 0x212c37e870d0d36 0x41c087833104ca 0x27ca1a8c2630992) (w 0xd441fa8891015e 0x136c5bd81ac86a3 0x1cac352874113ca 0xb3c15b8245047a)) (q (w 0x14e43a985b70b06 0x31c35b83ab0f6e 0x7d41598a40835b 0x157c2c1827f0ab6) (w 0x6b429d8753050e 0x41c19887ef0d6e 0x3b2217c3510816 0x7d445085a1816e))) (q (q (w 0x168409d47a384fe 0xadc2c187530b43 0x1f9c01d87a3050e 0xd44083842f0d8e) (w 0xd6a3d1c04f00ca 0x125c1b0835f12ba 0x140428d81d90e22 0x2304388435b820e)) (q (w 0x11c02481bd1486 0x4ec04a80c301fa 0x1dbc40887130272 0xadc2c184db0ea6) (w 0x1b1c38b835b050e 0x61c0c086fd0d36 0x102c3d1823b085e 0x994027806506a2)))) (q (q (q (w 0x32032c10f0662 0x314315862112ae 0x4e409d8015012a 0x15e429387f10a42) (w 0x85412785610aea 0x146c42481b90b62 0x32127c21f0ad6 0x20bc46283518cba)) (q (w 0x2ce431a435b84b6 0xd6c1438577166e 0xf6a1adc33104b6 0xc344ae812f170e) (w 0x184043809100aa 0xa1c0d281cf001a 0x1e44102882f1122 0xec12d8107118a))) (q (q (w 0x224186895c885f 0x3403080530266 0x231401d842f0502 0xcc412d882f06b6) (w 0x13ac3d3430d820e 0x15642b581a50b9a 0x102c19882570b3a 0x15dc2f6849a86b7)) (q (w 0x173412b83b70802 0x1c5438b83570fb2 0x1bf4386869b0c5a 0xc34205833106b6) (w 0x1cda1adc04f00ca 0xeb43d7442f89b6 0xb6c058812e8937 0x2441af836112ba)))))) (q (q (q (q (q (w 0x126c006873b00c2 0xa1c0d281cf03b2 0x20bc3c8820506a2 0xcc401d8257118a) (w 0x2f02097c40b020e 0x1c5c12b8791040a 0xc34205835b025e 0xcc4027810700ca)) (q (w 0x10144eb861c80cb 0x5440d1829d09d6 0x146c0dc82b9042a 0xfa414e8ad2825f) (w 0xc36312861d018e 0x75c15c8287025d 0x14ec2af84c9061a 0xae2097c7530b06))) (q (q (w 0x75c41b8b2f042a 0x58438486a70e5a 0x5863a985830c76 0x75c20087bd17a9) (w 0x197c31289fd07d2 0x4bc35b86cb0d2a 0x454200412f8992 0x197c31289fd00f2)) (q (w 0x158429985270f7a 0x6e208ac1b91092 0x9f4235818d10da 0xcc424284fd041a) (w 0x73c02d886a861b 0xa1c13c82b906b7 0x5842af8583061a 0x42409c853b0ea6)))) (q (q (q (w 0xc3619880f1078a 0x4521afcb3910d5 0x9fc14081f5031a 0x20444fe82e4822b) (w 0xae43db8583018e 0xc341af8115050e 0x98c19880df025e 0xf9c1f1818e822b)) (q (w 0xd5c2c289d70b62 0x1c3431686c70cce 0xcc406f81150dfa 0x2b3208ac4c900ca) (w 0x4be28084e3153a 0x63e13c82771569 0x140436a85e50019 0xb96084810b079e))) (q (q (w 0x121427e820d091d 0xec08483c505ca 0x11ac472412f825e 0x11408c42e58cde) (w 0x14440ff850d17a6 0x2ef4393873702ae 0xeac1158151001e 0x3240de8bbd0e06)) (q (w 0x2ef436780c7047a 0x7443d882e5001a 0xae415b81cf03b2 0xa1c13b8279055e) (w 0x157c2c1803b025e 0x14ec3a985310a26 0x42409c85370a72 0x3c41e7810b07a2))))) (q (q (q (q (w 0x11608a80650662 0x181a064c3e90ce1 0x37c271803b02a6 0x1b5208cc4e3055e) (w 0x9fc01d8153026a 0x4d62cc86d4825f 0x1b3c25b81f114cd 0x4d401d81531426)) (q (w 0x11408c812f050e 0x98c08a80650662 0x1145e488a8808b 0x13f2022c0650662) (w 0x20a08ac33114f6 0xa1c08a40838856 0x2e442c183c50106 0x3c409c87530b86))) (q (q (w 0x1d02041c7ef0662 0xeb40d68673053a 0x4563f783310516 0x20e02280650106) (w 0x157c2c185590ab5 0xcc435b853b0ea6 0x19404181150fde 0x288c4eb4083808a)) (q (w 0x199c5e7862d03ae 0x1a6c36388410e2a 0x11404186fd0e1a 0x3b2022c0650662) (w 0x7e0678237003e 0x93c041cbbd10d5 0x20bc264833101be 0x456140818d04b6)))) (q (q (q (w 0x45414380830349 0x7c41783311626 0x20e027804504b6 0x1e9208ac82f1625) (w 0x96c00f8115105e 0x13c12d8083141a 0x20e02280650662 0x17e208ac2571765)) (q (w 0x11404181151016 0x20bc3d0411980ca 0xd6c0d2412f803e 0x1e44097828704ea) (w 0xec42c412f8662 0x9d459580b7045e 0x8140978ae3050e 0x95c19885010f22))) (q (q (w 0x13c04181150232 0x2f0438b4083808a 0x118c14389be8233 0xd5455081d9166e) (w 0x81408c8bbd0e22 0x7c006810b0f22 0x272a097c25b105e 0xe4c07741359446)) (q (w 0xd843f4846b09ee 0x4543c8805f0076 0x18b40ec8711039e 0x4bc38a813503ae) (w 0x1bf4386869b0cce 0x199c097882704ae 0x13c03280450106 0x137437140458662))))))) (q (q (q (q (q (q (w 0x8c07640658e76 0x20e04680730066 0x3a4077801d0fc9 0x20d422e408d8242) (w 0x77402785010106 0x1140cf833107a2 0x10ec26c4083820a 0x2ce4041411585b6)) (q (w 0x20e131804f011a 0x58a046c2ab0265 0xaac26c81310162 0x2d92090c08d00c6) (w 0x45426c8065084e 0x4841ef83f307de 0x13c0ee808304c6 0x1172041c0450662))) (q (q (w 0x98c23441158a02 0x67c08a846f0243 0x225208ac10507a2 0x11a416c87f50702) (w 0xec077412f87ea 0x454131812f015e 0xcc4027808312e2 0x4c2041c0450036)) (q (w 0x110416d80b1071e 0x96c15584d909aa 0x4be0bf8b3a822b 0x220c5b282690dc5) (w 0x58424141338662 0x69409984eb0dd2 0x2f6426c886d084e 0x32099c25b0662)))) (q (q (q (w 0xfcc04641358202 0x1f2c099811500c6 0x5f411b408d918a 0x20c5d5808c822b) (w 0x20e022801b009e 0x6c198892b03b9 0x160c5e18bd4811b 0x14ec3a987f10f86)) (q (w 0x197c14680f70272 0x232455586cb0d2a 0x6c19880df011a 0x23604184c9008a) (w 0x1b8a099c4db0dc9 0x198414e8b371672 0x54e12d83310dd2 0x207c59b84dd1759))) (q (q (w 0x2eac12d833102a6 0x20e0228083011a 0x160c3a082670865 0x24d435b875309ba) (w 0x23600d8331179a 0x1eda0a9c9b110bd 0x2f5a0abc0c704ce 0x54c15b41618a02)) (q (w 0x137c0b08245176a 0x31c0ab81cf03b2 0xcc45e687ef0442 0xaf2046c08d0036) (w 0x95c0d24153884e 0x5820abc331056a 0x73c26e874109be 0xcc40eb863903b2))))) (q (q (q (q (w 0x2341d68bcd02ae 0x116022801b0106 0xada041c2571369 0xb342e8408d951a) (w 0x140440d41578596 0x2124138813882c3 0xff402241638512 0x69612b8940808b)) (q (w 0x10c420f844d10cd 0x1c740ac815d0e36 0x144c0e781d90456 0x14cc29c87210f6e) (w 0x140406386b707c2 0x102a0d6c18d03ea 0x27e410187231122 0x9fc14081ad0d92))) (q (q (w 0x6b6083870b0662 0xadc38d85f30fe5 0x1f0c2c1871d11a2 0x73c0ec86050abe) (w 0x14e429d87530c5e 0x31c35b8b8d0f6e 0x1e420eec5010d92 0x1c7c0ee89f904ae)) (q (w 0x6b414387cd09b6 0x114132870b020e 0x121453141ad8662 0x6e41e28109031a) (w 0x2ef438e41ff8ab6 0x1c720ffc1ff03b2 0xf843c781f514c2 0xcc40ff87210fe6)))) (q (q (q (w 0x1d4c2c1853b0abe 0x7fe02286c90d6e 0x136c14e894b16b1 0x160c0ff852f0e46) (w 0xcc436486b70ea6 0x2e520ffc0450cd2 0x95c00fc82f003e 0x1fca0ffc04f03fe)) (q (w 0x160c38e82b7177a 0x1adc3db875303b2 0x88614386c9018e 0x1e420c7c18f12dd) (w 0x20bc0068b4915da 0x8840c78257118a 0xcc40d681ff050e 0x8aa0c7c0450e16))) (q (q (w 0x14045af41ad907e 0x1c7c13381dc83ff 0x1da0eec6c909be 0x1de0b0846b0bd2) (w 0x13f40dc846b10ad 0x19a429d83f50abe 0x9ac134828d0272 0x58626e8723050e)) (q (w 0x18ba0b1c56d02c5 0x7640eb871d00ee 0x58a03bc501039e 0x1374391807702c2) (w 0x2c9a03bc4df0e3e 0xf6a0b0c501080e 0x241c18e84610952 0x58e28082370466)))))) (q (q (q (q (q (w 0x63c36e807703b9 0xff402283310e16 0x1de01d80e4808b 0x1a2c30281530831) (w 0xd5c1aa855d0c3e 0xb8c55381bb0692 0x1a442c8868902ba 0x19e428086830cf6)) (q (w 0xda43674153808a 0x776280854c831f 0xf1432d87cf09f9 0x17bc4714221820e) (w 0x1a2c131876f06aa 0xa040c688bb0372 0x19ec34189090442 0x54c33e80450cf2))) (q (q (w 0x24243414221808a 0x7e12d801e849f 0x2422133c0cf0615 0x13c0228683003e) (w 0xff402282210cfa 0x1a0c5de8908803f 0x11433c81d90d16 0x574564401f803e)) (q (w 0x8862ab89e2809f 0x2a9a00fc3fd003d 0x1a2a144c61f06ae 0x11433c81d9177a) (w 0x114341890902a6 0xa2e25c867282a7 0x1a3c418826311c5 0xd5415c83ad0b12)))) (q (q (q (w 0xaae14386830d16 0x22ec15ac86f0d05 0xad2155c0450556 0x11433c82ab178e) (w 0x54e1fe8153003e 0x96c1438b370d15 0x11433c801f02a6 0xff4022824f177a)) (q (w 0x137c321868c803f 0x6c022837d1212 0x17ba00fc01f04ca 0x10a40a9c48d12ea) (w 0x2cf215ac3550557 0x2b6a172c15d0eb6 0x3e4256430d8a02 0xff400f40f98956))) (q (q (w 0x45608a80ec803f 0x7e022801f0d09 0x14643e187771359 0x482022c5bb0b72) (w 0x2dba1adc501115e 0x2cf43fa85e30476 0x1be41ad84030812 0x1bcc0ae86ef075a)) (q (w 0xd6e5e286c30cfe 0x6343e1877703fd 0x57411581ad0ade 0x16bc4c141ff818e) (w 0x2cf416985e10696 0x12c41b784030b66 0xdac0ff81f50132 0x29641ce83ab0752))))) (q (q (q (q (w 0xff43768045018e 0xd6c37d84db0dee 0x19fc37786eb0de2 0x7c36186f30d5a) (w 0xeb43764045936e 0xb4e37c83fd03ff 0xd541a282dd0665 0x1bbc02282d28667)) (q (w 0x6742e54045803e 0x95c462882f001a 0x1bdc28084df0dae 0xb4e00f80450812) (w 0x20bc1adc6bf0019 0x137436b835f9616 0x7c12d87f50df6 0xeb4377436f808a))) (q (q (w 0xb4c1b7838f8df2 0xb4e00f8bc5003e 0xdbe12d80d31281 0xe121c9c88b1179) (w 0xdbc179816d0a02 0xdbe12d89b906da 0xb4a1c2c4dd0dad 0x1be2022c04506de)) (q (w 0x7c377804503fe 0x11626f86d6803f 0x1a2200fc3fd003d 0xff400c42d39306) (w 0xf3e1fe871286df 0xb240c28179083d 0x1ae21f0c50104ba 0xb4c34143ef8546)))) (q (q (q (w 0x1dfc408813907e7 0x1a2a202c5cd0b86 0x6ec09c84339642 0x2ba2241c5190efe) (w 0xf6a247c0d312ce 0x5144a4449b8626 0x12de50c86e2895b 0x2d5a25cc179046d)) (q (w 0x1c4438b866707d2 0x1a0c286c0b701a6 0x2e9c342451b81a6 0xfe2290c1410cd2) (w 0x1f1400f452f87d2 0x197c553866c8a67 0x155e4f8801e8a9b 0x137c1f084070ce1))) (q (q (w 0x73c1fe80190a9a 0x5bc54c43e18592 0x19ec0b7c2890d12 0x29b44d28b4e8513) (w 0x6ec1a282dd075a 0x153629d855f0f86 0x642a68ba70511 0x2e640e783e107fa)) (q (w 0xb240bc8185119a 0xf862a686b68513 0x1b0433e83fd0032 0x6145cc81cf0512) (w 0x14cc2ab82c902f2 0x6ea144c01f0662 0xb742af8a6d1452 0x3dc09c88fd0a76))))))))) (q (q (q (q (q (q (q (q (w 0x6140bc880d0d0a 0x1b7438e866913e2 0x73c46682890d92 0x7c19885330592) (w 0x1b541f086908513 0x1b041f0867c8aaf 0x5e45cc855709ba 0x73c00c89f1030a)) (q (w 0x14cc00f83310592 0xa2451f83fd0512 0x15c25183da8513 0xd940cf85f108e2) (w 0x17c2f484570fd2 0xc345a1850100b6 0xf860f7805b88d6 0x19f2238c1410559))) (q (q (w 0x189c33086e90a5e 0x7bc00f452f8d82 0x5141f084710586 0x5ba238c01f0512) (w 0x5be33d867d0866 0x2ec418685c70811 0x76c51a430d8fea 0xeb416f86390e72)) (q (w 0xd142008323070e 0x20c43e185c30686 0x3dc09c853b0ea6 0x2e64198830d16fa) (w 0x2f4c2918014861b 0x14ec1d585250f86 0x1b8c35b81db07f2 0x1b6436f86270cc2)))) (q (q (q (w 0xcc406f830d0d82 0xcc40a0801902de 0xb0c144814508e2 0x153200ac3fd003e) (w 0x157c0dd8159030a 0x5145cc83310a76 0x2b14360430d839e 0x5bc18686b70272)) (q (w 0xdbc19881450282 0xa242388015003e 0xeb416f848c802b 0xf9c29d88fd1062) (w 0x23cc1fc80f707c6 0x2f6c36a873b0cea 0x5bc2978b9909ba 0xb0c0e783fd0032))) (q (q (w 0x5042388015055a 0x7c1988289028a 0x1b741f08a3c802b 0x29b4213848882df) (w 0xb7422e871b08c6 0xc4c0c6815902ba 0x183c0dc81bb11fa 0x5bc38e8745101a)) (q (w 0x3dc29d88310abe 0x19a431786850a42 0x51400a86c90dba 0xcc428082890282) (w 0x137439f4015803e 0x4cc374416f89be 0x14d4246413382de 0x7c12e801482df))))) (q (q (q (q (w 0xa840a082c6802b 0xb1e12e8a8e8513 0x12c04a80c30aa9 0x4ec1a181a105bf) (w 0x20440dd81bd0272 0x17342e185190efe 0xd5c38984011182 0x1a6c37e83e909b6)) (q (w 0x199c38b86c70c5a 0x1194563826507fa 0xb2408182890586 0x40c5b882c70a02) (w 0x97416385010592 0x5400f833103de 0xb1e0c289a48513 0x76c4e084271349))) (q (q (w 0x199c38b862d07d2 0xb1c16481030e22 0x2b1c12e88c70a02 0xdbe1f48368858f) (w 0x170c38886670e2e 0x5e42d087530a9a 0xb240e78183030a 0x2e64151825d118e)) (q (w 0xccc38743e1958e 0x1c4c2e184291022 0x76c20089c10667 0x1c5431683e909b6) (w 0x40c38886670e2e 0x14045cc82c707c2 0xa8c563825d118e 0x5dc1a943e188ca)))) (q (q (q (w 0xf84317870b0652 0x1404151846507fa 0x5412e82890662 0x93a0bbc01f158e) (w 0xc3435b432987fa 0x13ea186c6cf0e22 0x9f41e283d11622 0xd4e280896d133e)) (q (w 0x122c0788463137d 0x2694194830d0272 0x1fc45cc83fd058a 0x6e43b785ef0ac2) (w 0x73c1988353031a 0x136c199430d8586 0x1c541f484011382 0xb1c38886670e2e))) (q (q (w 0x14045cc830d0206 0xff40e782c5118e 0x2b1c0bb82c3030a 0xcc400a828904ba) (w 0x85c29d4289803e 0x1c2c08186b706a6 0xff414486c90d0a 0x5dc16282c3039e)) (q (w 0x1404198801504ba 0x3dc30e4015803e 0x5de51d81db0c4e 0x58a10bc5410db5) (w 0x6341ef80ef0246 0x157c2e181b90802 0x207409d853b0ea6 0x2ab405b8a3f1732)))))) (q (q (q (q (q (w 0x60c0bc82370466 0xa9c16481cf03de 0x2b1c46282530282 0x11bc46984ae82c7) (w 0x118422e840909e2 0x4ec1f942898a02 0x6f42b087f10b5e 0xc445518289031a)) (q (w 0x5640bf816d05ee 0x8cc05b80cb01c6 0xa261fe88c5046a 0x165420788bd0e4d) (w 0xd0c19183170b4a 0x2e640bb82c782ae 0x123451d82c6861b 0x170c2008387061a))) (q (q (w 0x14ec3a988310f86 0x241c020824f0276 0x62c213844305f2 0x2dc0718161142a) (w 0x2e644628237155a 0x6ec3e382d281c7 0x1652163c4330d06 0xc5c18685a5081a)) (q (w 0xd0c1a2832305f6 0xe1c0bb8b9902ae 0x6f41a1804b0802 0x14ec2d885f70abe) (w 0x5dc09c8483080a 0x20b20abcb99058e 0x16bc09c82171306 0x55c0dd85610fe2)))) (q (q (q (w 0x38c0ac816d058e 0xab41fe8b990512 0x58438f40e386ce 0x23f4171871b09be) (w 0x1c2c334880d01ee 0x38c36e86850e3a 0x231412982c900b6 0x58c15683fd158e)) (q (w 0x16e00f80150662 0x1a0c34482b50d1d 0x261c39740e38d16 0x118c24586350e22) (w 0x1f0c0dc818d08ba 0x4ec29d88310abe 0x38e2808b9901c6 0x1c6c40680f71389))) (q (q (w 0x1a1438e870b0cd2 0x2a8c071c0e30dba 0x2dc06581611676 0x6140bc8237155a) (w 0xab402d81cf03de 0x231412983fd02c6 0x7c00a8331158e 0x2a8c4d280e280b7)) (q (w 0x2dc06980cb02c2 0x6140bc8237155a 0x22ac16181cf03de 0x2314129833100b6) (w 0x16e00f8015158e 0x125c50082d7091d 0xb0c13a8a4508c2 0x5fc0be8409151e))))) (q (q (q (q (w 0x8dc0d2820502f2 0x2b1c28080d315d2 0x2f02071c253118e 0x1c5c006810b117e) (w 0x14040f782c90206 0x38c129882f118a 0x2d9c02e40e38546 0x34085819d16d6)) (q (w 0x20bc55182a301c6 0x20bc5ca88c504a6 0x2314563806f00b6 0x5600f801504a6) (w 0x263416281ed028d 0x16e00a8a94803f 0x137c39b40e3836a 0xb8c39741038dc6))) (q (q (w 0x38c1518a1482af 0x6d400a80e3003e 0x19f200fc3fd04a2 0xeec34740e39532) (w 0x1b9a0b1c63f02c3 0xb9c0dd416d8776 0x1d8a0d2c5190efe 0xf7c26c84fd13fe)) (q (w 0x7bc0c28b990802 0x73c0d285cd0bee 0x94416282c30286 0x7c15381b5002a) (w 0x61426c8160834b 0xa9c16180150c7e 0x6940da801f04a2 0x19241d78bc4803f)))) (q (q (q (w 0x7e0da8015003e 0x69632c83bb0e81 0x2a520b6c16d0c8d 0x235c38b428987fa) (w 0xfa433942b587fa 0xb4e26f8654858f 0x1ad414442e78c8e 0xb0c0c281b5002a)) (q (w 0xebc38b42fb84a2 0xb1c3a0430d8cb2 0x18f41b78652858f 0x1c4415a83688653) (w 0xad61868329075e 0xca60f6814314ed 0x2e643e1896907b5 0x18fc1d78a4c8667))) (q (q (w 0x2874199853b0276 0x8cc093811d016e 0x5fc21e8a77046e 0x5448886b5030a) (w 0xbec1508251036a 0x137437343298652 0x5419482888667 0x61435a4329836a)) (q (w 0xad429f823686a7 0xff455e817f087a 0x119412881b5002a 0xa2417d8329055a) (w 0x1d8a144c1b5002a 0x1f1215ac40106aa 0xebc32842fb84a2 0xdbe1d786488653))))))) (q (q (q (q (q (q (w 0x6d400a801f0512 0x7e00f8289178a 0x28c4a88453113d 0x8d406d82898b6a) (w 0xf161028b0b0a06 0xf86158801f12bd 0xfce23a846b15b5 0x27221fcc5d30812)) (q (w 0xfd454f827f114a 0x1dc415a440f820e 0xf5407883df026e 0x101420042b587ba) (w 0xf741ea80f107be 0x64e1d781928867 0xad455d82f50e85 0x2dc06b80d51546))) (q (q (w 0x110e1bc895f0746 0xac400f847184a2 0xac400f88ff0326 0x11c41e2419381be) (w 0x64c238c25111fe 0x64e06f82b1003e 0x23fa241c3570c6d 0x1d02244c2b1003e)) (q (w 0x1cea290c6e709ba 0x16d450b442f885e 0x14be0c981328a47 0x14ce2e1835714c9) (w 0xf5a29fc7af0349 0x2da450f8277071a 0x13543fc82c3098a 0x944158801f06a6)))) (q (q (q (w 0x64c29783bb0a7e 0x110c54a419381be 0xac400f87f50887 0x12240c980df04a2) (w 0x14be41e86b4898b 0x14fe0b684df0e79 0xeec29f82550a5d 0x1f52262c4c501be)) (q (w 0x114c44f85b504a2 0x1e34102827f00ae 0xd4c4c644538546 0xf7c4b0452f8546) (w 0x35c06a8b57001a 0x2a3a29fca95016e 0x14fc12884b98972 0xac400f852f0ec6))) (q (q (w 0x64c262848901be 0x1fd20c9c37301bf 0x37c33e8a9904aa 0xd5434541938326) (w 0x37c0c98160898b 0x8d405189da82c3 0x11940c9c27f04fa 0x14fe2e782051616)) (q (w 0x150612880df02c2 0x37c1dd852f0d1d 0x196206fc54102c2 0x37c0b0c64709ba) (w 0x5de0bb81ba8a5f 0x15060a081851335 0x15040c282ad1319 0x12322a0c52f0d6a))))) (q (q (q (q (w 0x1536214835d03b6 0x2ba41d180ad142d 0x112402e455581a6 0xc4416d831b067e) (w 0x2c4094812305ee 0x27407780d3120e 0x5e40c182370466 0xd9c03788c5030a)) (q (w 0x50428188ab0592 0x122429782b1003e 0x148202ec1b507c2 0x8dc286806f875a) (w 0x14bc15682c302f2 0x17602e84890a82 0x17429781451185 0x1b8426e873480bb))) (q (q (w 0x17602e8372813b 0x37c02e825302c1 0xb0c0e781b880bb 0x28741ea4129854e) (w 0x13f40bc88e7088e 0x7c28183f509f6 0x17415382c30562 0x1fd402e42ad84a2)) (q (w 0xac400f84428637 0xc6c06f84890c7e 0x94406f864705a6 0xc6e12987f485a7) (w 0x260c16e87430e29 0x4e429d87c3068a 0x1ce44af873306aa 0xc6c373867301ee)))) (q (q (q (w 0x7c16982ad11fe 0x253219fc05d0562 0x4e41b4853b1062 0x1c343878355080a) (w 0xeb410b87110dfa 0xab427183b3076e 0x1741f08489067e 0xb4c158801f12b6)) (q (w 0x7c0da83f8842f 0x5e4164433f8562 0x1cdc4c2873087f3 0x1b8c4c286e0880b) (w 0x4e2202c40509be 0x5641fc814502ee 0x1dfc09d80b7046e 0x2eea0bbc2530a32))) (q (q (w 0xf840bb85b1080a 0xab41698217067e 0xac400f855500ba 0x5de169821704a6) (w 0x1a3c1d6895b0d05 0x174158801f0636 0x5dc071817705a6 0x196423884c680bb)) (q (w 0x17406f82b1003e 0x5dc129835e82ef 0x1e541eb421780ba 0x9dc06984d5109e) (w 0x1fe41618b69046e 0xac400f882f06a6 0x85c401805d04a6 0x61420f42ad82ee)))))) (q (q (q (q (q (w 0xc6e510847285a7 0x9d413b833f88be 0x8d411b81790586 0xd4c1d6851a86a7) (w 0xab4158801f1546 0xf8410b8409118e 0x231402e8253105e 0x1c5a0bbc48902ee)) (q (w 0x25407e421789b6 0x4e409d815f008e 0x14643bf81bb0252 0x1ad432b854d0bee) (w 0x7bc32983e10ca2 0x51c30d810f030a 0x99406f86410c96 0xa8c1628a8f039e))) (q (q (w 0x10ca094c05d02ee 0x111c4b68b99161e 0x34c35a8a4f0892 0xa8c28184b90466) (w 0x257c0bc8861030a 0x7bc158801f0252 0x7b40bb805d151e 0x9440bb805d151e)) (q (w 0x18fc129853e8253 0x57e094805d01be 0x1ad412780d30971 0x94c0af8a8f030a) (w 0x37c02e81290c7e 0x194c1d7871080bb 0x191c1d786da81bf 0x18f41d786668253)))) (q (q (q (w 0x5de1fe8afa82bf 0x2f2127c1b510d9 0x11ec47640bd843e 0xd4e0528ae6855b) (w 0x6ca1afc47d14b9 0x140410e41b388fe 0xf86206842c843b 0x103a1fcc2591429)) (q (w 0xf2c1404405854a 0x107e23e8b02881f 0x2402216c3570685 0x7b44d0443380aa) (w 0x11c602e8b6c8887 0x137436e82510789 0xf1602e84710e46 0x56438e87451055))) (q (q (w 0x8d411988ff016e 0xf14129814513f2 0x1740da86850e46 0x12261718688878b) (w 0x1a12263c2e30dc1 0x10140a3450d80ba 0x634078896c880b 0x14643bf81b90272)) (q (w 0x1d7423184870bee 0x2a5c0e7871d149e 0x1742028253151e 0x2a52129c3c50546) (w 0x257c1298405828a 0x137c36e42538a1a 0x17438f8253090f 0x146e26f862684a7))))) (q (q (q (q (w 0x257c38d45218c6e 0x19a407b88fc8a5f 0x2a540a287ab101a 0x1c7422982e30dba) (w 0xac438588ff0a5e 0x94c281850d00ba 0x136c3914253878a 0x17bc43d8a348563)) (q (w 0x14bc40689831022 0x9540da862f0e8a 0x94c5a1871d0e16 0x7b4547445380ba) (w 0x114c26f86dd0a1b 0x94c12a871f08e2 0x1fd41e2445380ba 0x94e129825508a6))) (q (q (w 0x1c7a1e2c7c31305 0xd644c14453890e 0x150602e8a3e8a7f 0x1b72167c2cf0df9) (w 0x20340a9455580ba 0x1c2c38e852f0eba 0x94422182c9039e 0xbec4af825300ba)) (q (w 0x11f4403415384a6 0x80c006425382ca 0x1b6c1d686dc85f7 0x14be55783308887) (w 0x11f422d455782a6 0x1c8c1d687168ab3 0x15ae26d873a8ab7 0xcc22b6c4db0e81)))) (q (q (q (w 0x2c8c1ad447188e2 0x11c410282511616 0xd6431944718aae 0x15d616e89148aaf) (w 0x1c8a238caaf08e1 0x155419841a5834a 0x11c62388aaf09ba 0x2abc198805d0e45)) (q (w 0x7b4406447188e2 0x15de418848d0aab 0xcc22a0c5410661 0xd440a3457982a6) (w 0x34c06b80d503da 0x15e415182c10972 0x94454742c188e2 0xb12160c4710582))) (q (q (w 0x11c415182c104a2 0xb040f182528583 0xcc402e84528583 0x15dc29d43518582) (w 0xde41d180b70276 0x17438e86850eba 0xcc416181cf02a6 0x22a2bbc25106a2)) (q (w 0x1440268b55007e 0x34551887110b6 0x34c06b80d5028e 0xa9c15f83790746) (w 0xd4419881530aee 0x14d409c403f88e2 0x15543ae80f7091a 0x1b7438e86850cd2)))))))) (q (q (q (q (q (q (w 0xb1416482a7039e 0xcc4238803f00ba 0x1b8201fc2510582 0x137c371404d89be) (w 0xafe1d6871c82a7 0x1b9a160c7390e22 0x11c639e835189be 0x11c41d68bb70885)) (q (w 0x110c373453588a6 0x23fc557803e8887 0xc7415a403f92be 0x1a43fb455586f2) (w 0x15e606a88048aef 0x1616101810913b1 0x23922c8c2051435 0x42c18e819d0636))) (q (q (w 0x3543bd431b8812 0xc6c00645998406 0x167654a85990637 0x2a542ce88f706b5) (w 0x2dc15a88f08b3b 0x23dc0068897063a 0x167454a813306f2 0x20bc0bd8998856b)) (q (w 0xad418d859d8196 0xc6c2ce835a8637 0xd6e099831b856a 0xd6c1d6895b0035) (w 0xad601f82b50636 0x2c0218dc7791331 0xc74480435b832e 0x16861dd86488b3b)))) (q (q (q (w 0x1004196811107d5 0x14a43de813900f2 0x15342fb85f50efe 0xcc4311862906ba) (w 0x2dda294c6f10dd6 0x4fc247454d84ae 0xdc412b803b0106 0x1bb406983a30a52)) (q (w 0x19fc1d683b3076e 0xfc2d086f309c6 0x2ea43cc4083856a 0x18fc294c1d906aa) (w 0x63414388488b67 0x22e22ddc28504fe 0xeec2d945cf8216 0xa1c42345b3816e))) (q (q (w 0xd1440887988bcb 0xe9416e81d906aa 0x20c19885b3152a 0x1676005859c8be7) (w 0x17e606985f5917e 0x1a0a303c2fb04fd 0x14a605b80d30a52 0x95c08a854d0295)) (q (w 0x16741d183711226 0x16440ce828513ce 0xad4198803f0a52 0x4561d685f30106) (w 0x160c118876f145d 0xa1c0c682b904ae 0x341018607050a 0x20c0ec81150616))))) (q (q (q (q (w 0x20e2e785f30662 0xdc424741158ec2 0x5f40ce89e70746 0x95c2c8859d046e) (w 0x45615a81150bf2 0xb020a5c75f0571 0x20c08a800d0b32 0x16cc2d040838b9e)) (q (w 0x6a08ac331007e 0xfc08a80d3075a 0x137c37b41158106 0xeb400d8b530463) (w 0xf7c4e0430b8dae 0x764214831d07b2 0x137c398448f8662 0xeb400d83a306f2))) (q (q (w 0x454185848f0dc2 0x39208ac083007e 0x32185c0af027e 0xeb400d848f8af2) (w 0x45608a8083007e 0x14a61d683a30035 0xb9a2a6cba30571 0x2dc069863f0aaa)) (q (w 0xe8c1bc85228b3b 0xeb41dd801b0b3a 0x32291c03f0106 0x148c48f85290156) (w 0x45601f8083022a 0x32c1718b530035 0x28ec1dd86530ba2 0xf5c18983f50d16)))) (q (q (q (w 0x137c39b837f07ba 0x167600686e3007e 0x167405180ab0a51 0xfc15a8523001a) (w 0x20e08a872f0106 0x45623e819b0b95 0xa12041caaf0105 0xf5a15ac1990406)) (q (w 0xec185452387ea 0x14a617187508617 0x15da2cec3f50ce5 0x18e435e85b388fa) (w 0x1f040e781e103b2 0xf7c1fa867306aa 0x137418e874107b2 0x172e37c85f50dce))) (q (q (w 0xad435e81d90b75 0x1be42e5800d0406 0x17ce0418739007e 0xc4c1b488131205) (w 0xdfc1eb83dd07be 0x172c00685f308e2 0x20c39987390e2a 0x5940e145cb807e)) (q (w 0x18e435e8069032e 0xae40e781e103b2 0xf7c1b485cd0b1a 0x17ce4e9828712c2) (w 0x17ce2f9895308e1 0x3542cc8b5308e1 0x1ce42e585f3001a 0x166601f80830df2)))))) (w 0x5cb8b9e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(9,145138152308745),(10,14966702233),(12,117660227911766),(13,117660630597718),(15,1004403328727646255),(31,136354341593271),(34,105565599457344),(38,126456320385126),(39,13208337187767973240879),(45,136354408874158),(46,106115153797167),(47,139104395854000),(50,138554572750960),(55,1135043458022252631),(56,139103389196475),(59,6789122479188201341073),(65,614090803521227667738425499745),(66,66498631687124958158471313),(70,8194885791725961331992154069131298),(77,963870386016665623),(78,138553901662310),(94,83568722632727),(100,8928926761944420720733),(111,1080981568514556001),(113,16241868830),(124,1099011914909302966),(125,157783140196394),(126,163425615864559321056148537350),(129,133057014612080),(138,15168037003),(139,3166841946425881866471200815241582892791603226),(140,138554707198038),(143,3210026235790281293849),(144,139104932692121),(146,14832328853),(148,963872585040011322),(149,121508719665298),(151,1139547611231355047),(153,16913416378),(154,86322065784966),(165,2398346971951317467174),(169,131953878524016),(170,23757471843),(171,1080990361923018823),(175,963856092365594652),(176,138550948593688),(177,136349643186206),(182,1116994972370608186),(183,1292595222442278960),(187,16309215367),(199,12987588791864161697846),(200,132505379938449),(201,6936818046012461826182),(202,1342104577746755594),(210,138555109343356),(213,436899746758778906),(214,2029367053930761338902),(217,1040432681274704047),(238,8523413698179507732623),(251,1139547611231355057),(253,139104395665583),(255,963875881494519872),(256,11289920815357093109778),(261,139104395952245),(267,138552827338838),(269,1089973376754573487),(270,8228076619823022727334),(272,107295856132375647535620130),(280,133053792387131),(295,1080969473349263407),(297,102816619561135),(307,100615582834826),(313,96725208226832054089023535),(324,8966194082950402990227),(325,9150404801458388541468),(327,292766414593712159),(328,1612380482799722566),(329,7084252354570109820987),(335,307039355139028688265558638620),(341,4464621029226292314160),(342,1094502268303753416),(344,16912375904),(346,842273747377537171),(350,1085498367650955409),(351,131949516423255),(352,136355549724784),(355,9298275991627162722397),(359,188030850195478),(361,1071983720075239590),(367,12462851243135096229352136712359469079),(370,3800470679780097130543),(371,133053390454808),(372,12027736550504451858438),(373,1040449725651321031),(375,97025631923314147166126128),(381,842273747645841542),(385,76473745654671269252628625),(389,6789108968389319221393),(390,1135024764043100257),(395,181424519471114),(397,842273747578830995),(404,1035911484024823895),(408,1425454),(409,136351925117048),(413,8154384215269987958920),(415,76171182090812593725063322),(416,1292624905967648790),(423,1121528814340014225),(424,136351925076083),(425,103366643605651),(429,102816284008587),(431,12416573610),(435,16107839632),(436,193521630584924),(438,1121523314298642585),(439,864774697849118784),(441,16912957470),(446,16911917086),(450,105565599539264),(452,1116992773347090489),(453,1089992620221554834),(455,136352327458880),(457,111229957072649543863828577),(461,954873082702602381),(464,5132066197919072488653884682371286),(478,216198623455862810),(479,138550747488352),(480,1116998270905163831),(482,233653133828176),(483,1139547611231699126),(487,133055873171542),(496,36271648864101102147436578),(501,307039356319737415769300418588),(503,1139516821147484313),(505,1139543212044009646),(507,139103053611165),(508,139104932544695),(514,1117010368285384849),(517,139104865443997),(519,995407130697097386),(520,9298023807094151676058),(527,842269348726972551),(533,1441218405574606903),(534,183624952004625),(535,138554707411056),(537,599230082293161386320573096075),(545,136353804664890),(553,16241868896),(562,106115557187614),(563,9335137990867450216649),(564,139104932692152),(566,132507124736170),(568,136355683713144),(577,1089950282312065105),(578,1139547611231649980),(579,12483190880),(580,126449676247070),(583,999917327058288774),(589,120960373178443),(598,1085473625417654417),(603,8855274904080005603375),(604,9334921798841802350742),(610,131947905556510),(611,1035930174715650106),(613,139104395665584),(624,224308694499386),(642,14351864145614343323654),(643,1135028616293875868),(644,1747451634491162658),(645,282280554242613596177798807570),(646,1139516821147680913),(647,15089733908562725388294),(648,1842027226665943074),(649,3449143),(650,4169432579004432842800),(651,157783140196390),(652,3547439),(653,102264246001680),(655,136904701452472),(656,133053390389264),(657,1139532765609566362),(658,3481873),(659,3514641),(660,1445712111812141094),(661,1071959527463968910),(662,157783073046566),(663,1818670),(664,3416349),(665,194070312468497),(666,136355683942586),(670,14315123807345938333762),(671,1504264404861640721),(672,1135013221453193390),(673,138554706690072),(674,14499591248083033849922),(675,217711624732730),(676,307043587818360484003345612858),(677,8228094636420488282251),(678,292766964349394970),(679,11806461178466844139537),(680,102816284008475),(681,3186987),(682,41210997089144401588686757182564458518),(683,1035907086716551249),(684,129757540114602),(685,138552827412601),(687,3481903),(689,4169432579003291918374),(690,3186995),(692,3383607),(693,138554572169328),(694,138555109081203),(697,3547447),(698,122060219670551),(699,1071953480082661515),(700,122060220588179),(701,1896143544348737592),(702,166037731794982),(703,1121480429922320529),(704,1441187618846343197),(706,102816619552915),(710,3547457),(711,3187015),(712,133603213631638),(713,3252579),(714,14647165200672710262850),(715,3285347),(716,614090803521227667739767783521),(717,15052993570294320398402),(718,1139547059998621724),(720,864774699459813440),(721,3187019),(724,3023183),(726,43985431420954),(727,3514703),(729,96768768483467),(730,14161469587),(731,3449175),(733,6899884008967802060847),(734,16912375838),(735,1040453574142902407),(736,4169450593402942357552),(739,16711999681),(740,4169450602750603173935),(741,614090803521227669940737196129),(743,12550627462),(744,40686628102170),(745,16175128798),(748,2941281),(749,1589827849979445286),(750,2941263),(751,31435871654542306642878486),(754,226512079429680),(756,1085498367919333552),(757,12617998475),(758,15089999657227778498594),(760,139104597450972),(765,8929066404873044705419),(766,211692274780987414),(767,1292595222710714416),(769,3449209),(770,3449191),(771,6936818045460759527558),(773,176477455179807),(774,29058392086),(775,508947441903681553),(776,8539496118570289373311757392994342),(777,1139540462862344379),(778,3416445),(779,16712007737),(780,1044936275129983006),(792,163425616196627736531044548614),(801,16980582643),(841,1139547610761756872),(852,1139543761531543739),(853,123616834470152191827386402),(859,157236001693727),(863,133603213631627),(929,16309215430),(931,1094496770007195795),(932,1504264404458881094),(933,9150233644884560453681),(934,3383655),(935,2941249),(937,3383583),(938,2629919),(939,176473696845846),(940,8929224051753341321418),(942,1117019159009239136),(945,136355549216880),(946,1616858794464968760),(947,2941215),(948,157784281120816),(949,207262304403512),(950,133606233923782),(951,3383599),(953,23689682966),(954,869297544366366874),(955,3481959),(957,12282380438),(958,864757652734271518),(959,3547423),(960,117570471175457090184601610),(961,102816082608270),(962,37480722248663320767070242),(963,11142297321521979711530),(964,770141377353998358),(965,9335147008512400974026),(966,1094478076094898346),(967,1441214007528063023),(969,8855139778499468304443),(970,9298262516566905512115),(971,999917328065044615),(972,15200662114419358572592),(973,1094477525801844870),(974,11437526296992653131814),(975,1288077325875011610),(980,157233854013465),(982,139104396050640),(985,1139543212849643722),(986,21542199318),(987,292766964349394966),(988,851266649557827642),(989,6752228991040782237832),(990,3514721),(991,4169401060404111015983),(993,3481935),(996,3579082725447916797974),(997,10537361542),(1000,8781690611216795689130),(1001,176474837868582),(1003,2398324453952576495638),(1005,1292563332980850710),(1006,1292563883072208918),(1007,2810143),(1008,3209985700644520189978),(1009,18438295717155610424459286),(1011,9150548936445525671993),(1012,16980353224),(1013,1116992769656283190),(1014,1117010367546662966),(1015,136353804632118),(1016,3514655),(1017,1116998272918749241),(1018,139104933011640),(1020,16711614631),(1021,1139516821147631770),(1022,16712106041),(1023,2892079),(1024,194067023912998),(1025,138555110080632),(1026,122060220317843),(1027,1071959527463968934),(1028,129755929600175),(1030,79172421288017),(1031,292766964349526054),(1032,3383631),(1034,9298280537558256320614),(1035,139104933011688),(1036,2744607),(1038,138550747488286),(1039,1134992872366907451),(1040,8929061886975671803965),(1041,13208413754460270542886),(1042,292764765326139414),(1044,8781492448984833335435),(1045,216198623187427350),(1046,1035930179346415643),(1047,842274297670213779),(1048,3481969),(1049,122060555894859),(1052,842261651407437968),(1053,1135012671898738843),(1057,247607957051759257103510880262),(1058,891425040207164606059832467494),(1060,292766964349526058),(1062,13208332681418425950255),(1063,1103514963975757970),(1064,130857051578507),(1065,8892402629995381784720),(1066,130857051480203),(1070,999917328333758611),(1071,2398346976349900914710),(1072,1094477526137757862),(1073,508945242880426001),(1074,999920077649698963),(1075,1121528814205984944),(1076,1139544860908855483),(1079,16643711006),(1080,133605092835482),(1081,132507124990160),(1082,9298280542513911357661),(1084,100615582793866),(1085,16711614569),(1086,2040052),(1087,16711614641),(1088,122059885076619),(1090,136355885326525),(1091,12953551008),(1092,128107333427404),(1094,1094477526070509718),(1095,1094477526070542490),(1097,16712106185),(1099,133605562704022),(1100,139103120760986),(1101,1094498969164882074),(1102,851278746333962378),(1104,252231819058208790),(1105,1441220604597829661),(1107,132506990731457),(1110,1288061931101593622),(1111,139104194674893),(1112,102815746965565),(1113,2066283061724846440470),(1114,11437373169657520209951),(1115,999914580024598730),(1116,102814740201606),(1117,16980582641),(1118,1657386792527921249),(1119,1094477526070411403),(1121,106115221422225),(1122,12282175623),(1123,869297544769020057),(1125,1585335794821365789),(1127,16644243543),(1130,136353804386390),(1132,1035949974516023496),(1133,122060220809351),(1134,100617193570454),(1135,72544035642981357741228062),(1136,13577312604388260847663),(1138,133056746307754),(1140,136905507061991),(1141,16712098023),(1143,8781695141208057888968),(1146,1139547611231781084),(1149,53332488618058),(1150,43985162985498),(1151,1974494),(1153,12322934004627232448586),(1154,139104530301141),(1155,98416425255046),(1156,136345952116766),(1158,11806425149669825175577),(1159,101167352135815),(1162,122060220710935),(1163,175934276116540),(1164,8781442908838840983698),(1165,297139463225707137219013705794),(1166,3209981193196400885791),(1168,1121529913046376658),(1169,16309256407),(1170,16242204894),(1171,968358042658816138),(1172,16980582613),(1174,122060556288027),(1175,11289970354952994185234),(1176,122060555313227),(1177,8929066404872709161106),(1179,999917328870269063),(1180,9335169527061367455956),(1181,4169450602748791193647),(1182,14430126230),(1183,133606502359242),(1185,2398346975798534291481),(1186,16175087821),(1187,999917328266346631),(1190,500916249596007452038377671161135122415682),(1191,9150675058121249792105),(1192,1094477525197996179),(1194,1949911),(1196,1094492920508293259),(1198,14832697501),(1199,1892574),(1200,122060556165259),(1201,120960373448843),(1202,22415990864),(1204,22416023632),(1205,1071983720075436198),(1206,1139516821147566234),(1209,1139543211641413819),(1211,22416023622),(1212,183626025934918),(1213,1974487),(1214,138554573168861),(1215,9298240007917235052746),(1216,12212194982943049449538),(1217,183625354764368),(1218,1504264404861722711),(1219,1504258906900848657),(1220,1121502422637977753),(1221,127006546550959),(1223,8929061901822569136274),(1224,9335119975917305544858),(1225,183625354764362),(1226,8781668103664690380955),(1227,1040453574143172743),(1230,16712007833),(1231,1089974476467519658),(1233,1139531666232508604),(1235,1094496770006950035),(1236,76473598085222827482857642),(1237,1139540462862344349),(1239,292766964886265878),(1241,16712007863),(1243,16711999641),(1244,1040432681274515591),(1245,136905573720217),(1246,1094478076094898330),(1249,157236001497113),(1251,252231819058208793),(1254,931005870027791519697861410912),(1255,116009685147786),(1256,30225285546889652440678410),(1258,846779546028163211),(1260,102816284008602),(1262,9335115473417257050290),(1263,102266796220470),(1264,176474837868586),(1268,1071953480082661511),(1269,103366643802266),(1270,122060556288147),(1271,106114684551321),(1274,127005405601962),(1275,103366643761299),(1276,100617327452256),(1277,1139532765609918618),(1280,114912589840528),(1281,6899906535768877908119),(1282,8966135548799832473746),(1283,133605831139506),(1284,2028404386888390116771249403281414),(1285,8966135551548611543186),(1287,1040432681274695830),(1288,8781668103664690380938),(1295,134706416558269),(1296,1017935575335125146),(1298,508942496047685674),(1299,292766964282376209),(1301,9335146998065966678170),(1302,9187564047074940698790),(1304,9187564047075276095689),(1305,6862837375893399617562),(1306,1657386792259026961),(1307,1035927976296177703),(1308,23018946630),(1309,1080966175620202523),(1311,16912957536),(1313,183626025934922),(1314,1135039063466459306),(1315,1139516821147066461),(1316,8781496958631842013354),(1317,8781492448984833540251),(1319,1139547061408858300),(1320,824256600088977543),(1321,1085464278964977830),(1322,8781690634858845749382),(1323,1094505566838505638),(1324,1035945574924869696),(1325,1094505566905884838),(1326,130854300278954),(1327,1067474072060125338),(1331,139104396050608),(1332,1094496769671348371),(1333,968374537145409671),(1334,127558852591782),(1335,1139547611231781052),(1336,1071980969685639343),(1337,999910180568653971),(1338,130854434578607),(1340,8191322758107861549202),(1342,76471494575357098660921391),(1343,851216066855387153),(1344,8854941606371364626482),(1345,139104060244156),(1346,136905573728423),(1347,122060555919499),(1348,14295900304),(1349,13577348635934797389872),(1351,1139516821147680944),(1352,1139532212565377168),(1353,1139547607875936432),(1354,16644751512),(1357,139104597115068),(1359,999920077649698973),(1362,1049465171914449106),(1363,3800421136335905357871),(1364,133051108442199),(1366,1089973376754573478),(1367,1818799),(1368,1116998267214422080),(1369,14430027926),(1371,15503081502),(1372,130857521504398),(1374,127557711626392),(1375,6936818041062713122950),(1376,15503966383),(1377,1080963972637270070),(1379,12953264273),(1381,27381350499),(1383,1135033558256771143),(1384,101167351849095),(1386,8781442908837834277003),(1387,9298276032309361516649),(1390,1071960077957988527),(1391,139104597016733),(1392,819740354534367366),(1394,130302598029450),(1397,8892402627797902033067),(1399,1139540462258323611),(1400,103366643826731),(1401,138554908754131),(1402,1089950282312196177),(1403,106115490054319),(1404,103366643810479),(1406,123615100178952994481725446),(1407,999920077112828061),(1410,842270998262898835),(1411,842274297670353043),(1412,896317493198766215),(1413,1094477526137757831),(1414,118211594469526),(1415,9335169510015715664027),(1417,102814740267142),(1418,139104932765880),(1419,139103052218396),(1420,9298262511619103187123),(1421,8781474434036232470663),(1422,124258371362986),(1423,1017916331868340363),(1426,1040432681274720431),(1428,136902151168167),(1430,968375087236694151),(1433,100617059246230),(1434,130857722790027),(1437,1139547611231748280),(1438,13208332681419566800943),(1439,1139516821147631786),(1440,139104396001450),(1441,16712081601),(1442,963870386016215063),(1443,69518842685763405895426071),(1445,3800277003555106447382),(1447,9150620988537844391975),(1448,1085495069049110694),(1449,16309215382),(1450,133605092892873),(1451,508960090381082646),(1453,11437373169657520111647),(1454,931039112868091513011654033446),(1456,1441214007528095791),(1457,1441187618913443865),(1460,1121502422369714342),(1462,16913416288),(1465,2398328957001978265617),(1466,122601989398551),(1468,309521584144439989845096759330),(1469,122408351372412926619615298),(1471,139100771704989),(1472,16711753912),(1473,837770698042949747),(1474,999910180501299293),(1476,8781690634856228503694),(1477,136903426408632),(1479,11843372707403870634032),(1480,106394770402078996147478615),(1481,130853628944519),(1483,1657386792259166225),(1484,131951059804241),(1485,106114684526745),(1486,16175055023),(1487,106114617417881),(1488,824242854582960266),(1490,139104396042416),(1491,157234122448925),(1495,963832448436281361),(1500,1139547611097522352),(1501,133055269781590),(1502,16712081561),(1503,193528878342224),(1504,133055269281878),(1509,183632468435031),(1512,7464798344888952921596390418014218),(1513,123314123386407213708361757),(1514,8681168446197887243031481388605464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7644c185af17a9 0x106c3a782b88be7 0x7242018159039e 0x1af423e8b1d039a) (w 0xd5417183af0be6 0x1cac352821f0e2a 0x34c2aa45f38e66 0x17cc1bc83a3016e)) (q (w 0x4143478673051a 0x1ce402c805100ae 0xada02cc03f0df2 0x8e411d81590a52) (w 0xfc37c8715046a 0x100c14683a30e66 0x2ac08084b10ce6 0x16400680a90146))) (q (q (w 0x16642e586e708e2 0x16601f80830df2 0x32041c2030635 0x5940e24105856a) (w 0xc6e23c81e7056b 0x131a238c9d50c0d 0x198a263cacf09ba 0x12c2294c6fb07d2)) (q (w 0x162055c0a90156 0x8c436b455591fe 0x166618985d08463 0x1f4a17ac30905e9) (w 0x2192184c78f03b2 0x73c0e245cb86f6 0x26e05e809a8be7 0xe7a05ec831172d)))) (q (q (q (w 0x2d407345f5860e 0x18861e086c28bf3 0x19fc3798b4b0d85 0x9c01183a48c47) (w 0xd5c29984008c57 0x6ae1ab81aa8a67 0x1e5a319c0b916ad 0xcd4248464185da)) (q (w 0x11ac23a85e8866b 0x195e06b89468923 0x71232cc7930de9 0xa1c524465b830a) (w 0x184232ec2b7039e 0x5743674611848a 0x1ffc1b446798e5e 0x1ae60ec81b88d6b))) (q (q (w 0x209235ec7dd0275 0x10a430846db83c2 0x2e435e47098b0e 0x197632e82ba8e8b) (w 0x1d122edc4030bb5 0x11ac541474f82ba 0xd8e1b1808a8ea3 0xa8c0cc81e31491)) (q (w 0x7de0c081f68eb7 0x1d7e4de80570f19 0x8da3b0c75516c1 0x14043b8c16514ba) (w 0x3401181cc8ef3 0x2c6a3c6c203045e 0x26c33d47918046 0xb4584409b968a))))) (q (q (q (q (w 0x6b60ae81ac8f27 0xe723d0c7df0739 0x5fc52947a385c6 0x1b1c5a5870e82ff) (w 0xd5438f47a58d06 0x15d62ba83448f4f 0x166a3d5c1e10f6d 0xcc23d7c3b50772)) (q (w 0xadc11d81cf0366 0x13623d8c2b916c2 0xd7403d430f861e 0x42c50181c28f83) (w 0x206452147c5832e 0xbbe17782ba8f8f 0x4ea2bcc3fd0af1 0x4442140fb81f6))) (q (q (w 0x4e404a8043035e 0x85409d807900f6 0x11c00b8a088023 0x4e40dd81b9012a) (w 0x8543bf85190276 0x5c023850e80f7 0x4e40dd81b9012a 0x5e3a9876f0276)) (q (w 0x163415d807b0571 0x163428c827280f7 0x9ce2e38730835f 0x239203bc25d00ed) (w 0x2c56a47cd866e 0x1f4e47f87368f9f 0x166c27f80170bc9 0x122c17e8463064a)))) (q (q (q (w 0x1e9c1a28343091a 0x17dc2d88383071a 0x1c1435181d900f6 0x24b41de42fd8e52) (w 0x118c18988e5031a 0x4e413884e0864b 0x14643bf80170372 0xc9424585f70bde)) (q (w 0xc961a186a30e0a 0xe0e29c851316b5 0x6e227fc1990dc9 0x1e3411b45e583b6) (w 0x11f40cc81650466 0x2dc3db868c8fab 0x78c2a586f7050e 0x59452e87d5039e))) (q (q (w 0x664280877904a6 0x19541d8873c8a97 0x1c4c10d825704b2 0x2c1210dc54b07fa) (w 0x16a41a1454b8406 0x7e00f86ee8fab 0xc0a3ecc7a10279 0x3dc3f0430386c2)) (q (w 0x8404541fd83fa 0x22e28f84088043 0x16b21c4c3890c41 0xf544fd831301e2) (w 0xe7449883468a3f 0x14e429d85b70f86 0x1742310c6b7018e 0x59410e47dd81e2)))))) (q (q (q (q (q (w 0x10723f0c2590fbf 0x2e2220ec8ef060e 0x2bda0eec50103ba 0xb7453647e584a2) (w 0x1ffe23e81c48fef 0x24005806d03ca 0x204e23188089017 0x6640f48a5d0591)) (q (w 0x4e4341481b88ea 0x20d6200870a904f 0x66441bc1e713e9 0x4b403e80e6907b) (w 0x33c3dd407d957e 0x9744634037806e 0x1eee0838018825b 0x794280852b0031))) (q (q (w 0x2dc4d7452b802a 0x3bc07382870476 0x1a400680af00fa 0x4fc00a852b00d6) (w 0x6409686ed0076 0x24ba03ec6830f76 0x6a414f85090aca 0x24c2c182b70426)) (q (w 0x228441280dd0ea6 0x8ec05b80230276 0x1a6c38680ef01ce 0x1bb408782650d8e) (w 0x6a63418019025a 0x6443888b850f7d 0x8ec0c080910d62 0x3b4030806900aa)))) (q (q (q (w 0x4b437680dd001a 0x2bc058807d0032 0x4fc385803b0352 0x244188839a80fb) (w 0x4e405f86308123 0x1dbc0dc87530276 0x64438881d90f32 0x61c38a80910692)) (q (w 0x1ac407682630302 0x3c0358023004e 0x1a6c0d480b100fa 0x43c13286c70dfa) (w 0x4b4376803b027e 0x125a03ec6830032 0x125a048c43508ee 0x1ec2e641a988ea))) (q (q (w 0x1e3c26c87e68427 0x1dcc200439b8dda 0xa1c09883df0a57 0x23c1a487b5056e) (w 0x39c11d8181016e 0xec385813f01de 0x1eec00c812d0dda 0xba073c07d0d06)) (q (w 0x18c00682db060e 0x6040bd808700c2 0x2c401d813f01c2 0x18c444402f815e) (w 0xe6a070c0870316 0x7940c286b10f6a 0x2dc06e802901c2 0x644388802f01da))))) (q (q (q (q (w 0xec00c812d027e 0x2bc058807d0d06 0xac188402f81ce 0x18c076800d05b6) (w 0x2240c0818500c2 0x2c4057802f011e 0xec09f807d01ce 0xee11d87be805f)) (q (w 0x1eda030c3910169 0x4ec3a98583011a 0x1f6150828080c7 0x1e3a044c02705e5) (w 0x108a046c1d913c2 0x11fc4fa818512ca 0x23ac02d408f82d2 0xb4c4fa40b192be))) (q (q (w 0x11ec058819902d2 0x2a2a058c019080e 0x184441881590be6 0x10a432e85870b12) (w 0x1d6c38a86ed0fce 0x116c5228463078e 0x120400c86c70332 0x38628080b10e1e)) (q (w 0x1f9c2148baf0a29 0x1bb40f086ed0e2a 0x276441d827c81cf 0x39c59d84d3094a) (w 0x18b452e81e3030a 0x664280870f03ca 0x39e00c80b101c2 0x6642808a4b13b1)))) (q (q (q (w 0xda427388bc8317 0x1d343de85ef0e16 0x62a169c4170bc2 0x10a438a8a85094a) (w 0x564201870f05a6 0x62e2808199038a 0x1f9c38a87090cb9 0x1c5c3ad812f0dda)) (q (w 0x56438786c70316 0x66407381c502f6 0x2c4280801901c2 0x4e407a878081c3) (w 0x1bf434d86830f4a 0xa6428480e78d8e 0x19343f8802f0cce 0x203c121823d0ac2))) (q (q (w 0x1bb40ec83090376 0x574209869b0e1a 0x18ca0c5c6b10d8e 0x73c547871707d2) (w 0x199c326809b0f4a 0x1c2c0a181450d06 0x104c00c818b1186 0xc20a1c6b10d8e)) (q (w 0xd743e08563060a 0x76c0dd85610a4e 0x1fc4073851d0e16 0x30c0ae81bb0ac2) (w 0x18b40ed87a50172 0x1b1c20986b10286 0x2ebc00840318d06 0x231c3768309101e))))))) (q (q (q (q (q (q (w 0x1e9404d80310cce 0x1a6c38680190d06 0x1fc429384130dfa 0x18b40ed81bb0ac2) (w 0x1ac4363815d0286 0x1c3c0588bc08023 0x28407540318022 0x2dc04d827f041a)) (q (w 0xef407d818301e2 0x2a3c151899f031a 0x18b40ed80310e2e 0x6405886830d62) (w 0x462018c0110e1e 0x6405880310a1a 0x2092018c0110e1e 0x1b1c326809b0486))) (q (q (w 0x39e056820c8163 0x46008895f0e1d 0x4434180150161 0x1ac401886ed03b2) (w 0xc61ae84008023 0x147438580130f81 0xc2402380b90f02 0x1a0c4138b730bca)) (q (w 0x76436386fd0d36 0x14942c1876f0ea6 0x4411d878f0b12 0x2f42009c62d0d62) (w 0x30c0238afd0b4e 0x1a6c41281390372 0x1dbc3a981d90dfa 0x162441885831022)))) (q (q (q (w 0x1c2c3c7858b0f7a 0x4411d86c70cce 0x4c01786830d62 0x4c04d813a8027) (w 0x1e3c2c187530d06 0x4e008823b0d62 0x2352058c09b0d79 0x4c376801104be)) (q (w 0x4c376801104ba 0x1b1c05886828023 0x105c5bc84ce8027 0x15bc2b487770c02) (w 0x50e0708aae8163 0x19720c5c0110e26 0x160c169c19908fa 0x11bc18c8808860b))) (q (q (w 0x156404586928723 0x22c4d484d48117 0x126400881990722 0x46400c87e70476) (w 0xc14045c18b0932 0x62e00c80110dda 0x2764182c0f1104d 0x1d4c2b4822503ea)) (q (w 0x6400886c70316 0x291c245408b8116 0x420c5c35d0062 0x262c20441438286) (w 0x11f40cc82a3148a 0x22c0cc8143133e 0x22e00c80110902 0x66423e81e30389))))) (q (q (q (q (w 0x22c0ac80190022 0x4e410685508287 0x160c3a986831016 0x2cec4cf82870572) (w 0x50c3768181030a 0x6640e281cf0f06 0x11f404581590032 0x38408c439b8022)) (q (w 0xe6c008847d0a06 0x1e0c405820c8737 0x22c0ac80190332 0x1d4c18289d90022) (w 0xe6c3f382d30b06 0x6400881430dda 0x22c07085028117 0x2d02008c01108fa))) (q (q (w 0xc1c044408b8332 0x5a404881cb0842 0x62044c479086a 0x46400887110116) (w 0x24441e84088123 0x24600887110032 0xae42c1881112d1 0x1eb40e786ed0692)) (q (w 0x10d45d288a7050e 0x644728409133e 0x386008871108d6 0x29fc23588bb149d) (w 0x2e9437681f10c5a 0x4438880910d62 0x386070818d0812 0x3845a182a3149d)))) (q (q (q (w 0x44388801908d6 0x50e2bd858681c3 0xada070c0e10231 0x90c3d783078bda) (w 0xfa4333802f0c9a 0x1bf434d870d07ca 0x41c042439b8d8e 0x27ea042c3e90cce)) (q (w 0xd84181838d00b6 0x9e4513862d0322 0x25cc27e86ed050e 0x11ac35880190be2) (w 0xc0e0c680110e22 0x64438585330c59 0xc4c18183df07da 0x4645a0846b08b2))) (q (q (w 0x38404880110e22 0x17c0c287ac8123 0x44388811901c3 0x4438884750122) (w 0xa8c26582c28123 0x4438881ef0032 0x11e40f38adc8233 0x4438880190607)) (q (w 0x108621e8816878f 0x4e409d80c315f9 0x442f8871088b3 0x12541a4883488b7) (w 0x1ef422d83df09ea 0x10843f382b70b16 0x11e408c86ed0122 0x4438881e7050e)))))) (q (q (q (q (q (w 0x124c0a182b68843 0x12ec27887150fce 0xa1c0f384210966 0x443888479078e) (w 0x50e08c86ed0122 0xf1e25d805b0a05 0x18b40e78191092d 0x242210c54f0576)) (q (w 0x18b21e3c143078e 0xd2424b81f106ae 0x162c3de870b0802 0xf7c16d843f0842) (w 0x1ac427c84fb0672 0x1c521f6c4fb07da 0x9141f6442190fa 0xd2443943ed8842))) (q (q (w 0xf7c27a870b0802 0xadc2c587bd0be2 0x4438883ed050e 0xfb608c86ed0d8e) (w 0x8ec3f3843d1675 0x4438883c707da 0x11d40a181190122 0x159a08cc0110e22)) (q (w 0x25c10081550b2e 0x5741128229082e 0x50e00a8502812f 0x6ac18980f107b9) (w 0x11b416d83750a66 0x2b2a1e3c62d0e16 0x18143f8841708b2 0x6340de855d0ac2)))) (q (q (q (w 0x12b438583e9078e 0x91c3268683002a 0x24424c86fd0d36 0x6d421381190e2e) (w 0x61c21e8715087e 0x1c4421a870f02ba 0xf1a1f6c6c70022 0x178c1f485190afa)) (q (w 0x55400a84170e16 0x116409d85d70136 0x24424c86fd0d36 0x6d421381190e2e) (w 0x10d4387815d087e 0x1a0c36380110e22 0x133c25a8096878f 0x108630185130c0a))) (q (q (w 0x108429c8405078d 0x126413286c707da 0x109c08c87170122 0x61c164843d0e2a) (w 0x10d438781ef0032 0xa8433380110e22 0x6640f3817e8593 0x10d4387417f8662)) (q (w 0x161a1e3c0110e22 0x1bb43f382b70842 0x24424c82650d8e 0x1c5400c81190e2e) (w 0x109c00c82c907db 0x1c4421e83c7050e 0x4438884750022 0x64008871102fe))))) (q (q (q (q (w 0x2c43b2809682ff 0xfb414d829709ca 0x11d456e86b102ba 0x1c3c16186ed0fce) (w 0x1c3438a8435030e 0x126413286c70d36 0x1c4408c87170122 0x5fc21380190022)) (q (w 0x6140088711087a 0x440f38710812f 0x440f787108163 0x3c428b882682ff) (w 0x153c42242c98506 0x18142c185d70bce 0x52c2ae876f0bda 0x574164818d0f0e))) (q (q (w 0x18b40e7869b0e1a 0x2d42164c71103e2 0x1c44387840702f2 0xf1e04b80910022) (w 0x1c5c1648287101d 0x12640ae86ed039e 0x6400881190122 0x1ac436383c702fe)) (q (w 0x185c38a42c98162 0x1574289879d044a 0xb240fa83ed8376 0x5fc37683c702ba) (w 0x1b1c0e780b10d62 0x5741f640b1812e 0x5fe0fa86c7012e 0xb2600884750e21)))) (q (q (q (w 0x160c2e1839b0801 0xd0a1cdc1190e2e 0x4e409d81bd05be 0xe6c3a9876f1022) (w 0x125c1a486830e16 0x7440eb862d0592 0x99437e869b02fe 0x25c00887110032)) (q (w 0x5fe363815d0162 0x8ac11d84ad0135 0x4438886c7044a 0x10041ef80848593) (w 0x11d424b870b0692 0x1c5c16485710f7a 0x6400887110232 0x2742042c0b1012e))) (q (q (w 0x6ec0de804b03a6 0x18542768219085a 0x10042e185c51022 0xa1c150866707d2) (w 0x15cc112823b0586 0x99434d870d0a32 0x8660ae83490c5a 0x2e6c161825f1529)) (q (w 0x10041f486670542 0x124c23182190b9a 0x1c2c0d4834908ea 0x7d40bf86ed010a) (w 0x4438881190e2e 0x57405880970032 0x75c40740858d8e 0x90c009417f82ba)))))))) (q (q (q (q (q (q (q (w 0x5fc316802f0c9a 0x199c08387750dda 0xd2420084eb07d2 0x1c5c2e68475092e) (w 0x6400887110232 0x1b1c0ae80b1012e 0xc142be82848027 0x6400985190efe)) (q (w 0x21438586c702ba 0x125c203841c8027 0x2c4009870f08ee 0x443888091012e) (w 0xa1407f82ae8027 0x2043cd800d1036 0x2b7424b857702ce 0x25c0cc81c914a6))) (q (q (w 0x11e405880910232 0x4c35880110e22 0x1f3c036402f8032 0x26c30640818392) (w 0x49c20080ef0b9a 0xf6c1ef83fb0256 0x12a4341870b1512 0x25443cd885500aa)) (q (w 0xd2419b808113b2 0xbc2498add092e 0x5f452e81c9004a 0x25c0cc8a5308f2) (w 0x4438880910232 0x6400986b10162 0x1c08584708023 0x11f40cc87708027)))) (q (q (q (w 0xbe0c082528033 0x8ca040c757056d 0x5c4589402f805e 0x642a58285005e) (w 0x1bd43db868a805f 0x11f40e281cf03c6 0x2dc143802f045e 0x1443c6402f8032)) (q (w 0x11f4042c22f039a 0x64017827d0502 0x35c00640198332 0x91436b402f81aa) (w 0x7640db40918dce 0x1ef41b4871e812f 0x2c61ef8b610b16 0x3561de826b1091))) (q (q (w 0x3be2d18041062d 0x122a07fc1d9051d 0xf7c31941198faa 0xfac1918a42824f) (w 0x1ca438287c9076a 0x4dc29d87c309c6 0x195448a83550257 0xb6c17c82ed0c82)) (q (w 0x1cdc237810f06e2 0x5fe38f80f108d6 0x1c7a0d4c3f515fd 0x195405b87a70256) (w 0xbe41768641074a 0x43c1c6884f05b6 0x3c434683d513da 0x1cdc23783f507b2))))) (q (q (q (q (w 0x1aea095c8e508d6 0x11ac39b8b1d05fa 0x5fc1c0892511ca 0x4ac27d82a70dee) (w 0x341ec868d11ca 0x4ae1fa83d513da 0x4ae0958aaf033d 0x1bda0bfc03901d5)) (q (w 0x111c07f84fd054e 0xfd455785030d76 0x1a3447f87370dca 0xfd44d1412b8256) (w 0x1ac0b381c6836f 0x89646d85348433 0xe3426083d70f96 0xfd40db84fb07ea))) (q (q (w 0xdc443e8534836f 0xe52147c52304a7 0xa9e14783f507a6 0x48c153825307a9) (w 0x94e1fa84f1051e 0x1f2c11283710a69 0x89616c82530d26 0x894291838d09ed)) (q (w 0x8960db83f504a6 0x6240c380d101c9 0x250c1788a6d05ce 0x59c45786c10812) (w 0x83c0cf847d14d6 0x4743ac88e501c6 0x3c43e581010246 0xb6c23788990632)))) (q (q (q (w 0x6dc14387b9044a 0x4ac26f83f509c6 0x626220899c81cb 0x6de5b180b90f69) (w 0xb9c0db89b30d81 0x137c49c84410312 0x19041c0420f85ae 0x392112c2d7001a)) (q (w 0x138c3dc8287041e 0x38c09584df07ea 0x130a107c3f509fa 0x89a129c0e505ae) (w 0x14e414f851303f2 0x2e426f81371286 0x113c10c800c83f3 0x3c429183d906f6))) (q (q (w 0x77c198847d03f2 0x1b5c0a682ef03b2 0x136411d825f0302 0x1b7c1fa84e3021e) (w 0x1b0423586e30d2e 0x2eea0a6c4df1366 0x11040a68227875e 0x94c229835505ce)) (q (w 0x11ac37180e509e2 0x53609584df041e 0x148c098837b0165 0xbbc0ef81f901e2) (w 0x136411d825f0dae 0x1b7c1fa84e3021e 0x137c4d986c10d2e 0x11ac3718355044e)))))) (q (q (q (q (q (w 0x11040a682e709be 0x13c412982d708a6 0x38c095820f01ca 0x2ce07282530312) (w 0x8f41f0414d95be 0xae415b81df048a 0x1f0c2c18903117a 0xc4c29d87531062)) (q (w 0x19045dd87590f3e 0x48c08e80370d82 0xb5c34b80f10f96 0xfd4229828705f2) (w 0x89201bc4e30f72 0x148c0c4853506f6 0x118c072814d006e 0x137c107846b0dc6))) (q (q (w 0x137c0b640378256 0x4ac072889308a6 0xde07180370166 0x2ce0ec821306d1) (w 0x39612180b91049 0xc92095c3131025 0x1c14351807b0b62 0x5e43c1414d8e52)) (q (w 0x77e0cc847d0392 0x3a20fcc243138d 0xef203fc0eb00fe 0x16ec13e80f1031a) (w 0x84e1a68316841f 0x3c414387610271 0x83e0ec85bb041e 0x8962f1860916b9)))) (q (q (q (w 0x89e06387a10d6d 0x2b94033831911c9 0xf6428383dc84a7 0xa7e02e83be851f) (w 0x102458f42a78662 0x11ca164c22f040a 0x135c4728b1905b2 0x81418d82c90872)) (q (w 0xb2602a8197045a 0x2e0216fc47d14e1 0x2aa438942f9845a 0x22bc49482da85fb) (w 0xc32192c723060b 0x136c2808325060a 0x102406782f905fa 0xbe610282fb01ae))) (q (q (w 0x29b2182c79509a9 0xac11782f90872 0x2bcc26a42f985f6 0x93c5cc848c864b) (w 0x14ec1298831010e 0x52440e8137085e 0x2b4405b805d030a 0x2a7c26c8427003a)) (q (w 0xc941eb827b01e2 0xbec0678305040a 0xbe447f82f9045a 0x213c22384f6803b) (w 0xf72043c3d707b2 0x13cc1c0828108aa 0x21e0438b1509aa 0x135427783cb11c9))))) (q (q (q (q (w 0x13f41d084fa8293 0x21c13b827b0292 0x814281801d010f 0xbe406b822d0406) (w 0x8145b6401d85f6 0x21c281401d803a 0xbe41168203003a 0x7617d80d7040a)) (q (w 0x8bc00e87830661 0x7611682fb15a2 0xc6a043c32f0f99 0x11dc5164149832e) (w 0xbe606f871c84a7 0xf643f484f31125 0x11c41fe80550592 0xb2600e810b000e))) (q (q (w 0x74164887f0f89 0x7400380db045a 0x72164c3310406 0x21fa009c3310026) (w 0x10cc0e14305845a 0x4c13b83050fc2 0x34c1178203040a 0xcc400e81970592)) (q (w 0x541fe80da8027 0x65e2f5801c81b7 0x8be39d81d90df5 0x2582164ca1f09a9) (w 0x65c164800701b6 0x8b400e8013036a 0xd1a009c2050406 0x1c7200ec13b1032)))) (q (q (q (w 0x51a0cbcb99101a 0x12e40f680130816 0x94400a82c50586 0xa7c116c2a30fca) (w 0xa7c3f28330853f 0x14040f182b4853f 0x8b414f8275054e 0xa7e0cc8558845b)) (q (w 0x64a153c3530019 0x2c1a0c9c22d121e 0xcc423280db0f12 0x56448781650326) (w 0x8b411a80b70466 0x94410e40db84a2 0x1a420c9c1e302ca 0x8b63748675174e))) (q (q (w 0x9460c980db0a81 0xad60bc81f71559 0x36e12880db07f1 0x64c06d83fd00b5) (w 0x9461ac834480b7 0x8da01fc05b007d 0x9545b4805b8026 0xb4015888c8593)) (q (w 0xa2614485908057 0x1a320bfc25b02fd 0xc3c0754305829a 0xb5c2608a9a861f) (w 0x16e02d8232864b 0xcbe16b837113f5 0xb6a19bc2e30c41 0x96402d434d8cae))))))) (q (q (q (q (q (q (w 0x17fc09c435382d6 0x1d7c153438183c2 0xe3623d8a5a854f 0x8621cdc3fd0b95) (w 0x9ec042421983ca 0x2260f38088810b 0x147a1c0c3590701 0x11f40e443a18fd2)) (q (w 0x13242aa43bf8332 0xcbe1fe832e878f 0x89a0bfc0cf02fd 0x46c05a43eb85c6) (w 0x46e3e3813a816b 0x1e8a1f6c77d0cf5 0x95415a4405818e 0x1fd455642b5807e))) (q (q (w 0xb2601f82c904aa 0xb2402e812f08a5 0xfc12a8a8f0662 0x36e01f80db155e) (w 0x5e402d412f856a 0xfc12a80db025e 0x4be594803e81b7 0xfc09789f916d1)) (q (w 0x36c198805d0e46 0xfc0c98aae807f 0x17605b8590807f 0x7206dc7f900b5) (w 0x5e446e412f85c6 0x24005806c8327 0x1c843ae89cc84ab 0xfb434742b58e3a)))) (q (q (q (w 0x24604886c08593 0x102e37785a10df1 0x27a220ec08d0e39 0xbba210c1e50a02) (w 0xa7437442ef83c2 0x217a14ec81f0cc2 0xe2c1ee442d848a 0x1774411438b87b2)) (q (w 0x31c344442f868a 0x97c15444338d9a 0x1b0426f86d0887f 0x116607f8330888f) (w 0x4cc1fa8a87006d 0x11bc0cf88e4806f 0x226402b8aaf0632 0xc64099846f11ca))) (q (q (w 0x9c0e5819e88b7 0x60453682f3000e 0x102421c84d902f6 0x116c28083fd115e) (w 0xb5418c846f11ca 0xebc173419f8266 0xb6c22084d904c6 0x67c099887d0982)) (q (w 0x72e22983fd1776 0x1304192843f09a9 0xdc0cf813305b6 0x1b5a179c4410396) (w 0x208405844398f7e 0x137c21c40b18dee 0x114c1ef80370162 0xbbe1ae82ee8163))))) (q (q (q (q (w 0x13f455780b10661 0x15c08640b18266 0x15e22789ed07b2 0x27b421cc3130235) (w 0x38c03480b9001a 0x71e23e81c70432 0x14840e38a7d0661 0x15c229813305de)) (q (w 0x26cc223810309fa 0x6040bd823b05e6 0x4cc01b843f05ce 0x72c131825f0462) (w 0x134427780b080af 0x97c11d82f30206 0x4cc0e58037087e 0x15e17984d900ae))) (q (q (w 0x17342c686170575 0xaa427e83df0802 0x17a41a481cf08a6 0x8c4349843b1462) (w 0x15c5a1847508d6 0x4cc0cf81cb006e 0x2c64ef86d480af 0xaf2081c4dd0df5)) (q (w 0x67e23a843b06c2 0x12f41fd83390669 0x11d402b84d112ba 0xfc00841c7887a) (w 0x190c02b401b8036 0x86605d83728397 0xaf639684dd0dbd 0x100c20384150139)))) (q (q (q (w 0xbbe1aa86f485cf 0xbce26387430035 0xcd602b82dd0eda 0x8b219cc31d12b1) (w 0x1941b485cd0efe 0x2e041ef895d09ba 0x8b60e58a3f11fe 0x1adc05b8b530035)) (q (w 0x15c01f80b116ae 0x28fc1b485cd0efe 0x2cc297436186e6 0x1a5c15e83610dae) (w 0xaf61b98a3f0db2 0x23fc1ef822d00ca 0x97c37d422d8396 0xda42e6858d0b02))) (q (q (w 0x28fc116823b09ba 0x1941ef895d0cea 0x8b60e584dd11fe 0xadc135813906e5) (w 0x17343bf858d0476 0x18cc1b9436186d2 0xfc13080b102c2 0x137403283610df6)) (q (w 0x2e0447f83df147e 0xbca116c1cb045a 0xf7c15e42f385ba 0x72c11688ff00ca) (w 0x30406280fc845b 0x10042e6877f0276 0x6ac29983570092 0x31402480fc857b)))))) (q (q (q (q (q (w 0x4e409d83430182 0x17342e1877f1022 0x67c37183550802 0xfec08782bd0c4e) (w 0xdcc51f82d505ae 0xff400d86970db2 0xda2087c3df045a 0x1b8c4bf82e70bb2)) (q (w 0x15c26c81c7084e 0x43c1e1850107be 0x4a20cfc22d147e 0x28fc1fe819f04c6) (w 0x10c44bf419f845a 0x67c26382ad080e 0x6c28083c3021e 0x43e02b822d07fa))) (q (q (w 0x1fd20cfc3550dc5 0x1b741d7864704c6 0x43c11683fd0036 0xff4186410f80ae) (w 0x8b451f810f09ba 0x10ec0e3410f8396 0x16bc1a241c78396 0x25fc1aa82e70bc2)) (q (w 0x136421381c700ca 0x140447484c704c6 0x28fc1e183fd0036 0x43c02b81cb045a) (w 0x71e2288502821f 0x3b20e5c15d0a5d 0x58201cc039016a 0x3b651f80b5875e)))) (q (q (q (w 0x5fc067825b0071 0x248c076801a8073 0xcd2076c057021e 0x248c00d84c7086e) (w 0x3b20bfc057021e 0x281416d800d0072 0xc6402b81c71242 0xe608783d7063a)) (q (w 0x28c076825b061d 0x12bc25e82db013e 0x43c1eb80390152 0x106a0e3c31900ae) (w 0x25dc2d586050396 0x101c179809d0806 0xe40e380b10156 0xe602b810f07ae))) (q (q (w 0x16ac2db82190739 0x43c491801b12ee 0xdd416d817f06d6 0x58418c80570072) (w 0x274213829082c3 0x96c1b684d9046e 0x2c40638372838f 0x18141ce80b7038e)) (q (w 0x5844bb85ab0b6e 0xdac1ba82db02fe 0x43c491801b0072 0x3b201cc31900ae) (w 0x58622084d904c6 0x284104825b0169 0x12f41ca84af09aa 0xf3451f816105b6))))) (q (q (q (q (w 0x248c00d83190072 0x3201cc057021e 0x265421280b582ea 0xbcc23d840710a2) (w 0x131a0b0c3d913da 0x248c00d850111d2 0xb740b08057021e 0x58601c8057021e)) (q (w 0x5d61b980c70fb1 0x5d425382330161 0xdac131887d0ff2 0x6c1ec83d501e2) (w 0xe402b810f1246 0xe4a087c16101da 0x204430285ef05ce 0x109c1aa83450b56))) (q (q (w 0x98c5de84d900ca 0x14040b0803900ae 0x190c0878a3f01da 0x934347403980ae) (w 0xbfc08b40578c7e 0x3b60f387de80cb 0x43e1d681770035 0x45e17180c70bbd)) (q (w 0x7720b0c1db154d 0x2e3c15d417582d2 0xadc032840082ff 0x14c42c185c30572) (w 0x19614685370ea6 0x71e3398ba70dcd 0x18a0e5c3fd14d1 0x1e2031cb7b09d6)))) (q (q (q (w 0x149c3de80310222 0x101c055411186ba 0xd5c1e2853a8413 0x33449342198276) (w 0xeb432186f8845b 0xab623d8a568523 0x142c2a980030329 0x1d0c37642bd8a12)) (q (w 0x4e429d87c31306 0xff41bc893685ab 0x1be4092857e85af 0x4961ee83d5075a) (w 0x1b0c37c888d0071 0xdac173c227075a 0xc4c3248015024a 0x18a40358993075e))) (q (q (w 0x14ec3e182d506ae 0x1bb433f80230272 0xab416b8a590de6 0x2ac2092c025004e) (w 0xe6409d42f38072 0xc4c1a385b10efe 0x18a217fc36b07ba 0x86401c8015083e)) (q (w 0xebc1cc86f90c92 0x3c417382ff075a 0x1bb433f8023024a 0xab416b8a590de6) (w 0x963778025004e 0x2762013c0510269 0x1cc1c281258f36 0x148c37d8135804a))))))))) (q (q (q (q (q (q (q (q (w 0x9401383dd00aa 0x155445f803885af 0x9452c82270d86 0x1bbc20983970cfe) (w 0xb5c1b5837f001a 0x260a16bc025004e 0x14ec18b87c30642 0x169c07b8ba70ba2)) (q (w 0x1f6406080c50a1e 0x19fc34c86eb01ee 0x89c36140c18cc6 0x30436b888f05cf) (w 0x1541ee836b14b2 0xe5c33f804100a6 0x1bba020c2d70826 0x10409a86fb0522))) (q (q (w 0x42401c838e8083 0x940208051001a 0x1b5c02f81028083 0xd24177810903d6) (w 0xb54006807300da 0x1bbc33f80f100a2 0x14e209802505ee 0x13740f5805f0df5)) (q (w 0xd5c17780150c52 0xebc16a86490692 0x492060c6ef01ee 0x1924314801500d2) (w 0x1f0c4c183af06ae 0x40e37780250a76 0x1adc09d805d0d85 0x30402ec6d70206)))) (q (q (q (w 0xbdc33f866300a6 0xe5c20980250082 0x17413282f280a7 0x9c02086ef0cfe) (w 0x1ca013c02500a6 0x101c42a8a5502d2 0xe5c01386f308f6 0x28c1d14027804a)) (q (w 0xff40128051001a 0x10601386ed06f2 0xe437c83bb0ddd 0x1cc11681250c92) (w 0x1045a9887100aa 0x9601280270dda 0x22da013c1f71525 0x2d541bc83651402))) (q (q (w 0x14e0eb807a8083 0x1c3c39983ad0e35 0x1ce2fa88d880bb 0xd12060c3290e35) (w 0xefa081c1bf0fee 0x16a451a413583c6 0x66423e8a44837f 0xf7c189853283af)) (q (w 0x3ea0fbc3d707ba 0x51c05c807d031a 0x1c7c0fb80150caa 0xfc36886bb03b6) (w 0x18dc05680a90d1a 0xa845a18b9080fb 0x170c1618a8f0e26 0x22843a9823b12f6))))) (q (q (q (q (w 0x7bc01f86d10276 0x7de4bd8712828f 0x1b440a38291818e 0x7d438f868d007e) (w 0x9ca03ec07d0e6e 0x14e4289822b02ba 0x271c123813b0e7a 0xfc36881478172)) (q (w 0x195412e80e8848f 0x7d435d807d048e 0x1f605080a50d1a 0x195203bc14500ed) (w 0x28403e8077028e 0xfc36886bb014a 0x158203bc68d03ea 0x76c2f283bd0222))) (q (q (w 0x4464af873080fb 0x1de01f80770419 0x253c0ed815d0ac5 0x257c39b8af50e62) (w 0x18dc01f86d108ea 0x1aec56380150a06 0x76c4008030828f 0x91c5a18736848f)) (q (w 0x171c1f4873102ba 0xfc36882a30e7e 0x9ce0638712848f 0x1b440ae82911055) (w 0x73c3468111007e 0x5438f82470586 0x26243388ac70c6e 0x9860a382610d76)))) (q (q (q (w 0x98439b8af100f9 0x18dc346871f048e 0x51c4c48ac70ce2 0xaf203bc0770d76) (w 0x8ac11481d50422 0x1ca4351882b0bfa 0x1f609d85390a26 0x257c0a3c3fd05f9)) (q (w 0x2e403e815d0e62 0x1954132803f0da2 0x1aec39b80770d1a 0x1f455481f680fb) (w 0xeec39e407780ee 0x25ec29a407d8072 0x253408841d58072 0x1cdc1aa83690766))) (q (q (w 0x20c42e183b703aa 0x19c45d3853b0ea6 0x137401c80370e7a 0x5437287290e0a) (w 0x1dc346807d0caa 0xeec32a40778e3e 0x44628884e080fb 0x9242e484e90362)) (q (w 0x1ca4351878f16c2 0x1f4c03b86f70d76 0x75601c82650b1a 0x173447f83690e6d) (w 0x2aa438983fd03aa 0x75603e873d0caa 0x7641ef84eb0609 0x7de35d80770dee)))))) (q (q (q (q (q (w 0x24ec27381a70221 0x16c0ac81f70296 0x1ca4351823b0492 0x1bdc0ec803904ca) (w 0x4461aa86bb00ee 0x76428a84271365 0xd5435d80770dee 0x1c4c05d882a834f)) (q (w 0x16c1fe81590d1a 0x7640d3823b0222 0xe403b86f70d76 0x25541d7871280b7) (w 0x16e02d873708ea 0x1cfc0e78bb90e61 0xeac03180e502ba 0x1a34389809b0d7a))) (q (q (w 0x1ca438286a307fa 0x16c36882430d76 0x18e03b86f70caa 0x112c39f8aff0191) (w 0x10c4129886714ce 0xf7c0ac815d0e62 0x4463a2868c8193 0x160c34687530f51)) (q (w 0x44406481cf0576 0x1dc37b82430d76 0x1b4401c80630e7a 0x1f439e81d500b6) (w 0xee42a440638caa 0x23840bf832b076a 0x764394870506aa 0x20c435d80770dee)))) (q (q (q (w 0x18c39b890d0b12 0x99402d86d10486 0x1f439e81d50072 0x1dc37b86550d76) (w 0xfa40a6405b8e3e 0x1a8c1aa80b307be 0x5438f87290e0a 0x1dc37b81d900b6)) (q (w 0x20cc52140638d76 0x1ec05985b107be 0x18c3388037020e 0x1c7c39487050d46) (w 0x1bdc0ec805b002a 0x23ea031c6bb00ee 0xf741eb831307be 0x170c5df83d480ef))) (q (q (w 0x4e42d687530626 0x23fa03ec07701e2 0x18c39b805b002a 0xc04266891a80b7) (w 0x16e02d868c80c7 0x13f2059c3270f09 0x241c4ec40c9889e 0xa401187828223)) (q (w 0x5fe1e584fc829b 0x8d20d3c4910ea1 0x9cc36841d584b6 0x7de02d821b07fa) (w 0xf3c1cb80390a69 0x23a108c05b0332 0x1cda123c05b06aa 0x91e02d8247106e))))) (q (q (q (q (w 0x94e2808a5d00b5 0x1024171859908c1 0x14ec3e182470e62 0x1c7c28081f7026e) (w 0x1b92108c3cf0422 0x8ac0fa826f13b2 0x86c29c86d10a26 0x7140ac81f70276)) (q (w 0x844078850100b6 0x9ac215873c848f 0x6642c186e50072 0x4ec10e87530da2) (w 0x706108805b0382 0x9ac137842d0e79 0xefc36886e50072 0x91c0e0805b0436))) (q (q (w 0x84409f89ef0dee 0x86e06383ce8383 0x1b420e0c1f70381 0x16c05b821b1666) (w 0x228413784fe8437 0x86c12b86d114ba 0x140402d81c10476 0x94a0e0c6370422)) (q (w 0x3dc372805b0332 0xd0409d421b8422 0x6644ec81c503ea 0x20bc36880c7043b) (w 0x20a40788421001a 0xff4389850100b6 0x86c10880f70dca 0x70631b81c10ce2)))) (q (q (q (w 0x86e18b83a91301 0xd0c20080490646 0x14ec3a987c30b86 0x1c4c24183ab0276) (w 0x70403a83fd03ee 0x1c7c10887290e0a 0x10c196821a80eb 0x170c03c83430802)) (q (w 0x14ec3a985250f86 0x18da021c3570276 0x1c4c1d5804303ca 0x1ca438283fd03ee) (w 0x73c38f821100b6 0x2baa021c14700ea 0x14040448837086a 0x10c346407583ce))) (q (q (w 0xc5a021c05b155e 0x168c17483430002 0x253429e83450b1e 0x10041db83b307ce) (w 0x162c40888310f7a 0x61aa85830b12 0x71202dc35f1649 0x6640b9847f0302)) (q (w 0x4ec40c808e80f3 0x34034862906b2 0x1e45078ad1016e 0x5cc3c182030cfe) (w 0xfc0cc88370dea 0x40a02dc19900b6 0x8c203cca35084e 0x16e01f86ad00b6))))))) (q (q (q (q (q (q (w 0xe340c281870365 0xfc356805b02e6 0x2260df825080b7 0x10a047c2ad0085) (w 0x170c0c54103940e 0xa8c57c41478bde 0xf2425388688303 0x6060f18180830f)) (q (w 0x2a420c5c5b10689 0xa8c4438a9303da 0x221c41c827e8367 0x6fe54981ed0546) (w 0x1b2431781610e39 0x7060cb86b30e36 0x6fc073827b14bd 0x9c0d98613133e))) (q (q (w 0x9e54a82a3007e 0x50e01381810285 0x12ac25f831105b5 0x6ce222846f06ce) (w 0x13e420784a508bd 0x6140a181b30c26 0x267c13e81870306 0xb140a28a8f007e)) (q (w 0x60e01382a304ba 0x1a120c3c19711f9 0x60c16e81870c32 0x614078803f0022) (w 0x2a3c15182c5028a 0x18620c1c02704ba 0x63423d81c1077a 0xcc400881850306)))) (q (q (q (w 0x2a3c0e78181007e 0xa8c12e82c5028a 0x7bc0a180f1004e 0x50e013825d151e) (w 0x51e2f2876f028d 0x1a120c1c91d0c49 0x63430f868b028e 0x51c0c1418792da)) (q (w 0x25b40c68331007e 0x51c48e86ce828f 0x25b40c68331007e 0x51c48e86c8828f) (w 0x73c198803f030e 0x50c0f7896d031a 0x97454782c5028a 0x441518181004e))) (q (q (w 0x12c40214027807e 0xdac20184a10287 0x5861ac8160828f 0x14ec41887c300f1) (w 0xd640c980b70276 0x18e40e781490e72 0x1c5203cc68f00d2 0x1eac0a4c0c710e2)) (q (w 0x79c31c86f90e72 0x714034805503c6 0x1a3c1408287039a 0x4ea0c0c88f0da6) (w 0x7d40a481838fb6 0x564369868f050a 0x223c0bc81c900aa 0x1ce202ac47d0302))))) (q (q (q (q (w 0x70c529806b0e96 0x2d4c38a4149839e 0x8c3db80c702f3 0x1b4c0b381c30292) (w 0x6061408287111e 0x4ec35b80b702f1 0x73c15c85830ea6 0x1b4c34782870302)) (q (w 0x5e637c888f0502 0x5e40f181670ffd 0x15614280550f36 0x15620bcc1710f05) (w 0x18e41ac85c108c6 0x52439c817900d6 0xfc0b886f90636 0x1542048287041a))) (q (q (w 0x320a4c2810012 0x8720bcc14913ee 0x1b438a80c703ca 0x13d41cd81df0d1e) (w 0x1024401855908fa 0x3410186d300aa 0x102408a81790292 0x83202ac28500aa)) (q (w 0x1b412a814d141e 0x11f452e81df050a 0x7940b48185071a 0x5260cc805513ea) (w 0xe340a480790bf5 0x77c4fa8169030a 0xc0a02ac19900aa 0xe0203cc05504ee)))) (q (q (q (w 0x78c37c860f0256 0x2be407880790e72 0x18e4347805504ee 0x144054800d00d6) (w 0x153437c407980aa 0x95448c81cf03c6 0x154078847d0d1e 0x66403c827d050e)) (q (w 0x1e403588b880f3 0x10a028c05500a2 0x2ae426c40798396 0x54280802504c6) (w 0xeb41d786f90c92 0x4ae1fe86ed0dde 0x3b20a4c5010fa1 0xd5c29540ed84ae))) (q (q (w 0x5e61bc8042829b 0x10a0c0c4af0085 0x12642614185880e 0x64e3cd8042830f) (w 0x10a0d9c4a90085 0x126410641bf8946 0x72e25d80428387 0x10a0e6c3750085)) (q (w 0x81402141f786fe 0x81e1038042840b 0x213a106c8710085 0x126420442118932) (w 0x87644d80428437 0x10a118c8f50085 0x126443a4247920a 0x94e49f804284a3)))))) (q (q (q (q (q (w 0x1d6212dc7430085 0x1e2c021425d8932 0x98e24c86a884c3 0x10a139c9a70085) (w 0x12644c742779416 0xa46515804284f7 0x287a156c4991265 0x5dc02142bd8932)) (q (w 0xb16585804282ef 0x10a16ac8610085 0x126452742d794de 0xbde502804285e7) (w 0x239217ecb530085 0x121402142ff8932 0xc163a380428607 0x10a187c499133d))) (q (q (w 0x126409940f981f2 0xc462c880428267 0x14d2071c49901c5 0x2ac02143278932) (w 0xca644780428157 0x10a195c49915e5 0xa9c021432d937a 0x21e24c8086854f)) (q (w 0x10a19ac4990a85 0xac02142898512 0xd0624c838a8057 0x10a1aec49908b5) (w 0x23a402143619246 0xd9e24c844686cb 0x10a01bc499006d 0xce4021410f821e)))) (q (q (q (w 0x82610480428673 0x10a012c0250085 0x494021436d8c86 0xdd635f8042824b) (w 0x10a1bcc8970085 0x126407340418082 0x10e095804281cf 0x492095c6590dc5)) (q (w 0x4f2092c199055a 0xff4131437f8fb6 0xe0618c82fe84c7 0xb6418c83f104b9) (w 0xb661fe839e84bb 0xe16122876b099d 0xe2e08180a505f9 0x2204006427784ee))) (q (q (w 0x81c0bc83fd02ee 0x1742081c2770206 0x1b22103c3a705ba 0x137436a87ad031e) (w 0x197c45687530b86 0x220419c86c10cf6 0xd841ef80a3001a 0x2a941bc80b702ee)) (q (w 0xff4081818500e6 0xb7400e407382f2 0xc4c12d80b70207 0xde4039820d0cf6) (w 0xe43f7407387fa 0x7c02d418f80e6 0xa7414986fa803f 0x1e1c28c822484b7))))) (q (q (q (q (w 0xf7c1b442938852 0xe362ad874086f3 0x96e12d829d0dad 0x22b214ec7f31169) (w 0xe3e06385810eaa 0x28dc1c9c2430e89 0x1b2432786ef0d0a 0xe661fe8aae872b)) (q (w 0xe7e37e80c7059d 0x1d20c0c8850301 0xa1c0d343c387fa 0xaec21583c5839e) (w 0x82c1c243c9848a 0x1244213828707ee 0x82e2358493034e 0xe1616682cb1471))) (q (q (w 0x21321e5c0390e0d 0x11ec38082d10596 0xb2c1a385ab0c0a 0x26c00e42d1859a) (w 0xb3416580150d02 0xf341688502879b 0x25521e6c21f0d5e 0xb4635783cd05a2)) (q (w 0xb421cfc39f0d01 0xe7a168c3fd155e 0xb341a385ab0b6e 0x2842168c2cb05a2) (w 0x2dc0ea439f8632 0xeb4167864b0e0e 0x1d242d585b7075e 0xb4436282cd0596)))) (q (q (q (w 0xb4436282050dfa 0xeb41e543cd8dfe 0x1c0c37e83cd0dfe 0x1b6445686648797) (w 0x2dc1ba83390d02 0x5e41fe83a3001a 0xf3616886c50af2 0xf2a1e7c1770795)) (q (w 0x1d242d8877f079a 0xb2c38182cd0dfe 0x2dc00e43cb879e 0xb2c34082fd079b) (w 0x23fc1e543cf859a 0x1b140f387e087e3 0x2ec00e43f785a2 0xb3416580150c96))) (q (q (w 0xf2c1f883f7003b 0xf2e1e786fd0d02 0x1bfc1e783ad0df9 0xf3c1e58706879f) (w 0xff41c282ce8797 0x1b640cc8778859f 0xf2c16886c509be 0x1bf2167c2cf016e)) (q (w 0xb3c34083fd003a 0xb3e2c2800c803b 0x1a0416682cb0799 0x6bc0ec8702870b) (w 0x1abc1a385b111fe 0x1bac16682cb155e 0x7416886c5007e 0x454167401d870a)))))))) (q (q (q (q (q (q (w 0x25e424342cb82e2 0xb8c20c85e10b5e 0x15e41a8801b0852 0x5c4165800d0072) (w 0x104c10d811502b2 0xe6401c8326859b 0x4143ee868485a3 0x65c385806b05c6)) (q (w 0xc4c0e7811906aa 0x25543c181c508c6 0xb440cc829f05be 0x120423e8115059a) (w 0x1bba082c4130436 0x125208cc723004e 0x1da409c42cd8322 0x4142ab848a870b))) (q (q (w 0x73c09c853b1062 0x66414f81c508c6 0x1b8a1e5c21b08fa 0x21445840198032) (w 0x160c11982370572 0x4e41c287530476 0x16c0cc81c5039e 0x21623e8173036a)) (q (w 0x108c29d84270179 0x28cc28d82dd0272 0x137c02d8173010a 0x1e6202dc47d036a) (w 0x78409c83590ea6 0xe402283510a36 0xb2c1e540bd807e 0x6402d821b017a)))) (q (q (q (w 0x16e0cc831b09be 0xb2c02d841f059d 0x41400c405b822a 0x174200cc04d09be) (w 0xc4c1cc801b05c6 0x4cc02680190f66 0x13623e821b00b6 0xb4202dc3c30ba5)) (q (w 0x692026c04d010a 0x2f61bd893d019a 0xd12082c4db0349 0x14ec2cf87c305d2) (w 0xee41da87a90a8a 0x41440a872306aa 0x104c3968397063e 0x7419a84db0d22))) (q (q (w 0xb6c21b81a4820b 0x1b540688423020a 0x265c2df8371139e 0x3400788db05e2) (w 0x3e26d847b07fa 0x258447f897d08b9 0xff4007819d063a 0x1c8a007c47b0266)) (q (w 0x15ac19a86910c66 0xf7c36a8251019a 0xdec2bc80bd127a 0x136c099800f0736) (w 0x1a440938334801f 0x1e2415640bd8e46 0x2dc26d81330d22 0xe6c06680bc820b))))) (q (q (q (q (w 0xcc40ae856b020a 0x1cd4099821b03ae 0x2f626d86d5001e 0x1c8c1ef86b50379) (w 0xc6451083d9031a 0xff41d282ed05b6 0x57449e83710ad6 0x4cc10d81d70662)) (q (w 0x136c36a800f0e6a 0x2f449e837b001a 0xe943158020817b 0x117c043863b067a) (w 0x6ec0c681cf03b6 0x4e429d855f037a 0x1cd40ae821b07fa 0xb6a010c4db001e))) (q (q (w 0xe8c1d2837105da 0xcc42b583fd0042 0x4cc007821b03ae 0xc4c1e982068043) (w 0x1a4407883fd0042 0x185c56b402189b6 0x181420b86bd084e 0x4f41bf8539093a)) (q (w 0x343488021016e 0x57405e80f10212 0x4cc2b581d70662 0x1b5400787350436) (w 0xab2010c97b09b6 0x84005819d0216 0x23fc19f40218266 0x692043c19d063a)))) (q (q (q (w 0xe943c9835304ae 0xff4043800d01ae 0x4cc007821b09b6 0xe12043c0210af2) (w 0xb6c11d8945045e 0xe941b883310f26 0x35c32b88db009a 0x3c4085800d0d22)) (q (w 0xfc2bc86fb010e 0xff4007821b0042 0x432007c4db0266 0xe02010c3d913da) (w 0x264417f404d88de 0x2f62808a74810f 0x1362082c501100d 0x2f40cc87f90cb6))) (q (q (w 0x5e41d3410d8a02 0x5ce1fe82f1024f 0x69600a810d0071 0x1092060c0c10e1d) (w 0x17416e818502d2 0x140438e88630a7e 0x18bc09c853b0f86 0x3845e5871a80bb)) (q (w 0x14ec3e1805d00ea 0x3dc51f84870272 0x1a1436e86690072 0x17600a83fd0036) (w 0x71a03ac3ad0e65 0x16c43bf81c5875a 0x7864c18074838f 0x65c1fe801b038e)))))) (q (q (q (q (w 0x81e1fe801b1212 0xff4103818502e9 0xc9a0bac05d002a 0x5d60ba820787fa) (w 0xc4c1a8846b04a5 0x71c16381e10b5a 0x18e407b83570356 0x6c373868f0ce6)) (q (w 0xeb40ba805d07fa 0xe402e83fd0036 0xff401c8a9480bb 0x36a02ec05d02eb) (w 0xff440240db84b2 0xe5c17c41ab819a 0x4ac51d8080838f 0xe439c8339049a))) (q (q (w 0x21a095c6f50d16 0x42c18e8961033a 0x4aa043c56b02a6 0xfc1fe808706ea) (w 0x34c329802f016e 0xd32095c2fd01a7 0xff404382fb0632 0x2c3a0f0c12b02a6)) (q (w 0x6a41ec889d06a6 0xdc404382fb03c2 0x34c2b581530746 0x1fa20f0c12b07fa) (w 0xbec2b581e10cae 0x4ac0a983fd010e 0xff401683a483c3 0x123c06981e10472)))) (q (q (q (w 0xb61fe812b010e 0x5cc01482f1011d 0x21e08481528053 0x1ce415f80790e21) (w 0x21c08480a30072 0x33401c8762810f 0x23e01c82c105fa 0x64c0a184570509)) (q (w 0x7dc1ee808f0012 0xbe2047c00b010e 0xff44ec80d3802a 0x240058193010e) (w 0x2b1c02e412b811e 0x4ac01c82c08287 0xb02047c08f07fa 0x2a04388412b87fa))) (q (q (w 0x4ac3fe817387fa 0xbec0a941e183ea 0x2c04781e10d9e 0x54c04741e18012) (w 0x2448383a28467 0x8e60f080ad0016 0xeb4329857f0e71 0x1b3c1878287023e)) (q (w 0x9d422784f8823f 0x1c741ee81f5023e 0x14cc31a856b0dea 0x1c442b580270e3a) (w 0xf741ef83130472 0x78411988650406 0x240508907015a 0x28604780870016))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510960528476104438311728362045469),(2,14647012050793696149510),(7,16913195123),(8,14362787926),(9,1121499123834839191),(10,14966702233),(11,124836680609126723541549087),(12,8855473085561743728755),(13,14362820694),(14,67),(15,1040454122355482688),(16,8191345271708220358794),(18,105562713768000),(19,139102583791803),(20,127008022519922),(21,896319142465953906),(22,131955825238128),(23,118209782145162),(24,1585329197751697425),(27,122058274218099),(28,2039994),(29,6825804267362915459119),(31,1581239),(32,999917328803168370),(33,122608432332864),(34,105565599457344),(38,139101979623539),(39,13208337187767973240879),(40,1116995523670302840),(41,1072086299601892661338254336017),(42,1116995523670392952),(43,1116976274834137118),(44,74962256289212361784475745),(45,16175128751),(46,122608030023824),(47,139104395854000),(48,121506505072786),(49,33853797215871243223842873),(50,47688082829932397457944366957449158682),(55,1135043458022252631),(56,139103389196475),(57,118209714733110),(58,1117019158270976087),(59,999914576332726352),(60,118207567519858),(61,1072086299601892661888882589727),(62,999914572507381791),(63,6789090952341408063631),(64,2398346976348290105366),(65,102816619348115),(66,8523238035801189376026),(67,131951798411376),(68,508963937195524113),(69,1139543212044017839),(70,508942495779250218),(71,131951261270128),(72,9150449853955188408377),(75,11142342363015744405542),(77,117659959230487),(78,138553901662310),(80,1099010262487425136),(85,124255217016946),(88,138550948839478),(89,37480722248666069546139682),(90,1040427732398391434),(94,122608097370287),(96,126458199736422),(100,1139531665628430507),(105,1080986520478138480),(106,2398342468351690096671),(109,16711639223),(111,1080981568514556001),(112,16980517072),(113,12483190814),(114,292764215570325529),(115,116010692010099),(118,1085490118025142425),(119,213864340357195),(124,1099002566376079474),(125,216198623455862806),(126,163425615864559321056148537350),(127,508942495980576799),(129,109406373273622),(130,1004405533053411494),(134,136904164466863),(135,837743755846893665),(136,6899870498174692049030),(138,15168037003),(139,31435871731103500308176927),(140,963873132916768832),(141,508960089173123094),(144,139104932692121),(146,56523997470041351178502278),(147,999917328065020018),(148,963872585040011322),(149,136355549798512),(150,106115422724249),(151,463918595341279254),(153,16912957555),(154,106115422871694),(161,1004408832259227801),(163,97863179329587),(164,8523400165387843002538),(165,2398346971951317467174),(166,436899743470370833),(169,131953878524016),(170,23757471843),(171,1080990361923018823),(175,963856092365594652),(176,4169428079252425007121),(177,136349643186206),(182,1116994972370608186),(183,1292595222442278960),(185,8855441519673898098738),(186,14966800536),(187,14429511794),(188,14430134386),(191,1139540461721452699),(192,9150580471538992431218),(193,247725469846462486),(194,15504007282),(195,136355885252723),(196,16711753881),(197,28991684678),(199,102266796130358),(200,132505379938449),(201,842271545871089778),(202,1342104577746755594),(203,16107307089),(207,1080966171660525626),(210,16711934105),(211,139104395690160),(212,1139532765072941213),(213,14429659283),(214,3800277004654618165270),(215,15975704609032015052847),(217,124808731189362),(219,292766964819157017),(223,134705409843314),(224,72544035498902456233623639),(225,100067571810419),(226,86447346525261845037244447),(227,131951596798039),(229,139104933027954),(230,14295916658),(234,1121496924475826326),(235,1135039062660833455),(238,8523413698179507806374),(239,12550791310),(251,14161174642),(252,292764215704543257),(253,139104395665583),(254,34759827313132582266462237),(255,963875881494519872),(256,11289920815357093109778),(258,102816619585650),(259,136354408644723),(260,127003996086386),(261,626470506440477099446680166455),(262,118211057238130),(263,6899883986427813683231),(264,1103499570611110003),(265,1486250004875665418),(267,138552827338838),(268,3800466176178858934289),(269,15436898419),(270,1017935575871864946),(272,107295856132375647535620130),(274,130568453148416927244681254),(275,391858252256043039),(278,118207768879242),(279,9298239982621621100591),(280,1139547610761887858),(291,139104060350578),(295,1080969473349263407),(298,9866182799),(301,1135012671697158205),(302,1139532765878394995),(304,9335137989767670087794),(305,1139528916983570547),(307,100615582834826),(313,999920074092601458),(315,1017931725769457778),(317,6863013045421294633075),(324,1076463127560872050),(325,9150404801458388541468),(327,9298158924430633566362),(328,9335052412577918435442),(329,20106906193156853304402915175497547814),(334,6288161053426657768778425201737759),(335,129757540212911),(339,6936818045460558168178),(341,4464621029226292314160),(342,6899902032168378056819),(344,16912375904),(346,931005871798895162593184219232),(350,134705007009907),(352,136355549724784),(354,842274297670066290),(356,1116998272918429726),(357,1017916332405285031),(358,8892402629995918655633),(361,1441254696840339512),(362,842274297670320242),(363,1139547610761625714),(364,14430126278),(367,124258371461295),(370,3800470679780097130543),(371,58035154348203282918801439),(373,1040449725651321031),(375,1080969470195408960),(377,1139547061005811827),(378,128108541304966),(379,8338874179505261527154),(380,131955757875312),(381,842273747645841542),(382,14429634674),(383,129755929460851),(385,1139547609687883890),(386,999920076105867378),(387,123624471534807940591976482),(388,508942495779250214),(389,6789108968389319221393),(390,1135024764043100257),(391,846779546498056307),(392,102816619348082),(395,181424519471114),(402,139104932765884),(403,136353804664947),(404,842273747041992818),(405,138554908500083),(406,846779546565034098),(407,139102651064474),(408,1425454),(409,136351925117048),(410,138548666589208),(411,8191345217275750178847),(412,118208037216370),(413,8154384215269987958920),(416,8191318250108308570227),(422,8191322759208849825927),(423,1121528814340014225),(424,136351925076083),(425,136901748514951),(429,102816284008587),(430,122059549524083),(431,12416573610),(432,14765711474),(433,594272881453273220781851115656),(434,136905171460210),(435,102266796138550),(436,193521630584924),(438,16980582514),(439,864774697849118784),(441,16912957470),(442,102816619257970),(444,193528878473313),(446,16911917086),(447,2029367048982220718102),(449,10588822942266880737311),(450,292764765326139418),(452,1116998272919207993),(453,124259243548786),(454,138555109851260),(455,26296534919090934823247901),(456,139101979762863),(457,292764214899236889),(458,8486367065100608340015),(461,120960708993171),(463,8781668105313957822602),(464,9335052415876452712479),(478,216198623455862810),(479,102816149790862),(480,1116998270905163831),(482,139104394649649),(483,8486502173637977514081),(484,11807055750379109621815),(496,36271648864101102147436578),(501,463918595878346783),(502,864791192133902366),(503,1139516821147484313),(505,1139543212044009646),(508,139104932544695),(514,12618036865013211652127),(517,136352327991360),(520,9298023807094151676058),(526,8854869536682698727466),(527,842269348726972551),(528,122607291736199),(533,1441218405574606903),(534,4464404832802530803734),(535,4464621029225822470182),(537,1035927976699158551),(540,914292853272993814),(545,136353804664890),(556,783688461931995167),(563,9335137990867450216649),(564,139104932692152),(579,12483190880),(580,126449676247070),(584,139104395796656),(589,120960373178443),(603,8855274904080005603375),(610,131947905556510),(624,224308694499386),(642,14351864145614343323654),(644,1747451634491162658),(645,282280554242613596177798807570),(648,1842027226665943074),(649,3449143),(652,3547439),(653,102264246001680),(657,1139532765609566362),(660,9298023790046486437952),(662,157783073046566),(663,1818670),(670,14315123807345938333762),(675,217711624732730),(677,842273747041968275),(681,3186987),(687,3481903),(689,4169432579003291918374),(690,3186995),(692,3383607),(693,138554572169328),(694,138555109081203),(698,1504324335761489943),(700,14429905043),(710,3547457),(713,3252579),(714,14647165200672710262850),(717,15052993570294320398402),(718,1139547059998621724),(726,43985431420954),(727,3514703),(729,96768768483467),(730,14161469587),(731,3449175),(734,16912375838),(740,4169450602750603173935),(743,12550627462),(745,16175128798),(749,1589895470011703334),(754,1360149213027319825),(760,139104597450972),(764,64078972100324597892792456),(766,211692274780987414),(770,3449191),(771,6936818045460759527558),(773,176477455179807),(780,1044936275129983006),(785,69520318997255801788555286),(789,122060220260487),(793,4169401060403439722521),(800,999917328266371207),(828,8855473083357954695207),(841,1139547610761756872),(853,123616834470152191827386402),(859,157236001693727),(860,1360149214235320362),(862,252231818252902422),(877,4169256925422543880209),(934,3383655),(935,3800281511003024515097),(937,3383583),(938,2629919),(947,2941215),(951,3383599),(953,23689682966),(954,869297544366366874),(956,1004403333963006102),(957,12282380438),(959,3547423),(960,117570471175457090184601610),(961,102816082608270),(963,11142297321521979711530),(964,770141377353998358),(967,1441214007528063023),(968,8781474434036232544391),(971,999917328065044615),(975,1288077325875011610),(980,157233854013465),(981,4169256927621567135761),(983,15052993577441145929753),(984,11806956639300933394492),(985,1139543212849643722),(987,292766964349394966),(990,3514721),(991,4169401060404111015983),(993,3481935),(996,3579082725447916797974),(1003,2398324453952576495638),(1009,18438295717155610424459286),(1012,16980353224),(1013,1116992769656283190),(1014,1117010367546662966),(1015,136353804632118),(1016,3514655),(1017,1116998272918749241),(1021,1139516821147631770),(1031,292766964349526054),(1032,3383631),(1041,13208413754460270542886),(1042,292764765326139414),(1045,216198623187427350),(1046,1035930179346415643),(1048,3481969),(1060,292766964349526058),(1062,13208332681418425950255),(1065,8892402629995381784720),(1070,999917328333758611),(1071,2398346976349900914710),(1074,999920077649698963),(1079,16643711006),(1084,100615582793866),(1085,16711614569),(1086,2040052),(1088,122059885076619),(1091,12953551008),(1097,16712106185),(1100,139103120760986),(1104,252231819058208790),(1105,1441220604597829661),(1111,139104194674893),(1113,2066283061724846440470),(1117,16980582641),(1122,12282175623),(1125,1585335794821365789),(1127,16644243543),(1133,122060220809351),(1135,72544035642981357741228062),(1150,43985162985498),(1151,1974494),(1153,12322934004627232448586),(1155,98416425255046),(1156,136345952116766),(1158,11806425149669825175577),(1163,175934276116540),(1172,16980582613),(1181,4169450602748791193647),(1182,14430126230),(1190,500916249596007452038377671161135122415682),(1194,1949911),(1199,1892574),(1200,122060556165259),(1201,120960373448843),(1205,1071983720075436198),(1206,1139516821147566234),(1212,183626025934918),(1213,1974487),(1217,183625354764368),(1218,1504264404861722711),(1219,1504258906900848657),(1220,1121502422637977753),(1237,1139540462862344349),(1241,16712007863),(1243,16711999641),(1244,1040432681274515591),(1245,136905573720217),(1249,157236001497113),(1260,102816284008602),(1262,9335115473417257050290),(1269,103366643802266),(1277,1139532765609918618),(1280,114912589840528),(1298,508942496047685674),(1307,1035927976296177703),(1311,16912957536),(1313,183626025934922),(1317,8781492448984833540251),(1320,824256600088977543),(1322,8781690634858845749382),(1324,1035945574924869696),(1326,130854300278954),(1331,139104396050608),(1337,999910180568653971),(1340,8191322758107861549202),(1349,13577348635934797389872),(1351,1139516821147680944),(1354,16644751512),(1363,3800421136335905357871),(1367,1818799),(1369,14430027926),(1371,15503081502),(1372,130857521504398),(1374,127557711626392),(1375,6936818041062713122950),(1376,15503966383),(1377,1080963972637270070),(1379,12953264273),(1383,1135033558256771143),(1387,9298276032309361516649),(1392,819740354534367366),(1399,1139540462258323611),(1407,999920077112828061),(1414,118211594469526),(1419,139103052218396),(1430,968375087236694151),(1433,100617059246230),(1434,130857722790027),(1438,13208332681419566800943),(1439,1139516821147631786),(1440,139104396001450),(1443,69518842685763405895426071),(1445,3800277003555106447382),(1447,9150620988537844391975),(1451,508960090381082646),(1456,1441214007528095791),(1466,122601989398551),(1469,122408351372412926619615298),(1471,139100771704989),(1472,16711753912),(1473,837770698042949747),(1477,136903426408632),(1480,106394770402078996147478615),(1481,130853628944519),(1486,16175055023),(1487,106114617417881),(1488,824242854582960266),(1490,139104396042416),(1502,16712081561),(1513,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1408fc4550a05 0x786050808707ba 0xeb439c8189038d 0xddc16d837b0e22) (w 0x78438e80871132 0x34a0e3c08f0ad6 0x21c4ec81c707fa 0x47c1ee40d38142)) (q (w 0x1bd208fc0ad010e 0x8ec0fc81cf0586 0x26c0b9865301f6 0x181c36780150d16) (w 0x6340fa80090016 0x47c04383310502 0x24f208fc0870502 0x71e004800b120e))) (q (q (w 0x27ac08f41e1815a 0x21c13f808703c2 0xe6c00a80de823f 0x276415e871d07ae) (w 0x21c08f808f01a6 0x194c0db86ce81bf 0x1cba0dbc0150ef6 0x194c05d812f12be)) (q (w 0xf6416d83130312 0x276438881b704ba 0xaf40c386f50d16 0x21c2b580d30546) (w 0x29c08f8287011e 0x2ee06f837706f6 0x1342788b810d25 0x4ac0b9823b0ad6)))) (q (q (q (w 0x9d415e86cf07ae 0x7d405680a105f6 0x2c004811f0176 0x23c0a9808f010e) (w 0x136305842a8017 0x12043c2890a05 0x744a64005803a 0x28600e8594811f)) (q (w 0x166a056c01d0a79 0x7428240bb803a 0x37e00e8b7a81a7 0x2f4a08fc01d0f01) (w 0x7407e412b803a 0x1ee00e807a81fb 0x5a097c01d0f5d 0x740324017803a))) (q (q (w 0x18e00e806280cb 0x2029c01d00a5 0x41c1944001803a 0x54e005800c803b) (w 0xc4c345810305b1 0x173c17e83dd016e 0x40e0bc83fd02ee 0x18a00fc03f003d)) (q (w 0xff442e4063881a 0x1061fe804082e7 0x1b3c36480310c49 0x61e0f283be8063) (w 0xc320dbcbbd03ad 0xe3439183fd034a 0x5e41eb41e187fa 0x1cec0f088fe83f3))))) (q (q (q (q (w 0xfc37d8205041e 0x6641af42038dd2 0x1ba410183310467 0x78428142038d22) (w 0xabc3c4801c8473 0xb5411a8159016e 0xcc401f82050406 0xa9c11a424d84ca)) (q (w 0x80a128c205058a 0x936126825104ca 0x6642a5835b0019 0x93410282c5046a) (w 0x80e34882650406 0x1a4411ac0c70431 0x11f411c424d8e2e 0x260c2d880530662))) (q (q (w 0xd5c353872d0d22 0x1b5401f86fb0e2e 0x34c2844053849a 0x8e60c282f681a7) (w 0x2cd2126c35500f9 0xc041f0419b8336 0x160c15c82bb042a 0x94e14387b6842b)) (q (w 0x14041a74259816e 0xa2606d83f884bb 0x1e2093c2dd024d 0x169418b4079819a) (w 0x23c1b44005800a 0x27740fa88a0811f 0x2af411d81fd0252 0x18fc04d844102be)))) (q (q (q (w 0x13bc15e87e907ea 0x191432681cb0c9e 0x3361fe8a950512 0x4a61c880bd1715) (w 0x39c0e180a90935 0x4a4198820f0236 0x9c32488bb05f2 0x33431f809b0072)) (q (w 0x2a540e584c10512 0x21f432783fd061a 0xcd2054c3fd152a 0x2a52054c0a909c6) (w 0x3360ba83fd01b6 0x186c17c834904b9 0x193c0a68b570802 0x26c09d87530b86))) (q (q (w 0xff454a863f019a 0x260c1b280c0829b 0x14ec3e1814d07fe 0x1404066809b0276) (w 0x2a5431f864f0c9a 0x6a054c0a907fa 0x2a41d7801101b6 0xcc2066c3fd152a)) (q (w 0x160c094871d121a 0x1b243a984c11176 0x36c4e187230232 0x21f4342803909b6) (w 0xff454a80cd0e16 0x14041b241198152 0x13c12f887a829b 0x18140a680c1072a)))))) (q (q (q (q (q (w 0x4344e183310a72 0x1a140ba80db0d92 0x1c2c08c80a9152a 0x51a054c3fd019a) (w 0x57459e822b03ea 0x136c01381e08183 0x414387b0819b 0xb0407889b9157e)) (q (w 0x16c04282330ef2 0x1a0c376870b0cce 0x66400887150e1a 0xc9c26d838d16fe) (w 0x16e054801507fa 0x2dc55f81cf04a5 0x1de40a480f11372 0x66400f80850466))) (q (q (w 0x2d200fc0a9002a 0x1543c181090216 0x1fcc169408580a2 0x2d635b87530b06) (w 0x2a400a801f0fde 0x1a1437783fd064e 0xc9c02d8085075a 0x26dc054801507fa)) (q (w 0x1d54169401f8152 0x99c599405b8276 0x95c5c140858152 0x21400840db8152) (w 0x59406d408587fa 0x1e44036878281b7 0x36c0cc82cb1666 0x36e08a80a90a02)))) (q (q (q (w 0x1b8436082350c4d 0x77c12a82ac821b 0x4660cc82df07a2 0x21406d821b021a) (w 0x2a400a821b022a 0x462042c01f09be 0x5436e80db81b6 0x21410d84df0152)) (q (w 0x5ec1854085803e 0x27642088125014a 0x414525806b0596 0x14040cc808b077e) (w 0x4360f581150152 0x5400f821b040e 0x44208cc0850152 0xb2c59983d1083e))) (q (q (w 0x6408a80a905be 0x44610d80a9002a 0xb7c1e883ad00a9 0x86c05480150886) (w 0x21408c81110022 0x1b2202ac3fd003e 0x15437786dd016a 0x541fe81110022)) (q (w 0x464042801f0152 0x22c0db405589be 0x15401c821b0152 0x21600f80a9002a) (w 0x14040058b930019 0x2d601c80548117 0x2d40eb89290251 0x2a400a8055010a))))) (q (q (q (q (w 0x38c02ac01f0436 0x21408680da810b 0x7c10d80a9002a 0x109c05e8618816b) (w 0x118c46f86850d06 0x21416f829f0626 0x541fe8055016a 0x7e00f821b0152)) (q (w 0x1560a8814f0379 0x7c042c1430151 0x2a400a801f173e 0x7e1fe801f019a) (w 0x1b243f9838f0cd1 0x2f607680a8816b 0x91c28081eb0599 0x36e1fa84f6819b))) (q (q (w 0x7c1fe818503b9 0x3b6054801502d2 0x540f285b30019 0x86431c410d8152) (w 0x24241d681118e66 0x1eac13588fc8233 0x1c6c317871d05c6 0x46437786dd0d0a)) (q (w 0x2dc065810d032e 0x5459988c5017a 0x3b41fe801b0152 0x47409180e8817b) (w 0x98403683db0046 0x69c0cd8a011572 0x11ac070849114ce 0x5428081e703f6)))) (q (q (q (w 0x7c02e83f50152 0x176063818e8047 0xff400d801f0232 0x6c48480bd01da) (w 0x17436d40e987fa 0x1a143f9862f0e3a 0x7c01180e90dde 0x8e05e83fd0036)) (q (w 0x5400f846b0199 0x71400d40cd8152 0x24242e6877f07fa 0xf6a074c3fd0036) (w 0x7dc227844d0156 0x28c03f40ab803e 0x7dc05483db013e 0x10e41b483df003e))) (q (q (w 0x3a41fe801b00ba 0x29740e48909003e 0xda41ef84fd0156 0xff400d850101d2) (w 0x16cc00680cd0116 0x54011842103ca 0x1fe05e82a90152 0x1fc36e80b50d09)) (q (w 0xff400d801f0086 0x112c07c4043817a 0x10e203fc01f09e2 0xff400d890900ba) (w 0x7dc1ed80cd0116 0x7942d9800d0202 0x540118421003e 0x10c05e83f50152))))))) (q (q (q (q (q (q (w 0xb8c40883468117 0x22c15a871b0c02 0xc4c03f80db0966 0x404057813107b6) (w 0x7dc02183f5027e 0x79421085b3001a 0x2a400a8023019a 0x2f407683fd0036)) (q (w 0xeb41994023803e 0x8c0f083fd0036 0x8e01c8023147e 0x294400680cb0621) (w 0x5400f820506b6 0x1440c340438152 0x1ac034819280a3 0x42034c01f030e))) (q (q (w 0xff4021806b875a 0x10c1fe87ec80ff 0x1fc088408b8046 0x27e1fe80430022) (w 0x9f401282870099 0x27c034818700a2 0x2a400a801f0332 0x4404580c701da)) (q (w 0x961fe80230086 0x8c012807f0d1d 0x1fcc5ba805a804b 0x9437786850d92) (w 0x8c02180a9002a 0x8c0d280a88047 0x961c186b68047 0x2a2021c0850045)))) (q (q (q (w 0x52026c023158e 0x10c01180a9173e 0x258c03080ea8087 0x1b406e81150366) (w 0x292c0b3817d13b2 0x4b40f18255020a 0x14040cc813514ba 0x8c1fe803f003e)) (q (w 0x10c02680a9002a 0x7e1d980ba802b 0x23fa011c015155d 0x8542464043802a) (w 0x545ce404d86aa 0xd2c1f2840080a3 0x924288812e80b7 0x7c45d2406180b6))) (q (q (w 0x1b6011833080d3 0x1dca000c3ad0001 0x44c07a8369023e 0x1f241db812a80ff) (w 0xc541db801e810b 0x1fc042811f0b5a 0xa6414a86ab0a12 0x140a00fc42b0576)) (q (w 0x21623d807f802a 0x8740e682090471 0x174a045c015030a 0x76403d409f802a) (w 0x2a600a8ac08147 0x6a055c0c30275 0x25c35040af85fa 0x2abc1f94097829e))))) (q (q (q (q (w 0x2d600a80850436 0xf6205dc02307e5 0x5407880f70b3a 0x158c0ac827a817b) (w 0xcc400480cf03b2 0x191c2148019078e 0x1b8c37083550776 0x24400f4009802a)) (q (w 0x198400080090d82 0xd442718355006e 0x2d437186970dbe 0x121c26f8015010a) (w 0x66029863a8013 0x2ca004c0090265 0xacc545848d0362 0x11200fc4290496))) (q (q (w 0xf2403940098012 0x5406b83c6808b 0x119c08d86e280a7 0x27ec05b83130dba) (w 0x3c40bc82fd041a 0x6a059c0150dd2 0x1b7405980b5875a 0xa42059c0090dce)) (q (w 0x30e00a88990922 0x9ac0788849039e 0x32e028833104e2 0x3362f881bf07e5) (w 0x36e00a810f078d 0x32c06ec7410e46 0x163448b82368197 0x240c46785b1019e)))) (q (q (q (w 0x6c00681710e42 0x3fc0fc82730662 0x1ce4189831d07ea 0x3c439980bd0ce6) (w 0x2f600a826b01ee 0x8c19880ff0e39 0x14ba05ec0bd01b6 0x32c05e873b01fe)) (q (w 0x540598009010a 0x2dc06380ae817b 0x197c065c85f015f 0x79c06640cf8516) (w 0x541fa85230186 0x2c412280ca8187 0x1f0c48140cb8e82 0xb8c1ce85b90e42))) (q (q (w 0x1ccc39c86d3018e 0x10b436440e98626 0x6c07483ad00ba 0x30c1ec81f906d6) (w 0x33c06583f50a46 0x3dc137826b017a 0x2404280f10166 0x1ef404740b3802a)) (q (w 0x162c1d983b71062 0x23e1aa842b0b12 0x7ac0d3820b0551 0x1f8c04040bd88fa) (w 0x3841a483a08187 0x1b72065c01508ce 0x5e437383a300a6 0x541264053802a)))))) (q (q (q (q (q (w 0xebc4628646819f 0x1b9c36e8015078e 0x32a029c0530036 0x3341ea40cb82f2) (w 0x17c16687e91402 0x11ac12384750922 0x9a415c405f802a 0x73c02f40cd81aa)) (q (w 0x4e43a98583019a 0x14c00480510662 0x33604280090166 0x356016802308b1) (w 0x8c19880ff0581 0x214066805301aa 0x2404280dd0012 0x1fcc032867280a7))) (q (q (w 0xcdc06183df07ea 0x4e4065801b018e 0x1a9439580090166 0x1b4c37380850e66) (w 0x1b22032c01500a6 0x11400d83c9075a 0x11600487530b06 0x4e2020c04101c1)) (q (w 0x14c0598065008a 0x19602e801a808b 0x33605b80cb85fa 0x35639c80cf0e41) (w 0x30c36e80cf0dc5 0x35412282fd016e 0xd8206ec07302f2 0x1c82074c36907be)))) (q (q (q (w 0x1ccc39c82e312f2 0x14ec3e18045010a 0x30a075c0b3026e 0xeb436e86c90fe6) (w 0x37400d805d01d6 0x11400480530166 0x91405780c2808b 0x11437487410daa)) (q (w 0x11600480b300a6 0xd1c19080490009 0x36c51f40059306 0x11427180850dce) (w 0x31400240498012 0x11426e8048800b 0x34403c800c8093 0x83418e86dd02da))) (q (q (w 0x110c078800905fa 0x24c0bb800c80a7 0xa5c14d83390a16 0x138c04088b304b6) (w 0x1b0434b86df008a 0x12400480530122 0x14e05b82fc8093 0x137422180090092)) (q (w 0x255400d4045808a 0x1bbc37c8475075a 0x5e40674049808a 0x6c02286f50012) (w 0x1bbc37c8049075a 0x15403d4009808a 0x15d409d40458a32 0x170c40885cd0efe))))) (q (q (q (q (w 0xb840504049802a 0xc5c3e185a5068a 0x17609d811b0a76 0x214a03cc0390011) (w 0xbaa040c46b115e 0xd741d183a506e2 0x5405b80c70036 0xd5c034851a8123)) (q (w 0x82034c133033e 0xf8c18980ad01de 0x10041a183df07ce 0x1f0c2e183b700d2) (w 0x198409d853b0ea6 0x137c36f86e7006e 0x8600a84870122 0x9b41154069815e))) (q (q (w 0x1c1cf4091837a 0x5644b58a5505b6 0x61404582770122 0x1e198803f08f6) (w 0x110c01f818504ed 0x14ec289855f000e 0x84054813b0a72 0xd9c003c03900d2)) (q (w 0x1cc3f74021807e 0xfc003802100d3 0x9b429640078072 0x26aa010c37f027a) (w 0xe4037408b87ea 0x2462e180e880df 0x4ec0d687530e5e 0x6c0d680748127)))) (q (q (q (w 0x2bc13780390126 0x1c6a049c4df04e2 0x9c40578093035a 0x2ba049c4df04de) (w 0x3a433c40a189be 0x1d4c2e184df0042 0xeb45a740a9826e 0xcc4054801b0042)) (q (w 0x28dc01040a98072 0xfc04980a10152 0x1a400380230662 0x1a601f84df0072) (w 0x32a049c015173a 0x272050c0b7007e 0x6b4225882d0116 0xfc0398277041a))) (q (q (w 0x2a60788331000e 0x2b604e81ad0161 0x73c41682e50cbd 0xfcc02f808b0806) (w 0x2a400d80ad08d6 0x2841988007007e 0x137c07b826f04e2 0x19426f80528143)) (q (w 0x82032c4df007e 0x17a04ec09d02ba 0x1cc04e804103e6 0xcc426f8007007e) (w 0x7bc02f409d80d2 0x137c04e801b00de 0x1a404980a100ca 0x28dc066802080bf)))))))) (q (q (q (q (q (q (q (w 0x19a407b80510662 0x1b2451f846b0116 0x1a426f8007007e 0xf42fc402180be) (w 0xdc425b82db028a 0xd74067856306f6 0x10a436e8037033e 0x57401c86e70dc6)) (q (w 0x1c37080230662 0x191c063801b016e 0x8401f86c10172 0x49c2174037802a) (w 0x31c00d8037033e 0xe437386dd016e 0x8c198815d0dc6 0x84370803f0d82))) (q (q (w 0x17201bc015000e 0x46c1c383230096 0xdc0cf8b570bfa 0x57437186dd0dbe) (w 0xfc36080230662 0x8e00380210dc2 0xfcc0f48ac70101 0xbf423a821b0266)) (q (w 0x31c05c801b0c8e 0xfc3608007016e 0x4ca00dc0210046 0x8a01bc21b0176) (w 0xc100403d80a2 0x154c2b2822b032a 0x90429c85090a26 0x1af409d85fd0342)))) (q (q (q (w 0xf4198815d1056 0x1a5c36f801b006e 0xfc36080070dc2 0x8c01080390dce) (w 0x9da003c0e30007 0x6e05a80e90bb6 0x6a010c0390d1d 0x2adc344803f0852)) (q (w 0x57401080030d16 0x1a140018ab70d12 0x5740dd401b8006 0x19bc30e866d03b6) (w 0x2abc00d83308043 0x5447f8015000e 0x6e00a83d8800f 0x1e5a011c01507b9))) (q (q (w 0x5444c4037802a 0x12e00a88da807b 0x2192028c01512c1 0x5453c405d802a) (w 0x19600a888080bf 0xc12034c01514e5 0x541e3406f802a 0x16600a80588103)) (q (w 0x1902045c0150c55 0x5457f4093802a 0x28600a828e813b 0xd32054c015066d) (w 0x541a040ad802a 0x1de00a8076815f 0x6a203ec01500f9 0x5404340b1802a))))) (q (q (q (q (w 0x5600a81f8810f 0x702059c1b507e5 0x2f419840b5836a 0xfc003867a8177) (w 0xa3458b40038006 0xeb4341808f06c2 0x1a1c33e868b01c6 0x19fc344868f0d0a)) (q (w 0x1e27180030012 0x23e001800901c5 0x1a1405d804100d5 0x19fc10f8007011e) (w 0x1ae00180090d1e 0x25542018b3d0021 0x160c3a6806b0166 0x11d433f821f0792))) (q (q (w 0x243478689000e 0xc00483730006 0x1040c880e0800f 0x2c32020c46b048e) (w 0x8a442682dd016e 0x1ae0ae85690e9a 0x10a43c7858d0449 0xc03c867c811f)) (q (w 0x1e01c80068167 0x1a031c3a900c5 0xb745594007810a 0x1ef41bc82308177) (w 0x2d8449d858b08c6 0xf7c23185c8817b 0x2f4143830305ae 0x2f633f86850d16)))) (q (q (q (w 0x1c00180790cf5 0x2ce26f80b28187 0x166347810f00b1 0x3162c587bd01d1) (w 0x2adc02c80bd06f9 0x30c03c867d0d0a 0x166001806d0166 0x16203cc1af0315)) (q (w 0x38c0874059813e 0x19ec34786850102 0x1640018009000e 0x1e02d812e8007) (w 0x1cd2001c0390005 0x99400140098032 0xe60ce80028033 0xa02cc10b0005))) (q (q (w 0x41c001405b8212 0x2ce1508002813f 0xa05ec2810005 0x9fc00140c38506) (w 0x33615280028197 0xa068c2850005 0xa8c00140db840a 0x38613a800281bb)) (q (w 0xa071c2790005 0x642a3405180a2 0x3b600c84e081d7 0xa038c0710005) (w 0x25b4001405d80ba 0x3de547800281df 0xa032c0650005 0xb5400140f99312)))))) (q (q (q (q (q (w 0x1a6034800281ff 0xa080cb3f0005 0x6407e406f80de 0x416188800281fb) (w 0xa041c0830005 0xca4001409d813a 0x4261878002820f 0xa085c7750005)) (q (w 0x4c001410d865a 0x43e15680028027 0xa00cc0190a15 0xac0014111841e) (w 0x44e3fd80028057 0xa08ac3750005 0x98c0014027804e 0x46e1f780028233))) (q (q (w 0xa08ec2fb0005 0x74001411f86a6 0x48e0b98002803b 0xa058c0b10005) (w 0x80c0014087810e 0x40e0818002824b 0x322001c2510005 0x2c606680b107ea)) (q (w 0x3261d683eb0e65 0xeb434784050e65 0x1c8a066c0110fde 0x16400640098012) (w 0x2ac069412780b6 0x1bd421587388157 0xa7436440d38d9e 0x7dc0c0806e8253)))) (q (q (q (w 0x70c07381c680df 0x18ea089c113004e 0x15ac36a873502c2 0x4ae007821709b6) (w 0x28400d808b0675 0x340858035015e 0x7b422a80390386 0x1fc03681130256)) (q (w 0xd40918a94806b 0x1b422a812b158e 0xc3201ac07f0226 0x2b1c4aa82b109b6) (w 0x8c19584d48143 0x97c09580a108aa 0xd601a811300da 0x2b1c2b683b10669))) (q (q (w 0x344052893d0022 0x222050c0ef021e 0x18ec56b8acf03b6 0x4405084db0ad6) (w 0x34407380a5127a 0xd4077806d021e 0x17415e887c8113 0x43c06880e700bb)) (q (w 0xd601a80890212 0x22605780930019 0x144c2db80cd0251 0x1adc36140a18022) (w 0x2842c3853916c2 0x1072050c01110de 0x2241c4840b0f7e 0xf7c3f480a10246))))) (q (q (q (q (w 0x1154011801b06d6 0x634143803900fe 0x2894205402380da 0x1b0c52c82268143) (w 0x296008886f0222 0x29409180890141 0x115424f801b0fd2 0x38401c807f0046)) (q (w 0x6e036818d050e 0x34c2c1876f0379 0x1b4143801b0cf2 0x113c179401b831a) (w 0x6c06581c300d2 0xb9c33f401b806a 0x45a011c01114b2 0x1cd437d8ad7048a))) (q (q (w 0x136c2b586d50d22 0x1a6007856d042e 0x6e00d803500da 0x4430280bb1045) (w 0x6f405b80c70aba 0x1be4361815d0bfa 0x226036867f0de6 0x91406180e701a9)) (q (w 0x160c5b0878f050e 0x7a050c6b90ede 0x1ec04688490bee 0x1a5436586cd0da6) (w 0x7e0ec84e30142 0x1a3c1f6815d0525 0x76400f86890cf6 0x6c03680350112)))) (q (q (q (w 0xa1c2c180d2803f 0x19e40de80bd0ede 0x6c0368035003e 0xb741aa842e803f) (w 0x4405b8ab30dde 0x1b0c0ae81170d7a 0x342044c42900da 0x19fc37780cf01ce)) (q (w 0x1c6a050c01b006a 0x11c07e87250002 0xe140ae815b017e 0x9143c78309104a) (w 0x1b40ec815109c6 0x203c14381088003 0x1b40ec8001169e 0x6050801f0036))) (q (q (w 0x17dc2468ac30d91 0x1b34369807b0852 0x7c0a880010d96 0x603680a103b2) (w 0x1a3c1f6815d011d 0x28400086890cf6 0x43a000c06d006a 0x600d80010016)) (q (w 0x1a2005c2870179 0x601a806d0002 0x44197818905b5 0xf405c80c70c92) (w 0x8ec234401b8d86 0x57400d86bd003f 0x1b433f86f30d86 0x6e01e8001006a))))))) (q (q (q (q (q (q (w 0x1dbc2c1801f0f1d 0x1b40ec803d0f0e 0x3cc07a80aa80d3 0x21241de823d0532) (w 0x1584046866d0fe2 0x1a7c39286b90162 0x764000818d00d2 0x203a034c06d0036)) (q (w 0x1b40ec806d0016 0x23411180fa811f 0x6ac08740a183b2 0x13451b40a58022) (w 0x31c3a987b70346 0x17dc05080a50d6e 0x1c9407280450ca2 0x1a4047814f02ba))) (q (q (w 0x6c0ec80010992 0x7c046404580da 0x6c01e8001031a 0x2c424401f80da) (w 0xd1a005c06d03b2 0x169c16e83450426 0x2dc02380171566 0x1e3c41283850b06)) (q (w 0x11a411d804783b2 0x13634a806d0022 0x2c02689850d91 0x1b3400f807b0b62) (w 0x402286950d96 0x1b400d81d9007a 0x57400f808e8017 0x6c00586890cf6)))) (q (q (q (w 0x484329400b80da 0x1b3c34580010726 0xf401a86f50cf2 0x2d2a000c00b00da) (w 0x8bc3488735018e 0x3c10b84db0daa 0x10c01a806d0002 0x89c24f837e8003)) (q (w 0x1b54567815d018e 0x6e060839c8017 0x85c39a800b0d21 0x3c403684db001e) (w 0x38c0bf400b8002 0x11d45a0846b0f66 0x46a01ac21b003f 0x70c080403d828a))) (q (q (w 0x12c2248aee808b 0x1fc06e80270212 0xdc1e0404d824e 0x1a60e18110806f) (w 0x16c036872f0de6 0x4005801f009a 0x127459e408f8436 0x1b4047815d06fe)) (q (w 0x1e7c29c8605018e 0xd8a050c00101e2 0x194c01980930116 0x73c37a800d0726) (w 0x117a019c06d049e 0x4241e9889309e2 0x1c4494804b05b6 0xb7401b404b8436))))) (q (q (q (q (w 0x12c37c88230112 0x19c01981d9001a 0x5740dd81bd031a 0x14ec302855f011e) (w 0x28400881390a72 0x164026801f00e2 0x86c036809f00b6 0xce005800101e2)) (q (w 0xde005804d0001 0x42025c9850d09 0x1c416d804b0126 0xa1c2d783250c7e) (w 0x203c2b082c90486 0x7640ae81bb0612 0x2612025c06d0cfe 0x12c345404d8b5e))) (q (q (w 0x16c02c801f001a 0x86c0198689006e 0x11200fc00b0002 0xeec369403380b6) (w 0xf412f86450d92 0x17940e7862501ee 0x157c019818d0372 0x1b407881390a76)) (q (w 0x1b403486ce8067 0x1b3c02d80330d86 0x2c00f867b006a 0x25c34c40018002) (w 0x214000400b82a2 0x20941e282b68003 0xc7401c82fe803f 0xf7c04e865e8067)))) (q (q (q (w 0x290c1b483e90626 0x14201ac5cd0b62 0x2b41b4800d07be 0x46403e83710092) (w 0xfc37a86ef05de 0x26ca01bc0010af2 0x24a455980ad05ea 0xb408c81110026)) (q (w 0x4042803700da 0x24c2054013801e 0x204067837105b6 0xde01f86f90dde) (w 0xc24046814f008d 0x6bc59685b10476 0x15e400680d702d6 0x2f201ec06d03b2))) (q (q (w 0x14402c803309ea 0xf401b40338072 0x400980330232 0x3c000802d010a) (w 0x8444dd8648801f 0x1bb406783af0b6a 0x4e01f86f50dde 0x47c08e811100d9)) (q (w 0x4c08f81530002 0x4e000800f0066 0x1c5c03d85b11309 0x1cec37d822f0e46) (w 0x4c39a86a70e5a 0x401f806d09b6 0x1bba009c00f010a 0x2a52016c6f903fe)))))) (q (q (q (q (q (w 0xcc088811d118a 0xb0401f802d00da 0xb6009800f0002 0x4c01684db0719) (w 0x2ec03c400f801e 0x7642bc800d01ae 0x32a009c03f0cfe 0x16c04180a700ba)) (q (w 0xcc08f800d023a 0xcc00986831212 0x1314345806d0002 0x1a1400785bd001e) (w 0xb8c0024001801e 0x60218000800b 0x1c0e88061060d 0x4e2c185c3001f))) (q (q (w 0x221a002c0950009 0x115c061402d8166 0x6e171801a8067 0xca01bc00106d9) (w 0x364483838b00de 0x5e410682fd00ca 0x5da019c0370002 0xbf2019c0330002)) (q (w 0xce019800115c2 0x55403580170d11 0x1cc07580ed0b26 0x2c000806d02f2) (w 0x7643c785830ede 0x40c01980290816 0xdc1c484e30002 0x2e01b8a9500da)))) (q (q (q (w 0x1bba00bc0010081 0x160c00f402986de 0x1a1200fc13b0ea6 0x7c019c63f075e) (w 0x5c008809b0052 0x2e01b83890016 0x19fc361874f0de5 0x76441240178c92)) (q (w 0xa60b18684803f 0xe140c680f1020d 0x7640008029011a 0x964001402980da) (w 0xa411d8057020a 0xa6000806d03b2 0x102c014810305f1 0x2dc08240298002))) (q (q (w 0xa201cc0010276 0x2e01b800b0086 0x2d1c51b80350da9 0x7c3c7858d0612) (w 0x7c0748684803f 0x5c3c7858b0f7a 0x40c03680850016 0x27c00a401f8002)) (q (w 0x192431983df0a52 0x40c33f86ef0d86 0x24451b40158002 0x1b409d882b0ea6) (w 0x76400080530002 0xa6000810300da 0xf631f82430cf5 0x2c00f80150052))))) (q (q (q (q (w 0x14440034015810a 0x188c2fe85c30342 0x8fc05c815d0ea6 0x1bec37980170f52) (w 0x1bc437786c30c92 0x1cd2003c67f0d32 0x5743288725001e 0x160c41286bd146e)) (q (w 0x5e09d87530b86 0x1b24322800f0da9 0x170c02a80170d96 0x14ec3a9855f0b06) (w 0x4a007c8250276 0x5e3eb82290ad2 0x1b200ac0430029 0x57400b400f801e))) (q (q (w 0x1a1433d86890d22 0x3c33b86870c7e 0x6c328400f80da 0x16dc289806d0486) (w 0xebc32240178c0a 0x14e400b801f8d92 0x26c007803d0276 0x1b400380150022)) (q (w 0x2c32003c0850016 0x5e4017800d0056 0xebc3768579022a 0x1c37786490002) (w 0x18f43358012801b 0xa1c086809f0cd2 0x160c45182b70576 0x14ec2af80550ea6)))) (q (q (q (w 0x3e03680010072 0xabc0de818d0039 0x407f800302b2 0x8ec007401380da) (w 0xe429d855f0026 0x1e3a007c001024a 0x4e000806d018a 0x1a1400980430d15)) (q (w 0x1a1431f83af0d06 0x740c6814a8027 0xa1c34582af03b2 0x3fc001804302b2) (w 0x3400780130476 0x2c003806d0002 0x834228838a8007 0xbf40bb805f15c2))) (q (q (w 0x40bc8003007e 0x6c38d400780fe 0x144c2db8605075e 0x4403689c30a72) (w 0x2a2005c003007e 0x19443278b5707be 0xfc008800b0ca6 0x10c019801f0006)) (q (w 0xfc003809b0022 0x8b2001c0850006 0xc0bc82fd00ca 0x76441540078002) (w 0x1a143778a370e3a 0x1adc3b3884c8017 0x3634581570e5e 0x20ac0aa823d0441))))))))) (q (q (q (q (q (w 0x764553400f804a 0xdac0674013898a 0xd540b740158046 0x8ec26c84270276) (w 0x1b400a81d9104a 0x1342f04017810a 0x136406f803a8037 0x13c0aa84270baa)) (q (w 0x1a241d5801b167a 0x5c343867f0d22 0x4403680010016 0x5e0428037000e) (w 0x10cc33f80130d09 0x2140368017018e 0x3a009c0070022 0x19e4393800d018e))) (q (q (w 0x434586f50d42 0x44009800d80da 0xd2007c085000e 0x1b2436a86cf0146) (w 0x19ec34a86cb0d86 0x3e01b806d001e 0x75408a80871741 0x4e000800301b6)) (q (w 0x3e0098043001d 0x20941228b4f1055 0x31c005801503b2 0x34437801100da) (w 0x3c04280070022 0x2b0c15580108017 0x1b4c36786cd03b2 0x2c36186c900e6)))) (q (q (q (w 0x3c042800100da 0x13c03186bc8017 0x1f41a5807502ba 0x16dc30280cd06d6) (w 0x31c036813b0a72 0x2c4bd84810022 0x1af2006c085001e 0x31c00687f3146e)) (q (w 0x2c4bd801100da 0x444378085001e 0x36007800b12f6 0x1dfc40880050271) (w 0x1fba002c5cd0b86 0x2c007897b001a 0x45404388788017 0x2e00180010016))) (q (q (w 0x9040e980990031 0x1c013400d8306 0x6c20c400f8016 0x1a2c244815d0852) (w 0x19ec34286890d1e 0x2c01f808500da 0x2c56380028027 0x170c4658020802b)) (q (w 0x5e29d87530abe 0x187c34481610d15 0xc200bc0170d6e 0x197c10c83e9000a) (w 0x19ec34a86250d9a 0x65c00880b5002e 0x3e402180070012 0x3c005803f0006))))) (q (q (q (w 0x160368015010a 0x32404f836b00ed 0x5405a8197002e 0x214005803f00da) (w 0x3c00480130fde 0x540038011000a 0x1e042800b007e 0x1adc30f89870d11)) (q (w 0x17342e1877f1022 0xc0a0802c8013 0x245c840038016 0x20ac00680248013) (w 0x1c8451b80c707d6 0x1c6434e862f0e36 0x3c00080090d0a 0x25ec008806d002a))) (w 0xc01f8005010a 0x1b22000c00b000e 0x25ec00880010fd6 0x2c003803f000a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h16 h31 h39 h44 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1260,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3858⟩,⟨Z388,(R (R Z1497 u95 95) u125 125),Z2859,(R Z3967 u79 79)⟩,⟨(R u109 Z651 109),(R u44 (R u34 Z1813 34) 44),(R u127 Z3260 127),Z4091⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2114 u97 97),Z3613,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1344,Z2643,Z3898⟩,⟨(R u65 Z440 65),Z1529,Z2932,Z4009⟩,⟨Z702,(R u34 Z1906 34),Z3355,(R Z4139 u112 112)⟩,⟨(R u18 Z1077 18),(R Z2218 u108 108),Z3651,(R u18 Z1077 18)⟩⟩,⟨⟨Z194,Z1398,(R u84 Z2693 84),Z3920⟩,⟨Z525,Z1649,Z3003,Z4034⟩,⟨Z815,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3488,Z4167⟩,⟨Z1167,(R u109 Z2303 109),Z3756,Z1167⟩⟩,⟨⟨Z275,Z1439,(R (R u117 Z2752 117) u125 125),Z3945⟩,⟨Z594,(R u39 Z1752 39),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4059⟩,⟨(R Z938 u20 20),Z2056,Z3542,(R Z938 u20 20)⟩,⟨Z1202,Z2341,Z3791,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1282 u81 81) u90 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864⟩,⟨Z401,Z1501,(R Z2882 u55 55),(R Z3975 u79 79)⟩,⟨(R u109 Z663 109),(R u98 Z1828 98),Z3321,Z4101⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u44 (R u34 Z2132 34) 44),Z3617,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u31 31) u59 59),Z2652,Z3903⟩,⟨(R u65 Z449 65),(R (R Z1547 u86 86) u90 90),Z2958,Z4017⟩,⟨Z714,(R u34 Z1918 34),Z3399,Z4147⟩,⟨(R u18 Z1087 18),(R u44 Z2224 44),Z3680,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1406,(R u117 Z2730 117),Z3925⟩,⟨Z534,(R (R Z1657 u95 95) u128 128),Z3071,(R Z4041 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),Z2011,Z3495,(R (R Z826 u79 79) u112 112)⟩,⟨(R Z1179 u95 95),(R u109 Z2309 109),Z3762,(R Z1179 u95 95)⟩⟩,⟨⟨Z329,(R u61 Z1456 61),(R Z2778 u53 53),(R Z3952 u112 112)⟩,⟨(R Z614 u108 108),Z1770,(R u61 Z3186 61),Z4064⟩,⟨(R u84 Z950 84),(R (R Z2062 u103 103) u112 112),Z3572,(R u84 Z950 84)⟩,⟨Z1217,Z2345,Z3813,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),Z3871⟩,⟨Z405,Z1508,(R Z2906 u128 128),(R Z3980 u79 79)⟩,⟨Z680,(R Z1850 u108 108),Z3328,Z4120⟩,⟨Z1037,(R u98 Z2161 98),Z3632,Z1037⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R Z1388 u95 95),Z2678,Z3910⟩,⟨Z498,Z1606,(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨Z720,(R u98 Z1936 98),Z3452,Z4155⟩,⟨(R u18 Z1094 18),(R u44 Z2233 44),Z3688,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u84 Z1425 84),(R u117 Z2738 117),Z3934⟩,⟨Z547,(R u34 (R u1 Z1669 1) 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2016 39),Z3506,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1184,(R u109 Z2317 109),Z3769,Z1184⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u61 Z1467 61),Z2793,Z3958⟩,⟨Z618,Z1792,Z3221,Z4071⟩,⟨Z960,(R u109 Z2091 109),Z3578,Z960⟩,⟨(R u84 Z1227 84),(R u109 Z2363 109),Z3829,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R u1 Z426 1),Z1514,Z2912,Z3987⟩,⟨(R Z695 u16 16),(R u117 (R u109 Z1886 109) 117),Z3339,(R Z4133 u112 112)⟩,⟨(R u117 Z1064 117),(R u44 Z2174 44),Z3639,(R u117 Z1064 117)⟩⟩,⟨⟨Z176,(R (R Z1393 u95 95) u123 123),(R u84 Z2682 84),Z3916⟩,⟨Z518,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2990,Z4030⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z1948 98),Z3463,Z4163⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u44 Z2241 44),Z3721,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1429 84),(R (R u117 Z2747 117) u125 125),Z3939⟩,⟨(R Z559 u79 79),(R u98 Z1739 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4051⟩,⟨Z917,(R u39 Z2021 39),Z3536,Z917⟩,⟨Z1191,(R (R u109 Z2326 109) u125 125),Z3784,Z1191⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1481,(R u127 Z2841 127),(R Z3963 u79 79)⟩,⟨Z630,Z1799,(R (R Z3225 u125 125) u128 128),Z4077⟩,⟨(R u84 (R u82 Z997 82) 84),(R u109 Z2102 109),Z3585,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1239,Z2375,Z3847,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1273,Z2488,Z3860⟩,⟨Z394,(R Z1498 u125 125),Z2875,(R Z3970 u79 79)⟩,⟨Z652,(R u44 (R u34 Z1814 34) 44),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4095⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2117,Z3614,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1349,(R Z2645 u123 123),Z3900⟩,⟨(R u65 Z443 65),Z1530,Z2946,Z4011⟩,⟨Z703,(R u34 Z1910 34),Z3359,(R Z4140 u112 112)⟩,⟨(R u18 Z1081 18),(R (R Z2219 u108 108) u123 123),Z3661,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z199 1),Z1400,(R Z2694 u114 114),Z3922⟩,⟨Z529,(R (R Z1654 u95 95) u128 128),(R (R Z3015 u90 90) u114 114),Z4035⟩,⟨Z817,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3489,Z817⟩,⟨(R Z1176 u95 95),(R u109 Z2304 109),Z3758,(R Z1176 u95 95)⟩⟩,⟨⟨Z288,(R u84 Z1440 84),Z2753,Z3946⟩,⟨Z596,(R u39 Z1763 39),Z3177,Z4061⟩,⟨(R Z940 u20 20),(R (R Z2058 u103 103) u112 112),Z3543,(R Z940 u20 20)⟩,⟨(R u84 Z1213 84),Z2342,Z3792,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1283 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z402,Z1502,(R (R Z2883 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨(R u109 Z664 109),(R u98 Z1829 98),Z3324,(R Z4115 u112 112)⟩,⟨(R u84 Z1021 84),(R u98 Z2148 98),Z3618,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1367 u31 31) u59 59),Z2664,Z3904⟩,⟨(R u65 Z450 65),(R (R Z1548 u86 86) u90 90),(R (R Z2959 u123 123) u125 125),Z4018⟩,⟨Z716,(R u34 Z1922 34),Z3403,Z4149⟩,⟨(R u18 Z1088 18),(R u44 Z2228 44),Z3683,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1407,(R u117 Z2732 117),Z3926⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),(R u44 Z3085 44),Z4042⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z2013 39),Z3496,(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1180 u95 95),(R u109 Z2311 109),Z3763,(R Z1180 u95 95)⟩⟩,⟨⟨Z332,(R u61 Z1457 61),(R u117 Z2781 117),Z3953⟩,⟨(R Z615 u108 108),Z1780,(R u61 Z3187 61),Z4065⟩,⟨(R u84 Z951 84),Z2064,Z3574,(R u84 Z951 84)⟩,⟨Z1218,(R Z2354 u45 45),Z3816,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1293 18),Z2594,Z3872⟩,⟨Z406,Z1510,(R Z2907 u128 128),Z3981⟩,⟨Z681,Z1852,Z3333,Z4121⟩,⟨(R Z1046 u53 53),(R u98 Z2163 98),Z3633,(R Z1046 u53 53)⟩⟩,⟨⟨Z172,(R (R Z1389 u95 95) u123 123),Z2679,Z3912⟩,⟨(R (R Z509 u66 66) u90 90),Z1617,Z2965,(R Z4025 u112 112)⟩,⟨Z721,(R u98 Z1937 98),Z3458,Z4156⟩,⟨Z1100,(R u44 Z2235 44),Z3703,Z1100⟩⟩,⟨⟨(R u65 Z232 65),Z1426,(R u117 Z2739 117),Z3936⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R (R Z3119 u123 123) u128 128),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2018 39),Z3517,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1185,(R u109 Z2320 109),Z3771,Z1185⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1468 u31 31),(R (R Z2805 u86 86) u114 114),Z3959⟩,⟨Z619,(R (R Z1794 u97 97) u103 103),Z3222,Z4073⟩,⟨Z961,Z2093,Z3579,Z961⟩,⟨Z1228,(R u109 Z2364 109),Z3830,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1306 18),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨Z429,Z1515,(R u61 Z2917 61),Z3995⟩,⟨Z698,(R u117 Z1888 117),Z3341,(R Z4135 u112 112)⟩,⟨(R u117 Z1065 117),(R u44 Z2179 44),Z3641,(R u117 Z1065 117)⟩⟩,⟨⟨(R u84 Z184 84),Z1394,Z2690,Z3917⟩,⟨Z519,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2992,Z4031⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1949 98),Z3464,Z4164⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u44 Z2242 44),Z3724,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R (R u117 Z2748 117) u125 125),(R Z3940 u79 79)⟩,⟨(R Z560 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u61 Z3125 61) 63),Z4054⟩,⟨Z934,Z2025,Z3538,Z934⟩,⟨Z1192,(R (R u109 Z2327 109) u125 125),Z3786,Z1192⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1490,(R u127 (R u117 Z2843 117) 127),(R Z3964 u79 79)⟩,⟨Z632,(R u44 (R u34 Z1801 34) 44),(R (R Z3226 u125 125) u128 128),Z4078⟩,⟨(R u84 (R u82 Z998 82) 84),(R u109 Z2103 109),Z3589,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1247,(R Z2381 u112 112),Z3848,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,(R Z2513 u53 53),Z3861⟩,⟨Z395,(R (R Z1499 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u109 Z653 109),(R u34 Z1815 34),Z3317,Z4097⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u44 (R u34 Z2119 34) 44),Z3615,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1363 u31 31) u59 59),(R Z2646 u123 123),Z3901⟩,⟨(R u65 Z446 65),Z1536,Z2947,Z4013⟩,⟨Z704,(R u34 Z1911 34),Z3395,Z4141⟩,⟨(R u18 Z1082 18),(R (R Z2221 u108 108) u123 123),Z3665,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1401,(R u117 Z2727 117),Z3923⟩,⟨Z530,(R (R Z1655 u95 95) u128 128),(R (R Z3016 u90 90) u114 114),Z4036⟩,⟨Z820,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3491,Z820⟩,⟨(R Z1177 u95 95),(R u109 Z2306 109),Z3759,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1447,Z2767,Z3947⟩,⟨Z612,(R u39 Z1764 39),(R u61 Z3184 61),Z4062⟩,⟨(R u84 Z948 84),(R (R Z2059 u103 103) u112 112),Z3553,(R u84 Z948 84)⟩,⟨(R u84 Z1214 84),Z2343,Z3799,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z403,Z1503,(R (R Z2884 u55 55) u64 64),(R Z3978 u79 79)⟩,⟨(R Z665 u79 79),(R u98 Z1837 98),Z3325,Z4116⟩,⟨Z1023,(R u98 Z2151 98),Z3619,Z1023⟩⟩,⟨⟨(R u65 Z130 65),Z1370,(R Z2671 u20 20),Z3907⟩,⟨(R u65 Z452 65),(R (R Z1551 u86 86) u90 90),(R (R Z2960 u123 123) u125 125),Z4019⟩,⟨Z718,(R u34 Z1923 34),Z3428,Z4151⟩,⟨(R u18 Z1089 18),(R u44 Z2229 44),Z3684,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1413,(R u117 Z2733 117),Z3929⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),(R u44 Z3091 44),Z4044⟩,⟨(R (R Z828 u79 79) u112 112),(R u39 Z2014 39),Z3498,(R (R Z828 u79 79) u112 112)⟩,⟨(R Z1181 u95 95),(R u109 Z2313 109),Z3764,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u61 Z1465 61),(R u117 Z2782 117),Z3955⟩,⟨(R Z616 u108 108),Z1781,(R Z3203 u64 64),Z4068⟩,⟨(R u84 Z952 84),(R Z2085 u45 45),Z3575,(R u84 Z952 84)⟩,⟨(R u84 Z1225 84),(R u109 Z2361 109),Z3823,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u1 Z417 1),Z1512,(R Z2909 u128 128),Z3983⟩,⟨Z691,(R u39 Z1856 39),Z3335,Z4122⟩,⟨(R Z1048 u53 53),(R Z2166 u108 108),Z3635,(R Z1048 u53 53)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1390 u95 95) u123 123),(R u84 Z2680 84),Z3914⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1628 u31 31) u64 64),Z2978,Z4026⟩,⟨Z722,(R u98 Z1942 98),Z3460,Z4157⟩,⟨Z1129,(R u44 Z2236 44),Z3704,Z1129⟩⟩,⟨⟨(R u65 Z233 65),Z1427,(R u117 Z2742 117),Z3937⟩,⟨Z554,(R u98 Z1735 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4049⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2019 39),Z3524,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1186,(R (R u109 Z2323 109) u125 125),Z3773,Z1186⟩⟩,⟨⟨Z353,Z1478,(R u127 (R u117 Z2834 117) 127),Z3960⟩,⟨Z620,(R (R Z1795 u97 97) u103 103),Z3223,Z4075⟩,⟨Z962,(R u109 Z2096 109),Z3581,Z962⟩,⟨Z1235,(R u109 Z2365 109),Z3831,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1308 18),(R Z2641 u123 123),Z3896⟩,⟨(R u65 Z434 65),Z1516,(R u61 Z2930 61),(R Z3999 u112 112)⟩,⟨Z700,(R u117 (R u109 Z1898 109) 117),Z3351,(R Z4137 u112 112)⟩,⟨(R u117 Z1069 117),(R (R Z2196 u47 47) u59 59),Z3642,(R u117 Z1069 117)⟩⟩,⟨⟨Z185,Z1395,(R u84 Z2691 84),Z3918⟩,⟨Z522,Z1644,Z2994,Z4032⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u98 Z1950 98),Z3465,Z4165⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u44 Z2247 44),Z3726,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z244,(R u84 Z1437 84),(R (R u117 Z2750 117) u125 125),Z3943⟩,⟨(R Z564 u79 79),Z1746,(R u63 (R u61 Z3128 61) 63),(R Z4056 u112 112)⟩,⟨Z935,Z2031,Z3539,Z935⟩,⟨Z1196,(R (R u109 Z2328 109) u125 125),Z3787,Z1196⟩⟩,⟨⟨Z380,(R (R Z1495 u95 95) u125 125),(R u127 (R u117 Z2847 117) 127),(R Z3965 u79 79)⟩,⟨(R Z643 u45 45),(R u34 Z1802 34),(R (R Z3227 u125 125) u128 128),Z4081⟩,⟨(R u84 (R u82 Z999 82) 84),Z2106,Z3591,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1248,(R u127 (R u109 Z2420 109) 127),Z3849,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R u117 Z2525 117),Z3862⟩,⟨Z400,Z1500,(R (R Z2881 u55 55) u64 64),(R Z3973 u79 79)⟩,⟨(R u109 Z654 109),(R u98 Z1826 98),Z3318,Z4099⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u44 (R u34 Z2128 34) 44),Z3616,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1364 u31 31) u59 59),Z2647,Z3902⟩,⟨(R u65 Z447 65),Z1542,Z2948,Z4015⟩,⟨Z713,(R u34 Z1917 34),Z3397,Z4145⟩,⟨(R u18 Z1083 18),(R Z2222 u123 123),Z3670,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1404,(R u117 Z2729 117),Z3924⟩,⟨Z531,(R (R Z1656 u95 95) u128 128),(R (R Z3017 u90 90) u114 114),Z4039⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3493,(R (R Z825 u79 79) u112 112)⟩,⟨Z1178,(R u109 Z2307 109),Z3761,Z1178⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1454 61),(R Z2776 u53 53),Z3950⟩,⟨(R Z613 u108 108),(R u39 Z1765 39),(R u61 Z3185 61),Z4063⟩,⟨(R u84 Z949 84),(R (R Z2061 u103 103) u112 112),Z3559,(R u84 Z949 84)⟩,⟨(R u84 Z1215 84),Z2344,Z3800,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2560 18) 34),Z3869⟩,⟨Z404,Z1504,Z2897,(R Z3979 u79 79)⟩,⟨Z671,(R u98 Z1841 98),Z3327,Z4118⟩,⟨Z1025,(R u98 Z2160 98),Z3620,Z1025⟩⟩,⟨⟨Z139,Z1381,(R Z2673 u20 20),(R Z3909 u112 112)⟩,⟨Z486,(R (R Z1552 u86 86) u90 90),(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨Z719,(R u98 Z1932 98),Z3445,Z4154⟩,⟨(R u18 Z1093 18),(R u44 Z2230 44),Z3686,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1418 u20 20),(R u117 Z2736 117),(R Z3931 u112 112)⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),(R (R Z3093 u59 59) u64 64),Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2015 39),Z3500,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R u109 Z2315 109),Z3765,Z1182⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u61 Z1466 61),(R u117 Z2787 117),Z3957⟩,⟨(R Z617 u108 108),Z1782,Z3220,(R Z4070 u112 112)⟩,⟨(R u84 Z953 84),(R Z2089 u45 45),Z3577,(R u84 Z953 84)⟩,⟨(R u84 Z1226 84),(R u109 Z2362 109),Z3826,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1302 18),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u1 Z420 1),Z1513,(R Z2910 u128 128),Z3985⟩,⟨(R Z694 u16 16),(R (R Z1877 u45 45) u53 53),Z3337,Z4123⟩,⟨Z1063,Z2170,Z3637,Z1063⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1392 u95 95) u123 123),Z2681,Z3915⟩,⟨Z512,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2989,Z4028⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1943 98),Z3462,Z4162⟩,⟨(R (R Z1151 u31 31) u55 55),(R u44 Z2240 44),Z3719,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1428 84),(R u117 Z2745 117),Z3938⟩,⟨Z558,(R u98 Z1736 98),(R (R Z3121 u108 108) u123 123),Z4050⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u39 Z2020 39),Z3527,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1190,(R (R u109 Z2325 109) u125 125),Z3774,Z1190⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),Z1479,(R u127 Z2837 127),(R Z3961 u79 79)⟩,⟨Z621,(R (R Z1798 u97 97) u103 103),(R (R Z3224 u125 125) u128 128),Z4076⟩,⟨Z963,(R u109 Z2097 109),Z3582,Z963⟩,⟨Z1236,Z2374,Z3832,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1341,(R Z2642 u123 123),(R Z3897 u79 79)⟩,⟨(R u65 Z437 65),Z1525,(R u61 Z2931 61),Z4005⟩,⟨Z701,Z1905,Z3352,(R Z4138 u112 112)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2217 u108 108) u123 123),Z3644,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z186 84),Z1397,(R u84 Z2692 84),(R Z3919 u79 79)⟩,⟨Z524,Z1646,Z2997,Z4033⟩,⟨Z814,Z1955,Z3467,Z4166⟩,⟨Z1161,(R u44 Z2249 44),Z3745,Z1161⟩⟩,⟨⟨Z247,(R u84 Z1438 84),(R (R u117 Z2751 117) u125 125),Z3944⟩,⟨Z565,(R u39 Z1751 39),(R u63 (R u61 Z3137 61) 63),Z4057⟩,⟨Z936,Z2053,Z3540,Z936⟩,⟨Z1197,Z2329,Z3789,Z1197⟩⟩,⟨⟨Z384,(R (R Z1496 u95 95) u125 125),(R u127 Z2850 127),(R Z3966 u79 79)⟩,⟨Z650,(R u44 (R u34 Z1810 34) 44),(R Z3228 u125 125),(R Z4085 u112 112)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u109 Z2109 109),Z3602,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1251,(R u44 Z2446 44),Z3854,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
