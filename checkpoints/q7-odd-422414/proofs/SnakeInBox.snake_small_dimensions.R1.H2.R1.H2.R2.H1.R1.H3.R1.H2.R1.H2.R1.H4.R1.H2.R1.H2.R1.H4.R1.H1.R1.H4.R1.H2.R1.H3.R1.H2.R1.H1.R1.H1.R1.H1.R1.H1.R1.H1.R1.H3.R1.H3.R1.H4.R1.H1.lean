import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2048681 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 16107552814) (lf 286727) (lf 286727)) (lf 15906250925) (lf 50033618214931) (lf 1711438235534524524)) (node (node (lf 3154239495) (lf 138553095848026) (lf 3154239495) (lf 3154239495)) (lf 8929061901273753084066) (lf 136354006204616) (lf 3506487)) (node (lf 102814874558611) (lf 12550824091) (lf 1612345848116297766) (lf 3359083)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 132507057660081) (lf 548888))) (node (node (node (lf 9597689991) (lf 105565599039546) (lf 9597689991) (lf 9597689991)) (lf 96768768688294) (lf 7852433491) (lf 3162371)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 31339772796951) (lf 6241869901) (lf 3547567)) (node (lf 14832345243) (lf 16980123805) (lf 13282196222757233557544) (lf 3539315)) (node (lf 3825541159) (lf 7181262859) (lf 133605898215603) (lf 105563585773596))) (node (node (node (lf 1006739467) (lf 15369502784) (lf 1006739467) (lf 1006739467)) (lf 106114751783057) (lf 48934106488855) (lf 3440927)) (node (lf 117108525670547) (lf 35737953558581) (lf 995415378645057692) (lf 3342675)) (node (lf 352291) (lf 106115288670369) (lf 1630362445917470762) (lf 3359103)) (node (lf 32438747504683) (lf 14027432139) (lf 136905641320661) (lf 12482723875))) (node (node (node (lf 86321394720907) (lf 119861129461846) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 5973401685) (lf 3408175)) (node (lf 118209782145159) (lf 106115288719529) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 1384611) (lf 5839069255) (lf 139104396091627) (lf 119856431841296)) (node (lf 129205167055019) (lf 183623811121166) (lf 70926620893241) (lf 16241279011)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 102158438002440724053245970) (lf 139104664527069)) (node (node (lf 79174434898054) (lf 15705350250) (lf 79174434898054) (lf 79174434898054)) (lf 3825639475) (lf 50033349713947) (lf 3391803)) (node (lf 120409073885339) (lf 12953542829) (lf 128108608643239) (lf 3506539)) (node (lf 100616656707719) (lf 14564335817) (lf 132506990543024) (lf 1875992))) (node (node (node (lf 13355835527) (lf 12483076154) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 7852433429) (lf 3293443)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828630) (lf 68725718605853) (lf 3260741)) (node (lf 14832345237) (lf 1135012671697354924) (lf 136904835915977) (lf 3342709)) (node (lf 7046897705) (lf 129206375243915) (lf 1099011914909499570) (lf 10469810204))) (node (node (node (lf 2885902347) (lf 133053792796736) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 1540278906820018198) (lf 3178789)) (node (lf 1677910035) (lf 35737953558553) (lf 1786070) (lf 3473751)) (node (lf 1400995) (lf 680003) (lf 130307900334251) (lf 3473791)) (node (lf 58827831894059) (lf 14832771277) (lf 134706483601589) (lf 1335363))) (node (node (node (lf 112710479126669) (lf 128657222615126) (lf 112710479126669) (lf 112710479126669)) (lf 92487031301390908245950482) (lf 5973401625) (lf 3522863)) (node (lf 1269787) (lf 136902151184553) (lf 1089999767986790562) (lf 3539297)) (node (lf 1876137) (lf 6912794631) (lf 139104127639725) (lf 128652524994576)) (node (lf 8633859947400709554314) (lf 663625) (lf 13872528070709319761976) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 12416622771) (lf 1558295504352788506) (lf 3522875)) (node (lf 981870491076804746) (lf 16980074677) (lf 127558852821158) (lf 3342701)) (node (lf 127005875364007) (lf 14564270217) (lf 64329148555315) (lf 16241279000))) (node (node (node (lf 7305658333200028598407) (lf 16107651130) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11215841098488869093392) (lf 14832836821) (lf 3482023)) (node (node (lf 12013723795) (lf 16913399932) (lf 12013723795) (lf 12013723795)) (lf 101717107957911) (lf 6241755165) (lf 3244363)) (node (lf 19193348118) (lf 1135012671294636188) (lf 132506789159081) (lf 3424633)) (node (lf 12416589993) (lf 128657491845258) (lf 66528306159701) (lf 16107405340))) (node (node (node (lf 13624254603) (lf 14630469699) (lf 13624254603) (lf 13624254603)) (lf 132504104607889) (lf 14564384967) (lf 3309861)) (node (lf 5838675991) (lf 35737953542169) (lf 193520221225040) (lf 3359067)) (node (lf 368675) (lf 1679561) (lf 129758144315562) (lf 9663963152)) (node (lf 90068884478223274941366282) (lf 15906480269) (lf 9150688575524852891828) (lf 14631067738))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 5973385241) (lf 3162419)) (node (lf 6107144219) (lf 1116998273120764072) (lf 893029) (lf 3424615)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 132507057627309) (lf 138548129792016)) (node (lf 7315234859) (lf 114912656949392) (lf 136905574121688) (lf 105564793733166)))) (node (node (node (node (lf 2617368583) (lf 16107618358) (lf 2617368583) (lf 2617368583)) (lf 97318524510375) (lf 1089990970819895442) (lf 8658067521)) (node (node (lf 7674638256168252850316) (lf 16913309820) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443187381) (lf 14698569883) (lf 3440961)) (node (lf 1286173) (lf 12953493661) (lf 1908841) (lf 3391859)) (node (lf 8486322024707362447522) (lf 6107537483) (lf 1666395090623021106) (lf 10940022812))) (node (node (node (lf 92368641532038) (lf 12885450816) (lf 92368641532038) (lf 92368641532038)) (lf 132503030849709) (lf 9003002018649834406036) (lf 3375389)) (node (lf 14161436819) (lf 101167352135830) (lf 139103053766861) (lf 3490127)) (node (lf 10805805200) (lf 175930450911280) (lf 9150666052578913616040) (lf 3375485)) (node (lf 15637881001) (lf 7315497035) (lf 112434528969722038816768052) (lf 11677319203))) (node (node (node (lf 11476885643) (lf 1966147) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 14430134423) (lf 3244331)) (node (lf 3691175943) (lf 66524816023577) (lf 1859683) (lf 3539291)) (node (lf 434221) (lf 1876173) (lf 68726792478797) (lf 102264245534736)) (node (lf 129204361732267) (lf 5436399631) (lf 70926621122617) (lf 15704342563))) (node (node (node (lf 3154255887) (lf 128657491050586) (lf 3154255887) (lf 3154255887)) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 6107127827) (lf 172627285393434) (lf 1941733) (lf 3178857)) (node (lf 30239724199943) (lf 5973286983) (lf 9298226494919463764140) (lf 11677319192)) (node (lf 1417387) (lf 50033618231379) (lf 1121530463204868280) (lf 11677769774))))) (node (node (node (node (node (lf 286739) (lf 133052584837166) (lf 286739) (lf 286739)) (lf 1417357) (lf 63227757748243) (lf 1711438235534524508)) (node (node (lf 385039) (lf 15435874405) (lf 385039) (lf 385039)) (lf 8929043885775664726162) (lf 1794139) (lf 3522871)) (node (lf 120407060603027) (lf 12550758555) (lf 1612345848116068390) (lf 3391851)) (node (lf 100617059377319) (lf 14564270279) (lf 132506789224625) (lf 14362001432))) (node (node (node (lf 11208302727) (lf 12482797626) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 6241853525) (lf 3187075)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 8389369947) (lf 3178821)) (node (lf 10805813397) (lf 16980025501) (lf 136905372803303) (lf 3178869)) (node (lf 7046766631) (lf 58829979607051) (lf 134156727894226) (lf 10469531676))) (node (node (node (lf 1812062219) (lf 126456722931776) (lf 1812062219) (lf 1812062219)) (lf 132504104607919) (lf 1540279456911474758) (lf 3473695)) (node (lf 116560313360530) (lf 31339772813337) (lf 1135028616763703452) (lf 3359063)) (node (lf 417827) (lf 106115221553312) (lf 1630362445917274154) (lf 3383707)) (node (lf 58827026571307) (lf 14832738507) (lf 136905641320629) (lf 12483584058))) (node (node (node (lf 95118293049483) (lf 14362124374) (lf 95118293049483) (lf 95118293049483)) (lf 63225878470707) (lf 66526426882133) (lf 3440943)) (node (lf 100065692762246) (lf 136902151184567) (lf 133606435250403) (lf 3440993)) (node (lf 1417379) (lf 6912811079) (lf 132507057873101) (lf 9664503824)) (node (lf 129204361715851) (lf 183623408467982) (lf 13872528070710125199448) (lf 16241680498)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 26941189349415) (lf 102158438020455122562727954) (lf 16980549869)) (node (node (lf 95667176464522) (lf 1966181) (lf 95667176464522) (lf 95667176464522)) (lf 7852171315) (lf 1558296054712647754) (lf 3440955)) (node (lf 120409073868947) (lf 12953542813) (lf 128108608413863) (lf 3539307)) (node (lf 127005875314855) (lf 15638077641) (lf 132506722107568) (lf 15435874328))) (node (node (node (lf 11208417415) (lf 15369453626) (lf 11208417415) (lf 11208417415)) (lf 35737416622125) (lf 14564368595) (lf 3326211)) (node (node (lf 5570453523) (lf 138554169589866) (lf 5570453523) (lf 5570453523)) (lf 1396146674501730326) (lf 8389369941) (lf 3293509)) (node (lf 8117288054694580748428) (lf 1135012671697354908) (lf 136904835915945) (lf 3252619)) (node (lf 11879653543) (lf 129207314768011) (lf 133605831098546) (lf 15369207836))) (node (node (node (lf 5033385995) (lf 136352327729216) (lf 5033385995) (lf 5033385995)) (lf 106114751733905) (lf 14564384979) (lf 3195173)) (node (lf 47830433718291) (lf 66524816023607) (lf 6241853521) (lf 3490135)) (node (lf 1466531) (lf 811075) (lf 129207851638955) (lf 3506559)) (node (lf 58827026554891) (lf 15906513101) (lf 139104933028053) (lf 14362001443))) (node (node (node (lf 112711552966797) (lf 16107880534) (lf 112711552966797) (lf 112711552966797)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3178801)) (node (lf 1946378259) (lf 864792845495992488) (lf 1876069) (lf 3309923)) (node (lf 1482925) (lf 56630687883271) (lf 130307900154029) (lf 16107307024)) (node (lf 8633913990596238000266) (lf 663569) (lf 136905641238745) (lf 16912769148)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417102) (lf 133605092909203) (lf 3129472)) (node (node (lf 114909770817679) (lf 16643981413) (lf 114909770817679) (lf 114909770817679)) (lf 1482931) (lf 14832853203) (lf 3350935)) (node (lf 981886983818403986) (lf 12550774941) (lf 1044962122311188646) (lf 3285391)) (node (lf 127005338427527) (lf 15638012041) (lf 1666395641519816786) (lf 16643981336))) (node (node (node (lf 92918464454791) (lf 133053390143546) (lf 92918464454791) (lf 92918464454791)) (lf 11215908654132547092496) (lf 16443449557) (lf 3514795)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 8389369885) (lf 3342667)) (node (lf 19193348110) (lf 1581121) (lf 136904835670185) (lf 3449251)) (node (lf 11879653513) (lf 1679437) (lf 66528306159669) (lf 133051376877596))) (node (node (node (lf 10403045515) (lf 1876035) (lf 10403045515) (lf 10403045515)) (lf 7084346957107568115856) (lf 14564384919) (lf 3326245)) (node (lf 47832447000599) (lf 66524816023605) (lf 193522637176920) (lf 3391835)) (node (lf 434211) (lf 1745097) (lf 1062978719843958954) (lf 10939924496)) (node (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 9298262528114529304756) (lf 827427))) (node (node (node (lf 1140973575) (lf 14630559834) (lf 1140973575) (lf 1140973575)) (lf 133603213615283) (lf 8120901705) (lf 3277107)) (node (lf 50029725442067) (lf 1531963) (lf 958565) (lf 3457383)) (node (lf 1368103) (lf 117661167575174) (lf 139104127393965) (lf 10469212184)) (node (lf 3288702989) (lf 131955422757008) (lf 136905574121656) (lf 11677491246)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 1744981) (lf 1056889)) (node (node (lf 7674638256168252850312) (lf 128658296356966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2007221) (lf 990912328639266970) (lf 3473729)) (node (lf 1279072873654468628) (lf 16980123829) (lf 66527500755017) (lf 3424627)) (node (lf 8486285992611741450374) (lf 7181279307) (lf 134706483716307) (lf 95667980976156))) (node (node (node (lf 109960827576454) (lf 117660629778496) (lf 109960827576454) (lf 109960827576454)) (lf 106114751783081) (lf 1761367) (lf 3490077)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 139103053717661) (lf 3539279)) (node (lf 12886220956) (lf 1441222253865271344) (lf 1925227) (lf 3391869)) (node (lf 15637749897) (lf 6241787981) (lf 112434676543674628493180980) (lf 11678277678))) (node (node (node (lf 13624369291) (lf 16241279043) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 14430036119) (lf 3309867)) (node (lf 5838659591) (lf 94300641405253634983526424) (lf 63229100089443) (lf 3244381)) (node (lf 827437) (lf 1876181) (lf 68726792478765) (lf 105562780467216)) (node (lf 129205167038635) (lf 183623811153990) (lf 66528306077753) (lf 15704809578))) (node (node (node (lf 122891) (lf 16107913306) (lf 122891) (lf 122891)) (lf 133602945163411) (lf 136903762043093) (lf 3408183)) (node (lf 3959644171) (lf 172627285327898) (lf 2007269) (lf 3211625)) (node (lf 56628540203047) (lf 7047028807) (lf 9298240007367613317292) (lf 12214255640)) (node (lf 11611234445) (lf 63227757764691) (lf 2072701) (lf 15369355310))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351119769646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1941677) (lf 63228026183699) (lf 1711438235534458972)) (node (node (lf 96216999387275) (lf 15436914790) (lf 96216999387275) (lf 96216999387275)) (lf 8929061900174174208146) (lf 51133398278171) (lf 3326265)) (node (lf 102814874558603) (lf 102816283967642) (lf 1612345298024710182) (lf 3441003)) (node (lf 96218610196615) (lf 15638012103) (lf 132506990739664) (lf 14630469656))) (node (node (node (lf 10134610055) (lf 117660227125306) (lf 10134610055) (lf 10134610055)) (lf 96768768655502) (lf 7852466261) (lf 3227907)) (node (node (lf 5570224147) (lf 16108044394) (lf 5570224147) (lf 5570224147)) (lf 11437233557518980268054) (lf 6241869853) (lf 3195205)) (node (lf 10805813389) (lf 16979959965) (lf 132506789404873) (lf 3277173)) (node (lf 3825606697) (lf 99740291233316286277107722) (lf 134156727894194) (lf 117658213859356))) (node (node (node (lf 2885804043) (lf 128655746220096) (lf 2885804043) (lf 2885804043)) (lf 132503030849681) (lf 1540279456911474710) (lf 3490079)) (node (lf 116560313417877) (lf 66524279136309) (lf 1135028616763637916) (lf 3408215)) (node (lf 811043) (lf 581699) (lf 1630361895557480490) (lf 3408255)) (node (lf 58827831877675) (lf 15906480331) (lf 139104664576213) (lf 12885426211))) (node (node (node (lf 112711552835723) (lf 15369683030) (lf 112711552835723) (lf 112711552835723)) (lf 63225610002451) (lf 5973401673) (lf 3457327)) (node (lf 117657878806662) (lf 136901614297257) (lf 1053968771944571042) (lf 3490145)) (node (lf 1417385) (lf 6912925767) (lf 132507057873069) (lf 15369109520)) (node (lf 129205167022219) (lf 1712209) (lf 13872528070710125199416) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 26941189349391) (lf 133605092925651) (lf 16980549853)) (node (node (lf 95667176464518) (lf 1966309) (lf 95667176464518) (lf 95667176464518)) (lf 3825639445) (lf 1558296054712647706) (lf 3473723)) (node (lf 120409073868939) (lf 16980123835) (lf 127008828350631) (lf 3178861)) (node (lf 127004935774343) (lf 14027399305) (lf 1085497268139327664) (lf 15704342552))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 14832804051) (lf 3350935)) (node (node (lf 12013707411) (lf 16242311282) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 6241820701) (lf 3342661)) (node (lf 1812127759) (lf 1135012671697289372) (lf 136905372803273) (lf 3375481)) (node (lf 12416524455) (lf 119860459298954) (lf 2007157) (lf 126454307012636))) (node (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (lf 132504104607913) (lf 119311441748167) (lf 3227941)) (node (lf 1677910023) (lf 66524279136297) (lf 8657805393) (lf 3539287)) (node (lf 1859747) (lf 696397) (lf 129758144512202) (lf 3539327)) (node (lf 58827831861259) (lf 15906611405) (lf 139104933028021) (lf 14362632278))) (node (node (node (lf 918828891648401546) (lf 133055269191766) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619602099) (lf 66526426882073) (lf 3211569)) (node (lf 1946378251) (lf 1116998273120780468) (lf 827491) (lf 3342691)) (node (lf 1876141) (lf 127008023060679) (lf 139104396091597) (lf 133050571571216)) (node (lf 1417261) (lf 132505178579089) (lf 136905641238713) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 1360113478899384334) (lf 133605361344659) (lf 8658067577)) (node (node (lf 6493974569610265067656) (lf 16644874360) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154611) (lf 14832853195) (lf 3375425)) (node (lf 981886983818403978) (lf 16980074669) (lf 127558852591782) (lf 3482023)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 1666395641519816754) (lf 16912449560))) (node (node (node (lf 110512261111943) (lf 136351925076026) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783085) (lf 16443482325) (lf 3547567)) (node (node (lf 12013756563) (lf 138554706460786) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 19193315342) (lf 1441222253865271344) (lf 8855486620552901755048) (lf 3187075)) (node (lf 15637815465) (lf 5436448843) (lf 68727329415253) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 8855301943827497320616) (lf 119311441649815) (lf 3309863)) (node (lf 3691175955) (lf 35737953443865) (lf 193522637176912) (lf 3473755)) (node (lf 434217) (lf 1876169) (lf 129207784521898) (lf 95667175669776)) (node (lf 102816082665643) (lf 5436432455) (lf 9298276040562678857908) (lf 1335397))) (node (node (node (lf 3154255887) (lf 15369715802) (lf 3154255887) (lf 3154255887)) (lf 133602810945683) (lf 5973286937) (lf 3309875)) (node (lf 50031738724379) (lf 32439015923739) (lf 1876195) (lf 3506535)) (node (lf 30239724216359) (lf 126457260597382) (lf 9298240007368016167084) (lf 286744)) (node (lf 7315267629) (lf 131955422724240) (lf 136905573990584) (lf 117659421818926)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 5973385299) (lf 8658034753)) (node (node (lf 7674638256168252833928) (lf 16108011622) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 1810525) (lf 3506497)) (node (lf 1279072873654468620) (lf 12953428125) (lf 66527500754985) (lf 3473779)) (node (lf 8486322021408760414342) (lf 7181393995) (lf 134706483716275) (lf 100066027552796))) (node (node (node (lf 109962438189190) (lf 119859653066816) (lf 109962438189190) (lf 109962438189190)) (lf 97318524493969) (lf 48934106587207) (lf 3359007)) (node (lf 15944596496403) (lf 100617260679318) (lf 139103053652125) (lf 3162451)) (node (lf 12886220944) (lf 12953526449) (lf 58830516477995) (lf 3416479)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 112434676557187076642734132) (lf 12214255651))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 972895731106496662) (lf 3326251)) (node (lf 5838921751) (lf 106115288719541) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 827445) (lf 125358554317000) (lf 13429720636300764741676) (lf 9664225296)) (node (lf 129204227498123) (lf 1504246260973486094) (lf 66528305946681) (lf 1966115))) (node (node (node (lf 3154239499) (lf 133055537627226) (lf 3154239499) (lf 3154239499)) (lf 133603213598867) (lf 136903762043081) (lf 3424567)) (node (lf 6107127819) (lf 1414162721943142426) (lf 1892455) (lf 3309929)) (node (lf 56628540137479) (lf 5973352521) (lf 132507057856721) (lf 12482723864)) (node (lf 15906218155) (lf 63228026200147) (lf 68727329366109) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 138550143057966) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 102157552558725185994768402) (lf 14020102025498824900700)) (node (node (lf 96216999387271) (lf 15704342629) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 51133398212635) (lf 3359035)) (node (lf 120407060603019) (lf 12953542837) (lf 128108608643271) (lf 3457387)) (node (lf 127005338443943) (lf 13490512009) (lf 132506990739632) (lf 827416))) (node (node (node (lf 11208351879) (lf 119859250413626) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 5973385237) (lf 3260675)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828646) (lf 51133398229021) (lf 3227973)) (node (lf 14832378013) (lf 864793395117523100) (lf 132506789404841) (lf 3309941)) (node (lf 7046832169) (lf 129207314784459) (lf 134156727763122) (lf 119857237147676))) (node (node (node (lf 5033287691) (lf 16107700288) (lf 5033287691) (lf 5033287691)) (lf 132504104607917) (lf 1540279456911376406) (lf 3522847)) (node (lf 1237015) (lf 35737953558569) (lf 1794263) (lf 3424599)) (node (lf 1368227) (lf 614467) (lf 130307900334283) (lf 3441023)) (node (lf 32438747488267) (lf 13758980237) (lf 139104664576181) (lf 12886237248))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 8120901719) (lf 3506479)) (node (lf 48932092846103) (lf 136902151184565) (lf 1089997568963535010) (lf 3514795)) (node (lf 1482921) (lf 5839052807) (lf 139104127639757) (lf 126453501706256)) (node (lf 6862972516324592599178) (lf 663629) (lf 13872528070710125068344) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 117659958689846) (lf 1335435) (lf 1335435)) (lf 26941189316623) (lf 133605361361107) (lf 16980484317)) (node (node (lf 95667109314694) (lf 16241279077) (lf 95667109314694) (lf 95667109314694)) (lf 7852204085) (lf 1558296054712582170) (lf 3506491)) (node (lf 837755303000948874) (lf 12550840477) (lf 127558852821190) (lf 3309933)) (node (lf 100617059360903) (lf 15638143177) (lf 1990771) (lf 1966104))) (node (node (node (lf 13356032135) (lf 128655343566906) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 16443416787) (lf 3449251)) (node (node (lf 10403111059) (lf 16644964472) (lf 10403111059) (lf 10403111059)) (lf 101717107957927) (lf 8389369933) (lf 3162443)) (node (lf 157231907782670) (lf 1135009372759752860) (lf 136905372803241) (lf 3408249)) (node (lf 15637749927) (lf 128656552321162) (lf 68727597867123) (lf 128653330300956))) (node (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 119311441748119) (lf 3260709)) (node (lf 3691192343) (lf 66524279136281) (lf 1585337443753328720) (lf 3211609)) (node (lf 335907) (lf 11953940565911115726914) (lf 129758144512170) (lf 9663873040)) (node (lf 90067113590792198824411146) (lf 14832738445) (lf 136905641074869) (lf 14630469667))) (node (node (node (lf 918828892453707914) (lf 136353804124246) (lf 918828892453707914) (lf 918828892453707914)) (lf 100617462112403) (lf 8120901717) (lf 3244337)) (node (lf 3959660571) (lf 1116998273120780456) (lf 860261) (lf 3359079)) (node (lf 1876149) (lf 118210990497927) (lf 139104396091565) (lf 136349106503696)) (node (lf 3288703019) (lf 132505178546321) (lf 136905641107641) (lf 102266258800686)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 1360112928808026126) (lf 981902380739747986) (lf 1056893)) (node (node (lf 7674638247921714299016) (lf 16912449637) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1515701) (lf 14698569931) (lf 3408193)) (node (lf 981886983751221386) (lf 16980074653) (lf 127008761233574) (lf 3359091)) (node (lf 6715398561535624495238) (lf 1663051) (lf 1666395641519685682) (lf 10469269532))) (node (node (node (lf 110512261177481) (lf 138550948364346) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526737) (lf 16443416725) (lf 3383707)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 101167352135846) (lf 139103053766869) (lf 3457359)) (node (lf 106113677893777) (lf 175930450911288) (lf 9150634525732254580904) (lf 3219847)) (node (lf 12416524425) (lf 6241755211) (lf 68727329415221) (lf 138548935098396))) (node (node (node (lf 13624270987) (lf 15704342595) (lf 13624270987) (lf 13624270987)) (lf 8855301943827363070096) (lf 14430134471) (lf 3162411)) (node (lf 5838659603) (lf 66524816023593) (lf 193522637144144) (lf 3490139)) (node (lf 827433) (lf 1745101) (lf 1941613) (lf 100065222246416)) (node (lf 96218878664843) (lf 5436432399) (lf 2039929) (lf 15436374118))) (node (node (node (lf 139279) (lf 126458467762266) (lf 139279) (lf 139279)) (lf 102816619585683) (lf 8120901657) (lf 3326259)) (node (lf 3959644179) (lf 172627285393450) (lf 1908965) (lf 3539303)) (node (lf 56628540153895) (lf 1646665) (lf 8855504637150434525356) (lf 1335320)) (node (lf 11879686315) (lf 1728595) (lf 136904768684216) (lf 119858445107246)))) (node (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 6241820755) (lf 1056833)) (node (node (lf 1204243) (lf 133056342933606) (lf 1204243) (lf 1204243)) (lf 31339772796967) (lf 6241869909) (lf 3522881)) (node (lf 10805813403) (lf 16980123821) (lf 13282128667113555558440) (lf 3506547)) (node (lf 1384489) (lf 6107521035) (lf 134706483585203) (lf 102265050841116))) (node (node (node (lf 1138699) (lf 12885729344) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 48934106587159) (lf 3408159)) (node (lf 46731190542357) (lf 1515577) (lf 1135028616763703500) (lf 3277139)) (node (lf 319523) (lf 12953526433) (lf 1630362445917470794) (lf 3441021)) (node (lf 1400875) (lf 5436448781) (lf 139104933028083) (lf 12215148598))) (node (node (node (lf 7453250302387237781643) (lf 16912449603) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878454323) (lf 1777753) (lf 3359023)) (node (lf 118209782145171) (lf 136901614297269) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 10773348927599370633250) (lf 1630279) (lf 13429788191944442740780) (lf 117657408552976)) (node (lf 102816082649227) (lf 183623811153934) (lf 70926621024313) (lf 1966243))) (node (node (node (lf 122887) (lf 136354072559706) (lf 122887) (lf 122887)) (lf 6863008549520194945170) (lf 119311374647496) (lf 3473719)) (node (lf 6107389979) (lf 12550824107) (lf 1612345848116297798) (lf 3342697)) (node (lf 88858040197222780681601030) (lf 7047159881) (lf 132507057856689) (lf 12885426200)) (node (lf 1450157) (lf 63228026216531) (lf 14020102025498824900700) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa45cc38906b9 0x1d0c31e48bb86be 0x4c445ec6950c7b 0x23063998662917f) (w 0x1a52461c4770f15 0x11dc3c748c58e86 0x3fc09848c7915e 0x232e43f88351193)) (q (w 0x228234fc6350d3d 0x18cc34e48c39186 0x1cc2466c6450676 0x234634c88cf8e66) (w 0x197a469c4e30a1d 0x1ccc37148d58e86 0x135c46cc73111af 0x18f436f48db8bce))) (q (q (w 0x184a46fc13511bb 0x1b7a31bc6370e82 0x1d0c3a048e18e86 0x239630986df11c7) (w 0x1d0c34348e789ae 0x23a631886f28d0f 0x6b415c48eb8a0a 0x1cb2477c2bd11db)) (q (w 0x23c630988e391c6 0x1e0a32fc8c50cbd 0xafc15c48f388ee 0x23de0d7853891eb) (w 0x22e247cc4770f19 0xb643c648fb8782 0x191e31a864691fb 0x1d3447fc0ff0266)))) (q (q (q (w 0x78411349018c26 0x24162cd854c9207 0x241e43d84a50f61 0x184a484c2f10571) (w 0x1914319890b8e96 0x199438a8642921b 0x24461af8442921f 0xaf2489c0c70571)) (q (w 0x245e282891582e6 0x84a48cc0ff0265 0x9f4009491b8392 0x1cd4338491d8296) (w 0x19c60af82690c92 0x175248fc2cb054d 0xe041ba49218532 0x88c02b85509247))) (q (q (w 0x76411c8565124b 0x24a64878132924f 0x9fa495c0cf0269 0x1a1c34a492d8522) (w 0x24c619b82f7125f 0x15842c249338c2e 0x24de0c88510926b 0x4d249cc5bf0b4d)) (q (w 0x20da49dc339117a 0x208249ec84d0616 0x24f649e8321062e 0x24fe39d873d0dc1) (w 0x4a4a0c52d0be1 0x1b9c37249438f9a 0x13544a3c69d128b 0x252e38a86b69293))))) (q (q (q (q (w 0x1ae24a6c24d0685 0x18bc33e46b98dce 0x254646e84d4929f 0x254e39d873d0d2d) (w 0x40e08181070025 0x1b7c083c7430da1 0x255e319868e92ab 0x18fc4acc73d0d11)) (q (w 0x255e4ab86d692b7 0x4a4aec61f1041 0x1fac00947d18fa2 0x1f1e3e3801292bf) (w 0x1ab23e1c7c30025 0x2586329834f0c5a 0x8824b1c7470c25 0x251c19c49658322))) (q (q (w 0x25a6318866492cf 0x44a34dc69b042a 0x19e2089c115001a 0x25ae34a81158e86) (w 0x1a024b6c25905f1 0x1914155896f8c66 0x13e427d861092e3 0x25d639986c692e7)) (q (w 0x25e622389778c82 0x19024bdc7430d85 0x25bc156497d929e 0x1efc009496f8c8a) (w 0x199438a87488f7f 0x260610a897f8c26 0x88a334c6350cd1 0xb2c437498383ae)))) (q (q (q (w 0xaf24c2c83b101e 0x12e41ae49878322 0x262e4bd86de9313 0x19124c6c73d0e75) (w 0x6bc0b8498f8c66 0x18cc37284d49323 0x1b9611a81708c67 0x1f3643287cd02e1)) (q (w 0x5c24c9c6a3069d 0x194a3f5c8990fd6 0x1ab4316c15f0c5a 0x17d2146c34f051a) (w 0x8ec37246538b7e 0x13ec2e189908dcb 0x26460a385f50bee 0x13d44cac4fb0b49))) (q (q (w 0x26660f08550932f 0x19ea4cdc975088d 0xab417c899d92b2 0x26862df85a4933f) (w 0xce24d1c4e30a9d 0x64411249a58d36 0x1ad63a186b4934f 0x26ae1f089a98dbe)) (q (w 0x1cf436949ad89aa 0x26c627185aa935f 0x26ce30c86151095 0x26d645185231161) (w 0x17c24dbc6f10a05 0x252c32149b98b7e 0x26da4dec3e11377 0x148c43349b78c5e)))))) (q (q (q (q (q (w 0x15b42c449bf90d6 0x187c30d884a9383 0x61c29385149387 0x271e30d881c938b) (w 0xada33ec8c10cf9 0x4d2460c1470296 0x199431889c98c86 0x199614982b68c63)) (q (w 0x1b924e5c9790269 0x199646081910cca 0x89a372c1910a29 0x23143a048c18322) (w 0x4d24e6c6130672 0x1eec00948cd919a 0x274630d88a0939f 0x274e27a84fb0b45))) (q (q (w 0x8524eac1df0445 0x248c2c546318c62 0x66e0a3819a93af 0x16242c3838b0a6d) (w 0x60c11d822493b3 0x1d2e373874a93b7 0x243409a46458c8a 0x277e30d88ae93bb)) (q (w 0x278627b84fb0be5 0x278e1c4838f0b15 0x27963fa84671009 0x279e0fc82050aa1) (w 0xbea380c7430e01 0x59c17649e98392 0x1ccc38d42ed85de 0x1c6e2ca868b05df)))) (q (q (q (w 0x13e02780550129 0x94a38bc7430e2d 0x6b40cc49eb8362 0x27be4a9833693db) (w 0x18bc39f49f18c06 0x15e2317c7310c06 0x2634397473189f2 0x1cfe49782f88e5f)) (q (w 0x24be18281f903d1 0x19244f9c7350c41 0x72c4fac15f000a 0x16c42f341cb8386) (w 0x27de23b85e68b63 0x1e0a38cc73d0e31 0x197c19c49f98592 0x27ee117865f8426))) (q (q (w 0x188631186210009 0x165a311c5ad0c01 0x7dc0f549fd8b5e 0x198639e866093ff) (w 0x27e419b4a018d12 0xb2416587929407 0x6660a38198940b 0x281e41a81c91009)) (q (w 0x28263f682cb0fe1 0x1a42505c17b042d 0x155c30246358c6a 0x28362d786028d23) (w 0x139a4fbc2cf13ed 0x1552273c14d09ea 0x153a507c05900b6 0x284630081bf0aae))))) (q (q (q (q (w 0x284e02a80570aa9 0xa9a50ac5610a9d 0x1584308499d933a 0x28661678782942f) (w 0x262250dc2630b31 0x1c5438344b7896e 0x287614d86109313 0x287e0fc81ff0445)) (q (w 0xbe2510c1ab0445 0x1cf43814a2384c6 0x6f2513c67b144b 0x18d417b4a298722) (w 0x144e0b985129457 0xa9a330c6610e05 0x155c2c2470382f6 0x28be114858a945b))) (q (q (w 0x1a8c35ec7350d79 0x28ce28c84fe9463 0x24ba357c7350d5d 0x6f2497c3050292) (w 0x1daa1c3c387070a 0xb3c4254a35845e 0x28e639986f0946f 0x141251dc43106b9)) (q (w 0x14da51ec84309b6 0x28fe2c28589036a 0x2906219839106b9 0xd72521c1ff064d) (w 0x5941784a458706 0x2926216835c948f 0x17c42fb82990ba5 0x293623685e69497)))) (q (q (q (w 0xbaa527c5190bed 0x6e429a4a518522 0x66a529c5f10bea 0xaf452ac2b9035a) (w 0x1dde3bb801294af 0x1a8a52cc2970685 0x1a8e1a7800513e6 0x27ce12d826113e9)) (q (w 0x296e306829b0ba9 0xc120b0c1610025 0x25840af4a5d84f2 0x297e0ff834292c3) (w 0x1842530c4330c21 0x13d42724a638b7e 0x5a401b835c89cb 0x185c30f884c806f))) (q (q (w 0x299e1c1837294cb 0x1312534c96709a5 0xaf2261c4c306ae 0x6b40b844c584f2) (w 0xae415e829703b6 0x168a535c279060a 0x1cfc19c4a6d886a 0x14cc23e85f08e7f)) (q (w 0x17c40dc85f494df 0x37c070801294e3 0x29d646e84d294e7 0xc040874a778262) (w 0x344098410f816a 0x29ee13c85aa94f3 0x4ca53ec73d0c7d 0x179a53fc2f912b6))))))) (q (q (q (q (q (q (w 0x16bc471c61311c6 0x2a0e47284d29503 0x122c542c9af0e89 0x185c2518a878c26) (w 0xe641cf86a29513 0xe2c1c08514873f 0x2a3627185a29517 0x29e44adc95b05f5)) (q (w 0x25f409a4a8f81de 0xcda548c2a912fb 0xf342bc4a938c32 0x151417a85988af3) (w 0x2a56126858685eb 0x135a54bc5230b15 0x1b4a54cc4471316 0x123c46486d394fa))) (q (q (w 0x1d243094a7d81fe 0x1bcc54dc7150e93 0x2a7628c858a8de7 0xb6419d85e90452) (w 0xe74078848e953f 0x161410085789543 0x1c5436a4aa38b16 0x75c0b847078e0e)) (q (w 0x2a960c981870026 0x161c553c57106b9 0x237426b4aa993c6 0x1dc1f581331557) (w 0x2abe0778130955b 0x29e4068846912f1 0x264010803c9563 0x128c2474021813a)))) (q (q (q (w 0x288651082269567 0x191630986450265 0x159c2a64ab58106 0x2ae613c85a4956f) (w 0x6ac2c5860b0af5 0x175255dc19702ca 0xabc0b885f70ad2 0x16ac14a8abb0316)) (q (w 0xe0420b85110b46 0xdcc5338353070a 0x14e255dc4e30a9e 0x17040b88abd8aca) (w 0x17d455e4abf8b92 0x10ac13882af02e2 0xd7455f85a30b4a 0x14944004abd835e))) (q (q (w 0x145c0d78197157a 0x138c3fd87bb0a1e 0x1fc45048336957b 0x1fbc3cd8a6b0616) (w 0x1b4455980ff01e2 0x1ce439e87430d2e 0x186c25185ff0e76 0x17042e28805100e)) (q (w 0x116c2d1835d0b5a 0x2af455d845706da 0xea402d85570fee 0x15542a783970756) (w 0x3427187fb0f76 0x7942e4827e9577 0x138c55d85a30b56 0x1de255ec00d0f76))))) (q (q (q (q (w 0x9642d34ac1819e 0x135c4d483da9587 0x134c252879a958b 0x17c3aa86df00c2) (w 0x19e403880770e86 0x152412c82a91522 0x117c21985a30b4e 0x2b0a33cc0cf08ba)) (q (w 0x1a042f382a90b5a 0x1b2c3a186e70e5a 0xd9423684470d86 0x38c06786790fea) (w 0xb3c55e87fd001a 0x201a33cc7ed0ef2 0xdd433c4ac38ac2 0x117233cc7f7157a))) (q (q (w 0x15940b84ac788f6 0x29c452982911593 0xafc1544acb8bea 0x1bd427f85190be6) (w 0x111c36586e70d02 0x2b3e12c87ed159b 0xd9456780d30ef1 0x2b2c22f847b0fea)) (q (w 0x17042d185a709b2 0x1ff43f687fb0f76 0x2b0e5618800959f 0x235c2694ad18c2a) (w 0x279406e84470d8e 0x126c3fa849d06ca 0x20145688679098e 0x1fb455e87fd159e)))) (q (q (q (w 0x235e30b8ac28cf3 0x4c2567c45f11cd 0x2b2c2d34aab9556 0x4c2569c5c108f6) (w 0x2b5e5608ad5921a 0x117c3bc80d31599 0x17042d382591596 0x1fb43fe87fb0f76)) (q (w 0x25e64bc8130959b 0x19e40748ad70fd9 0x1fd41b28acc95af 0x2b5c568880515a6) (w 0x19e402c855509b2 0x1fec3dd8abd0ffa 0x17045468ad28cf3 0x1e6c030805e957b))) (q (q (w 0x4cc252875500e2 0x24342a48a83155a 0x10cc3f785a301fe 0x1fec3dd845d14d6) (w 0x2972535c4c70fee 0x117c5354acd83ca 0x3fc09880c708ba 0x1fdc566890d0fde)) (q (w 0x29ae33c8375098e 0x62c569c5270a21 0x17140b8857b15af 0x2aec2d181dd0b92) (w 0xd5c3fd87bb09c6 0x2b661f484d69577 0x1ab43a1834f0dbe 0x2a0c34987410942)))))) (q (q (q (q (q (w 0x324002862b0c26 0x117422f8779019a 0x1fe43dc87f3018e 0x2b6e26387f70836) (w 0x2b5256ec47709a5 0xdd453580e915b6 0x29ae33c8abb007e 0x2b0e54184a31585)) (q (w 0x2b2c218849b0991 0x1fec3dd85c10b4e 0x2b6e33c8abb14d6 0x2a0a56fc4830991) (w 0x1fdc24d8ae1893a 0x2b6c4f28adf15c7 0x2ac43bc4adb94d6 0x2aec3fe836501d2))) (q (q (w 0x19e453587f515b6 0x1d14309467991ae 0x1cec535c73d0e8b 0x2b5256dc6011577) (w 0x2b4456d4ae581fe 0x17042e28805100e 0x19e42a385a30b5a 0x1c44ee46798aae)) (q (w 0x184c3a586ca95cf 0xd94574c4470e97 0x117c3bc80d315d7 0x1fd42718acb0ffa) (w 0x170455e85a30b4e 0xc12576c7bb0ff6 0x3a448e85ab0a92 0x243446481310fde)))) (q (q (q (w 0x19e426387f71582 0x27945618ae29583 0x1cf437084d295c7 0x12cc541473b8e76) (w 0x1fdc081879b0e7b 0x201c3dd89e515be 0x2b8c05a85a70b8a 0x1eec33c80131582)) (q (w 0x7f40f3410395da 0x2b8e2d58555123a 0x29cc576c37508b9 0x11b4365844694e7) (w 0x31c48587790dce 0x1eec009827b0176 0x2bbc0578a5695df 0x201453987f506ca))) (q (q (w 0x169c21985c1086e 0x235c08187ed04f6 0x4c57184e30ffa 0x266a081c7bb0cf2) (w 0x184c3a389e501ba 0x1ff456087f506ca 0x1eec009827b0fda 0x16ac2e0880515a2)) (q (w 0x19e408185470b46 0x145c0d78abe886f 0x10dc26383730a1e 0x40c2a385a3075a) (w 0xd5c3fd87bb0cf2 0x10de18b879a8207 0x19e625184a5100e 0x1fdc24d80e91561))))) (q (q (q (q (w 0x1de43fa836515be 0x2af42d38acb0862 0x1ff43fd87bb0b82 0x29ce06887789337) (w 0x1de255ecac30fed 0x131c55e8ac188ee 0x2b0e55d85fe957b 0x1ab41a74adf8946)) (q (w 0x15940c481708d5b 0xafc40080c70576 0x1cb436385e7088e 0x1d043a387430e66) (w 0x1eec2d685c90c26 0x29cc2234ae38ff6 0x184c3a387330d8e 0x2bbe23687788d8f))) (q (q (w 0x2af43fa83650d8e 0x266e3fe899b100a 0x201255ec3570759 0x2b8e2d185c115c6) (w 0x2824259830b0f35 0x1cb439c85e70c0e 0x37422386c30e86 0x279457187ed04fe)) (q (w 0x2af426387f506ca 0x17042e28805100e 0x168c2d585ad0b92 0x1eec3fe899b0a8e) (w 0x40c00480070aae 0x15ec0c68ad28c0f 0xbc28846c382e2 0x1b0c0b28abf0a1e)))) (q (q (q (w 0x138c2d185c90b8a 0x235c30346c386ae 0x1fec3dd81030d86 0x181e37984fe8207) (w 0x1b0e5388ac914a5 0x1812379c92d0be9 0x34c54c48d792a6 0x266e234877892a7)) (q (w 0x2ba2504c6e70d95 0x79448e4abd81ba 0x2b261f283da957f 0x184c17e86350e99) (w 0x1ba434f8a9295a7 0x1a0e350868295c7 0x1a8630982a90e9a 0x17d2578c8e5099d))) (q (q (w 0xb942fb4af38522 0x294c22f84d295eb 0x1d043a186df0ff6 0xd943634af78c26) (w 0x66a57cc45f0d8f 0xadc15c8afb8056 0xae40b38afa95fb 0x158c4004afb856e)) (q (w 0x40e3fd810306ba 0x4c257fc45f099d 0x23c42f44b0181ba 0x2c1616c87789607) (w 0xaea577caef0885 0x1d2c5774b078362 0x13643034aef900a 0x17c456585190b4a)))))))) (q (q (q (q (q (q (q (w 0x1d2e3a584429597 0x1eec1b28acb15dd 0x1fd4217842b07ee 0x20042b1835d081a) (w 0x2b2e3fe81030ff6 0x1fc42fa82e70d85 0x2b2c5688619100a 0x201c1ae842b085e)) (q (w 0x1eec40085610ac6 0xae2361c1030ff6 0x6b42fb4acb8166 0x2bbe295851115a3) (w 0x1442584c1e70aa9 0x9c42d24b0b8316 0x1a9c1a74b0d8b86 0x144401783728d4f))) (q (q (w 0x23dc28b4b0f8a1e 0x29ac34448f78a1e 0x17c2535c2fb0d13 0xeb45844b118a46) (w 0xdcc0cb85169613 0x9c41398b09000e 0x138c587852702e2 0x103c206842f0b4a)) (q (w 0x20042b2856306ba 0x138c08187fb0f76 0xe5c2a841038d86 0x17bc15c46c3837e) (w 0xbf607f82fc9613 0x2c4e3a186df09a9 0x1d0258ac35f08b9 0x128c589c6131626)))) (q (q (q (w 0x2c6622f8a82962f 0x6bc29a4b1b893a 0x2c7e2d68602963b 0x2c862e182710b4d) (w 0x133a591c0ff091d 0xd3a4c5c4471316 0x13642d146ab8d56 0x16ac14a85d4964b)) (q (w 0xd943034b278b46 0x2cae1f685889653 0x13fc28281a30a41 0x16142978170965b) (w 0xf0c1e4829313ce 0x2cbe2df8a630b4e 0x2a0a379c45f0de5 0x201c598c4a30c2e))) (q (q (w 0x40c1ae8801165e 0x1352599c7bb0ff6 0xfac03b83df1352 0x15443aa83971353) (w 0x14bc0b881f70492 0x1fec3dd85850b12 0x170c57985a6966b 0x117c58b83e5166a)) (q (w 0x201c25186171666 0x40c1ae8801165e 0x2c5a579c7bb0ff6 0x1fba599c8050c36) (w 0x10de07f80f1086e 0x1dc59988070c8a 0xfb43aa88050c36 0x40c5798a3f07ca))))) (q (q (q (q (w 0x2bce40087fb06ba 0x1614303c5190c0d 0x1c5432181329667 0x1dc1f087158d6e) (w 0x126c3aa80e9166f 0x2ccc1f283c907da 0x131c3fa83650c2e 0x1fec3dd8b2f100e)) (q (w 0x2cbe1d3854d09b2 0x135a518ca31069d 0xd943aa80771356 0xf941f684670c36) (w 0x20142638a3f0fea 0x200457987f7165e 0x1ff408187fb06ba 0x2bce19c87f09357))) (q (q (w 0x2c5a36bc6e70dad 0x128c59a8b2f87ca 0xa443fd8a530206 0x17042d3847b0bea) (w 0xdd45634b339356 0xeb453e8007018e 0xc544f387ef072e 0xd5c0818a63093a)) (q (w 0x17d414881710906 0x170423d8a710b4e 0x2b1e3fd87bb1356 0x2b1c40386171665) (w 0x128c2e08af6958f 0x9cc13a86f295ef 0x7dc0b88a831642 0xf942c285890a5e)))) (q (q (q (w 0x169c3fd87bb162e 0xf9457f42758946 0x13fc28c85850be2 0x1d0c39986df0de2) (w 0x2a0c21e87410e8e 0xe5c25186131512 0x40c57b82750aa2 0x26ac2e085a309b2)) (q (w 0x9d63fe8ac70fea 0x123c19b88c50da1 0x1fbc1cb87f101ea 0xafc18a89e7063e) (w 0x29c42fa879b02e2 0x127421884bb0526 0x1eec13a880714c6 0x17042d381030ff6))) (q (q (w 0xc7c3f842759356 0xa4c53881710c3e 0x185c4038a630862 0x17042d387fb0f76) (w 0x1bc60688a988da3 0x1b9c2c286f51465 0x111c54c86cb07ca 0x1b2e22f877901a2)) (q (w 0x200436586070be1 0x1fdc26387f506ca 0x168c26c86d104ea 0x26ac3fe81030b82) (w 0x181e57184d284eb 0x153c2a6805d0759 0x1b4658287f08d97 0x201a344c68905f1)))))) (q (q (q (q (q (w 0x1bce24e84a30c22 0x13fc26b88e10ddd 0x1bbe3fe85870a32 0x9c4399c0dd0fd9) (w 0x93c12481711532 0x28fc1f283f10dde 0x1eec1b289e51002 0x186c3fe83570ff6)) (q (w 0x13642d387f5100a 0x40c4d582750b46 0x1ade54d86b68e83 0x1d0e2a683971589) (w 0x1bbc127824902e1 0xf941f8874309b2 0x1eec1b28801147e 0x17244f287fd0ff6))) (q (q (w 0x201430d87f50e82 0x9d408189ab06ae 0x184424e8b128b93 0x28fc1f28b17100e) (w 0x201430d87fb1002 0x20045978a3e8ddf 0x1fdc37785c5100e 0x201430d85c9098e)) (q (w 0x40c3fd89ab04ea 0x184c542848c84eb 0x1bbe28c85868b93 0x79a3a0c36507b5) (w 0x1743a1c2ff03f2 0x15343dd89a30b56 0x9d613a810309c6 0x27723a3c5230b09)))) (q (q (q (w 0x1dc09947bb80ee 0xae401582b6918b 0x2456063891491c3 0x13924d5c2e30be9) (w 0x52c14244e5829a 0x65e0a38196850b 0x174a2e8c4fb0ba1 0x53427445d389f6)) (q (w 0xa0e0a5828289d3 0x7aa0f3c14903cd 0x5240f441eb8292 0x6760a3819c83d3) (w 0x9fa140c14b0501 0x13ec490427f8296 0x175627d85d49243 0x14d22bbc4f90aed))) (q (q (w 0x13dc29c453589ee 0x15ee27c857a8a73 0x14da2bac4f90ae9 0x52c496453789ee) (w 0x27b60a389ec925b 0x27fa519c4fb1481 0x10d452d49ff8292 0x1d0e0a587429483)) (q (w 0x147a0e8c14103a1 0x13cc2dd451f89de 0x296e30f84d68b77 0x74a1d2c3470749) (w 0x13bc29041d38282 0x16f627985bc8a43 0x9aa2dcc4f30b71 0x50c134426b8286))))) (q (q (q (q (w 0x99e0a1826684d3 0x157a0bfc13f02fd 0x13c42ae455f89e2 0x102e1a4840a89e3) (w 0x1022203c349080d 0x5040e744098692 0x4fe09f8180839f 0x13720c0c14509bd)) (q (w 0x51427044dd828a 0x138630d89f689bf 0x19922aec1430ce1 0x5245524665867a) (w 0x72e0a081ca8ce3 0x29a21cfc347073d 0x11a44a949f78c3e 0x18a6314800492a7))) (q (q (w 0x12315c62b0009 0x189c00246258c4a 0x189e324815e800b 0x57a324c64b02bd) (w 0x193c0af464b8c9a 0x57e328815e8c9b 0xd3a327c6a5069d 0x1d34309434f8d52)) (q (w 0x18ee373863a8c27 0x1922328c7350cad 0x1cdc32746498e6e 0x189639586248c9f) (w 0x1a9a325c72b0c95 0x1c4c00246578e56 0x1936389864c800b 0x18a21a7c713069d)))) (q (q (q (w 0x1b7435546298dba 0x1976349865c8d4b 0x1a1233bc6930ced 0x1a4c31546858d26) (w 0x51e0a380128c57 0x4a0a6c14d0025 0x52c00941498292 0x58e0b180128297)) (q (w 0x4a349c7c90025 0x1f5c00946a78faa 0x1aae3f180128d53 0x4a36ec7df0025) (w 0x1f9c00946e78f32 0x1cae3ed80128e27 0x5c2009c7530025 0x3c0b8400b8016))) (q (q (w 0x460088170801f 0x13720b8c34b0301 0xd2c26f41818696 0x5c6276817089bb) (w 0x13720c0c4ed0301 0x13d427444dd89da 0x13a627d8a4089bf 0x1d0239ac617162d)) (q (w 0x14dc2c54737873a 0x1d36398820102ca 0xac44964753947e 0x1f2605c85a48f33) (w 0x1f56007800b0295 0x1f262d187c9082d 0x1f5e07f839d0921 0x2a1a3edc9af0e89))))))) (q (q (q (q (q (q (w 0xf342c447df873a 0x146c28e89608fc7 0x1f9e31b86948a37 0x290631b87390c05) (w 0x4ca534c69f0671 0x18a433a4a858da6 0x2a6e03b8134950f 0x29b2552c56d147d)) (q (w 0x10bc2d54a6d885a 0x1b5c5504ac58b4a 0x8043984ac79216 0x1242571c5850b16) (w 0x8142bb4af78da6 0x36c06b862a8aef 0x17045884aff826a 0xd9c1b086a2960b))) (q (q (w 0x2cce2548aa0965f 0xcea59ac4d90a7d 0x235c19c4b398fce 0x2cee059841691af) (w 0x244259ec6b707bd 0x2c4e7491187ee 0x169a4e7c00f0022 0x2d0612c8b3f87ee)) (q (w 0x1dc38586470269 0x62c1784b438a7e 0xf7a5a2c4c50572 0x2d1e03b87158e2a) (w 0x29e25a4c2cf11c5 0x1f6c2474b4b81e2 0x17cc28482b68fb7 0x2a8e2918aa2969b)))) (q (q (q (w 0x235a47ac25911e9 0x16142c585570452 0x6ac15b48d78a46 0x1de40748a78969f) (w 0x1cc1b483e096a3 0x2d4e202839e80e7 0x17fa5aac35f07b5 0x1a7c19b4b578aae)) (q (w 0x2d6e3f38a9296b3 0x1fec17382e9139d 0x2d7e3f3833696bb 0x2d8630285570b11) (w 0x2b52097c977025d 0x7f42bd4b63818e 0x9c0a34b658aaa 0x18be31785e696cf))) (q (q (w 0x1b2a5b4c6a50df9 0x1a943874b6b8ac2 0x1dc322470f89e2 0x192437d851e96db) (w 0x233c34a8a9e96df 0x18425b8c6410c7a 0x2dce2e585778aee 0x2c3a5bac5cb0c21)) (q (w 0x15942c34b778a46 0xafc2d685f496f3 0x12a42464b7b8c06 0xa6c2e84b7d81e2) (w 0x10dc24745d18c22 0x2dfe1e1854c886f 0x157a5c0c07107c5 0x1b425c1c53f03e2))))) (q (q (q (q (w 0x1fec4e746d18642 0xc6c4fb87f0939f 0x149c11481ff139e 0x18441e485850b12) (w 0x28c42044b858ada 0x122c1ea84ce8813 0x25d44d789450886 0x2e1e4b187451216)) (q (w 0x147a5c4c07f0d45 0x1fc25c5c5e30352 0x12f41ae4b8d866e 0xe5c24544bb8976) (w 0x138c1fb8b8f8a9a 0x10c45304b9184ea 0x2894592853e94c3 0x273a592c39d0e8a))) (q (q (w 0xbd42484b938492 0xdb4292850e85eb 0x2e5e03f862a972b 0x2e665418ac11009) (w 0x1b2a5cdc36d0a1d 0xe2c2c34b9d86a2 0xcec3f84b9f8b12 0x2e8e11482511743)) (q (w 0x120c2718b9d1721 0x2e76128858a9723 0xd742ff856d100d 0x155c3fd841b0842) (w 0x2e9e2718b26974b 0x1884247804307c5 0x111c282801d073e 0x1a944c986eb09ba)))) (q (q (q (w 0x1ae44a284cf07ce 0x242c4ba8a39135e 0xfe420089630e8a 0x2ea63fe8365170e) (w 0xd9c223801707c5 0x2eae271854c86cf 0x2eb62f4828f0b75 0x2ebe2e2840d0b45)) (q (w 0x2e325d6cbad0bc5 0x184c34f88070642 0x201c252879b0da2 0x1b465cc88050946) (w 0xede1dd83b707b5 0xf6c02380170c55 0x1b1c3fa4b9987c2 0x16ec47146c793ca))) (q (q (w 0x2eb428f81550352 0x193c35286fb0e4e 0x143a0aac963119e 0x14941af83d5166a) (w 0x106c20f835d0886 0x1fcc3fc87fb02aa 0x28944b189750ffa 0x94457941558e8a)) (q (w 0x16442a045bb8452 0xb5c11881ef05ee 0xc6c3f787f10672 0x178c2f489cf0622) (w 0x16ec2c585190a4e 0x1fcc3fc864f0cda 0xd7c28742d78eaa 0x107c1ae84430a4a)))))) (q (q (q (q (q (w 0x163c26f82d70836 0x15842b687ff02aa 0x1ff43fd85fb0ade 0x25d430986350d3e) (w 0x1d145128963119e 0x234a0aac3e50aae 0x14945718ba71222 0x102a16bc35106a6)) (q (w 0x107e2218447014a 0x40c3ff853f07aa 0x1fec401817105ae 0xb5e1f285570ffa) (w 0xb5c2d78b8b1501 0x264c37d86eb0d7a 0x201c255864f0d4a 0xfa41f383eb02aa))) (q (q (w 0x1b4440287f30ff2 0x25d436389e50fea 0x1d145128963119e 0x102c5cc86c082ab) (w 0xb5e2218447014a 0x1646081852511a5 0x25144f2815509ad 0x14fc3ff41559216)) (q (w 0x107c1af83d50b22 0x264c37586bd02e2 0x1fcc3fc83e90d4a 0x164640185570ffa) (w 0xfac3aa85bb0b11 0x135c309869f07ca 0x5544f2890b128a 0x16ee518841e82ab)))) (q (q (q (w 0x1fec1ae840f04e9 0x19b60ff85868bd3 0x12d632b86db0969 0x200232bc3f70b45) (w 0x2ac203415582aa 0x1532363c5950b26 0xd0a36dc563074e 0xe92488c13704a2)) (q (w 0x27961f083db008e 0x1b44518c4c70fed 0x180a0aaca8302aa 0x251c26946d18e76) (w 0x2d64374473b866e 0x20145608154966b 0x2b0603d862a82ab 0x14425acc39707bd))) (q (q (w 0x2bea5c5c517070a 0x134a57dc5d51242 0x241450b4ba78966 0x1ec35149058ac2) (w 0x2eac1e186ca975b 0xa4c1414bb189c6 0x25440984283860a 0xe241c789349767)) (q (w 0x2ede07f8490976b 0x110a5dcc3650885 0x17743014bbb87ee 0x15340ed857a977b) (w 0x14945714bbf8aaa 0x26bc5be4bc186a2 0x15b42e84bc38c7e 0x2f162d688e28ba3))))) (q (q (q (q (w 0x135a5e3c279056d 0xafc19b4bc99336 0x2f362d685f29797 0x263419b8603057e) (w 0x135437486e10d3e 0x235e29188d707ca 0x2e7c54a822915e5 0x7e41ae89cf0a5a)) (q (w 0x153c2e585cd074e 0x1fec2b08a170a9a 0x20042968934979f 0x17f429f4bd187ca) (w 0x2f4e12885888bfb 0x1444287802f032d 0xaec148828497ab 0x117c2fa4bd7857a))) (q (q (w 0xcdc54182bf17b3 0xafc5d1858c97b7 0x2e8e2f885f70c12 0x2e8a5eec2bf0675) (w 0x117c40087550a5a 0x135454183e507d6 0x242c4a28155093a 0xfc25d1c6130d3e)) (q (w 0x161c2c281b11726 0x2f8622f84d697bf 0x2f8e20180d70891 0x2eb25f2c52d06b9) (w 0xf8c1fd83e907ce 0xd9c5f1844307b6 0x11ec1ae436786ca 0x14a45cd4bad88fa)))) (q (q (q (w 0x14541af8ab09737 0x126c0d680e90ef2 0x2f7c2b28547139e 0xd4c1ab842f161e) (w 0x2c4452585f70b9e 0x2f9e3fa87fb0a46 0x2fa62558461099d 0x1fb418482630fdd)) (q (w 0x20025f5c2e316ba 0x1fdc263815517ce 0x143c1c18b0e97cf 0x1fc434f8bdc97db) (w 0x10cc12886e90be6 0xe2447d83f109ae 0x161c2c2822907ca 0x5543fd83a70a8e))) (q (q (w 0x3a45554bdd88be 0x2fac2f94bef8936 0x166452d85ad0fe2 0x25d438c86e30b26) (w 0x2fbc1fb84450d8a 0x200c26387f514e6 0x2bca362c52308be 0x8a412886e38d3e)) (q (w 0xfac54b87550c26 0x13645ee86c507ca 0x131c0aa852317da 0x1b163fb8be71002) (w 0xf8c230807b1711 0xfa41b28be306ce 0x1acc1d2436787ce 0xf5c099804b15fe))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc3fc83e706ce 0x131c3fa853b0f72 0x12bc26a4a738fee 0x1fc31286b113ca) (w 0x1fcc53983e100f6 0xd945f1853b0f72 0x25143fb84c70fea 0x242c4ba894b131e)) (q (w 0x18963fe89630e92 0x1ac640388030d8a 0x1d5412888d70fe1 0x201c1f283eb0b16) (w 0x1b160aa8523093a 0x148c58884351495 0xafc5ae8ba094e7 0x16b44f185f30452))) (q (q (w 0xf342b285ff06ba 0x10c424e87fb0aae 0x10c41e488b895e7 0x22e457985849173) (w 0x1ba4370869f131a 0x1b14539845f099e 0x127440387fb0a46 0x14b452546c582aa)) (q (w 0x1b144004a7386a6 0x200c40386b10c4a 0x7fc0d889ce8c4b 0x148c2c385cd0bee) (w 0x273a358c561142e 0x1ac440046c5852e 0x159c1ae4af382aa 0x2a5437186e89713)))) (q (q (q (w 0x7fc1f289cf09ae 0x161c2c285cd0452 0x117c2b08a170a46 0x55457988010dc7) (w 0x1a7c5e7880095e7 0x55457984e70c26 0x1fc2579c6250fee 0x6c419d89cf048e)) (q (w 0x2e8615f8b9f0452 0x2bcc5d1cba3096d 0x18963fb87fb0c4a 0x148c53984c7161d) (w 0x2bce0aa87fb1002 0x2f3e29184c717d9 0x200426f8af302aa 0x2f7c2ab860097bb))) (q (q (w 0x17dc1ab85cf0b5a 0x29cc4038a4b0be2 0x131c3fa4be78ff6 0x146427f836517d7) (w 0x1ce426d815517ce 0x1ff44b18a390c6e 0x2f9e3ff880317ba 0xd941ea85fd0d8d)) (q (w 0x264c37e86bd165a 0xfa41f384ab0d4a 0x1b7c26d84d71506 0x258c1778a390c6e) (w 0x2f9c22f8745144a 0x201c5ee87fd1002 0x5542eb87f30ff2 0x18943ff87f71006))))) (q (q (q (q (w 0x131c5d08b0e8bfb 0x17dc2e689cf0ade 0x1b1e2918b1115de 0x282435c836707b5) (w 0x2d4424d436786ca 0x164c1fb8367072e 0x13fc28c85f10b5a 0x1ee43f987f906ca)) (q (w 0x242c0aa8beb131e 0x136c4b182ef1472 0x1a540aa86c70ffa 0x137c2fe88010c6e) (w 0x200c3fb86250ffe 0x173416f85f28bfb 0x5545e788008d8f 0x5fc314865496a3))) (q (q (w 0x111c1d081a3003a 0x13fc2828be3157a 0x1fcc3fc836506ce 0x7650484db0f72) (w 0x242c4b18a3917d6 0x17f422f8b510ffa 0x1ffc26f87f71006 0x137c579417f8c4a)) (q (w 0x1a9437e8b2c8347 0x741cd846508c2 0x1fcc3fc836506ce 0x28e45f584db0f72) (w 0x68c3fe890b12c6 0x1ffc40181550bae 0x5fc5d1849d1632 0x763fb87fb0c4a)))) (q (q (q (w 0x1fb20bfc3a7156d 0x273c172877912a6 0x258c17785928347 0xd5c5ab8bde86cf) (w 0x292c2fb85ad0b9e 0x201c3fd85231622 0x128c3fd8a731576 0xe860aa801d100e)) (q (w 0x11722fec2df0be9 0xe84400462587ee 0xd5c34886ca8743 0x7431b87390906) (w 0x1fc45bd833a92a7 0x158c2c4822904a2 0x128c3fd895306ba 0x18dc39c869507ca))) (q (q (w 0x2c5c1f587551002 0x2004539801d02aa 0x5543fd83a109ce 0x2bbc4e743a1900e) (w 0x13544a38ba092a7 0x17341f283c917be 0x2c442c2849d0bee 0x5542b086b10a46)) (q (w 0x2bd2358c3a11002 0x6c42fb49478a56 0x2ade2b0852f0b0e 0x273a55ec2e91719) (w 0x162450b81f70b9a 0x1b2c2a783c10786 0x20042b08ab70a9a 0x5541d086b109ce)))))) (q (q (q (q (q (w 0x1cca1d0c01d0906 0x156435146b185ca 0x14fc1b483630092 0x1ff426d84ff0a8a) (w 0x289455988010a46 0xff420286d71472 0x1f7c48589630e8a 0x5543dc87f30ff2)) (q (w 0x128c3ff839d1006 0x2002399c519003a 0x173c2ff855717be 0x17dc1a983570b5a) (w 0x18dc39c8a4b0be2 0x7425181550ff6 0x1cce1d088070e66 0x273a319c3e50c65))) (q (q (w 0x12943cd8323064a 0x292e29188008f37 0x10143154af382aa 0x1ab43f782f5039a) (w 0x1fe4250849f0cf2 0xbd62a287b90fe6 0x18a432d80ff039d 0x1f7c24784050092)) (q (w 0xda41b181f105ea 0x136c27f85450a7e 0xbbc5128af30ffa 0x258c3a286d71472) (w 0x200c3dc87f31216 0x741d087ff073a 0x15bc4a941cf8a32 0xf945aa41f19002)))) (q (q (q (w 0x7c440085850a1e 0x2e320f8c5f10b9a 0x165413187ed05c6 0x17c42fb85ad057e) (w 0x1ff426d86790fde 0x1a5435c82ef03e2 0x200c31b890b12c6 0xe843ff839d09be)) (q (w 0x73c0aa8733003a 0x242c36b8436839f 0x741d087ff073a 0x2d4a0e7c733039e) (w 0x117c59841f187fa 0xff600e81cf0743 0x200449a88b90dc5 0x2bcc0e781550ff6))) (q (q (w 0x200221bc3fd100e 0x299a33cc3e5126a 0x114428746e3805a 0x10dc26f8bed0e67) (w 0x134a21bc1cf15e6 0x1fec5d685670de6 0x7431b86df08be 0x73c1fe88070bd6)) (q (w 0xffc5dc46f382aa 0xd8c17a84d28fdf 0xe7426d84ff06d2 0x1b7c28c86f30ffe) (w 0xbbc51c86d70c6e 0x1fd43a28a2512c6 0x1ff44858a090fde 0x200c00e845f086e))))) (q (q (q (q (w 0x19e426b46f3839e 0x18dc36f83fd100e 0xff637981cf08be 0xbd20e7cb19039d) (w 0x136c1ce836906c6 0xfa400c82f48cf3 0x19e41ed83e30a0a 0x1ffc1ce84db039e)) (q (w 0x28e41778a2507fa 0x258c3a286b90dae 0x7421b87fd1216 0xbbc4b1401d9006) (w 0x2fb42268274839f 0xbd646984e30706 0x16221fecb090b49 0x170c2fe443787ca))) (q (q (w 0x16241248754889b 0x298a33cc3e507d6 0x1bce29481031762 0x1fec08184b714c5) (w 0x254e1c48bc08fdf 0x11fa584c0cf0261 0xddc5d44b5186a2 0x1fe429d827505ea)) (q (w 0x742c787b90fe6 0xdde22f8b8707ee 0x15325a9c3a11461 0x1b2447484ff09b2) (w 0x2eac3fe83650886 0x40c2f483f7074e 0x168a2f4c7f704ea 0x1ff427283651776)))) (q (q (q (w 0x2824400852316ab 0xe3c2f585e91216 0xe8422f81550a32 0x17a65a987f5003a) (w 0x2d5e2e182730b4d 0x7417a8af90ff9 0x2be62f48b530fea 0x12ac1ea8ba50885)) (q (w 0x16142ab85910a7e 0x13645f083e507ce 0x163c3fe895317da 0x1ffc40387f508be) (w 0x2e1e5f482d692a7 0xf9c54184ab0b75 0x254c1b28b8707d2 0x1ae45048a251002))) (q (q (w 0x242c3a286df0e72 0x1fd42f48af90c6e 0x1fe440383a116a6 0x742c787b90fe6) (w 0x2b8453143a188be 0x117c3fd8bad0ace 0x17a600e83a102aa 0x1b2426c88e909fd)) (q (w 0xd9405c84430b4a 0x1ff41fb842b082e 0x14641c786f304ea 0x1bce3fa85bf08be) (w 0xddc24e8a171001 0xe840aa85bf0de6 0x120c2f487f5003a 0x1acc1a689e486ef))))))) (q (q (q (q (q (q (w 0x1ad44bd8b9905ae 0x133c4c586df0196 0x15a414b81a28197 0xd94065849d14c6) (w 0x1de42f982f50ffa 0x1fdc3f7838f17a2 0x14ec2f487f506ee 0x117c2c787b90fe6)) (q (w 0x741d081550b7e 0x117c5c288008197 0x741d081550b7e 0xbd655e879a8347) (w 0x2bcc2f982bf0346 0x741d081550b7e 0x168a0d1c6370d2a 0x2eb40d184e50896))) (q (q (w 0xe840aa85bf0ff6 0x2c920d1c0cb003a 0xfdc1f28801145a 0x16fc22f87df099e) (w 0x1b7c00e83a102aa 0x2bcc06587ff0c6e 0x2bcc2f982bf05ea 0x741d081550b7e)) (q (w 0x1fd45aa86370d2a 0x117c4858a090346 0x741d081550b7e 0x2d0422241a38196) (w 0x1a5408a897b0552 0x1ac417287ed066e 0xa5c5ae89cf0fe2 0x81452585f3057e)))) (q (q (q (w 0x117c58c849d14c6 0x1fdc26387f50b7e 0x55400e83a10346 0x168c1fb874a85eb) (w 0xbd43fe84e506ca 0x68c3fb84c70fea 0x117c1d085bf0196 0x28b2065c155003a)) (q (w 0x1ce426785ff07ca 0x18dc0d1c4a30dbe 0x20042918b110b5a 0xf6a17ac0cb02aa) (w 0x2a420483e906f2 0x1f7c2ac8ab3083a 0x155c5c887ff073a 0x1b5c2f885ad0bfe))) (q (q (w 0x18dc48587390d72 0x742c787f30ff2 0xbd425180cb02aa 0x195c3ef42f595e6) (w 0x13521a6c7ff09ca 0x153426c84ff07aa 0x40c1fb848b072e 0x2004296834d04ea)) (q (w 0x1b7c2518155003a 0x28e448586d70c6e 0x201c17a87fd12c6 0x166c5c741038a32) (w 0x2c5a13ac27507ee 0x1074054840907d2 0x1ffc1ce87df1566 0x14b41ae83b304ea))))) (q (q (q (q (w 0x17042ff85571002 0x1fe43fd81030b5a 0x55400e858f0fe6 0x1b5c31b87390946) (w 0x40e4038b311216 0x170c2518ba104e9 0x102217ac01d02aa 0x133c1ed841d06f2)) (q (w 0x1d540d88b9286ef 0xddc1f283eb0b1a 0x1f7c2ac8ab30152 0x200417a87ff073a) (w 0x16b42e185ff0aae 0x1b5c08185f10bee 0x1a5436f87390d72 0x1fcc3fc86371216))) (q (q (w 0x32c0aa801d0b1e 0x1a92081c8070946 0x122c23284610732 0x168c37583f70886) (w 0x13642c7853b09ba 0x10c00c86a286ef 0xfe420083e907ce 0x1f7c39b8ab307c6)) (q (w 0x1b5c35c84a3073a 0x9d200cc3651216 0x17fc2ab88010a5a 0x643ff83770b5a) (w 0x28e41b284ff0a06 0x1ff439c8a090dae 0x2bcc31b890b12c6 0x1ee43f987f90a32)))) (q (q (q (w 0x662518155003a 0x10e06585f102a9 0x5542fb82f51001 0x17fc2ab86950196) (w 0x1ce400c80430b5a 0x242c36b84a30c6e 0x161421e8ac884eb 0x1ce42ff85570346)) (q (w 0xe743ef88010946 0x10c2d682750ffe 0x128c31b890b0d72 0x6640381030032) (w 0x266c26940439462 0x10c3fa86370dbe 0x1fcc4cd82d68087 0x201c255858f0f72))) (q (q (w 0x1fd429187fd06ca 0x1ae45048043098e 0x7400c87f71216 0x16ea081c1551002) (w 0xd9408183e90996 0x1fe440085230ffa 0x242c504858f0fe6 0x1fd440384af0956)) (q (w 0x1fdc0aa8043098e 0x2f22081c01d0032 0x131c3fa86370dbe 0x16120d1c0190fee) (w 0x1afc20f83650b22 0xf941f484cb069e 0x1fd408188010346 0x289425584af098e)))))) (q (q (q (q (q (w 0x242c3a280431412 0x201c2c787f30ff2 0x6600e80190fee 0x17c440085230699) (w 0x6400e80cb0b7e 0x19e4362404382aa 0x15b453141038ac2 0x103c25b81a386ba)) (q (w 0x9d402187f684eb 0x135408184e50b46 0x2004291852d11ca 0x17d42f88a710ff6) (w 0x7406580190b7e 0x814362404382aa 0x17d4021849d14c6 0x32c00c85bf14e2))) (q (q (w 0x2bf200cc155003a 0x6d429a401d84f2 0x32e2b1835c8087 0x1622081c5cf0be9) (w 0xd720aac5650492 0x2dd41ae42d796e6 0x4e41a142f5896e 0xdde46c84d2869b)) (q (w 0xe6618f831b139d 0x14021d0c3530981 0x4d21eac51d02ee 0x1c9c2dc43f981ba) (w 0xf0c51d44018d4a 0x147632388c8887b 0x164620685c10b45 0x15845da8a6106b9)))) (q (q (q (w 0x173e1e2874c8b77 0x28fa2f4c29304fd 0x149c54a45cf8b9e 0x19e613e83048caf) (w 0x1232358c3c31491 0x19cc13346c5950a 0x19ce12c85a484cf 0x23da379c42b0831)) (q (w 0x174239bc50f071e 0xffc22245d186ae 0x1d364ab82fa8e97 0xe623aac259056d) (w 0x9341cc47798a5e 0x187c3f887790b16 0x201c400861b100a 0x2a541cc479b8c2e))) (q (q (w 0x2d7421985f28733 0xe642b6856f06ba 0x1fc43fd83890ef2 0x200430d88050c3e) (w 0x1e6e3cd8617100e 0x15bc5ae860b0bf1 0x1fc43cd87790732 0x200430d88050c3e)) (q (w 0x17ca1ccc617100e 0x9345ae89cf0b9a 0x22e42f84779848e 0x33c548479b8c22) (w 0x1c2635c87088f73 0x1fbe0788a851541 0x17ac30847f980ee 0x17da3fec56d0b0a))))) (q (q (q (q (w 0x18a439347ff85d2 0x661cc8018900b 0x17cc1ccc4330ba5 0x236607a848c900f) (w 0x254e01580b3028d 0xa324abc4770ef5 0x6940f983bf084e 0x181a0f9c11d0236)) (q (w 0xb6440e428d8966 0x181e0f08304884f 0xce24c5c6b507c1 0x88a4a4c4a31292) (w 0x11dc40e499b837e 0x28c623b8a82945b 0x1cee23b82d90e75 0x28ee07b80fb0c55))) (q (q (w 0x180a169c2d3066d 0x189a524c337051e 0xcda525c22b045a 0xfb44e04a6185a2) (w 0x8ac116815e9383 0x2a461498304950b 0x2054008800f0f7d 0x2b261218220957b)) (q (w 0x168a55ec00b1579 0x892570c4330856 0x3443bd4af3810e 0x2c5e122822295f3) (w 0x89a592c2390445 0x272a4ffc22513fe 0x91411249cb81a2 0x2d560c3851096a7)))) (q (q (q (w 0x2cea5aec557086d 0xf141d64b3b8856 0x2af25b9c5550a9e 0x187c4854815902a) (w 0x6ec1c98020957b 0x6bc0ce4b75813a 0x2eac2718b64970b 0x2e1e1c7835c96cb)) (q (w 0x2e3613985c30b49 0x16225c7c1870441 0x80c0364b9183fe 0x3c4099406d8256) (w 0x2e860b982149727 0x15025d1ca390a01 0x8e44ec4ba58aae 0xf041f84ba982ca))) (q (q (w 0x7fc14983309757 0x2eee058814a976b 0x16ac2d1829504fd 0x2f2620885aa9783) (w 0xaea141c1df0505 0x51c1134bcf8322 0x7f42c34bd18292 0x145c0d7819697bb)) (q (w 0x2f861b68bdf8a1e 0xbda4cec99d05f1 0x19f41564a019402 0x225233ec17b1416) (w 0x98c1534a0b93c2 0xd2c27689f497c7 0x2fa6102857a97cf 0x145a500ca01042d)))))))) (q (q (q (q (q (q (q (w 0x162a5f5c0270052 0xb428b4bef8372 0x1d560b9875497e3 0x1442397c72f0c01) (w 0x11dc3174bf38a46 0xf9454e462f8b5e 0x32e4f180ca953b 0x46a5fac4db10f1)) (q (w 0x165205ec0f3017a 0x16fc55c40f389b6 0x2fe6296858497ef 0x24b40b78b870be5) (w 0xbfc13f4b8784fe 0xf0c149855317f7 0x15522a9c5670c22 0x17cc496849705fe))) (q (q (w 0xd745d6838f0f92 0x16942d180b90aa6 0xbaa2a9cae10b7e 0x5a4505827f061a) (w 0x2e42eb855302de 0x154e2df85a50b46 0xa4427b83150fa9 0x17d453885f1125a)) (q (w 0x16942d180b90aa6 0xf142aa45538b7e 0x112c23f43c58a9e 0x2ffe06789dc97fb) (w 0x85a600c36507c1 0x59c5fd497f92fe 0x168c05c838f0a6a 0x20c4ee4bfb8b4a)))) (q (q (q (w 0x26060bd89809807 0xd72602cb311079 0x13dc570838f078a 0x302606e8444980f) (w 0x2efa5fdcbfb180d 0x154c2088b51092e 0x2fec2f9892d15c2 0x2efe2d285a30172)) (q (w 0x168c5df844b0f91 0x3bc3d84bbf95c2 0x2d445b24bfb9062 0x154c22587c9092e) (w 0x2d465df8ae10b46 0x17ca5b2c0cf1199 0xd7429989e30362 0x2e340ed84f90faa))) (q (q (w 0x125c5c3854d0aaa 0x2d4422587c90db6 0x16942d180b915c2 0x2e1e2b2854e96a3) (w 0xbaa5dfc2050a9d 0xa443ea892d0612 0x168c05c8a710bea 0x2d442f884f70b4a)) (q (w 0xf145f4854e96a3 0x28ae5158612980f 0x302e3b682411091 0x2244007800b0d55) (w 0x8ec11a800a981b 0x8ec11a87d4981f 0x304e0fc81ea9823 0x20ac007800b0f85))))) (q (q (q (q (w 0x5240a38220982b 0x2d9a60bc00f0016 0x2d9e111822100a6 0x305a60ac0111829) (w 0x1cbc2f24c178022 0x306600887c68e5f 0x21040ea81df0016 0x2c0078c189837)) (q (w 0x2b144904c199082 0xf2c39849218b4a 0x20f260ec5870b16 0xddc2f34c1f873a) (w 0x30860fc830486ef 0x20ea611cb8b06e5 0x1442612c84306ca 0x6b41104c2789c6))) (q (q (w 0x8143084c298362 0x89c0ec89fe9857 0x30be2b78ba8985b 0x764618c5690a9d) (w 0x30d635a8b589867 0x30de0d881ad043d 0x30e625184a50f6d 0x30ee3da84770ee5)) (q (w 0x30f643f84770f09 0xf7a61fc4a50f3d 0x15842c34c418d6a 0x31161ce83da9887) (w 0xaf2623c39d07bd 0xba40054c49831e 0x12cc4404c4b85ce 0x2dca626cc390f4e)))) (q (q (q (w 0x16b459f4c4f83c2 0xd5427b8b0e967f 0xe3c5144c5189ea 0x314e17483429453) (w 0x31565f581930449 0x89262bc18515e5 0x2eec62cc0250056 0x317615d82b718b7)) (q (w 0x139c62fc1d9170d 0x318613d826f0022 0x17cc2fa838f1639 0xd4c58e85f698c7) (w 0x2c7663185d30866 0xfce1f9835107e9 0x8821fac35707e1 0x7aa632c1fd0402))) (q (q (w 0x30a4633c22500aa 0x31a60d881ad02ca 0x285a635c59d09cd 0x148c2c34c6d8536) (w 0x31c61cb89e698df 0x1632639c61f1505 0x114c15d4c758362 0x31e614b85f298ef)) (q (w 0x31e263dc2e90be5 0xe742474c798b9a 0x31fe1f7835c98fb 0x1442640c1c90a81) (w 0x6e415d4c838a56 0x321e02d8116990b 0xcae195816b0659 0xcb630b861b116d)))))) (q (q (q (q (q (w 0x12945a588dd09a1 0xb8c15b4b4b88d2 0x187c1648b389913 0x136c47587489917) (w 0x1f6e07a87da91d7 0x1e4a646c2e30bed 0xd0a647c46708d2 0xa12648c23b05c2)) (q (w 0x324e14a859f0172 0x323e64788f310dd 0xada64ac39d1155 0x324c15c4c97852a) (w 0x326e234878c9933 0x88264ec4690f21 0x2c4142405580aa 0x249264fc2bb056e))) (q (q (w 0x154112492583c6 0x17cc21980ca80ab 0x892065c5f7183a 0x3072650c1b5035e) (w 0x443954ca38a5e 0xb9c4448c4b001e 0x17dc6474c4b85d2 0x61c60b4ca588be)) (q (w 0x17c2653c4f509ca 0x13ec1ad84f708fe 0x2be44074ca986aa 0x113e2278b3a95f3) (w 0x23ca2bcc4f90af1 0x186419c48f388ce 0x1f5600887d49677 0x30ba506c6151419)))) (q (q (q (w 0x3846244c2f82da 0x29ce1aa8a729893 0x2f9a169c61505a5 0x187c19b4be7828a) (w 0x2c9e4e98b269957 0x1002204c3490811 0x11a4378440189e6 0x318e4f08c628de3)) (q (w 0x328a642c1af1909 0x18545404ca382ca 0x2aa60b68aa89503 0x1cea4f8c61913e1) (w 0x1864524473b8c36 0x146e277851a9493 0x2a7a5b8c61d16e1 0x1c0464a9f8c3a))) (q (q (w 0x5b45d4408b8116 0xa0e0068282811b 0x1de24a4c61f1291 0x18644e647798486) (w 0x18be30a862e9753 0x305246bc61f11ad 0x17542d24c159056 0xf2c1f84cad958a)) (q (w 0x32c626d8500995f 0x32ce017850b1709 0x13dc1028c17139d 0x1dc265ac58b0b12) (w 0x7f40f54cb787d6 0x1cc265cc22100aa 0xd94281473186a2 0x1c40b982249977))))) (q (q (q (q (w 0x32fe37684dc997b 0x161a660c3c10759 0x13e43654cc39972 0x13d4663c359198b) (w 0xb8416e89ce9993 0xa14004819a9997 0x13dc27c8586999b 0x33461b288a2999f)) (q (w 0xaea669c2930571 0x1cc429b4cd5804a 0x1cc60c88c628a6f 0x9ec60c81d702c5) (w 0x1645b34cd784e2 0x14445c5853880b3 0x153402e81e68a73 0xa5415c4cd98a9e))) (q (q (w 0xf142bd4cdb8be6 0x445e84cdd8a9e 0x8ec607800f19bf 0x443894c0f846a) (w 0x1c4e44a800b001e 0x21c2611cc230a2d 0x1512670c86d0b5e 0x2bc0884ce3873a)) (q (w 0x339e0ec822099cb 0x26aa1c9c3930079 0xf440374ce988f6 0xc241838c1687a3) (w 0x33b6229847e99d7 0x2482677c5490b0d 0x1c1c2a2492184f2 0x740d58bc68e0f)))) (q (q (q (w 0x9040448c0e99e3 0x3c008814c99e7 0x1f5267ac4f50016 0x440a34cf784da) (w 0x22c42d788ac99f3 0x1ed4254887e99f7 0x104620885a299fb 0x3b607680eb0c55)) (q (w 0x33da67fc0cd0c55 0xc12680c3050626 0x341615c8d03815e 0x9e45e3802b0571) (w 0x62467b82b89a0f 0x11742644d098056 0x13941b885149a17 0x172c21885f49a1b))) (q (q (w 0x33560138cd49a1f 0x34461c583890bed 0x174e13c826d0ba5 0x344e1828053143d) (w 0x15268ac18f044d 0x9dc6824d1783fe 0x240e50989029a0b 0xae229bc5371839)) (q (w 0x64415b4d1981be 0xaec0c58cf69a37 0x2cfc3014d1d8572 0x24fc5064b3f891a) (w 0x201c646493f89a6 0x222690c52f1a3f 0x42c5b34d239426 0x17cc1cc85f69a4b))))))) (q (q (q (q (q (q (w 0x34a6174852b1a4f 0x161a695c2630551 0xbac1238d2d840a 0xa640d682b319ea) (w 0x17dc588850f0a2a 0x34be291845308b6 0x17cc63d82e719e9 0xb7c1728cf49a63)) (q (w 0x242c35c83e29a67 0x34de17585f49a6b 0x1dda19ac69b0669 0x2c3c4800f0022) (w 0x2c395469b8f12 0x1e264448011001e 0x52269cc0771201 0x6b469dc0110016))) (q (q (w 0x34f615e82b9052e 0x88269fccf51959 0xada6a0c24d030a 0x3bc3d34d4384de) (w 0x351e09989191a8b 0x2f326a4c52317a9 0xbbc28085950a32 0x1a2c26d817b11d2)) (q (w 0x352417b86a90d1a 0x98c14e82090392 0x352c56489ce9a97 0xc3460a8a150f12) (w 0x1f544d08c0d0292 0x3c005814719ea 0xc7c2eb8a0b0022 0xadc40a4ac98636)))) (q (q (q (w 0x4400581471592 0x175c505800f0faa 0x1eba564c31b063e 0xbdc17c81c901de) (w 0x352e6a3863f12b2 0x4e26a6c5bf0be5 0x2b241268c530642 0x34441f6835c9a9f)) (q (w 0x5a430585cb0b1a 0x17cc564852f049a 0x2b26564852f1a9e 0xa9a6a2c0ff1a89) (w 0x289e0bd8c81144e 0xc3460a8cb504c6 0xb8c40a8557057e 0x1aa426d857d0afe))) (q (q (w 0x4400586ab0a46 0x13e43ea89a1001e 0x15842b7878919ea 0x32d656482e905ce) (w 0x88253ec39d14f9 0x5240a389cf0ef2 0x15bc008800f0016 0x2b2417482e709f2)) (q (w 0x136c5134779996a 0xc3460a4a2784c6 0x8245ea86a9144e 0x26843558cb50ef2) (w 0x1f54008800b0f12 0x15bc40a8cf5001e 0xafc27c85570ac2 0x2b2417482e305ce))))) (q (q (q (q (w 0xee42108b688d57 0x16541bd81a70a42 0x140428285450b32 0x136c0e48a270422) (w 0x19fc4c488e912d2 0x98c153867b0e32 0x2854625467b82f6 0xc3460a867f8cf6)) (q (w 0x1a4c35489a1181a 0x175c0a581490d4e 0x33d41718815057e 0x1a9e56482e705d2) (w 0x79c4d0867f1819 0xafc2eb82f3125a 0xba467a82e3102a 0x19fe1048ac905ce))) (q (q (w 0x221433f830d1055 0x1a9c00584eb10a6 0x19fe56482e905ce 0x19ec625833d1885) (w 0x305449689a1181a 0x13dc4298885061a 0x175c33f800f09d6 0x33d41718815057e)) (q (w 0x19fe56482e705d2 0x19ec26084111121 0xcf462187890c22 0x205415f85d70642) (w 0x13ac1ac8cf505c6 0xd6c23f888510a6 0x30541aa84f70be2 0x19fc00884fb061a)))) (q (q (q (w 0x2b2417382e90d56 0x33d417182091a92 0x104656482e705d2 0x90c275cccf182d) (w 0xba41738411139e 0x33c3c144119592 0x17b42c3467b81ba 0x104618f84108cff)) (q (w 0x28c2353c61b1625 0x1de63be86ab8c36 0x239a429c6ab0f21 0x3c43cf48858c36) (w 0x1df40688824939f 0x19ee33d8af8944f 0x2be60bd80cf0f15 0x4a5b4cc47102d))) (q (q (w 0x446064c4b801e 0x32d60bd8630981b 0x1d6441680cf00ea 0x96457e4d4f8efa) (w 0x20740bd88a09aa3 0x355604183e29aa7 0x2c226abc0dd0555 0x76c6184d5981de)) (q (w 0x356e0df82109863 0xab26aec2c9066d 0x7426afc0a304c2 0x74617b82f90092) (w 0x270a6b0c52b0ffd 0x18c26b1ca650b9a 0x20c09a4d658106 0x35a604181329acf)))))) (q (q (q (q (q (w 0x9a42dc86770e51 0x16b45ec428b8516 0x17c233bc60309a6 0x211a5ecc4fb09ee) (w 0x5ec44d4a35946a 0x246e10a891b102e 0x9fa12ac1b104a9 0xb2c59c4d6b801a)) (q (w 0x35be13c85a69adb 0x123a523c16b148d 0x644632474d8e9a 0x35c603a813298cb) (w 0x32aa478c8f10bc9 0x12ac3524d738d3e 0x35de16c8caa9aeb 0x35e6309869f0f06))) (q (q (w 0x1ab26bdccd51285 0x19ca6bec4af0956 0x11cc56c46738b5a 0x35d62578d7495b3) (w 0x327a6bfc2710f99 0xb143164d818b1e 0x77c6894d83859a 0x361664587829a27)) (q (w 0xd726c3cb8b06b9 0x78c1114d89881e 0x363652381ea9b17 0x15026c7c4e10f05) (w 0x2fac6114d919312 0x365625987a49b27 0x280a6cbc2591265 0x8a45d44a038d2a)))) (q (q (q (w 0x366e29185f29b33 0x320a6cec67b15a9 0x31c4ee4c83830e 0x203c31b8a029b3f) (w 0x368641d86191407 0x1f326d1c0ef0f49 0x7426d2c23f0472 0x2c1232cc64b0cb2)) (q (w 0xfac5894da788be 0x26344d78b3e9b53 0x36ae18e87cc967f 0xbec4cdc0711335) (w 0x1c41124dad8266 0x36c633d89dc9b5f 0x36ce120875f00ee 0x296418e81ad0f99))) (q (q (w 0x8943af81370686 0x2e3a6dac07100ee 0x36d44ee4db798ce 0x3bc3d28db30cf6) (w 0x367430b8da1104a 0x18d46d64d9d8c2e 0x36b63098da18c8e 0x17d26d5c3191b55)) (q (w 0x2c4a6d9c5c305ce 0x12a44304db58966 0x36ee06c86209b73 0x28400b837d0d45) (w 0x180c1df80410852 0x4cc09884d309aa 0x251439c811d0236 0x1a3c343863b131e))))) (q (q (q (q (w 0x185c07784b305f2 0xc8c19287cc8083 0x4762938c428143 0x12da1dfc6d31541) (w 0x9c5c24429973e 0x1a5431e8b089b7b 0x370630f8b5e9b7f 0x20ec3c182c91076)) (q (w 0xb245af4dc3901e 0x6fc0b982209b8b 0x372625288d89b8f 0x1f326e5c4210b79) (w 0x98c3444dcd8ade 0x8ec18d87cc9b9f 0x370c6ce8871046a 0x6e46218c689ba3))) (q (q (w 0x367419088709ba7 0x36b44124dd59b86 0x2094077886f0c36 0x37466e88dd50f4a) (w 0x21aa6e6cdd31b99 0x21c46e88dd58822 0x2c4a6cecdc31b3a 0xc7c3e64dd1894a)) (q (w 0x37666cc88709baf 0x18646edc2bf16bd 0x17dc2198aa89bbb 0x26fc6378d9b0196) (w 0x2aa6433886510d6 0x2f6e309869f17b5 0x1404282837b0a41 0x9846af86888a43)))) (q (q (q (w 0xd726afc6130d06 0x377e2c489e3079a 0x1e0a6f0cb750b19 0x1fd440780831256) (w 0x21c430b890b131e 0xb340ba82a69bc7 0x378e6ce8de2859b 0x27ca6ddc0d51b75)) (q (w 0x7040e3817902ea 0x133e23984ce9bcb 0x180a6f3ca190555 0x7245154de98946) (w 0x18ac65f83d49bd7 0x21aa130c26113e6 0x372c2cc43d59886 0x138c2a94cbf8b2a))) (q (q (w 0x85c0968de69b97 0x37b60bd8de785f6 0x140c114851907a9 0xf5600b801f042a) (w 0x21ac10a82291885 0x140428285190036 0xaac6c186ed09ba 0x71c0e0826107aa)) (q (w 0x218c42788691bda 0x379a130c17b0f96 0xf544fa44dd8392 0xab40e381c1058a) (w 0x213c17b82cd054e 0xb160bd87cb10c6 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1425454),(14,73450729886136926427529384),(16,62871522110316105037914252),(27,954875282531164297),(32,37782621509041917975085085),(33,1080992019110232241),(39,6494024117452704669832),(42,96768768655499),(44,792729752087707787),(54,544755278406032920444406988938),(57,1504258905759424519),(69,11678122127),(70,9150670557827942441133),(80,1139528364744482902),(94,10478165015062468829203),(101,5111783787106310499644423416447148),(118,15089733908563463725062),(121,13651113095330943262770),(129,1121515068766748853),(131,3383643),(135,98416760938634),(137,119859250954395),(138,3383607),(142,9335137998015349260457),(151,188567989174286),(159,10847144907794660253702),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(170,1085496716772614289),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(184,194621209362531),(191,1139539913509396685),(192,194620672491619),(203,819750800968704134),(204,1035927981531660455),(205,1035923583082487942),(206,1035927981128999046),(209,626472924476876542457211945160),(229,2170465435547780508135207559380998),(231,3039360),(232,94911671576630320557309996),(233,10994736881380184383498),(243,837765199746654346),(244,1053937981860438154),(245,1053944578930204810),(248,284756435538809090376894529542),(249,3166841946426044148032764345832170247262806042),(298,8855301948225745174700),(304,2194768605535145239982043504504010345346795845321954320431),(307,14757656497436332810258),(308,11289920813158069854226),(309,11289920815357093109778),(314,626472924476876542457144828104),(319,837769598330101906),(320,1089973376620331187),(321,8929066404873044705419),(322,1089973376486105234),(325,36272091640008663909163026),(326,4722929481205940682781),(354,2194768605535145239985534614274369142346837480930843942930),(358,11437526291494759424041),(361,1441220608355999797),(363,626472924366164552817562976456),(374,136352328261814),(375,3449203),(378,76473745632148873740386504),(382,1414180314733232170),(405,138551351525532),(406,16913465473),(410,38688024556625686398550030),(422,869295894964699280),(423,14794739153262386675778),(435,576524531696156754),(443,4722911482202406191160),(451,7416487435123968778406),(457,128104380047494),(460,1135041812513890484),(463,247615514018863101733507317766),(464,995415378108162204),(466,12175328519691929477130),(475,183624683593798),(479,1292591923102179357),(482,129207784546474),(488,1067447680156934282),(505,16107839632),(506,117112015749264),(508,157236001693710),(510,75264598406563314047271062),(512,297140974714950986839901093940),(515,12470404365078758055954),(516,282280555275775397087943393298),(517,12470512453668838203410),(520,139104932995265),(527,846853145309220565352855535686),(531,9150404751430072582169),(532,76473450484243694521901232),(539,132506990280785),(542,1026942225639629000),(550,1121529912375042229),(551,119861331779735),(602,2515266406971510306941989988876316),(603,1139536064883155144),(605,1139536064882999453),(609,138553297944732),(610,1094477526070509718),(615,12987084355170455912521),(622,427446166563352950813646174163927067648038),(623,16242262243),(624,1693419988129865753),(626,15705358563),(627,16242229475),(628,16645005533),(629,8892141388229699272872),(632,1639370194860736556),(649,1044962122311188519),(653,2454431560583041301546289728946210),(654,238050374803478),(655,1621353597059530792),(656,108816532174561988472799270),(666,1080992019110232232),(667,5111781311226231937892171847663784),(668,9150666051479267508390),(681,9335174031210683580598),(686,282280554095039643588122443794),(687,1639378441399271468),(698,1135039063399415980),(699,9335151511563212128460),(700,1135037413930541228),(701,1135039063399170220),(712,1121529913046393045),(728,113643749955256794804297784),(732,13724918087124272185396),(733,9335137998015148269772),(734,13724936103172250435636),(740,576511335945879578),(743,5111781311226121239412233716981960),(744,9335169527061703000269),(745,9298262511619103187123),(746,1135043461982617780),(756,102266796662930),(766,1121530462130856117),(771,1058448728716075162),(777,3539072),(784,14351864145614343323654),(785,1711502557166149740),(786,972895730300797011),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,4612231017210392805401),(792,216198623187353614),(793,235859270959196),(794,3547451),(795,3383424),(797,3514653),(798,3383583),(802,8590147598),(803,3547423),(804,14499591230488700059682),(805,14647165183078376472610),(806,14794739135668052885538),(807,14499591248083033849922),(808,3186987),(809,1139547611231617208),(811,1085497268072095913),(812,52174349017581776520141325223674052642),(814,3350827),(815,4722659243236857823246),(816,2973999),(818,8523422688884007772335),(820,3547439),(822,132506990739629),(824,69823878608786598065922194),(825,133605830336563),(827,114860940492715133997391964),(828,1094477525197996179),(829,14362787863),(830,31131869222130632009891854),(831,9187582063123052830896),(833,3547447),(834,3350841),(835,3383611),(836,70372704010266),(840,1711498159119638620),(841,80273610948675),(845,98967590600728),(847,3547457),(848,576491542320398358),(849,2028448957264014187361744988487686),(850,14942313105852063088706),(851,8120926288),(852,1035908187906162790),(853,8120926233),(854,15052993570294320398402),(855,3187019),(856,1026942225236975816),(858,3383631),(859,2744448),(860,3514703),(862,3187027),(865,129758143275051),(866,414381199000289294),(867,1139547610493149365),(869,1062978719844090060),(872,576529479565541464),(873,2842911),(875,3514715),(877,1085496717980950733),(878,131951194357894),(881,119311374540951),(882,1044962120432017583),(883,702641815480746012),(887,132506990280809),(888,576508586428514329),(889,1089990971155439762),(896,3383659),(897,11437445227251558137903),(899,1562807901146923050),(900,2974031),(903,269902968788159846498022473772),(905,1116991675178483832),(906,43985431379982),(907,3383667),(908,3416435),(909,1418697662014439474),(917,1053922586415644778),(919,38690238458685894813351992),(920,75264635363083714307678375),(921,1044962122311344343),(922,8389353552),(923,74962256293719262833090758),(925,66526628028441),(926,70377133506589),(927,4722659249284373151770),(928,1504258906229702730),(929,98417969029258),(930,3408000),(931,1121528814205984976),(932,3473536),(933,12618090910408166268950),(934,3394610777814538207258),(937,5111781311226121239412233716990152),(938,101167351095335),(955,80273610948632),(956,102262702309434),(964,1053941280395296874),(972,837771247530205330),(973,76473745668182069678473425),(988,252231819058159630),(989,8590114833),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(996,9003105606939157643476),(998,963869287847886934),(1000,981864992377716826),(1002,1026919683100868776),(1003,1558304301049856059),(1005,4722780864068108902429),(1007,576519582350270546),(1009,1085489020191482032),(1011,2629760),(1013,1135006073687965820),(1015,481935743770664974),(1020,481935743770664977),(1022,76473745654662473696542925),(1023,1121523865061171369),(1026,13761568335255637671942),(1027,76171514204269013099806900),(1034,819754099772031030),(1065,133049028067420),(1090,8120893520),(1116,125359158403281),(1117,1612398074985767010),(1118,2629919),(1119,21542158358),(1120,1040432130981970062),(1121,136354877718617),(1122,19193348113),(1123,16644964441),(1124,157236270161942),(1125,10552654622728702066710),(1126,4722659247634971279374),(1127,3449209),(1128,3088705),(1129,1094503917638443206),(1130,3383599),(1131,9187564043219535364161),(1132,12765561280206010277917),(1133,4722911482202137690168),(1134,2892063),(1135,23689609230),(1136,101167352135815),(1137,576527280542253112),(1138,2891904),(1139,8590655568),(1140,3481959),(1141,4722884455657577693222),(1142,824256599686439062),(1143,100617260703894),(1144,576527280542384184),(1145,14362288217),(1146,100615380738099),(1147,74962256293719262832951494),(1148,128650981490777),(1149,1026940026280878283),(1150,1053908840372248633),(1151,238050374803470),(1152,70374851567630),(1153,8670987630975357599883),(1154,76473524293741835720483018),(1155,131956026343517),(1156,74960485190089013101658262),(1157,3506304),(1158,2351232),(1159,2482463),(1160,1085473625417687185),(1161,101167352135703),(1162,100617259638807),(1163,108205613165563492789141574),(1164,157236270161934),(1165,747786514375139103323181146126),(1166,1094477525801844870),(1167,11437526296992653131814),(1168,76171477315281164759933111),(1169,126457864577158),(1170,1062978716488294539),(1171,1085496714558021771),(1172,20334198798),(1173,157233853964302),(1174,837771247731761298),(1175,8633918497494601515146),(1176,4722659249284775821354),(1177,4611978784842518511658),(1178,1139543212648366288),(1179,1044962122311065775),(1180,1139547611231568050),(1181,576496489652731918),(1182,86319984803898),(1183,4722929499351238279256),(1184,1121530463808848073),(1185,963850593868234838),(1186,3514721),(1187,1121523315305275561),(1188,562999986569617456),(1189,3481935),(1190,1085473625417785504),(1191,3449143),(1192,157788509274192),(1193,116009685147786),(1194,2892123),(1195,100063679029302),(1196,3416379),(1197,157783878352922),(1198,105565599572026),(1199,1134987379708313724),(1200,2028448957264014187371642338213922),(1201,3440768),(1202,1040432131049119914),(1203,194072392769584),(1204,3481903),(1205,2629943),(1206,172635338530842),(1207,1292563332980850710),(1208,1292563883072208918),(1209,16980418780),(1210,3449175),(1211,2810143),(1212,396364600662245398),(1213,3383639),(1214,20871036942),(1215,576486593645559822),(1216,4722830383871055749134),(1217,792729753295634571),(1218,9150548936445525671993),(1219,1040432131183337622),(1220,3481963),(1221,227054520418318),(1222,3416445),(1223,3514655),(1224,9187573042176412975271),(1225,14315123807345938333762),(1226,133606032556210),(1227,16309330098),(1228,1062978718233223343),(1229,96768767647759),(1230,2176968032516785356826),(1231,2176963526167573512214),(1232,1139547611231699122),(1233,1094504467595583658),(1234,4722659243236857790478),(1235,1040432131049119886),(1236,70374918799377),(1237,1121530462130938039),(1238,576511335207583758),(1239,3416411),(1240,1094503917571162290),(1241,136352327803005),(1242,1135044010932404326),(1243,1896072624640409638),(1244,1139547611231748312),(1245,2744607),(1246,157785287868430),(1247,1121524414682021974),(1248,1139543210634641553),(1249,16644571265),(1250,1085494517078286505),(1251,136351656714294),(1252,28454338574),(1253,396364600662237198),(1254,8590467120),(1255,837755298705260571),(1256,136354877939814),(1257,16309330130),(1258,842269899086741643),(1259,8892375605098747134086),(1260,74962293209726508034556072),(1261,869295345141883022),(1262,8590114830),(1263,16644964481),(1264,16711983288),(1265,132505715417264),(1266,100957481266341228285886534),(1267,15772237997),(1268,1414189110826229786),(1269,7084382987553988771984),(1270,1035929631336022183),(1271,209465555558456),(1272,563013731270271032),(1273,16616688732438838669006218255830958086),(1274,2028404384168011861222355525255174),(1275,50583440990256),(1276,963817603619823671),(1277,4722659242686766260238),(1278,13651153631026661179442),(1279,8633913992245169733770),(1280,2176941006520437751822),(1281,963870384406052929),(1282,136343804387383),(1283,9150422825756194070571),(1284,3514711),(1285,15369437304),(1286,1711436585998639196),(1287,129207784136843),(1288,114856623850988308005814315),(1289,129207784038539),(1290,1139543212648317098),(1291,1139544862318485724),(1292,963836846482595895),(1293,13651108582383788974135),(1294,139104060407989),(1295,11745468558),(1296,96218677321870),(1297,1414193508872806426),(1298,3416427),(1299,117660226895895),(1300,8006792252681929171110),(1301,70372704010282),(1302,1116992769119141913),(1303,132506722107441),(1304,70376865103897),(1305,134704738697353),(1306,1080969473349263407),(1307,9150449786876590481433),(1308,3449191),(1309,15089733922307694616582),(1310,886434588447027815095504207910),(1311,74962293209726508034818248),(1312,70377133736028),(1313,864793395117564060),(1314,1026940026280837319),(1315,136352328261805),(1316,14020966716625669070901),(1317,117269494144196338226946082),(1318,113643749955257344492765209),(1319,136903694680169),(1320,864792845495984296),(1321,75264635363109006095352008),(1322,69519986937908557633470598),(1323,8486326530506415587462),(1324,106115020226720),(1325,193519952724033),(1326,1094477526070542490),(1327,106115221528736),(1328,1441222253865246745),(1329,1139547611231781084),(1330,16913006721),(1331,119311374540934),(1332,238052857880624),(1333,70372703944730),(1334,133605831188693),(1335,1121530462063894697),(1336,136905573990569),(1337,9298280542513911234761),(1338,157788509274200),(1339,576511335744094230),(1340,157236001456153),(1341,1094498968359362743),(1342,481935743770910742),(1343,32438948675598),(1344,563016481593032760),(1345,8590688344),(1346,122105197422654854925770786),(1347,11326598117525976858630),(1348,68725584314442),(1349,127007620407462),(1350,1099011915513651410),(1351,391845605993062425),(1352,102816485294234),(1353,175930249584696),(1354,1085497268139204777),(1355,1121528813870252208),(1356,4722762847470978908182),(1357,19193315345),(1358,132502963167313),(1359,931027632500442595834974445593),(1360,1558304301117038621),(1361,623997044324487282064988283088),(1362,626472622171585122908373622984),(1363,8892398121998244970669),(1364,76171514078141832502231126),(1365,576509136183967766),(1366,70374649970705),(1367,157234122432534),(1368,47833453641753),(1369,1558314196654440474),(1370,8590319642),(1371,9335174030111171870889),(1372,1099011914909311159),(1373,3121280),(1374,3506241),(1375,8966176068551625236614),(1376,15089733908562725429254),(1377,576529479565672540),(1378,133605831123122),(1379,576519582350270493),(1380,1139547611097211064),(1381,950360688727310483),(1382,8966176068551893532811),(1383,14563672144),(1384,1121523865060974759),(1385,576493191252230170),(1386,8590147606),(1387,1085494518957400233),(1388,193522637414473),(1389,70377133736044),(1390,1585337445699518489),(1391,576529479565672539),(1392,133605831155925),(1393,9298244509318241714380),(1394,70374851567638),(1395,9597616150),(1396,576509136654090262),(1397,576517383058546710),(1398,69521204589670402100478086),(1399,1121523315976634537),(1400,70374918914128),(1401,792729752825897095),(1402,1121523865061089449),(1403,1292583126337929242),(1404,1035858154019414039),(1405,623996742240588306150480822446),(1406,8486331036855090659496),(1407,123623216985055448723996682),(1408,157236001693722),(1409,576527279736946744),(1410,9187573055923462799573),(1411,824256049930616982),(1412,157233853972505),(1413,1044962122311065769),(1414,1121529913046130869),(1415,1044962122311319752),(1416,1121530463808970968),(1417,8590688336),(1418,972895731106103367),(1419,1085463728873414798),(1420,14563672156),(1421,14832836736),(1422,5111783787408652626005323712725159),(1423,1711502557166149724),(1424,1121529911972389045),(1425,1558296054712582203),(1426,1085463729074946190),(1427,9298276039463033012434),(1428,576517933821083735),(1429,1085497266327126161),(1430,891425031574011810672575840326),(1431,2028456387322249135360833805762570),(1432,8389353560),(1433,1558314197728321565),(1434,194072392769592),(1435,43985162944529),(1436,70373106712624),(1437,175930249584688),(1438,70374113493006),(1439,1032515441575166157706788298778),(1440,134156726722611),(1441,3984978658962427789329),(1442,5030639290387257434695406313685142),(1443,43985431379985),(1444,4722911482202137485337),(1445,409875400215470105),(1446,75264635322574957228515506),(1447,828762948696940713),(1448,9187577560622870315190),(1449,1085463728604979342),(1450,1044962122311000233),(1451,1121529911972421813),(1452,183632065593358),(1453,70377133318200),(1454,132502963200081),(1455,8590467128),(1456,114856845130878787708231772),(1457,10134487066),(1458,38688024556629534756249614),(1459,792729753094414482),(1460,100953939833753197487767566),(1461,9335137998015014060236),(1462,8590147601),(1463,259998239548003133278107533346),(1464,86749319824808420141703193),(1465,1058470171877130378),(1466,8597119583838905966732),(1467,9187564043226314358984),(1468,1085496718383251629),(1469,114857140314786375599358009),(1470,1558314196654506013),(1471,1062978719844114637),(1472,183628039012422),(1473,901329760961706433388141428779),(1474,1049465169229701254),(1475,1085496717980573866),(1476,9335119983616638746824),(1477,127008761258150),(1478,1121529913046163637),(1479,1040428282691272873),(1480,132506990543021),(1481,157236269916174),(1482,1085494518957662409),(1483,15089733908562725429258),(1484,1012735900393173226457181380626),(1485,1121523315976626377),(1486,1085495067505336465),(1487,132506990485680),(1488,1360178899908419598),(1489,1896072624640639014),(1490,1630433364417462314),(1491,1585337445967921181),(1492,8389140528),(1493,114912589840528),(1494,1121521666105204940),(1495,1139544311555875029),(1496,8966180598543021744346),(1497,576511335207223318),(1498,1135012671227568284),(1499,1558295504352788539),(1500,1540287703315832914),(1501,98416425255046),(1502,114852675792889121291837497),(1503,129207784284330),(1504,8966135548799832473746),(1505,1292601818639646749),(1506,1103452285570842680),(1507,1094477526137757862),(1508,1094498968963571890),(1509,175934276632641),(1510,136904768422005),(1511,1040432681274695830),(1512,788210208669253766),(1513,1085497266528592017),(1514,8560329705972183711912),(1515,8929061901822569136274),(1516,16711983320),(1517,1121530456224530497),(1518,1085495065357689003),(1519,8523413684433464967302),(1520,69823804979450584575099014),(1521,11437499272096421175334),(1522,9187564044325960188108),(1523,29922832695026112912244742),(1524,138554573168844),(1525,127008760782983),(1526,1044962122311344342),(1527,1085481871822160041),(1528,1040455769877831815),(1529,1121528813870399654),(1530,8634058074443668545626),(1531,9335174031210079281335),(1532,1121528814205796553),(1533,131953878859803),(1534,119311240421576),(1535,70372435369998),(1536,1504258906229702670),(1537,8590319638),(1538,981890280272363584),(1539,1135039063265132714),(1540,1540279456911474743),(1541,8929021365024385925136),(1542,8929251051358054056050),(1543,8412584591307564245134),(1544,68915892971992665942253714),(1545,128655344099466),(1546,837768498281513018),(1547,8412526042313250930856),(1548,864790096045736000),(1549,58035339234529919429312576),(1550,9298244509318241452204),(1551,981890279064297536),(1552,102816283992218),(1553,1040455773099180166),(1554,1035945574924869696),(1555,1094503917638443174),(1556,101716571013289),(1557,139104597278893),(1558,6862977020473640075402),(1559,9335169526511208620205),(1560,1139539913509134509),(1561,1139539913509036205),(1562,227062774890510),(1563,833262149740863630),(1564,138548934844507),(1565,136349911556124),(1566,136354072313945),(1567,837755298839748666),(1568,227054520451086),(1569,1139543212648366256),(1570,1504261105521393734),(1571,1504261105521393678),(1572,968374537145409671),(1573,564555065922452710034360025104),(1574,138553096110173),(1575,8670987648018593210506),(1576,15504023766),(1577,1121502421899878560),(1578,1040455770549117063),(1579,792729753027223687),(1580,96768768532615),(1581,806241102067851402),(1582,6789226074625692450954),(1583,1085496717980590253),(1584,4888642615820163868296429094371475),(1585,9187577558973266985127),(1586,1067480117562171565),(1587,70729023428980979902275750),(1588,1053944579802652841),(1589,134705611301043),(1590,1139543212648267957),(1591,1121528814205984944),(1592,15772000331),(1593,6174736449),(1594,8892393620597372297385),(1595,977399328988913830),(1596,139104932921525),(1597,1121530463204679849),(1598,1558304301117038618),(1599,8892357580805304320145),(1600,13355929156955920621615),(1601,1121523315976298665),(1602,128105386942614),(1603,981896331680506002),(1604,1121502422369714342),(1605,35737819283481),(1606,1121523865061171383),(1607,16644751449),(1608,869295345141883040),(1609,134704335896755),(1610,1135035757280059467),(1611,1103483076057931942),(1612,9039854957905986379926),(1613,128649974718551),(1614,133048558100567),(1615,8929061902373466046630),(1616,128104850071694),(1617,9298280541963685331113),(1618,127557711626329),(1619,70730536080009972552138919),(1620,16711983318),(1621,21475369016),(1622,9298276039463032750258),(1623,130306155282576),(1624,13208386729564038815782),(1625,128106460790951),(1626,3800277003555106373646),(1627,138548129792081),(1628,8744810635517526139046),(1629,1612345848116207654),(1630,96768767614991),(1631,921139219441970303187357696050),(1632,119860794843274),(1633,72846414752945283790135462),(1634,1058471821681836236),(1635,129207986045146),(1636,15772459226),(1637,7121276478999942758446),(1638,599232499111751435999570624679),(1639,16175112368),(1640,1135033558256771143),(1641,101167352160406),(1642,101167351849095),(1643,4929100957977402469016370397888576),(1644,8707921672960638042284),(1645,9187523484988258820246),(1646,9298240006267967209642),(1647,564555066033151200969620537478),(1648,9298249001915302977622),(1649,1630361895557619754),(1650,981870491076845706),(1651,1058442681200779430),(1652,9187577545228230860983),(1653,8412584595155787833512),(1654,119311240331415),(1655,8892389116999019921579),(1656,73450729886136926427553966),(1657,68915892971991566296105094),(1658,124806650757288),(1659,8412557571359201657000),(1660,68915413320611904489603206),(1661,1135040163111444597),(1662,9150566931049000927325),(1663,123615100178949695544115210),(1664,68915671624569631903293594),(1665,842270998262898835),(1666,842274297670353043),(1667,1094477526137757831),(1668,68915671629080378624761991),(1669,981903480117051542),(1670,8634121186418619629703),(1671,1139547609755197624),(1672,136903225057464),(1673,842270998598623371),(1674,824254950485901447),(1675,96218878623883),(1676,968375087236792467),(1677,1040432681274720431),(1678,69823878640316744065187990),(1679,623997044361371742119478616244),(1680,5111783787408689352836095596200105),(1681,1058470166910853254),(1682,8080516174183870578843),(1683,9298280542513306992820),(1684,76171514204268461733347497),(1685,11437499272096421175318),(1686,132506721845421),(1687,1121528813870309527),(1688,9187577554575019221164),(1689,1121521114201645228),(1690,70373710807054),(1691,75264635255001721230229672),(1692,70374851567633),(1693,8412526040113959207050),(1694,68915524028100143802925194),(1695,76171477315255875388407976),(1696,8892199934474763706503),(1697,828762948898177171),(1698,119857236893723),(1699,1288149350664855566),(1700,75264524642109965081100456),(1701,70730203930465924903460878),(1702,1139547611231748280),(1703,69520097465186833368743983),(1704,8486331036854822174771),(1705,9150620988537844391975),(1706,183623408468015),(1707,1396163716999208998),(1708,1288061932712206361),(1709,1360181098931675174),(1710,1441222253865263129),(1711,576493191587741715),(1712,1121523315305357481),(1713,134703060787329),(1714,26391433494550),(1715,19193520150),(1716,19193520154),(1717,837769598330101899),(1718,576527277119430704),(1719,1099011913835569335),(1720,157233317101585),(1721,29058670648),(1722,14942425704639981224002),(1723,175929981149209),(1724,963840697122340929),(1725,64684320575440791717101654),(1726,15053106169082238533698),(1727,73450139572309419695079510),(1728,6863017558368784269427),(1730,963817603619807280),(1731,8523422707027896008870),(1732,8966144560948567441608),(1733,1058442681200525451),(1734,74962034757126900354998410),(1735,13872915380278078914615),(1736,1914089222441812010),(1737,1040455773099180175),(1738,963856090553622614),(1739,6604497364079528575018),(1740,11879292993),(1741,1121530463808970936),(1742,963872587053916246),(1743,10134487054),(1744,1950155407419203610),(1745,963856087936098331),(1746,8892294512816187367510),(1747,9187573055923462774873),(1748,8590688273),(1749,963876434404941910),(1750,792729750275055642),(1751,96768768655375),(1752,117659959033870),(1753,1121529912375124149),(1754,70377133441053),(1755,579425760714622238660811366566),(1756,8043744255183340355613),(1757,14351864157160289263626),(1758,1049465169229701263),(1759,176475307458585),(1760,532536),(1761,117660630564950),(1762,70373106704409),(1763,96768767647783),(1764,1558295504352665629),(1765,9335174031210683621558),(1766,42041724014260707548796762850833326166),(1767,576523978181894170),(1768,70374851739677),(1769,76473450259040070633119913),(1770,1139547609285271638),(1771,9335016377732243456086),(1772,1135024765720510529),(1773,12416188481),(1774,12416163905),(1775,72846193342493848220860592),(1776,72846488431829688939323532),(1777,1135024766325276758),(1778,2028404386284037923464322595741730),(1780,1711438235534524507),(1781,576519580135342127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048681,get4 s2048681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a4162826304c1 0x19a43418a3909ba 0x184c4b18d5f12b2 0x375a130c17b0e8a) (w 0x16b46c742c58636 0x258c46782590b4a 0x19a426e886909c6 0x184c341874512b2)) (q (w 0xf5630d826110ce 0x1a0c1ea8a19054d 0x368a1eac61b0c26 0x213c6f282fb0642) (w 0x21aa26ec7cb10c6 0x21a40df84e3142a 0xf5426e8deb05ee 0x1d144ac826110ce))) (q (q (w 0x28645f143d58c36 0x6042d9859489bb 0x18a20c0c6eb02be 0x13740bc818101ee) (w 0xbdc16681c70382 0x21b41318a231bd6 0x256438c868307aa 0x213c13087450c26)) (q (w 0x203c41287cb10c6 0x370c6f18d9d0fea 0x34c20c0c86f0c36 0x37540c041c78a56) (w 0x9fa0c0cdc31bc6 0x15842c442618172 0x138c2e28d86859b 0x73e0e7859487ab)))) (q (q (q (w 0x377a26ec083042d 0x3fc59f45b38862 0x1fc51d46ed8946 0x35e2698c131026a) (w 0x1bb26afc86f0c3e 0x1f32376c0ff12da 0x2c824b6c2df05ca 0x14b41ae87cd081e)) (q (w 0x162c2b285630a5e 0x15426bcc8650b12 0xd743e683a703b2 0x17dc2e0852f0afa) (w 0x3444432844d0bea 0x7d42ae8658874f 0x157659d86051492 0xd8c2bec6af13c9))) (q (q (w 0x7d4278870f0e1a 0xd8c2be872289e3 0x180414784010b72 0x157425784ab09e2) (w 0x368435a898d01ee 0x1ba436f86e10c6a 0xf941d3845f09ae 0x218c427853b1af2)) (q (w 0x163c2eb829d0f96 0x69424181810412 0x8a46e082bf1552 0x21c430f87e71676) (w 0x2a9a1d3cd5f104a 0x13c62fa89910b82 0xd742d285711afd 0x14b42788ae10bd6))))) (q (q (q (q (w 0x21942c4858b1972 0xa2453f44f18302 0xd8c6be862d1476 0x157603b807307c2) (w 0x3a40638c990935 0x1aec3238da1026a 0xfb43af80770aba 0x17040f6835d0782)) (q (w 0x117c22685f50f9a 0x213c26a84d7093a 0x6943e5886510c6 0x13942788d1107ca) (w 0xe9c6518aa909fa 0x187c3f38b3b0452 0xafc0c0882510e2 0x8c22becd5f1b82))) (q (q (w 0x192c314866f00e6 0x1814524855b02be 0x170457085f480e7 0x1d7c1f6835d0b73) (w 0x2c343e681ed0aba 0x263407d80f700e6 0x1b7c3708da10d6a 0xf94688857d0dd2)) (q (w 0x21a465184e509e2 0x213c55484fd074e 0x8243e5886510c6 0x69411482bf0302) (w 0x187c6af87e71676 0x1ce6e0882510e2 0xe9e32786cf08f1 0x1ce264807310d5)))) (q (q (q (w 0x11e60fb82010aa1 0x180c21080ab0515 0x26bc4c682f9091a 0x3fc48c863f12b2) (w 0x15c45f2428b8946 0x31fa278c5890b16 0x15c6278855d87da 0x139458687cd0b72)) (q (w 0x85a2becaa909fa 0x18f446a8135122a 0xcdc499869504b2 0x30d42a845b98c3e) (w 0x16e42b28695037e 0x187c15f896d066e 0x6046af882510e2 0x2e8415d464f8106))) (q (q (w 0x24ec34a80c711aa 0x33431446598672 0x4d40af80fb01ee 0x1a7c3238a610266) (w 0x117c26b87830dd2 0xfb41ae85c10bea 0x8bc116822b0ebe 0xf943278d110cb2)) (q (w 0x2194431884f1af2 0x20c14588610f96 0x175c2c780730fea 0xa7430f88711abe) (w 0xa2e6ec88250302 0x16e43af82bf0af9 0x21a465181c913f6 0x1fd404188650516)))))) (q (q (q (q (q (w 0x187c4388d5f00e6 0x21ac6ec88250302 0xa2e0e482f680e7 0x15f612782490f99) (w 0x8a432f80790ebe 0x193e11489cc8b73 0x2f6a32cc61f0fcd 0xf6a357c61f163e)) (q (w 0x1ab41d2836307d2 0x5640e843a58d66 0x33415c82db04b2 0x1a146988a3b018e) (w 0x12bc25583a50cba 0x1ae407d80ff0d5e 0x36b439c86470c6a 0x2aa431b86131216))) (q (q (w 0xcdc59d82bf034a 0x213c29d8dd90cb2 0x187c14e87cb10c6 0x357c2eb882510e2) (w 0x1bf216dc1810fea 0x1404290837b1aea 0x35ea1bdc4db11d6 0x89464f80551a86)) (q (w 0x28e4357837b02e6 0x2aa431b89630e72 0xcdc59d82bf034a 0xb6c4348dd90cb2) (w 0x21c430f8863109e 0x1cc4368d5f0bae 0x376a16dc1810fea 0x3774438437b8c3e)))) (q (q (q (w 0x197630f89cc8cb3 0x316a342cba910e1 0x6445e782b700aa 0x1b3e6ec883a8d67) (w 0x18b417b85b71421 0x3ec15c83a504b2 0x20c09a8133018e 0x6043e58863109e)) (q (w 0x209431b87390a76 0x1abc25184af0956 0x191c31a822b0d72 0x2ea44858739034a) (w 0x139c31b8b5f0c26 0x1b3c32c8aa909fa 0x21b46af88710c3e 0x1ce41d82db00e6))) (q (q (w 0x2aa427e8d511bd5 0x19645d482291946 0x357c438861f10d6 0x209443482090302) (w 0x1ce41d807305b6 0xb6e63182951639 0x31721d2c23f1ba5 0x59c193465980aa)) (q (w 0x1b3e6af883a8d5f 0x251426a849d1855 0x17b41f283370d3a 0x36946e685870b12) (w 0x187c15f82df12da 0x117c4fb47238302 0x173463685f5093a 0xbd23f3c2291b4a))))) (q (q (q (q (w 0x194c43084e70db6 0x2aac5d9845f094a 0x318407782b9018e 0x63c05089430f4a) (w 0x2e7c1f2852f18ba 0x1acc1668c43124a 0x209443285610fce 0x1b6e39181810c3e)) (q (w 0x32e2327c61f0c9d 0x28e4308850102e6 0x136c5418963093a 0x14642fa886d08be) (w 0x139436385cd161a 0x21a40c086b310ce 0x278c13a84168fcf 0x194c2d18ae104f6))) (q (q (w 0x9d643285bf0b4a 0x1f34280856f0ddd 0x258c0b981831472 0x9d44368c9f09b6) (w 0x1acc43384e50fce 0x1b6c32788690302 0x1b3c43587230c3e 0xeb220bc0731076)) (q (w 0xe3c02146db924a 0x882021c6531a9a 0x105c3fa46ef83f2 0x16b424e8a16882f) (w 0x6e4585472389aa 0x1740fc81e68fcf 0x1b0c247405d8a9a 0x5cc28146c385f6)))) (q (q (q (w 0xf562b383d491ab 0x1c2c0de869f1795 0xdcc26c8c810066 0x144428a85571516) (w 0x149c0c585870b16 0x14941f7858a8067 0x135415f8b3486e7 0x172c3d284a50bea)) (q (w 0xbd41ae80a110c2 0xf941f6852f0b76 0xb346218b9f0ebe 0x158432e8229045e) (w 0x24c2050c61f10ca 0x268413a8259057e 0x157a13ac181104a 0x151431683b90e22))) (q (q (w 0x37ac512825f1902 0x9d443684db0e8a 0x7242fd87cb10c6 0x8ac1168229104a) (w 0x28443484e5139a 0x1542050c61f10ce 0x25b40df85f711f6 0x172c43281ff0b72)) (q (w 0x158449a8c430f36 0x148c363861f10ca 0x1f3212fc1810142 0x31bc3af856f0066) (w 0x20944e68229045e 0x21a40c085230d8e 0x21ac30f80a104be 0x1cc20b883b0d9e))))))) (q (q (q (q (q (q (w 0x1d1451285448067 0xa4c14b82b68143 0x9d60dc858684bf 0x24341dcc0831231) (w 0x15160c18c9e882f 0x161a2afc6470771 0xb846d540cb8196 0x36aa2dcc1810066)) (q (w 0xcc2dc83430496 0x1ecc2d787b68b73 0x1b3e602884c8d8f 0x9aa388c2cb0f39) (w 0x128c43f426b950e 0xfac4734915916e 0x250e46f84d69263 0xaf24f2c18f0cb1))) (q (q (w 0x44005800f028e 0x7e419849fb99ee 0x243c10b4a11860a 0x31c0df890f826a) (w 0xadc15c830502e6 0x18fc4c6867694ff 0x112233bc63d0dbe 0x62543c3450692)) (q (w 0x5cc1078aa7844a 0x9aa554c22900e2 0x162a053c143014e 0x1d449d426b8a5e) (w 0x15ae2b585509557 0x93c585c52f0195 0x2e8650f8018963f 0x2d462cf85a116a1)))) (q (q (q (w 0x2ece10281ff18dd 0xd8423283e91531 0x15ae0ed856a86c3 0x2aaa54ccc030031) (w 0x9345854aab845e 0x2f2e1f5876a9617 0xf825edc1af0575 0x239c4ee86b90882)) (q (w 0x3c453b4be59216 0x3016295851494ef 0x11fa61ac3eb09ad 0x17d42f98431071e) (w 0x316e299835c871f 0x162a520c4a31481 0x88a62ec52f049e 0x84a630c1d5046e))) (q (q (w 0x109c3bd4c7f8106 0x28dc3bf4427940a 0x34454c4a05940a 0x32060688d66946f) (w 0x892698c90b131e 0x8926a1c23d0306 0x34ea6a8c183160e 0x10fc2464d3b801e)) (q (w 0x3c088443f8dae 0x25dc3a54d5f8022 0x35ee18a800e9af3 0x35fe124824f0fa9) (w 0x360e45785611151 0x2a0c485843f15a9 0x29de2528a76887f 0x361e297824f0b0d))))) (q (q (q (q (w 0x153a606c8911819 0x197a6c7ccf51a76 0x162a6cec22f00f2 0x36242d14da18a62) (w 0x3626298852709ca 0x3c6d5c147056d 0x13044b94dad8016 0x29fa6e6c35906b6)) (q (w 0x1cd441e4a7f8106 0x1dc425187609ba7 0x1ec4078887a9bab 0x1f5469d83049baf) (w 0x376e3528a849bb3 0xefa6eec3eb0e69 0x22940418133094a 0xefe3d88dd710f6))) (q (q (w 0xc126efc4a50fdd 0x1ab26f1cd3b1abe 0x215a6f2c4b1095a 0x379e1a488510fbe) (w 0x10fa6f6c173042d 0x32dc5894def81fe 0x9644898aae9be3 0x96434449138cee)) (q (w 0x32be6578c6e8d13 0x327a129c1b504a5 0x13bc2f14df38316 0x6ac2c34df589e6) (w 0xb345cf8baa9bef 0x17da6fcc5610aa2 0x6fc10b4dfb8a46 0x37fe4c78b929bfb)))) (q (q (q (w 0x158416682491b1d 0x26bc1da848e9c03 0x380e25087451626 0x442702ccf715f9) (w 0x3a703c0070012 0x1f546f14e098622 0x2c0088c4a9bc7 0xc4418a8dd89897)) (q (w 0x383614a87d49c17 0x1ec42c483e517c9 0x1c004811697cb 0x162412985849c1f) (w 0x194c0d78c9e84a7 0x1f546d64e118bee 0x36ae0a58daa9b5b 0xdd2503ca071151))) (q (q (w 0x384e1d6845d000e 0x37ac3aac755042d 0x385630986690392 0x14423aac75505ed) (w 0x133a70bc1b9035a 0x7c424644cf87d2 0x158c59541f1891e 0x32ee0bd8cba9657)) (q (w 0x1ed270cc30f0f99 0x4437347118e22 0x305270dc00f0016 0x2c7a70ec3250646) (w 0x4436e4b1f93c2 0x258270fc00f0016 0x25863ee888b10b2 0x21e2710cc6b18c5)))))) (q (q (q (q (q (w 0x4aa711c8ab0946 0x153a712c3290406 0x2e4496405d80ba 0x1692713c5a30b4a) (w 0x1e82130c5a304c2 0x9243ad4e29927a 0x38ae1f283eb0b12 0x126a716c5c30be5)) (q (w 0x2afc1e24e2f87ee 0x20ec263883c957f 0x1a8a719c39d1c63 0x16742f943fb87f6) (w 0xbf60e482fc9c6b 0x19b271bc4a50f41 0x12945504e398ade 0x7243838b229c77))) (q (q (w 0x2ace36b8ab28e0f 0x6d471ec1f71a75 0x39060bd8cb09c7f 0x4ca721c4890b31) (w 0x10444544e4581de 0x3912723c8ab114a 0x392641787af0106 0x392e41380831a8d)) (q (w 0x33d2726c24719e9 0x2e4a727c31f0636 0x1c4a728c4a512a2 0x1692729c31f0636) (w 0x392a72ac2930536 0x185c4584e579726 0x20c40e488a49cb3 0x397648c88369cb7)))) (q (q (q (w 0x1f3269fc7d51a7d 0x36b272fcde3098e 0x7243aa4dad8022 0x190c4b4863f12b2) (w 0x28060e48a008eab 0x351c72bce570f3d 0x398e27c8cd89cc3 0x399667a8cc71bc5)) (q (w 0x34ea733c3eb0d4d 0x331e67a8b73198e 0x36b2734c0790ebd 0xc6c727805d09f2) (w 0x368c4124e6b863e 0xeae1d581609b47 0x39b618f831b1b59 0x20c4489c9130081))) (q (q (w 0x1f7444588590f62 0x21444894e6f9162 0x1e9c44088730f9e 0x1ccc5774913904e) (w 0x3c00587d08e67 0x353464f4e718022 0x1ed2739c18b0a56 0x195a73ac87f14ee)) (q (w 0x223470f4e778ac2 0x1df40418e149c3f 0x3445fd8ad49c2b 0x162a5fdc86b0f1e) (w 0xf944168e798a4e 0x1b7c22384d706ca 0x190431e875512ea 0x385406880831902))))) (q (q (q (q (w 0x327a70ac24d191e 0xb3430581af1b12 0xc6c18685890b16 0x285a6c4c24d02d2) (w 0x12dc1ae84e70b8a 0x5a408e856100ba 0x39f66d18d689cf7 0x191c73d8e491c2a)) (q (w 0xf941f784d70dd2 0xd0c09c89c11b12 0x323c2648bfb049a 0x32025fdc30d0412) (w 0x1a6c04187890eaa 0x2fec1628e6b182a 0x824186831f0636 0x272c1b2889c97f7))) (q (q (w 0x117c435878f0106 0xc6c7368e111ce6 0x2fec6548ac9061a 0xb14698869a97f7) (w 0x2fec16e82e1063e 0x1cac6ef87d0858b 0x3c0058083198e 0xb8418f8e1b0022)) (q (w 0xb142638dcd05ba 0x139422c85a297f7 0x6bc29382bb193e 0x16242c582cd0c16) (w 0x135c1f28907049a 0x398431e86df09a6 0x39b418d830d0106 0xb142638dcd17f6)))) (q (q (q (w 0xb3447c8d82920f 0xf94463824d0b12 0x30f40418ddf1ca2 0x2fec73689071876) (w 0x23e616284c71b9a 0x182c635805d077d 0x114c15c82bb18c6 0xc6c7368e111ce6)) (q (w 0x23e41718ac9061a 0x82416284c71b9a 0x20c41dc887a858b 0x21fc07f8834877f) (w 0x241e43a8e7091f3 0x1d3a564c4771069 0x13541f5876f08ee 0xc841624bfb89a6))) (q (q (w 0x32a618a8820858b 0xc3c41e89191041 0x3626640883b098e 0x246449e4e15921a) (w 0x320441d84c7107a 0x1dfc2fd86130c8e 0x38c249ec2c50106 0x1e844868c811726)) (q (w 0xb143bf8083127a 0x24f63b28c4a858b 0x312e3ca8477116d 0x395a718c8e517f5) (w 0x2b243be4e578106 0x70438786049593 0xd1c1ce84f3084a 0x2904535873906fa)))))))) (q (q (q (q (q (q (q (w 0x18dc58987db1c06 0x30ec6258ac901fe 0x1e520e0c483189a 0x131c61e470f9902) (w 0x131c73e47db991e 0x36544384e619c96 0x39826cacc4d098e 0x365426986e90c8e)) (q (w 0x12cc64087729cd7 0x554458470f8e1e 0x24343874e6d9156 0x32da73dc4d31ce3) (w 0x39f626b84d30946 0x128c5fd4e7f91ca 0x39fe73f8c4b11ca 0x2c3413884e315f9))) (q (q (w 0x1d84263875e9d03 0x12cc3d84e8387d6 0x3a1e2698e859162 0x135a489cc4d1225) (w 0x128c6254e899796 0x11a44384e8b97f6 0x39c46ca4e8d8f2a 0x3a2e7458e7c9ce3)) (q (w 0x1f326b8cd710ebd 0x241c34d84c71902 0x126c66c83ae9d1f 0x10ac00680af0af6) (w 0x1324072838f06ae 0x366c294845308fe 0x23844d585f30a12 0xa6c12f82b915fa)))) (q (q (q (w 0x3a1a1d7c16b0526 0x21aa21bc4d7086e 0x2f92743c78f08d2 0xf9426a8d950966) (w 0x20c7468e870b12 0x10de21b8913098e 0x32043b980ef0ef9 0x1ba43238e611ad2)) (q (w 0x8140ff831d086e 0xf942c48e6e886f 0x3922489cc3909aa 0x123c0e4839713ce) (w 0x41c72b80ff05f6 0x1ba436f86470c6a 0x10dc2418c391226 0x36b418e81ff040a))) (q (q (w 0xebe10489e1075e 0x10de3ed8e7b1cd5 0x10dc61c81c109a5 0x10de18c81c191ca) (w 0x1e243aa89191d1d 0x305427c808300ba 0x244e1048dad19ea 0x10dc489831d0381)) (q (w 0x24fc44843af875e 0x282c55c84b308ee 0x1a6c67a84fb0f56 0xc2c1848dad0fd6) (w 0x3a3a1d7c3af060e 0x29d41dc4437921a 0x11dc21b89138946 0x1fac34d8c150e26))))) (q (q (q (q (w 0x10da0e0c1c1063a 0x2484606862f0946 0x1fac34d8cf50e26 0xb7417181c10612) (w 0x9aa0e0c3af057e 0x4dc62943af849a 0xf941d744378496 0x2292317c4d71d12)) (q (w 0x11fc1d589e31402 0xeae263849b144e 0x6fc0e483c510f1 0x132441382f7175a) (w 0x167413d81270756 0x347c62984331926 0x6ac12c8c8d0be6 0xae40b981af0312))) (q (q (w 0x4d407480c70576 0xb840b481671ad2 0x191c31a80830616 0x70421b862f0dd2) (w 0x21ec5ac849a8757 0x324c4e48bcb1296 0xadc093811f018e 0x6bc2978c530576)) (q (w 0x117c4d58c8d036a 0x20c18582e10756 0x2f6a1d5c1c1086e 0xb844d585f308a6) (w 0x26346f48e5c8c5f 0x272637486e10c8e 0x128c6ea8d39106d 0x32342978bcb09aa)))) (q (q (q (w 0x16b44e48e7d08be 0xeac24184c90c5e 0xc2c0e084370106 0x151c31185a28757) (w 0x11141fb849b0b9e 0x18fc320898d12ea 0x3a0c65b80c7026a 0x4dc15d8c9f0106)) (q (w 0x6bc2938531023e 0x16242c583430aae 0xb840b48167049a 0x135c1f2830b0382) (w 0xeac3ed84d3093a 0x10de09b8342823f 0x47c744424b8496 0x1f6c0e082e10496))) (q (q (w 0x221208fc8e50756 0x47c43f876107d6 0xb8412583ab0fb6 0x92c1d58e7f0382) (w 0x347a08fc1c105c2 0x59c0d581b5178e 0xebc74243ab85c2 0x111626984d707ca)) (q (w 0x11122e7c70f1b29 0x11160e0811f11ca 0x1114652852f1d0d 0x11160e082e1098e) (w 0x5a42228b0b10f5 0x11160e0816505c2 0x26bc3db8e3b1155 0x359c61c863f0cee)))))) (q (q (q (q (q (w 0x31c17f8c6b180e 0xebc0d782bb056e 0x117c1f28d61191a 0xcbc17084d309aa) (w 0x47c61c816502ce 0x111424184c90c5e 0x20c5c943af8382 0x180c387c7b70c47)) (q (w 0x1ba43708647131a 0x132431785ad075e 0x47c22284831872 0x39c426943af8382) (w 0xebc24187db023e 0xebc3ed8a82888b 0x111437486470b9e 0x2d82222c483023e))) (q (q (w 0x134c26a8c4b07ca 0x18fc31e898d0dbe 0x21f413c8a7e8b9f 0x22046b48a0d01d2) (w 0x29dc363462f90fe 0xaec5e380c71cea 0x18142ab8a95035e 0x1b844c682e10c06)) (q (w 0x18bc3878c4d09a6 0xb8426986e1131a 0x173c0b28167065e 0x111462681c1049a) (w 0x30ea317c3af023e 0x173c31787db0c46 0x31341d781c1049a 0x134a0e0c11f088a)))) (q (q (q (w 0x188e47285cf918e 0x47c2228c4d0382 0xb844a6411f875e 0xebe234878a8383) (w 0x47c3bf80831c29 0x28dc0394445858a 0x1ce104877f098e 0x213403989131079)) (q (w 0x5543ad40739042 0x21141f283eb108e 0x26bc36f8c7d09aa 0x128c1dc863f0c7a) (w 0x20ec263883d01fe 0x20843bf807308d2 0x11141954073909a 0xb1408f80731832))) (q (q (w 0x12cc18787a080e7 0x11a453a8c80888b 0x18be3bf84c71076 0x1b1e6c48b930f41) (w 0x117c23b85fd1095 0x1b1c31e86df09a6 0x1114317883d0106 0x47c3bf884d0536)) (q (w 0xc4c3d04445858a 0x1b3a2fec84d0966 0x31f2363c2c5023e 0x38aa387c1330da6) (w 0x244e26a8847040a 0xe7c35683e707bd 0x28c06680fd0c56 0x191c35a81350266))))) (q (q (q (q (w 0x11d448986e90dbe 0x20f404186c708e2 0x111460c85fd0c5e 0x20fc41c87c50efe) (w 0x1ce03982c5023e 0xb1408f8d310efd 0x2bd42978846888b 0x1b3c22f84771096)) (q (w 0x1dfc222883b098e 0x1ce03982c5023e 0x241a08fca0b0fa9 0x2682162c31d0632) (w 0x14cc23f44458faa 0x17f66a6865315c2 0x2322317c56119b1 0x37cc27346c792ee))) (q (q (w 0x4dc2dc46cf82ce 0x375461e8c348b73 0x2202489cbfb1d16 0x3fc440494d9cba) (w 0xf2425f49c9906e 0x28de07f8758941b 0x29d606f80e10299 0x2b5253fc0c71805)) (q (w 0x246443d4b599b46 0xb746694b619062 0x20dc0e488aa97b7 0x2fee0b38df297cb) (w 0xb8c4f083091c09 0x31ae18581389873 0x3482669c4f70a1d 0xaea690c2e102ce)))) (q (q (q (w 0xfac6204d8994fe 0xccc0394c418dbe 0x38160418a009be7 0x33e6007800b19f1) (w 0x209a70ac5bf18c5 0x191c6b44c3f987e 0x39262938c1c9c57 0xbe272bc165049a)) (q (w 0x11545334e5d81fe 0x3c44134455805a 0x3232730c79f14cf 0x25644f44c8d8a46) (w 0xbc0cd49e98c7e 0x33d473187d4805f 0x327a731cafd04e2 0x3ca666cafd199a))) (q (q (w 0x39ae45688a519f6 0x39be55788c90f4d 0x386a494c9290425 0x7946d547ab8f56) (w 0x1df423488249c37 0x1dcc23487a4904b 0x1de63bc88349ce3 0x25404c838d0079)) (q (w 0xe360dd83928133 0x38721c9c20707a1 0x16e401943d1862e 0x1cce29587328b73) (w 0x34a266dc2df19b5 0x186c2674d2982ce 0x34862088d20899f 0x34f24eccccf13b1))))))) (q (q (q (q (q (q (w 0x13ec1ea4d3d83f2 0x38461728e1087ab 0x2c7a70ec2e51ce5 0x186c46d4b1f82ca) (w 0x1cbe30a872e91b7 0x13c24f9c14313e5 0x5b42b844f182da 0x290630b8a408ae3)) (q (w 0x347a146c6170519 0x278458e4d1f85c6 0xb6e4f082da963b 0x32a585c4111615) (w 0x185c33b40cb999e 0x2b6630d8ad88cef 0x38426f4c6171bd1 0x59c70e4e1182ce))) (q (q (w 0x35b630e8d6c9c3b 0x15c22d9cccf0b65 0x5a458545718492 0x1bb630b86ec9617) (w 0xfd2739c3eb07bd 0x39ac44e43f586a6 0x33ec5264e6b915e 0x33ee3c788af10d6)) (q (w 0x11fa73ac1fd1a75 0x1e47394e7b8b96 0x3445574e7d8eb2 0x3a1603a8b929d07) (w 0x3222744cc810f1d 0x2c0078011028e 0x175c18383ab023e 0x47e0ff82e313c2)))) (q (q (q (w 0xeae485898f1a8d 0x2c0a747ca87109d 0x51c6114e9188da 0x3a4e005800f0022) (w 0x3a563d680f510ed 0x14e274bc2770295 0x141334e998322 0x99e29b89d8800b)) (q (w 0x13aa29bcdf30031 0x70400c824314b2 0x3a6e39e87a489d7 0x387a74ec46710e1) (w 0x2b9c10f4e9f8476 0x3a8e1848e1e9d43 0x1dc23b5c7bb0ed5 0xc743894ea580ee))) (q (q (w 0x3aa60ec82229d4f 0x41c17c8b4111b1 0x59c2a246878d0e 0x3aae1708bfa8a8b) (w 0x1aca756c4a9167d 0x1d62757c2e10476 0x3a16413879f1d0a 0x2bf24f4c0ff13d1)) (q (w 0x96417e4b4f969e 0x319e633822085fb 0x305a758c31b1c3d 0x129443f4eb385c2) (w 0x3ade6b380189d6b 0x3ada75ccaaf0f59 0x3ade48580c7131e 0x34624f4c9e90771))))) (q (q (q (q (w 0x75469d4ebb84ee 0x3afe0c180549d7b 0x362a760c27b1a31 0x7ec04c4d8b810a) (w 0x18409d40998446 0x25a0fdc09b012e 0x131204dc09b024a 0x1e3a092c27914aa)) (q (w 0x10d42d34a559aee 0x3b1623b877e9d87 0x2f1a704c3151c11 0x14c6af8183186e) (w 0xc141888315021a 0x197a61bc27903be 0x370232fc305037e 0x10342d34d5f85b2))) (q (q (w 0x238e16c88e29d8f 0x3b260f082770609 0x35da71bce371079 0x241a765c6370d2a) (w 0xc5c45a4ecd8472 0x3b460428b169d9f 0x2cc2769c2d90f09 0x2a941ae4ed59d8a)) (q (w 0x1774542833a954b 0x2c4c1da86030d4a 0x1a5425182d31512 0x11cc23786370e72) (w 0xed611f8ebe85a7 0x18bc2eec1f91429 0x8fc0c182209d7f 0x2362b2808c9daf)))) (q (q (q (w 0x10a276cc3e50b19 0x2e456544298c1e 0x14c401b83949597 0x2d405b85aa9db7) (w 0x3b7653684be816f 0x1bb21fdc40307f5 0x23d417c440392b2 0x1bb634e868f066e)) (q (w 0x89411381b11d79 0x3af62e28ec691eb 0x260e6078983001d 0x9ec763c4130b55) (w 0x2b8c27b87529dbf 0x13dc27c85848ea7 0x3b8e1c283749dc3 0x2fea39bccd30e6d))) (q (q (w 0x27bc3004bfb8fce 0xf0c1e6854c93df 0x3b960bd891e99a7 0xe2773c819113a) (w 0xe62c583950366 0x16920d9cee71001 0xe562fa8a7114a2 0x148c28881ab1945)) (q (w 0x22341ae48019a92 0x13d427c854c94a3 0x3ba6502880a9dcf 0x2202775c6151161) (w 0x21ea776c8ab18fa 0x202a777c9af091a 0x32d60418843196a 0x62777ceef0d2d)))))) (q (q (q (q (q (w 0x18544574ef18106 0x3bd607f848c9de7 0x1f7a752cea507bd 0x3b544254ef787ee) (w 0x3be61fa8a0c9dab 0x29f277dcda90ec1 0x3fc3a64efd819e 0x3d43a64eff873a)) (q (w 0x33c572474d873a 0x3c0e03b892a9e03 0x2c8a77fc1c91dfd 0x1b4e1ce89190da6) (w 0x33126dfcdbf1ab9 0xd4c25f4cc589ea 0x7246ce4f0586a2 0x310426a4f078ec2))) (q (q (w 0x2a22620c3eb00f2 0x9346294f0987ee 0x1d6c733884a9e17 0x37044c68bbc9ccf) (w 0x25fa5dec7451506 0x9ec0a4497f82f6 0xf3476e4f0d810e 0x100276ecbb109c6)) (q (w 0x10941f383e91492 0x2cc4589869f131a 0x109630987451482 0x3c3e1f589511189) (w 0x2464788c3d71645 0x1cd432389af1e27 0x3c5624e86130e8a 0xd8c2044f1794ca)))) (q (q (q (w 0x37044c68b7a9e33 0x9244834f1b8e8a 0xf243f14f1d849e 0x2ef478d887e8fc7) (w 0x299424e8f17107a 0x2a8c5828a0c9e2f 0x3c7e2048ef4941b 0x3c52790cdf309d5)) (q (w 0xf3451f4f158c2e 0x11e43f14f238792 0x2c45764f258786 0x30f45414aed8012) (w 0x94409b8de09e4f 0x37861e783cd0792 0x18143b0855717a5 0x263458983e507d6))) (q (q (w 0x3c5c78a86170e8a 0x3c444a64bd3893a 0x1d145898647135e 0x3c5e44082f30c26) (w 0x3c5a794c52f15e9 0x3cae5e9849d14ca 0x3c5a496caed1259 0x3cb65e9849d065a)) (q (w 0x12fc6f08cb71d49 0x1b54272894b14da 0x22ac7768a0d073a 0x220444c84c3093a) (w 0xe7c05582f88dab 0x2c8c77a84d1083a 0x18f44ac89af0dbe 0x23141b483630c7e))))) (q (q (q (q (w 0x1fa465b8771166e 0x17d2055c0ff112e 0x10d42d389ab125a 0x3784055439f885a) (w 0x228c1cf84bf0157 0x3cac79686d51dba 0x3c145e9888101fe 0x1b56179849d0986)) (q (w 0x19ce17c86730c05 0x1e62496c41304fd 0x2f6452947998162 0x2cde30c884694a7) (w 0x2dd25e9c4030c7d 0x168a5bac3c9079e 0x1692752c5f10a0e 0x1b6426c863505fa))) (q (q (w 0x3fc1ce8c7d0e0e 0x1694173892c85fb 0x1c1e4d585f50b46 0x24b636a8f1510f5) (w 0x22c2775ceeb116d 0x120236ac6d5125a 0x24b636a84311e0a 0x3c5636a86171635)) (q (w 0x161427285eb0b45 0x2a0a795c9d31546 0x3cb622f849d14ca 0xb8c15d8e210571) (w 0x3cbe77b8b269c43 0x117c24e8c731099 0x22c2798c6d51e2a 0x3cae1e6844b1e56)))) (q (q (q (w 0x228c78b80ab1cb1 0x3cc44968f2b1dba 0x220445c84c3097e 0x1b542188f151132) (w 0x1b5c6e440ab893a 0x1e3236ac3f70d1e 0x1f7c4a288a915ba 0x13dc5ea48999216)) (q (w 0x2262496c4f502d2 0x30f46394add893a 0x127456e8bd5907a 0x12743114add9386) (w 0x13541eb8d469e2b 0x26bc4c78945091e 0xf5e07f87451216 0x266e17d82291335))) (q (q (w 0x143a78bc9710261 0x13d427b89d308ae 0x3cc61228b9e9e57 0x1302799c561173d) (w 0x2ec427183cd175e 0xe861a883a09763 0x276279ac49d07ad 0x158404682450d5e)) (q (w 0x31c3128ef48d5f 0x18964858ae50dae 0x2c4c4c786d71e25 0x2f5424e89c31216) (w 0xa5c1754f13893a 0x3ce60418d4a9e6f 0x24e279dc61f108d 0x11723ccc4590f32))))))))) (q (q (q (q (q (q (q (q (w 0x3bd441e4ea59d4a 0x1b7c34f8107066e 0x2dd45e584d50dd2 0x10b4260832703fe) (w 0x113409d8ea507ee 0x12742918f3b1e6e 0xafc2df8a710be2 0x2dd617986530f32)) (q (w 0xa443ea81ff0fc5 0x294c5d785a50982 0x194c1d08b7509ca 0x2dd62df8a7117b2) (w 0x169414883250fa9 0x2dd425d852909ca 0x17c43298a7117b2 0x2dd60558f130b7e))) (q (q (w 0x279c1e186b11c25 0x294c2b082971b1e 0x2f6432983a11762 0x21ea358c5bf14e2) (w 0x14b41c28f3b0c4a 0x1e645ba86b10976 0x16fc3298bd90be2 0x2ac179849d1e26)) (q (w 0x392c30d890c870b 0xf5e1eb82f310fe 0x21fc30d82fd1c8d 0x13843c242fd8c36) (w 0x1e6630d87128c4b 0x1eac4838ddf0f11 0x195c3f182470106 0x2dd6067890e8f57)))) (q (q (q (w 0x21fa709c61b140d 0x14346614e4b8c36 0x9fc058845d0a0e 0x13045368ebd0526) (w 0x1302283c2430fc6 0x171430485c70f56 0x182417e83d68c13 0x17ec24e85070032)) (q (w 0x2bb42d543d785e6 0xbcc1eb84e51782 0x182417e43d78742 0x94412180191c62) (w 0x13041e487e3154a 0x17ec24e83d7085a 0xe840558dcd070a 0xc6c576827e87af))) (q (q (w 0x3c8c260842d1d7a 0xe1417983d71762 0xf5e1d080ab1b9a 0x141e43d89df1e69) (w 0x2ac1c2832107ae 0x18264ef862287af 0x29b42728eaf1c9d 0x1eae12187e30982)) (q (w 0x6427482fd1be5 0x2ac2fd849d0f56 0x1eae4c78e6e85fb 0x21fc661c61b1be5) (w 0x643d5868f1cba 0x6bc15d8659018e 0x393c12c8c4305c2 0x1b2c1fa8ebd04a2))))) (q (q (q (q (w 0x3c8c2b08a3f0982 0x2ac6e682fd1762 0xe141eb85070742 0xbf605583850642) (w 0x16fc5388e4f0e0d 0x2ac179838505fa 0x10c41d0848085fb 0x2ec479143d785fa)) (q (w 0x3bdc44445078742 0x270c58d470793a6 0x33142dd47ab85fa 0x3a96213833a9637) (w 0xf5c05583210f55 0x1eae79d84d287af 0x3fc72e8b410919 0x1b7c08386e90c6a))) (q (q (w 0x13943a387aa9683 0x117c22585a31682 0x10c426083cd0792 0x2ac17e83d70b7e) (w 0x3d43434e5d893a 0x3abe0e384e48d0f 0x112c49c85a30faa 0xd6472e831b063e)) (q (w 0x2ac2df84310982 0x16ca72ec2fd07ae 0x27dc11484c10792 0xbf4218849d08be) (w 0x397477bc87b107a 0x3cd6208887a9e27 0x2ac1eb8e5d1e26 0x21046b986d89cbb)))) (q (q (q (w 0xafc1ce83210916 0x274c4f0888907ee 0x127472e84bb10ea 0xbf41eb847d0156) (w 0xa4c22585a69113 0x14bc2a689e719ea 0x1eaa72ec5bf126a 0x16fc22f8e5d1682)) (q (w 0x1a1e34387b08f57 0x18fc05f89af1e3d 0xefc1f4811b017a 0x134444587b10f1e) (w 0x1a1c31c86df01fe 0x1ec205ec2f30b1e 0xbec038868f1bfe 0x8ec0df8e15044a))) (q (q (w 0x363c2a880ff05d2 0xc7c18d80bd0032 0x117c21d87ab0822 0xf0c77b80bd8b7e) (w 0xd641d983c9079a 0x22245d884310982 0xbf41eb849d0156 0xf341e180bd1e6a)) (q (w 0x13041ac83b30792 0x2ac218849d1762 0x2f644482fd07ae 0x2f425e8b1b14a1) (w 0x10c41eb847d1112 0x2a62055c0ab05fa 0x187442640bd819e 0x1e8205fc9b3116e)))))) (q (q (q (q (q (w 0xcda08dc845158e 0x3bcc77542fd884e 0x1edc55088aa877f 0x13460788b0887af) (w 0x18e63c987b5103a 0x1a1e44086191079 0x20dc3cf8bc31d09 0x2df43d747ab904e)) (q (w 0x25fa245c48b073a 0x1e44bf48898106 0x210c4bf880a9367 0xe746204a998106) (w 0x12fc1ac8aa29637 0x2d0678284310902 0x39225bec39d1351 0x2f645064bc382ca))) (q (q (w 0x363e2168ec29883 0x10c425f83c91681 0x102407c8c7c9683 0x11bc23986d707ce) (w 0x2cc455e8b130fbe 0x28343f18bac957b 0x1d641228abd106a 0x163c24e843b1352)) (q (w 0x20dc414882b14ca 0x2ac417839d1042 0x1dbc3b18abc941b 0x10ec7338ddd0ed2) (w 0x29942c7849d157b 0x22dc65b86a69bff 0x2a8a6ffc49d1bfe 0x37fe77c8dff1dc2)))) (q (q (q (w 0x2bca724cbbd0849 0x104c2d34af38326 0x2e3c02a82ff0292 0x2ef460c4e5d830e) (w 0x13a472e87eb0e26 0xc4c1878a65093a 0xc4c2bc8c6f1ccf 0x28346ff824515e6)) (q (w 0x127477d4a0d8986 0x235c7334dff94ca 0x20f46ff824515e6 0x12745068881104e) (w 0x37c2506c4c30156 0x3a2a55eca65157a 0x2c6c3ad4df18dbe 0x12743bc4b1b908a))) (q (q (w 0x31026ffc0ab0ef3 0x24ba551caa31172 0xfdc58a4e67923a 0x2c561ce87df07c6) (w 0x22a4169846f0811 0x3e458a87d9110e 0x252c4c780c70266 0x379c22f837d07ce)) (q (w 0x2c4c3a4890b1806 0x20c2c7843b1506 0x2834532801905a7 0x1022443ced5093a) (w 0x1074052847307ce 0x1f7c5418b131806 0x221c44b88ab116e 0x29942c7849d0876))))) (q (q (q (q (w 0x1312239ca0d0032 0x28360ca888781c2 0x11cc58acb411881 0x2a8c5de887e88e7) (w 0x21d4440883d0d0e 0x2b72239c49d08e6 0x13945368b2707ee 0x26a43ac4aa388e6)) (q (w 0x186425f87e3048a 0x20bc41b8821073a 0x139453680ab093a 0x2245e84add88e6) (w 0x9140058011001e 0xd643f1823f0472 0x29b456e8b8d097e 0x2b76551847309ca))) (q (q (w 0x20dc30c88230849 0x2ac2c78821093a 0x2732212caa30bae 0x202a30cc22914ca) (w 0x186404188431302 0xf2453285890452 0x139453684bf079a 0x186656e801908e6)) (q (w 0x24ba1fec44f07f9 0x3ca40908313001e 0x186413c8a7b07fa 0x10945c684bf06b2) (w 0x29b42618aa315ba 0x2f52212c47309ca 0x14bc7664619893a 0xf341e485850fc6)))) (q (q (q (w 0x11c45248dda9547 0x1e146458c7308ea 0x20f43e7887310a2 0x1d1431b898d0d2a) (w 0x3ca4189890695bb 0x204413c8a7b07fa 0xecc55187f715ba 0x1a1c30c8b8d097e)) (q (w 0x29b42128881104e 0x2ac24e847309ca 0xc7469f43b38986 0x139458282931cae) (w 0x10d453684310b4e 0x333c3f184bf085a 0x156429f43fd8486 0x106c536840909b2))) (q (q (w 0x2a412887e3097e 0x252c63e84cf1cfa 0x1d244d78a250dbe 0x10ec54487450c6e) (w 0x64414858f093a 0xe7426183b307fa 0x2ac41b8615105e 0xecc18580ab106a)) (q (w 0x1adc73e44258986 0xe7425f86171bc2 0x11ce41788370032 0x11ca267c9bb1255) (w 0x2c542728a6d0616 0x130c05583fd084a 0xc2c41343fd8766 0x130c1d980ab07fa))))))) (q (q (q (q (q (q (w 0xcd621383348767 0x3972080c1010299 0x34fc55e823d15e6 0x1274187831309d2) (w 0xff64188f2b0b1e 0x2fc42382d31161 0x116426242d38032 0x11ce6b7818b084b)) (q (w 0xecc1fe849d05a5 0x33d2169c0ab0986 0x94295822703aa 0xdc40c9845d0a2a) (w 0x77c05d814c87fb 0x14542ce8c2908b6 0x61c2958a710bee 0x484094831319ea))) (q (q (w 0x33d2094cb5707fa 0x29c418783fd8626 0x3012094c1290b36 0x2d5c1fe8619830e) (w 0x20c4094844b08a2 0xdc40c985168253 0xc4c6418dd88327 0x2e3425f83590242)) (q (w 0x2ac418812914da 0x4a626182d30766 0x1b62080c1050201 0x1274074848d1c56) (w 0x20c32f8b1a820b 0x24bc182804f146a 0x17dc2ce8255036e 0x642958a6514e2)))) (q (q (q (w 0x13e24e80ab1062 0x16b467186d11155 0x1c0418285a7037e 0x1452246c4d30dbe) (w 0x6b42f94687835a 0x114424685150b3a 0x2994027845f0896 0x33d429581270242)) (q (w 0x13644188313061e 0x127405583b30986 0x2c6a027c12905a6 0x3a246c4d512ce) (w 0x41449746b78626 0xac22e83f70b3e 0xdc45068517072a 0x399a082c0191062))) (q (q (w 0x1ccc35b81050242 0x4164188b8d06b2 0x1e3c090c0cf1acd 0x3cb408243959032) (w 0x4a40278a6d097e 0xecc26180ab05a6 0x20c2027c3b310f6 0x130c055804f0616)) (q (w 0xefc44c404f8766 0x2c9c1fb83b3093a 0x21ec02784e514da 0x2cdc458404f8766) (w 0x2c6478d8846820b 0xecc02781051162 0x2ac418830b093a 0x1df2027c3b30986))))) (q (q (q (q (w 0xb2c19b41059256 0xf341e189988253 0x21477c858a85a7 0x88c0c28147170a) (w 0x2343ea823f0442 0x211c0948818811b 0x2fc31b8695115e 0x9cc13e808d0616)) (q (w 0x10b421a8d6f0b4e 0x3b7416984bf198a 0x37fc02784c303c2 0x1a8457c82a6817f) (w 0x31ca094c963129e 0x109c094877b145a 0x202c77487028253 0x258c4a781291086))) (q (q (w 0x10b421a85a704b2 0x127400c8f23097e 0x3b741968f05017e 0x37fc261830b009e) (w 0x12fa094c32d1e2a 0x35ba1d9c35906b6 0x34f2368c42d086a 0xecc2a8845903ca)) (q (w 0x35bc25f83c3079a 0x13c76e86d115f6 0xecc094870184f2 0x356a05fcdff017e) (w 0xf343f185510452 0x222440c41298786 0x39244104703913a 0x22265328823106e)))) (q (q (q (w 0x29b45ab8a7107f9 0x12fc5d6842d086a 0x34da1fec3b305a6 0x10b421a8b5714e2) (w 0x184c3348c7e9133 0x15440df87e30452 0x226425f83cd0786 0x361c69d492f94ca)) (q (w 0xf345ab82530aa2 0x2eb445c844b0ad6 0xff400c892f087a 0x22241d98f050986) (w 0x163c055804f017e 0x10d45294253893a 0xecc78284bf175a 0x6fc532870287fb))) (q (q (w 0xf0c16985510032 0x222412983fd079a 0x2fc055858f093a 0xe7a129c04f1dba) (w 0x3c1405f84bf175a 0x94c1d9804f1dba 0x1d644d98018873f 0x20c43f18de10486)) (q (w 0xf341e18551037e 0x20b44048617073e 0x3b7426180ab106e 0x94c1858253009e) (w 0xf944d642538986 0x6423c80830b12 0xa40038c2d075a 0xac422e835f06ea)))))) (q (q (q (q (q (w 0x10d42fa85a7055e 0x159479284bf085a 0x12742268f29182a 0x33d21cfc0ab1e0a) (w 0x1614590854d0a5e 0x22e422583cd1e4a 0x2fc1cf843d175a 0xecc0278edd1e0a)) (q (w 0x2994055883104a6 0x15346998cf0873f 0xf0c1e687e31e4a 0x3aec70d43b385a6) (w 0x15442b58d331a0e 0x12fc1e683c30a9a 0x13c05f839f0da2 0x49c790439f84a6))) (q (q (w 0x38840f18a74824f 0xf341e1854d0aa2 0x6418e812707fa 0xc2c41b86171be6) (w 0x2fc76e8253073e 0x2fe02784c30156 0x1e12046c1e10119 0x2343fb80830f72)) (q (w 0x169c12c827304fa 0x3c8c25f842d086a 0x3b74782881110ea 0x13c41e82cb10f6) (w 0x21fc40880ab104e 0x209c261830b017e 0x2e8a046c0bf0156 0x161433184d90a32)))) (q (q (q (w 0xf341e481290a9a 0x1fdc0bd887b0786 0x2262093c82705a6 0x21dc09384bf175a) (w 0x209c43a804f1dba 0x23405f88110156 0x2fc41384c30616 0xecc43d408d8156)) (q (w 0x12fc1698edd0e02 0x2ac413808d0da2 0x377a027c0bf009e 0xb246b9408d8106) (w 0x117c269877d0dd2 0x29c479b40bf893a 0x208440480bf0ca6 0x13c3bc85bf12ba))) (q (q (w 0x1b5c71d41278156 0x209c3cf81299216 0x2ac41a861b105e 0x94e02781270642) (w 0x94c1cfc4111061 0x49e055804f024e 0x1a744a28ac909a5 0x186c79982290676)) (q (w 0x20c7284253906a 0x1a7431982cc8767 0xa5c193833703fe 0x2fc3298a53057e) (w 0x20842df849d0742 0xa5c32940bf92ba 0xc945d68a6f19ea 0x20ac05f84bd0976))))) (q (q (q (q (w 0x372c2a985bf1012 0x2ac0938dff073e 0x187438340bf809e 0x49e43a88951082) (w 0x21121fec9711acd 0x22a221ac7a10fde 0x29da25fc7b5158e 0xb2c5af44c3819e)) (q (w 0x12fe24e84bf0ad7 0x1f8c48e8ebd0981 0x2c5c1228af303be 0x270c25f811a8c67) (w 0x15448e411b893a 0x251461e84d2897f 0x20f416583370d3a 0x270c24e811b10fe))) (q (q (w 0x26bc55087b08237 0x21ec4e188a50e8a 0x1d5c31987ec8e03 0x377c4d480710106) (w 0x20441ce879d093a 0x13c08d88171032 0x2a9208dc9c3017e 0xf2424e81270742)) (q (w 0x46c2728baf0982 0x46e24e8701009e 0x252093cbb1009d 0x6ec1d6805100ae) (w 0xbfc62185510276 0xc5475e8d7f1cca 0x28fc26083f50622 0x37341d085610a0e)))) (q (q (q (w 0x130c3c74051809e 0x270c43d87b1118e 0x49c05f80511032 0x18f409940518236) (w 0xc5c028411b8d2a 0x2fc186804f017e 0x334c2604051809e 0x6c40214127975e)) (q (w 0x130e21888988087 0x2f2c4fb848d1079 0x3532246ca351e76 0x26843ea852f18ea) (w 0x1232283c74709ca 0x117c12a81b7013a 0x16fc2958a711a9a 0x387a04ec13b0032))) (q (q (w 0x111212ac3150622 0x186404e444599ea 0x112c22885a309ca 0xf3c72f850714e2) (w 0x183c18883150792 0x127421d84c30982 0x14405f8dcd0b7e 0x112c49c409d809e)) (q (w 0x397c17f8a71079f 0xc4418a83c30aa2 0x16fc21d84c10c1e 0x29c418a8de2891b) (w 0x1234216843116ae 0x2fc04e855309ea 0xc3402780510b7e 0x2fc18b804f017e)))))))) (q (q (q (q (q (q (q (w 0x13a455c4051809e 0x3b040b1409d89ca 0xc4472f8d7b05e2 0x2a942c28a0d0a4e) (w 0xf341e486d10876 0x116c53a88f6817f 0x10c60c88c37098a 0x11ce6bd860d08e5)) (q (w 0x442246c2791689 0x11cc733848d01be 0x373450684310622 0x130405f809d0742) (w 0x1b440278dcd0742 0x37fc18b80511bfe 0xb643be409d809e 0xf941d98018817f))) (q (q (w 0x20ac2b08a3f0d5e 0x1e7c41a88210c3a 0x3c478787591062 0x12743cf83a11762) (w 0x1874413809d009e 0xece0558821106a 0x13c24e80bf04a5 0x12ec41880ab106a)) (q (w 0x2ac41588210766 0x49205fc09d009e 0x397c53a84c50312 0xb4c2a8831103ca) (w 0x2ec426083cd0786 0x1b4421d8dcd024e 0xc5c0278051062a 0x276027809d017e)))) (q (q (q (w 0x13c04e830d1bfd 0x113473a8588813b 0x20c422f8245162e 0x350c26a84d307ca) (w 0x6408380710dbe 0x20ac0468aa11bbe 0x2361ce89a90eb2 0x1e7c25d8a6f07a1)) (q (w 0x1274417895d011a 0x13c04e85bf00a2 0x23605588271056 0x2eb4537844d1829) (w 0x16fc25e83250976 0x29d435840bf9056 0x91416689251172 0x1584093809d00a2))) (q (q (w 0x34cc7314253809e 0x20c72883e502aa 0x15846c382530032 0x49c3cf88271056) (w 0x14404e80bf1762 0xc9a093c0ab009e 0x10f422589e71642 0x3c3c3ac812714a6)) (q (w 0x25741d08bb101e2 0x209c04680bf0f3e 0x144055849d1056 0x236027809d0b7e) (w 0x34cc329844f0571 0x2fdc13c8d6f062a 0xe7c04640bf8b7e 0x13c028809d017e))))) (q (q (q (q (w 0x37c0a4404f8156 0xae2028c2bd1892 0x27ec67b808d852e 0x60c61482ba813b) (w 0x94113409d813a 0x2ae13b82b50296 0x1e4205fc0251a29 0x104445a412781a2)) (q (w 0x25e2129c617115a 0x88c00c42d381a2 0xece03880790743 0x40a1e6c52f0ffd) (w 0x201c1e6410385ce 0x10440b3852f05d2 0x68e4b981a287a3 0x272a218cd4f1011))) (q (q (w 0x13c2227ccd10106 0x25040d14473848e 0x1fc053448d8b7e 0x12ee2e08a70814f) (w 0x1e7a25ec9770891 0x130e413882f0fde 0x3332274c0270339 0x32344d58afd052a)) (q (w 0xb9c60b44f185c6 0x36f4111450785d2 0x23244e746338442 0xc1c00846af8262) (w 0xae46448d0901ca 0xc2469089e119ee 0x6fc49446b185c6 0x1c062a48c288da3)))) (q (q (q (w 0x1c1e23884750d59 0x17d23bcc29905d5 0x34623f6c2df192e 0x128426a47ef84de) (w 0x12c31547f787ce 0x1ffe26a83df1afa 0x1512403c1091a01 0x325c6cd45458362)) (q (w 0x15b45d6482b85be 0xb9479485870196 0x39243ac1650a5e 0x2e42444c007001a) (w 0x80454b48998ade 0x3402c49258e8e 0x24a60f08a2080b3 0x1e4230ec61d16bd))) (q (q (w 0x49c436492f9abe 0x25064aa848e824f 0x22ca4aac0cf0f21 0xaea4aec61b04a6) (w 0x7840c182b70156 0x1d2e3a5883c8157 0x340a4b3c29705e1 0xabc689497184ee)) (q (w 0x1dc3ad49779a2e 0x63c13b814692f3 0xae24ccc2bb0572 0x64428b49ad85ca) (w 0x273e1ff85c89367 0x27de79d8d9b1385 0x210c2c384db1749 0x137c0f48c83047e)))))) (q (q (q (q (q (w 0x14bc0df8849108a 0x10141d1880483d3 0x37242478cbf02fa 0x23a436b82ef0a02) (w 0x136c346868f0d16 0x395442482631446 0x270c2eb884509ca 0x210c41c87c50bf6)) (q (w 0xc8c3d080f5050e 0x1b5417d417d94ca 0x154427381bf0b4e 0x20f407a817d0a9a) (w 0x1e8424e84b7087a 0xc8c1498a1d0bea 0x14bc60c829b052e 0x16145fc88990a32))) (q (q (w 0x210453289c30e8e 0x22e42fa417d9e76 0xe8e14d8297143a 0x145421ec0cf1969) (w 0x34443bf847f08a2 0x6c42e580190bee 0x1e6c11481ab047e 0x29944e1852f0b0e)) (q (w 0x1b564058f3b1082 0x1c8431a80ef1445 0x98c42284db0b2a 0x16fc2ae88491bf2) (w 0x29944e185ad0b96 0x34da402cf3b1082 0xa7440286111172 0x7e40b288410746)))) (q (q (q (w 0x210c18a882103fe 0x1e844e18f3b1766 0x342a402ca65064a 0x8840c782b306ea) (w 0x139c75f84348567 0x2d2c41d83850106 0x10b43bf82b30032 0x22e441e835d0bea)) (q (w 0x184424e84b70792 0x2e7c0fc83e51082 0x2ecc18a882103fe 0xc943d089c31e76) (w 0xace402880b14ca 0x1ae46008e3307bd 0x211426d85010dea 0x1d6c6fc81730766))) (q (q (w 0x17b42ae8849193e 0x202c15985cb0b7e 0x161c4218519100a 0x7e40ff83151766) (w 0x21041d183e51e76 0xaea159c9c314ca 0x6ac2e58d1119da 0x161c3cd82e51e52)) (q (w 0xacc60c852f0daa 0x210453289c30746 0x114c1c742b39e76 0x17d40be880b0572) (w 0xa5c1498a1d1042 0x14bc60c83110536 0x3cec15985851132 0x5f630f8a651386))))) (q (q (q (q (w 0x272c0388083154d 0x30940778ab08567 0xc4419188210f42 0x27dc5d6883b0efe) (w 0x270c6b182970bea 0x5f479d856d09f2 0x30921c2c61f14ca 0x28f21d1c35f0a1e)) (q (w 0x6465c8c8302e6 0x30642b088451386 0x299479d856f070a 0x7a21d9c61f02fa) (w 0x1fc46a182230506 0x23a44c4824f0766 0x1dc04186c90eb6 0x272c22380e900e2))) (q (q (w 0x212426f83a31562 0xe1460c852f0ac2 0x3cec0be8a650ade 0x20ec06884691386) (w 0x145461241e98c3e 0x6c40d682b306be 0x306429781e91a9a 0x5f4532856f070a)) (q (w 0x20ec23489c31e76 0x136c5a141e98c3e 0x14441f788430eb6 0xd7442484df0b16) (w 0x16fc0d881ad019e 0x17dc1ce880b0b96 0x2eb441e8af50be2 0x14bc3bf81e9098e)))) (q (q (q (w 0x158442283851832 0x3cec30f856f0ada 0x29940be84f90aae 0x3c4714417d9386) (w 0xa5c2fa41e981fe 0x1f32159c5cd0507 0xe8e01983858622 0xece0688d7914f1)) (q (w 0x10b61af80711395 0x337a36ac3c30759 0x2c92402c00f0016 0x2a6a421c23917ba) (w 0x34ea4dec077137a 0x109c77449c3852e 0x27de117876e9397 0xeb24dec0dd1379))) (q (q (w 0xd7c28949fb801a 0x2bbc55b84de943b 0x2462510c52f1372 0x2022516c0ff15ee) (w 0x246e48d882d1302 0x2c4a51ac17d13b9 0x1abc4134a3d82fa 0x370471b46af9cde)) (q (w 0x5f419b8e3694cb 0x2a8623488e694f3 0x2a8e2a683c10d95 0xb94552c1830cb1) (w 0x2c3c1c0850e954f 0x2af66078224956f 0x242a563ca090891 0x2ad400c4add82fa))))))) (q (q (q (w 0xa6c14985a695df 0x2c3e0ec8bbe95ef 0x1b8e15d86e30bed 0x160e2c185090441) (w 0x2e3c2848b790f99 0x2c560f08da50442 0x386258dc4a309a5 0x30fc2614b218626)) (q (w 0x2d061738e2c966f 0x2d0e18383090f99 0x1de62f887790bed 0x3a6a5a2c9f91671) (w 0xc340c04b85991e 0x2e965a2880e9723 0x8825d8ce150441 0x2e92274c22309d2))) (q (q (w 0x19ec1fe4bd182fa 0x78450a43fd901e 0x69e0d38b6e97ab 0x2e444c2861d1075) (w 0x10446e14b6f8bae 0x2dbe5b7886f10d6 0x21bc2918bed1621 0x17bc5398b769723)) (w 0xb7790de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1425454),(14,73450729886136926427529384),(16,62871522110316105037914252),(23,1035937327380496551),(25,117660630597718),(27,954875282531164297),(28,596757224603021240072737521798),(32,37782621509041917975085085),(33,76473745663680668939722921),(39,133605495619799),(40,64986515114354248252702858),(42,96768768655499),(44,96768768565387),(46,1062978719843827886),(54,544755278406032920444406988938),(57,100613904400431),(69,11678122127),(70,100617462104214),(76,435807790716392139002450395270),(77,7674638254518985408648),(78,68915671624572380950904982),(80,576519582752784426),(83,282270278373146871828672798730),(85,71031291813405979881840778),(91,133605830647955),(94,95666102001689),(95,824254950485975175),(101,76171514199765411257778348),(118,15089733908563463725062),(121,13651113095330943262770),(128,1022419930287661190),(129,1121515068766822581),(130,1288131751902109710),(131,3383643),(135,98416760938634),(137,119859250954395),(138,3383607),(141,21542158350),(142,9335137998015349260457),(143,9298280515572252205233),(144,157233854144537),(146,73450729886136376067539078),(147,133055269191703),(148,70375925571613),(151,188567989174286),(159,10847144907794660253702),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(170,1085496716772614289),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(184,194621209362531),(190,1572993),(191,1139539913509396685),(192,117660227911766),(201,1040455773166362759),(203,819750800968704134),(204,1035927981531660455),(205,1035923583082487942),(206,1035927981128999046),(209,76473745663681218024734920),(211,259998239548003133278443110434),(217,767595368392434672892146884658),(224,1085473625350676640),(227,75264635322574957832405161),(229,2170465435547780508135207559380998),(231,576524531696156722),(232,94911671576630320557309996),(233,10994736881380184383498),(243,837765199746654346),(244,864759304283488283),(245,1053944578930204810),(248,7017998479299053705291418459914246),(249,3166841946426044148032764345832170247262806042),(253,62871226962398280093360264),(293,869295894494945425),(297,1121529361075282034),(298,139104328573096),(303,12282405030),(304,9003105606937009897652),(307,623996742093032377854448730280),(308,11289920813158069854226),(309,1121528812326486185),(314,1085497264984948905),(319,837769598330101906),(320,1089973376620331187),(321,136905573990581),(322,1089973376486105234),(325,1414189110826254383),(326,562998336295469085),(345,139104932790453),(354,981890832914423898),(358,1139543212648169648),(361,396364600662245401),(363,626472924366164552817562976456),(365,623997044361407791257462661287),(374,136352328261814),(375,3449203),(378,76473745632148873740386504),(382,1441288232415264833),(405,138551351525532),(406,16913465473),(410,614073270333000325214272536590),(422,869295894964699280),(423,14794739153262386675778),(432,70374583246870),(435,576524531696156754),(441,1085494517279621265),(443,4722911482202406191160),(445,1515585),(450,9335016374433171701846),(451,7416487435123968778406),(454,15637487750),(455,1121530462466654392),(457,130302598029450),(458,157246270390319),(460,1135041812513890484),(463,1139547607875928122),(464,96768432914478),(465,9335016377181950771286),(466,9335137971074227364009),(467,2434136767347830231678982132613144),(469,981870489264152590),(471,126450683027543),(473,4243161012903637893145),(474,1085468127255666827),(475,183624683593798),(476,157236270161967),(479,138555110064257),(482,129207784546474),(486,1121528812863496361),(487,9335174031209475530930),(488,1121529364297031849),(490,76473598089726430331855014),(491,104581381609606656260014171),(505,16107839632),(506,14295900304),(508,157236001693710),(509,19109680895795185690677187267669344262),(510,7896026165962627997734),(512,297140974714950986839901093940),(513,1878134643665625147),(515,12470404365078758055954),(516,282280555275775397087943393298),(517,12470512453668838203410),(520,139104932995265),(523,70374851567663),(527,846853145309220565352855535686),(530,8966086009753754329254),(531,136351656190009),(532,9335137994166387826864),(534,896294946834407449),(536,69520097636370898410143791),(538,70729244699792236700237838),(539,869295894964707473),(542,569510453225519532100202913817),(543,576511335945920538),(546,76473745663674068514472104),(550,1121529912375042229),(551,76170812696490282544652313),(554,14564253847),(569,9187564032779745763501),(572,129206173704365),(581,104580717175522187203534930),(582,76473745663681218024767700),(602,2515266406971510306941989988876316),(603,1139536064883155144),(605,1121529912375287977),(606,1292580927314640918),(607,73449143430113391803678854),(609,70730204065627242857185294),(610,1094477526070509718),(615,184171888844814),(616,1288079524898250777),(622,166029410254886),(623,16242262243),(624,1693419988129865753),(626,15705358563),(627,16242229475),(628,8486322025807343861928),(629,8892199938872944361518),(632,5050919227134030554134161994924200),(643,75264044855604722401665196),(649,1044962122311188519),(653,2454431560583041301546289728946210),(654,238050374803478),(655,1621353597059530792),(656,108816532174561988472799270),(666,1080992019110232232),(667,106115154428032),(668,9150666051479267508390),(674,8929061901823307538601),(681,9335174031210683580598),(686,1085492868750647441),(687,238050374803503),(693,70376864882743),(696,1121528812594897041),(698,1135039063399415980),(699,9335151511563212128460),(700,1135037413930541228),(701,1135039063399170220),(702,8892294512816187121750),(705,72846377854976078946623658),(712,1121529913046393045),(728,113643749955256794804297784),(729,1085489020795486384),(732,963872585375948886),(733,9335137998015148269772),(734,13724936103172250435636),(740,576511335945879578),(743,1585403424383434844),(744,9335169527061703000269),(745,9298262511619103187123),(746,1135043461982617780),(750,1139543212648317101),(756,102266796662930),(766,76473745663672971284644009),(771,1058448728716075162),(772,16644964444),(777,3539072),(780,1121523314097250473),(782,8120705080),(784,14351864145614343323654),(785,136355549020252),(786,13872933394676588429367),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,76473450479738993033724076),(792,216198623187353614),(793,8597218666330316988586),(794,3547451),(795,3383424),(796,10552654602935479500891),(797,3514653),(798,3383583),(802,8590147598),(803,3547423),(804,14499591230488700059682),(805,14647165183078376472610),(806,14794739135668052885538),(807,1450049),(808,3186987),(809,1139547611231617208),(811,1085497268072095913),(812,828762948562706598),(814,532528),(815,463043377573878745002741719054),(816,2973999),(818,8523422688884007772335),(820,3547439),(822,132506990739629),(824,69823878608786598065922194),(825,7708093149182888026352109174087706),(827,1292669994602045532),(828,1094477525197996179),(829,14362787863),(830,31131869222130632009891854),(831,9187582063123052830896),(833,3547447),(834,1135024759613431856),(835,1044962120432033961),(836,98414881103898),(840,1711498159119638620),(841,80273610948675),(845,98967590600728),(847,3547457),(848,576491542320398358),(849,2028448957264014187361744988487686),(850,14942313105852063088706),(851,8120926288),(852,1035908187906162790),(853,8120926233),(854,15052993570294320398402),(855,1288149352678916118),(856,75264561580627512442446007),(857,1040432681274704047),(858,3383631),(859,8412557569709195894923),(860,3514703),(862,3187027),(865,856749416570244497907391094810),(866,414381199000289294),(867,188572351553558),(869,1062978719844090060),(871,8929246551057766998185),(872,770141927713751054),(873,481935743770910734),(874,121510666264714),(875,3514715),(877,71335294308874647374266543),(878,131951194357894),(881,75264192524140601371189414),(882,1044962120432017583),(883,702641815480746012),(886,129361814882706616601763866),(887,96768768712870),(888,576508586428514329),(889,1089990971155439762),(896,8744815161657745858729),(897,8855473083359028437034),(899,15052993573043099418649),(900,2974031),(903,481935743770640398),(904,9150404801458388541468),(905,1116991675178483832),(906,43985431379982),(907,3383667),(908,3416435),(909,1418697662014439474),(913,106394807264085375810707536),(917,1053922586415644778),(919,4612231017761222754360),(920,75264635363083714307678375),(921,1121523315976626345),(922,8389353552),(923,9150666051479267909830),(925,66526628028441),(926,70377133506589),(927,4722659249284373151770),(928,1504258906229702730),(929,98417969029258),(930,3408000),(931,1121528814205984976),(932,3473536),(933,846816880412436791966988501014),(934,3948017612971300962333),(937,623996742093032377856596476104),(938,86747216783386328040857614),(949,131951060058134),(955,80273610948632),(956,9187523502581048852648),(964,1053941280395296874),(972,1116991675178483841),(973,76473745668182069678473425),(981,623987673119892091971343695919),(988,252231819058159630),(989,8590114833),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(996,9003105606939157643476),(998,963869287847886934),(1000,981864992377716826),(1002,1026919683100868776),(1003,1558304301049856059),(1005,16643735641),(1007,576519582350270546),(1009,132505983885488),(1011,1040455771153162409),(1013,1135006073687965820),(1014,1121515066753458342),(1015,968375087236817043),(1019,193522637168717),(1020,481935743770664977),(1022,76473745654662473696542925),(1023,32156760419973361893939387923024259356179958972422),(1024,623997044324487282064853745838),(1026,8412526041763293757582),(1027,68916852234211894783967389),(1034,819754099772031030),(1042,117660227149882),(1045,9187564043223428407462),(1057,1085495065290580110),(1065,133049028067420),(1082,75264524628593118952161449),(1090,8120893520),(1091,8966085996559346221191),(1092,14362534027),(1100,139104395853997),(1116,125359158403281),(1117,1612398074985767010),(1118,2629919),(1119,21542158358),(1120,1040432130981970062),(1121,136354877718617),(1122,19193348113),(1123,16644964441),(1124,157236270161942),(1125,10552654622728702066710),(1126,4722659247634971279374),(1127,3449209),(1128,3088705),(1129,1094503917638443206),(1130,1612380482799722566),(1131,9187564043219535364161),(1132,12765561280206010277917),(1133,544999332492476472),(1134,2892063),(1135,23689609230),(1136,101167352135815),(1137,4722911482202137567257),(1138,2891904),(1139,8590655568),(1140,3481959),(1141,4722884455657577693222),(1142,824256599686439062),(1143,100617260703894),(1144,576527280542384184),(1145,14362288217),(1146,68915671633582329186009230),(1147,74962256293719262832951494),(1148,1117012566838542363),(1149,1026940026280878283),(1150,1053908840372248633),(1151,238050374803470),(1152,70374851567630),(1153,8670987630975357599883),(1154,76473524293741835720483018),(1155,981883686357368922),(1156,74960485190089013101658262),(1157,3506304),(1158,2351232),(1159,211692274780913678),(1160,1085473625417687185),(1161,12987642871351694459008),(1162,1135043460169924701),(1163,108205613165563492789141574),(1164,157236270161934),(1165,6125867125761287662362824324538382),(1166,1094477525801844870),(1167,11437526296992653131814),(1168,76171477315281164759933111),(1169,126457864577158),(1170,1121528813870252205),(1171,1085496714558021771),(1172,1058448728514699406),(1173,157233853964302),(1174,127008962429102),(1175,133049028067393),(1176,8590655505),(1177,4611978784842518511658),(1178,1139543212648366288),(1179,1044962122311065775),(1180,1139547611231568050),(1181,576496489652731918),(1182,810742502202146832),(1183,4722929499351238279256),(1184,1589821252104175642),(1185,576509136183934990),(1186,3514721),(1187,1121523315305275561),(1188,562999986569617456),(1189,3481935),(1190,10552672637127211581454),(1191,3449143),(1192,157788509274192),(1193,116009685147786),(1194,133048557821975),(1195,100063679029302),(1196,3416379),(1197,157783878352922),(1198,133053860028530),(1199,1134987379708313724),(1200,72538648572195291275821096),(1201,3440768),(1202,1040432131049119914),(1203,136352328261800),(1204,3481903),(1205,2629943),(1206,9187442420744721891414),(1207,1292563332980850710),(1208,842273747041968275),(1209,16980418780),(1210,3449175),(1211,6899915550115495256203),(1212,105562780467215),(1213,3383639),(1214,20871036942),(1215,4722830383870988599310),(1216,4722830383871055749134),(1217,68915892971990466314748043),(1218,9150548936445525671993),(1219,1040432131183337622),(1220,3481963),(1221,227054520418318),(1222,3416445),(1223,3514655),(1224,9187573042176412975271),(1225,14315123807345938333762),(1226,133606032556210),(1227,16309330098),(1228,6899911046515867697290),(1229,11585343440663269818383),(1230,2176968032516785356826),(1231,2176963526167573512214),(1232,1139547611231699122),(1233,1094504467595583658),(1234,4722659243236857790478),(1235,1040432131049119886),(1236,70374918799377),(1237,1121530462130938039),(1238,1121496924475957398),(1239,3416411),(1240,1094503917571162290),(1241,1040455772025577647),(1242,1135044010932404326),(1243,1896072624640409638),(1244,1139547611231748312),(1245,2744607),(1246,391857152744415249),(1247,1121524414682021974),(1248,1139543210634641553),(1249,1026922431410167976),(1250,1085494517078286505),(1251,136351656714294),(1252,1135026965348057115),(1253,136352328237113),(1254,8590467120),(1255,4722884447410435317786),(1256,136354877939814),(1257,16309330130),(1258,842269899086741643),(1259,8892375605098747134086),(1260,9150670557827942449320),(1261,869295345141883022),(1262,8590114830),(1263,16644964481),(1264,16711983288),(1265,132505715417264),(1266,828762948562706567),(1267,15772237997),(1268,58829979476015),(1269,7084382987553988771984),(1270,1035929631336022183),(1271,4722929496601989226552),(1272,563013731270271032),(1273,2028404386284037923462673126735878),(1274,2028404384168011861222355525255174),(1275,9150233644881339097135),(1276,963817603619823671),(1277,119860459298963),(1278,13651153631026661179442),(1279,8633913992245169733770),(1280,3947868971642804027406),(1281,963870384406052929),(1282,136352327213111),(1283,9150639005139001606187),(1284,3514711),(1285,15369437304),(1286,8966158069546815512711),(1287,129207784136843),(1288,76169411027718040785748122),(1289,129207784038539),(1290,1139543212648317098),(1291,1139544862318485724),(1292,963836846482595895),(1293,13651108582383788974135),(1294,1044962122310148135),(1295,11745468558),(1296,9335174030110903435433),(1297,1414193508872806426),(1298,3416427),(1299,117660226895895),(1300,8006792252681929171110),(1301,70372704010282),(1302,409872651033993230),(1303,132506722107441),(1304,70376865103897),(1305,134704738697353),(1306,12885082126),(1307,837748701635239952),(1308,3449191),(1309,15089733922307694616582),(1310,12885655632),(1311,74962293209726508034818248),(1312,8389558363),(1313,864793395117564060),(1314,1026940026280837319),(1315,136352328261805),(1316,14020966716625669070901),(1317,117269494144196338226946082),(1318,113643749955257344492765209),(1319,136903694680169),(1320,131955624083656),(1321,9187577558973267247304),(1322,175937967562817),(1323,8486326530506415587462),(1324,106115020226720),(1325,193519952724033),(1326,1094477526070542490),(1327,106115221528736),(1328,1441222253865246745),(1329,1139547611231781084),(1330,981890282352779320),(1331,981886977240703003),(1332,238052857880624),(1333,70372703944730),(1334,133605831188693),(1335,1121530462063894697),(1336,136905573990569),(1337,9298280542513911234761),(1338,1022435325195247754),(1339,576510785988304918),(1340,11806898097456465813560),(1341,1094498968359362743),(1342,481935743770910742),(1343,10134487087),(1344,563016481593032760),(1345,8590688344),(1346,122105197422654854925770786),(1347,188022327369750),(1348,68725584314442),(1349,127007620407462),(1350,1099011915513651410),(1351,391845605993062425),(1352,102816485294234),(1353,175930249584696),(1354,1085497268139204777),(1355,1121528813870252208),(1356,69520318997290987234385962),(1357,19193315345),(1358,132502963167313),(1359,931027632500442595834974445593),(1360,70374583304217),(1361,1062978719844090065),(1362,828762948562706601),(1363,1121496924341788841),(1364,3288653839),(1365,576496489585623057),(1366,70374649970705),(1367,157234122432534),(1368,47833453641753),(1369,1932112965726191642),(1370,8590319642),(1371,1044962122311319761),(1372,1099011914909311159),(1373,3121280),(1374,8412584591307429953678),(1375,73450914529229594131062918),(1376,15089733908562725429254),(1377,576529479565672540),(1378,133605831123122),(1379,1932092074401251350),(1380,136351924822074),(1381,116010826260627),(1382,8966176068551893532811),(1383,14563672144),(1384,1121523865060974759),(1385,576493191252230170),(1386,8590147606),(1387,1085494518957400233),(1388,23623311433),(1389,70377133736044),(1390,3506368),(1391,576529479565672539),(1392,133605831155925),(1393,9298244509318241714380),(1394,70374851567638),(1395,9597616150),(1396,576509136654090262),(1397,576517383058546710),(1398,69521204589670402100715667),(1399,11677990938),(1400,70374918914128),(1401,1040428282691068039),(1402,1121523865061089449),(1403,16309174453),(1404,1035858154019414039),(1405,623996742240588306150480822446),(1406,8486331036855090659496),(1407,123623216985055448723996682),(1408,157236001693722),(1409,576527279736946744),(1410,9187573055923462799573),(1411,824256049930616982),(1412,157233853972505),(1413,9187564022332774514857),(1414,1121529913046130869),(1415,129207784300717),(1416,1121530463808970968),(1417,8590688336),(1418,4888642616122358569327925799542870),(1419,1085463728873414798),(1420,14563672156),(1421,1585337445967945816),(1422,623997044361407791257462669479),(1423,9298280541960329830545),(1424,963873135870058582),(1425,1558296054712582203),(1426,1085463729074946190),(1427,9298276039463033012434),(1428,576517933821083735),(1429,1085496716571312273),(1430,891425031574011810672575840326),(1431,2028456387322249135360833805762570),(1432,8389353560),(1433,1558314197728321565),(1434,194072392769592),(1435,8634058113479887765518),(1436,70373106712624),(1437,175930249584688),(1438,70374113493006),(1439,1032515441575166157706788298778),(1440,1121529913448865973),(1441,963876435680100438),(1442,7895782971583354036272),(1443,43985431379985),(1444,4722911482202137485337),(1445,409875400215470105),(1446,75264635322574957228515506),(1447,8486331036855090684078),(1448,9187573052623585460403),(1449,1085463728604979342),(1450,1044962122311000233),(1451,1121529911972421813),(1452,7896044218848876609558),(1453,70377133318200),(1454,132502963200081),(1455,8590467128),(1456,1288161449454551054),(1457,10134487066),(1458,38688024556629534756249614),(1459,792729753094414482),(1460,100953939833753197487767566),(1461,9335137998015014060236),(1462,8590147601),(1463,139102583701590),(1464,86749319824808420141703193),(1465,1058470171877130378),(1466,2029353540382831616014),(1467,41875651656813569973893317164106973270),(1468,1085496718383251629),(1469,114857140314786375599358009),(1470,576519582350270481),(1471,1062978719844114637),(1472,183628039012422),(1473,901329760961706433388141428779),(1474,9150548916650692812886),(1475,1085496717980573866),(1476,9335119983616638746824),(1477,127008761258150),(1478,1121529913046163637),(1479,1040428282691272873),(1480,73753367367591680759758934),(1481,157236269916174),(1482,1085494518957662409),(1483,15089733908562725429258),(1484,1012735900393173226457181380626),(1485,1121523315976626377),(1486,1085495067505336465),(1487,132506990485680),(1488,11610996782),(1489,1896072624640639014),(1490,7896026189054385594416),(1491,1585337445967921181),(1492,8389140528),(1493,114912589840528),(1494,1121521666105204940),(1495,1139544311555875029),(1496,5132066197314535751308738464964778),(1497,136905372786861),(1498,1135012671227568284),(1499,1558295504352788539),(1500,1540287703315832914),(1501,98416425255046),(1502,576529479901085761),(1503,129207784284330),(1504,8966135548799832473746),(1505,9298244509318174343337),(1506,1103452285570842680),(1507,1094477526137757862),(1508,1094498968963571890),(1509,16107307089),(1510,136904768422005),(1511,1040432681274695830),(1512,7896071254737473249328),(1513,1292666692107460667),(1514,9335137998015013806255),(1515,8929061901822569136274),(1516,16711983320),(1517,106115154485398),(1519,8523413684433464967302),(1520,69823804979450584575099014),(1521,11437499272096421175334),(1522,9298212957725321977899),(1523,29922832695026112912244742),(1524,138554573168844),(1525,127008760782983),(1527,1085481871822160041),(1528,1040455769877831815),(1529,1121528813870399654),(1530,8634058074443668545626),(1533,8929264587446643253417),(1534,119311240421576),(1535,70372435369998),(1536,1504258906229702670),(1537,8590319638),(1539,1135039063265132714),(1540,1540279456911474743),(1541,8929021365024385925136),(1542,1089970077414260850),(1544,68915892971992665942253714),(1545,128655344099466),(1546,837768498281513018),(1547,8412526042313250930856),(1548,864790096045736000),(1549,58035339234529919429312576),(1550,9298244509318241452204),(1551,981890279064297536),(1552,102816283992218),(1553,1040455773099180166),(1554,1035945574924869696),(1555,1094503917638443174),(1556,101716571013289),(1557,139104597278893),(1558,6862977020473640075402),(1559,9335169526511208620205),(1560,1139539913509134509),(1561,1139539913509036205),(1562,193522637144081),(1564,75264118642582117221253288),(1565,136349911556124),(1569,1139543212648366256),(1570,1504261105521393734),(1571,1504261105521393678),(1572,968374537145409671),(1573,138555109113945),(1574,138553096110173),(1575,8670987648018593210506),(1576,15504023766),(1577,1121502421899878560),(1578,1040455770549117063),(1579,792729753027223687),(1580,96768768532615),(1581,9187528012779088347305),(1582,1121528812326428817),(1583,1085496717980590253),(1584,842269349196734606),(1585,9187577558973266985127),(1586,1067480117562171565),(1587,8633913992795529773222),(1588,1053944579802652841),(1589,106115422757008),(1590,1139543212648267957),(1591,1121528814205984944),(1592,15772000331),(1595,977399328988913830),(1596,139104932921525),(1597,1121530463204679849),(1598,1558304301117038618),(1600,157236001628185),(1602,128105386942614),(1603,981896331680506002),(1604,1121502422369714342),(1607,16644751449),(1608,869295345141883040),(1609,134704335896755),(1610,1135035757280059467),(1612,9039854957905986379926),(1613,128649974718551),(1614,133048558100567),(1615,8929061902373466046630),(1616,128104850071694),(1617,9298280541963685331113),(1618,127557711626329),(1619,70730536080009972552138919),(1620,1139516270451359802),(1621,21475369016),(1622,9298276039463032750258),(1623,75264524642100620440240272),(1624,13208386729564038815782),(1625,128106460790951),(1627,138548129792081),(1628,8744810635517526139046),(1629,13208337187767973240879),(1630,96768767614991),(1631,921139219441970303187357696050),(1632,119860794843274),(1633,106115153993775),(1635,8670951598329846628490),(1636,15772459226),(1637,7121276478999942758446),(1638,599232499111769452597506064552),(1639,16175112368),(1640,1135033558256771143),(1642,101167351849095),(1643,4929100957977402469016370397888576),(1644,8707921672960638042284),(1645,1121523862846480534),(1646,9298240006267967209642),(1648,9298249001915302977622),(1649,1630361895557619754),(1650,981870491076845706),(1651,1058442681200779430),(1652,9187577545228230860983),(1653,8412584595155787833512),(1655,8892389116999019921579),(1657,68915892971991566296105094),(1658,124806650757288),(1659,8412557571359201657000),(1660,1026919682631073959),(1661,931007081019916751987666845752),(1662,9150566931049000927325),(1663,123615100178949695544115210),(1666,842274297670353043),(1667,1094477526137757831),(1668,68915671629080378624761991),(1670,8634121186418619629703),(1671,1139547609755197624),(1673,842270998598623371),(1675,96218878623883),(1677,1040432681274720431),(1678,69823878640316744065187990),(1679,76171514204269011489185972),(1680,9187568552321285021865),(1681,1058470166910853254),(1682,8080516174183870578843),(1683,9298280542513306992820),(1684,9298280542513239957673),(1685,11437499272096421175318),(1686,132506721845421),(1687,1121528813870309527),(1688,70374583033881),(1689,1121521114201645228),(1690,70373710807054),(1692,70374851567633),(1693,1026919682631098536),(1695,76171477315282263801692328),(1696,8892199934474763706503),(1697,824254950418817166),(1698,119857236893723),(1699,1288149350664855566),(1700,75264524642109965081100456),(1701,70730203930465924903460878),(1702,1139547611231748280),(1704,824254950418858126),(1705,9150620988537844391975),(1706,183623408468015),(1707,1396163716999208998),(1708,1288061932712206361),(1710,1441222253865263129),(1711,8120705049),(1712,1121523315305357481),(1714,26391433494550),(1715,19193520150),(1716,19193520154),(1717,837769598330101899),(1718,66524816007216),(1719,1099011913835569335),(1720,10552501459652729757722),(1722,14942425704639981224002),(1723,175929981149209),(1726,15053106169082238533698),(1727,8892357563211104788625),(1728,6863017558368784269427),(1729,1139547061072363626),(1730,963817603619807280),(1732,828762947891232815),(1733,1058442681200550027),(1734,74962034757126900354998410),(1735,133605495578802),(1736,1914089222441812010),(1737,1040455773099180175),(1738,138548934844502),(1739,6604497364079528575018),(1740,11879292993),(1741,1121530463808970936),(1742,576496489585786897),(1743,10134487054),(1744,1085481872895901865),(1745,963872585308356635),(1747,9187573055923462774873),(1748,8590688273),(1749,828762946549137542),(1750,8412544060560386654376),(1751,96768768655375),(1752,117659959033870),(1753,1121529912375124149),(1754,70377133441053),(1755,579425760714622238660811366566),(1756,8043744255183340355613),(1757,14351864157160289263626),(1759,576496490122526745),(1760,532536),(1761,117660630564950),(1762,70373106704409),(1763,96768767647783),(1765,9335174031210683621558),(1767,576523978181894170),(1768,70374851739677),(1769,981890280272298048),(1770,1135026962529230864),(1771,131956026343451),(1774,8389353489),(1778,15052993575241854238749),(1780,208915598835803),(1781,576519580135342127),(1782,1360178899841269774),(1783,576511335945920571),(1784,15201252160191874465883),(1785,106115154051119),(1786,1693423836756484184),(1787,1085497268139008167),(1788,9335137998011658223760),(1789,1121528813870317752),(1790,1360181098864492558),(1792,626470506330030850226552897681),(1793,70374851715098),(1794,481917599077490726),(1795,119857237680263),(1796,1139536062601035915),(1797,1139536062601035930),(1798,1103507265045233832),(1799,119859250946183),(1800,9335174016363987919017),(1801,9150639005139001679915),(1802,76473745663680668939780263),(1803,127008761127081),(1806,9335174024610325127337),(1807,131953476337832),(1809,1135035763588415581),(1810,5111711971772808855189187672096916),(1811,9003105606937009922230),(1815,990912328102002771),(1816,136349106569308),(1818,9187573050975391776947),(1819,981890282352779328),(1820,139104396050605),(1821,190222692999197),(1822,1026919682966642856),(1823,1049464069583937707),(1824,108203104088588605979025455),(1825,111829881506892948152139803),(1826,157234122432526),(1827,1053948423999258730),(1829,136354072633434),(1830,8892353066758370107560),(1831,139103456207016),(1832,576510785451433998),(1833,1139547058119966840),(1835,9298244509318174482601),(1836,16913399937),(1837,1080992565912002603),(1840,981886983817609243),(1844,963849490866233359),(1845,916151800548492188690220367922),(1846,9298095856989594681450),(1848,117658213883932),(1849,183623408033806),(1850,1067478468093370536),(1851,9335137998015349399721),(1852,1085494517749383337),(1853,9335174032308987150536),(1855,1135043455203934299),(1856,616567590478459443214514765992),(1857,1288077326143430681),(1859,16107880537),(1860,157246269612079),(1862,138552827412569),(1863,188030850195478),(1864,4722911475605000618009),(1865,69823878815973622005727400),(1866,8486484144393913065499),(1867,842273747645841542),(1868,74962256293718160435437736),(1870,1135024762164027481),(1871,8855306449076593483948),(1872,6494042137350181486614),(1873,1080970025991831720),(1874,11807033199945849511984),(1875,9150454354255342182520),(1876,1058442681200779406),(1877,8929264569304701395113),(1878,1032515441575166157706720682010),(1879,75264635336085756714516649),(1880,1139542660073488552),(1881,564558995411049376183882211500),(1882,1117012562409136157),(1883,11678179456),(1884,10552573523844911292438),(1885,968376736571383955),(1886,1139544310817661106),(1887,9335137998015013798062),(1890,105561237168192),(1891,1094498968694833299),(1892,8670811988390866796691),(1893,70376864882713),(1895,1089973924697964658),(1896,1085463728873414795),(1897,981851245260578873),(1899,1085468127255675049),(1900,1085497268139065425),(1901,4888595568657767060404891605606545),(1903,1094498968694874259),(1904,16175112400),(1905,128108541304966),(1906,93696215596106098189680687),(1907,15772459210),(1910,104581381609640741120475162),(1911,11843890679085043171354),(1912,1425423),(1914,1558296054712647739),(1918,3948017612971301068825),(1919,481935743770910767),(1920,576510784042360857),(1921,157233853964305),(1923,539785383180780344018467250223),(1924,116006866083914),(1925,1121528811319795872),(1926,601694174053664785226502627466),(1927,70374918406161),(1928,12765561280205943169039),(1931,252231818252861462),(1932,2312449740690701925361026809258002),(1933,9187451396604002271297),(1934,8892312527214696603738),(1939,1117012562945998938),(1940,1121528812863414441),(1941,133606166798551),(1943,5111781311830288920194593298546779),(1944,1085497266058682513),(1945,1139543212648112304),(1948,8634058096980703723567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048681 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ddc6fd829b0731 0x21ac4378b6f1722 0x1a5c4c6860096ef 0x90c41d89850676) (w 0x155c2c58b918452 0x21ac0c081e10a9e 0x2d0c4c2872e97bb 0x155c2eb81810a32)) (q (w 0x2f7655b8bdc8e5f 0x155c30a85d71721 0x21ac0c081e10a9e 0x2e3c3978bdc9723) (w 0x6040f0854f1722 0x3072397c6150bae 0x20ea5c8c587040a 0x203c11482431ada))) (q (q (w 0x234419b4bdd90d6 0x2fb641d89850bca 0x2e3c5c88b430a32 0x175c435818117ba) (w 0x21c439788710c2a 0x2fb62eb8bec97ef 0x2f0c60e85191686 0x1cbc5fb81d517ba)) (q (w 0x6045bb861519c2 0x1cbe5b7887110d6 0x75460e851911e1 0x90c438861503c2) (w 0x2dde0498d2291e3 0x30a42c58c1d0686 0x18cc11181651a82 0x23c25fbc24309d2)))) (q (q (q (w 0x6044078bf71432 0x14645f648f190d6 0x21c430a8b5e9433 0x23c42eb89851076) (w 0x3612478c72f16de 0xa7c2904bf78452 0xf941cb8b3c97f3 0x328c2c580710aaa)) (q (w 0x21ac27486330446 0x2aa41518134967b 0x23a417785010b2a 0x1d244b185190c8e) (w 0x30744e684db0c26 0x2cf40f081d510d2 0x203c0be883b17ee 0x2dbc435818110da))) (q (q (w 0x23c4437872f10ce 0x7846518b428547 0x2ddc2c54c058486 0x88c6518d4118a6) (w 0x90c60284e90c66 0x604478886f0546 0xa8e3978b6f10d6 0x155404983891755)) (q (w 0x314c174858b0bf2 0x13a431982231946 0x21ac0c08243180a 0x18b41b186ac8bf3) (w 0x15040bb855b0ab2 0x23a44c484ff0a02 0x307426d87490a32 0x6fc0f081d510d2))))) (q (q (q (q (w 0x1f2c4318181167a 0x219c435880f109e 0x17e40be85b50b6e 0x16b443885af10de) (w 0x21bc2fc883b17ee 0x1cbc15185ad0b5e 0x21b44078b6f10e2 0xa8e5ee886e82ef)) (q (w 0x181c4f88d251b71 0xa4c41d89850f4a 0x33841518b431642 0x366c437816710e2) (w 0x139c58a82970536 0x5dc26f81e110d6 0x139c58a83110302 0x21ac0c0817709be))) (q (q (w 0x3a4253848e82ef 0x107418284070d4a 0x16542c9825904ca 0x147c37c86fd0d7a) (w 0x218c2f385e506fe 0x26143918397109e 0x1c5c467894510de 0x1a6434e8a21020e)) (q (w 0xf0419c85bb0d2a 0x5f441d87a507ca 0x195c18b89350452 0x1f340cf8527023a) (w 0x21944078311062a 0x139c27e84d910da 0x137c2b081810aa2 0x36743af42a390d6)))) (q (q (q (w 0xdfe41d817d049e 0x472203c3850301 0x5dc3fa840706fe 0x76c0df84e710d6) (w 0xc3426f81810546 0x185456d411d8302 0x34a42ab886f19c2 0x21ac0c08b430cae)) (q (w 0xa8e08e887109ce 0x21c41658ce113dd 0x10ac084849a86ff 0x278c251847f10c2) (w 0x16b46cd8b110362 0x2aec3028601093a 0x1f34198837f10de 0x137c2ab85470aca))) (q (q (w 0x20ec0be887109ce 0x366c1cc8dfa86ff 0x2ecc2be89eb0733 0xdfc2b5886f18de) (w 0xdfe41d817d09ce 0x203c16588f311b5 0x47467082a31076 0xa8c1bf44a787ca)) (q (w 0x203c4358177023a 0x5f450c437f8302 0x162c1148ba48a3f 0x3384253851f0ab3) (w 0x5f408e886b10de 0x20ea253c2a31076 0x2c4228fc2a317a2 0x32c1f28299159e)))))) (q (q (q (q (q (w 0x148c28f82290b16 0x5f41bf816b094e 0x21ac273811d0546 0xa8e1648caa823b) (w 0x1e921bfc411191d 0xdfc43884b30616 0x2c4c4738a031076 0xdfe1f2886b0302)) (q (w 0x101a253c51310cd 0xb3449a81db036a 0x4744358181142a 0x9447348212880f) (w 0x338430042138452 0x21c45a1852f10de 0x16242ab858b0a27 0x18dc39c82130a3f))) (q (q (w 0x2fb22adc6130cd2 0x27e4153456b99c2 0x8b41158be704ca 0x844280807d0102) (w 0x1f340bd897f050e 0x15ac437852f137e 0x21b4435880f0a32 0x23a430986830cd2)) (q (w 0x20ec0bb87f50e92 0x156c41d807d8ab2 0x21ac0c081bf03b6 0xdfc0bb87f5080e) (w 0xdfc203807c8103 0x474040886b170e 0xeec302407d9076 0x83454283df0d4a)))) (q (q (q (w 0x242c35c86370e72 0x140c20d8363174a 0x1f340bd835d050e 0x21bc29789bf0a5a) (w 0x1f2c43185190ad6 0x21ac432880f109e 0x5dc3fa874911d2 0x2d12108c83b10e2)) (q (w 0x8442c582a78452 0x101c407883b00fa 0xf144358b8706fe 0x153c2ab8555072e) (w 0x144a03ec11d0102 0x260425342118aae 0xd8e1f1835f042a 0x8a41b18b9d1cd1))) (q (q (w 0xe5c03e82110b16 0x101c04085550a9e 0x242c39c86690d72 0x203c0c086370c26) (w 0x1fd41bf811d10d6 0x2a46b8407d82ee 0x3524132886f13fa 0x5d40bc88670396)) (q (w 0x1e414382151302 0x934109875f0f9a 0x218c114824704a2 0x21b4435880f109e) (w 0x184c3238669023a 0x5dc3fa896305de 0xdfc43588710a3e 0x1f431b873910d2))))) (q (q (q (q (w 0x2060c0830d0302 0x39044338e790709 0x162c2c485190ade 0x21ac4078181054e) (w 0x23a4434837f10da 0x5dc3fa807d0e92 0x21ba08ec0811076 0x14642b58e41137e)) (q (w 0x23a43fa886d101e 0x4742ac81770e92 0x1f443480811076 0x21ba03ec37f10d6) (w 0x185c43884110c36 0x1f603e817d10d6 0x2d7a040c55d0b15 0x14bc5c2411d82fa))) (q (q (w 0x185c6e18b430616 0x6044358b6f10e2 0x8a45b7868482ef 0x20ec1268b428423) (w 0x8460c0886b0422 0x84e407867b0559 0x2dbc43886170c25 0xff41508d66854f)) (q (w 0x1a0c407817b0426 0x21aa109c2a70c8e 0xa8610881771a5a 0xa8460e84e3156d) (w 0x84410988670b16 0x21ac03e8b6f02ee 0x21c430b8db080fb 0x2e440f0822300e2)))) (q (q (q (w 0x1fd4108886b02ee 0x1f65b7818100fa 0x5de189830f182d 0x6060be83371079) (w 0x29420e80470d45 0x1b5c70188d91646 0x242c4c78133002e 0x2a0c1be80ef15aa)) (q (w 0x7144fa40479626 0x4cc17d8045002e 0x2564485898f15aa 0x119435640178e8a) (w 0x1cb454f404588c2 0x104440f42118d2a 0xa864a084d48427 0x2b0a153c6171b69))) (q (q (w 0x297c0be43638b5e 0xe162718b7286ff 0x9521ddc4db1659 0x23470f42558306) (w 0xff60c1888d19ee 0xc0415c82bf16b5 0x211c0be82551162 0x39aa180c3fd0612)) (q (w 0xafc15c825905b6 0x184c177869f066e 0x2974273854f12c6 0x7e40be88470602) (w 0x6441fe8309040a 0xb8c1df425584aa 0x95415d430182fa 0x19641848eb2877f))))))) (q (q (q (q (q (q (w 0x9b413b8c1107fb 0x211a203c88d04aa 0xafc203841b823a 0x95612a82bd077e) (w 0x387c17082bf0835 0x89c0428256877f 0x101e0ef825780aa 0xcda1dfc297077d)) (q (w 0x31c18280e9117e 0x75412a82b1057e 0xb8c423817d077e 0x129c1848a46894f) (w 0x129e15b83bf877e 0x3a8a289c17d15a9 0x129c0c18513060e 0x954063830501d2))) (q (q (w 0x5f449d8846894f 0x88403882291822 0x129c13682b5044e 0x9544b880c7111a) (w 0x382c3968cfa894f 0x60c16c86371d76 0x238415b878f0dba 0xbfc45783bf111a)) (q (w 0x77c423817d0606 0x139453d4303894e 0x7845e3819112a6 0x276c402451383be) (w 0x7544468303060e 0x129c12a83bf0a26 0x87410d86588607 0x86e25383bf0606)))) (q (q (q (w 0x28e422f8a4f09fd 0xd9426d896315d6 0x144c4b886dc843b 0xc0e1df82551a0e) (w 0x22740c88bf11845 0xefc12a80c7043a 0x22b426f843b0436 0x1b7210ec8a50606)) (q (w 0x21aa181c0df01c2 0x87612a8303043a 0x7844b880bf0db9 0x5f410e430384aa) (w 0xa6c70f421d8606 0xadc0c183038e62 0x86c18482551776 0xbfc10f44a7877e))) (q (q (w 0x9415b826d1822 0x223425380090056 0xae10e83bf04aa 0x196210ec17d0e89) (w 0x165438c821d1822 0x139c48188a509b6 0xac006888d113a 0xadc1368259115a)) (q (w 0x129e1df8bc70b5a 0x147e4a384550c31 0x28d4185813918a5 0x6d410f8071010a) (w 0x31c28f84a70be6 0x86c01581df04aa 0x5f4750421f877e 0x87c67b830903fe))))) (q (q (q (q (w 0x77c12a80c7111a 0x87e1df82b70056 0xac06380850ed5 0xaa12ac17d04aa) (w 0xc0a015c25513aa 0x86c1df802b03fe 0xc0a015c21f0306 0x87c0c1802b0612)) (q (w 0x2082015c3bf0436 0x20c210fc8350596 0x15e212ac87b01fe 0xcb2181c2050c1e) (w 0x27621dfc17d063e 0xd0a253c1650ade 0x2e3a08fc2e3023e 0x60c1fe451f847e))) (q (q (w 0x8ec3b28ceb02ce 0xff61838309127a 0x156602a89e50025 0x77c11380711275) (w 0xaec063875b02fa 0xadc13b85590452 0x2f343b7455b8306 0x2ce438c82d90b2a)) (q (w 0x1da43b384db043a 0xb4055874f0dca 0x8a40da855b0026 0x96413b876d0ab2) (w 0x5f415b8bc70576 0x1d6a009c1830eb6 0xff400982bf023a 0xd2c29f88568027)))) (q (q (q (w 0x107420540ab868e 0x25a08ec4470892 0xde1ae80370712 0x36403d89f305f1) (w 0x18d43238ad50266 0x366199817d0c26 0x35406c8159002d 0x5f430986470262)) (q (w 0x69419b40178666 0x1eca06ac33302fa 0x6d449a40d981de 0xb245b24159859a) (w 0x102e03a863087fb 0x12f606e84bd07f1 0x1f522acc8b90b65 0x3b5c110855b8472))) (q (q (w 0x136c0e7456b84da 0x15e66908c38839f 0x350c009817d0f75 0x279455e80bf1c7a) (w 0x335415a80c704da 0x4e15889e11d2e 0x15f600c817d14fd 0x300a2c9c17d1805)) (q (w 0x1ac418685b39cb2 0x38413c80c70b26 0x4e00980191d2e 0x1e522dbc30d1cb1) (w 0x113e7468871089e 0x20ea2f3ce591be5 0x38222fcc8490e96 0x1d9a300c9e102ca)))))) (q (q (q (q (q (w 0x1d43b4876d039e 0x10440be824f146a 0x15b41f6858c80eb 0x6f41c88a330076) (w 0x8fc03a80188077 0x3ca42f985ad0076 0x96430087d50a5e 0xad4063826d04f2)) (q (w 0xac44f08013000e 0x1d60ef856a8077 0x9e426f8bf30075 0x16ec6fd403b856a) (w 0x15842a884e70752 0x9e401d81e5142a 0xee15889e10026 0x1d41cc85790af9))) (q (q (w 0xec00982b513c2 0xee13682b104f2 0x6f643e80f310f1 0x3c43d980f30f5d) (w 0x3c443b40f3837a 0x2b5438c80f30f5a 0xb5a079c17d043a 0x17ac23f838f06ae)) (q (w 0x73e01d802a837b 0x6216bc42f0831 0x1c3c43d41cf839e 0x2c642fa4391914a) (w 0x73c06385b287db 0x116c28b44198076 0x3922bccc23085f 0x17d2300c007098e)))) (q (q (q (w 0x3ca16bc6f305ae 0x182c4a384e70a9e 0x16cc2d6830d1c12 0xbfc13b86010bea) (w 0x4c15889e1039e 0xec12c8279018e 0x1ec453b887a81e7 0x117c20c830d02fa)) (q (w 0xec30080c701e6 0x164a009c2770026 0x73c06380130616 0x359c4dd8d548027) (w 0x3ce0f28c068077 0x73e15d83990335 0xe66172852f1a4d 0x5f415f8b5f00e5))) (q (q (w 0xe640e782e30032 0x9e41368013000e 0xd641f88ee0839f 0x3134589441986aa) (w 0x17d423f84c70b67 0xf940be83f50ba6 0x349c102852d0b12 0x1adc15783090472)) (q (w 0x3b4420c8075013a 0x9e41cc81cf03be 0x2c7203ac01304da 0x73e68b89770322) (w 0x278468f82af080d 0x73c04e816909ee 0x4c136827903be 0xaec1728e1e813b))))) (q (q (q (q (w 0xb6a0e7c01304da 0xabc4f082db9a3a 0x73e0098279039e 0xe42039c17d00e5) (w 0xe466268dd70106 0x3a244354407898e 0x184c3238019080e 0x1424079830902fa)) (q (w 0x9e4157819b1a4e 0xc4c0b2800704da 0x73e03a809d039e 0x18dc34a833700e5) (w 0xb8c00c8301057e 0x1d404e81cf0576 0xb6c15d40758026 0x9e43ea82e50732))) (q (q (w 0x37ca04ec01304da 0x73e00c830d065a 0x90c76b8ccf19d5 0x14da0e7c2ff039e) (w 0xc3419681cf0436 0x86e0f0854e839f 0x175c1718a0b0139 0x276184830d039e)) (q (w 0x73e18381831b59 0x175c50583071b59 0x1c448742db85c6 0x341403781bf006e) (w 0x394444813906a2 0x114c2e0830b08fe 0x6ac6938af50be6 0x6416d8167035e)))) (q (q (q (w 0x31c0b988e1023e 0x282c18481cf0572 0xb8c04e8c890bae 0x20c487411f861a) (w 0xc341968eb685b7 0xadc184811f039e 0x22320e7c09d0572 0x3414764821904ce)) (q (w 0x223210cc169015e 0x77c18280590486 0xae415b8219028e 0x346c186830911c2) (w 0x225430d8df30ff6 0x27608f809d039e 0x73e4468243199d 0x225430d8df31996))) (q (q (w 0x86604e811f02da 0x99e170833d19d5 0xb743898cc31995 0x99c184830185c2) (w 0x27608f809d0432 0xdda08fc4c7009d 0x124c3e442198c36 0x1962133ca6d0b46)) (q (w 0xb8611d818305c2 0x73c60b833d1b59 0xcf6170831f0636 0x184c56488ff0fb5) (w 0x2e9a1bbc61b110a 0x1e4c3ed8e8311ba 0xe6643f84c710de 0x101e18c8c911d4d)))))))) (q (q (q (q (q (q (q (w 0xfac03b80d11285 0x4dc3b787930fb6 0x21bc1cc87b5080e 0x3c3a1ccc87f098e) (w 0x101c09b876f01fe 0x27441a83990946 0x101e19e88b7065a 0x2174449832d008d)) (q (w 0x1ed445b84a30fca 0xe64203809d106a 0xcb404e8835116e 0x13ac70f4399867a) (w 0x324418c831d080f 0x28c434d44198032 0x13ae17087eb0946 0x296409b80470ee5))) (q (q (w 0x3fc787874f0482 0x11dc3c087750f0e 0xcf41cc832d1506 0xcf4196839909d6) (w 0x3fc55640478032 0x106409b8c4b0ee2 0x120c02384a3189a 0x11e00c833d065a)) (q (w 0xe64196831909d5 0x1aba20cc019067a 0x27413882b9018e 0x24fc41945d385ba) (w 0x13ac24184190ba6 0x128c26986e90c8e 0xe641968047106e 0x2b2404e8019067a)))) (q (q (q (w 0x2b22023c09d008e 0x31c44174419813a 0x1e7c0788e3b091e 0x134c36f8107063a) (w 0x11c41b84a30832 0x27400c833d065a 0xcf419689008833 0x11c20c8a1f00e2)) (q (w 0x16245e540478032 0xcb4485441987ca 0x180c458433d867a 0xbec29e88aa89d7) (w 0x3bc28083df13ce 0x14641f280931756 0x162441b87b71146 0x396430b8b9f0b0e))) (q (q (w 0x1c40b98191121a 0x7e41028a1f0442 0xb8c18f831d0686 0x256451c894b067a) (w 0x18fc3208643131e 0x391219ec235013a 0x289a29eca1f00e2 0x2e4c09a8827098e)) (q (w 0x14f650f80710a7a 0x131c6d180d10ee5 0x1e7c09981351a8e 0xc7450f80710a7a) (w 0x2df219ec33d013a 0x119c5d3453d8946 0x18f433b86df0732 0x3ae443386170966))))) (q (q (q (q (w 0x27441688a30f5a 0x2d642338aea8ba7 0x174c04e8399065a 0x2f6c063831b0632) (w 0x2bac5ac460185ba 0x2ac407788368c63 0x1edc4388cd10f2a 0x26ac22f86310c2e)) (q (w 0x31c04e85d30c02 0xa6c18c831b17b6 0x1f6c49f45d385ba 0x11c196888110fa) (w 0x365457b89ab0732 0x10ec263845908a6 0xc6c18c829b0ba6 0x1aca023cbdb0412))) (q (q (w 0xb740b780470cca 0x32441048406808f 0x305a1ccc33d008e 0xb840e78dad0682) (w 0x11e1cc8047067a 0x36b400c8b0b0bcd 0xb8c02385d71416 0x6ac0218c9e839f)) (q (w 0x2d2c3c740439c3a 0xf94435887b0f62 0xe4c2a380970936 0x43c66a85a114c6) (w 0xe3c29981bb037a 0x222407281390bfa 0x2c422985bf1a9a 0x384464482bb193e)))) (q (q (q (w 0x104402183210686 0x2742eb8a0b1b5a 0xda087c1cf05c6 0x222409c806f011e) (w 0xc841a185d71416 0x384423f835105c6 0x1c6a01bc047013a 0x396c45282f709b6)) (q (w 0x37cc1298831113a 0x6401b89ad04b2 0x27470e8411008e 0x96479c8830806f) (w 0xdc263845314ae 0x172c30586cf00ba 0x6246318e150b5a 0x38740218321021e))) (q (q (w 0x36b40e784111c22 0x282c04e80470032 0x113a01bc2e30bae 0x33342b885c119d2) (w 0xc7c18e8bb30272 0x37cc1bf861702ca 0xb8c04e80470032 0xc7c72c4043806e)) (q (w 0x646f9804300df 0xae201bc037008e 0x37ca021c0c70d12 0x11c00c803713be) (w 0x3aac2718ad6821f 0x2a3c1b28a071142 0x131c3ed886f05a6 0x1ed407787930906)))))) (q (q (q (q (q (w 0xefc1808dad0642 0x20d4196810f112a 0x11c00c8df30c36 0x285a0ddc037013a) (w 0x1b3c2e284c9023e 0x934166862f0aba 0x70419683210272 0x22541df83011b5a)) (q (w 0x27400c8df30c36 0x6ec0878037008e 0x43c77f88a8821f 0x1ed40dd887f094a) (w 0x186c19688350642 0x27400c80371be6 0x1d544a64037808e 0x185c72388370106))) (q (q (w 0x27400c8df30c36 0xc6c01b82dd008e 0xc6c01b410f806e 0x148c2738cd88377) (w 0x114c5d68cdb0ac6 0x5bc0b5816709e2 0x7060b38e80837b 0x6f422f83b310e1)) (q (w 0x27240e084f1116a 0x185c19687951102 0xb740b380191be6 0x11c08781bb006e) (w 0xa6c01b409d813a 0x6ee0238536821f 0xcb46cd8617089d 0x131c16e8019021e)))) (q (q (q (w 0x6ec0238037013a 0x396204ec0370636 0xde04e80370636 0x2764c38d1319c9) (w 0x1d5a087c2370031 0x20c03b801918c2 0x6b44e141bb80e2 0xb7c2e18d9a837b)) (q (w 0x10cc4f1847e8383 0x319a0e7cd9b1bf6 0x1dba129cc170306 0xc6c3cc42d38c36) (w 0x10c56a42dd863e 0xb8600982ba8087 0x2652171c1fd0b11 0x29740fc81bd19ea))) (q (q (w 0x6f614b81ad04f2 0x21340998ead0c7d 0x46c19b87a1107a 0x29343bf430182fa) (w 0x233c34a83371096 0xcf60be86410c7a 0x9e415c81bd0579 0xd0623384d2837b)) (q (w 0x22a21bfc2450b15 0xb8415b438f91fa 0xe4e0c482e505c3 0x39d21ccc4e10f19) (w 0x103c2d343b389f2 0x25740be44078b8a 0xde01b817c881f 0x99a233c5bf0b45))))) (q (q (q (q (w 0x185c58d4267823e 0x12a6254874c89e3 0x1562299c2050435 0x3b8451f4559999e) (w 0x179e1748b0a8ba7 0x38022fec6171869 0x2e4576460182b2 0x69e27781a68c5f)) (q (w 0x3b6a318c6170e79 0x5a443a466586a6 0xfee1a483fa8cef 0x2ef204cc1650131) (w 0x187c78d46858c3e 0x1a2630b87fe8c3f 0x1a54199817d0671 0x88a351c1350c7a))) (q (q (w 0x5942f346b183c2 0xd8e30a83628bcf 0x2621f7c3ef0cc9 0x5f454c4099846e) (w 0x199629180ca8c2b 0x1b3e18a831119e9 0x8a46d746dd8a56 0x1b743438d4c8de7)) (q (w 0x150c33082168d0f 0x157e2af86ba8cc3 0xe741ef84cd0da5 0x22a22afc55f0106) (w 0x22dc3da887f1666 0x33f43fc88a88da7 0x22dc3da876f10fe 0x20c75480188dbb)))) (q (q (q (w 0x13c30846f980e2 0x1c5e27d84f91122 0x3a38dc0c70269 0x299a391ccc71992) (w 0xdc29b472f9a8a 0xa9c7384047808e 0x199229bc8e71d1a 0x263c6b346659766)) (q (w 0x1d62398c2f90d1e 0xaec06387311556 0x4ac0748e0f0336 0x9640be84c7027a) (w 0x64023807315fa 0x8bc550874e8e63 0x1f8c3988033139a 0x1cc061855d06ba))) (q (q (w 0x80c0b6817d0b82 0x8140ff858907ca 0x333400c827b0656 0x2ecc0b28afd02d6) (w 0x2b845fe473d808e 0x8341ef474b8b46 0x18d435a8b3b05ee 0x135c37486df0d3e)) (q (w 0x16e459488a3105a 0xe5c47d8bab08f6 0x1d2c26c84e50aa2 0x11c1f2817d00e6) (w 0x7e40b6845f0032 0x7fc2c4851904b2 0x5ac666832b040a 0x11c5d9816515fa))))))) (q (q (q (q (q (q (w 0x836296873d0bea 0x117c22e861f1d19 0x5f462682d715e2 0x11c03982770026) (w 0x4c26385368027 0x7400c804702fa 0x2ecc170802f0626 0x16241f2820d02ca)) (q (w 0x59457e820503fe 0x81433640139766 0x156453140138026 0x4c18a8ccd0ca6) (w 0x2ecc0ff816502d6 0x5f44734013840a 0x117c1f28047003b 0xbe10281ff0b12))) (q (q (w 0x16aa106c55d0111 0x17041064277856a 0x117216bc18f0bea 0x116464c427784ee) (w 0x28d213bc5f504ee 0xae4063832b808e 0x9dc264849b1926 0x15c1ae84e50fc6)) (q (w 0x248c16b8059124e 0x5b401785f50b82 0x8840c78b9f1766 0x16240fc8b2500e2) (w 0xbe0ff82050026 0x344c0a6895314f5 0xbc13c8d050572 0x7fc0fc8221031e)))) (q (q (q (w 0x1c4195402f8026 0x7e45928059818e 0x1d44cc42778026 0x4c18a82770572) (w 0x4ac2e5853684ef 0x117c24e85f508ba 0x15c404988e71626 0x2ecc0be83750112)) (q (w 0x16241f28b9f0406 0x63c592820503fe 0x7fc00981f90442 0x2b405a8acb001a) (w 0xae413b816b050a 0x1b205ac047005e 0x16405a4203827a 0x4e00981f9164a))) (q (q (w 0x2f940e48e230ce5 0x18fc4ac898d05f6 0x3c1c41e40598266 0x16205ac17d10f2) (w 0x20c0be80b501fe 0xb5e31e8b6084ef 0x18fc4ac8e5b05f5 0xcae59b8d451a8e)) (q (w 0x1644c78a750dd9 0x31342618d451a8e 0x131c0238073006e 0x351c4c78adc80b3) (w 0x11c2638c4d0986 0xafc329838e8ab3 0xbec19b84530392 0x11c03980370dda))))) (q (q (q (q (w 0x18f44c789590d2a 0x2cdc6a28d470c7e 0xe3e00c8559098e 0xafc2d586b309c9) (w 0xcdc12c84590452 0xdc17c86ed0672 0x20f471b84348ab3 0x256434a85590b73)) (q (w 0x351c31f863d131e 0x131c0238b371a8a 0x3b4c43f4559871e 0x2cfc272855718de) (w 0x96433986050452 0xbe47768339066e 0x25644d7898d0d2a 0x35146a3863f0c7a))) (q (q (w 0xbe6199817d0986 0x10412d84010c05 0x20441f3847708e2 0x214443987850f4e) (w 0x100c1be86170f9e 0x3bb430b84d509a6 0x18f44d7898d0dbe 0x16e46a380470c7e)) (q (w 0x1066a28c4d0b1e 0x313417c84c38986 0x172e509892885f3 0x80430fc2930fa9) (w 0x78c50989a30446 0x64c28b814b030e 0x138c20984570b4a 0x194e2638cc9151a)))) (q (q (q (w 0x2d522e5c5cb189d 0x19b662f87230a4e 0x30cc1c28d6b1959 0x1c8c74c81d90a66) (w 0x161a299c4e30cda 0x33042a846738e02 0x76449382390b12 0x3af41ae47018aca)) (q (w 0x32e402a856d123a 0x161c5e1836d06e2 0x149c11f89c5030e 0x2cec20186968e7b) (w 0xf9417182228d2f 0x1b8448c84d500e2 0x2462171c2390c7e 0x3cc627474b97a6))) (q (q (w 0x162471f85848e9b 0x1d561e285631546 0x194433582fd0465 0xfc5e082f303a6) (w 0x6fc0f78385001a 0x1a7c3348217042a 0x24404183e10d76 0xd7c73c83e507e2)) (q (w 0x309c46981730356 0x1c8c0cf852715ae 0xd4c33685650032 0x10345d78591065a) (w 0xd5c26386cb0a76 0x131c3658baf17d2 0x3adc22e403f86ae 0x1c50983750446)))))) (q (q (q (q (q (w 0x15ec10081fd16e6 0x10345d78591065a 0xfc1ab84c70d96 0x11720e9cae106a6) (w 0x7be003837514fe 0x7f6263832d16e6 0xcb40fe81ef03cd 0xa422e41ef8412)) (q (w 0x19640a482b103fb 0x3b5c0c183b5044a 0x9e40f78019047e 0x18bc2068591175e) (w 0x2b841a98ac5007e 0x1b2c0e985650e46 0x20420f7c4c706ae 0x207a17ec785019e))) (q (q (w 0x2b7c2bdc795019e 0x155c1968c0305fa 0x159439185cb0032 0x74c0f78bc10d96) (w 0xd4c263803f0c5e 0x2b145d78ae106ae 0x10342d185ad0b22 0x1e54270881e807f)) (q (w 0x138440841d3916e 0x7be251878510fe 0x18dc39681d31586 0x7bc0e94651865a) (w 0x74e19686370e5a 0x13542e783e50ea5 0x18dc36f81d303df 0x16b42c8832d06ae)))) (q (q (q (w 0x131c01f840d0b46 0x20f2336c353175e 0x1d4e3c287db11c6 0x1e5462588e31099) (w 0x7bc48a87530946 0x11c19686370dbe 0x16441ab83530cda 0xfc20685a30b5a)) (q (w 0x2c4a0f7cbaf098e 0xcb46bf865116ba 0x3c9c3118e7f03a6 0xcb4562835b03a6) (w 0x10342d185ad0b22 0x3bb2328cbaf098e 0x41c4c686031392 0xcb448986df0dc2))) (q (q (w 0x10342d185ad0b22 0x19b65d784c7007e 0x1d4e00c8083071d 0x2f3c0428ca105e1) (w 0x6440a58579126e 0x27a441b47658326 0x1f6a3b3c8ab1102 0x2a0c3238ac90772)) (q (w 0x19b43b280190c26 0x2ebc2c8832d158a 0x19b63288edf03de 0x209c16c81c91265) (w 0x1cc3b384a30f0a 0x6d417847659c46 0x52c2bc8055179e 0x640c989370322))))) (q (q (q (q (w 0x3b7c33689150eca 0x16445d784c70ca2 0x7bc01f8ac504b2 0x162c6598abc8297) (w 0x11c1fa80890c46 0x88a2bcc35b19e6 0x131c26146519826 0x31a41a144c38666)) (q (w 0x130c18e81371a7e 0x33cc2bc865100e2 0x188a09bc32d06b6 0xbe22bcc32d1cae) (w 0x65c29c831d0106 0x4dc00c85791a7e 0x16b42c8835b03a6 0x7bc263803f0b46))) (q (q (w 0x11740068009175e 0x52c0238bc10162 0x4de570840d158a 0x1dfa0a5c2cb1b81) (w 0x19463ca87930d0a 0x212a10cc4770431 0x194410c88b713e2 0x15e469f42199396)) (q (w 0x9e40e982190612 0x16b401f81ef026e 0x2ebc56285910b46 0xfe263835b081a) (w 0x1c4328873b0869 0xc247688b250dba 0x41c24583d6826f 0x3c9c09b85cf0dbe)))) (q (q (q (w 0x194c69f86b7189a 0x145c5ef81870ce2 0xcb448e83f708ae 0xfc2638b270baa) (w 0x4de13c827d1e56 0x12fa0e9c3150fa9 0x74c0c38b55036a 0x149c6fb851083df)) (q (w 0x86618a856d0faa 0x2f7c1b6835d0c12 0x9e4795803f03de 0x172c5f041ef826e) (w 0x30c455f872306ba 0x9e4795803f098e 0xdb439b845c86b7 0x47c2bb835d0b3e))) (q (q (w 0x2d2440c43d79e56 0xe7401d443588ee 0x207443f88a9019e 0xc5c3da403b886a) (w 0x1e3c21a887f094a 0x23dc22b85a30b5a 0x131c4ef83d706a2 0x9f413c80e31e56)) (q (w 0x2e5410c835c886b 0x3cac01f835b086a 0x117209bc1ef026e 0x17d20f7c5a30bd6) (w 0xbac0f7844b0b3e 0x1ccc3ea850f0612 0x9f413c80e31e56 0x345c1c880188433))))))))) (q (q (q (q (q (q (q (q (w 0x1de21adc5230a16 0x115c233835b0612 0x1adc55f821908a2 0x2e6c3ea891d06ba) (w 0xfc26381370e66 0x2e3a09bc2791e56 0x359a10ccb55036a 0x5cc067825912de)) (q (w 0x19c04b435b8a2e 0x38ec3ab879d012f 0x2da440b83e507d6 0x85c11481bf070a) (w 0x26bc4b4894b042a 0x10d6408863f0c86 0x10d45c983130f39 0x131c1ad88110376))) (q (q (w 0x6ee28b817304f2 0xd6e1898b930ee5 0x1dcc1f280970e9d 0xe7471d83df1ce6) (w 0x8a40df83850f1a 0x25a44a58215042e 0xd6c31f8643135e 0x1c0dd87850106)) (q (w 0x6343ea802317d6 0xdc428b81731e56 0x131c09b81930032 0x1ce46f489b48047) (w 0x3a41ce8491020e 0x13f4452887b1842 0x131c1fb85a50b5a 0x16ac22b850f0a46)))) (q (q (q (w 0x76c1c24097862a 0xc542ea8097141e 0x145c0d78cf91842 0x16ac2d284570a1e) (w 0x3cac01f84c70046 0x8041f983d28047 0x75c0268b67046e 0x383c643811717be)) (q (w 0x1dc44a48760812f 0x9545a341078eb6 0x8a411b8bcb020e 0xe5c02b89830446) (w 0xfcc10283d2826f 0x2f7c09b805f010a 0x6bc67c800700ca 0x26d202fc5170a1e))) (q (q (w 0x20c43d86c50946 0x9544d0852309fa 0x17c0b140658a46 0x25c4d081930ce2) (w 0x11642d285ed0572 0x148c01f8b9b06ba 0x3cac28781af19f2 0x16ac20984570a2e)) (q (w 0x17e263811f0046 0xfdc02f80650031 0x8c2d584570a1e 0x11c484405f898e) (w 0x22943eb887a80cb 0x277c4188745135e 0x272c53c40978a4a 0x251434f83e509aa))))) (q (q (q (q (w 0x242c3098899063e 0x25c47b8325077e 0x145c28781af19f2 0x19426383f708ae) (w 0x115c2878517035e 0x15a402e406588b2 0x17c65680650a66 0x143c28b81af19f2)) (q (w 0x3cac26385ab08ae 0x8144d1405f8046 0x27a4418406583ba 0x1d6204bc87b114a) (w 0x25c2c4855d04ee 0x4de04189a5045e 0x4da0c6c4a30e75 0x5cc01b81ff040a))) (q (q (w 0x36ac01f806500e6 0x62c3ea8195055e 0x145c0c880191e56 0x115c209827f008e) (w 0x30ac263802300be 0x9fc28b818b0faa 0x47c20984571926 0x19602f80231e56)) (q (w 0x15a429c82b507ad 0x4de0b2856f0ae6 0x7fc4d189650ea5 0x16fc09b832503f2) (w 0x17b422d82ba826f 0x17da0c9c5110a2e 0x143a0cac4510a16 0xabc0ca81bb83de)))) (q (q (q (w 0x64e2d18193056a 0x385c0c5842f0575 0x64c2ea81370faa 0x17c0118f2b007e) (w 0x1e3a09bc0650b46 0x7ac10c80190076 0x256c6a3403b93be 0x28ac41841939a8a)) (q (w 0x149c4ef89a3037e 0x1f54293803b07aa 0x14442df85ad04b2 0x2cda0eec51706be) (w 0x88400c80831a96 0x14e43aa81f903fe 0x9640ee8165064a 0x131c5c5835d0b7e))) (q (q (w 0x2f040068f2b007e 0x168c02f8023026e 0x83450f41dd80ca 0x8363ea81971132) (w 0x15b410685271bed 0xea106cb9506ba 0x143c0f3835f070a 0xee0b281af030e)) (q (w 0x109c19b88bd1a8d 0x287c03885b9166e 0x65c6198325063e 0x8344ef803b0faa) (w 0xfc26385bf03ba 0x242d185ad1e56 0x19409b8bc1001a 0x130a01dc05f0046)))))) (q (q (q (q (q (w 0x287c18e8071189a 0x65c17581dd898e 0x8340ec8384841b 0x6562638197032a) (w 0x27fc04482370ddd 0x131c041832a832f 0x1aec3238394841b 0x26c1f2808307c2)) (q (w 0x4ac18e813d03fe 0x23c01e820d00d6 0xf608f81970032 0x148c01e81f90709) (w 0x6ec1af81950a22 0x1ccc5cd87d506ba 0x2b4058803b164e 0x2f04004800d016e))) (q (q (w 0x8c02f8065026e 0x8e01f84c71e56 0x21ec4188f010f1d 0x3964263803b9032) (w 0x1c8c0ec84e8807b 0x131c3a6803c80bf 0x21ec3a58830807b 0x396438140659162)) (q (w 0x8c0b28cdd037e 0x1c8a01ec03d0032 0x1c8c5df84c703f2 0x34ea01ec4c7007a) (w 0x52457d81db0726 0x3cc13c8ab916e6 0x11c194408f9992 0xf476f808f0137)))) (q (q (q (w 0x7e4263803f0046 0x3984099408f980e 0x2c3c19440f39a8e 0x23c263874d0257) (w 0x4aa01ec03d008e 0xe4c2ea408f808e 0x4de76f8ab90292 0xc422c87430b55)) (q (w 0x17dc1f789ed0116 0xd745d6803506de 0x2dcc0f381370046 0x1594391852f007e) (w 0xf466487550d96 0x20c5ba4149898e 0x1efc354877702f6 0x104c13e85aa832b))) (q (q (w 0xc43348dec832f 0x244c04580830dd2 0xdbc225845907de 0xd74593832d006a) (w 0x4dc0cb81950292 0xfc5b981e7037e 0x1b2c2b287230046 0x642638cc90eaa)) (q (w 0x179c1944031807a 0x159439182610baa 0x332401e87550d96 0x131c01881e5007e) (w 0x159401881e50136 0x131c66487550d96 0x2b341944035807a 0x1b2c2b28a0f008e))))) (q (q (q (q (w 0xf42638cc90eaa 0x1ad46f8408b8062 0xcb460183df05fa 0x1c5209bc083098e) (w 0xc1471287ab1a8a 0x4dc2f38b51027a 0xfbc041803907ca 0x47c1fb844b08ae)) (q (w 0x340618a0f0032 0x1c8c01f835d0a62 0x33243aa86cb0aca 0x15541cb803d098e) (w 0xc4003808b006a 0x11740d889d6806b 0xd45938bad0bee 0xd74298808b01c6))) (q (q (w 0xfc0188007001a 0x1b2c2b287230046 0x131c01e8cc90eaa 0x17542f3812a8063) (w 0xc42e5803f04c2 0x1d5436585650e46 0xd6263803d1992 0xc401a85cb011d)) (q (w 0x1d5436585650e46 0xc601e84c71992 0xb9479481ab18ed 0x2c1a01ccca3006b) (w 0x321460e403d8356 0xe45938459007a 0x20c032403982ca 0x94c047c0190117)))) (q (q (q (w 0x5942638bc701c7 0xfc018803902d2 0xb9449080e28257 0x492071c16902ca) (w 0x60c04d8a7b08b2 0x26e0b280230312 0x4aa092c42514f5 0x2c9c15885f7036a)) (q (w 0xfc22984590b56 0x38c15d412b8136 0xe404d812b007a 0xe6018803f098e) (w 0x58a04dc4c70115 0x6402a82250052 0x1f542f7845d0136 0xfc4e985a3164e))) (q (q (w 0xaf409280391dbe 0x80c2ac409b8576 0x58c08b8071010e 0x47c2638055044a) (w 0x30c3ea808f008e 0x131c5298bd906a2 0x3b7c0188023007e 0x26c649844b0072)) (q (w 0x11c17882bd024a 0x162047c2bb0072 0x47c09e80831c4a 0x46c19b4059808e) (w 0x20c1c78e2501d2 0x640398571027a 0x1f5417880c30dde 0xfc08f808f199e))))))) (q (q (q (q (q (q (w 0x11c76f80370062 0xafc15e81250072 0x1a5c60c408f8576 0x26e3f58c15120e) (w 0x26a029c053022d 0x131c047822903fe 0x23e0928039008e 0x1ac09e811700d9)) (q (w 0x192031c06700c6 0x1cc45dd81fb00e2 0x7e429a82210716 0x47c031802f03fe) (w 0x49402384c70046 0x274c3ea8edf0186 0xac42fb838d0072 0x116459384530b56))) (q (q (w 0xbe04780e1007e 0x18e4ff81d7044d 0xbc3a9855900e2 0x11644e985ab0faa) (w 0xe40188125011e 0xad422c85aa805f 0x3514777833a80cf 0x88c4188229108e)) (q (w 0x63c0a381d7164a 0xfdc15f8753008e 0x265c2d582b919f2 0x19c01c8edf006e) (w 0x1c42638c4d005e 0x38c2035c0310ab2 0xe74544406d8132 0x1b43c487eb120e)))) (q (q (q (w 0x324c2fa8753031e 0x313401b83f70896 0x1c4023813b098e 0x1cfa036c2af0ab2) (w 0x20c411488471a8a 0x1f0a047cb250446 0x257c3e8872b0952 0x23c0df81d70dce)) (q (w 0x1f547788047031e 0x1ac12c806d13a6 0xdc018855900e2 0x131c01780391dbe) (w 0x22ac1ce8a2c80d7 0x287a036c881106e 0x1f0a029ce2500a6 0x2144af87d10e96))) (q (q (w 0x112c4e9408580e2 0x21450f408f97b2 0x11c0c78053027a 0x1642b8808a80a7) (w 0x640cd80071c1e 0x131c0478cf900a6 0xe40188023023e 0xfc061806b005e)) (q (w 0x276404540599dbe 0x14c00c81ff040a 0x30640c6871280a7 0x14c3f5869b120e) (w 0x47c03580c300b2 0x3b7c2638023007e 0x14e0178039008e 0x66a02cc31319f1))))) (q (q (q (q (w 0x1640888e071a26 0x9e40de84fb19f2 0xbc03380531572 0x8c2638edf0072) (w 0x6740138a1e805f 0x594011802f0332 0x20c0318018804f 0xbf44ee403980e2)) (q (w 0xe4589806d0946 0xbc0138031098e 0x2c477181ee80a7 0xfdc2d58bc10012) (w 0x9842ea802300a6 0xec2029c03f005e 0x2634275405980ae 0xe407940638c7e))) (q (q (w 0x1ae0be8c4d00c6 0x131c035803905f1 0x9842d680270062 0x2af47784039805e) (w 0x313401c84c300e2 0x9c0b68031098e 0x222035c31d0073 0x3b1a004c009001a)) (q (w 0x14a036c0c3015a 0x7fc10287790832 0x389405b8bc10896 0x17540b2811f027a) (w 0x5f401c802f04c2 0xe601f806d00d6 0x5f401c85710075 0x131c13085d500d6)))) (q (q (q (w 0xe4201cc02f007e 0x6451e83e50b12 0xc245da82ff09d2 0x30841028313189a) (w 0xbc26380310046 0x89a029c03902ca 0x1c4041801903aa 0x1b664a888080d7)) (q (w 0x1912042c30902f9 0x14c074808500d6 0x36a2013c039004e 0x22ac71187690c2e) (w 0x21dc1b486888073 0xde43e7885110e6 0x17f439a83e10146 0x263c03b88c50f76))) (q (q (w 0x185c48589450d72 0x14c6ea8b1280a7 0xcb43a440538c2e 0x8fc7398ca31296) (w 0x1fac036877100ee 0x8fc1358f2e80d7 0xfac49e8dd50ec2 0x1ac30b805307ca)) (q (w 0x274c40240398072 0x277400c83f700e2 0x185c1ce8c031512 0x1fac483869b019e) (w 0x2ffa035c8150f12 0x257c3bb87bf0c2e 0x89402a8071010e 0x328c593406d847a)))))) (q (q (q (q (q (w 0xe7454483f70f1e 0x8a449587850f1a 0x185c485898f1302 0xcb2042c083098e) (w 0x21e0be8e590bce 0x23e3ca80cf1806 0x242c3c5898f0241 0x2160478617010a)) (q (w 0x2064593824f1945 0x207c1ce8a8907ee 0x131c0428811102e 0x65c01f806d0032) (w 0xc4017802700d6 0x1d5a036c4c70046 0x23e408881f1bba 0x23c0298f030f29))) (q (q (w 0x242c589898f1baa 0x6401c8e591796 0x1ac036808f010a 0x131c0188023007e) (w 0x102201cc027005e 0x123c1be80a9083a 0x128c27887351512 0x222c43d839d0fee)) (q (w 0x26bc4a288a51162 0x307472c87451216 0x14e2c781af0356 0x13dc1f28ae314a1) (w 0x33e439a835506b2 0xe402987eb120e 0xc401f84c70876 0x3c043ca4039804e)))) (q (q (q (w 0x2204029c837103e 0x242c1ce8ab280d7 0x2294458887b01fe 0x1b672c84c71062) (w 0x19a400c80831235 0x328c3098229047e 0x3c245e04085810e 0x1e2400887eb073a)) (q (w 0x241c13084fb010a 0x9842ea806d010a 0xc401780270072 0x9e011803f098e) (w 0xfdc3a289af0fad 0x30543898bc10c36 0x463c48011120e 0x202441a84e10ef9))) (q (q (w 0x233c24880ff005f 0xe743a28963135e 0xe658487928063 0x3fc3eb86d90c8e) (w 0xc430d89c7106a 0x252c78c8c448063 0x190c266849f0942 0x1e4c06788c914fa)) (q (w 0x186c4e388351126 0x22036c09f13a2 0x8fc11186330102 0x64145802e8013) (w 0x258c4ac88cf0012 0x340f5806d0e8a 0xfdc2d58bc104b2 0xe62017c58f0062))))) (q (q (q (q (w 0x22a430d8963119e 0x1892017c02f102e 0x21fc30d8963119e 0x1c5c21d802f1022) (w 0xfc00884c70b1e 0x16fc263858f0e2e 0x46011802704c2 0x16fc00881ff094d)) (q (w 0x46013802304c2 0x15bc0ff8a6313b1 0x9c011811f02ca 0x20c1bb88ca805f) (w 0x11c00c8add131e 0x6e415d80c707ca 0x16242c389d9035e 0x27341bb89f68063))) (q (q (w 0xfbc2c5808307ca 0x1f5422584570a62 0x182c2d285a306ba 0x11c00c8073006e) (w 0xbc12980310ada 0xfc011858f0e2e 0x3682018c027098e 0x36b2036c35d0aba)) (q (w 0x42040c04705e2 0x273403940858062 0xdc023823f0032 0x1c5c04280810452) (w 0xbc263858f004e 0x29bc3ea40118022 0x444d085bf0346 0x1c5c01f811f005e)))) (q (q (q (w 0x46263858f004e 0x12343ea803d0061 0x9842258459005e 0x442d685a50b46) (w 0x9c38b803f023e 0x22ba008c4c70b1e 0x1cc309869f14aa 0xc6023802f806e)) (q (w 0x263c41088c91079 0xf4063890b139a 0xc400c82530452 0xc60b28047006e) (w 0xc2042c90d0d5d 0x131c2c780270e2e 0x112c70840318022 0x9c01884670133))) (q (q (w 0x298c10287d48063 0x263c376409b9342 0x2cdc2dc80f31a8a 0x88c110807100ce) (w 0xc940ff81f90ea6 0x2040238037098e 0x1c5c08f80310136 0xc6263858f004e)) (q (w 0x131c033c9df0075 0x9c13085bf0147 0x2022008c0310022 0xb2c4574031843e) (w 0x2daa054c819108e 0x31c6a840ad8eaa 0x2404572801900e2 0x277c43d8831082e)))))))) (q (q (q (q (q (w 0x2b436585690e46 0x7f46a840b7898e 0x312407084810b3e 0x7e41d4872302c2) (w 0x159c308854d00ba 0x3b7c05b8351078a 0x2b401f811f0146 0x9c2c787170022)) (q (w 0x26404d403f898e 0x4401f84670aa6 0x163c0138717023e 0x112c5384011898e) (w 0x47c2df84670136 0x131c2c780270e2e 0x1dfc04187b8807f 0x4540d940999016))) (q (q (w 0x22bc04c83370d2a 0x2b42e580191396 0x964263858f0e2e 0x8c01f8ab90b4a) (w 0x9c008830d02fa 0x2666e080988047 0x211441e8e370fbd 0x5f426389cb1b82)) (q (w 0x2ae418683170046 0xfdc01f8011004e 0x212c270877e8047 0x233c34a83371016) (w 0x272c0be89630c6e 0x272c6e086148147 0x9c18680a2816f 0xfc2d680110147)))) (q (q (q (w 0x21fc1ce8d828187 0x263c485861b0e2a 0x30c01140e18266 0x30c47684c48187) (w 0x4422c80230b3e 0x15741c083f08047 0x30e2c3858b0ada 0x38e4e582590131)) (q (w 0x29ec2d185ad0145 0x8e011803f0022 0x205430d84771691 0x16b438980810d36) (w 0x8c0e985a5062a 0x9c38b8011007e 0x3752008c4c70b1e 0x8e1ce82a1168e))) (q (q (w 0x1342a883c70759 0x1cd43ed4027840e 0xfb4311403f91ce 0x131c626817d05d6) (w 0xc4c2ce86cf04f2 0x1360088cf50612 0x160c00c89cb0131 0x13463785890b0e)) (q (w 0xbfc13c825909ca 0xc4c3678205176a 0x1360088cf50612 0x272c2e78b35108d) (w 0x14d2040c17d13b2 0x11ec23e88fb0b12 0xbac04085f50be6 0x313402684e313ce))))) (q (q (w 0xc241898bb5040a 0x131c2ce82790d9e 0x1360088cf509ea 0x640418bcb0e29) (w 0xae409d805f0042 0xdd42ea845d0bde 0x16241a883570b4e 0x33041d68ce50826)) (q (w 0x381c1cb805b029a 0xc4c0ff820513ce 0x76c27180270612 0x30840748315098e) (w 0x860088cf5009a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(4,4888630235814717804370207823962259),(5,1026919682631073927),(7,1026919682631073931),(8,133605831139508),(9,1121528810715930797),(11,2170465435548260177530916606066714),(12,1425454),(14,12885622864),(16,8966176083945324970152),(17,623987671570239468649814032410),(21,131953946189999),(23,1117024661869617199),(24,9150449853955188408377),(25,117660630597718),(26,9187564034427335352489),(27,1499265),(28,1288165840923320346),(29,1080983769820086400),(30,100617193595030),(31,136348032802896),(32,623995230677431344252561350670),(33,828762945340530714),(34,15052993573043837698114),(35,1581239),(38,8966085996559145001128),(39,133605495619799),(40,64986515114354248252702858),(41,9297996782744454004827),(42,96768768655499),(44,128657491845263),(46,1062978719843827886),(47,581901339742356740617539018920),(49,10589566137365366210652),(50,9298253519815091634190),(51,1117024663614472374),(53,9298140900135177027708),(54,72846193301954302332706961),(55,131954348761217),(57,105565397712943),(58,9298280512273448853643),(62,14362787926),(66,981886983818182678),(67,16912818305),(69,9298253519815091634223),(70,100617462104214),(71,1135026965079785526),(75,1080992568060624943),(77,626472924476817994562544238760),(78,4685776416824698670783515229126811),(80,576519582752784426),(83,282270278373146871828672798730),(84,1117024661869609017),(85,199027308986435),(86,76473450479740095230066868),(90,70730204092642243417432111),(91,9150620994039563280426),(94,95666102001689),(95,824254950485975175),(97,76473450466229295408275632),(101,76171514199765411257778348),(106,175926222921769),(108,1089956879381520411),(112,76473708743158819060924430),(113,1116998272919429167),(118,15089733908563463725062),(121,1288149352678916110),(128,1022419930287661190),(129,1121515068766822581),(130,1288131751902109710),(131,76170370280908074032431120),(135,97318390079534),(137,119859250954395),(142,846853145309220564801958363154),(143,16309264599),(144,157233854144537),(147,133055269191703),(148,70375925571613),(151,188567989174286),(159,10847144907794660253702),(163,91819019944070),(165,8120705079),(166,124804368777350),(170,1085496716772614289),(172,1139543212648169641),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(184,194621209362531),(187,8412557567510642491549),(190,1572993),(191,1139539913509396685),(192,1441271740411625528),(201,981870484633501710),(205,1035923583082487942),(211,31738066224962816346259490),(222,1094477526070411414),(224,9187573055923462529205),(227,75264635322574957832405161),(229,2170465435547780508135207559380998),(231,9187564043225508806832),(232,94911671576630320557309996),(238,623995230677417853802832584877),(244,864759304283488283),(248,7017998479299053705291418459914246),(249,3166841946426044148032764345832170247262806042),(264,124528251687765581851271193),(265,9187564022332639903798),(269,1062978719843836079),(270,3408064),(293,869295894494945425),(297,579424854020289055635369484460),(298,131956026589211),(299,594269253753459172555980325003),(303,12282405030),(307,134156727894237),(308,11289920813158069854226),(314,1085497264984948905),(319,837769598330101906),(320,1089973376620331187),(321,136905573990581),(322,1089973376486105234),(326,562998336295469085),(337,175926222970905),(339,8389263389),(345,139104932790453),(354,981890832914423898),(358,1139543212648169648),(361,136349106577424),(363,1860118602130604046),(365,25841342136342),(366,1139547058119966849),(368,1121499123901980838),(369,1030038956923207789032644501563),(374,136352328261814),(375,3449203),(378,76473745632148873740386504),(382,119858981978135),(384,5111768924872855162096402124980238),(385,15906717917),(406,16913465473),(410,614073270333000325214272536590),(414,10589548096577772118072),(416,1585337445699518551),(422,869295894964699280),(423,14794739153262386675778),(432,70374583246870),(433,563016481593196636),(435,576524531696156754),(441,1085494517279621265),(445,1515585),(447,1085495067505189009),(451,7416487435123968778406),(456,9298240005717674393647),(457,1121499123834757255),(463,1139547607875928122),(464,96768432914478),(465,9335016377181950771286),(466,9335137971074227364009),(467,2434136767347830231678982132613144),(469,981870489264152590),(471,126450683027543),(473,130304208887976),(474,1085468127255666827),(475,183624683593798),(476,157236270161967),(477,7302553858654747506415458362916934),(486,1121528812863496361),(487,9335174031209475530930),(488,1121529364297031849),(502,1121530459982921820),(506,14295900304),(508,157236001693710),(509,2332724718724998253256490438705158),(510,4722659247085215490062),(512,297140974714950986839901093940),(513,1878134643665625147),(515,1139544311086096562),(517,216198623187353617),(519,16241401970),(520,139104932995265),(524,129754184417361),(525,16107700280),(527,846853145309220565352855535686),(532,9335137994166387826864),(534,896294946834407449),(536,69520097636370898410143791),(539,869295894964707473),(542,569510453225519532100202913817),(543,576511335945920538),(546,76473745663674068514472104),(550,1121529912375042229),(551,1135033564296871983),(554,14564253847),(563,1139547611231699154),(569,9187564032779745763501),(572,129206173704365),(595,9335169526511208628397),(602,2515266406971510306941989988876316),(603,1139536064883155144),(605,1121529912375287977),(606,391858252256043022),(610,1094477526070509718),(615,184171888844814),(616,1288079524898250777),(622,166029410254886),(623,16242262243),(626,15705358563),(627,16242229475),(628,8486322025807343861928),(632,193522435842136),(643,75264044855604722401665196),(649,73449143452635238231269527),(653,2454431560583041301546289728946210),(654,238050374803478),(655,1085494515534741673),(656,108816532174561988472799270),(667,1135024764311568464),(668,9150666051479267508390),(670,576529478961553425),(674,8929061901823307538601),(681,9335174031210683580598),(685,72846193157825370428661928),(686,1085492868750647441),(687,581023181910269999),(693,596756014607177867081553363110),(696,1121528812594897041),(698,1135039063399415980),(701,138550679928855),(702,12886327447),(705,72846377854976078946623658),(713,12885286934),(728,113643749955256794804297784),(729,1135026963334824016),(731,131954348875905),(732,8634058116778422697998),(733,9335137998015148269772),(734,13724936103172250435636),(740,576511335945879578),(741,8670987648018593210537),(744,9335169527061703000269),(745,9150670557827942711496),(746,1135043461982617780),(750,1139543212648317101),(755,136905372475561),(756,102266796662930),(764,846824134927031085112714854422),(768,76473450479740094021795985),(771,1058448728716075162),(772,16644964444),(777,3539072),(780,1121523314097250473),(782,8120705080),(783,125356339462312),(784,14351864145614343323654),(785,136355549020252),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,8486475169636828995731),(792,8389328925),(793,8597218666330316988586),(794,3547451),(795,3383424),(796,10552654602935479500891),(797,3514653),(798,3383583),(803,3547423),(804,14499591230488700059682),(805,14647165183078376472610),(806,14794739135668052885538),(807,1450049),(811,1085497268072095913),(812,828762948562706598),(814,532528),(815,463043377573878745002741719054),(816,32644945066118975328665614),(818,9298280541963484070064),(820,3547439),(825,596758131887767320998675079337),(827,9187564034427335344297),(828,1094477525197996179),(829,14362787863),(830,31131869222130632009891854),(831,9187582063123052830896),(833,3547447),(834,68727597662273),(835,626472924476831505909705826473),(836,3925385792954811919889318551163282780003090438),(840,1711498159119638620),(841,80273610948675),(843,8965680619808405020720),(845,98967590600728),(847,3547457),(848,576491542320398358),(849,35737349308430),(850,14942313105852063088706),(851,8120926288),(853,8120926233),(854,15052993570294320398402),(855,1288149352678916118),(856,1058448728581857422),(857,1040432681274704047),(859,8412557569709195894923),(860,3514703),(862,3187027),(865,856749416570244497907391094810),(867,188572351553558),(871,139103456157864),(872,770141927713751054),(873,104581381672699938305441912),(874,121510666264714),(875,3514715),(877,71335294308874647374266543),(881,75264192524140601371189414),(882,1044962120432017583),(888,576508586428514329),(889,96218407903247),(892,129204428840975),(896,1085496717443719341),(899,15052993573043099418649),(900,2974031),(903,481935743770640398),(904,9150404801458388541468),(906,43985431379982),(908,3416435),(909,19194372110),(913,1058465771280498856),(919,981886983817371675),(922,8389353552),(926,601711705507443278377498566825),(928,1504258906229702730),(930,3408000),(931,1121528814205984976),(932,3473536),(933,1094443435035156494),(946,41875428490871996918129448790492856367),(947,9298212975321669402671),(972,1116991675178483841),(973,76473745668182069678473425),(989,8590114833),(995,864771402066083904),(998,963869287847886934),(1002,1026919683100868776),(1005,16643735641),(1007,576519582350270546),(1009,132505983885488),(1011,1040455771153162409),(1013,1135006073687965820),(1014,1121515066753458342),(1015,968375087236817043),(1019,193522637168717),(1022,76473745654662473696542925),(1024,623997044324487282064853745838),(1026,8412526041763293757582),(1027,68916852234211894783967389),(1042,117660227149882),(1045,9187564043223428407462),(1057,1085495065290580110),(1065,133049028067420),(1090,8120893520),(1091,8966085996559346221191),(1092,14362534027),(1100,139104395853997),(1116,125359158403281),(1117,1612398074985767010),(1120,1040432130981970062),(1121,136354877718617),(1122,19193348113),(1123,16644964441),(1124,157236270161942),(1126,4722659247634971279374),(1127,3449209),(1128,3088705),(1130,1612380482799722566),(1131,9187564043219535364161),(1133,544999332492476472),(1135,23689609230),(1138,2891904),(1139,8590655568),(1140,3481959),(1141,4722884455657577693222),(1143,100617260703894),(1145,14362288217),(1146,68915671633582329186009230),(1148,1117012566838542363),(1149,1026940026280878283),(1152,70374851567630),(1154,76473524293741835720483018),(1155,981883686357368922),(1157,3506304),(1158,2351232),(1159,211692274780913678),(1160,1085473625417687185),(1161,12987642871351694459008),(1162,1135043460169924701),(1163,108205613165563492789141574),(1167,11437526296992653131814),(1170,1121528813870252205),(1173,157233853964302),(1174,127008962429102),(1175,133049028067393),(1176,8590655505),(1180,1139547611231568050),(1185,576509136183934990),(1186,3514721),(1187,1121523315305275561),(1189,3481935),(1190,10552672637127211581454),(1191,3449143),(1192,157788509274192),(1194,133048557821975),(1195,100063679029302),(1196,3416379),(1197,157783878352922),(1200,72538648572195291275821096),(1201,3440768),(1202,1040432131049119914),(1203,136352328261800),(1205,2629943),(1206,9187442420744721891414),(1209,16980418780),(1210,3449175),(1212,105562780467215),(1213,3383639),(1214,20871036942),(1219,1040432131183337622),(1220,3481963),(1221,227054520418318),(1222,3416445),(1223,3514655),(1224,9187573042176412975271),(1225,14315123807345938333762),(1229,11585343440663269818383),(1230,2176968032516785356826),(1231,2176963526167573512214),(1232,1139547611231699122),(1233,1094504467595583658),(1235,1040432131049119886),(1236,70374918799377),(1239,3416411),(1240,1094503917571162290),(1241,1040455772025577647),(1242,1135044010932404326),(1243,1896072624640409638),(1244,1139547611231748312),(1245,2744607),(1246,391857152744415249),(1248,1139543210634641553),(1251,136351656714294),(1252,1135026965348057115),(1253,136352328237113),(1254,8590467120),(1255,4722884447410435317786),(1256,136354877939814),(1259,8892375605098747134086),(1262,8590114830),(1263,16644964481),(1265,132505715417264),(1267,15772237997),(1268,58829979476015),(1273,2028404386284037923462673126735878),(1274,2028404384168011861222355525255174),(1277,119860459298963),(1279,8633913992245169733770),(1280,3947868971642804027406),(1282,136352327213111),(1283,9150639005139001606187),(1284,3514711),(1286,8966158069546815512711),(1288,76169411027718040785748122),(1290,1139543212648317098),(1291,1139544862318485724),(1293,13651108582383788974135),(1294,1044962122310148135),(1295,11745468558),(1297,1414193508872806426),(1298,3416427),(1300,8006792252681929171110),(1301,70372704010282),(1303,132506722107441),(1307,837748701635239952),(1308,3449191),(1309,15089733922307694616582),(1312,8389558363),(1313,864793395117564060),(1314,1026940026280837319),(1315,136352328261805),(1316,14020966716625669070901),(1317,117269494144196338226946082),(1325,193519952724033),(1326,1094477526070542490),(1328,1441222253865246745),(1329,1139547611231781084),(1330,981890282352779320),(1332,238052857880624),(1333,70372703944730),(1335,1121530462063894697),(1336,136905573990569),(1337,9298280542513911234761),(1338,1022435325195247754),(1342,481935743770910742),(1344,563016481593032760),(1345,8590688344),(1347,188022327369750),(1349,127007620407462),(1350,1099011915513651410),(1352,102816485294234),(1353,175930249584696),(1354,1085497268139204777),(1355,1121528813870252208),(1357,19193315345),(1358,132502963167313),(1362,828762948562706601),(1363,1121496924341788841),(1364,3288653839),(1367,157234122432534),(1370,8590319642),(1376,15089733908562725429254),(1377,576529479565672540),(1378,133605831123122),(1379,1932092074401251350),(1383,14563672144),(1384,1121523865060974759),(1385,576493191252230170),(1386,8590147606),(1388,23623311433),(1390,3506368),(1394,70374851567638),(1395,9597616150),(1396,576509136654090262),(1397,576517383058546710),(1399,11677990938),(1401,1040428282691068039),(1402,1121523865061089449),(1403,16309174453),(1404,1035858154019414039),(1407,123623216985055448723996682),(1408,157236001693722),(1409,576527279736946744),(1410,9187573055923462799573),(1414,1121529913046130869),(1417,8590688336),(1419,1085463728873414798),(1422,623997044361407791257462669479),(1423,9298280541960329830545),(1429,1085496716571312273),(1431,2028456387322249135360833805762570),(1432,8389353560),(1435,8634058113479887765518),(1436,70373106712624),(1440,1121529913448865973),(1443,43985431379985),(1446,75264635322574957228515506),(1447,8486331036855090684078),(1449,1085463728604979342),(1450,1044962122311000233),(1451,1121529911972421813),(1455,8590467128),(1457,10134487066),(1459,792729753094414482),(1461,9335137998015014060236),(1462,8590147601),(1464,86749319824808420141703193),(1468,1085496718383251629),(1469,114857140314786375599358009),(1470,576519582350270481),(1471,1062978719844114637),(1472,183628039012422),(1473,901329760961706433388141428779),(1475,1085496717980573866),(1476,9335119983616638746824),(1478,1121529913046163637),(1479,1040428282691272873),(1483,15089733908562725429258),(1484,1012735900393173226457181380626),(1487,132506990485680),(1488,11610996782),(1489,1896072624640639014),(1492,8389140528),(1493,114912589840528),(1494,1121521666105204940),(1496,5132066197314535751308738464964778),(1497,136905372786861),(1499,1558295504352788539),(1500,1540287703315832914),(1505,9298244509318174343337),(1506,1103452285570842680),(1507,1094477526137757862),(1508,1094498968963571890),(1509,16107307089),(1511,1040432681274695830),(1513,1292666692107460667),(1514,9335137998015013806255),(1515,8929061901822569136274),(1521,11437499272096421175334),(1522,9298212957725321977899),(1525,127008760782983),(1527,1085481871822160041),(1529,1121528813870399654),(1530,8634058074443668545626),(1532,7302553858654304744000000899833896),(1533,8929264587446643253417),(1535,70372435369998),(1536,1504258906229702670),(1537,8590319638),(1540,1540279456911474743),(1541,8929021365024385925136),(1542,1089970077414260850),(1547,8412526042313250930856),(1548,864790096045736000),(1549,58035339234529919429312576),(1551,981890279064297536),(1552,102816283992218),(1553,1040455773099180166),(1554,1035945574924869696),(1555,1094503917638443174),(1557,139104597278893),(1558,6862977020473640075402),(1559,9335169526511208620205),(1565,136349911556124),(1569,1139543212648366256),(1571,1504261105521393678),(1572,968374537145409671),(1573,138555109113945),(1574,138553096110173),(1576,15504023766),(1578,1040455770549117063),(1579,792729753027223687),(1580,96768768532615),(1581,9187528012779088347305),(1582,1121528812326428817),(1586,1067480117562171565),(1587,8633913992795529773222),(1588,1053944579802652841),(1589,106115422757008),(1590,1139543212648267957),(1591,1121528814205984944),(1596,139104932921525),(1597,1121530463204679849),(1598,1558304301117038618),(1600,157236001628185),(1607,16644751449),(1613,128649974718551),(1614,133048558100567),(1615,8929061902373466046630),(1616,128104850071694),(1618,127557711626329),(1619,70730536080009972552138919),(1620,1139516270451359802),(1621,21475369016),(1623,75264524642100620440240272),(1624,13208386729564038815782),(1627,138548129792081),(1628,8744810635517526139046),(1629,13208337187767973240879),(1630,96768767614991),(1631,921139219441970303187357696050),(1639,16175112368),(1640,1135033558256771143),(1643,4929100957977402469016370397888576),(1644,8707921672960638042284),(1645,1121523862846480534),(1649,1630361895557619754),(1650,981870491076845706),(1651,1058442681200779430),(1653,8412584595155787833512),(1655,8892389116999019921579),(1658,124806650757288),(1659,8412557571359201657000),(1660,1026919682631073959),(1663,123615100178949695544115210),(1666,842274297670353043),(1667,1094477526137757831),(1668,68915671629080378624761991),(1670,8634121186418619629703),(1671,1139547609755197624),(1673,842270998598623371),(1677,1040432681274720431),(1683,9298280542513306992820),(1684,9298280542513239957673),(1685,11437499272096421175318),(1687,1121528813870309527),(1688,70374583033881),(1689,1121521114201645228),(1690,70373710807054),(1692,70374851567633),(1693,1026919682631098536),(1697,824254950418817166),(1698,119857236893723),(1701,70730203930465924903460878),(1702,1139547611231748280),(1705,9150620988537844391975),(1706,183623408468015),(1707,1396163716999208998),(1708,1288061932712206361),(1710,1441222253865263129),(1711,8120705049),(1712,1121523315305357481),(1714,26391433494550),(1715,19193520150),(1716,19193520154),(1718,66524816007216),(1719,1099011913835569335),(1722,14942425704639981224002),(1723,175929981149209),(1726,15053106169082238533698),(1727,8892357563211104788625),(1728,6863017558368784269427),(1732,828762947891232815),(1733,1058442681200550027),(1734,74962034757126900354998410),(1735,133605495578802),(1736,1914089222441812010),(1737,1040455773099180175),(1738,138548934844502),(1739,6604497364079528575018),(1740,11879292993),(1741,1121530463808970936),(1743,10134487054),(1747,9187573055923462774873),(1748,8590688273),(1750,8412544060560386654376),(1751,96768768655375),(1753,1121529912375124149),(1755,579425760714622238660811366566),(1757,14351864157160289263626),(1759,576496490122526745),(1760,532536),(1762,70373106704409),(1763,96768767647783),(1765,9335174031210683621558),(1767,576523978181894170),(1768,70374851739677),(1769,981890280272298048),(1770,1135026962529230864),(1778,15052993575241854238749),(1781,576519580135342127),(1783,576511335945920571),(1786,1693423836756484184),(1788,9335137998011658223760),(1789,1121528813870317752),(1790,1360181098864492558),(1794,481917599077490726),(1795,119857237680263),(1797,1139536062601035930),(1798,1103507265045233832),(1800,9335174016363987919017),(1801,9150639005139001679915),(1803,127008761127081),(1806,9335174024610325127337),(1807,131953476337832),(1809,1135035763588415581),(1811,9003105606937009922230),(1815,990912328102002771),(1818,9187573050975391776947),(1819,981890282352779328),(1820,139104396050605),(1822,1026919682966642856),(1824,108203104088588605979025455),(1825,111829881506892948152139803),(1826,157234122432526),(1827,1053948423999258730),(1829,136354072633434),(1830,8892353066758370107560),(1831,139103456207016),(1832,576510785451433998),(1833,1139547058119966840),(1835,9298244509318174482601),(1836,16913399937),(1837,1080992565912002603),(1840,981886983817609243),(1846,9298095856989594681450),(1848,117658213883932),(1851,9335137998015349399721),(1852,1085494517749383337),(1853,9335174032308987150536),(1857,1288077326143430681),(1859,16107880537),(1862,138552827412569),(1863,188030850195478),(1864,4722911475605000618009),(1865,69823878815973622005727400),(1866,8486484144393913065499),(1867,842273747645841542),(1870,1135024762164027481),(1871,8855306449076593483948),(1874,11807033199945849511984),(1879,75264635336085756714516649),(1880,1139542660073488552),(1882,1117012562409136157),(1886,1139544310817661106),(1887,9335137998015013798062),(1890,105561237168192),(1893,70376864882713),(1895,1089973924697964658),(1899,1085468127255675049),(1900,1085497268139065425),(1906,93696215596106098189680687),(1907,15772459210),(1910,104581381609640741120475162),(1912,1425423),(1914,1558296054712647739),(1918,3948017612971301068825),(1920,576510784042360857),(1921,157233853964305),(1925,1121528811319795872),(1926,601694174053664785226502627466),(1927,70374918406161),(1928,12765561280205943169039),(1931,252231818252861462),(1934,8892312527214696603738),(1939,1117012562945998938),(1940,1121528812863414441),(1944,1085497266058682513),(1945,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2048681 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b40be80631ad1 0x3a400c82eb07da 0x131c18a8c4d02fa 0x4467a804d1842) (w 0x16b40318132804f 0x287c20980710b4e 0x3a40138d13029a 0x381c18a8c4d02fa)) (q (w 0x33d40268c21098e 0x33d45d983130022 0xc24008802109ca 0x1752013c01119ea) (w 0x14342d3845d0866 0x44467282210826 0x754689831303fe 0x308418a8011098e))) (q (q (w 0x3a4013832d15de 0x33d402683151842 0x9e008802109ca 0xe4449286850da5) (w 0x1b7c77684d507ca 0x4cc31f863d135e 0x640398c4d0106 0xdc5068101013a)) (q (w 0x30840748027008e 0x33d40268315098e 0x86008802109ca 0x9e0088cf503ba) (w 0x1d3c3b48efd0eb1 0x3fc41740378eae 0xde01b8f0f16fa 0xe7465b89c9168d)))) (q (q (q (w 0xdc71184a31baa 0x136271805e806f 0x4467a8235004e 0x2cda013c4c7008e) (w 0x10202dc083063a 0xccc02d8083063a 0x20c30b89dc8083 0x202202dc88105fa)) (q (w 0x242c480898f020a 0x1902031c04700bf 0x207c4a6817b1746 0x161c28c86171146) (w 0x18c72c8565048e 0x131c023808300b6 0x9c00c804109c6 0x4467a84d9098e))) (q (q (w 0x4467a831f0042 0x1061028a62804f 0x2f2c083807700c9 0x272401188aa80c7) (w 0x8dc03140819102 0x21fa031c2290472 0x20f443d8c6f0296 0x28dc01140999022)) (q (w 0x100c417402396fa 0x128c26a86e10046 0x5f4040817d0132 0xb2c54940238832) (w 0x2665e581068103 0x8a04ec06319e9 0x8e02684e5040a 0x20f204eccf5013a))))) (q (q (q (q (w 0xdc408878507fa 0x16a01bc08302fa 0xda051c4311202 0x6404180a309c6) (w 0x8400884c7013a 0x16a01bc02702fa 0x16e0be808300be 0x27601084c7004e)) (q (w 0x8a404e80230031 0x4467a84c7006e 0x33d2011c0270042 0x160a01bc011040a) (w 0x13942c3858903f2 0x1c241ef409d846e 0xdc04e8064820b 0x33d411b804d0042))) (q (q (w 0xde26380110046 0x338c067851d0e15 0x207c41b88ab0f2a 0x128c53e40659102) (w 0x1e3c43d88a5019e 0x210c03288311032 0x8941118509037e 0x8426c803700e2)) (q (w 0x33d411b804d09ca 0x8e00884c70046 0x6201bc08300bd 0x84263802300b6) (w 0x129c0334023804e 0x47c02084c703fe 0x2f402f8784809b 0x205a02dc0190106)))) (q (q (q (w 0x196408880913d2 0x211a033c01900b6 0x2c0c30e85191c72 0x207204ec17d08ee) (w 0x27441a887f1e02 0x1a5406a409d82fa 0x35b407f80170c6e 0x1dd43c0877d0f26)) (q (w 0x1e1c3bf87850ef6 0x134271809d0f1a 0x33d4020817d1396 0x8401380230022) (w 0x212011c4c7023e 0x31c0be84c7064a 0x291c615859d0572 0x1be2026c11f0082))) (q (q (w 0x1e543a586970452 0x2163bf87850efa 0x1dc00c82370ee1 0x39b465b409d8106) (w 0x1a5c04e871507ca 0x26204ec22901fe 0x128c38082371352 0x274039884d0032)) (q (w 0x5f41148479072e 0x5543ac40998a76 0x13541f283eb1062 0x1be40878760813b) (w 0x2f609988c50106 0x196c33a826903a1 0x33431086291496 0x7b411486f9026a)))))) (q (q (q (q (q (w 0x298407b80fb0a76 0x209c41e80bd1752 0x1f3c42888731102 0x242c4c786370d2a) (w 0x2f60be86130c6a 0x5f448080990df1 0x20dc251809c8133 0x5f431b86df0132)) (q (w 0xa742c78085017a 0x21627284c7009a 0x100c4f482e30031 0x26646b887f1152) (w 0x1c404189a70031 0x21ec34b874b0452 0x1c3a04cc17d0132 0x3fc0c880631b5e))) (q (q (w 0x1cc41e88450032 0xafc6cb40998132 0x88432c81bf00a2 0x131c0c8806300aa) (w 0x15c423d8b04813b 0x6405a8097017b 0x128c48a883d013a 0x1d6204cc4c70132)) (q (w 0x20d429e8831017a 0x131c04c8827105e 0x22c204cc4e302fa 0x64632806318de) (w 0x131c04c8767116e 0x18c359409989c6 0xae431e871a80c7 0x1d946bb82590d2a)))) (q (q (q (w 0x1cc4f486850f0a 0x128c342409d8ece 0x20c04e40b5904e 0x1d9c05a86851c46) (w 0x291c031801900e6 0x131c27180990bae 0x9c011804d010a 0x860088cf50042)) (q (w 0x29d415e8f0d0441 0x8f400881831a86 0x8f462b40238042 0x1361c38374804f) (w 0x13422e8a290901 0x367c11e802705da 0x1c453186110b8a 0x47c11082250a92))) (q (q (w 0x104c01184e302fa 0x362c008802702c2 0x106a026c021047a 0x6b46a68c431396) (w 0x362c011804d035e 0x3ca026c021047a 0x40433c4063921a 0x131c198803b03c2)) (q (w 0x584011817d02ca 0x8f46c58011004e 0x18ca01dc04d0042 0x2162c4858b0a92) (w 0x117c4e48b6308b9 0x272a04cc8e70e6a 0x20f421c8a930b82 0x239c04c845f1102))))) (q (q (q (q (w 0x1a540608413023e 0xdd40be84c70c6e 0x13d411e806d06a6 0x26601080270022) (w 0x16ca04ec47b0975 0x117405786070132 0x104c0be84c70c5e 0xd4c1ba804d02c2)) (q (w 0x1b404283e5004e 0x138c01d84f51656 0x8f46c580230022 0x2141f28acf0042) (w 0x8c271817d0076 0x8411e8d8b0022 0x2745378b888047 0x13d408f85bf14c6))) (q (q (w 0x370201dc0210022 0x7a45b6404d8152 0x5f4026883d0eb6 0x34e4410404d8bf6) (w 0x1b60be883d0eb6 0x8c263803b0099 0x2666e9884c809b 0x13443d87351161)) (q (w 0x6d471a404d898e 0x5946998aa7056e 0x231c44240a98306 0x1340548bcb115e) (w 0x8c00880211796 0x19642a48274809b 0x2a611f81831dae 0x23c48a80811299)))) (q (q (q (w 0x263c22f845d120a 0x242c4738b130d2a 0x5f408f84c70c6e 0x316401481e10103) (w 0x152c044807100da 0x88402a822503c2 0x25f4156406d898e 0x9642d0845d018e)) (q (w 0x169c22c8080816b 0xe2404780b50c0e 0x88c1f88b6700e2 0x15242a385630012) (w 0x161c4eb80990baa 0x5cc0d781851886 0xfd427a84c700da 0x13411f80a9010a))) (q (q (w 0x8c00884e30042 0xec33980ca8013 0x8fc0b280110a5e 0xf9400440238042) (w 0x8fc05480850046 0x442718021009a 0x8e47289128013 0xfe473803f1895)) (q (w 0x1cd42bd404d82fa 0x6fc05b406d85fa 0x15740ac40819bf2 0x13450b85c50102) (w 0x138c01084f5023e 0x20600480190022 0xadc194859d142d 0x5940d781b9178e))))))) (q (q (q (q (q (q (w 0x4040c48886811f 0xcc4194854914ba 0x47c0478c430b0e 0x20401081650022) (w 0x167450b803e8103 0x6c4271817d169e 0x26403688cc811f 0x255c46d406d82fa)) (q (w 0xcd44668d5315f2 0x202c21e877e8153 0x16b44e5817d0152 0x23c4e5806d142e) (w 0x131c04082290106 0x442718021023e 0x1542036c0090032 0x197c47d80e90da2))) (q (q (w 0x2eb42b180a30b0a 0x17cc2fb80830b3a 0x131c11481b1049e 0x14bc00884e309ea) (w 0x20601d8021013a 0xe042cd8d9f08b9 0x20c5d6835d14e2 0x2042c585870ac6)) (q (w 0x5f427a84c70132 0x14bc00480190022 0x1b401d8021013a 0x20401a86768103) (w 0x1a8a01ac02100da 0x8a401e8083018e 0x6bc0dc8d8880db 0x1cc0be806d0b16)))) (q (q (q (w 0xd41f280090032 0x6d42c2406d8042 0x22ec22e40818b12 0x258c22f88c31472) (w 0x31c17e857b1662 0x14c41ae840d0b26 0x136426385190a5e 0x64271817d09ea)) (q (w 0x158c00881590012 0xd41f2808100da 0x5f4011406d8042 0x8c5d685f68047) (w 0x1b42c581b1049e 0xf940ac80810ac6 0x8427a84c7006a 0x2ffc40c40238022))) (q (q (w 0x64041817d0f1e 0x1b60118009006b 0x640368023005d 0x15f2017c03b0012) (w 0x1b401088ef0012 0x23c13c808a811f 0x64011806d005e 0xb5a004c4c70012)) (q (w 0x5f419b86950106 0x1a54038898a8047 0x1840918337012a 0xf941fa8439064e) (w 0x8c5e1858b0186 0xd7c228837102c2 0x6e40db80730a2a 0x9ec1298019057e))))) (q (q (q (q (w 0x131415d859d0b42 0x47c263803d057a 0x62c0be816509ea 0x84008800909ca) (w 0x2f1c04b80188047 0x149c0da81b900aa 0x8c22d8a750a2a 0x139401084c70316)) (q (w 0x2082011c0110012 0x202c41e877f1e02 0x11442fb402f82fa 0x3702030c52b0c32) (w 0x3fc00b406d8592 0x1e143ba87810f1a 0x2064036877d0f0e 0x84263819f005e))) (q (q (w 0x7200bc0230012 0x2ce471b401d9796 0xc5c4e5817d0c12 0x8c2638229009a) (w 0x1f6a017cbcb002e 0x1360be8c3b1ca2 0x740268317007d 0x2f2c017822500e2)) (q (w 0x13940c3801702fa 0x7600880210012 0x277440580cf0efd 0x1c44e5817d1b82) (w 0x13940c3823d044a 0x8c00880210012 0x3a4180401d803a 0x26e415f84c71422)))) (q (q (q (w 0x18447a80710a56 0x167400b84f5030e 0x139430c845114e2 0x4400e80210012) (w 0x1364c58694805f 0xf940268337108d 0x47c017806907a6 0xd7415f835f02fa)) (q (w 0x164038809d06da 0x5944dc8575098e 0x154044861908a2 0x13d403088f50362) (w 0x742958d0d002e 0x242728021030e 0x5e01180350022 0x13d400b873d1de1))) (q (q (w 0x84004801109ca 0x244c0be88e4803b 0x93c28a84511bf6 0x131c5e181b10356) (w 0x3702017c52702fa 0x6c46a680359396 0x5c011802f0a4e 0x84004801109ca)) (q (w 0x30c3438034809b 0x149c026858b07ea 0x13d400b8023005e 0x44010800909ca) (w 0x2740718ebc806b 0x93c1b989c106ba 0xbc18b85b9006a 0x6401184c7003a)))))) (q (q (q (q (q (w 0x139427a80170e7a 0x7601080090022 0x74032817d00b5 0x13d400b873d0032) (w 0x4427280230042 0x382004c4c70012 0x20c033861b11f2 0xf9418680470032)) (q (w 0x2f0c32b873d1cf2 0x93427a84c709ca 0x2400880210bce 0x92c1f28bee802f) (w 0x1b7c1268913007e 0x242f384c70c6e 0x20200ec021010e 0x134c1f28c4b0d22))) (q (q (w 0x18dc36f8739007e 0x179c263801d189a 0x7601080870012 0x17140dc855d0699) (w 0x56450b8c430642 0x4427a811f003a 0x5c0048021049a 0x13946538db6802f)) (q (w 0x31c05d401d82ca 0x24342e286af018a 0x88c2a486110b3a 0x584209806300e2) (w 0x4e40898d8b004e 0x47c26383430642 0x8ec01d801713be 0x840048011061a)))) (q (q (q (w 0x1c419080628047 0xc3401181ad044a 0x277c01084c70476 0x8e004803b002e) (w 0x277c263808300c5 0x6401d8321002e 0x2418680230012 0x9e18680088047)) (q (w 0x16a00ec23b0039 0x16fc63d402f93be 0x64032802f0a56 0x8c2728027003a) (w 0x11c0108011098e 0x1df2004c0170012 0x16b452040118806 0x188c598845f14e2))) (q (q (w 0x2404380170946 0x131c43d88b10042 0xaca004c009002e 0x5e0048293079e) (w 0x1a844ee80fd014d 0x760678f0115aa 0x866d9844b15ed 0x394c45b40238012)) (q (w 0x240b38023004f 0x72017c61b0c2e 0x2204143858f059e 0xc6c40f879510be) (w 0x59c2638023004e 0x20d200ec02f0012 0xc1c18c86af17a6 0x21fc40e8793019e))))) (q (q (q (q (w 0xc646268f268047 0x9e2fd84771662 0x1e143a283070021 0x131c0108023004e) (w 0x4600e802f0012 0x312c5498ec50c71 0x242c5418695131e 0x3c9c4e5817d0c6e)) (q (w 0x131c626801102fa 0x37040f485c8803b 0x29944e5817d1e4e 0x171c14985a707ee) (w 0x131c4e5801d0bf6 0xa0a00ec0110012 0x242e185a70896 0xa441f64021803a))) (q (q (w 0x170c008817d0042 0x7400b8c4d0012 0x25ac5494017898e 0xbf444082c9054a) (w 0x131c408883d0f0a 0x207c2018808803b 0x3c444804021923e 0x208404c84a30047)) (q (w 0x20d2013c17d109a 0x9c01088b70806 0x8744b189af129e 0x2cc4035402182fa) (w 0x7401085f508be 0xc8c008817d098e 0x9cc14a8259002e 0x9a00ec0090522)))) (q (q (q (w 0x3a92010c21d135e 0x18dc34a805f1552 0x35b434b8834804f 0x117c2fa8026805f) (w 0xa54148817d1662 0xc8c1398021003a 0x131c0088009002e 0x2534554865c804f)) (q (w 0x9cc010801d004e 0x131c00480170646 0x440be890b131e 0x20f40368784803b) (w 0x44263801d1022 0x241878016803b 0x8425180528043 0x5c191801102fa))) (q (q (w 0x35743c240278012 0x440be8811107a 0x9140424035898e 0x20bc12a875909c6) (w 0x3bd42e487df07d6 0xf942d285a707ee 0x146c0d3403b9626 0xbc23785e503ea)) (q (w 0xc441a87f70bfe 0x1f044048823106e 0x170c011817d1042 0x1cb436f82870b5a) (w 0x2a0c589837d0c6e 0xdc00c402382fa 0xd401380230076 0x18dc4d7898d0d2a)))))))) (q (q (q (q (q (q (q (w 0xc8c00e817d043a 0x131c0048011002e 0x116404640118042 0x2bdc008800904e2) (w 0x8fc2ad40098012 0x15341d985548023 0xcc023807c802f 0x8628c88d4803b)) (q (w 0x95a011c0dd155d 0xfa46be402783c6 0x189a017c4d309ae 0x6943028a4903ea) (w 0x7ca019c339066e 0x8fc552403586fa 0xee02b86d4806f 0xce201fcd451cc1))) (q (q (w 0x18d434f83ab1336 0x20c1d0404d8c26 0x11b4108405380e2 0x18fc4ac8a2280af) (w 0x1e14164883c80b3 0x1c4650801880b7 0x242c4c789dd1ace 0x1860c582e080bf)) (q (w 0x161c2c485830a9d 0x20d4077804c80c7 0x11c425817d0f6a 0x21bc7418792809b) (w 0x1ed441a804d098e 0x13401c881c809b 0x3bc43da883501de 0xe63da88351c8a)))) (q (q (q (w 0x13663783cb152d 0x17d2032ce571c99 0x185c56140679c4e 0x20bc26d882c80d3) (w 0x202c06381bc80d7 0x2daa036c3f9026a 0x16f2039c56116fe 0x25cc30f40818e52)) (q (w 0xaf40dc8cf6810b 0x391a043c4f70576 0x22e0be861b0c2e 0x63c0ea82390441) (w 0x14440dc8538811b 0x33e467a8bf2811f 0x25e06788c8812b 0x5040a28ce30fb1))) (q (q (w 0x5040a285408133 0x21f42078128813b 0x18b41688b5e8147 0x255460140a78fc2) (w 0x200c20780471036 0x131c698886c8153 0x1e44054817d1006 0x2de15f8caa816b)) (q (w 0x239c24f83e90d59 0x25143fb87071506 0x8ac4e640bb9216 0x2a40be88491006) (w 0x223c05380ba817b 0x21f40be80bd10b6 0x2a44248791016a 0x8b416a8b38814f))))) (q (q (q (q (w 0x5f440180a7016b 0x29e05488490f22 0x3e456a80a50921 0xd2054c90b0dae) (w 0x18c41538b5f0c76 0x285a01ac4b31216 0x6bc63340bd8852 0x103c53540c182ca)) (q (w 0x128c76740c39066 0x21f40518c7d0f66 0x2b544d78127098e 0x30c0f088a70e8a) (w 0x28e20780a7037e 0x1c43b68b171159 0x242c4c78133118a 0x28e051840f014e))) (q (q (w 0x21240238f031035 0x103c485898f0f22 0x30e114840f139a 0x8a406189cd1815) (w 0x1002061c40f014e 0x18141be8471077a 0x2c4c54188530c06 0x18dc39c879110b6)) (q (w 0xf6457440c5881e 0x327406888e713ba 0x128c43e84c710da 0x3163c8840f018a) (w 0x20ca06ac287116a 0xc4419180d981b2 0x206a06ac0a301aa 0x103c0538aa71b8a)))) (q (q (q (w 0x35460680c30f22 0x30c49788b28187 0xc3419080d881ab 0x35605180d51092) (w 0x253c12d82c30551 0x103c4198963018a 0x1e4406780d5116a 0x21b464e8a82818b)) (q (w 0x3c4259887d098e 0x103c062830b0f66 0x206c06a88b50146 0x3b2c45940c5808e) (w 0x1e4406288490186 0x5dc41940c3881e 0x224407880ff0f66 0x162c45640c5814e))) (q (q (w 0x300428183e50a32 0x206c0c8889f06ca 0x21f4263886d01ba 0x277451c894b018a) (w 0x8840b989630e92 0x287c0ff81f900e2 0x594051840f014e 0x15fc31940a38186)) (q (w 0x346c14b8c18814f 0x21042b5851f0472 0x211c0c88221008e 0x4ba061c04703c2) (w 0x31641e85f901fe 0x11c0be8ae71181 0x3664c380d5818e 0x126c24e88df0681)))))) (q (q (q (q (q (w 0x308c699854b1096 0x7640638d1b02fa 0x2cc0c880511076 0x3640f187c7015e) (w 0x364a057c047130e 0x644236884b1a66 0x312070c0471076 0x208405780e11362)) (q (w 0x7640638d1b0186 0x1dfc059819100a2 0x261c06c81e30f8e 0x17e2062c071008e) (w 0x1dfc236883d0d8e 0x91442340e19076 0x38405780770eb6 0xb7c14c884b151a))) (q (q (w 0x31411281b11a76 0x78c02887c70166 0x64442080d903b2 0x31c02380c31042) (w 0x212a057cd1b130e 0x20ec28c8d331d22 0x30b428a85170efe 0x1c01680251892)) (q (w 0x261c68d82bf015e 0x30c0c8804702fa 0x2fc0df8a2a800f 0x5f45eb802d8f8e) (w 0x1c12c88210322 0x1b92057c0470186 0xf40dc8225085a 0x9bc0588c9f05e2)))) (q (q (q (w 0x1c0618191008e 0x2f5c44480ae807b 0x20ec0618191007a 0x211a01ec5d7008e) (w 0x76411080af8022 0x327c17280b19832 0x1c0c8884104de 0x11c01e884b0186)) (q (w 0x20ac013802c817f 0xa145eb816702d6 0x5f401e884b017e 0x1c12c88210322) (w 0x2c2013c0470186 0x11b442587ed128e 0x644420802708be 0x1dfc023883b000e))) (q (q (w 0x335a013c0470fe2 0x1acc1108c550372 0x268a016c191008e 0x6d471e8c190402) (w 0x309c2718271005a 0x1c0c880471082 0x1c420861e807b 0x8e442340b1808e)) (q (w 0xf42a280470162 0x1c6472140b18186 0x20f43a28ad31a6a 0x136437284c706be) (w 0x1c43ea87e70372 0x89414881bf03b2 0x9c05886b30442 0x1c12c803d0146))))) (q (q (q (q (w 0x21040be80c31042 0x1e02387f10322 0x308c1f184c7183d 0xd7c00388450322) (w 0x252c02387f11366 0x2fac038817d0e92 0x9e023800709be 0x26cc0c884550fd9)) (q (w 0x11c3f8800709be 0x9143dd875a807b 0x31c01e85390163 0x27fc71e800d17ae) (w 0x5f45fd8027044a 0x1c26f81911082 0x3617f80470fe2 0x9e023825f1835))) (q (q (w 0x15201ec0471b19 0x5f4047803d0162 0x346c3f38027018e 0x1c26f800d130e) (w 0x9e02387f10322 0xb7c71e8ae70449 0x31c0c8884102fa 0x3468d87e7130e)) (q (w 0x11c3f8800709be 0x1fc406a800d804e 0xa440574027808e 0x8840138bcf130e) (w 0x1fc40c88841001a 0x24444400d808e 0x1ab2012c0250112 0x28ec23584630736)))) (q (q (q (w 0x20ec5698b030142 0x335c26c80150012 0x44110802d037e 0x261c41082590522) (w 0x14640dc8025098a 0x20e43e2884102fa 0x340038845107e 0x11c42587f10322)) (q (w 0x97c0074025857e 0x2241da80550472 0x210401286e50052 0x3e02387f10322) (w 0x346c35982710021 0x8e45458cae804b 0x7041728095124a 0x6444208025001e))) (q (q (w 0x211c023800d0fe2 0x11c423400f808e 0xfac23b8942804b 0x212c3ad804702fa) (w 0x261c063877f0382 0x9411f8c1904e2 0x3c11288c103ee 0x11c3f8800d0322)) (q (w 0x97a007c04712f2 0x8dc11e8c190322 0x9600780470fe2 0x34ca013c04712cd) (w 0x308c359802703f2 0x343e3827b00a2 0x2bcc0c8822100aa 0x11c3f8800f004a))))))) (q (q (q (q (q (q (w 0x35bc2368bc4804f 0x9c1728c691096 0x144059883b0efe 0xafc3e3827b130e) (w 0x1acc110805515e6 0x1c006800f004a 0x11c0be87f10322 0x3607a87a0800f)) (q (w 0x2a4a007c48707bd 0x371c17b402596f6 0x98c341863517c6 0x127c2508992804f) (w 0x2f8c10582f68053 0x10443c7402d84c6 0x185c3ca861b0f26 0x384c2088e5a807b))) (q (q (w 0x185c5f240898032 0x226104817d0112 0x5e4132825d0395 0x23e15582a902ea) (w 0xc1c057c6170fd5 0xc242088f0b0163 0xc3419640b382fa 0x2242db817d0166)) (q (w 0x16dc0be40b382fa 0x31ac04440bf8112 0x246059809102fa 0x217a061c6171145) (w 0x3160be84110c2e 0x3561a283471aa9 0x1922070c617112d 0x6a429086fb0512)))) (q (q (q (w 0x5ec72084db055a 0x137c04788011146 0x50410480470146 0x3842eb808b0386) (w 0x23e0be80bf0822 0x5f201ec03d02f9 0xa6c05740e3861a 0x30c72b8d9b01e7)) (q (w 0x2fc184832d02f6 0x166c5ab410182fa 0x366c40080af09be 0xc2419680471cae) (w 0x185c047410782fa 0x253c05f80c5171a 0x8cc6b2408f9472 0x2bc0cf864b0cde))) (q (q (w 0xa2408384e5011e 0xc2408082ab055a 0x504104817d0666 0x384196808b0386) (w 0x2fc044809101c6 0x2cc0be833f129e 0x23e30b87708113 0x22604486411acd)) (q (w 0x11c4e386170425 0x185c3ca409182fa 0x24404480cf061a 0x33c3be817d017e) (w 0x72405f80910112 0xc2405840898116 0x185c40f409182fa 0xf2058c17d008e))))) (q (q (q (q (w 0x33c01e40b381a6 0x11c05989c6817f 0x13ec70640b382fa 0x30c05f867c818b) (w 0x40630d883481c3 0x352c26383f900f9 0x1a3c4c7817d008e 0x40412c808905ee)) (q (w 0xc341908411138e 0x41e041817d008e 0xcbc0bd8bb30185 0x2c419682f31402) (w 0x44630b8836821f 0x5f40488e5701c1 0x38605882590112 0xc740618e57015d))) (q (q (w 0x444500810f02f6 0x20c08380b101c2 0x22c149825902fa 0x13940e38cf481c3) (w 0xa0405c85bf08ce 0x3964186831f0bd2 0xa4c0be804713be 0x137a070c0e10173)) (q (w 0x11c29188011682 0xd746d38446820f 0x5cc28a8a8b06be 0x44e30b87b6821f) (w 0x1a0c4ba810f1aad 0x73c3858705057e 0x242a0807d0cf6 0x136426f804d0aae)))) (q (q (q (w 0x19449685870b16 0x11c2918801020e 0x5ec16d404d82fa 0x22c196804d0186) (w 0xf406782090112 0x256c6ac404d8162 0xc64088811301de 0x196058817d060e)) (q (w 0x392a083c2dd02f9 0x3004623807d098e 0x1e410b86670d72 0x5ec1f2855d05a6) (w 0x43e0be8047138e 0x1f4263855f1c95 0x271c3318a391976 0x137428c817d008e))) (q (q (w 0x384562810f0b1a 0x5ec272824d02d2 0x11c4e3865713a2 0x224045830d0202) (w 0x43e0be804d0822 0x271c0bd82631c09 0x28a088c17d008e 0x195c4e88111021e)) (q (w 0x1044045830d0202 0x2ee2087c17d009a 0x1f42d583f7191e 0xe744ba8e4b1792) (w 0x20c10b86610cc6 0x155c04580e10112 0x10444e3817b021e 0x13940be8047009a)))))) (q (q (q (q (q (w 0x4142a1411189fa 0x1f4059890e820b 0xd7454584c702e6 0x4141ce8e4b080e) (w 0x38404480470106 0x15b42ab81690116 0x274473c83e5021e 0x93402684110222)) (q (w 0x28741f040b382fa 0x39e41f280831402 0x150426d89d10a4e 0xbdc346894b1312) (w 0x271c186810104c6 0x5f412680470822 0x155c05980a309be 0x1340458089021e))) (q (q (w 0x5f40268411020e 0x3fc02c8096809b 0x11c026881880b3 0x3abc222409782fa) (w 0xf2059c9a10b7e 0x1a3c082c98f1ab2 0x28c13182f7021f 0x387c3d881690166)) (q (w 0x13407080891062 0xc84186831b063e 0x277a044c09702fa 0x13472c8089009a) (w 0x32ec1148a9c809b 0x252c47482151802 0x5ec36686c90cd2 0xd72044c365088e)))) (q (q (q (w 0x10446d9810314e6 0x3861738e1e812f 0x28a081c3830a29 0x20c04441119272) (w 0x37ec52285148113 0x2c40b9817b0186 0x172089c17d0822 0x170402ec30909ce)) (q (w 0x15945cf8c6f06ba 0xf3404b80af048e 0x10440268209175a 0x17208ac4fb02fa) (w 0xd7405785c10aca 0x14b4291852f012e 0x13ec208804d0412 0x91c5bc405d82fa))) (q (q (w 0xb9c057409782fa 0x17dc08bc17d05d2 0x1044026805d012e 0x44c205405d82fa) (w 0x8a412880d3011e 0x17ac04b80cb007a 0x1f402e85ef0866 0x2c40268047022a)) (q (w 0x17627d817d0822 0x23e0be841101e5 0x5f423983c113cd 0x14bc54a411386ae) (w 0x1742b18113011e 0x17ca02ec17d009a 0x5f4208805d022e 0x30c04480b0811f))))) (q (q (q (q (w 0x104402e81171b36 0x3362044c45f02fa 0x139c02682090122 0x23c2978d9b0b1e) (w 0x1740be8411022e 0x28a048c04d0ac6 0x2eb404881138012 0x5f4023808900fa)) (q (w 0x2c2044c08f09ee 0x2240be8411017e 0x5f420881170bea 0x7e45c3405d80ba) (w 0x1d02044c05d009a 0x2437a807d0d72 0x22426c84e70a02 0x11c0fc8551072e))) (q (q (w 0x16241f280970a32 0x91c63780c302f6 0x2c4026805d0aca 0x1bc02ec17d0822) (w 0xba4070406f82fa 0x164418408982fa 0x206472c887b061a 0x1660be804700ba)) (q (w 0xf2027c04f14c5 0x396402780a300b2 0x182c2fa404f80ba 0x15a42b38089175a) (w 0x3964026804f09f2 0x8a027c4c700ba 0xc8437b87b10c8e 0x136428c817b0a02)))) (q (q (q (w 0x372c2a98d4d113a 0x11c03e8819009a 0x3964027830d1062 0x174037808902fa) (w 0x2abc19087b08047 0x37472c830d1062 0x13c03e805d1032 0x1a044c7817d008e)) (q (w 0x98c03e80dd055a 0xc3441880230146 0x17440c8e59009e 0x5ec011c17d008e) (w 0x1740238819113a 0x14ac758405982fa 0x5cc0be806f0a22 0x17472c80590046))) (q (q (w 0x2462948102811f 0x14ac0488e7b0be5 0x5cc0478e4f1ac2 0x1bc04480590046) (w 0x5f402e8e59009e 0x5f473b81068047 0x8c4ef804d065a 0x5f41868ebe809f)) (q (w 0xcb44ef804d0412 0x186c3da40598046 0x1b0a037c02300bb 0x12742148e4b01ea) (w 0x934071810109ea 0x1bd436b86f70c6a 0x393c54a85190a02 0x5ec4ef804d0ac2))))))))) (q (q (q (q (q (q (q (q (w 0x16426c8047138e 0xc84037804f13a2 0x1be0be8023065a 0x2eac03c8dfd0aa1) (w 0x285c2e2855d05a6 0x140437b866900de 0x56454a8f330a32 0xcb42b08e4f049a)) (q (w 0x27440bd89df009a 0x5f40238023138e 0x16427384f509b2 0x10440444023809e) (w 0x32840388192809b 0x277c2a881bf0be6 0x12e41e18c171062 0xc8418f83590fc6))) (q (q (w 0x8c00c830d0636 0x5f419f860f0c1a 0x17cc6878c5a809f 0xc840c9810080b3) (w 0x164038817d061a 0x3b9c18d831f182e 0x640be833f009e 0x277a037c60d0046)) (q (w 0x16403780798852 0xc6c18f8ee7182e 0xcfc01180190c1a 0xea037c04f02fa) (w 0x1be0df806f092a 0x8c00c860f0db5 0x16460b4089809e 0x183418d831f1dce)))) (q (q (q (w 0x5f419f80230032 0x1254044408f809e 0x5a43cc4089811e 0x5f418d831f00f2) (w 0x277c6508c4280f3 0x5f418d831f0f32 0x224047c0230032 0x1e401d406f80de)) (q (w 0x153c27a8cf500b2 0xc6c18f82230aa2 0x8c00c860f0c1a 0x1bc027817d067e) (w 0xd0c18f804c8077 0x277a026c17d0076 0xd0c0268799074a 0xc7c01180190076))) (q (q (w 0xee0be830d0636 0x11c4e383651379 0x24c16983e502fa 0xb342e883f0809b) (w 0x13403e404f9e66 0x2744049804f0012 0xb341d28e770686 0xc34023808f13be)) (q (w 0xc7c01d8973182e 0x5f418d80230032 0x11c0828818809b 0xc3441883210f62) (w 0x2ec2027c17d0822 0xbec05181bf1b96 0x3bc027868f1446 0x141c40c88310f62))))) (q (q (q (q (w 0xec4b9804d0822 0xc34190831f008e 0xee011801902fa 0xec026c2431d3d) (w 0xc6c18f80230032 0x13400c403b82fa 0x5f418d831f0046 0x29414789f4809b)) (q (w 0x13bc00f81cd038a 0x27405585990b2a 0xbbc65885050a82 0x1a3434588e91312) (w 0x67c511899d133e 0x136c13181730aae 0x32e40c389d10116 0xc344ef80c10b0e))) (q (q (w 0x64026803b02fa 0x1ed200fc1070046 0x32c42ef804f81de 0x1660be832111d2) (w 0x1764147862d0101 0x5040e2842109e6 0x1c7417b85990b2a 0x136c2fd80590d1a)) (q (w 0xfdc24d8e4a80b3 0x14fc2cc83970912 0x164013870b0e42 0x98c26d801f01d2) (w 0xc0c2ab819f0116 0x32e40c389d102e6 0xc344ef80c10b0e 0x64026803b02fa)))) (q (q (q (w 0x17200fc1070046 0x1660be832101de 0x17841b5889313e5 0x7340e28c090892) (w 0x16a417d80ab07ee 0x9644ac8a2512ea 0x267c78b863f0c82 0x1f402c80dd1602)) (q (w 0x274400f80a30012 0x32e40b98ca7030e 0x3042c385570c16 0x11c4ef8107033e) (w 0xc6c18f80230032 0x22c026817d061a 0x43c511401f8076 0x2cc05183210f62))) (q (q (w 0x2e418f8e1f02d2 0xec18d801f0822 0x10443d880ef02fa 0x7e0be8321003e) (w 0x11c4e384111031 0xe7c00fc01f02fa 0x7c080817d061a 0xcb400fc17d061a)) (q (w 0x59417480ca8077 0x7c023863309d2 0x8c00c82430076 0xafc332404d82fa) (w 0x4d4320894f0556 0xec026803d019e 0x88c038822102e6 0x5f401180190486)))))) (q (q (q (q (q (w 0x7c72c801f0162 0x16600f8e58809b 0x13202ec0670145 0xf34079406783f2) (w 0xec00f81170bea 0x1be033817d00b2 0x32c2978af7015d 0x11fc2158067022e)) (q (w 0xec037801f13c6 0x90c72c405980b2 0x7c0be80230032 0x2ba011c00900b2) (w 0x8c1e8803d00ca 0x5f4033804d037e 0x7c72c803b003e 0x2772011c613003f))) (q (q (w 0x3c421f403b803e 0x4ca01ec01f094a 0x11406d80d71582 0x2a0c56a83e7131e) (w 0x1f1400f8b131216 0x3b2026c83f1072 0x263c022806d00fe 0x2c4c4858a8307ce)) (q (w 0x13407480ef1042 0x7c41f88390f8a 0x3b41b08de4809b 0x16600f807f025a) (w 0x1b040228c25083d 0x35c405862b000e 0x1fc02c8ad51602 0x20e43e2808300f6)))) (q (q (q (w 0x12c4256883b107e 0x242c4c7896312ea 0x6f44054007803e 0xfe406380e91042) (w 0x1c4ee81331c8a 0x20ec2c7890b131e 0x1e8401e804d003e 0x2ad2003c0091076)) (q (w 0x8dc4024009803e 0x7c601403d847a 0x242a02cc019009b 0x8e46734065803e) (w 0xfac4a88a9a80cf 0x9c4051406d803e 0x1e62e180a280df 0x28a040c5a70145))) (q (q (w 0x163c26f408989c6 0x23e00f833a8117 0x134a048c01f09ad 0x16fc0514093803e) (w 0x27600f85e2812f 0x28a052c01f0bc9 0x7c26a40af882a 0x2ce13c80a28163)) (q (w 0x28a05cc5c10145 0x7c46640bf9322 0x30e2c784e68183 0x2a0a065c01f0b61) (w 0x7c35040e1803e 0x3ce00f863681c7 0x1d12080c01f12c5 0x7c3a44103803e))))) (q (q (q (q (w 0x41e00f8ad4820b 0x28a087c01f0de1 0x7c4734115889a 0x46e00f88ea822f) (w 0xd9a08fc58f1639 0x7c5894123803e 0x49e68380a2824b 0x34d2094c58f1a51)) (q (w 0x7c6f5412b803e 0x4be58680a2825b 0x37d209bc01f1bdd 0x7c6e74139803e) (w 0x4f654680a28277 0x2b920a4c01f1225 0x7c6df414d803e 0x5d600f85c882c3))) (q (q (w 0x1fda0bcc58f07a1 0x7c534417d803e 0x61600f89ce8307 0x28a0c3c01f1671) (w 0x7c57541898a26 0x28600f80a0831b 0x28a0c9c01f15d1 0x163c693419584ce)) (q (w 0x10e00f8042832f 0x28a0ccc01f0a6d 0x104051419d837a 0x26e04d80a28083) (w 0xba02fc01f00bd 0x7c019402f803e 0x2d600f80b48067 0x2ea0cfc01f1b51)))) (q (q (q (w 0x7c49840bb803e 0xd600f80348347 0x3742054c01f0151 0x363c05141a5803e) (w 0x7e00f8024834f 0x3642003c0070145 0x382012c10509b6 0x1ff42dd40a3893a)) (q (w 0x18f436f80908353 0x4920d5cc8108d2 0xb2c01c41b387ca 0x1a7c32380071956) (w 0xc7c19283150046 0x14b43cd858c800f 0x25c25c81ff05ea 0x15bc0b680070082))) (q (q (w 0x17dc05b875a800f 0xf941f5858d0492 0x8c34f852d024a 0x15bc0b6849d096e) (w 0x117c0494039863e 0x3cc36f849d0072 0x370414f85948073 0x2084417806b1962)) (q (w 0x4041778a39105a 0x165c0748e2e8127 0xf0404982630276 0x40417785ad1132) (w 0x14b417a8519063e 0x2ecc0fc80c3142a 0x5b400383150ade 0x7fc2c380391856))))))) (q (q (q (q (q (q (w 0xc46e040398ade 0x3b9444d40939042 0xbdc0968a07108a 0x1a0c31a809304c6) (w 0x30bc75f80190046 0xc5418f829d0186 0x23a05bc0070072 0x6450382cb005a)) (q (w 0x18d417b86830d3e 0x7fc013402d84c6 0x1c42013c0070046 0x4ec016802701de) (w 0xc9418a829d0046 0x4ea013c0070072 0xc7c01387a101de 0xa740498007064a))) (q (q (w 0x1e01c8315063e 0x2dc2b781f900c5 0x359a013c1ff000e 0x2f42d680dd067a) (w 0xe40ff816d000e 0x1f418f80270032 0xe42638a05053a 0x12740924007863e)) (q (w 0xb64748104804f 0x1c9437f8bf9197d 0xb04163864d0c5a 0x20a43e08dc10073) (w 0xbbc51c81ed0bf6 0x1aa031c3150202 0x17742eb8063062a 0x18e18f8ca90186)))) (q (q (q (w 0x20b2035c3150125 0xa740358063062a 0x3a5409d4063863e 0x28545fa80388127) (w 0x3d40a081bf10e6 0x32ac51182f70596 0x98c06181ed0bf6 0x28e401186350d3e)) (q (w 0x18c049810105de 0x4ea05bc007064a 0xc7c05b883d01ea 0x1eba05bc063000e) (w 0x2854165803909b6 0x1e843d481f91b82 0xbbc04980b70f2e 0x30c03181011472))) (q (q (w 0xc7c19281ed0bf6 0x8a46374039800e 0x18e6e0865d0e22 0x294165800d1079) (w 0x13c0138c2b0b5a 0x288c2c383e50a32 0x15bc5d981ff1132 0x8c31a8039064a)) (q (w 0xc7c0038101119e 0x184424e80b0801b 0x233c4a280a50b5a 0x208465586990d3a) (w 0x161c28c88350062 0x2944688caa804f 0xf9400680268063 0x2ecc18a81ff1132))))) (q (q (q (q (w 0xc7c2b7829d0072 0x9e1658030801b 0xc624e81b30b11 0x18a01cc56f0082) (w 0x49471b80271d6a 0xc7c1928007053a 0x16241f285870a32 0x9fa013c56f094e)) (q (w 0x13940d389e713f6 0x22e41e4805d0982 0x31bc02080971132 0x5b40b5829d004e) (w 0x3419280070ade 0x1aa003c1ff05e6 0x1e003831f053a 0x3400381ff0071))) (q (q (w 0x18440ff8030800f 0x1e00385ad0ade 0x45a006c0f10011 0x3284402402787ca) (w 0xe617781008063 0x385c5c781e10115 0xdfc458404f8362 0x1761f28cb7136a)) (q (w 0x24946fd82df0129 0x18e22f83e51d0e 0xb9416f8d331d25 0x2b1c032406b98a2) (w 0x10e15f80428117 0x1fac60c8d99199d 0x24e0b7816d02d2 0x197409282291db1)))) (q (q (q (w 0x25cc24e84f909ee 0x5bc0b48c190126 0x127409b409382da 0x24e049888c812f) (w 0x1614667825107e1 0x13e427b835906aa 0x22da049c093111a 0x24c25b40a59d3a)) (q (w 0x2e049800a816f 0x1f5205ec0930b75 0x24c60b40ef8126 0x4b60498cf681eb) (w 0x33aa09bc0931a11 0x24c705413b8126 0x5a604986008283 0x1ada0b6c0931b59))) (q (q (w 0x24c6bf416f8126 0x6ce0498806834f 0x38f20bbc09302ed 0x24c67c41b58126) (w 0x26e049809a836f 0x2b2008c0930021 0x24c04a40ad8126 0xf6049803c812b)) (q (w 0xc20d4c0930351 0x24c03140318126 0xb7c09b82e080c7 0x1ae406a409382d6) (w 0x90c09d40d580ca 0xc3472b80d50fe6 0x72405041378a76 0x208c1a583470032)))))) (q (q (q (q (q (w 0x6fc5c082228373 0xd1403280a10d72 0x90c0ddc34b068e 0x1e0209bc1370372) (w 0x1d1c42e41b988d2 0x2ac1f285571ada 0x40c35c8a2507b6 0x14ec1a3834500ca)) (q (w 0x6ec11481371072 0x2b7435c8d548157 0x2ac00c8347068a 0x34c3c040ab826e) (w 0x3c0c4dd83dc81a7 0xd1c1a2807707d6 0x2e3c2a48e168207 0xc6407a8527152a))) (q (q (w 0xc74081875d1222 0x2ac42b82430f02 0x2e3c6778b5481eb 0x131c74741378a4e) (w 0x3fc34a885112f6 0x208c06781610546 0x1d74122813702ee 0x20e405588570206)) (q (w 0x208a07ac78101ea 0x191c1228aaf0d62 0x1c403b86cd0eba 0xd1406e84bd150e) (w 0x3c40ba41038692 0x213c2638851094a 0xd2407a87a30206 0x1e02055c0ab10ae)))) (q (q (q (w 0x1fcc0418d55099e 0x2ae1a383450156 0x3d61a4834b1435 0x40e1a48347176d) (w 0x1d7207ac03901e9 0x1dc1f2851906fe 0x23a41f183db09fe 0x37474786c91296)) (q (w 0x213c1a58347068a 0x22a03bc0ab10aa 0x34c4278349068a 0x3d4045c113109e) (w 0x90c0c3883881a7 0x86c053858b0452 0xa74069882303c2 0x29e055808b0186))) (q (q (w 0x13a403b84c70b95 0x208c0f0821b0b02 0x22c061829d01ea 0x141203bc0a70156) (w 0xb63f9817b005a 0x21541a5834500ee 0xb243c040778156 0x141465e83e28117)) (q (w 0x4040828a391296 0x90c1a58347068a 0x2ac42a808b1072 0xd2c1a2802d00ee) (w 0x23a03bc0ab10aa 0x8a4011869f0116 0x28e427f85190b0e 0x14fc2ab83450202))))) (q (q (q (q (w 0x215c1a581051312 0xd1c055885500ee 0x22c12188388117 0x14fc28c85570b0e) (w 0x41451c898909fe 0xd2c1a383450202 0x2ac42a807710ae 0xd140558855005a)) (q (w 0xe42cc402d8696 0xb601688588073 0x25d403bc1b90885 0x213c1a483450202) (w 0x117c00f408b8226 0xd241a58038814f 0x1dc42740398116 0x245a03bc349068a))) (q (q (w 0xe408082591472 0x11c32e88388157 0x1fca069c02d101a 0x34c114820f044a) (w 0x28e4038850502e6 0xd2c1a281010076 0x215405580c710aa 0xb4406834b068a)) (q (w 0x9640df80d88157 0xd2c1a380390142 0x1fcc055802d101a 0x131c428403981aa) (w 0x149c09688230206 0x64401c885700ce 0x203406a87f30156 0x2a6c3ae4067805a)))) (q (q (q (w 0x2f3c35980c7048a 0x34e055802d101a 0x2a4c0088c4310bd 0x19c06982bf0522) (w 0x2034023883910b2 0x215c06a87f3005a 0x282436b80770072 0x1c8438f869f0c8e)) (q (w 0xd241a582590b32 0x1bcc09a40118116 0x19e34f8647011e 0x230411480710181) (w 0x37c34981e300aa 0x19c36680771892 0x261c68d80c7057e 0x64402388390022))) (q (q (w 0x3543f9802d101a 0x4601c88570156 0xb603d80fd0265 0xe600880c919fd) (w 0x4c401d80f9172d 0x1dfc05d802d0072 0x8c32387c5107e 0x2a4401e40778022)) (q (w 0x2a029c07100a6 0x44c264400b8726 0xae01588308117 0x19ea055cad10449) (w 0x1452060c0c70576 0x14ac172818b0dc6 0xb9405f80c081a7 0x2fe0b281130cf6)))))))) (q (q (q (q (q (w 0x31b205ac0b50c59 0x24c005407380e6 0x24e1d788668017 0x242021c0431b81) (w 0x31e404a40d588d2 0x249454b8523049e 0xb46dd8028812b 0x2bd40d782e081b3)) (q (w 0x1cc05640df85ca 0x2b60088b2e80e7 0x3d60c983d9022d 0x1e3c068803b1d0e) (w 0xedc09240fd90d6 0x11409f83e706ca 0x3d4314862b0caa 0x41c01d80fb00fe))) (q (q (w 0x4403286b9009a 0xe745c18ce2808b 0x36600880d88207 0x18aa089c0110c51) (w 0x4457f41318022 0x4fe00884b4826f 0x1a920b0c011069d 0x444c941658022)) (q (w 0x5de00886ac82eb 0x2e620bdc0110c41 0x4451d41878022 0x3b600880ec8327) (w 0x35f20dcc0111ae9 0x446dd41bb8022 0x7060088706837b 0xe9a0e1c0110d11)))) (q (q (q (w 0x4401741c58022 0x2ee00880ba805f 0xd2002c0110009 0x4401440358022) (w 0xa608c872e8023 0x4d44bd83d9088d 0x34445b8b7100ae 0x17402c405787ca)) (q (w 0x21344588057031a 0x1e540688e8d008e 0x3d409a4059803a 0x16452d86e90c8e) (w 0x743ca8e8d01a2 0x166023884d05e6 0x37401d8e8d01e9 0x1762638871103e))) (q (q (w 0x22c206ec18d1145 0x644170806b1766 0x37643880d101ba 0x1ac3f5829b1b35) (w 0x22c422780d3124a 0x37400c81ab07ca 0x1e547468059106e 0x376263887100ba)) (q (w 0x1e540d580571161 0x46605288710032 0x3344374819100cd 0x11c426810f01aa) (w 0x15c01540d581a2 0x1e5402c82d901aa 0x11c42688b710e2 0x294023884d0232))))) (q (q (q (q (w 0xae02e84c701ba 0x3d401d40578116 0xd601a865c80b3 0x4aa02ec3e70249) (w 0x114c66d40a586ca 0x3566fd8523032e 0x2c7a028c29100a1 0xc3c0b740dd85ca)) (q (w 0x43e09880ba81eb 0x33406487bd1026 0x263c016804d0242 0x3e4098411980ca) (w 0xe401d810700fe 0xb43de88130176 0x43a090c065131e 0x10da095c7630ea2))) (q (q (w 0x1dc07c812b0482 0x24ac164810700fe 0x6409080cf1e06 0x1944c7802d0232) (w 0x92c1624135857e 0x204454d805b0ec2 0x1944c7813505fa 0x5e408f4135857e)) (q (w 0xc3411281670252 0x1d8443f82410276 0xb3c02d801900e2 0x13401d8a9b0d5e) (w 0x1944c782fd1022 0x3e4087405b857e 0x41c03f87a90f2e 0x484067892b09a2)))) (q (q (q (w 0x263c09a805b005a 0x90403b405b80ca 0x99411280670256 0x38c038807f02e6) (w 0x33c781892b0556 0xb408c81210032 0x8c3418065131e 0x19c120883c819f)) (q (w 0x1c43b08173044a 0xec54d82ab0032 0x33c17e8811009a 0x1a0c032898f00b6) (w 0x11c0c0405b8046 0xbc23a81ba80cf 0x1e9c19188810066 0x21cc39c86df0d2a))) (w 0x1f3c03d813102f6 0x19c07f098e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,143617366974359995321851920390),(3,139104395567159),(4,385050),(5,1121499123834781831),(6,6107291677),(7,12322843926036473929742),(8,1747451637243011144),(9,1121528810715930797),(11,1058470170803470504),(12,1425454),(14,14362820694),(15,114859759901112008570536001),(16,1612416770911297606),(17,432),(18,517973337956999210),(19,1712216),(20,119859249913883),(21,16913227900),(22,19193880587),(23,1837662170403078232),(24,1049437680969285774),(25,8356885125628594972429082647740431),(26,4612136414126534795290),(27,1085468677548400809),(28,1841990940970115082),(29,180238),(30,810745251450986638),(31,119859250954267),(32,1139547609687761010),(33,100609676501018),(34,247614304170548639289955237906),(35,1581239),(38,385046),(39,8523238036900702134387),(40,532370136464194273534947934346),(41,6899870506970986455055),(42,96768768655499),(43,16912449650),(44,5906292758),(45,119858982182937),(46,753741),(47,15637749782),(48,9187518983037966016681),(49,75264155630643656784552017),(50,428),(51,1441271739807645752),(52,68727262249052),(53,9187518997881440100524),(54,6174195729),(55,100617462112370),(57,1139543212648317146),(58,9298280512273448853643),(59,12885647424),(60,136905640812658),(62,14362787926),(64,134154512908402),(66,1139531664017686696),(67,8597025012095827361942),(68,129208120270962),(69,1785970),(70,8892172917275381571719),(71,175926222979120),(72,23623041104),(73,126458199326809),(74,9335174030110903369873),(75,121502142488635),(76,199027308847139),(77,76473745587108476802629746),(78,1693419988130267224),(80,58830449360938),(81,1810520),(82,56630687907854),(83,114859759901061978576855105),(84,6107512851),(85,75264192533135155638116494),(86,247614305093047990154204168202),(87,120410684416114),(88,23623073872),(89,102816619585650),(90,1012665177679242373201192566809),(91,139103053766856),(92,136905641074802),(93,224307083698201),(94,1139543212648243404),(95,1121515065813385239),(96,117660093562903),(97,15436898419),(98,134702188298408),(101,13872496542212319518776),(105,1121523315171057833),(106,623997044324473762467060047987),(108,708131929048232147833843892247),(110,9298280541960262721681),(111,1121515067021910185),(112,753752),(118,1841990941238583302),(119,98968060395688),(121,413),(122,102815612772491),(126,1966294),(128,420),(129,110025605586145804857073740),(130,424),(131,213014),(136,1139547609016713330),(137,1823976541990764550),(138,1121515066753458290),(139,720976),(141,517972787932479526),(142,846853145309220564801958363154),(143,623997044287575753677314777203),(145,63779392733266),(146,753744),(147,842274297670066290),(149,43524686926147952790552582),(150,842273747646120104),(151,1121520564311597170),(155,15090724729618878808074),(156,206716307021912),(158,1099007517198532722),(159,307039356319764441765379637276),(160,139100771647642),(163,91819019944070),(164,1585405623944298640),(165,8120705079),(166,6107389974),(170,1085496716772614289),(172,1139543212648169641),(175,14905419600110310195234),(176,1805998431794724936),(177,95117554827398),(178,1824012830304206920),(180,9335137998013805789329),(182,828762948831117480),(184,194621209362531),(186,1747451636638908488),(187,1837523629186318408),(189,1751918947952836614),(190,23623065677),(191,1139539913509396685),(193,29058670640),(194,517964540790104090),(195,123624987840963526472687634),(196,56524071293057989585592434),(198,56630755123222),(201,1842004685469474822),(202,134155587002482),(204,138552827674704),(205,1035923583082487942),(206,842273745968218226),(207,753681),(209,720913),(210,6107562013),(211,1085466478256726161),(212,76473745654670720235151568),(217,8080516178031825715357),(218,98967926169768),(219,98967590600871),(220,1824026575273435208),(221,1837537374155546696),(222,1751930493898776586),(224,1837523629521862681),(225,479173070429054189439613936833512196915206),(226,297135835857889432578000748568),(248,7017998479299053705291418459914246),(264,124528251687765581851271193),(321,136905573990581),(326,562998336295469085),(345,139104932790453),(358,1139543212648169648),(365,25841342136342),(368,1121499123901980838),(375,3449203),(433,563016481593196636),(445,1515585),(465,9335016377181950771286),(466,9335137971074227364009),(473,130304208887976),(475,183624683593798),(476,157236270161967),(477,7302553858654747506415458362916934),(508,157236001693710),(509,2332724718724998253256490438705158),(527,846853145309220565352855535686),(626,15705358563),(632,193522435842136),(696,1121528812594897041),(745,9150670557827942711496),(782,8120705080),(792,8389328925),(803,3547423),(807,1450049),(814,532528),(829,14362787863),(831,9187582063123052830896),(833,3547447),(845,98967590600728),(851,8120926288),(853,8120926233),(857,1040432681274704047),(860,3514703),(862,3187027),(871,139103456157864),(875,3514715),(913,1058465771280498856),(922,8389353552),(998,963869287847886934),(1005,16643735641),(1014,1121515066753458342),(1015,968375087236817043),(1042,117660227149882),(1090,8120893520),(1100,139104395853997),(1122,19193348113),(1145,14362288217),(1155,981883686357368922),(1170,1121528813870252205),(1186,3514721),(1189,3481935),(1200,72538648572195291275821096),(1202,1040432131049119914),(1206,9187442420744721891414),(1210,3449175),(1220,3481963),(1223,3514655),(1243,1896072624640409638),(1267,15772237997),(1284,3514711),(1295,11745468558),(1303,132506722107441),(1308,3449191),(1313,864793395117564060),(1316,14020966716625669070901),(1336,136905573990569),(1344,563016481593032760),(1355,1121528813870252208),(1357,19193315345),(1388,23623311433),(1408,157236001693722),(1419,1085463728873414798),(1432,8389353560),(1446,75264635322574957228515506),(1449,1085463728604979342),(1488,11610996782),(1497,136905372786861),(1500,1540287703315832914),(1514,9335137998015013806255),(1552,102816283992218),(1557,139104597278893),(1582,1121528812326428817),(1590,1139543212648267957),(1607,16644751449),(1613,128649974718551),(1618,127557711626329),(1621,21475369016),(1631,921139219441970303187357696050),(1645,1121523862846480534),(1666,842274297670353043),(1685,11437499272096421175318),(1687,1121528813870309527),(1697,824254950418817166),(1711,8120705049),(1728,6863017558368784269427),(1738,138548934844502),(1760,532536),(1800,9335174016363987919017),(1806,9335174024610325127337),(1848,117658213883932),(1852,1085494517749383337),(1859,16107880537),(1862,138552827412569),(1867,842273747645841542),(1914,1558296054712647739),(1934,8892312527214696603738),(1940,1121528812863414441),(1944,1085497266058682513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2048681 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xcc01481df00a5 0x7b40b687ef028e 0x1f3c439811302be 0x2a6c3b08d4301d2) (w 0xb5416882bf00e2 0xec03d807f00ce 0x1a54032898f020e 0x63c023883d01e6)) (q (w 0x22c02d804d0032 0x3d44134033898e 0x3ac07b81470f4e 0x41c0c78033013e) (w 0x263c54d87611a86 0x6401d807100ca 0x131c045805b009a 0x360422987ec8067))) (q (q (w 0x21fc01982e10576 0x1a5403382bf05b2 0x16c023883d01e6 0x20f2019c4c70116) (w 0x4fa029c04706f6 0x2b6454080cb07ce 0x1f6c16c86ab110a 0x3cc39686df10fe)) (q (w 0xbc440406790e6 0x19c2fa832308be 0x209c01f80290326 0x14c15c826d018a) (w 0x3cc36f816702d6 0x11c41e87cf10e6 0x31c263808b00b6 0x32aa014c033019a)))) (q (q (q (w 0x11c41e803f81ce 0x14bc102890680a7 0x3c7443f85890b16 0x21ec1f287610422) (w 0xa402980910346 0x20f407986df0d2a 0x131c045805b008e 0x9443b40298066)) (q (w 0x6440df855710f2 0x91458b8589059a 0x21ec1f2888116a6 0xfc4398091005e) (w 0x1c403d80190072 0x231409980090ec2 0x1f3c41e80330052 0x263c07986df0d2a))) (q (q (w 0x22c02d804700ca 0x3e40bd4025898e 0xe401d810700fe 0xa6032898f005a) (w 0x4ac4b081550e45 0x17d40cf83e505be 0x16b4251873514e2 0x1f9404c8595197e)) (q (w 0x4001814f02a6 0xa40a1814502a2 0x2ec0b281750e4e 0x4144c4810105de) (w 0xb407986df02fa 0x11dc22f8065131e 0x12000c47508e2 0xb401d814d00fe))))) (q (q (q (q (w 0x8c2001c065131e 0x19ac07f83b9118a 0x39c0bd8005011e 0x48c2028003019a) (w 0x55c0ae87d30b2a 0x427984ed02b6 0x40417780f30d2a 0x1944c7802d053a)) (q (w 0x4cc1ec84fe8003 0x224c04a84851106 0x225c44587630246 0x13cc27784ed0272) (w 0x1944c780f30e5a 0xe1f281011472 0x1f743a88c6d02d1 0x5d401480990fd2))) (q (q (w 0xf941f480030176 0x2440d1849d093e 0x1dc0008b3101c2 0x16c023802502fa) (w 0x3cc08286df1312 0x182000c4c70116 0x7c2001ce1d05ca 0x22a002c13300fe)) (q (w 0x17ec3c784c701aa 0x2ecc0db40258002 0x34bc29182bb19b6 0x943ca80030f1e) (w 0x2ecc34d40258002 0x401282e505be 0x2cc2012c0010f1e 0x11c3bf84a3014e)))) (q (q (q (w 0x1fc1b483e28053 0x40c054870d02f6 0x1cc3c6839d09b6 0x262435c87750f1e) (w 0x1944c7802d020a 0x3842017c7950f0a 0xa4017403381be 0x1a5436f873902fa)) (q (w 0x30c3c2878b01e6 0x4263808b004a 0x1e14598802e804b 0x174a014c78b0186) (w 0x5242ab83e51e62 0x17ec25183630e6a 0x25140be878f005e 0x30c3c2879300ca))) (q (q (w 0x13c1d240398f16 0xc94191869b006e 0x1cd40d287950ee6 0x943c280390f1e) (w 0xde00084c70116 0x259402a805105e1 0x1d3c12286b31cf2 0x1e3c01b83e507d6)) (q (w 0x131c04580390322 0xde0008025008e 0x21a007c00f0d4d 0x1624102869b035e) (w 0xc3c00783e50b16 0x31c3b9877d0f1e 0x3400483b90452 0x640418183009a)))))) (q (q (q (q (q (w 0x8c4c786b9006e 0x1e143bf879300ca 0x42638047004a 0x132c2da8068801b) (w 0xa42ab802f038a 0x2a5c2c480c30f16 0x3cc36f817d0f0e 0x1e3c1f483e50f0a)) (q (w 0x1dfc0a5864f0f26 0x3c43be87730616 0x3e3c2877b01fe 0x3c08380d90009) (w 0x263c3ba878707d2 0x1e143bd80650dae 0xf401880aa800b 0x1e4c19282b30d36))) (q (q (w 0x1c43a7817515b2 0x4cc46281bd0032 0x1dd43c381070012 0xb407986df02fa) (w 0x117c2118065131e 0x42007c4a50ee6 0xf7c00d837902f6 0x3c07c848707b6)) (q (w 0x1cd409281170f2a 0x263c35c802d000a 0x1e143c3877500ca 0x10ec000800d0ef6) (w 0x202000c4c70116 0x6d2002c2990522 0x3611282270362 0x64a007c9b70201)))) (q (q (q (w 0x12c050401180fe 0xa6c2fa401b8092 0x403e802585be 0x35c22081868053) (w 0x290c33f8012805b 0x15bc3bd8325062a 0x1734743831f000e 0x1e0008e8d191e)) (q (w 0x1c465281ad0019 0x13401d805f0032 0xcc33d800d8002 0x117c2e680070d36) (w 0x1e0008e8d191e 0x43c183ff1de9 0x4c0a088248027 0x61403280e90dae))) (q (q (w 0x323c0038a711d1a 0x43c1878508be 0xacc615869a8027 0x14b4743402f94e2) (w 0x12742f88013016e 0x323c7468007005e 0xba009c45f0002 0x117c7468007012e)) (q (w 0x43c1877d191e 0xce36781948063 0x4c01980310f09 0x1c22f8a71005e) (w 0xc60008c8f1d1a 0x14a407789e709c9 0x125405b8111000a 0x4c0ca80310926))))) (q (q (q (q (w 0x17c42fa8a71005e 0x323c22f8e8d000e 0x426440058002 0x4e03a8e96800f) (w 0x6ec07d8011026d 0x11c3bf801f0086 0x1944c787750f0e 0x1e0c07987390d2a)) (q (w 0x68402240118002 0x2c0469582ad01ee 0x443bd867b04c6 0x1944c787750f0e) (w 0x43c180230d06 0xb9408f82e08023 0xbe00080d31e52 0x326c37e83650775))) (q (q (w 0x18c0aa81650126 0x1d3c1f28e8707ce 0x1e1c479819f024a 0x1a6c0808a3908c2) (w 0x209401285fb005e 0x1e0c23280050022 0xc622f8001191e 0x6cc02681d50031)) (q (w 0x6ec2658773005a 0xbc34d80310966 0x1ae43ba8787004a 0x4441285fb00ca) (w 0x1e0c2328005000e 0x96000845f191e 0x66407683e702ed 0x3434d402f9ce2)))) (q (q (q (w 0x6450f802f061e 0xfe4026807100fe 0x943bd867b1602 0x1944c78011104a) (w 0x1dd43c38c8f08be 0x43c1846508c2 0x472008c0050bf6 0x5d4056802d0d7a)) (q (w 0x7c25781bb0996 0x1a5439c80fb01ee 0x3cc02186b91412 0x117c023877f00ca) (w 0x119423087750f0e 0x1c24180050f06 0x1df40008c8f0022 0x6ec02e8176803f))) (q (q (w 0x41c01d807f0326 0x1e1c3be801f0cf6 0x1e0c23284610eea 0x39c200fc001000a) (w 0x30840748109006a 0x1a6a012c0b30002 0x4543bf802501be 0x1dd43c3845f008e)) (q (w 0x46478007000a 0xa0a012c01f0022 0x15c4743402d80f2 0x19ec647806d0e9e) (w 0x17d405c8001004a 0xc4c73884b305d6 0x9422f802d0d36 0x46478011003e))))))) (q (q (q (q (q (q (w 0xb434d8309000a 0x46478011003e 0x19ec016800d08be 0x4647845f004a) (w 0xc5474640058022 0x7406f80290f9a 0x323c002846900fa 0x58a006c45f0002)) (q (w 0x4c610810b021a 0x70405a80188023 0x292474383e7011a 0x218c3e5801d0162) (w 0x11a403e80471076 0x1a54032894503da 0x70a009c0f30e72 0x13404180090192))) (q (q (w 0x132c0d981d50032 0x1ae44a280131b2a 0x17ec008801500ca 0x37c3e68007001a) (w 0x743e588630052 0x117c234847500fa 0x160028001191e 0xec02680711741)) (q (w 0x21bc6af883a8013 0x162006c0470002 0x14006801381a2 0x5633d8058801b) (w 0x4002800d00fa 0x7e0028058801b 0x1e0a012c67b00fa 0xa60068001003e)))) (q (q (q (w 0xa4c44c81590d35 0x31c15c888507ca 0x1e4c002878f0cf6 0x1872016c00d0002) (w 0x1dfc3c9802d057e 0x1972016c029001a 0xf9404e8519145e 0xbe07988850e5a)) (q (w 0x1e4c00285af0f1e 0x5a019c00d0063 0x2240c5813d092e 0x1e2c1b2800e802f) (w 0xbc2d685db002e 0xae40b9806f0f1e 0x1e4c00282bf0182 0x19ec01580330f06))) (q (q (w 0x370400680c70002 0x1dfc0038029005a 0x11c00a400f801a 0x1400680010f06) (w 0x212007c00f002f 0x16242c5856f035e 0xae43a78293034e 0xf941f5849d0576)) (q (w 0x1e3c063867b057e 0x16430e811701c2 0x43c18793000a 0xa6006877f001a) (w 0x1dfc01480310f29 0x6c099402b801a 0xd941ec80ad02e2 0x1afc02c841f01ae))))) (q (q (q (q (w 0x12ac0dc81610dd6 0xf9c1f4898f1412 0x2cc408b806501c2 0x1e0c3ba8787000a) (w 0x1e54015878d0002 0x5c007800d0052 0x3e14687a4801b 0x241d14017857e)) (q (w 0x403e800d0006 0x2f406f819a8007 0x46a004c17f17aa 0x21a408b803b07b2) (w 0x2c17081730012 0x34002831512da 0x219c003801d00fa 0xc43580c30002))) (q (q (w 0x31743af40038002 0x45c09681a307ca 0x1418a896d0572 0x31c00e807d001a) (w 0x4001886b0002 0x21c400284f08007 0x2603289450002 0xc3c1d981b50b11)) (q (w 0x1e941f280dd0366 0x18c408b875f01fa 0x21c400488610346 0x403e801d0006) (w 0x14009800d000a 0x67400580e48007 0x44424c80af062a 0x1f400e80b3001a)))) (q (q (q (w 0xb6c00c40098002 0x39468281bf0312 0x2c17082b902e6 0x74059800d12da) (w 0x5a005c00100fa 0x4461081270212 0x1c00480570016 0x74059800d000a)) (q (w 0x15a005c00100fa 0x1c0048109001e 0x31c0ce82b9057e 0x7441d80b30016) (w 0xc002800100fa 0x4bc0378b4c8007 0x4035816d00f2 0xc068801e8013))) (q (q (w 0x3040108cda8007 0x4040c68a39018e 0x3416f80050002 0x102005c18d0cf6) (w 0x3e00680050146 0xfa420f86bd02e9 0x25d44a583b70956 0x40408280e1022e)) (q (w 0x402380248023 0x336c33d40038006 0x1640068001018e 0x34002878f0a46) (w 0x4e00180010f06 0x34c34d80271249 0x4001800d000a 0x43c18005002a)))))) (q (q (q (w 0xc009878f0006 0x4cc02580a48027 0xfa45dc83fb00f6 0x191c4ba894b076e) (w 0x414070811701b6 0xd940c680230202 0x1e1c00280130f16 0xc00087830eea)) (q (w 0x140048014802f 0xc0008783001a 0x2a004c16b02ce 0x14004878b06ca) (w 0x2600180010f06 0x12743c781a90f29 0x38400880bf07ca 0x34002818d022e))) (q (q (w 0xc3c183650f0e 0x24241869b0002 0x443ca400b8006 0x1e1c002800b001e) (w 0x1e2c1b28483002e 0x1c00087830026 0x317404d400b8006 0x12743c787950e9e)) (q (w 0x38400883e507d6 0x3400284e5022e 0x1e0c3c583650f0e 0x4c00580010006) (w 0x5c00384830012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h76 h79 h94 h95 h97 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2048681 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4030 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1115 82),Z2077,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u39 Z319 39),Z4132,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1283,(R (R Z2275 u76 76) u112 112),Z3578⟩,⟨Z650,(R u94 Z1479 94),(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨Z940,(R u98 Z1826 98),Z2901,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4050,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3317⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1344,(R u48 Z2331 48),Z3620⟩,⟨(R u94 Z707 94),(R u94 Z1542 94),(R Z2673 u56 56),Z3841⟩,⟨(R u18 Z972 18),(R u39 Z1868 39),Z2958,Z3946⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4072,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1216,Z2179,Z3463⟩,⟨Z492,Z1395,(R Z2377 u112 112),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),Z1649,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z1025,(R u98 Z1932 98),Z2994,Z3985⟩⟩,⟨⟨⟨Z275,Z4114,Z275,Z275⟩,Z1247,(R u48 Z2224 48),Z3538⟩,⟨Z558,Z1425,Z2513,Z3759⟩,⟨(R u82 Z901 82),(R u39 Z1751 39),Z2781,Z3908⟩,⟨Z1064,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3090,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2088,Z3220⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4144,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u18 Z1290 18),Z2294,Z3591⟩,⟨Z654,(R u94 Z1528 94),Z2624,Z3808⟩,⟨Z951,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u34 Z2137 34),Z3325⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1364 u31 31) u59 59),Z2339,Z3637⟩,⟨(R u94 Z716 94),(R u94 Z1548 94),Z2681,Z3849⟩,⟨(R u18 Z985 18),Z1888,(R Z2963 u125 125),Z3953⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4076,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨(R u15 Z513 15),Z1400,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3721⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),Z2733,Z3884⟩,⟨Z1038,(R u98 Z1942 98),Z3001,Z3991⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,Z1259,(R u48 Z2230 48),Z3543⟩,⟨Z618,Z1438,(R Z2539 u97 97),Z3764⟩,⟨(R u82 Z909 82),(R u39 Z1765 39),Z2788,Z3913⟩,⟨Z1072,(R u48 (R u39 Z2016 39) 48),(R Z3096 u59 59),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),Z2102,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨(R Z666 u79 79),(R u94 Z1533 94),(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨Z961,(R u98 Z1840 98),Z2921,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4061 u56 56),Z139,Z139⟩,(R Z1205 u56 56),(R u98 Z2154 98),Z3335⟩,⟨⟨(R u65 Z446 65),(R Z4164 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1370,(R u48 Z2344 48),Z3665⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u94 Z1552 94),Z2692,Z3860⟩,⟨(R u82 Z1007 82),(R (R Z1904 u97 97) u103 103),Z2968,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1228,(R u111 Z2201 111),Z3495⟩,⟨(R u15 Z519 15),Z1406,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3733⟩,⟨(R u18 Z886 18),(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨Z1046,(R u98 Z1950 98),Z3015,Z3998⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,Z1265,(R u48 Z2236 48),Z3553⟩,⟨(R u15 Z622 15),(R Z1446 u76 76),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,Z2795,Z3917⟩,⟨(R u18 Z1083 18),(R (R Z2059 u103 103) u112 112),(R (R Z3118 u123 123) u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4046 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1156,(R Z2115 u97 97),(R u63 Z3268 63)⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,(R u82 Z1329 82),(R u111 Z2315 111),Z3616⟩,⟨Z671,(R u94 Z1538 94),Z2647,Z3835⟩,⟨Z965,(R u39 Z1854 39),(R (R Z2938 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4065,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1212,Z2166,Z3451⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),Z2363,Z3686⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2699,Z3873⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),Z2989,Z3981⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4095 u56 56),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,(R u111 Z2209 111),Z3521⟩,⟨(R u15 Z529 15),Z1413,Z2488,Z3741⟩,⟨(R u18 Z894 18),(R u98 Z1740 98),Z2761,Z3902⟩,⟨Z1053,(R u39 Z1965 39),Z3084,Z4007⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4128,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1274,Z2247,Z3572⟩,⟨(R u15 Z631 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3793⟩,⟨Z934,(R u34 Z1801 34),Z2804,(R Z3922 u76 76)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2065,(R Z3123 u128 128),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4031,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2080,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4141,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1285,Z2276,Z3579⟩,⟨Z651,(R u94 Z1481 94),(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨Z948,(R u98 Z1827 98),Z2904,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3318⟩,⟨⟨(R u1 Z417 1),Z4157,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1355,(R u48 Z2332 48),Z3632⟩,⟨(R u94 Z709 94),(R u94 Z1545 94),Z2678,Z3842⟩,⟨(R u18 Z974 18),Z1872,(R (R Z2959 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4073,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1217,(R (R Z2191 u47 47) u59 59),Z3464⟩,⟨(R (R Z509 u66 66) u76 76),Z1397,(R Z2378 u112 112),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1657 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z1027,(R u98 Z1936 98),Z2995,Z3986⟩⟩,⟨⟨⟨Z281,Z4116,Z281,Z281⟩,Z1248,Z2226,Z3539⟩,⟨(R (R Z559 u76 76) u79 79),Z1427,Z2525,Z3760⟩,⟨(R u82 Z902 82),(R u39 Z1752 39),Z2782,Z3910⟩,⟨Z1065,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3092 u59 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1130,Z2089,(R u94 Z3221 94)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4145 u56 56),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3593⟩,⟨Z663,(R u94 Z1529 94),Z2630,Z3809⟩,⟨Z952,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1184,(R u98 Z2145 98),Z3327⟩,⟨⟨(R u1 Z426 1),Z4161,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2341 48),Z3639⟩,⟨Z719,(R u94 Z1549 94),Z2682,Z3854⟩,⟨(R u82 Z997 82),Z1898,(R (R Z2964 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4077,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1225,(R u111 Z2197 111),Z3489⟩,⟨Z516,Z1401,(R u48 Z2446 48),Z3722⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),Z2745,Z3885⟩,⟨Z1039,(R u98 Z1943 98),Z3003,Z3995⟩⟩,⟨⟨⟨Z293,(R Z4120 u56 56),Z293,Z293⟩,Z1260,Z2231,Z3545⟩,⟨(R u15 Z619 15),(R Z1441 u76 76),Z2541,Z3773⟩,⟨(R u82 Z910 82),Z1766,Z2789,(R Z3914 u56 56)⟩,⟨Z1074,(R u48 (R u39 Z2020 39) 48),Z3111,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1153 u31 31) u55 55),Z2106,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z388,Z4149,Z388,Z388⟩,(R u94 (R u82 Z1319 82) 94),(R u111 Z2303 111),Z3613⟩,⟨(R Z667 u79 79),(R u94 Z1534 94),(R Z2643 u119 119),Z3823⟩,⟨Z962,(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z173,Z4062,Z173,Z173⟩,(R Z1208 u56 56),(R u98 Z2157 98),Z3337⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,(R u48 Z2345 48),Z3670⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1606,Z2693,Z3861⟩,⟨(R u82 Z1008 82),Z1905,Z2969,Z3958⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4088,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1229,(R u111 Z2203 111),Z3496⟩,⟨Z522,Z1407,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3735⟩,⟨(R u18 Z887 18),(R u98 Z1736 98),(R Z2751 u125 125),Z3899⟩,⟨Z1048,Z1955,Z3016,Z4001⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4125,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1268,(R u48 Z2240 48),Z3559⟩,⟨Z625,Z1447,(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z917,(R (R Z1794 u97 97) u103 103),Z2799,(R Z3918 u76 76)⟩,⟨(R u18 Z1088 18),(R (R Z2061 u103 103) u112 112),(R (R Z3119 u123 123) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,Z2117,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R u94 (R u82 Z1332 82) 94),(R Z2327 u125 125),Z3617⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1539 94),Z2655,Z3837⟩,⟨Z966,(R u39 Z1855 39),Z2946,Z3943⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4068,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1213,Z2170,Z3456⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),Z2374,Z3688⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R (R Z1631 u16 16) u31 31),Z2700,Z3874⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),Z2990,Z3982⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4097,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,(R u111 Z2214 111),Z3524⟩,⟨(R u15 Z530 15),Z1418,Z2499,Z3745⟩,⟨(R u18 Z896 18),(R u98 Z1742 98),Z2762,Z3903⟩,⟨Z1058,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3086,Z4008⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4129 u56 56),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1277,Z2252,Z3574⟩,⟨(R u15 Z632 15),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨Z935,(R u34 Z1802 34),Z2805,(R Z3923 u76 76)⟩,⟨(R u82 Z1108 82),Z2067,Z3177,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4032,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u94 (R u82 Z1120 82) 94),Z2083,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z329,Z4142,Z329,Z329⟩,Z1286,Z2283,Z3587⟩,⟨Z652,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨Z949,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3321⟩,⟨⟨(R u1 Z421 1),(R Z4158 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1362 u31 31),(R u48 Z2333 48),Z3633⟩,⟨(R u94 Z711 94),(R u94 Z1546 94),Z2679,Z3847⟩,⟨(R u18 Z981 18),Z1877,(R (R Z2960 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4074,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1218,(R (R Z2193 u47 47) u59 59),Z3465⟩,⟨(R (R Z511 u66 66) u76 76),Z1398,(R Z2379 u112 112),Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨Z1032,(R u98 Z1937 98),Z2997,Z3987⟩⟩,⟨⟨⟨Z283,Z4117,Z283,Z283⟩,Z1251,(R u48 Z2228 48),Z3540⟩,⟨(R (R Z560 u76 76) u79 79),Z1429,(R Z2537 u97 97),Z3762⟩,⟨(R u82 Z906 82),(R u39 Z1763 39),Z2783,Z3911⟩,⟨Z1069,Z2011,(R Z3093 u59 59),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1132,Z2093,(R u94 Z3222 94)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4146 u56 56),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u18 Z1302 18),(R (R Z2299 u47 47) u61 61),Z3594⟩,⟨Z664,(R u94 Z1530 94),Z2636,Z3810⟩,⟨Z953,(R u98 Z1838 98),(R Z2911 u128 128),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,(R u98 Z2148 98),Z3328⟩,⟨⟨(R u65 Z440 65),(R Z4162 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2342 48),Z3641⟩,⟨(R u15 Z735 15),(R u94 Z1550 94),Z2690,Z3858⟩,⟨(R u82 Z998 82),(R (R Z1900 u97 97) u103 103),Z2965,Z3955⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4078,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1226,Z2198,Z3491⟩,⟨(R u15 Z517 15),Z1403,(R u48 Z2449 48),Z3724⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1723 34),(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨Z1043,(R u98 Z1948 98),Z3004,Z3996⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4121,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1262,Z2233,Z3546⟩,⟨(R u15 Z620 15),(R Z1443 u76 76),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R u82 Z912 82),Z1780,Z2793,Z3915⟩,⟨Z1076,Z2053,Z3112,Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R (R Z1154 u31 31) u55 55),Z2109,(R u63 Z3265 63)⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,(R u82 Z1323 82),(R u111 Z2304 111),Z3614⟩,⟨(R Z668 u79 79),(R u94 Z1535 94),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨Z963,Z1850,(R (R Z2934 u59 59) u61 61),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z177,Z4063,Z177,Z177⟩,Z1210,(R u98 Z2160 98),Z3339⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,Z2354,Z3680⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1628 u30 30) u31 31),Z2696,Z3866⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),Z2971,Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1230,Z2205,Z3505⟩,⟨(R u15 Z524 15),Z1411,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3738⟩,⟨(R u18 Z891 18),(R u98 Z1737 98),(R (R Z2752 u119 119) u125 125),Z3900⟩,⟨Z1051,(R u39 Z1959 39),Z3017,Z4003⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1271,(R u48 Z2241 48),Z3560⟩,⟨Z628,Z1464,(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨Z922,(R (R Z1795 u97 97) u103 103),Z2801,(R Z3920 u76 76)⟩,⟨(R u18 Z1089 18),(R (R Z2062 u103 103) u112 112),(R (R Z3120 u123 123) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨⟨Z405,(R Z4154 u56 56),Z405,Z405⟩,Z1341,Z2329,Z3618⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1540 94),Z2656,Z3839⟩,⟨Z967,(R u39 Z1866 39),Z2947,Z3944⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4069,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1214,Z2172,Z3460⟩,⟨Z460,(R (R Z1393 u95 95) u123 123),Z2375,Z3697⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u94 Z1643 94),Z2719,Z3875⟩,⟨Z1021,(R u34 Z1917 34),Z2991,Z3983⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,(R Z2220 u123 123),Z3525⟩,⟨(R u15 Z531 15),Z1421,Z2511,Z3756⟩,⟨(R u18 Z898 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2776 u56 56),Z3904⟩,⟨Z1059,(R (R u39 Z1980 39) u47 47),Z3087,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4130,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1280,Z2257,Z3575⟩,⟨(R u15 Z633 15),(R (R Z1473 u31 31) u61 61),Z2594,Z3799⟩,⟨Z937,(R u34 Z1810 34),Z2897,(R Z3924 u76 76)⟩,⟨(R u82 Z1109 82),Z2070,Z3194,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4033,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),Z2086,(R Z3203 u30 30)⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,Z1288,Z2285,Z3589⟩,⟨Z653,(R u94 Z1527 94),Z2623,Z3806⟩,⟨Z950,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3323⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1363 u31 31) u59 59),Z2338,Z3635⟩,⟨(R u94 Z713 94),(R u94 Z1547 94),Z2680,Z3848⟩,⟨(R u18 Z983 18),Z1886,(R (R Z2961 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4075 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1223,(R (R Z2195 u47 47) u59 59),Z3467⟩,⟨Z512,Z1399,(R u127 (R u111 Z2420 111) 127),Z3719⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z2732,Z3883⟩,⟨Z1037,(R u98 Z1938 98),Z2998,Z3988⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,Z1256,(R u48 Z2229 48),Z3542⟩,⟨Z575,Z1433,(R Z2538 u97 97),Z3763⟩,⟨(R u82 Z907 82),(R u39 Z1764 39),Z2787,Z3912⟩,⟨Z1070,(R u48 (R u39 Z2013 39) 48),(R Z3094 u59 59),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4039,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1135,Z2096,(R u94 Z3223 94)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4147,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨(R Z665 u79 79),(R u94 Z1532 94),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨Z960,(R u98 Z1839 98),Z2912,(R (R Z3936 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,(R u98 Z2151 98),Z3333⟩,⟨⟨(R u65 Z443 65),(R Z4163 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1369,(R u48 Z2343 48),Z3661⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u94 Z1551 94),Z2691,Z3859⟩,⟨(R u82 Z1000 82),(R (R Z1901 u97 97) u103 103),Z2966,Z3956⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4081,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,Z2200,Z3493⟩,⟨(R u15 Z518 15),Z1404,(R u48 (R Z2456 u47 47) 48),Z3726⟩,⟨(R u18 Z885 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),(R Z3895 u76 76)⟩,⟨Z1044,(R u98 Z1949 98),Z3007,Z3997⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4122,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1264,(R u48 Z2235 48),Z3547⟩,⟨(R u15 Z621 15),(R Z1445 u76 76),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u82 Z914 82),Z1781,Z2794,Z3916⟩,⟨(R u18 Z1077 18),Z2056,Z3113,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2112 u97 97),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,(R u94 (R u82 Z1325 82) 94),(R u111 Z2313 111),Z3615⟩,⟨(R Z670 u79 79),(R u94 Z1536 94),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨Z964,Z1852,(R (R Z2935 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,Z1211,(R u98 Z2163 98),Z3341⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1389 u95 95) u123 123),Z2361,Z3684⟩,⟨Z817,(R (R (R Z1629 u16 16) u30 30) u31 31),Z2697,Z3868⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),Z2972,Z3960⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4093,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1234,(R u111 Z2207 111),Z3517⟩,⟨(R u15 Z525 15),Z1412,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3739⟩,⟨(R u18 Z893 18),(R u98 Z1739 98),Z2753,Z3901⟩,⟨Z1052,(R u39 Z1962 39),Z3071,Z4006⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4127,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1273,(R u48 Z2242 48),Z3561⟩,⟨(R u15 Z630 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3792⟩,⟨Z926,Z1799,Z2802,(R Z3921 u76 76)⟩,⟨(R u82 Z1103 82),Z2064,(R (R Z3122 u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R u34 Z2122 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,Z1343,(R u48 Z2330 48),Z3619⟩,⟨(R u94 Z700 94),(R u94 Z1541 94),(R Z2670 u56 56),Z3840⟩,⟨Z970,(R u39 Z1867 39),Z2948,Z3945⟩⟩,⟨⟨⟨Z194,Z4071,Z194,Z194⟩,Z1215,Z2174,Z3462⟩,⟨Z472,Z1394,(R Z2376 u112 112),Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),(R u94 Z1644 94),(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨Z1023,(R u34 Z1918 34),Z2992,Z3984⟩⟩,⟨⟨⟨Z244,Z4101,Z244,Z244⟩,Z1242,Z2223,Z3536⟩,⟨Z554,Z1424,Z2512,Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,(R Z2779 u56 56),Z3907⟩,⟨Z1063,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3089,(R Z4010 u56 56)⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z4131,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1282,(R (R Z2271 u76 76) u112 112),Z3577⟩,⟨(R u15 Z634 15),(R u94 Z1478 94),(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨Z938,(R u34 Z1813 34),Z2898,(R Z3925 u76 76)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2076,(R Z3198 u61 61),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
