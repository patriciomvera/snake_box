import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369715802) (lf 90119) (lf 90119)) (lf 96768768688270) (lf 16443449557) (lf 3309861)) (node (lf 1466523) (lf 3825639449) (lf 6510321755) (lf 3211609)) (node (lf 8117414157133615939724) (lf 117661570236615) (lf 1892455) (lf 119856431841296)) (node (lf 1384489) (lf 12322848423588720623630) (lf 134706483585203) (lf 100067235512366))) (node (node (node (lf 5033287691) (lf 16242221170) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 118761685926038) (lf 3326259)) (node (lf 30238650327047) (lf 172627285327898) (lf 123709890928797) (lf 3342691)) (node (lf 2214846489) (lf 15638077641) (lf 7047274537) (lf 123155503644696)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 1117027413064843444) (lf 117659958689846))) (node (node (lf 25840603750407) (lf 1482805) (lf 123709622509721) (lf 3506497)) (node (lf 7969822190145161576596) (lf 103916332482716) (lf 6375989279) (lf 3457393)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 129758144512170) (lf 15369207836)) (node (lf 102266259734699) (lf 941365585509941392) (lf 2040033) (lf 126456320278586))) (node (node (lf 97316511015049) (lf 31339772698647) (lf 12765570287955625001034) (lf 3359055)) (node (lf 12550643867) (lf 1876173) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 125356406571176) (lf 7315628109) (lf 7315529777) (lf 15435874334)) (node (lf 15906218125) (lf 14698602707) (lf 3178761) (lf 123159127523406)))) (node (node (node (node (lf 1543626759) (lf 16644784218) (lf 1543626759) (lf 1543626759)) (lf 3288719405) (lf 1761367) (lf 3162411)) (node (lf 10537345173) (lf 136901614297269) (lf 6241869853) (lf 3490139)) (node (lf 18144022454287) (lf 5436416071) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 7046832169) (lf 113813078204559) (lf 134156727763122) (lf 117659421818926))) (node (node (node (lf 95118293082253) (lf 133056342933606) (lf 95118293082253) (lf 95118293082253)) (lf 11289920813158069854242) (lf 53332287348821) (lf 3473719)) (node (lf 12282175639) (lf 103916399583387) (lf 1008927827197264028) (lf 3539303)) (node (lf 6509830175) (lf 15638012041) (lf 1117020815994978472) (lf 16644243480)) (node (lf 58827831877675) (lf 6510223433) (lf 136905641238713) (lf 15369420854))) (node (node (lf 81605370651179753903570950) (lf 7852204085) (lf 136904298930389) (lf 3195205)) (node (lf 1269787) (lf 21475295264) (lf 53332555735073) (lf 3424627)) (node (lf 123156108083344) (lf 129207314800843) (lf 129207784521898) (lf 16644276252)) (node (lf 3288703019) (lf 63227757764691) (lf 3195139) (lf 13825065027))) (node (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 121510733439179) (lf 3490127)) (node (lf 119859250954395) (lf 56630151028807) (lf 128658297356515) (lf 3473791)) (node (lf 56628540203047) (lf 13758980237) (lf 202317387923504) (lf 11677319203)) (node (lf 26941189316623) (lf 5973385299) (lf 3277083) (lf 128656685744206)))) (node (node (node (node (lf 4765048839) (lf 128657893703776) (lf 4765048839) (lf 4765048839)) (lf 401453) (lf 47834326425623) (lf 3359023)) (node (lf 14295474325) (lf 136901614280857) (lf 53332555702301) (lf 3318163)) (node (lf 10551960966121102983182) (lf 7047094345) (lf 128108608413863) (lf 10200793112)) (node (lf 11342766217) (lf 114363102445710) (lf 7852679221) (lf 15369355310))) (node (node (node (lf 1171471) (lf 16644980850) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 53332287234073) (lf 3359035)) (node (lf 1253401) (lf 103366643826842) (lf 6510338135) (lf 3342697)) (node (lf 53328528777233) (lf 58829174317131) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 58827831861259) (lf 123709085573325) (lf 136904835801273) (lf 16644489270))) (node (node (lf 13825605775) (lf 12685090997) (lf 123709622395033) (lf 3342661)) (node (lf 50031738724379) (lf 614467) (lf 12986944728738600452128) (lf 3449251)) (node (lf 811043) (lf 128657491869899) (lf 7315742765) (lf 12482723870)) (node (lf 11879686315) (lf 12470512453668838203458) (lf 3293443) (lf 827459))) (node (node (lf 7674638256168252833928) (lf 101167352135830) (lf 990912328639266970) (lf 3277139)) (node (lf 121506572230797) (lf 47834057990151) (lf 827491) (lf 85771570872336)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 64329148555315) (lf 14362001443)) (node (lf 1360113478899384334) (lf 7852466261) (lf 3440927) (lf 123159664394326)))) (node (node (node (node (lf 109962438246537) (lf 15436914790) (lf 109962438246537) (lf 109962438246537)) (lf 97318524493969) (lf 12617996332616565440534) (lf 3522863)) (node (lf 17044108140551) (lf 1531963) (lf 123709890977997) (lf 3514795)) (node (lf 18144022470681) (lf 14564270279) (lf 127558852591782) (lf 10201096216)) (node (lf 15637815465) (lf 5436465229) (lf 134706483601589) (lf 16644423726))) (node (node (lf 43433863553039) (lf 12550856883) (lf 136903762043093) (lf 3350935)) (node (lf 119309428007061) (lf 103916399665309) (lf 6376087631) (lf 3457387)) (node (lf 6509830169) (lf 58829174300683) (lf 130307900334283) (lf 117658213859356)) (node (lf 102816082665643) (lf 123709085573265) (lf 25502318700) (lf 119859250413626))) (node (node (lf 79724190736521) (lf 9002857885867424759956) (lf 1794139) (lf 3162443)) (node (lf 50031738707979) (lf 11953940565911115726914) (lf 15101305041) (lf 3391869)) (node (lf 1876137) (lf 7315497035) (lf 130307833233580) (lf 14630469662)) (node (lf 11879686285) (lf 133605361361107) (lf 3482023) (lf 16241279043))) (node (node (lf 1728661) (lf 1515577) (lf 120410617757850) (lf 3424599)) (node (lf 121508719730837) (lf 118211393167559) (lf 1876195) (lf 102264245534736)) (node (lf 127005875364007) (lf 44535523139599) (lf 1666395641519816754) (lf 15435874339)) (node (lf 97318524477583) (lf 14832804051) (lf 3178789) (lf 133055269191766))))) (node (node (node (node (node (lf 548871) (lf 126458467762266) (lf 548871) (lf 548871)) (lf 96768768655502) (lf 16443482325) (lf 3326245)) (node (lf 1728667) (lf 3825541145) (lf 53332555816989) (lf 3342681)) (node (lf 8117414155484147122316) (lf 126457663258823) (lf 57731273482311) (lf 123154966773776)) (node (lf 3825541159) (lf 12322848423588720590862) (lf 133605898215603) (lf 102266258800686))) (node (node (node (lf 2885902347) (lf 2031717) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 118761685827734) (lf 3359031)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 123709890863261) (lf 3359079)) (node (lf 53328528793625) (lf 14027399305) (lf 13282128667113555558440) (lf 15369175064)) (node (lf 1400875) (lf 5436465169) (lf 16712114409) (lf 119858981978166))) (node (node (lf 43432789794823) (lf 3825639475) (lf 136903762043081) (lf 3522881)) (node (lf 7969822186296669536392) (lf 103915929829532) (lf 1843297) (lf 3482023)) (node (lf 123705863905425) (lf 120410416455883) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 128654538801323) (lf 1008921229187940496) (lf 2031840) (lf 128655343566906))) (node (node (lf 114908697059465) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3408207)) (node (lf 14698127515) (lf 125358554317000) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 1368103) (lf 14027432139) (lf 7047094321) (lf 15704342558)) (node (lf 1433647) (lf 16309215443) (lf 3211535) (lf 13825253454)))) (node (node (node (node (lf 2617368583) (lf 15033213024) (lf 2617368583) (lf 2617368583)) (lf 3288719401) (lf 48934106587207) (lf 3244331)) (node (lf 12147957909) (lf 101717107875993) (lf 6510321749) (lf 3539291)) (node (lf 18144022421519) (lf 5973286983) (lf 1612345298024710182) (lf 133050571571216)) (node (lf 7046897705) (lf 114363102478534) (lf 133605831098546) (lf 119858445107246))) (node (node (node (lf 112710479126669) (lf 16644882534) (lf 112710479126669) (lf 112710479126669)) (lf 11289920815357093109794) (lf 53332287348809) (lf 3506487)) (node (lf 14429659287) (lf 102816351084699) (lf 995415378645057692) (lf 3178857)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 1925227) (lf 10469228572)) (node (lf 32438747488267) (lf 53331750363153) (lf 16712016089) (lf 126456051843126))) (node (node (lf 81605370723237347941498886) (lf 12416622771) (lf 123709622493337) (lf 3227973)) (node (lf 17044376608779) (lf 21475229728) (lf 53332287299617) (lf 3309941)) (node (lf 319523) (lf 119860593524939) (lf 1941613) (lf 286750)) (node (lf 7315234859) (lf 63228026200147) (lf 3227907) (lf 14362001475))) (node (node (lf 7674566190327676371080) (lf 101717107859607) (lf 121510733373595) (lf 3539279)) (node (lf 1286173) (lf 56630687899719) (lf 133056343867619) (lf 3506559)) (node (lf 56628540137479) (lf 14832771277) (lf 202317119488048) (lf 12214255651)) (node (lf 25841409253391) (lf 6241820755) (lf 3490077) (lf 133054732320846)))) (node (node (node (node (lf 9740061028098951421958) (lf 133055940280416) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 401449) (lf 12617996333166656897094) (lf 3440943)) (node (lf 99516339658901) (lf 136901614182553) (lf 6510321693) (lf 3375457)) (node (lf 10551960966121102950414) (lf 7047159881) (lf 127008828350631) (lf 95667712540696)) (node (lf 15637749927) (lf 113813011087502) (lf 13724904574675183108148) (lf 126455514972206))) (node (node (lf 17043571204107) (lf 12550840499) (lf 12691760790363645214744) (lf 3391803)) (node (lf 101715094462601) (lf 103366643761306) (lf 6510338127) (lf 3359083)) (node (lf 6509830173) (lf 58829979623499) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 90067113590792198824411146) (lf 114912858316945) (lf 1121530463204868280) (lf 12482797626))) (node (node (lf 13825851535) (lf 16443187381) (lf 136904298930329) (lf 3162439)) (node (lf 32437673615371) (lf 680003) (lf 12986944728738332016672) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1679437) (lf 893005) (lf 548894)) (node (lf 12684992683) (lf 120410953392339) (lf 3326211) (lf 1876035))) (node (node (lf 1237141) (lf 828762948696850582) (lf 120960977617050) (lf 3342675)) (node (lf 121508719730843) (lf 56630151012359) (lf 860261) (lf 9663922192)) (node (lf 100617059377319) (lf 15906480269) (lf 64329148424243) (lf 14630469667)) (node (lf 1360112928808026126) (lf 5973385237) (lf 3473695) (lf 14362124374)))) (node (node (node (node (lf 109962438312073) (lf 15704342629) (lf 109962438312073) (lf 109962438312073)) (lf 97318457409704) (lf 119311441748167) (lf 3162419)) (node (lf 30238650343447) (lf 32439015923739) (lf 123709890977949) (lf 3539297)) (node (lf 2214846493) (lf 15638012103) (lf 127008761233574) (lf 113259898847256)) (node (lf 12416524425) (lf 53331750412361) (lf 136905641074869) (lf 102266795671606))) (node (node (lf 25840603750411) (lf 133603213631667) (lf 119311441764505) (lf 3375425)) (node (lf 119309428007049) (lf 103916399599773) (lf 6376087583) (lf 3539307)) (node (lf 6509830161) (lf 58829979607051) (lf 130307900137643) (lf 119857237147676)) (node (lf 129204361732267) (lf 123709085556881) (lf 25502318684) (lf 123157785346106))) (node (node (lf 97316511015053) (lf 1499191) (lf 51133398278219) (lf 3195211)) (node (lf 10404224882845128286218) (lf 1679561) (lf 1013430876934635680) (lf 3416479)) (node (lf 1482925) (lf 6241787981) (lf 130307430383788) (lf 15033171998)) (node (lf 15906250925) (lf 14698586323) (lf 3514795) (lf 2031683))) (node (node (lf 1269911) (lf 3825655861) (lf 1810525) (lf 3473751)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 1908965) (lf 9664225296)) (node (lf 100067236446375) (lf 44535523106831) (lf 1666395641519685682) (lf 15704342563)) (node (lf 96218744414351) (lf 16443416787) (lf 3195173) (lf 16644751446))))) (node (node (node (node (node (lf 548875) (lf 128657491050586) (lf 548875) (lf 548875)) (lf 96218677297294) (lf 14832803989) (lf 3162407)) (node (lf 1728691) (lf 11511025036863824265240) (lf 6241869909) (lf 3359067)) (node (lf 8117414157133615890572) (lf 126458200129735) (lf 1612345848116297798) (lf 15369109520)) (node (lf 7046766631) (lf 12322848423038629232654) (lf 134156727894226) (lf 11677491246))) (node (node (node (lf 5033385995) (lf 2031845) (lf 5033385995) (lf 5033385995)) (lf 63225878470707) (lf 118211594469526) (lf 3408183)) (node (lf 47832447049751) (lf 103916399648939) (lf 1008927827197329612) (lf 3424615)) (node (lf 2214846481) (lf 15638143177) (lf 136904835915977) (lf 126454038577176)) (node (lf 32438747504683) (lf 6510223437) (lf 16712114393) (lf 123157516910646))) (node (node (lf 43433863536647) (lf 7852171315) (lf 119311441666201) (lf 3547567)) (node (lf 7969822190145161576584) (lf 3825606689) (lf 53332555800657) (lf 3506545)) (node (lf 123156108116120) (lf 129206509478091) (lf 129758144315562) (lf 128653330300956)) (node (lf 128655344107691) (lf 1728595) (lf 3162371) (lf 133053390143546))) (node (node (lf 114909770817679) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3440975)) (node (lf 120409073885339) (lf 1630279) (lf 106994141370980030466244642) (lf 3408255)) (node (lf 30239724216359) (lf 14832738507) (lf 202317388120144) (lf 16241279006)) (node (lf 26941189349415) (lf 16309248211) (lf 3244303) (lf 15369617486)))) (node (node (node (node (lf 4764852231) (lf 15369764960) (lf 4764852231) (lf 4764852231)) (lf 401455) (lf 48934106587159) (lf 3309867)) (node (lf 14295441557) (lf 136901614297257) (lf 53332555767837) (lf 3244381)) (node (lf 17044242358287) (lf 7047028807) (lf 128108608643271) (lf 16644177936)) (node (lf 11879653543) (lf 936862535504150670) (lf 2007157) (lf 123156980039726))) (node (node (node (lf 112161729937549) (lf 133056611369066) (lf 112161729937549) (lf 112161729937549)) (lf 102816619602099) (lf 53332287348761) (lf 3522871)) (node (lf 118209782161559) (lf 846779546229620890) (lf 1008927826794610844) (lf 3211625)) (node (lf 53328528777241) (lf 1663051) (lf 59930565173323) (lf 10469269532)) (node (lf 58827831894059) (lf 6510223377) (lf 16712016057) (lf 128655075131446))) (node (node (lf 113811198713999) (lf 12685058227) (lf 136903762026649) (lf 3260741)) (node (lf 32437673631771) (lf 175925618933792) (lf 12986944728738600517712) (lf 3342709)) (node (lf 352291) (lf 128656686547147) (lf 893035) (lf 11677319198)) (node (lf 3288702989) (lf 63228026216531) (lf 3260675) (lf 14630469699))) (node (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 120410684874907) (lf 3244369)) (node (lf 10478164982626875818004) (lf 56629748359175) (lf 133056612303075) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1990771) (lf 12482723875)) (node (lf 1360113478899417126) (lf 7852433491) (lf 3359007) (lf 16644685902)))) (node (node (node (node (lf 92919001391241) (lf 16644833376) (lf 92919001391241) (lf 92919001391241)) (lf 401425) (lf 12617996333166656897046) (lf 3457327)) (node (lf 117108525703317) (lf 1116994424628740264) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 10551960965571011592206) (lf 99135754527527676485877768) (lf 127558852821190) (lf 100065759117336)) (node (lf 12416589993) (lf 1712209) (lf 136905641320661) (lf 128654538260526))) (node (node (lf 25840603766799) (lf 133603213615283) (lf 12691792317210304249880) (lf 3473723)) (node (lf 119307280507017) (lf 846779546229620890) (lf 6510338079) (lf 3391851)) (node (lf 2214797329) (lf 58829979639883) (lf 1630362445917274154) (lf 10469531676)) (node (lf 90068884478223274941366282) (lf 123709085573321) (lf 7852630109) (lf 113262180548666))) (node (node (lf 1187857) (lf 12685058197) (lf 136903761928345) (lf 3342663)) (node (lf 50029859659787) (lf 811075) (lf 12986944727638820388896) (lf 3219847)) (node (lf 1417385) (lf 5436448843) (lf 892973) (lf 13825064990)) (node (lf 15906218155) (lf 133605092925651) (lf 3350935) (lf 15435874371))) (node (node (lf 1269909) (lf 101167352037526) (lf 120960977551514) (lf 3359063)) (node (lf 121508719763613) (lf 98531217785703672605851654) (lf 893029) (lf 95667175669776)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 63228563054643) (lf 15033172003)) (node (lf 97318524510375) (lf 7852499029) (lf 3490079) (lf 15369683030)))) (node (node (node (node (lf 1812062219) (lf 15705350250) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 119311441649815) (lf 3277107)) (node (lf 47830836387863) (lf 172627285393450) (lf 121510733455517) (lf 3162467)) (node (lf 53328528793629) (lf 13490512009) (lf 1908841) (lf 117657945423896)) (node (lf 15637881001) (lf 5436465225) (lf 1117027414004498612) (lf 12214362166))) (node (node (lf 43432789794827) (lf 16308953267) (lf 123709622509769) (lf 3408193)) (node (lf 6789122479188201341064) (lf 103916332548268) (lf 6376054863) (lf 3285391)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 129207851638955) (lf 123155772080156)) (node (lf 129205167038635) (lf 123709085524113) (lf 25502253148) (lf 12483076154))) (node (node (lf 114908697059469) (lf 31339772796967) (lf 51133398212635) (lf 3244363)) (node (lf 10404368998033204142090) (lf 1745097) (lf 1859683) (lf 3473789)) (node (lf 1876141) (lf 7315529805) (lf 7315726417) (lf 827422)) (node (lf 12684992653) (lf 16309199059) (lf 3547567) (lf 117661569302606))) (node (node (lf 1466519) (lf 3825655849) (lf 53332555817045) (lf 3490135)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 1941733) (lf 113259361976336)) (node (lf 126455515512999) (lf 43435743043599) (lf 1666395090623021106) (lf 16241279011)) (node (lf 792729753094504590) (lf 14295916693) (lf 3227941) (lf 123159932829786))))) (node (node (node (node (node (lf 1161964990027087878) (lf 133055537627226) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 1450033) (lf 9003002018649834406036) (lf 3309863)) (node (lf 945853788618670228) (lf 101717107974297) (lf 6241869901) (lf 3391835)) (node (lf 18144022454295) (lf 1646665) (lf 1612345848116297766) (lf 126453501706256)) (node (lf 3825606697) (lf 114912858300615) (lf 134156727894194) (lf 113261375242286))) (node (node (node (lf 5033517067) (lf 128658296356966) (lf 5033517067) (lf 5033517067)) (lf 11289668611578937106466) (lf 1777753) (lf 3424567)) (node (lf 47832446984199) (lf 103916399648923) (lf 1008927827197329564) (lf 3457383)) (node (lf 53328528793617) (lf 14564270217) (lf 136904835915945) (lf 128653061865496)) (node (lf 58827026571307) (lf 53331750395921) (lf 16712114361) (lf 12214640694))) (node (node (lf 43433863667727) (lf 3825639445) (lf 136903762043033) (lf 3178821)) (node (lf 7969822190145161560200) (lf 21475295280) (lf 53332555800609) (lf 3391859)) (node (lf 123156108116112) (lf 129207314784459) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 1417261) (lf 50033618231379) (lf 3187075) (lf 16644522042))) (node (node (lf 114908697043081) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3457359)) (node (lf 14698373275) (lf 47834058006599) (lf 133606435250403) (lf 3441023)) (node (lf 30239724199943) (lf 15906480331) (lf 202317388120112) (lf 2031646)) (node (lf 26941189349391) (lf 1744981) (lf 3244315) (lf 126457662455886)))) (node (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 48934106488855) (lf 3326251)) (node (lf 12147990677) (lf 136901614297241) (lf 6510321741) (lf 3342685)) (node (lf 10551960966121102983190) (lf 5973352521) (lf 128108608643239) (lf 85772107743256)) (node (lf 12416524455) (lf 114363102478478) (lf 7852679253) (lf 11677769774))) (node (node (node (lf 112161730035853) (lf 16644915306) (lf 112161730035853) (lf 112161730035853)) (lf 12282405043) (lf 53332287332377) (lf 3211577)) (node (lf 14429905047) (lf 103366643826858) (lf 6510338139) (lf 3309929)) (node (lf 2214830097) (lf 50033081294923) (lf 58830516477995) (lf 95667980976156)) (node (lf 58827026554891) (lf 101553310987325458780586000) (lf 16711884985) (lf 133053121708086))) (node (node (lf 11678122127) (lf 16443154611) (lf 136904298930377) (lf 3293509)) (node (lf 50029859676187) (lf 581699) (lf 12986944728738600517664) (lf 3252619)) (node (lf 417827) (lf 128657491853515) (lf 7315742765) (lf 12214255646)) (node (lf 7315267629) (lf 12470404365078758056002) (lf 3285391) (lf 15033172035))) (node (node (lf 7674638256168252850312) (lf 101167352135846) (lf 120960977617098) (lf 3162451)) (node (lf 10478164982626875817996) (lf 56630687948871) (lf 1876069) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 64329148555347) (lf 13825064995)) (node (lf 1360113478899417102) (lf 6241853525) (lf 3408159) (lf 119861129461846)))) (node (node (node (node (lf 110511187435657) (lf 15435874405) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526737) (lf 12617996333166656798742) (lf 3506479)) (node (lf 1237015) (lf 1116994424494424216) (lf 123709890978005) (lf 3490145)) (node (lf 1318945) (lf 14027399367) (lf 127558852821158) (lf 102264782405656)) (node (lf 11879653513) (lf 53331750412365) (lf 136905641320629) (lf 133052584837166))) (node (node (lf 43432789811215) (lf 16308936883) (lf 123709622509781) (lf 3522875)) (node (lf 119307280490633) (lf 102816283967642) (lf 6376087639) (lf 3441003)) (node (lf 53328528744465) (lf 50033081278475) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 208914994790492) (lf 117660227125306))) (node (node (lf 26940249612303) (lf 16443220149) (lf 9150562459341049888920) (lf 3424585)) (node (lf 50031738740763) (lf 630857) (lf 15101305049) (lf 3375485)) (node (lf 1482921) (lf 6241755211) (lf 130307900154029) (lf 14362001438)) (node (lf 12685025453) (lf 14430150867) (lf 3449251) (lf 15704342595))) (node (node (lf 1466517) (lf 100617260679318) (lf 990912328639266970) (lf 3408215)) (node (lf 121506572181645) (lf 98531217821732469624815622) (lf 958565) (lf 100065222246416)) (node (lf 127005875314855) (lf 1695823) (lf 1666395641519816786) (lf 1876003)) (node (lf 97318524510351) (lf 14564368595) (lf 3522847) (lf 128657222615126)))) (node (node (node (node (lf 2885804043) (lf 16241279077) (lf 2885804043) (lf 2885804043)) (lf 32439284441139) (lf 118761685926086) (lf 3309875)) (node (lf 47832447000599) (lf 172627285393434) (lf 121510733389981) (lf 3309923)) (node (lf 18144022437905) (lf 14564335817) (lf 7047274569) (lf 119856968712216)) (node (lf 15637749897) (lf 6510223439) (lf 1103514964915290292) (lf 113261912113206))) (node (node (lf 43433863536651) (lf 16308986035) (lf 136904298930391) (lf 3473729)) (node (lf 7969714099905612644488) (lf 103916332548252) (lf 6376054815) (lf 3375473)) (node (lf 123705863938201) (lf 99740291179273090748661770) (lf 129758144512202) (lf 10469810204)) (node (lf 129205167055019) (lf 1008921229322191048) (lf 3129438) (lf 15369453626))) (node (node (lf 88520417992841) (lf 31339772796951) (lf 50033349713947) (lf 3342667)) (node (lf 10404369013426366930954) (lf 1745101) (lf 63229100089443) (lf 3539325)) (node (lf 1876149) (lf 5436448781) (lf 7315726385) (lf 1875998)) (node (lf 15906349229) (lf 133605361377491) (lf 3383707) (lf 119860592590926))) (node (node (lf 1728663) (lf 3825655833) (lf 53332555817037) (lf 3539287)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 2007269) (lf 117657408552976)) (node (lf 126456052383911) (lf 12322848423588720623686) (lf 134706483716307) (lf 2031651)) (node (lf 96768768688294) (lf 14832836821) (lf 3260709) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bd2419c3df083d 0xdfa41ac215041a 0xb8a41bc39f0966 0xc5c1c74839863e) (w 0xd40f7483b8726 0x20fe37186a2907b 0x18ec2f6c6e30bd9 0x18ea421c10f1083)) (q (w 0x35c08748458dc6 0x212603d82b0908f 0x134425c3b3071d 0x190e2ee8642909b) (w 0x17d416685db0c81 0x214606b87ba909f 0xb8a429c4e70a29 0x1b8c3084855888a))) (q (q (w 0x4a425a84d290af 0x200c06b87c090b3 0x21762f6869290b7 0x176c42fc6eb0b7d) (w 0x44c431c5f510c3 0x177c37085be90cb 0x21a6371869290cf 0x1b82435c85d10b1)) (q (w 0x21be349886d8dc6 0x21ce26988718b7e 0x1bca318c6e30c61 0x1a443004875875a) (w 0xb6443bc1530c9e 0x1a9e2ec86a690f3 0x63c138487b8a16 0x21ae435810e90fb)))) (q (q (q (w 0x11ba308c8450c21 0x64c294487f8692 0x220e1ef846e9103 0xe44442c3631071) (w 0x222637186be910f 0x222e1d983b705c5 0x2236054823d04e1 0x223e1c9883b0609)) (q (w 0x812448c5dd0bed 0x5a40f64893837e 0x16fc2ee86ec912b 0x226625885be912f) (w 0x9da44dc09704e1 0x227e285889d82c6 0x442450c6e70b7d 0x221c1c948a381ae))) (q (q (w 0x14640ce826e910f 0x12d43ac48a582ee 0x12ec3ad48a7895e 0x7ba453c8a70ffa) (w 0x49438148a9835a 0xee41c848ab8252 0x186e369861a915b 0x22be0a982290bf2)) (q (w 0x108a458c2530b41 0x1a8a459c317063e 0xb22351c5651112 0x44a444c5df0c76) (w 0x18ea45ac1230136 0xfdc44248b78c62 0x22e6367864a910b 0x1a3624a82d90d1a))))) (q (q (q (q (w 0x1a5245dc1790a2d 0x1a5a45ec6d90db6 0x230632088bf8d32 0x1b0c33348c389a2) (w 0x231e14d8268918b 0x185c334c6990cd1 0x175e2eb86269193 0x18f2313c85d09a1)) (q (w 0x1a12465c6d90db6 0x1b6c31948cd8dc6 0x38407187b8919f 0x234e1da82e291a3) (w 0x234a46ac2ff0715 0x225c31648d38932 0x215621d8854912f 0x7c446bc5d90c29))) (q (q (w 0xec417148d98c7e 0x1d5425f87dc91b7 0x130425e875691bb 0x1b8c31148dd91ba) (w 0x237e32182ca8c47 0xa7a311c6230c75 0x176c31548e1843a 0x2396368867891c7)) (q (w 0x238c13445f18be2 0x1b0c37448e78bea 0x7c430ac5bf0c2a 0x18662ee861891d3) (w 0x1b62475c17904ed 0x176c2fa48ed8db6 0x18bc36a85fa8bb7 0xa3c13845f582a6)))) (q (q (q (w 0x8ac2e7861c8bf7 0x1fd40b045cf8bfe 0x187632382d88bff 0x17560a985d50c05) (w 0x91e16c824710ed 0x180e25f84b10eb5 0x13e443bc4ff0b0d 0x215e42b869291df)) (q (w 0x1082478c8c10595 0x6fc2a248f387c2 0x1896467862491eb 0x150226ac8bd09a9) (w 0x236416548f789ce 0x23e625884d091b3 0x1a4c330c6e30cc1 0x23f636d868691f7))) (q (q (w 0x139c2c546778cee 0x240617c839091ff 0x1462481c5750a15 0x5e4102490582f2) (w 0xb2c42286e0920f 0x12ec40448458b7e 0x13043f649098ece 0x12fc3fd490b8ece)) (q (w 0x213c089490d8ece 0x208c2fa8284921f 0x1fc425a87568beb 0x12d43b046038c06) (w 0x137c3b14911901e 0x204248ac7651227 0x12d4409891789be 0x12d44064919922a)))))) (q (q (q (q (q (w 0x33c3fe491b8ebe 0x13fc2c2491d8e7a 0x155c2a1491f89f2 0x10822a1c3450376) (w 0x248e21d892187ae 0x9c2375c6990dd5 0x1b02492c0a90472 0x12243fe49278bb2)) (q (w 0x77c2a249298e7a 0x1b8c359492b83a6 0x24be0d682a0925b 0x1b22498c3c508f1) (w 0xd8c1a746c98da2 0xa52499c3910726 0xd3249ac15502b6 0x24de239847906ca))) (q (q (w 0x14c449cc92d0dad 0x92c12882b09277 0xb2445b829e927b 0x24fe36985c4916f) (w 0x25060a980070bf2 0x1b1a4a1c1a7035e 0x58c28546c78db6 0x251e1938018928b)) (q (w 0x25260f786110595 0x17162e385c5000d 0x171e2ef86b30a65 0x189614e862504d1) (w 0x1ca2359c1d10389 0x6b43cc494b84fe 0x1534298494d8f8e 0x254611282a2929f)))) (q (q (q (w 0x16ea2eec5dd0c6d 0x5a428549538926 0x13ae27c84ea92ab 0xe4a4abc6310dad) (w 0x176431f49598692 0x12cc25a87548bb3 0x1f84260875a8c7f 0x229c1a4863f8c7e)) (q (w 0x17662ec86c092b7 0x1c824aec225116d 0x1d3a4afc711096a 0x15f24b0c7a5096a) (w 0xf8423c4963844a 0x188c132496581ce 0x12d43a646238592 0x39c23949678f1a))) (q (q (w 0x204425a876292d3 0x1ae636186b892d7 0x254429b896d8c6a 0x254640987bb035a) (w 0x25be0e981d70401 0xa7a4b8c18d0401 0x25b41504973844a 0x1ad24bac1ad0a6a)) (q (w 0x25b429946b58db6 0x137c29b496d8542 0x25e62ee829c92ef 0x1962337c6d30cdd) (w 0xcf432386598da6 0x125c469497b85b2 0x25f61a4847891a7 0x25fe18e831b0341))))) (q (q (q (q (w 0xc0a4c0c54d0b79 0x260e21284210632 0x261621e82f90845 0x11e24c3c253052d) (w 0x15342b4498987be 0x263636886a49317 0xe4a43ec87d02f9 0x1264171498f85fe)) (q (w 0x264e24c846e9323 0x10844cac3ff05c5 0x11ca459c36b1166 0x1ec239499786ca) (w 0x221644284229333 0x266e21b843d05c5 0xb8a227c44f05c5 0x125c4c8499d87f2))) (q (q (w 0x26861c3841e933f 0x14d249dc93b0b79 0x5ec28b49a38d72 0x236e1da88da934b) (w 0x9da4d3c8d703dd 0x1b5c2de49a990fa 0x191a2efc5df1357 0x191e16c8007127e)) (q (w 0x168249fc21f1281 0x6b44b649ad84ae 0x26be11d827692db 0x1e2a4d8c23b056d) (w 0x13a24d9c789096e 0x23c426744e989f2 0x129c16f84a8936b 0x12a61d684d2894f)))) (q (q (q (w 0x1082362c6990d89 0x100c2c249b787be 0x26ee1ec84731373 0x54a4dec3490715) (w 0x217426745cf8b9e 0x11bc064847b021e 0x11e24dfc3df1312 0x2740874997932e)) (q (w 0x8ec2c549c1897e 0x271628984ea9387 0x17ba4e3c22f04e1 0x21c426749c98db6) (w 0x273647e86e49397 0x12bc24085bf08c2 0xcbc19b8646939f 0xc8418b851893a3))) (q (q (w 0x2756273858493a7 0x177e23085df0d09 0x1a1a342c31d0035 0x22e433649c99392) (w 0x191a1d7c3af05b2 0x14840b6466d878e 0x16fa0b6c50b0a0a 0x275e36188b98dd2)) (q (w 0x2766228844b05c5 0x1192224c449089d 0x1a22227c335019e 0x95c157486190c2) (w 0x33408749db849e 0xb8c1e9834a93bb 0x278600d807093bf 0x8124f1c2ff0849))))))) (q (q (q (q (q (q (w 0x1b942df497192e2 0x3040cd801893cb 0x174c31c865e93cf 0x1a5a4f4c007067e) (w 0xd0c42546978d8a 0x27ae11d85868d8b 0x16e44f6c2490591 0x147c1d4856493df)) (q (w 0x27ce094874c93e3 0x9924fac5950a51 0x238c33e4897912e 0x27de4eb866691c7) (w 0x21924fcc863021d 0xe7c2b249fb806e 0x27fe091874c93fb 0x5f2500c4811395))) (q (q (w 0x1b6c4f24a03831a 0x16e436cc6d9140b 0x28260918712940f 0x19f2505c6d70b71) (w 0x105c375c5bf0dd6 0x218e4318846941b 0x272a507c695099d 0x1b642db4a118926)) (q (w 0x194632882d89427 0x280250ac0af0841 0x108250bc4af0252 0x10e42c48a1980fa) (w 0x1a8c2824a1b8b2a 0x286e50d87988d47 0x219250bca170e99 0xc43a680a50252)))) (q (q (q (w 0x1e3411e87810f12 0xe4c2ca85890b82 0x275c3604a1d860a 0x1e624ebc5650d83) (w 0x286e50d89b3143a 0x21b62df886d1355 0x287625c854b0902 0x120437088690999)) (q (w 0x17043c648698b7e 0x19f250eca1d143f 0x294506467d8d32 0x1e1c50e8798941b) (w 0x1bb250dc78b1436 0x28762df82a30bba 0x11bc20180810b11 0x281a50dca1b08f2))) (q (q (w 0x16142c6854b1366 0x2042394a218a72 0x10042018a191442 0x286c29c85850b16) (w 0x286e32182c88a73 0x272a316c6450c59 0xa3c2d949ff93fe 0x288e43884cc9443)) (q (w 0x5ea512c14309b5 0x27d4513c517047a 0x9a24fac4e702aa 0x27d42ad4a298c5a) (w 0x16142c5879105be 0x107a29cc53909ce 0x1b437a49f58606 0xc402b8117040e))))) (q (q (q (q (w 0x28ae182838a80af 0x152c24084af10d9 0x28be1cf8568945b 0x1e62518c23f0381) (w 0x2743a64a338b82 0x28b4519878c946b 0x28e60be826e946f 0xd9c51b846f0f15)) (q (w 0x1e4429c82e306e2 0x28de2a5886c8a73 0x1e3251dc9f309a1 0x15c1c14a3d945a) (w 0x1afc33284d30ad2 0x19e437186d10d26 0xe7c25884130cea 0x1cbc2498a3680af))) (q (q (w 0x15fc2a481c101ca 0x155c1b884750962 0x1e441ec82e306ce 0x28f43c583df0f12) (w 0x43a33ac78d0a72 0x17dc3a68679814a 0x16fc26386ed0c8a 0x3242588781146e)) (q (w 0xbbc02b837108ea 0xdcc1b38a2b0f0e 0xf7c3c4879306da 0xb8c2a583c50f1a) (w 0x14e451e878b07b2 0x109c33a8a210f22 0x1a8c28e842d0e26 0x193c348869f09ca)))) (q (q (q (w 0x15c215842905b2 0x15b42958785078a 0xe7c177878f0ed2 0xd4c1b98a2b0f0e) (w 0xb8c3c6836706da 0xf7c3c4879107b2 0x1e4c29c8a3d0f16 0x1e642e087990a96)) (q (w 0x17de1ee82e280af 0x152233ac07f04e1 0xb8c1b385570382 0x192e32582d88d47) (w 0x1e2a510ca2d143d 0x288629c8a2107ca 0x146a516c3010a29 0x18ca440c5151102))) (q (q (w 0x28161508633940a 0x161c2d082570561 0x14e43518083010a 0x288402b879109ce) (w 0x108202bc53907ba 0x8f405785890b4a 0xc4432874c8a73 0x1a8e1ca84cb071e)) (q (w 0x13440558a090e99 0x1b8437186930d46 0xd1425784810b7e 0x285c2138421012e) (w 0xe7c25788688d47 0x1a8c4fa84270f0e 0x1c4a351c79105c6 0x111c3c089bf0136)))))) (q (q (q (q (q (w 0x108429c811d084e 0x130c03d874d12ce 0xd1c237849f0e5e 0xb8c351878b132e) (w 0x134229cca1f0f22 0x1b8437186930252 0x1a4c47c46a38b7e 0x1b8437a86e30276)) (q (w 0x28ac2df83950766 0x1bd63c484b1068a 0x1394285816b13a1 0xb6432786910d3e) (w 0x133441b842b0852 0x1b0c34986a50cce 0x1b9c37486e30da2 0xe7c17784b10dc2))) (q (q (w 0x1bd43c388698b7e 0x14ac3c787690f0a 0x1e4c3c882e306a6 0x12043c484b10f02) (w 0x1a4c09988f8937f 0xe7c2df86e10dc6 0xdac3978a2b0f0e 0xd1c237847b093e)) (q (w 0xb8c25889bf0f16 0x15b450f87890f22 0xd1c4c948f98a72 0x5b4005850a9327) (w 0x1a4434f860709ca 0x10ac21482d90c9e 0x1a9433384cd0706 0x1b8c36886c30d26)))) (q (q (q (w 0x1e1437086e70dd2 0xbbc258878f0ed2 0x1e1c2df816d873e 0xd4c295856d0dea) (w 0x1e24258825b0f26 0x22643c446f58902 0xdac515878702da 0x1e2c1a3846f08f6)) (q (w 0xd4c295856d0dea 0x14e43c4879105c6 0x287c47c825b0f26 0x1e14434878082db) (w 0x119229cc78f0ed2 0x193c16c46f581ae 0x21a61a3846e8c9f 0x161244cc4bb0b7d))) (q (q (w 0x93c2d048f989ba 0x1e62127c5850b16 0x474267416d82da 0x282643884d0937f) (w 0x199c36185f30221 0x285e21c8a188be7 0x28ea344c6990d11 0x16fc37086e30d26)) (q (w 0x26cc51583950902 0x14e250fc78d08b2 0x1e1c1778837065e 0xa743c1823b143e) (w 0x14ac2b685450346 0x1e34240821d00ae 0x199c37686450c6e 0x1e242df86e90d86))))) (q (q (q (q (w 0x14e622c89b30f26 0x102c282855d1355 0x1b8c34989cb09a2 0x1b9c36886a50dc2) (w 0xcb423089f30b7e 0x1b9436d86870a72 0x26cc3c684810b7e 0x17043c9878908b2)) (q (w 0x16242c284dd142e 0x11ba29cc16d0b2a 0x28743c1455d87fe 0x11e40d180c90556) (w 0x20da31bc21d0a8a 0xd243c382ef13ee 0x16542c48637065a 0x1e3450b87890962))) (q (q (w 0x15c29c878b0b82 0x5b42ca85890f26 0x14e6052826482db 0xa7a203c095080d) (w 0x10dc4fa46378c66 0x5b60b687988c8b 0x1b82343c34b0a7d 0x1342352c5bf1112)) (q (w 0x1b6e240889910de 0x1b862df89cd08c5 0x20da371c2ef06fd 0xbfc20f46e585de) (w 0x16142ca87988dcf 0x28b2437c16d09ce 0x1e642d285a31432 0x16ea2d1c58b0b0a)))) (q (q (q (w 0xd142d1488992ae 0x14fc3c8886f05c6 0x5b602b816d09ce 0x108c33382e50705) (w 0x219437480970d86 0x9fc16645a38b7e 0x167e27f859e8ccf 0x22c22cec4ff0b39)) (q (w 0x13fc2d046c389fe 0x14a627d85288b43 0x15622adc4fd0ab5 0x100c4d6455989fa) (w 0x6d60a681b48dd3 0xd0217bc2cf05ed 0xb4419f434185a2 0xcf6168833c867f))) (q (q (w 0x148a0dbc14d036d 0x13dc2c9452389e6 0x8ae0a7822a8b27 0x89a114c14f0451) (w 0xb4c1e84227829e 0xf3e16983ce87a3 0x5c20d9c14d0365 0x52c0b741718296)) (q (w 0xbd616782f482df 0x1382271c15109c5 0x54427244e182a2 0x21be25a88b489cb) (w 0x211a44cc0ab1245 0x53c45748478976 0x17d63bf85f4915f 0x250a458c2d113d1)))))))) (q (q (q (q (q (q (q (w 0xb444e848b5829a 0x250e2578a009247 0x21aa336c2d30cd9 0x12d436d486b896a) (w 0x17462e880068db7 0x1a2e9c5d3000d 0x172c00345c98b92 0x1e2e680068b97)) (q (w 0x54a2e6c5f902a5 0x18040a945f98bfa 0x17f632482d882a7 0xc5216cc64d05b1) (w 0x1bb42df43158cae 0xc5636883148b7f 0x1a722f5c6990bd5 0x1b4c32946018da6))) (q (q (w 0x181636986048c93 0x196a304c6d30c11 0x1b542e4464d8daa 0x17f636a85fc8b93) (w 0x17e22e5c6cf0b95 0x1b3c32545f98d9e 0x1e35e80068c97 0x174216cc6bd05b1)) (q (w 0x1a4432745d18d22 0x183e31c860e8c9f 0x174a310c6390c41 0xb5427145d38c72) (w 0x138616a84e089c7 0x138a272c2d509c9 0x13c427044e389e2 0x139627884e489c3)))) (q (q (q (w 0x1ba2276c4f909d9 0x12fc33c463989fe 0x195e25f8a0c8ca7 0xe1232dc2e50715) (w 0x23142338419021a 0x228445c88fd11ca 0xcd4371467993ca 0x1a662a685648d23)) (q (w 0x161a34ec0d1053d 0x1fc4d446bd810a 0x1b460e982c28d9f 0xadc15881d30385) (w 0x16ea36ac0830da7 0x15a2371c8670dae 0x17642b446c18d82 0x187e2e8861e8dd3))) (q (q (w 0x28aa376c0cd053d 0xfe44dc49ad8686 0x161c1fd858a9367 0x17ce2f983849373) (w 0x22e24e6c34f0715 0x27463ca894f0d72 0x44c4f4c0a30ba5 0xbc417386469403)) (q (w 0x285e2ec82ca941b 0x23e2227c489089d 0x27dc1c048f9878a 0x1ba637482ca93ef) (w 0xf4021839d0cd9 0x288610382ca943f 0x162251bc5d30ce5 0x18ec1654a3d878a))))) (q (q (q (q (w 0x29060d48878947f 0xa82436c54d10d9 0x21842324a4392ae 0x1b062a686c0948b) (w 0x11ca523c0270679 0xf8c2124a49878a 0x153419a85de9497 0x1a742b984628bbf)) (q (w 0x7542ad4a4d8b76 0x14fc528c549149f 0x295604b842294a7 0x226a52bc09f0829) (w 0xb9c491489b843a 0x1aba52dc2f114b3 0x1ec21046af8c9e 0xf4c52fc47314bb))) (q (q (w 0x298e03d827094c3 0x21e62aa855310f1 0xbd234ec5dd0d39 0x11ba532c5d30caa) (w 0x10641bf83c5065a 0x228442f88e50cd2 0x294e1a48a5294cf 0x2932534c3c50841)) (q (w 0x1b3a526c48901a2 0xb9421246cf810a 0x288e1cf8a2294d7 0x22fc51dc39f1475) (w 0x4e41644a6d90be 0xb941e2841e94df 0x107a538c83708c2 0x29d62118a7380fe)))) (q (q (q (w 0x93a53bc2fd0a29 0x139c29f4a7989ce 0x29b62408a6c94f7 0x29f61ad835706fd) (w 0xdfc01080090ba5 0xf442094a7f8706 0xf4453f86729503 0xb9c541c413082e)) (q (w 0xc1c16c4a858736 0x2a041e2867102da 0x1e5c3c2878f0826 0xb8c1ec816c85b3) (w 0xf3c2bb46718f22 0x2a1e1f0846e9503 0xe0c1bf80210681 0x2a2e07184729513))) (q (q (w 0x124c397847b07be 0xd841ab8530951b 0x2a3e1ef8a5e86c3 0x19c2358c5d50d61) (w 0xbf420f4a91868e 0x16ec45e84ce9527 0x230646084ce917b 0x156a54aca371501)) (q (w 0x152402b81d505b6 0x145a54bc4e714f6 0x168218dc51b0636 0x124c4df4a9984ae) (w 0x26fe072872f0e9a 0x139c53d83650d0d 0x189e313810e9537 0x21a54ec63b0599)))))) (q (q (q (q (q (w 0x20c23a4a9f8112 0x12641a389931543 0x1ec04082709327 0x2a962a685b89547) (w 0x1b52553c2ef0825 0x214c3c946d5810a 0x2aae17e8a749553 0x11d2556c09714d1)) (q (w 0x8ec1374aaf865a 0x31403980c69563 0x127c24e82e29567 0x15241b88a4e956b) (w 0x182c0da4a4f8a7e 0x196430e45f98bf2 0xbbc1ab860b9512 0xfbc1cf86e50856))) (q (q (w 0x1abe3578522956f 0x624189848b091e 0x15942b484d109a6 0x22e442f8927117e) (w 0x2aee20d84709573 0x2af6221843905c5 0x42c2698ab709a1 0x14ac1778a670706)) (q (w 0x217c45f88b9118a 0xf8420f4a67873e 0x48c2694abf85ca 0x2b0622384270e26) (w 0x1384544840b0aed 0x16d430e86010cb2 0x216426884290856 0x1b2446288bf0aa6)))) (q (q (q (w 0x228445c885f1572 0x1452205c129073e 0xb8c17286018a4a 0x14fc1968347106e) (w 0x2b0c26e8a949587 0x10c268848b0b6a 0x231445f854b007a 0x217c55c85a30d92)) (q (w 0xe7c28088a11172 0x29de2928a768b47 0x1e3c3c88a610b45 0x1d343cb87690f0a) (w 0x1e243c687990f16 0x54c10882ca8b47 0xa0404c803d0ba2 0xb2408781110506))) (q (q (w 0x11d432188910192 0x21641a387130d36 0x168c2138abd088e 0xe7c094840b0f12) (w 0x1da43c2878f0f22 0x14ac3a6878d0f2e 0xa0e3cc85010f16 0x102e24584290999)) (q (w 0x168e28a83191459 0x28b622a844d05c5 0x1e2c3c2878f14cd 0xcb455f837e94c3) (w 0x148410885d494cf 0x27bc2b285690ca2 0x1da43c2878f13e2 0x152c533853e93df))))) (q (q (q (q (w 0x1344245848f13de 0x23144f288ed0252 0x217c45f88b9124e 0x2b041cf85bf0c86) (w 0x1e645308789073e 0x13ac3c5874d0f1a 0xa0c3c9885f117e 0xffc1b588388507)) (q (w 0xe7c23d86a29073 0xa0e3a682830f1a 0x2ae2530caa108dd 0x14043c2878f0252) (w 0x6260c486ae94cf 0x1abe2b285690626 0x1e541cf854d14cd 0x16441118578952b))) (q (q (w 0x1e3c30785d50366 0x163c2db4ab98ed2 0x148455c86510916 0x14cc2b285690392) (w 0x153419c833113e2 0x1e143c789d1073e 0x219c36b86bf09be 0x279435a88a10d92)) (q (w 0x1e5c54a87930f2a 0xa0e141874d0f1a 0x16de15780810565 0x197a54ac5610b79) (w 0x2a2401e80430ba6 0x6ca55cc2ef0706 0x15da55fc5cd0c12 0xa0a560c8a10d92)))) (q (q (q (w 0x147428a42839466 0x2b1611c82769587 0xa0e3c68a6d0505 0x3122cfc2570b3d) (w 0x15aa563c293002a 0x28cc1414a17942e 0x2b2619685468507 0x16c62d8850f04e9)) (q (w 0x2a9e37583cd154d 0xc642d1841b02d9 0xaba565c85309ce 0x2a5a566c23b037a) (w 0x162a548c5251522 0x23345384a9787ca 0xd9c2374a718cc2 0xdac1714acf86e2))) (q (q (w 0x2b4e11d82b095a3 0x109c3c684811445 0x1c4c54689fe95ab 0x109c3c68799088e) (w 0x27fe1418ad50f16 0x1a9c28284dd0a7d 0x1e4c17784130cf6 0x19c41e2834714f6)) (q (w 0x15e3c5816d00ae 0x1afc338c39f0d31 0xc9402b879510ce 0x2b54213878d0a3a) (w 0x15e4ff87890506 0x19a433e848b1505 0xe7c177885f1446 0x115451a87128cf7))))))) (q (q (q (q (q (q (w 0x104c20b83c502da 0x8d42c4416d884e 0x1bac0b647138b2e 0xddc565879305de) (w 0x27fc3c482830f32 0x2a140c4405780ae 0x288c2058569091e 0xe7c2a686710cf6)) (q (w 0x19a443386bf0d26 0x1e540b6c85f0cfa 0x2b544ff878900ae 0x15b43b487850f1e) (w 0x15e213878d0506 0x1e320c4ca6d0f19 0x1bae43386931476 0x27fe17282ef1551))) (q (q (w 0x2a443c98ab70cf5 0x1e143c786710f2a 0x1afc3c6856d0ed2 0x1e2442f866910ce) (w 0x1e64375847b151e 0x15c14181890f16 0x10ac325467b8a3a 0x27fc54482d90cba)) (q (w 0x15b43c2878f0a56 0x1abc26389ee85b3 0xb643ca854d02da 0x1da43c2878f073e) (w 0x1b5c35f863b0ada 0x217c33e866910ce 0x1e243c6848f0916 0x1e2c375847b151e)))) (q (q (q (w 0x19ec02b82830312 0x5b635e858480af 0x29da0c4c23b1471 0x170402b428389ce) (w 0x293c53040578f32 0x192e17f851485b3 0x28aa33dc02712f5 0x21fa357c38b0632)) (q (w 0xd0c53046eb87ee 0x25ee0ea81c08f33 0xcfe30e8659067d 0xb2a4f7c42d14ad) (w 0x1a4c26889ab0ac2 0x27cc2df88670c86 0x9e42d949ab8f1a 0x280251ac58d13ff))) (q (q (w 0xb62065c1110196 0x2ad423a4a398692 0x104c00782f49477 0x1fc2114a57882a) (w 0x1baa536c6e705fe 0xbec1c546eb87fe 0xd24550887e950b 0xf4c05789e2951b)) (q (w 0xc941a182e302f6 0x64c3c88a6d11aa 0x23604680868f23 0x1752548c38708dd) (w 0x44a550c2110426 0x90c4574aa9814a 0x2b2e196838e956f 0x1b2e32786cb0b25))))) (q (q (q (q (w 0x265256ac00d05e9 0xf8c50a4ad786ca 0x2b662ca8584942b 0x2b6e1f280e708f1) (w 0xe2a425c3451095 0x16342c44add868a 0x2b8611f82b695bf 0x14da4cec3651339)) (q (w 0x134a571c4dd0346 0x1e441ca85650d2e 0xbfc325851b0a3a 0x14cc4f8867a8f23) (w 0x22e44e886b5124e 0x1e143c784df13ca 0x19ee3ca854d00ae 0x239420b8ad510c9))) (q (q (w 0x8408849d19142 0x2b560d880d30a6a 0x187432489e913a1 0x122c26283a90ca2) (w 0xe2423849d1891e 0xd2454349e9884a 0x12043c5847b150f 0x15c3c3878d1356)) (q (w 0x15343c8879295cb 0x2b943ca84ed0cf6 0x123c24580570f0e 0x1e344d584810f16) (w 0x29b43c947918f2e 0x1e442138a870cf6 0x1e2c247848b08f6 0x1e1c3c689ab0902)))) (q (q (q (w 0x29223c8c79700ae 0xbd43c18413137e 0x18740008ad50c92 0x1e3c26983a913a2) (w 0x122c23d87690f0a 0x26ac240878b091e 0x1a4c2a680570f1a 0x217c33e85db10ce)) (q (w 0x299a000c9e50d6a 0x15343c98001098a 0x1e2454687950cf6 0x11ec02b87870f22) (w 0x12043c5848f0916 0x63cb878d1356 0x188a02bc3db08e5 0x43a642f5844a))) (q (q (w 0x188e1f28a8a8003 0x124c3c5872f0002 0x26ac23d878d0902 0x20c03d89e28003) (w 0x145419288808cf7 0x180617d86008e5f 0xb8a3b4c18d02f5 0xf3420a478386da)) (q (w 0x1e2e1e684128f0f 0x63c689f30001 0x10623c6c23f0561 0x23c7c4610cee) (w 0xbe420f40019466 0x1e4e19686e48f23 0x1e5619281990a51 0x156a4d5c4e71101)))))) (q (q (q (q (q (w 0x91a4dfc5a102b6 0x61c0e6835f07e6 0x1d3a076c0ef01da 0x110421140ef8252) (w 0x91e24989b4839b 0xf84212838908f1 0xfce0df82b686bf 0x230e24088c30595)) (q (w 0x174a4dac4e70a91 0x9242dd49d181a6 0x82c2e649f38592 0x3542e8420b8412) (w 0x128c25082e29493 0x2a1e14082c894cf 0xada56ac3451099 0x1da2572c2b3049a))) (q (q (w 0x137456141f983f2 0x10041fb85848ed3 0x2b9e0df82b29587 0x812574c4e71585) (w 0x22c2575c97102fe 0x15b44e24aed8042 0x26461ff899095df 0x1ace10186b30409)) (q (w 0x104a578c1750a2d 0xd2a33bc4670cee 0x1524579c54106ce 0x2bde47d838095eb) (w 0x1a1257cc0e101fd 0x1a16035806d032e 0x412047c08f15f1 0x294257cc10100ea)))) (q (q (q (w 0xb8a528ca7b09ce 0x139c57485a3064a 0x2bee11f8a9695d3 0x2bf611a85970b0d) (w 0x7fa47cc8f9129d 0x7740164aff82ea 0x442016c0fd01fe 0xb8a580c0cf0976)) (q (w 0xdc42a24b0385f6 0x21fc4ad82e30346 0x18c427484010542 0x204c31d858b0b12) (w 0x32448d895d0592 0xbe4210867b0102 0x18fc1f0807b084a 0x1cf43ad811b0c06))) (q (q (w 0x229c07387bb01c6 0x2054223872092bb 0x10844ae8b0584fe 0x180c45383e100f6) (w 0x68c521495d92c2 0x1d9a583c5450b76 0x19ec3014b09957a 0x22cc5484b0b8c7e)) (q (w 0x1ec23c4a91884a 0xb8c1e98a91161b 0x246c301863f114e 0x107c41c8998961f) (w 0x18fc5488b0f070e 0x180c48d82e307a6 0x18fc1d983b7114e 0x2a4603d84709333))))) (q (q (q (q (w 0x180c2108b0d114d 0x246c45382e30aba 0x2c3e23788a68abb 0x1d442c5891912d9) (w 0x32445380e70102 0x255c4c0496d8a56 0x13a44b64957925e 0x25b6488852b0a9a)) (q (w 0x1624150858d1111 0x68c07380810ea2 0x25ac527854509d6 0xdc423c80c912da) (w 0x21344b38b0f08f6 0x266446a88a70aba 0x10922aec6030c7e 0x180c2ae82f9161a))) (q (q (w 0x254a2aec8a70c7e 0xa842c686310dae 0x151427581a30b12 0x229c1f0855c9113) (w 0xffc239455d8c06 0x180a4b6c2e312a7 0x2c242104999815e 0x2c4e1f08b1180f6)) (q (w 0x2464239847b1275 0xb8c1f08b131376 0xbfc17c891109d2 0xd0c19686031236) (w 0x25ac2a6863f114e 0x107a589c55d12b6 0x246c1f08b159612 0x18fc45383430c06)))) (q (q (q (w 0x180a2aecb130aba 0x229a589c91b162a 0xe2c548c8391522 0x10945898343162b) (w 0x18fc301891b083e 0x13544c04b13914e 0x20fc4a244d5875a 0x25aa41fc6d704ee)) (q (w 0x1cac098847b09aa 0x18fc58982f9156a 0x1d6c48d88a70c06 0x109c587855d0de6) (w 0x135658684208263 0x4c630188a70262 0x26cc48c854d1275 0x1404274896b08f6))) (q (q (w 0xbe41a182e3065a 0x2c4c45381311236 0x11ca2aec63f0c06 0x246c1a1855d1622) (w 0x18fc30188a70262 0x15762c685b28263 0x229c30183e10261 0x229c1f086028263)) (q (w 0x26f441c841e9277 0x222429f494590fe 0x1d441ff82e3159e 0x1ec07380810842) (w 0x251417c8ab50e56 0x24ec43f84790192 0x180c48d813112b6 0x14043ad88a70c7e))))))))) (q (q (q (q (q (q (q (q (w 0x246c5848a748263 0x180c098876105fe 0x222631f88a70686 0x29d441c83e108e1) (w 0xbfc46a88a71236 0x2224585863f0c06 0x1622098c1310ec2 0x10e440a447180fa)) (q (w 0x180c09884b50dce 0x2af440a48898c7e 0x2624584c3431277 0x4c425a86e70cf6) (w 0x18fc301891b114e 0xd0c54888d49617 0x13b428a832505c6 0x1b9c4a288891616))) (q (q (w 0x180c48d82ff13c6 0x1092192c8a70c7e 0x18fc301841f162a 0x229c31f8b091236) (w 0x107c09884b51236 0x163458348898c06 0x1eec2c5858909d2 0x32423d80e70102)) (q (w 0xd0c4cb8acf08de 0x18fc1928131096a 0x29744c44945914e 0xb8c453895b0dd6) (w 0x18fc44482f9128a 0x26e252ec91b0c06 0x13a4548cac31432 0x246c4a282e314ba)))) (q (q (q (w 0x18fc44482f9064a 0x254c21049458c06 0x259a4a9c07d0102 0x1eec066895115d6) (w 0x12d4488891912d6 0x254615b89610262 0x5a44b38a210405 0x190c4c6850b02c6)) (q (w 0x68c29b86bb0d6e 0x2584196838912a2 0x1ec4cc811908f2 0xffc24e84210e7a) (w 0x25ac09884b505ca 0xc9448889451232 0x22244a9889912be 0x1ade30188a70c7e))) (q (q (w 0x11cc03d893b0841 0x12d4453891b0d6e 0x1ade30182df0262 0x1adc4ad86eb09a9) (w 0x135631f8603114e 0x1ade1a18a4f10fd 0x2044ae883f1301 0x11e4237847b00f6)) (q (w 0x1adc48c896b05ca 0xbe426a82e30686 0x12d448d86031112 0x18fc45384eb0262) (w 0x4c61928911128a 0x4c2192c6b9129d 0x4c630188a707c2 0x75c26ac24d0585))))) (q (q (q (q (w 0x11d41fc8ad08c07 0xe4231fc31708f2 0xf844c146b7910a 0x20fe1ef858a8d77) (w 0x10844cb831912d9 0x265c4b64885884a 0x229e0bc82749113 0x244620085a50b41)) (q (w 0x145428d819302f5 0x246e58287a49233 0x24ee2a4897b0a7d 0x142a4a2c2ff0a35) (w 0x18fc1c7495185ca 0xbf4171463f8726 0xcb42a5854492a7 0x257630485cc92b7))) (q (q (w 0x7b22bdc6c70af5 0x894131495f8c32 0x13ec325881892c3 0x834333496789f2) (w 0x263c35b89e28ccf 0x18440f646b785fe 0x25ae17f85188c23 0x156a0f2c1e50539)) (q (w 0xbf4444496d83be 0x2b2a444c4250842 0x5a4407497b872a 0x297603f85889333) (w 0xc12561c21f0539 0x137c2bc4acf8632 0x15041b3854895a3 0xe402386f2960b)))) (q (q (q (w 0x2c1e17783828073 0x1e92584c61503e5 0x2bdc26949999332 0x29420a4af7873e) (w 0x2c3e04d890e9617 0xaca588c39f0701 0x25b6582854112da 0x18324bcc9790b7d)) (q (w 0x582589c1b30ba2 0x26e43614b158ebe 0x21423c4b178b0e 0x2c6e18d83009633) (w 0xaba58ec4e70a35 0x20c2c44b1f84a2 0x6540c781fe9643 0x6e44b782b29647))) (q (q (w 0x2c7e1258b1e964b 0x260a593c33506fd 0x124c39d4b2987c6 0x137c3d54b2b8902) (w 0x2bd60df8af4965b 0x28f2597c1bf0a91 0xb742554a3d8b1a 0x2cac4944b3185b6)) (q (w 0x2c86590878c9253 0xb8a599c54d0ec5 0x219a59ac3bb077a 0xe7c2684b378262) (w 0x5540e28b229673 0x2cee00b80be838b 0x27de25c833513ed 0x2cf64f286b50a65)))))) (q (q (q (q (q (w 0x1d6259fc6190cfd 0xcd42324b41866a 0x2d1607284729687 0x275a5a3c30314e9) (w 0x12043ac49d78a9a 0x2c540ba893a9693 0x16142c58597047e 0x45c4a44b4b89ce)) (q (w 0x13c3a68071041a 0x6340ba81910062 0x145c1b68373071e 0x2c541a2852714f6) (w 0x1d7c2ca859705c6 0xbec27386bd09ce 0xd142fb436d8346 0x1d7c1b681d514f6))) (q (q (w 0x2c142fb436d85f6 0xbec273875f06da 0x17de293851686db 0x155c35ecb4b162a) (w 0x165c171834514f6 0x1d7c1b685850b2a 0x26921b6c2fb09ce 0x5540dd874d8a52)) (q (w 0xdb61b687669293 0x7c25a5c3e50695 0x2d2c52848c99192 0xf8c180836d05b6) (w 0x75435e4b4b86da 0x1af63b384e714f6 0x149c28b81751461 0x28c63b384e7162a)))) (q (q (q (w 0x20dc395869d0cd5 0x20403b875b0206 0x8743aa82e50b82 0x28c40e981bd0ea2) (w 0xd1c1b283690eb2 0xb8c58286bd065a 0x165c2ca836d0ebe 0x40e273858b0ece)) (q (w 0x1504433854b1415 0x139c0aa8a270376 0x28c42ad85408d3b 0x149417e88dd0d3a) (w 0x2d2c2c5810305b6 0xdb4273858d0b2e 0x40e273816d0ece 0x139c3b3859702d9))) (q (q (w 0x16a4138891886db 0x6ec1fd85810b42 0x214c0c9836d162a 0x139c081851b00fe) (w 0xfee27380850b0e 0x162a2c0c23d1231 0x2c540dd858107f6 0x139c28d819306da)) (q (w 0x26aa1b6c10310a6 0xb8a1fdc2dd0b2a 0x16141fd824f0a4a 0x40c429875f010a) (w 0xfee273836d160a 0x26e41718525137d 0x150458283fb0b0e 0x139c081885306da))))) (q (q (q (q (w 0xd241c741038ebe 0xee4026838e86db 0xafc0ad82c087f7 0x137c43d88b8857f) (w 0x16061e6878e8583 0x14a22c2c0d11489 0x20c21045a98642 0x204421687268d3b)) (q (w 0x1e3e274858a8d7b 0x9d443dc07d04dd 0x26ae191801891bb 0x80a505c1030ec9) (w 0x20ea513c1990326 0xac2518c2db069e 0x11cc4944a458466 0xc0b84b4b88f6))) (q (q (w 0x1aac35686050bfa 0xe27981850a46 0x22ac379813b0eb5 0x5c61cf879e8277) (w 0x1e7a0c2c093018d 0x10f44c84605808e 0x1aae201859e887b 0x23a356c4bb0de9)) (q (w 0x12fc585408f8572 0x1e1e25b87868deb 0x113a348c4b90d21 0x12c4205444f8972) (w 0x228e25d88a28817 0x217a455c4bf1551 0x247c1274991896a 0x1b2e27b86ca849f)))) (q (q (q (w 0x2a9a19fc2d1067d 0x5345894aa78972 0x91e09982469553 0x21e24d6c2db1359) (w 0x12bc461487989ea 0x19de25b86769187 0x19e2500c4bf1401 0x130455c46798982)) (q (w 0x12c625889ee9573 0x2c423c5c4b70f15 0x12cc59c49ef8966 0x2c4611f8b209617) (w 0x288a57bc4b315ed 0x12e42ef4a238966 0x12de25b85808bbf 0x16062e585e50095))) (q (q (w 0x161a589c46b069d 0x1a72590c9b90b42 0xd241fd4b3980f6 0x2d3e23d8472969b) (w 0x141a5a8c30110a5 0xd8c1a54b5389be 0x1a54476898096ab 0x2d66041858a96af)) (q (w 0x14a25adca310609 0x15025aec5170636 0x1ac42914b5f8382 0x1c0c1d187e08a47) (w 0x1504582855a8d63 0x2d8e412816096c3 0x1fc258dcb1b0a35 0x2d9640987fd0f0e))))))) (q (q (q (q (q (q (w 0x16da5b3c3350a6d 0x2b41384b69837e 0x2db611d8b1696d7 0x2ac4590817709d1) (w 0xf342bb4b6f8476 0x2dce251899a96e3 0x5825bac4f902c1 0x1224404422d845a)) (q (w 0x2c641584b778e92 0x23d43d64b1981ce 0x2c2a5bcc54b0a9a 0x39423a4b5796ae) (w 0x2df60bb84ea96f7 0xadc11682bb0565 0xab607082ac845b 0x26525bfcaa10ca1))) (q (q (w 0x2e0621084250632 0x15025c1c07b056d 0x9c25c2cb6103b6 0x5e41374b87815e) (w 0x2d3e1e28b4e9713 0x28f62318a3d0b75 0x217c43386890dae 0x2e3617787549717)) (q (w 0x1d8a541c2ef1505 0x992081c7650206 0x2c8c5ba4b8f844a 0xa345ba4b91963e) (w 0x11a41c54b938512 0x20740b04469883e 0x2e5e0dc85b6972b 0x1e7a5ccc7e502c1)))) (q (q (q (w 0x9ba5cdc7e702d2 0x33439d4b9d845e 0x1f8419a87fc973f 0x2e7e06b8b9e9743) (w 0x1c76052809b0e39 0x1c5c3a8809d0f6d 0x1c5404e87a09747 0x48c381471d8e3a)) (q (w 0x20340b047a1823e 0x215e42b81ee974b 0x14d240cc81902c1 0x257c2df4ba7865a) (w 0x1ec40b4882a92bf 0x22161ef88849753 0xe12260c4c10be5 0x99a2f9c2ef008e))) (q (q (w 0x2944734bab814a 0xadc29e89c291cf 0x2eb60738adb07ca 0x27ae5b685a713d5) (w 0xb225b6c20d0595 0x6d25d7c27f0242 0x2ec614e829f0046 0x2ece11e8a5d04e1)) (q (w 0x156a52ec07d14b9 0x9240a9437386e6 0x1f825dac4f70306 0x19f45b24bb7808e) (w 0x164c31086cc9773 0x62114c2450452 0x209a031c32300c6 0x7c445487ad02d2))))) (q (q (q (q (w 0x2eee0ca821a8c43 0x1b403581970435 0x2ef611d8588832f 0x1fda50cc0851431) (w 0x13742a5852d0a7e 0x26b4529452d865a 0x26b61ca839f0fba 0x193a5dfc1290ead)) (q (w 0x2efc1654bc18916 0x1fc409885bf0c86 0x2d840ef85b69787 0x270a5e2c1bf0a82) (w 0x2a843664bc780fe 0x170409885be9793 0x6da5e5c6430ff6 0x17045e14bcd803e))) (q (q (w 0x2a545044bc38ff6 0x21e25e7c8670dae 0x68c18589790446 0x152c2968541106e) (w 0x1fc426e87710f96 0x170409888b9118a 0x140c305452d8ff6 0x1f74296856513e2)) (q (w 0x1fcc3e587f91472 0x4c445c88c5124e 0x1fc43fb87ef135a 0x137428087fb0b82) (w 0x2a841218bb08a07 0x15b427286a10c1e 0x1fbc4d688730a06 0x2f3c240848f0916)))) (q (q (q (w 0x1dc43f985bf0bba 0x84c10881310a02 0x2f2c1648bc50f6e 0x1e242e087f1177e) (w 0x1fdc3fd8bc3041a 0x13244c0450389ba 0x262c36b863b0596 0x12044c0452d8d7e)) (q (w 0x4c4433852c935b 0x1b2a296c5c10fe2 0xb24247848b0492 0x2f462a689810b72) (w 0x2f4e247848b0ca1 0x1afc36b89f117a1 0x2f462a688670c76 0x2f261248bc90b25))) (q (q (w 0x140c26f8bbf17a1 0x17043f881310f96 0x68c5b045038ff6 0x21ee43d88a697a3) (w 0x2f340f84bd582f2 0x123c5e04bcd83da 0x2f1410687889783 0x90c3198bb097af)) (q (w 0x8445508bbf0592 0x170409887f1041a 0x18ce30787710fe6 0x1a845e18bcb0ff6) (w 0x1eda281c50309c2 0x1fdc26e850317ae 0x170459b45039786 0x140c29687fa966f)))))) (q (q (q (q (q (w 0x275c18988728a5b 0x9245508bd30752 0x2efc4c085b90592 0x2cdc09887f10dae) (w 0x1dc43f987cb0b82 0x14b43fd87718a9a 0xb2a281cbcb0a06 0x17043f88bbf0ee2)) (q (w 0x1dc60708a448a5b 0x291628b8a2716b9 0x145c5ae819d11b9 0x2d740ce887a9797) (w 0x2b0a43dc8bb02f2 0x18ec2964bd78346 0xf64171452d966e 0x1bfc026836c966f))) (q (q (w 0xe541cf83ad0fba 0x2f6e13c82c697b3 0x1fe25eec3e512d1 0x2a0456a887f166e) (w 0x159454485b50fba 0xc1c43983130616 0x194432f867317b2 0x123c24586330fde)) (q (w 0x190c363847b0902 0x27945e78927118a 0x1fcc3e588b90b7e 0x85437f85030fea) (w 0x17043f88bbf0262 0x1fdc5e1820d0f12 0x25a423d8bce8a07 0x1fbc07382b7010a)))) (q (q (q (w 0x1f743ab839f0db6 0x1edc0df8201009a 0x4c43f88bbf0a06 0x8343c482070b82) (w 0x1fdc5e182150dfe 0x140e3fd852d0ff6 0x1342296c6b90a65 0x195417b46338902)) (q (w 0x34c2e246ff8ba6 0x17de0ba85f68f13 0x153459e47dd89ce 0x12d409486a48fe3) (w 0x2a0618585048feb 0x28f647688fd1479 0x1e6259bc0310405 0x58c0fe4b3d8932))) (q (q (w 0x68c0b1862483fb 0x18ca312c2010406 0x2842e24633875a 0x34c02185c4977f) (w 0x35c24086269787 0xe945bf4bcf896a 0x2f660b181fe96ff 0x21125efc2250c6d)) (q (w 0x1e242e64be1841a 0x2f96272850697c7 0x17425f3c1ad12f1 0x7b25f4c0410076) (w 0x1c743ab4beb834a 0x120406b8a3c97db 0x2fc658b827097df 0x2fba5f9c4e71635))))) (q (q (q (q (w 0x10ca5f7c0d711c2 0xa725fac5fd0d02 0xe6c1bf4bf7956e 0x197c328834105d2) (w 0x2fee04b884697f3 0x2a845fec2231761 0x137c2be4bff8c1e 0x300e00b80c29803)) (q (w 0xe32139c16304e5 0x1ad429b4c05865a 0x1412603c4df13ca 0x5cc46e4c0985d2) (w 0x303619180be9817 0x8aa607c9430f45 0x1204404422b8c3e 0xac436882b68c3f))) (q (q (w 0x172c2f380de8da3 0xb3c169841881bf 0x7a410180009823 0x304e103803102c6) (w 0x16ea115c14f0455 0x155c2a24c158902 0x305e17789548aaf 0x37a60cc27b0b99)) (q (w 0xada60dc03d0086 0x13560df82b309aa 0x1bf22abc1bd0aad 0x203a60ec3ad073e) (w 0x149c28c4c1f91fe 0x1b8e24086e29843 0x6e4611c2170401 0x1816302874e984b)))) (q (q (q (w 0x37a613c94b0f61 0x27c3884c298ee6 0x44a04fc4090e3a 0x5cc1014c2b808e) (w 0x10342314c2d8432 0x5a44744c2f8d12 0x30c6172878a91d3 0x272c42f8c2f13f1)) (q (w 0x208648f8820985f 0x30ce0b482ef0581 0x28ba61ac39f10e5 0x1a5c5854a2f841a) (w 0x12043804c37945e 0x124424686509873 0x124606b8c2e891b 0x23260b488c9160d))) (q (q (w 0x2372617c21d0c6d 0x79c4514c3b82ee 0x217c4228a050bb6 0x2df446e4c3d81ae) (w 0x58c13c827496fb 0x1fbc05287a2987f 0x31062ed8b008fdf 0x282447e835508c9)) (q (w 0x1e6a621c47f13ca 0xac07e4c4581ae 0x25364a6882e988f 0x1b2a624c0930181) (w 0x179c06d4c4b8622 0xf344e740db8b96 0x3136177850a8bcf 0x313e15d82b91629)))))))) (q (q (q (q (q (q (q (w 0x302628c54d0fd1 0x2c52629c44d012a 0x15f262ac2910526 0x5f262bc225079a) (w 0x1204402417d8322 0xaf40ee80fc98b3 0x8940f2896083bb 0x11de1e2847683cb)) (q (w 0x119a62dc3c90c8d 0x58262ec0d50676 0x3344974c5f83a2 0x1ed40238750925f) (w 0x318e27e8b5e98c3 0x319609481390e21 0x476091811d0e1d 0x474388812d0e55))) (q (q (w 0x202406b87c6823b 0x319e4008160825b 0x1cda634c2e50a31 0xe7c3f64c6b8926) (w 0x4dc3884c6d89a2 0x48c3774137824e 0x16f209bc1370de6 0xd2449d4c6f98a2)) (q (w 0x31ce289842498e3 0x220257bc04715ed 0xbfc4b3872f1556 0x13ec28a48818a02) (w 0x31de17f842298eb 0x31e639980cf0f71 0x3024e3c0a9138d 0x31ee0568b6b00ee)))) (q (q (q (w 0x284a63ec3ad1315 0xeb43784c7f8a9a 0x1af635e87f69903 0x1ede38b842d0f6d) (w 0x320e387842d0e71 0x1a403683230035 0x20c452688088647 0x2c4a526c7c70e92)) (q (w 0x7841b94b1386ca 0xdce0a58bb483c3 0x27a5dac2b90ee1 0x12f4583409f84b6) (w 0x2c9e25c8b26960f 0x212225dc4bb18b9 0x12f42f9484980fa 0x2eb611f8bac8be7))) (q (q (w 0x148a319c4af0c65 0x53455f452389e6 0x30a63e68c28957f 0x24fa25ac4b50c4d) (w 0x12f46194627829e 0x2dbe0ab8b6e927f 0x2fba065c4bf0195 0x12e45a144bf895e)) (q (w 0x12be25786e28973 0x2a0a259c4b317f1 0x7540b044bd897a 0x2a0e1d687008dc7) (w 0x20425a1c1d10385 0x2e343b04bef8a9a 0x2fe660887ca971b 0x2d82068c0d112ad))))) (q (q (q (q (w 0x46439e495783be 0x29561728a548233 0x1cac3ac848901a1 0xb8a068c7510ec6) (w 0x24bc4164a939526 0x1aca497c7470f8a 0x8e45c34c1182c6 0x49e09384a89867)) (q (w 0x2e1a62ec1b902c1 0x2bc4794c85847a 0x7b610681ec990f 0x26ba644c1390e2d) (w 0x162243ec23b10fa 0x1f5c43c4c8b8806 0x21413b4c8d8ef6 0x130e26185c2991f))) (q (q (w 0xb2a648c2390561 0x4f405e46118c22 0x2bc5624c938112 0x325e09e80fa992b) (w 0x326609981290e55 0x1d8264dc1290ea9 0x251c05e4c9d8252 0x38464c49478182)) (q (w 0x328600b806a993f 0x223a54bc23d152d 0x4a43b34ca38692 0x53c0a8857c994b) (w 0x30061e68c00994f 0x32a63aa85df0ec5 0x22a2655c28704e1 0x21433a4cad808e)))) (q (q (q (w 0xc6418e80c28ceb 0x2045ac4caf860a 0x32c623d846e96b3 0x32ce3b184b90ea9) (w 0x1d7a65ac9b30949 0x233c25f4cb78252 0x32e60578884897f 0x229265dc3490c7d)) (q (w 0x48438d4cbd8476 0x8140ca8c5c997f 0x17044864cc18406 0x106e20d838a9987) (w 0x29824d0c9a108dd 0x2bc35d436786ce 0x331610681f08d77 0x292a397cc750e5d))) (q (q (w 0xf844b44a4b815e 0x31d610688de92d3 0x159a663c34714c1 0x17044854cc9841a) (w 0xd0c4cd490b8262 0x11ba665c131104a 0x4c42e08ccb0836 0xf8452f441b9216)) (q (w 0x106e0988cc30836 0x297e21f88251335 0x209446d4cc38262 0x330c2e089a107a6) (w 0x4c4485841b0762 0x106e09885c1121a 0x24224cdc3451335 0x106e09885c10836)))))) (q (q (q (q (q (w 0x2fb24d0c0ab0841 0x2094171409f813e 0x170426b846905f2 0x242c09884970932) (w 0x136420d44698836 0x16f220dc4690262 0x106c486446988f6 0x106e48481310b82)) (q (w 0x26cc127899d149d 0x4c42e0841a89b3 0x106e2a68c8c8263 0x1bc484c1d9005d) (w 0x254c419490b80d6 0x24362a685349067 0x219a4a9c34f0725 0x260440248678262))) (q (q (w 0x23b447e846317db 0x46c3784c8d8262 0x32a43ac4cc3824a 0x4c406b84629953) (w 0x1c843d0875a9997 0x326c3f04137826e 0x326e09488108f43 0x3232666c1210e41)) (q (w 0x1d62534c09714d2 0x326c3b14c8d8252 0x21160988844999f 0x12e4430c13110c1) (w 0x1d6408d873a99a3 0x3356090870e99a7 0x272a66bc13110d9 0x30bc5c54cd98262)))) (q (q (q (w 0x26cc2554c2f8262 0x336e54d84e706e2 0x4c45d7809b1085 0x23864708a3c9087) (w 0x2ebe16d82dd0949 0x30ba66ec2071089 0x5a45844cdf81ae 0x32343fe4b098262)) (q (w 0x139c1b88cb499c3 0x18c44704cb59536 0x1d8a470c63b0c7a 0x2a4a671c47b19ae) (w 0x337c671491f923e 0x1b645f64a9388f6 0x30bc06b876699c7 0x4c44704c2f88f6))) (q (q (w 0x57c27c8b2091c3 0x30be617880899cb 0x336c65a84fd14cd 0x30bc5498a9b0506) (w 0x2a6e66f87548507 0x91436583131811 0x151426e81a3053a 0x288c25783f10a7e)) (q (w 0x1d6c196832f06e2 0x118425287610ea6 0x11ec1e283f91996 0x2ebc54d89f50262) (w 0x23f44c68a930b82 0x16fc4f288a10bba 0x30bc2b6847b0506 0xb943b442838262))))) (q (q (q (q (w 0x249c59385310ce2 0x1b5c36e8661125a 0xcd44c0854d073e 0x1b761478b6a87e3) (w 0x28223b4c5c1185d 0x11ec6468a938262 0x1f7c3b487fd073e 0x4c453842838506)) (q (w 0x29c626b82828ed3 0x283a54dc11b19a9 0x20543b384bf0252 0x1ff464689ca941f) (w 0x11ec0988a0e96d7 0x109c23d8b6b084e 0x283e0988a710506 0x1e9416482791909))) (q (q (w 0x35c090884311c2 0x11ec3fe875b0e42 0x31944e548e1888e 0x11ec507844711c2) (w 0x4c41418a71084e 0x23861cf87de8507 0x1bf24e5c335129d 0x269237ec755024a)) (q (w 0x269627c815909f6 0x283e58587690d25 0x326439e811b0eb5 0x22405580be94e3) (w 0x30261cf875496d7 0x2822617c20d058d 0x2462504c1311812 0x1a92646c4e705fa)))) (q (q (q (w 0x309c3524c998262 0x4ac39546a58262 0x1a9254dca9b0e22 0x1a9625384d7142a) (w 0x1a92665c3e313e9 0x1b6463746a59536 0x29a44fc46d98262 0x1d12534c13113ca)) (q (w 0x1d9c53480cf10da 0x129c220847b0262 0x21b43b146a58d4a 0x23e2436c1310236) (w 0x31fc2ef86b50b1a 0x1d1447cc33513ca 0x1a94098886d0e6e 0x24e44c046a588f6))) (q (q (w 0xfe4322486d9396 0x2cc466d8cca8c8b 0x1a9625384d70d4a 0x338a49cc11b0eb1) (w 0x4c43528a6988f6 0x28cc49c8be099ab 0x12ac1b8836511ea 0x1cec66a8cdb0c8a)) (q (w 0x2cc414186a50f72 0x23e2322c131094e 0x170432246a58262 0x8d462e44a7894e) (w 0x19161fc8c8a846b 0x1d4230ac1310c29 0x8d415848f98252 0x8fc36942358566))))))) (q (q (q (q (q (q (w 0x28ce01481c29273 0x1eea62ec0e115a5 0x177c40848f991f2 0x335623d86d89917) (w 0x2aae26b8aab14cd 0x335455585df1039 0x11ec26b891f078a 0x1e32250c4a30942)) (q (w 0x12842e1491f81c2 0xfc43dd44a1894e 0x2afa1f8c7b50f86 0x14cc13d821101aa) (w 0x24b416482cb021e 0x1b5c0c086431122 0xaec6378b750dbe 0x1c4c2108097123e))) (q (q (w 0x1fa43f184dd03c6 0x171a0c0c13118a2 0x31bc15b86d70346 0x6042c1891f01e6) (w 0x31443cf87a10eaa 0x17041f884dd0fd2 0x21b4408418188f6 0x163466085b28b07)) (q (w 0x23b40898c150062 0x2c2c34d86951122 0x13e450783350ec6 0x5406345c78262) (w 0x171c09d8c650526 0xaec07a8b750b06 0x247c289850d01f2 0x1c4c210841f012e)))) (q (q (q (w 0x60426e85c108f6 0x11ec2e083f107c6 0x169411f85888303 0x17041f883e30302) (w 0x169c558418188f6 0xf8c0c08bbd02f2 0x60623d85c107e2 0x5822c1c1751841)) (q (w 0xb8448f82bb0bee 0x6044d98afd094a 0x1704141847b07e2 0x199a0c0c4a70942) (w 0x1e7c38d81391182 0xe0a09cc1310fc2 0x1da21f8c131073e 0x30dc35f8c89088e))) (q (q (w 0x8341cf854d1316 0x1f0c3dd8001066a 0x247c2e3c1310f6a 0x24e236fc47b0b82) (w 0x17042e386df01e6 0x11c58745c788f6 0x246c3ad8721041a 0x1c8409081310f4a)) (q (w 0x6042e346df8eb6 0x60625382830942 0x604250c13114d1 0x1b642ef882e8303) (w 0x26cc12783c508f6 0x1704250818109d2 0x1a945118810849f 0xe7c36d45c7884e))))) (q (q (q (q (w 0x322c65485df1936 0x2ebc2e389f5078a 0x11ec0c0824f0db2 0xa0c3e341818942) (w 0xe7c3518750849f 0x3cc57044a18f76 0x6040df84a7123e 0xdc41b288f481e7)) (q (w 0xfe41ff89f48b8f 0x3ce079824e8d47 0x139c4d28c8d09b1 0x2ea40238cc489b3) (w 0x235c00087ed0ece 0x60407984d91172 0x2dcc50a40f38262 0x129c079823b19ca))) (q (q (w 0x2ef2079c5c3049e 0x3ca127c3f90806 0x12843da43f98b82 0x4c41fc828308f6) (w 0x2c2c02388568507 0x1b7c1068c651412 0x332c21384470272 0x4c40d1800108f6)) (q (w 0x3cc14185c70a8a 0x1a8c252836506e2 0xfe45d78181196a 0x155c5c98c328273) (w 0xdc41b2853f0506 0x2ebc07986a3094a 0x4e40c083f9196a 0x4e609888a081e7)))) (q (q (q (w 0x330c395812f0de5 0x6064388c6c825f 0x1e92141cca51029 0x4c40c040ef81de) (w 0xfe609886e08303 0x22da250c0af04ed 0x229c13b8279043a 0x4c408744a582f2)) (q (w 0x44e0988112821f 0x134a209c1310825 0x4c426744a78262 0x4460988110899f) (w 0x119208ac1310229 0x4c423144658262 0x1186098846088c7 0x1332268c13109a1))) (q (q (w 0x4c420b44cd8262 0x10660988418882f 0x119a20ac1310829 0x4c41c044678262) (w 0xe0e09883828703 0xe121bfc13106fd 0x4c443243858262 0x1366098890e89a7)) (q (w 0x2772254c1310951 0x4c444b45578262 0x1a8e0988a068b8f 0x27922dfc1310b7d) (w 0x4c442f46a58262 0x1b7e09888b88db3 0x29fa370c1311511 0x4c450e47698262)))))) (q (q (q (q (q (w 0x217e09889f890af 0x182a432c13114f9 0x4c4000460b8262 0x21b60988a568003) (w 0x25e2438c13110e5 0x4c412348738262 0x16160988584848f 0xb0244bc13113ad)) (q (w 0x4c456042c18262 0x22de0988a129143 0x2e2a31bc1310c6d 0x4c43f848b98262) (w 0x23060988be68fe3 0x2f82360c1310d81 0x4c451e490f8262 0x25e60988c06925b))) (q (q (w 0x12424afc13112bd 0x4c447444918262 0x232609888c891d3 0x310a4d2c1311825) (w 0x4c450249b38262 0x277609889fa93af 0x2f7a4f2c1311879 0x4c463f49f98262)) (q (w 0x28160988a4c93f7 0x2fe2503c1311421 0x4c445e4a098262 0x283e0988c34917b) (w 0x30aa431c13110c5 0x4c40934a118262 0x4c662086d8824f 0x2227c861089d)))) (q (q (q (w 0x19f420b4a138402 0x1c7404f874e943b 0x5b42cb8160813f 0x29361e28418947b) (w 0x58c52bc2030001 0x17c62f8841894d3 0x29b253ec0370225 0x29541c14a7f957a)) (q (w 0x217642e84d094ab 0x10be21784310ca1 0x2218c2e50705 0xb2413c8a8997aa) (w 0x6ec2764aab96da 0x2b0610b81ff1636 0x2482587c22f170d 0x11fc2684921815e))) (q (q (w 0x11ec4c04b73872e 0x2e4e06681109717 0x129a5d7c0e50459 0xe7c5efc5ed0d26) (w 0xfac3234be19422 0x2fe647d84d097cf 0xb1a603c18b0a45 0x6ac2e8815304f6)) (q (w 0x7bc0b28167034a 0x596321861903e2 0x31a609c1290ec9 0x20e40384c219072) (w 0x22442df4c2b817e 0x2fa61bc115186b 0x1704418406380c6 0x304e60988319026))))) (q (q (q (q (w 0x30f616388670c75 0x1afa620c8ed0d49 0x1a3c24a4c4390ce 0x129c47d838298db) (w 0x27141c848fb873e 0x6fc02682050a82 0xc7c18c89bc938b 0x20f6107883c863f)) (q (w 0x119a5c1c2391705 0x1fc49b4c7f91fa 0x169c2c44c8981ce 0x32361e683f89917) (w 0x106264dc3cd08cd 0x7c40004b3f967e 0x19ac4488110994b 0xa4c14881608cd7))) (q (q (w 0x30160188c04996b 0x1d22661c2050001 0x19ac1c04ccb819e 0x7160e280008cd7) (w 0x1e6a54ec8671539 0x188631087c111d2 0x1ee266ac3cd08c5 0x106266dc7c5096e)) (q (w 0x9e454e4cdf879a 0x33961ca8a9299c7 0x1e94390891d1085 0x33a6364813899cf) (w 0x11ec2684ceb8af2 0x210e090884299db 0xb2a677cc430ad5 0x19f436c4cf1842a)))) (q (q (q (w 0x33d6674857c99e7 0x24b267bc2250b8d 0x6ec611492d8912 0x33e609089c09847) (w 0x217a67dccf30831 0x10441c24cfd814a 0x1a9267fc669022a 0x12ec323457b8af6)) (q (w 0xb9c47e8487090a 0x19e435285df05e2 0x13c445044bb866a 0x54429b4d0189ee) (w 0xb3c25d4d03829a 0x340c1e686791a02 0x12ee19a86a50d6a 0x1b7a680c0470229))) (q (q (w 0x9e464c4d05918a 0x268e4d186de9a0f 0x133a684c4a3188d 0x25c42f4d0b8902) (w 0x343e04480fc9a1b 0x344623d842719b1 0x86a389c0830e25 0x1b7a689c15702b6)) (q (w 0x15343514d158d72 0x345e0bf81fe8d47 0xe3c1c883431605 0xeb42684b039116) (w 0x346e1cf84a69a33 0x21c263ec21518f9 0xcd44d14d1d872a 0x347e61a81109347)))))))))) (q (q (q (q (q (q (w 0x2a4a690c34716f5 0xae40b04d238902 0xcd42334d258576 0x1e7c3d68d27879a) (w 0x349c3b24d298f46 0x349e3aa87590ec6 0x16f2310c6190c41 0x44c3a74c419882)) (q (w 0x240d489409a57 0x217c08882a1003e 0x1a9446786d90bb6 0x10a421586509283) (w 0x1a4668286909a5b 0xe761ce83990ca1 0x2a4a697c07d07e5 0x8544224d318926))) (q (q (w 0x287650e86d89a67 0xeac30e4d3585de 0xc6456b43a7874e 0xb2269bc38f0722) (w 0x4944224d398236 0x1fc27489c29a77 0x34f60df8ab102f2 0x202269fc11b1089)) (q (w 0x94c52e8c13096e 0x2fc0c28503012e 0x299c24d801705f2 0x34244ec84db08f6) (w 0xcb42e081610126 0x1341c882e507f6 0xbc03541858772 0x21a25bc365002e)))) (q (q (q (w 0x9626a0c0c10496 0xafc6a080b300fa 0x226418289d5138a 0x1ac0268391069e) (w 0x100c2028161005e 0x156c4cf899d05c6 0xfec1b28d37096e 0x2ce0c283b9009a)) (q (w 0x304a25bccf30825 0xf141e68087046e 0x1ac05b80b5096e 0x1b141b4816119a6) (w 0x109c22089d90a06 0xfec0c280b309b6 0xee4026839105ca 0x2d624487448167))) (q (q (w 0x3020c2cd150a6d 0x2b540df89d9163e 0x162c57189da896f 0x119460980b50b12) (w 0x19dc34486b9079a 0x110428186d90dbe 0x12dc58984db084e 0x58404080750106)) (q (w 0xcb466980e900f6 0x1341c882e507f6 0x136a05ac3b90192 0x11ac1a180e993b2) (w 0x105c3f78758896f 0x304c67985378f16 0x95c4e380830b12 0x1ac08280bb049a))))) (q (q (q (q (w 0x11044ec85030056 0xe44172842709ae 0xee41fd84b7009a 0x328453346778126) (w 0x58433b84db01e2 0xee405984b7016a 0x81c422804d07f6 0x1cc2059c219042e)) (q (w 0x109c32b88450236 0x34fc3c5873a816b 0x16fc33e85dd125e 0x34405a8bb30db2) (w 0x2ec05b81050b6e 0x1ac17281d103ae 0x109c1038391032e 0x168422083b90a06))) (q (q (w 0x4229844b1a26 0x146431085be816b 0xc410380a903f2 0x1b5c2ee8a04816f) (w 0x1b6443385bf0d12 0x58c30a81f08177 0x2ec11e80d184ee 0x2dc05e8195052a)) (q (w 0xc42298795040e 0x16fc28d86208177 0x9c42c481f909da 0x2ec03b80b900f2) (w 0x81c57c85b7016e 0x114c22585a10f2a 0x38468440b78062 0x75c15e82c30112)))) (q (q (q (w 0x2d0c03089d9016e 0x344c00080b50712 0x276456b834506d2 0x1cca05ac0b308a2) (w 0x2de395873b0d5a 0x2e6433863b17b5 0x336c2c28cd31089 0x2dc05c80c1012e)) (q (w 0x75c2db86d90d12 0x2754484819703a2 0x101444c8503060a 0x299c4ce82e30806) (w 0xd3c23d832d040e 0x2de17284db06ca 0x1ac06381d91775 0x2dc59880170112))) (q (q (w 0x2d426d80b30712 0x2a449a40b78772 0x2e606380bf1776 0x2e420280890955) (w 0xd9405b839100c2 0xee405a84db0b82 0x1dc06840b58166 0x24d400080a90172)) (q (w 0x1ac55980311776 0x126c4cf8909002e 0xd0c4ec84db0b82 0x2cc10383b9016a) (w 0x9dc040847880d7 0x24d450180a90d9e 0x267c55982fb1776 0x18453085c109ae)))))) (q (q (w 0x2cc1dc838f0716 0x34449a40b580d6 0x1cc03b80c51776 0x170410384d70172) (w 0x14dc60940b78002 0x109c36c88450cfa 0x145c2738b7d0882 0x86c5dd8559031a)) (q (w 0x140c567837503b6 0x136c22089d90f2a 0x18402d82e5016e 0x17041c7838b0062) (w 0x1ac05982070772 0x5b816a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,31738066279019207557824551),(3,1805979736741068806),(22,66498447071048940483936400),(28,79170139185167),(43,120960977641626),(45,68917073685209472639901841),(49,534853269544185811960295751823),(70,7859258829188887683222),(71,990894734506721437),(79,117659959230487),(101,8296213655892576140887563882962958),(109,163425615864568328805763072006),(111,222849156487367541195838406662),(116,68917073743773313178796185),(118,25942769225122153660684405521057138665577108447258),(119,123157516566561),(121,1094496220117393614),(129,127001244287006),(135,1288047087694594070),(136,1288047087694594062),(137,1288047087694561294),(138,1288046537603203086),(140,8264843959342521901081),(142,85772108308513),(147,1585320401054195729),(150,1117012566837813275),(151,10470162465),(152,409845160357371918),(155,123155504037921),(156,420),(157,15033565217),(169,14905419600110310195234),(178,8782530966338483356790589680271374),(182,16376553698),(183,10847144907794660253702),(184,927841585306673206),(190,126455515504777),(192,1117005963795857440),(194,58830449360938),(196,73450729886136926427529384),(217,10994520702001000833034),(218,10994736874783114616842),(219,10994736881380184383498),(226,1053944579802603566),(230,1013428126947156118),(238,544750745893543643508466991252),(240,1941645),(242,777520040665255826518918438959),(246,166029410254886),(254,792729753094307879),(261,14315123789751940145186),(275,1378133375436881971),(276,526983834202718259),(277,34456821090472030252384262),(278,68915671624569631903293594),(282,73450656103665879947215002),(291,53332219920413),(295,1094496219781619895),(313,828762948696719399),(321,16644833313),(342,846779546229620893),(351,12685099164),(352,517972787932479526),(364,129207784661194),(378,4243016880121228558358),(379,12027736550504451858438),(394,127243279833567804797796360),(397,127008761258150),(399,1058466323519627465),(401,53198934889711963091353740),(402,233653402353738),(414,12175256455500821782538),(415,262473514573395310948597170186),(416,12175328519691929477130),(431,8080642292014457733263),(432,1630361895557636173),(435,130306893635789),(438,1058466322915647630),(441,1819518574713471015),(447,1504246261309063238),(448,1504246261309063182),(449,1504246261309030414),(450,1504245711217672206),(462,15052993570294656000066),(467,117269494288329120636485649),(471,2028478670243140771177216585777168),(487,1522266157846528083),(488,1522279352254496851),(504,1504255607157866510),(505,1058448728716075162),(508,50583642456090),(515,73752592536779443454320793),(517,1585320400987529296),(521,1540279456911474758),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(525,8633567165039774171176),(535,123314123386405014953541657),(536,1504311682318065678),(542,8412728729038447386839),(548,1121521666642092236),(551,481935193209561117),(560,1558296054712647754),(561,1558296054712647706),(562,1558296054712582170),(563,1558295504352788506),(564,25503178860),(568,134156727763095),(571,990912328102002771),(582,123314123386407213708361757),(584,29319845736439718850330655),(592,118209782366374),(594,69822218379288214656778266),(595,1585320401054597152),(596,1585320401054203921),(599,7785422939),(600,12618009843415447429145),(601,4549806655356813774617112663118893514687528970),(602,29319845686869884500394006),(604,12765628834750780792858),(605,4243233072146943696927),(606,3813882065134531181969828853543102339344777250),(607,15385678985515638415391),(608,23879015370781403396653070),(609,2031713),(614,1585320401323098192),(615,1585320401323098144),(616,1585320401323032608),(617,17594266599438),(618,8670811983992618975386),(620,2066251526631850164238),(624,194620672491619),(625,194621209362531),(626,194621209395299),(628,15705358563),(629,16242229475),(630,16242262243),(641,1753174),(657,31738066224962816010682402),(660,136355079848104),(662,1914089222441812010),(667,846816881224395287228716867654),(668,11437373169657520209951),(673,8670987641972487217325),(683,10551803340134145040406),(685,15906472108),(686,1121523865061097589),(701,63779392602162),(704,193138595101796550231355113478),(705,1121523314097250473),(713,1675403390463148084),(718,136355885498548),(719,134706416484541),(720,136355885252788),(721,8560329705974532849870),(724,136355079921832),(728,75264229494205337832972438),(731,12617998506),(735,432),(738,1751936541212622854),(739,30790016974870),(740,1769950939722104838),(741,1787965338231586822),(742,14315123789751604543522),(743,282280554242613596177798856738),(744,1823994135250550790),(745,1842008533760032774),(746,15089887040847405711394),(747,3449143),(748,3023169),(749,3514655),(750,3547451),(751,481935743771099215),(755,517967289569173578),(757,3514653),(758,3383583),(760,1292580927314640918),(761,100949106358957323512569887),(762,74955503988154381854113816),(763,1121523315976298665),(764,2150183021712667094620374800023562),(765,1121496924475826326),(766,14499591248083033849922),(767,963869287847886934),(768,1121523315976560841),(769,103915862761628),(770,927841582420713487),(772,3186987),(773,454634856505781752285016908601761049657410),(775,3350827),(776,216198623455920160),(780,3547439),(781,3186995),(782,14315123807345938333762),(783,136354072371293),(785,133605428519069),(786,53199193063013068401164310),(787,2028404386284037923462673126735878),(790,3547447),(792,3383611),(793,1585320401255530513),(795,3959832602),(796,136355885326525),(799,8412701699742960402574),(801,3547457),(802,133605495578802),(803,247613398103517356855681695750),(804,3187015),(805,1044962122311327951),(806,3219787),(807,14942313105852063088706),(808,15052993570294320398402),(809,10551929453568162258970),(811,396364600662482975),(812,3187019),(813,114363102478407),(816,3383631),(819,1441182120482701337),(820,3514703),(821,24181431311140196295327758),(822,2028466291749516060052333485178886),(823,3187027),(824,1657383493724545103),(826,14161477815),(828,27506272499040244306853919),(829,127008023109787),(830,3514711),(834,62871485144761566481203340),(835,8707921672962785788108),(836,3514715),(838,2028478672963555933725056765018140),(840,3948067152569081397327),(843,3023201),(844,202317321011280),(846,118761685475478),(849,950379),(850,416),(851,3481959),(853,134706416558269),(855,8486479672687237652682),(856,1008919575893114961),(857,1053944579131490446),(858,3416427),(859,8523422700980246069390),(860,3481963),(861,1035948325248549047),(862,8634085150470546735193),(864,7181303856),(865,136355885252793),(867,3416435),(868,3449203),(869,35365286459720864111280180),(871,126457998663854),(872,842272098311438490),(873,1053945129088696474),(874,128657021952174),(876,428),(877,436899197002973215),(878,1121514516997619865),(879,424),(880,827043686533867342118183862342),(881,1067478468093370536),(882,12322888965331752706122),(883,1040450275608510671),(884,59378997002272),(885,1058466323519676623),(886,1414162721943052317),(890,12617969311018801094687),(894,113259361976353),(895,252565762575990229080561762310),(905,1121529910428868763),(910,963870386016215063),(919,1117019716349272262),(934,74961924229792541808378024),(948,1012735900393213761054998544407),(952,103366643851421),(961,1067478470241165512),(963,12618090910408166268950),(964,117570471193471488694116358),(965,12618090910408166268998),(966,133603280773274),(967,1094503367748239538),(968,972895731106570441),(969,12323339328593695793231),(972,120960977592525),(976,123159127375905),(987,7896044216647773003834),(1006,9187573052624927580329),(1015,8043744286519219970071),(1016,7181451306),(1018,6510018591),(1036,1035926881885814886),(1040,15369650290),(1048,16241279072),(1049,601708682971479263127449272524),(1050,11678122033),(1051,1504255607157899334),(1052,125359158403281),(1053,113813011112078),(1054,1360112928807968785),(1055,1094498968963571890),(1056,2629919),(1057,30238650351641),(1058,393248),(1059,10551947470165694996502),(1060,12617998487),(1061,1058459725644046478),(1062,932357836364963985),(1063,157783677075488),(1064,8264979067335235330075),(1065,1094503917638443206),(1066,1026940026482163865),(1067,32438948806682),(1068,1585320401054597151),(1069,8486484160886587252763),(1070,1292586425543950368),(1071,17594266632214),(1072,347),(1073,409860003831472150),(1074,1504253408134668358),(1075,413),(1076,1058466873409683661),(1077,29319698112917294823981078),(1078,846849518089030855946956030024),(1079,10551974489564368805902),(1080,53332220182560),(1081,3959832618),(1082,79171347423262),(1083,133606032556210),(1084,32946327961798488759795746),(1085,1117019716348993711),(1086,8966153550553756844182),(1087,1058466873409683663),(1088,1117019716349255887),(1089,1094495670428688586),(1090,8966144560948835467414),(1091,8412692695292820635790),(1092,69823878784448976383066262),(1093,1026937277300465809),(1094,133603012305049),(1095,1035945575932575886),(1096,3547423),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,7181500496),(1100,14430150809),(1101,101167351095319),(1102,100617260548135),(1103,108205613165563492789141574),(1104,63779392733266),(1105,10551947470165694996494),(1106,1040440377856114857),(1107,1040432681274695830),(1108,11142315338119512449038),(1109,10551929453568162258958),(1110,1013423728900579470),(1111,34458075451054643992690728),(1112,32039412254177977467748358),(1113,8412710711340798976150),(1114,264949393987766175309473579014),(1115,7785513052),(1116,1094472572160663578),(1117,1044962122311065775),(1118,522470889263661088),(1119,3514721),(1120,58827831918639),(1121,436899197003104288),(1122,3481935),(1123,93693927983656080322551830),(1124,255041945181199821217651351566),(1125,3121473),(1126,3383643),(1127,3416379),(1128,86322065391674),(1129,8412728729038447321295),(1130,1040449725382910154),(1131,3481903),(1132,216198623187435534),(1133,1026944424327389391),(1134,12349530278),(1135,29058531360),(1136,981897974974726225),(1137,2810167),(1138,3449175),(1139,10588822941716789379103),(1140,463901001410535438),(1141,1040432131183337622),(1142,3416445),(1143,16309330098),(1144,23689822240),(1145,120411020517526),(1146,1062978718233223343),(1147,1094504467595583658),(1148,123157785034785),(1149,3579064710502268796942),(1150,3416411),(1151,1094503917571162290),(1152,968388282987126926),(1153,108203104070562660382826534),(1154,1044962120432017583),(1155,1040432130981970062),(1157,62871669612204502599975048),(1158,199018785882154),(1159,385056),(1160,16443449524),(1161,1053905541636317214),(1162,1089999759597133854),(1163,8634085096041432768608),(1164,1040455772025569454),(1165,8265118744350733107257),(1166,8265123215508995563547),(1167,133603280773277),(1168,118761685950647),(1169,247615514018881117783834509318),(1170,102816686727321),(1171,3481969),(1172,123159933321309),(1173,129206173802669),(1174,15385679030045859094554),(1176,120410080493651),(1177,1053962173465280654),(1179,1053962723422486682),(1180,1094503364862263450),(1181,1058470170803519662),(1182,102816753819802),(1183,34760565381070958293868591),(1184,17780452848009533727281872568123121690),(1185,53332421574688),(1186,1040455773166624934),(1187,55616786528941771532173456),(1188,614089292400864661346956189867),(1189,136349642858551),(1190,1117021362932006955),(1191,199018786078794),(1192,1612398074918617126),(1193,8634058125027982229646),(1194,13208332681418425950255),(1195,1067482319471222954),(1196,1058466322848465038),(1197,129204025663563),(1198,11031603344631304355874),(1199,26391433527334),(1200,11437499272096421175334),(1201,13651108582383788974135),(1202,120410953302203),(1203,125908511481958),(1204,120960977658043),(1205,1044962121573064870),(1206,1058470169796755610),(1207,103915594293390),(1208,96218677321870),(1209,1414193508872806426),(1210,3984978645767281827866),(1211,13355960682153647882282),(1212,517972787932512298),(1213,113808983597131),(1214,1058466323049865370),(1215,7416487435123968778406),(1216,25502244956),(1217,1035946125889749142),(1218,1013428127551529110),(1219,1117027410178801816),(1220,1094495120404332698),(1221,202317320814640),(1222,3449191),(1223,1040449725315760270),(1224,28723388447),(1225,129207717552333),(1226,1026942225639637192),(1227,120410617782426),(1228,8486511180284925698087),(1229,71032804631086303169601739),(1231,1026944424931451080),(1232,118761685926041),(1233,486447589735653418),(1234,3288653839),(1235,1914056233065988110),(1236,1035928531555958934),(1237,114910240571529),(1238,208914390720603),(1239,1094477526070509718),(1240,1094477526070542490),(1241,436899196801646618),(1242,1094503917571096746),(1243,1094495120471548054),(1244,133605831123122),(1245,1094498968963555482),(1246,1058466322915647686),(1247,1117027413668823244),(1248,10551929440923711389721),(1249,1094498968359362743),(1251,101167352160409),(1252,2842911),(1253,1630361895557619791),(1254,8634058125577939419334),(1255,53332421525578),(1256,123615100291544634567647238),(1257,127007620407462),(1258,1099011915513651410),(1259,3959767066),(1260,1026944424662892697),(1261,134702725243050),(1262,355801964828868625),(1263,68916704768358342830153928),(1264,515043509127709532471063355532),(1265,1040449725517127830),(1266,409860004838113311),(1267,534850549165912247018506551433),(1268,544759813907237043329574289551),(1269,1094498966815842487),(1270,175929712615456),(1271,1504255607157899278),(1272,1657384043413250121),(1273,1711543786435682336),(1274,8486475169637500305608),(1275,481935193277063182),(1276,63225878470682),(1277,7785504860),(1278,1657384043480358991),(1279,1121530463204868153),(1280,8296213655892576140887563882840074),(1281,126455716888743),(1283,53332219789341),(1284,188030850195478),(1285,129208119345182),(1286,2028456387322359838346025126608906),(1287,53332220174368),(1288,10551893420373096783894),(1289,96768432914478),(1290,133605160050871),(1291,57179973746720),(1292,14497276083),(1293,29058596896),(1294,48384350666774),(1295,16617195862012035748447704936427544591),(1296,21476286496),(1297,53332488683599),(1298,8302025743848535433361),(1299,128104850071694),(1300,1950088878576943126),(1301,8486466158589753508040),(1302,1121521666105114777),(1303,1657384043010449455),(1304,1053962173465305230),(1305,8633859946850014077069),(1306,1121523865060548665),(1307,1526756559844098054),(1308,129207784661199),(1309,8412701696994047139994),(1310,9187573048776301314216),(1311,27649245216),(1312,145657470096019569166547312004427082432546),(1313,209460924858394),(1314,9150625516330419536014),(1315,12175256455500821782571),(1316,122407096840658888262115334),(1317,133605092802743),(1318,1540347076876484630),(1319,129207784677578),(1320,1094503917571113162),(1321,1058470171944542412),(1322,100953275899579284265820174),(1323,96768164479022),(1324,2028466291749552967052931537059846),(1325,247615514129584102423453556770),(1326,16376553623),(1327,123709622509772),(1328,14765744330),(1329,101167352135835),(1330,252563344724350999822212349958),(1331,1026944424931295389),(1332,96766553079847),(1333,118211594076231),(1334,127008090284239),(1335,175928370462745),(1336,15033663521),(1337,118761685827735),(1338,14497276102),(1339,1121523315976626377),(1340,74962366992199753001500882),(1341,1094504467595583690),(1342,10551893412126692392977),(1343,9187519005580034957516),(1344,13208337187768711716937),(1345,981863890114265169),(1346,1040445877025063113),(1347,175925417476121),(1348,127005942538286),(1349,120960977617053),(1350,129207382008015),(1351,1094495670428696791),(1352,1094498968695120082),(1353,53332488618016),(1354,208913383956529),(1355,133605831172279),(1356,136355885252797),(1357,10470228001),(1358,3758489632),(1359,7748434238013682426006),(1360,1842027226665984034),(1361,12349530267),(1362,25502318699),(1363,4243215057748501389391),(1364,19949416053143706691256326),(1365,175937364090912),(1366,118761684885527),(1367,120960977158219),(1368,1094477526137757862),(1370,1026942225773822109),(1371,34458075464566542386429992),(1372,454634856566628982002666284584574281596959),(1373,66499000730108219589451930),(1374,1121521666105204940),(1375,247605539200129040543652315146),(1376,599232802376341099175820443793),(1377,1414162722278776874),(1378,102816619479190),(1379,75263602025646816876478609),(1380,1062978719843696715),(1381,114363101986891),(1382,8966176069101918019757),(1384,13651113095330943262770),(1385,1094478076094898330),(1386,1058459725644292241),(1387,1026942225639629000),(1388,1121529913046376658),(1389,133605361270971),(1390,1058460275534569670),(1391,133604757094517),(1392,133603213525146),(1394,102816485294234),(1395,1058449279075868826),(1396,601709892008019875145216278732),(1397,1035927981598785678),(1398,32039412254177977467789318),(1399,124807925784691),(1400,1044962122311000233),(1401,8670987648019868508330),(1402,8670987648019868377263),(1403,29319698108436786014584863),(1404,990895282853224588),(1405,133605831172283),(1406,1121529913046163637),(1407,1040428282691272873),(1408,10551947455322220896270),(1409,69823878784447326914224270),(1410,129207784546474),(1411,12322888959833724805134),(1412,463901001343385614),(1413,1585320401323024416),(1414,120410617757847),(1415,118209849516213),(1416,134156727582907),(1418,98967590600734),(1419,1117026313418776754),(1420,120410080772283),(1421,1040455773099507878),(1422,1094503917571063974),(1424,1117026313418735794),(1425,101716571013289),(1426,842269349196808334),(1427,12322906976431257542726),(1428,1094501167718318230),(1429,119857237205085),(1430,8486321992267675230262),(1431,1058470170803527855),(1432,121510666248348),(1433,15704367134),(1434,1026944424327389329),(1435,96768768655375),(1436,14497276059),(1437,65289410570967669760229521),(1438,123709756661965),(1439,1364638521352568854),(1440,981843547941068830),(1442,990912328639144093),(1443,1035946675981107400),(1444,119853277749278),(1445,1008921775722152029),(1446,8670983144970063831185),(1447,120406858768467),(1448,73450914556265487358607560),(1449,13208386729564038815782),(1450,119860794867915),(1451,481938492617252896),(1452,16309305499),(1453,70730646931632093518160014),(1454,1117019716348870822),(1455,8707921672960638042284),(1456,129207784276138),(1457,136351522848936),(1458,846824135148410040490903928854),(1459,13355924648408021327914),(1460,129205234262191),(1461,7969961801733878521992),(1462,21475221536),(1463,74962366987671961165291689),(1464,13651113095330339184727),(1465,12986944727088460570656),(1466,124806650757288),(1467,136354072854621),(1468,7453326878976280207414),(1469,990912328102273181),(1471,2028481146123219314910669719347234),(1472,8412710711340798935190),(1473,102816619511959),(1474,129207784317098),(1475,118209849516210),(1476,1040432681274720431),(1477,25503178859),(1478,1035941169831927838),(1479,11437499272096421175318),(1480,8375664084311025746090),(1481,10551803340134145040398),(1482,1053941280395296874),(1483,103366643802285),(1484,927840490828922958),(1485,8486430115490425069607),(1486,101167352160422),(1487,981870484633411611),(1488,8265123242997524987979),(1489,963872585039691799),(1490,1008905284121591904),(1491,1630414672786972714),(1492,1117019163639275559),(1493,11437373169657520111647),(1494,1094503916765667511),(1495,68916852234211894783967389),(1496,94911671576630320557309996),(1497,134156727550135),(1498,12550840477),(1499,8265069139324829949967),(1500,1062225701984066208323351543830),(1502,1099011913835569335),(1503,117570471175457090184601610),(1504,14942313113000029519938),(1505,963141229284199191599173033999),(1506,129207784399023),(1507,1094498966815826071),(1508,35365286531782855188946978),(1509,1117019716348993702),(1510,747805852612901954708832616486),(1511,29319808793396580555415574),(1512,129207784276011),(1513,15052993577442286829634),(1514,127005942538415),(1515,1414224295198384181),(1516,96768768688167),(1518,133605428519099),(1519,1292586425275514912),(1520,29319698108421941600968726),(1521,16616688732437931716369072554770653190),(1522,108211921663782136115421222),(1523,2028471242300489109524074928881670),(1524,14942159963120948469775),(1525,11142099159290017587238),(1526,1711496515891724378),(1527,128657893728352),(1528,9150679559526484951190),(1529,8966176092743230144678),(1530,247614909629780805311978291224),(1531,6368958896100904042723409526079528),(1532,1508759207657734176),(1533,10552217703737335218207),(1534,777516413888008653463013933100),(1535,67963150245877619886192060354712141858),(1536,111829881547431942942285874),(1537,65289410679054060817121425),(1538,936862535234707471),(1539,31738066224965565326655522),(1540,113256207884318),(1541,101167352111273),(1542,65289705903524282327285908),(1543,8043600124601765904416),(1544,1053944579131293735),(1545,16241279009),(1546,208914994700379),(1547,108202661326189092844003375),(1548,117269494108169190139822114),(1549,1825612478804273427332050008104975),(1550,113259362132049),(1551,73450914520225143050780768),(1552,564567458777234886729130999944),(1553,1058442131310518414),(1554,842269349196734606),(1555,136351656902713),(1556,65889777844154731103076358),(1557,37887480728195765903539943364824760456),(1558,824254950418817166),(1559,21475295279),(1560,12618469225971206258775),(1561,118210050850999),(1562,287),(1563,17044175241230),(1564,981863890114289680),(1565,127005942538409),(1566,458800),(1567,100615380738087),(1568,884828),(1569,369),(1570,6863008500583537827867),(1571,66498483964537087903039633),(1572,65288783476248604570755222),(1573,289712427452832603640900894772),(1574,13208332681419566997542),(1575,851283145185796126),(1576,128656685768782),(1577,75263491412736369298186390),(1578,1121498023584800798),(1579,111829881506892948957519927),(1580,1053962166686457949),(1581,19109680895795185690677187267669344262),(1582,1094478076094898333),(1583,1026919682966642856),(1584,927843781712404495),(1585,8671001163215454716076),(1586,10201341985),(1587,981883686357368922),(1588,127558852329543),(1589,927827291655610446),(1590,123313975794438577060413468),(1591,1711496515086417998),(1592,8670987648569691291822),(1593,8523418197380820164758),(1594,29058523168),(1595,1040450275608486038),(1596,8043618171433854951451),(1597,7969961814929762943129),(1598,202317320953873),(1599,1878051077896093722),(1600,702640713217220636),(1601,7895909108658951888924),(1602,133605092688055),(1603,120411020517559),(1604,1053962723153895575),(1605,1121529911972405426),(1606,517964540790104090),(1607,116010759012502),(1608,103366643867802),(1609,6789108968389319205000),(1610,118210050842790),(1611,56825306493165181198278796),(1612,458784),(1613,12765664862997775466522),(1614,126450683093025),(1615,102814739865633),(1617,8671005662968670707854),(1618,1360182748199043086),(1619,203417369329699),(1620,8634058124470709272606),(1621,824258249557745814),(1622,91277847339953085911261215),(1623,69521130730622216419066004),(1624,120410617757789),(1625,104580717400684026562592794),(1626,1121521663957368985),(1627,15368724513),(1628,8966144560948835704986),(1629,8670996655768945770638),(1630,8966158060200966676649),(1631,927825091356794911),(1632,68915671633582329186009230),(1633,93469629595694),(1634,166029410222094),(1635,129207382008013),(1636,202317388120111),(1637,1116978475602010139),(1638,1008889885857423391),(1639,128657893703713),(1640,481935743771074586),(1641,119857237147681),(1642,12765664863547799822362),(1643,876636),(1644,53332488683552),(1646,1450016),(1647,12618090910408099020822),(1648,123159932780577),(1649,12415533088),(1650,114905475416096),(1651,554663030772336848386302148639),(1652,371),(1653,63779392733234),(1654,1585388571379499040),(1655,6979977264),(1656,21475098641),(1657,343),(1658,63228495937586),(1659,517946396499173398),(1660,1288077324264357913),(1661,47834259308566),(1662,391843406298734618),(1663,8701861847966236941350088009269262),(1664,10551893420373029634070),(1665,199018785882147),(1666,335),(1667,1515552),(1668,68009641239055374371422353),(1669,1585320401255989280),(1670,83015275634714),(1671,8117288054694580789388),(1672,121510598287392),(1675,8486322025807343861928),(1676,1585320401322639377),(1677,1585320401054588960),(1678,114905475383328),(1679,17594266632206),(1680,8670960626971792859293),(1681,53332421509152),(1682,1026924631440031901),(1683,856727655831627959765636988954),(1684,7018293144695921571928420030791706),(1685,10552357294983006568462),(1686,123314123386405015691821122),(1687,1058448728514576535),(1688,53331682918429),(1689,262161),(1690,463919145969901590),(1691,8412710712440176369806),(1692,175925618794525),(1693,3221479441),(1694,73449143452635238231269527),(1695,3221479453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204a030c11b0e91 0x3344fc85bb15be 0x2ce1f9800080d7 0x29c44c08b6d1022) (w 0x190c476806b0f76 0x3ac5a585bf0d4a 0x1ae03f807b00fa 0xfcc05ac90f0001)) (q (w 0x8944d28268816f 0x134c05b87bb108a 0x310205bc5bf0c5a 0x11cc2aa80b988f6) (w 0x9ec3fe81650bf2 0x42406982c504fa 0x27e45c780d710e6 0x202c3ba87cf044a))) (q (q (w 0x265c5b240bb8c5a 0x540638427145a 0x2ed415d8161196a 0x2ac05d87bb0562) (w 0x45c09d81210e42 0x25c406852b016e 0x1fc039807b00fa 0x19f42df806b0e7a)) (q (w 0x203a035c8130db2 0x204c0b084df0bee 0x2d2c26e8a5d011e 0x2604299858d08f6) (w 0x1b4c0e981a30d46 0x1f440682b1056e 0x1b7c35c807f00f6 0x2fbc40886a511da)))) (q (q (q (w 0x27e406b875a811f 0x11cc52e87fd1026 0x3104351847b0b1a 0x2fbc408807f00f6) (w 0x1c0c09e8720816f 0xb2410a8b4b04fe 0x23c08b82cb1302 0x1ec40880b70f76)) (q (w 0x23b42df864300fe 0x225460f40b78d4a 0x9bc3ad80ef00d6 0x257c163816304f2) (w 0x83448786430c32 0xfcc0d180010b7e 0x1fc03d807d056e 0x2fa400f85f88177))) (q (q (w 0x1ff406b81150542 0x11ec2aa847302a6 0x16242c685bb0b72 0x9f413d875b00d6) (w 0x25c40587750f9e 0x14ac03f807b00fa 0x23b42df85dd1122 0x1ae05d87bb0d4a)) (q (w 0x6ec23d82bd01fd 0x165c0ff85bb14e2 0x8342c480010b1a 0x45c0b18813040e) (w 0xb241338b8f058e 0x1ec03e809700d6 0x18b4321807f00e6 0x1eec35288ed0b7e))))) (q (q (q (q (w 0x10c2e8406b8176 0x84c4be81530fc2 0x134c54387fd0422 0x48406b80d30596) (w 0x1c843ad850319f2 0x1ac3d280a9015e 0x1eec2df86431122 0x202c3ba87cf0176)) (q (w 0x1ae03f807b012e 0x211c23d84730ff9 0x2ed40b040bb9882 0x74c0a48145185a) (w 0xac415b86d3011e 0x224401880bb0f76 0x1d6c09085bf09a6 0x2dc3d280a90e42))) (q (q (w 0x25c406806b17de 0x170c03f807b00fa 0x23e51485be80d7 0x215a05bc0210b89) (w 0x14c43eb40bb844a 0x119a068c2d105aa 0xfa41e840f1878a 0x164a082c4170832)) (q (w 0x1b5c62085b907ea 0x1764517419790ce 0x76661a88a283a3 0x30620edc10d053d) (w 0x76c42f85c70f12 0x76e2df85dd0c4e 0x108a0fcc54d174d 0x1b5449b42958862)))) (q (q (q (w 0x7445b6437581ce 0xfee09e8b3a83a3 0x6fc100818d1125 0x2bfc2758af4831b) (w 0x6340df8219009a 0x30419389948807 0x38407d4327817a 0xa2c1438c66880b)) (q (w 0x112e02383848863 0x12ae103820d14ad 0x12de05285f11155 0x1b0226bc12513b9) (w 0x4843ad4555873e 0x203a2accc650e42 0x232c60a4585922e 0x19c43aa45938596))) (q (q (w 0x10b437745d98ec6 0x33645a784148be3 0x262a30ac13911ca 0x2ccc2b34621841a) (w 0x1ab61778cde8cef 0x2012017c369005d 0x2fbc66446c595a2 0x153e2a78abe8f2b)) (q (w 0x164a409cb490eb5 0x164e3ad8759041a 0x1d8242bc4810fbd 0x32dc40648a3808e) (w 0x1ac2484c90f1197 0x1a409d46b1983a 0x204c5494917822e 0x33aa49ac75b125f)))))) (q (q (q (q (q (w 0x24563b28761122a 0x32aa4cac1bf0a81 0x120424842318462 0xa340bb8ab0933b) (w 0x27161888c06934b 0x27760c7893d02c1 0x28162698bc310bd 0x28a6184830d0ac9)) (q (w 0x134c36b8aa50ec5 0xd8c1c84aa590ce 0x32407e43638726 0x217c44d86369567) (w 0x2afe02683909137 0x9da525c2ff1495 0x8ec52e8bb313ba 0x20c56989b103a6))) (q (q (w 0x1fb42d38acf977a 0x74c4244ad18fca 0x32fc3aa4adf9706 0x41068611111a) (w 0x58c5c181a31a7a 0x184611d8ad104e2 0x74c5cc828d0fd9 0x2ac442482511706)) (q (w 0x21da308c611135e 0x26c40e989dd16ea 0x21de128818f0476 0x21f447f851312a5) (w 0x94c5ba857f12de 0x9dc43b80e7031e 0x2b3c2d386c305be 0x254e11d827109f2)))) (q (q (q (w 0x23fc02783b91399 0x24b439548ff91d6 0x18f42f681110eb2 0x136a4d7c2c90c76) (w 0xc44d7811700c6 0x170c361840112a6 0xaec06480e700ea 0xa5c13c88770c72)) (q (w 0x2b3c1298b750b4e 0x9dc138818f09f2 0xb7c47f40638476 0x24cc2d385c30d86) (w 0x2b34073887d0a26 0x2dd40318ad3172e 0x13e456782530afe 0x8ec13b8271031e))) (q (q (w 0x18e11d827113d6 0x222c02e824f01f9 0x31943ad405d80ca 0x4a466640658b26) (w 0x16842e080650226 0x176c02e8a2b05ba 0xc402781f30c2e 0x70c5d6853d111e)) (q (w 0x34f40b181770002 0x2a405780971562 0x2e0c0d1858d00e6 0x8ec3688adf16ea) (w 0x13e4567825700f6 0x1760318849178e 0x223c51583b9009d 0x13e0e184e70a7a))))) (q (q (q (q (w 0xc401681171549 0x13c66081bf009a 0x16842e182dd05be 0x17413585a70c72) (w 0x2b7c2c682570da2 0x2b3c5c1807b00e6 0x21245e384f9015e 0x8ec3088063012e)) (q (w 0x9dc43b8ad2805b 0x1b8a027c23b04e2 0x31cc274405d89fa 0x271a031c83f07be) (w 0x5046844065850e 0x8ee1b883668387 0x17e202dc14300b5 0xb4c5f3424f829a))) (q (q (w 0x9ae204853684a7 0x80214bc2d318b5 0x6fc4b64367837e 0x15fe19688368a6f) (w 0xe3a2c9c207166d 0x1c7a2fcc83b0f06 0x5cc0004611813a 0x21c46988c828c2f)) (q (w 0x11d446887328c73 0x1b0e22c847b0926 0x134421684810e3d 0x46439046e3894e) (w 0x9fc64c4119823a 0x1e0e64e880e823b 0x20ee23189c90221 0x16f2424c3c508c5)))) (q (q (q (w 0x156c34348779486 0x1c7c04d87a290fb 0x7760ee80fe91ff 0x666578819915fd) (w 0x1d624a9cc250001 0x35c3da48c39186 0x345a4d7c7550fbe 0x8fc2c549c78376)) (q (w 0x2fbc4d149c987c6 0x27363fe87e11022 0x29c2115c2430455 0x2a82080c1170202) (w 0x85437949eb84f6 0x442461c8c31487 0x2ac6494aa597be 0x2b3e42a8b6a959b))) (q (q (w 0x2b4608b8c65002a 0x21ba56fcbb70eb5 0x2ac0434ae38062 0x2c7e17784129627) (w 0x152259bc0a9114d 0x106202ec53f00ba 0x23aa2a4c26911c6 0x1374275857d043a)) (q (w 0x2943b048e38ada 0x85c09d4b3b8f56 0xd5c168860a9687 0xe6c5e94b4f86fe) (w 0x93a5b2c4cf094e 0xa7c14e80230392 0x3b618780ec96db 0x2df610b82191629))))))) (q (q (q (q (q (q (w 0x1dc1528b230179 0x2c6c5c64b8380fa 0x61433484dd070a 0x1d5401881fb0db2) (w 0x1d9a5d3c1a30eae 0x1bc034836f145a 0x1a65be80150ebe 0x1d546448b41174d)) (q (w 0x2b340638069009a 0xadc04480151926 0x1a607083f30ec6 0x2e0c03482930b85) (w 0x1a608b8a71002a 0x2c643ac83cd1951 0xac568834d0eae 0x22407f80fb08f6))) (q (q (w 0x13464f891f0eca 0x45c538875b0ebe 0x308407f429396d2 0x80c0708089031e) (w 0x2df400a806f0ebe 0x45c53880690526 0xa4e2e0876680d3 0xa4c2ac406980d2)) (q (w 0x1d961498a70869b 0x1a61a6815700d1 0x1d940348c4f0ee1 0xd345cb8b14869b) (w 0x1a63b28069189e 0x1e1a1a6c0890809 0x292c3c7440599e6 0x21123b2c23d07c6)))) (q (q (q (w 0x8fc1f947719486 0x1d7c08d87408f1f 0x1b7c46283848e83 0x292e19a83808ebf) (w 0x31e2568c86108c9 0x6b43f44b19973e 0x2df62ed8cfe9683 0x19b25cfc1ad13ad)) (q (w 0x2336c03d0086 0x13844504ba7985a 0x2eb6092870089c3 0x25d9cc450f45) (w 0x46c3b34b6996d2 0x2df463f4bb78e92 0x11c19a86a50db2 0x2eee106856896fb))) (q (q (w 0x134442c842b0919 0x2ef64c480f290b3 0x9f41058beb0b99 0xfc584420b84f6) (w 0xd742984b098356 0x60c2834bc386aa 0x2764377418b8316 0x1bcc382813b0242)) (q (w 0x8f403d88ea8a0f 0x2f1e2738b588e0b 0x1f02548c3d51521 0x1eb25edc7c309be) (w 0xc7c1714b2d965a 0x11ec5494bdf8dd6 0x2fae0188d1e97cf 0x2d9c01182f30c8d))))) (q (q (q (q (w 0xe145e183090796 0x292c2ef84df0972 0x1b7c35c88c5066a 0x136a25cc6d90d12) (w 0x1cba1dac451076a 0x2a2a228c5150b56 0x119a323c3db156a 0x30761e68c1581ae)) (q (w 0x253a60fc3f7017d 0x1fca610c8110b0a 0x13c43ff881f16e2 0x2eb43ac47f389ee) (w 0x2eb62e0813a96e3 0x2ee636c88711771 0x309639481210ecd 0x211a49dc3451275))) (q (q (w 0x307a420c2c91082 0x1fc0274c1f87fa 0x25f24e1c9c30106 0x316e03f8c4580f6) (w 0xef41dd889905c5 0x1d0454d8a71025e 0x1b4458c83f898cb 0xf1423d8083010a)) (q (w 0x334c2108c7b050e 0x1d0426d80ad133e 0x45c54d844118ca 0xbf435d474194e2) (w 0x136c3a082f91662 0x319405681cd0882 0x2b654d8a71022e 0x1d0653885c100c1)))) (q (q (q (w 0x2852639cc2f0001 0x31022d7cc850b5e 0x31e64228a930ac2 0x2d2c53885c10e7a) (w 0x2a8e55186750b82 0x1fc263dc5c114e1 0x33741004c7f89be 0x1d1c25f86a4990b)) (q (w 0x1cf439d8b1913f2 0xa6455187310b82 0x2ac22389b6897f 0x2c6467e87389633) (w 0x2a8c39888430e1e 0x2d2c63c4843897e 0x1cf41f288430192 0x1892421c4bf0b82))) (q (q (w 0x17345028737009a 0x1cb439f82f504f6 0x1cc43a382250e6a 0x111c47946259546) (w 0x26c052870f0a06 0x1cc44218625012e 0x84410982071546 0x854378820d0002)) (q (w 0x29c43958845097e 0x85447844bf8b82 0x320a378c6f10c4b 0x25a403f80790182) (w 0x11ec5958b4b084e 0x320437884d1094e 0x1704538873d028e 0x84c10885228de3)))))) (q (q (q (q (q (w 0x1b044bc86150626 0x41f98745112e 0x29412081a3121e 0x1d1c39c86d1056e) (w 0x2f744b48085065a 0x11ec5958b4b14c2 0x2a8c398873d0e5a 0x2a4c2e08a710e56)) (q (w 0x1ccc2e08a710e7a 0x335c3a243f3897e 0x1bc40268b2509aa 0x25a432b873889ab) (w 0x11ec59584c505ca 0x402684d50722 0x1cac5518731121e 0x1cdc1ca86f114e2))) (q (q (w 0xfcc2e0873d073e 0x2b421f9c4bf0e66 0x1cdc026838f065a 0x1b6c1ca839f1902) (w 0x170439e890f0002 0x324073873b1252 0x17043958a7107e6 0x33ea1f9c4bf0e66)) (q (w 0xe7c54944bf814a 0x81c1068a1289ab 0xfcc13c8a1a8db7 0x12da1f9cc7b0b7e) (w 0x1d2225bc2e50062 0x6745ae43f387e6 0x67c294419d8a2e 0x34141c1419f8652)))) (q (q (q (w 0x1bc62a685328653 0x1e4368893d0181 0x22c368470f8106 0x16e2045c70f010e) (w 0x255c2a0470f8abe 0x1cd62d289d48e5b 0xb8a39bc2150e11 0x26c423473986c6)) (q (w 0xbfc4b387388e7f 0x1a7c2c784e08e73 0xcdc19a85d11246 0x1d1e018836689c3) (w 0x5340a88b670ef5 0x204466887e09087 0x65e366819691e3 0x14cc4398aa10ae2))) (q (q (w 0x1b7c35c854d1586 0x1b3635185bf0bba 0x9920cbcaa1032d 0x87c1648637020e) (w 0x16fc316864304f6 0x1bb406b849484cb 0x194411289730752 0x177455081970d1e)) (q (w 0x994620835b0b7e 0x15c46258566892b 0x2b0c29988730d9a 0x177436f86b9124e) (w 0xd6c35183f50b7e 0x29022b8c54d1882 0x9f41ad85710622 0x249c16386c10ace))))) (q (q (q (q (w 0xfd42df86430dbe 0x15c62a68c410d46 0x104c3f688810a05 0x19a4297856f06fe) (w 0x2420b452f8cfa 0xcf41e785d10706 0x14bc2be894f08b6 0xc34189851f1056)) (q (w 0x208c3ed877f0ca2 0x1ae436c867d0cd2 0xfd435286c70dbe 0x6c42a68c410d46) (w 0x6c6339865f0f8e 0xb5c1b084df0a45 0x1b7c35c85630362 0x15340cb8aa11882))) (q (q (w 0x84c3bf821102a6 0x12543b341b19046 0x89427681b1112e 0x15c436681970ada) (w 0xfd441187db0efe 0x20bc2a68c410d46 0x9943b341b18f8e 0x177a0d8c7c70362)) (q (w 0x2f8a132c485078e 0xc409842d7950e 0x12564878796867b 0x21c423e839b0ca1) (w 0x22fc5b9842f19b2 0x304c24a45238db2 0x16455a80fc892b 0x4f404480bf07f6)))) (q (q (q (w 0x11ec5fc83808a5f 0x15be23c8473065a 0xcb43498ced08dd 0x324088866b0bda) (w 0x17ac076446f8ade 0x1b645038d311932 0x304c422456f8926 0x1a3e1cf8d308cd7)) (q (w 0x442366c29104b1 0x211444882070e8e 0x24c36646ed8b7e 0xe7c20783828d9b) (w 0x92c4754747941e 0x1e5e6098d228497 0x2a8435182491931 0x248e1898bd311e7))) (q (q (w 0x225c3ec8a9310e2 0x20b443386bf1316 0x20b63be881f1826 0x19ac38789ed0d95) (w 0xfbc43386d70c76 0x2a4c3ec848f10e2 0x39c4b6470f9826 0x2f543e284eb037e)) (q (w 0x9ec12187af1762 0x304c0f18c9904f2 0x125429586a5119e 0x15ac0e787c59542) (w 0x2f4c306870f0aca 0x207c3ec877d1782 0x304c54988670d7e 0x1c3e4168797100e)))))))) (q (q (q (q (q (q (q (w 0x14143f58a6d1051 0x1a8432f84e50dc2 0x1f6430787c48fb3 0x1fe42b2856b039e) (w 0x1c3c215830b0626 0x263440f877d091e 0x231443386bf0272 0x2a4c43884270dbe)) (q (w 0x201c416852b1826 0x304c16441cf8f2e 0x1fac55f870a8ad7 0xe5424a839f075a) (w 0x1e5e0bc8ac48e1f 0x15ac3d7827b032d 0x58c284882902f2 0x1c2c172804d0406))) (q (q (w 0x15842b1870f0fd6 0x19ac103839f075a 0x263424a881f0efa 0x73c433863b0272) (w 0xec61d88adc839f 0x20c224acd05164d 0x2bfc69241cf839e 0x19ae0eb8b908ad7)) (q (w 0xaba385c6730209 0x5e40ff8b890cd6 0x16242d389868cd7 0xcb45c584748b4f) (w 0x7fc000470f929e 0x1ebe35980008efb 0x2e220c4cb6f0311 0x85469d47c5843a)))) (q (q (q (w 0x1fae26f89ca8fb3 0x1ca23fcca15039d 0x295453e48078b82 0x2c740e74037806e) (w 0x131c2068462903f 0x11f423f861c881b 0xd8c015868488ff 0x20fc0e743b38766)) (q (w 0x10641e688088d0b 0x20b604d88069053 0x2cfa2c5c58b039d 0x189c14e4831878a) (w 0x13742ba858a907f 0x20c5354957878a 0x25ce0df882f0582 0x38413c80ad1539))) (q (q (w 0x80410387671866 0x73c64a816312e6 0x19ec4158377005a 0x1bb63768766815b) (w 0x24cc51880ad0609 0x176c088803115d6 0x1ec06486ed0db2 0x184280876701ce)) (q (w 0x1ec2056c0e10ece 0x1bb63fd830599fa 0x2b4415867b11d6 0x204070876700c2) (w 0x1d9a056c0c900f6 0x1d9a4b9c0310226 0x261e642803109a6 0x1d9c0ff812519b9))))) (q (q (q (q (w 0x27564b8804d0e1a 0x265c40a861f19b1 0x45c21388550882 0x1fec3948b830186) (w 0x21441280a50136 0x2f439440c380ee 0x176c4b98117023e 0x1dc06182690c56)) (q (w 0x16dc15b821d00fa 0x13438687671646 0x25c4056819102c6 0x30e4ea81730f62) (w 0x278c4c380a50ff5 0xaec3b38d1700c2 0x2145b187b103ae 0xadc572823900fa))) (q (q (w 0x2b606180ad0b6e 0x30e41789f71011 0x30043fd80ad1305 0x73c415808500fa) (w 0x87409c86c915c2 0x47c49b8808823f 0x47e0568085105e 0xbbc3fd846912d1)) (q (w 0x2d8c0c68031070a 0x2654196854b03be 0x1b5c08f8b2f15ea 0x1fb436c88670cd2) (w 0x2b8427580ad1056 0x228208fc5b70466 0x1ae429885df0b6a 0xada0b9c3350dbe)))) (q (q (q (w 0x2ddc2dd411f823e 0x2b941598b630576 0xd4c184864e8323 0xd2c2c783850702) (w 0x23dc49581cf065a 0x3c17b41df83be 0x177c1c284110612 0x77c41780c3066a)) (q (w 0x9f42e681530c92 0x9a413181910492 0x219c334862d0dae 0x208c3ed86d90b7e) (w 0x140405687ed0efe 0xadc10e8809038e 0xaec5bb8b250062 0x7fc0bc87b102c6))) (q (q (w 0x2d8a0c8c2b303ae 0x6fc572818d164a 0x1fec47388aa83bf 0x2143b3888900c2) (w 0x58c0bc807d0f62 0x75c15d819103fe 0xacc08f882516c6 0x6fc15b821d15ca)) (q (w 0x77a0c8c1df0062 0x47c57f821900a2 0x6460df80ad0322 0x1b642ed80610221) (w 0x1d9c064803101c2 0x9b43d841918322 0x77e16488ab04f2 0xa0c0e189d90a5d)))))) (q (q (q (q (q (w 0x176c0ef8061184a 0x219c36c81fb0c76 0x21403c87fb056e 0x14449b8c8907c2) (w 0x1d9c412803101ce 0xe8c06141c38322 0x70c0c887ed0062 0x7fe57081ce83bf)) (q (w 0x68c08f856b0b6d 0x184070854d1346 0xab21d1c767104a 0x2d8c03082330572) (w 0x1d9c0fb82170432 0x1fb41d1882e83ef 0x7dc0c881c31012 0x73a0efc1df0e1a))) (q (q (w 0x140425c81f79652 0x177c20887fb05ee 0x25c3bf88230fb6 0x1b7c4628385001e) (w 0x1872156c7ed066a 0x1954156835b090a 0x3c06a85c50ba6 0x176c1c281110612)) (q (w 0x1b7c36c84d3118a 0x1dfc41187db0186 0x1fb44178809066a 0x64401881c303be) (w 0x2a643c640c38ece 0x8fc5ac85871372 0x1c340928cf08323 0x1d9c433863b009a)))) (q (q (q (w 0xd9c00040c38186 0x77e63d8bb68387 0x1c1a156c0471a3d 0x48437742f7824a) (w 0x49438843678de6 0x1c0209ac367026a 0x20ea1b3c7590fb2 0x11c19443a3819e)) (q (w 0x11a606b829e8653 0x1b844328359116d 0x8402185d30cbe 0x1b64334837f0706) (w 0x35419b84668973 0x14be52d8380866f 0x2db22b5c2b916e9 0x187e0c3822504f6))) (q (q (w 0x73a315c8f7039d 0x8dc0e743df87be 0x165e2cb81ce846f 0x73a2ccc599039d) (w 0x16240e745878b0e 0x139e27381ce8b13 0x13b211fc23f039d 0xf540e744ed8ada)) (q (w 0xf661ec81ce87ab 0x73a1eec3dd039d 0xf8c0e743e587ca 0x16762b6859c87c7) (w 0x73a2cac595039d 0x26240e7423d847a 0x13ae2b684ea8c9f 0x73a32ac9bb039d))))) (q (q (q (q (w 0x214c0e7471194f2 0x20ee4dc81ce8ff7 0x73a429ca7b039d 0x2b6c0e7416d82da) (w 0x188e31181ce916f 0x73a47bca51039d 0x15b42cf492b95fa 0x25ce57d81ce8b3f)) (q (w 0x73a355c56d0d55 0x1e340e7498395d2 0x261e58881ce8f1b 0x73a4c4cb17039d) (w 0x2d440e749b99642 0x275655881ce9377 0x73a4f6cb6f039d 0x26dc0e748b99172))) (q (q (w 0x221644281ce936f 0x73a4fbca5d039d 0x2fc40e749b5936a 0x28565ee81ce940b) (w 0x73a446c88d039d 0x2a5c0e747dd8fba 0x28c665c81ce9437 0x73a520cb59039d)) (q (w 0x247c0e740f381e6 0x220e44181ce923f 0x73a528cc5d039d 0x20cc0e74235846a) (w 0x24e649c81ce9067 0x73a4d8c9b1039d 0x28f40e74a5b9916 0x29762b68ac0947b)))) (q (q (q (w 0x100a389c713039d 0x2b4c0e744038ada 0x29e62b68d2694d7 0x73a016c02d039d) (w 0x24b40e749a5934a 0x13e02781ce925b 0x2452031c063039d 0x23bc0e749158ada)) (q (w 0x29ee56c81ce91df 0x73a543ccbd039d 0x2ef40e74a8f951e 0x1d963b281ce952f) (w 0x73a4e4c9c9039d 0x15b43f94a9d978e 0x11c623881ce8fe7 0x73a3c7c78f039d))) (q (q (w 0x1c140e74a919522 0x16be2d781ce8e0b 0x2ee24e1c9c3039d 0x1cd40e7456d8ada) (w 0x2a8e5f981ce8e6b 0x73a2d3c5a7039d 0x19140e741898312 0x6460c881ce8c8b)) (q (w 0x32920e7c231039d 0x11546014231906a 0x2ac62448cd0906b 0x1e7a55fc4270b65) (w 0x137c2964ac19346 0x1f9c3f4852d8dbe 0x2b0656087ac9587 0x2b4604b88eb0fdd))))))) (q (q (q (q (q (q (w 0x2b4e3e182c10f81 0x27162b489c50acd 0x336256cc3a916fd 0x283c3da4adb88f6) (w 0x10c08a4ae18f76 0x281e0998a0695d3 0x1ec257dc731084e 0x2bee57d87a5087e)) (q (w 0x1d3a57ec453013d 0xf1423980c910be 0x114c38a812b082a 0x1e8c3d484490932) (w 0x109c36c867d0f0e 0x4ae3988afb0a06 0x4ac224ca070f49 0x1122095c731084e))) (q (q (w 0x4ac57e8731084e 0x1ec2095c7b115f6 0x1c7430a44498b82 0xda455e44538a06) (w 0x2d1403c80fd0f62 0x4ac07287a916f6 0x1c54091845315b6 0x39422487a5084e)) (q (w 0xda468744538256 0x28b422a849f1476 0x1ea407284530f62 0x8464d43698256) (w 0x112409487a488a7 0x11243d284271286 0x1d3c1b487a30e9e 0x3dc59a84da86d3)))) (q (q (q (w 0x11240774095812a 0x3de0eb82bc81df 0x299c015806701d1 0x25405f4067802e) (w 0x162204ac02b13b2 0x27c26940e9843a 0x12660778c9888ab 0x1c7604b8c77013d)) (q (w 0x281e2f68661006d 0x1bda557c49b155d 0x68c36d4adb8fb2 0x2bf624d862295f7) (w 0x2f12503ca07147d 0x3bc63a4a3f89ce 0xc44744b118b7e 0x2c6601a88e8962f))) (q (q (w 0x1a14520807d1109 0x1e0258ec7a90d0b 0x130401886050d66 0xd0c1a3879f00c6) (w 0xb9418c840105c6 0x1d3c21289b70b12 0x32450a807b0102 0x3bc4418473065a)) (q (w 0x3a2031c3df0f52 0x1e6c45e829f0b1a 0x2a5c06488b701de 0x177423d83df15ae) (w 0x10f43d28d1b0d36 0x109c3cf87a900c6 0x3bc0c040e981de 0x110c21e87a508f6))))) (q (q (q (q (w 0x3a63d4806301d2 0x11ac44280971a55 0x1e94267869b1122 0x109c07787a9087a) (w 0x606018806308f6 0x193c06481110e9d 0x20e469b80310302 0x1e94267869b1122)) (q (w 0x109c07787a9087a 0x3a6074806308f6 0xf7c3738c4509d1 0x3a607489b7163a) (w 0x18c23d80ef09a9 0x1e92031c0e90f3e 0x18e03180e98892 0x2a4c33488650c15))) (q (q (w 0x21c4214842b0db2 0x1164077879d0f4e 0x14ac1cf80630a06 0x283c074418181d2) (w 0x18c281840f01de 0x2c443c040e98302 0xb8c1fb8a8a8303 0x336423d812b0f52)) (q (w 0x3bc21384490f4a 0x14b452385308633 0x15343d687ab165a 0xc1c300861d0cb2) (w 0x1eb43cf879d0f4e 0x1e7c5ef831909da 0x1a9435a887106b6 0x1e8c66c848b0f52)))) (q (q (q (w 0x109c22487a51286 0x3bc438839f01de 0xc6622487a5084e 0x10061e483f51141) (w 0x1ec221ec3cd10d9 0x3bc50743198632 0x303a235c79f0887 0x524235884d0686)) (q (w 0x11243d280ef084e 0x21c20a4c1810632 0x1e940778427075a 0x52409e86f70892) (w 0x110a0a4c3690256 0x28c4e84369884e 0xeac20b81110ca2 0x1bdc17280310916))) (q (q (w 0xd0c426838b071e 0x1dac3d383690f3e 0x1d3c0c083530f3a 0x336418c81490f36) (w 0x1b642ed813911ca 0x3bc2818871072a 0xda622487a5084e 0x3c30e80b71935)) (q (w 0x76423e80d70612 0xda43d1826b080a 0x1a9443888e511fa 0x109c2818cd90272) (w 0x3bc3ce876b0f4e 0xc641a984490f4a 0x2de0a4879b0e9e 0x212c2ba81850f59)))))) (q (q (q (q (q (w 0x1bdc3cf82a308ce 0xcc01e801f0042 0x1a9447e88cf01ae 0xce07781d90062) (w 0x171429183a70b01 0x11f404c80330ba6 0x336443881d910c6 0x3bc3ce876b0f4e)) (q (w 0xc6422487a5084e 0x1e6c3a7818103c6 0x2dc22387150292 0x1e8c071812a8067) (w 0xd0c42640998066 0x5260778a0f0f3e 0x1e7c1a18abb0715 0x2640a486f70742))) (q (q (w 0x1e8c24f8871072a 0x3bc21380b70066 0xc6422487a50256 0x582019c7b10302) (w 0x283c3d24099944e 0x1e9205bc0ef0f3e 0x17c4381412b9286 0x60619a88088293)) (q (w 0x6da151c32d06fd 0x170441241b78396 0xda60b18c688633 0xe9e23d83e108e5) (w 0x136a1d5c2791135 0x2144104443872a 0x232c422446b91de 0xc6446544c18632)))) (q (q (q (w 0x410684c089ab 0x12044658c788983 0x31e2291c319101a 0xc6440684d5074e) (w 0x29bc13c8a62874f 0x1ea410e86dd0e46 0xe9c06489f90c6e 0x18ec18c880d0b86)) (q (w 0x148c40087bf10ce 0x23cc4f88bd2874f 0x1f4c3bb84ef0a9a 0x1f92291c319101a) (w 0x2074529805d0f26 0xb2c24088010a46 0x203417084f918f2 0x56436c86690632))) (q (q (w 0xe9c2ff88cb02be 0x2064433863b0d7e 0x57c0ae81590632 0x13e40ae8c6280bb) (w 0x1efc5e8887285c3 0x1ea411284f902ba 0x13ec27c82e11176 0x129a170c05d0f7e)) (q (w 0x135456c8279157e 0x58c112857104c6 0x13e445d85170f52 0x1ddc27d84ef09fe) (w 0x1b6445f805d0fa6 0x1a8c2c8848b104a 0x207466b85bf0c5a 0xc6440687bf05c2))))) (q (q (q (q (w 0x19c202ec46b0982 0x15545078b0b1246 0x20343e9877709de 0xb8643386bf0632) (w 0x219c35f85231089 0xb843f2896719ae 0x2c544c888bf09aa 0x20340ae815f02b2)) (q (w 0x13e44ca881d0632 0xb86260805d09fa 0x2b645508d2d10e1 0x13bc64c88450492) (w 0xb842ff87d30eee 0x5740ac848f0916 0x232c18c880d02be 0x13e44ca881d0d46))) (q (q (w 0x17618c805d09fa 0xc6402e89090001 0x16cc56c8ce280bb 0x109c5b1842913e6) (w 0x3364549863b0dae 0x13ec27784ff10ce 0xc6440687d30eee 0x57c0ae82e10bfe)) (q (w 0xc64465805d02b2 0x5661078b1880bb 0x15a20aec8751185 0xee4512415f872a) (w 0x225c1d6875a841f 0x1342170c7630de6 0xe4a18cc7031872 0xc449943a7865a)))) (q (q (q (w 0x130613c826e88d7 0xeb44c586970c65 0x107421d888689ab 0x2a642c4441d80ba) (w 0xb8e02e82e28877 0x22ca277c05d10a9 0x17446d44f980ba 0x13f602e89de89f7)) (q (w 0x1c4227fc05d13b1 0x1740b0452380ba 0x15d602e8abc82c3 0x2ad22f8c05d1071) (w 0x17451645ff80ba 0x196602e86b68c0b 0x222231fc05d0c7d 0x1744c1467180ba))) (q (q (w 0x1ade02e8b348d2f 0x8b236ec05d11a5 0x1745c0422d80ba 0x1c4602e88848dcf) (w 0x28c238ac05d1475 0x1744cd472380ba 0x8d602e82348eef 0x267a3c0c05d1065)) (q (w 0x174533479380ba 0x1efe02e8cb48f53 0x28f23e9c05d1855 0x1745d747e580ba) (w 0x203602e8d249003 0x16a40ec05d1a6d 0x17462f405b80ba 0xc9e02e83269043))))))))) (q (q (q (q (q (q (q (q (w 0x2772412c05d1115 0x1742fc483380ba 0x20e602e8b028bf3 0x191a42ac05d1975) (w 0x17453f464780ba 0x19e02e806690db 0x2b3a04ac05d0129 0x174342487580ba)) (q (w 0x17602e80988d0b 0x33ec1f48a3707a1 0x7402182ef1a6a 0x2f2204cc4d310be) (w 0x335c64c884507ea 0x14bc1c143d18d46 0x14be52182ca87eb 0x2822441c0690275))) (q (q (w 0x1f2a442c7cb014a 0xb2a443c753097e 0x258a30fc2c90c3e 0x112a444c2d305aa) (w 0xb4460a488b9a0a 0x33a4444489b85a6 0xb44167888a9113 0x13e404b84b49117)) (q (w 0x13e6430889a896b 0x226c3a948618ea6 0x222644487b29137 0x22ce16a82cf12a9) (w 0x199a192c3250dbd 0x111c21f87190ab2 0x221445987d514da 0x222c472898d0f92)))) (q (q (q (w 0x1d4c433863b0272 0x1d4a333c7db0f0a 0x10fc5364885910a 0x22ce62d89b69117) (w 0x22cc45dc4f90f99 0x2ce43c748b38f66 0x2722459c6671166 0x1a1445d48bd89d2)) (q (w 0x22ee27488bd0f66 0x276c48848b39166 0x1e3c11f80830b12 0x49a45ec667037e) (w 0x10fc43387cf0d26 0xb8c56a87db0df6 0x199c03d842505f2 0xf8c45988bb084e))) (q (q (w 0x1f3437583e312fa 0x22ec45e87b309f2 0xb3c44387531166 0x153c0c244f985a6) (w 0x8845e287d701a2 0x1ae4282857d0a42 0x4e436f898d0d92 0xb5416882cf0532)) (q (w 0x78c16980050fa2 0x13e427588890cce 0x17043e740058faa 0x2314068c8370fb6) (w 0x1f2416882cf0dbe 0xc943eb4005800a 0x1b6433e8884864b 0x1d4c091873e89f3))))) (q (q (q (q (w 0x1c643e687cf0f66 0x10744ac87771a5e 0x176c333898f0cb2 0x19ec17f8a6d0db2) (w 0x297a091c00509f2 0x1bec09387cf0762 0x199c091804d0ea6 0x109c17f86d9117e)) (q (w 0x48e00284f914da 0x1c64018886f0ea5 0x10fc22383630f9e 0x48c276872f10da) (w 0x1427c8a6d05fe 0x1f5a091c6d90bb6 0x17043ed43b1929e 0x48c06887c8883b))) (q (q (w 0x1b6433482d1059e 0x1f34342888481a3 0x1b64344867d1136 0x34451f87b309ce) (w 0xb441928667000a 0x139c50d400585aa 0x20da068c0050f3a 0x8f42fd41239a0a)) (q (w 0x10b43ed8719064b 0x33ec47280970826 0x1f3c16982cf0272 0x1f2c002879d083a) (w 0x1435d879c885b 0xec221fc377085a 0x1ad416a843f01a2 0x10743e788370cc6)))) (q (q (q (w 0x12d2068c2cf05a2 0x133a1d8c47b072a 0x1fe42f684270d26 0xec41b680310222) (w 0x11ec06487530252 0x143ce887f12fa 0x10b41ef841d0f9e 0x1f243b280d10f92)) (q (w 0x143ce842d01a2 0xec643087b281a3 0xb42e081230f9d 0x143ce82d1059e) (w 0x3443e683b10fb6 0xb4c16a8cf481a3 0x263444f40d181a2 0x3460688139043a))) (q (q (w 0x1f3c3a981291089 0x7a410187848247 0x142c0b18123040e 0x4e4269898d0062) (w 0x1d4c09482d5059e 0x34404b87d50f9e 0x1e7416a82cf0faa 0x190c55540d1800a)) (q (w 0x1d4c09481238b7e 0x3443e780050f3a 0xd1c27e8472800b 0x29b42f888d481a3) (w 0xb342c9811283d3 0x12167c6431122 0x7ec1c84005883a 0x5b41a589bf0a82)))))) (q (q (q (q (q (w 0x16a416d82dd11ee 0x1fec0c985c10a52 0x64e2738919103e 0x26e2168c2db11ed) (w 0x270c0e0823d02b6 0x207c0c9817909ce 0x8f441d415b8b82 0x2c144df816c85a7)) (q (w 0xb4c2e0815b0c56 0xd2a0adc4e70326 0x2c144da82e305f6 0x1d320c9c15b09ce) (w 0x156c5c2820102aa 0x18ac11e834b0712 0xb740ad8b05136a 0x170427381931076))) (q (q (w 0xbec1a282e28327 0x148c1f183008403 0x1a1c16d82d38b82 0x214c0ad84e70402) (w 0x58402e8af08403 0x8f411b89490382 0x1a1c1c4823f0b82 0x80416e82df1076)) (q (w 0x64c0ad84e710a6 0x14ec16f88f680bb 0x56a100c19300ba 0xb420adc20105a6) (w 0xb460c9805d0a76 0x5ec0ab85c10b41 0xb8c0fd893b1386 0x56c2fc84e702da)))) (q (q (q (w 0x64c02e853b05a2 0x149c2d0415b8402 0x1f945ae417b82ae 0x56c0b6851702f6) (w 0x64c02e81d50402 0x354088405d89ce 0x15ac11a415b807a 0xc3401286fe82db)) (q (w 0x2f8447d8aa5001e 0x141cf804715ee 0x27840eb821a801f 0x64e427811082f7) (w 0x242a0eac49b09b5 0x6340bf41d7828a 0x228c5cd417f9126 0x2c9457281608403))) (q (q (w 0x193a10dc1bf031a 0xf5c04642d18692 0xb4e0aa89c6811b 0x216ac2530829) (w 0x7411542cf859e 0x194c45582691756 0x8ae00288910c5a 0xd2e3ad87d90e05)) (q (w 0x250c37183ad0291 0xb8a1d8c8670d26 0xf8c21043d7960a 0x21c424188e0883b) (w 0x2a44291442d99b2 0x1cd221fc4e707c6 0x10fe21f841d07c6 0x14022803f0b89))))) (q (q (q (q (w 0x740068a64896b 0x134c42f8cfb0856 0x13e600283cd080a 0x52c0a88c4d0ef1) (w 0x14863a384d289fb 0x11fa1d5c3ab1931 0x176c1cd815b177e 0x1436c887119b2)) (q (w 0x11fc18584948a47 0x2832262c005098a 0x32410d4529800a 0x14ee45586530062) (w 0x22022a7c3e908c1 0x3022b5ca6d088e 0x110409f8b6b0336 0x6f42db413f8112))) (q (q (w 0x100c028419b8576 0xdec438418d831a 0x5ac2e84403943a 0x29429c826906e6) (w 0x12dc4de4373800a 0x48417a44b790aa 0x9a217ac27f0136 0x81c0384593814a)) (q (w 0x19c04a4071872a 0x331c1ed82e2812b 0xfd22d0c5ff08e6 0x16a61ca86d90cd2) (w 0x16c037806700d9 0x3434138405b8772 0x6418e81cc80cf 0x2ac037cb6b027e)))) (q (q (q (w 0xc960548324839b 0x172a2f8c0051169 0x1400345cb800a 0x174600285d0800f) (w 0x28022e9c0050ba5 0x1430e45f9800a 0x187600286508bf7 0x17122fec0050bf9)) (q (w 0x142e445c5800a 0x18ae00287688b93 0x2ae2327c0050d95 0x143054651800a) (w 0x198e002868c8c17 0x2922333c00510f1 0x144e84687800a 0x1b2e0028aa88d1b))) (q (q (w 0x12f2375c0051781 0x145e944bd800a 0x12ce00284b28df7 0x2efa37fc00517d1) (w 0x143134719800a 0x1cbe00287888c4f 0x37a246c0050919 0x1406540df800a)) (q (w 0x1cd60028c1a8197 0x10ba06dc00501b5 0x140b2442f800a 0x1cfe002894082cb) (w 0xeba0edc00503b5 0x145fa43af800a 0x1d360028d2c8e8f 0x16021cec0050739))))))) (q (q (q (q (q (q (w 0x1456c4581800a 0x3b600280ec8ea7 0x21623b4c00516c9 0x142b84777800a) (w 0xb5e00282d68ae3 0x15ba270c00509c1 0x1441f456f800a 0x11fe002847e8f0b)) (q (w 0x26225cc0050971 0x3844d84005800a 0x410382028133 0x46608c8ce68f13) (w 0x1c323cec0cd13ad 0x307a3d9c845042a 0xfde1fb83fd13ce 0xff63d28d190ded))) (q (q (w 0x12dc455839510b9 0x1d6c698872a896f 0x1f2e1ef84728f93 0x2d9c29881cb0d95) (w 0x21943a647cd866a 0xc241ad82528f9f 0x100e20184d284a7 0x1f460c381c9156d)) (q (w 0x227a3eac6ad0e69 0x8f43ebca0509ba 0xa74011829e8fb7 0x18dc12f885e853f) (w 0x196632c85028ff3 0x3ba40fc5c50b99 0x11ec646483b93f2 0x11be1cf846e907f)))) (q (q (q (w 0xb022b7c56f1089 0xbbc3af484f82c6 0x214e1898c068ebf 0x3b2125c24b114d) (w 0x2a4c3fa88450bd6 0xe12076c99119b2 0x11fa2f5c04305e6 0xe04006830b0b8a)) (q (w 0x21660ad845d06fe 0x25f242ec2ad0001 0x1622430c3e101c6 0x23a43cc2370b2e) (w 0xbf4171408f9332 0x1bae375815290ff 0x80c10281951041 0x17fc00b88748407))) (q (q (w 0x9340ee4885893e 0xf84589888501fe 0x29c42ac81170112 0x3fe53880e30276) (w 0xf8454d84411341 0x221624d8a8a849b 0x3fe07f83e1049a 0x18641c1807103e1)) (q (w 0x1c636c85bf0cd2 0x201a126c825071d 0x1d4409086b71132 0xb145ec8960910f) (w 0x2eec2b48001040e 0x17042a281b09113 0xa740d188890a96 0x16fc35f862d0bba))))) (q (q (q (q (w 0x221c1ca822510ce 0x1adc52f8920910f 0x16640ee48898776 0x1f42c4809100f6) (w 0x1adc52f83d50842 0xeec07f811701e6 0x221c077409198ca 0x3fc5aa80911112)) (q (w 0x2dac09f89aa8123 0x3ce22081170156 0x4fe08181250e11 0x3ce09a80f3025d) (w 0xdbc68740918122 0x111c141436f86d6 0x15621eac5590777 0xdba2ccc0910156))) (q (q (w 0x166421083bf0106 0xc5c5388559022e 0xf521b7c09107aa 0x2ac21143d58122) (w 0x2442ac836f07aa 0x209444c85588123 0x3ca1b7c0910276 0x2461b780910772)) (q (w 0x3ce4c282f914e5 0x110417cc4db0f52 0x45c09a813b025e 0xa4c3d4874086df) (w 0x24408b84db01e6 0xf56026800081e7 0x26a2079c0f30505 0x258420e45999432)))) (q (q (q (w 0x304077827902d2 0x45c05580890b32 0x11042e1441d8002 0x55415e40f381e6) (w 0x2be4026817b02ae 0xb6c251802b0766 0x5ec52f82f882f7 0xdbc07985591536)) (q (w 0x27da079c091022e 0xc7443a417b9532 0x2d1c16d8b3114ea 0x3fc08b844109b6) (w 0x170c61280f30122 0xb8c0418c468123 0x2ac04488990842 0x16fc316841c81e7))) (q (q (w 0xc0c0798365109a 0x226421183fb05c6 0x1e0c22380ab0112 0x1564538813b11f2) (w 0x24608b80910b82 0x74c2ef8545199d 0x20c07d825102c2 0x10840608015078a)) (q (w 0x224055811716d6 0xeec3d080ff19c2 0xac1b8836503d2 0x24444c87a905c6) (w 0x11141fd409188f6 0x3cc22083ba81ff 0x2ac08b80ff0122 0x110403740918112)))))) (q (q (q (q (q (w 0x2ac08b80910276 0x1704612406f83be 0x1bc079c5590123 0x24c15c80fa80df) (w 0xa415d834c8127 0x29c42ac806f022e 0x6543e940fb8276 0x3f40b08015159a)) (q (w 0x38405580890126 0x29c42ac806f022e 0x232049c0fb0276 0x5417181610466) (w 0x384055808907f6 0x24c01584ef10ea 0x1564538813b01f6 0x1ea200ac06f022e))) (q (q (w 0x136c05f808b002e 0x1adc041808500f2 0x45c05588990842 0x1be00a844100de) (w 0x110403781cd025d 0x52037c015022e 0x1d9a00ac06f0122 0xa72037c70d024a)) (q (w 0x173410581a504ba 0x9f413d8165096a 0xfe2045c619058a 0xd02046c85f155a) (w 0x129a048c5cb0cba 0x1bec3a684170612 0x10c3464093891e 0xc46088268817f)))) (q (q (q (w 0x3ee2df84d30c5a 0x3fe005800d0581 0x59601180250309 0x1ff20c2c22504d1) (w 0x18aa0cac73b048e 0x6e400041cd881e 0x74e59280008373 0x200a123c5830001)) (q (w 0x255a128c773000a 0x305c13482bd843a 0xaf467d42f982d2 0xd063c388088607) (w 0x21a6c53b0001 0xaec11a421b8436 0x12ec3f6416d82da 0xd96404882f0ece))) (q (q (w 0xb521b7ca3f0001 0xc24006801d06b6 0x217c2698cd90cfa 0x15b43fe86d9143a) (w 0xb5620287730ffe 0x21c43f1876f04a5 0x74006840319b2 0x19f420a885f09a6)) (q (w 0x19f43f084170db2 0x203a129c6d91a6a 0x94e12987e70806 0x11fa1b8c00d0b01) (w 0x1e2c184843d0c92 0x1b6466c88710cfa 0xeee33785fa8613 0x28721fdcbef0b71))))) (q (q (q (q (w 0x1d7a129c253171a 0xa5c01e8111004a 0x2314432839b163e 0x21c4051889111ca) (w 0x16fc09c86df19b2 0x21cdc2ef1a6a 0x1744303440f965e 0xf343dc416f82de)) (q (w 0x105e2bc8577044a 0x312220ec8510ff9 0x23941a042918522 0x61605281848683) (w 0xe7c17788650ca1 0x11fc68c443d9616 0x31e2222c5c50b02 0x28c2e9447f9026))) (q (q (w 0xc2427c89b30e9a 0x11de23d84768613 0x2943b5839b0f3d 0x13e2251c0a50f4e) (w 0x1d843bc88031676 0x14ee50787e689df 0x15b60e687cf1615 0x17ea129c4a304a5)) (q (w 0x10c28285c509e6 0x219419c8b0709be 0xbbc372839f087a 0x5ca251c4fd1616) (w 0x244c3ac8763079a 0x18ec30f41738eae 0x160e35288cf10ce 0x16663d684bb0f45)))) (q (q (q (w 0x136a2efc90f0b05 0x33ec2138107107e 0x1b6433e81170f16 0x114c0ec4607879a) (w 0x1e943cd8bb30612 0x1b1c65386d90d12 0x1072184c3cd0d4a 0xc24052865309f2)) (q (w 0x176c36387f3194e 0x140c1e686d90d4a 0x114e3298d288613 0x204227cc203114d) (w 0x1dd4405861f87a2 0x19461e888048c93 0x335a10bc21705a5 0x51c4a3465d9026))) (q (q (w 0x1cee1478bd48cdf 0x1eb23abcc090f91 0x1de63d3876b07a2 0x2a7a3c3c1970ae1) (w 0xf9411e80a901c6 0x294074879e8f93 0x20ac00287ec81d3 0x7343a647cf8efe)) (q (w 0x13942e986a0839b 0x1f4e1628baa89cb 0x92e0bc824b09f1 0x13e6549837908c9) (w 0x44404b80310495 0x20fe36c85db10be 0x20bc29187190989 0x176c0ad88230f62)))))))) (q (q (q (q (q (q (q (w 0x120427c45238db2 0x13e636c85db0222 0x26d201bc427006d 0x275c0d1885195e6) (w 0x129604b84a490eb 0x210423482790f89 0x129442385ef119e 0x10fc28144a581ae)) (q (w 0x221fc097014a 0x21723e2c9e5094a 0x2252c0d7094a 0x31e2156c2ad107e) (w 0xe7c691484190ae 0x1c642e648478f76 0x35c4fc87b08e33 0x1b6434484f890bb))) (q (q (w 0x1f143e344f981ae 0x1f1442e87c68f8b 0x14f448347c59012 0x17b45fd824a90bb) (w 0xb340c9863b0062 0x25c139419381ae 0x456f8d0103e2 0xb1431b821d1712)) (q (w 0x224430c812904f2 0x14a467d424b8b7e 0x13744718401012e 0x9ce00a850310f6) (w 0x202c3ba824b18e6 0x20ec2df86430252 0x1b1c2338337065e 0x1b643528c8d0d12)))) (q (q (q (w 0x23e4670841d079a 0x5409485030f42 0xe54303424b8f8a 0x14a400083290803) (w 0x1fb419b848504e6 0x1b1c65386d90d12 0x5428183cd0d4a 0x1b1c23387f306ae)) (q (w 0x1b643528c8d0d12 0x92c3e380d7079a 0x20243e280150a06 0x1f1c06b89f88497) (w 0x1f1412580ef1012 0x9ce14187c48497 0x1c341dc865b0c0d 0x1b643448467065a))) (q (q (w 0x35c00a8503079a 0x49412582730f8e 0x58c46e424b8f8a 0x92e125880884e7) (w 0x2162194c4e710f5 0x283c54988910cd2 0xe7c15685bf0db2 0x12943de876d0f76)) (q (w 0x26bc41f80b4855b 0x148a156c809055a 0x2c2c3bf87b1087e 0x2054433869310c6) (w 0x1fb412582ad108e 0x138c4e542ad9012 0x10c41785d30d42 0x56c42187c703b2))))) (q (q (q (q (w 0x1a9435a85bf1122 0xab402e88090fda 0x159a156c24b0a02 0x1962252c4f309ea) (w 0x218c0188097014a 0xab43e387b103b2 0x1a1a156c8090246 0x45be844b05e2)) (q (w 0x1374271887b0d3e 0x153433486b50a62 0x1f0c36c86a5066a 0x1db43da88f900ba) (w 0x92c00a85030a02 0x58c5514523855a 0x11c2df861903e2 0xca43d08001041a))) (q (q (w 0x23aa194c01500ba 0x5e435945ed8152 0x196e11e82768cb3 0x19640188115012e) (w 0xca42df889102f2 0xab4125852301ae 0x25c61f82c68d0f 0x1fa40238d0103e2)) (q (w 0x1a1c000820d173e 0x16fc32186191122 0x92c29180d70652 0x8f42f64329855a) (w 0x41068cac8a47 0x20142df86190a46 0x1ee4670871f00ba 0x48412583290fbe)))) (q (q (q (w 0x17440a4329855a 0x6c407745238496 0x4a419485230bdb 0x1741414329855a) (w 0x1962291c2ad0496 0x2e7c0004659809a 0x4ec20e8ccf0cb2 0xca4156812911f2)) (q (w 0x22740f846878a46 0x1864106823d0152 0x19642df80310002 0x1f1637c871700b6) (w 0x8742c4807f11d5 0x2e7c31b858d0002 0x2dc438480d70d46 0x9e4446483b824a))) (q (q (w 0xe3a41fc727058e 0xc402d83b3069e 0x190c30c883f1152 0xee4000820d0b7e) (w 0x1a1c3e2883b0cb2 0x92c0ef81170a46 0xca41568121024a 0x92c29185ec8497)) (q (w 0x123c268424b855a 0x10bc3b442ad872e 0xca615682810baa 0xd3e0da85d10c19) (w 0x21c44488669006d 0x1c5201bc5bf0db2 0x217443d40d181a2 0xece01880470002)))))) (q (q (q (q (q (w 0x10be41185df0f61 0x1d32291c87b0001 0x10c349868d055a 0x134c201886710be) (w 0xf402181da8807 0x211426982110426 0x208c3bf87b10bdb 0x323c040897c8d0f)) (q (w 0x1da662d817911d6 0x14ac091842f0f8d 0x139c50d824a885f 0x2a7432a47c5885e) (w 0x1a1c3e3465589ce 0x139c342850301d2 0x1fb4125842f0f8a 0x1e4c36e8a8481d3))) (q (q (w 0x170c074834914c2 0xedc1c540e98496 0x17fc530442f85f6 0x29841d982308d0f) (w 0xc5c4e9890502c6 0x136c46b83c10642 0x45c37e85070dbe 0x46c1f9849b024a)) (q (w 0x170c12580e91326 0xef432386b68463 0x3a21d9c4ff09b6 0x126c1d943bd984a) (w 0x45c11883bd0767 0x3a44c9811b07e6 0x33da118c5c30496 0x1bc3e383b3184e)))) (q (q (q (w 0x45c11880ef014a 0x264c08d83f30a06 0x170c12580e9002a 0x46c1f9849b151a) (w 0x8c612580e90b86 0x46c2e18afd07e5 0x3a6118824b01d2 0x27f201bc3a1006d)) (q (w 0x21ca118c4f309ea 0x1fe469c43a1829e 0xece433863b019a 0x18521dec0a10225) (w 0x7b21e0c85f0192 0x2fc42f45078296 0x21ec05a40bf89a6 0x331230ac0e909da))) (q (q (w 0x2d044eb46dd98c2 0x1b746628109008e 0x2f2a36ec5bf0c32 0x21ec00086dd02c6) (w 0x1b7609180e909da 0x48c36e8afd03bd 0x115a36ec24b0b86 0x114427f82fb0c8e)) (q (w 0x126c440879909b6 0x15343844457822e 0x115c1ca83b91776 0x1afc2768741024a) (w 0x185443d800110ce 0x92c2e180e909da 0x2bf43a044578dba 0x170c12584570246))))) (q (q (q (q (w 0x3a40d884488497 0x140a125c24b0b86 0x13441c44578f96 0x1b7647887fc8c2b) (w 0x23c9c0c913ad 0x1ffc2e641fd83fa 0x2bb22e6c0d70e5e 0x246468c1d06ae)) (q (w 0x1f1601e81108f33 0x14ca3e5c4c31029 0x1bea2a8c1a90aa2 0x23cc2a6883b93e2) (w 0x7c004834e907f 0x2e4c0a681e70392 0x1b642ed879d0aae 0x10c5a687ec83cf))) (q (q (w 0x35c16b84d31012 0x2e1c28189c1013a 0x208c1408b6d043a 0x219c31d87c70efe) (w 0x9e40c385bf0bba 0xa06000852b1932 0x25431b847b1565 0x2a4044822313e6)) (q (w 0x50414087290bea 0x79c2c183f30f62 0x1c3448788230a56 0x219c36b863b0fb2) (w 0x21141088c99030e 0x28a428240958f8e 0xd842c7861d0a3e 0x137c66b86a311e6)))) (q (q (q (w 0x1ae404a882f0a9a 0x21142ed89270d4e 0x1dfc41586d90dbe 0x25612587cb1046) (w 0x50631b82230e7d 0x79e1cf88591615 0xa06412890105c5 0xf4109821103b5)) (q (w 0x2d6c23542d7908a 0x11ec547434f8062 0xd8668d8b0b084e 0x11ae3d887f91931) (w 0x275c31b87d11931 0x35c235825b108a 0x25441187c71012 0x263417787da8aaf))) (q (q (w 0x17d642f80970272 0x12044a184270119 0x1cfe2748a1a8e53 0xe141aa80250121) (w 0x3243914091960e 0x434051809086ab 0x19a43f687cf05de 0x1c8e415877f0db2)) (q (w 0x3364549835d0e99 0xc423d85f91882 0x1c8c1a4885508ea 0x34c06484590a56) (w 0x1dfc41186d90bb6 0xd54281873f102a 0x336066874915fa 0xd5627b84f50b71))))))) (q (q (q (q (w 0x155c04a824b0199 0xd5445740cd8f8e 0x61c36b82430392 0x219c64c863713ae) (w 0x96c3e380cd108a 0x1cd426940cd812a 0x324055871086bb 0x1c4664c80630ff2)) (q (w 0xc43f688550361 0x1ec405288ab000a 0x176c22c877f1056 0x309c38885030db2) (w 0x92c06687c71932 0x11ac06480950aae 0x215204ac0cd0f8e 0x22ac066c0c90062))) (q (q (w 0xa0c04a446b8ca6 0x20ac35688088aaf 0x140c08389af0e23 0x1c8e00a86d90cfa) (w 0x181c1f7810b0b51 0xbbc64686ad154e 0x1dfc41588090fda 0x1fcc36c867d0a06)) (q (w 0x16a600a81390d92 0x92c04a85570e46 0xcb41da8a2a8e47 0x323464d83b908f6) (w 0x45c61288090e1a 0x5436c86890a06 0x4941258723025a 0x16f21dac557012a)))) (q (q (q (w 0x335c667846512b6 0x1c8e125882a88cb 0x119c3af8a1f06fd 0x8a42dc473585de) (w 0x33ec2a280a50a96 0xcb419a845b105e 0x219c36b82ef0e6a 0x208c36c86890cd2)) (q (w 0x8a624284870efe 0x1abc27f83451299 0xee402d820f009a 0x22e423d82290fda) (w 0x11a44eb821d0346 0x1f1c612870d025a 0x77c0928503022e 0x17743918557076a))) (q (q (w 0x92c04a80150b7e 0x174c385404d9012 0x176c08a8ae9007a 0x2934239412d8cfa) (w 0x5428180c9020e 0xe7435184b88453 0xf42e983c90ae6 0x176c08a8ae90832)) (q (w 0x298208ac6d90cfa 0x454085875f065a 0x126c17782290c6e 0x20ac3e380610fda) (w 0x116428188230efe 0x5436c867d009a 0x4562ab824b012a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,31738066279019207557824551),(2,2312449737668424247267662166745110),(3,220454363152390),(7,17448186490643560464836796347494694943),(10,1761313),(22,102816619053134),(23,111611974221965),(25,119309226369078),(27,7932536844291819167761),(28,79170139185167),(38,136354073100319),(39,842273745968218226),(43,120960977641626),(45,68009715026031669142495374),(46,1058472921126355058),(48,136349911097375),(49,986406528108871734),(50,12282405017),(51,6789226075715606405146),(52,842269347316768798),(53,15033622624),(55,16644177953),(56,3245544581513081584834207688212494),(69,71950834196086004564417656596814118945),(70,65289926773522866186215450),(71,569520124632220564321810636822),(72,454634856566628982002629350540937854566406),(73,8276094731444385803449840840212502),(74,136351924355103),(76,842273747042017394),(79,117659959230487),(86,1117006519592149162),(89,1058448728715903022),(90,1425440),(91,1008919578443186230),(92,1810540),(93,517946396431958042),(95,123615579906890551083130902),(97,136351992635535),(101,1012721393541430119660534341646),(102,1058466322847064079),(104,581898317464849825274986209434),(109,17530678898132519078674438),(111,27202970916779489044283398),(116,1117021915707818015),(118,247617327702555759281466220570),(119,12214255649),(120,1558361475654434842),(121,1245217),(123,103916332548273),(125,579412159892778200177200848918),(127,517972787932028935),(128,8265132240304329556001),(129,127001244287006),(130,103375628089504463476801558),(135,1288047087694594070),(136,1288047087694594062),(137,1288047087694561294),(138,1117005969768734751),(140,67707889498576275437781023),(142,3691249689),(143,9150620991290315456666),(145,15503646752),(147,1585320401054195729),(149,8264961050187745640480),(150,71282163691516434097740885574375653398),(151,10470162465),(152,409845160357371918),(154,10201727009),(155,123155504037921),(156,420),(157,15033565217),(159,8634116637182481219617),(160,2332742053813671556461868345450522),(164,8264825971336050040848),(169,14905419600110310195234),(172,463901001343295505),(173,10551947481160811274251),(174,981863890113789982),(175,202324166148144),(176,12081004712),(178,58830448975883),(182,68613440133636077340803186),(183,30829305680793253087100934),(184,927841585306673206),(185,70730204191705493173559326),(189,1117009268505239666),(190,126455515504777),(191,8671005645374336917646),(192,1117012561536606283),(194,93695994163116321102151711),(196,614088990132340620360750055538),(197,1612345298024603689),(198,71032435610619940699447411),(200,136354609979506),(201,4685689757391776498417037220249631),(202,8265123215508593377328),(203,4206344092544605233186),(204,1040455770481967273),(205,129205167038621),(206,1117019716349010086),(207,16644907145),(216,136355146842167),(217,10994520702001000833034),(218,10994736874783114616842),(219,10994750418568285085706),(220,102815948431406),(225,1058448728581586990),(226,1053944579802603566),(230,55497297305167872291720338552861769751),(231,824258247879999602),(232,486442091371946016),(233,842268248410013742),(234,8302021240248908120221),(235,554660009269444551059874889864),(236,409860003831472142),(237,136122750940485778154724214206602305159174),(238,66497783078335928956305556),(239,1277985),(240,1941645),(242,777520040665255826518918438959),(243,3925385819705525377156455075451391926396510235),(244,1040453024387555530),(246,166029410254886),(251,1035946125620854898),(252,199025228603434),(254,792727002435403815),(255,102815746965618),(256,69520835506110756309753871),(257,833264898855452814),(261,7870322672225898957079418149060642),(263,8302025743848468324497),(267,8671005642625088069777),(269,1058448727105191982),(275,1378133375436881971),(276,103371275130770030156046363),(277,71946777681972486200700469567958466566),(278,6899906535768945041562),(280,202316918300751),(282,6936818041063652671602),(283,12148170866),(285,15906595021),(286,12282388594),(287,12550824050),(291,1121523314097201198),(293,136354945515551),(294,954876934013198478),(295,262473513392659557448776220682),(296,4665493985154719288114523450630166),(297,313097000129772387317707711285432796053535),(306,481935193746874447),(309,103371201177185291808202822),(313,12349530151),(320,7933054828629254611086),(321,16644833313),(328,75263602079690012673384598),(329,1843230),(330,100953275899617767240359950),(331,2332724718724998253256490438705158),(335,172627285393419),(337,1504313881341321286),(342,1585320400450592800),(350,6644457523),(351,12685099164),(352,517972787932479526),(359,130872344544542949781004310),(360,8670956121173276180594),(361,8671005642625155195053),(362,4543799557756877097648252462030870),(363,2028436572725059266782029164961798),(364,129207784661194),(368,1053965467771535390),(369,14228750536),(378,517946396431867929),(379,1035907085977788447),(380,7261870192064704909931283600498710),(385,445904196563525654),(386,9150404763523022577690),(388,304929226564942226107159912208006857883679),(394,127243279833567804797796360),(396,106393737249296278226206736),(397,127008761258150),(399,1058466323519627465),(401,53198934889711963091353740),(402,136901479833714),(403,66800678634040638034854036),(404,58488060295680909584238072413102014489),(411,12765556771658379026443),(414,644064776640782365),(415,262473514573395310948597170186),(416,127248593081348227167084566),(421,15033565280),(422,708172733762614003680923615263),(423,8634112174271495790607),(426,3113061),(430,1825612476385536335380054345474070),(431,8080642292014457733263),(432,106393552768328250715398176),(433,113813212414094),(434,9150639022733335093335),(435,14630912090),(436,127558851551271),(438,1058466322915647630),(439,1058472918575366190),(440,23576673127328011293679626),(441,51509958133631061579194132508990234634),(442,1053962723153895598),(447,1504246261309063238),(448,1504246261309063182),(449,1504246261309030414),(450,1504245711217672206),(461,19109741775214669350266416369177460767),(464,3959767075),(465,27808651527870649867673614),(467,113812742193227),(469,824191169549557786),(471,247617025176164644919093821456),(472,554663029665478130531295748128),(473,265742616732360733),(477,1526775254897754184),(478,10551785325735635435527),(480,66192267688615845080326166),(487,1522266157846528083),(488,513469188103487520),(490,113809185431598),(491,1058470171474722986),(492,120410819158130),(494,14295916658),(495,120410953375858),(497,14430134386),(498,14698569842),(504,1504255607157866510),(505,1277980),(506,6774572423133787505701355407032334),(507,64383085321286005657092240),(508,50583642456090),(509,1711496516294574176),(510,106393737087166692446355488),(512,557107777653434323411017146399),(513,2028481147029839834080958077984790),(514,517963990832963606),(515,73752592536779443454320793),(517,1585320400987529296),(518,856683826994317094600625569815),(519,1058470170803527726),(521,1540279456911474758),(522,1540279456911474710),(523,916141522391061676920597569591),(524,1540278906820018198),(525,8633567165039774171176),(526,8265123232001669980187),(534,8043708210992822616093),(535,1040445326933696657),(536,8043613682685285965914),(541,9150539939142346096754),(542,479173070043695839749066965928359980433439),(543,8671010108833265868823),(545,1013430876934242385),(546,3925067284006893389602117517322305109313536006),(548,15100985398),(549,12322780866295170981919),(551,481935193209561117),(552,127008761389254),(553,470998320466051795553780915749505871372314),(554,7896026202244900970510),(555,990912324880449622),(560,1558296054712647754),(561,1558296054712647706),(562,940939010205192681889120657434),(563,1558295504352788506),(564,1414180314733232159),(565,708172734943746073946409402399),(567,66196436693304502038814734),(568,134154512687218),(571,986399379404070995),(575,1008926169808240670),(582,15052993577442286829597),(584,29319845736439718850330655),(586,481935193277063238),(588,12214272054),(592,118209782366374),(593,267919560876763988201186191971648284231210015142445087),(594,24696889392),(595,1585320401054597152),(596,1585320401054203921),(597,11141234737),(599,7785422939),(600,12618009843415447429145),(601,555396320233986056471815510634630555992074),(602,1751943688910815247),(603,2620635682577669083426277507141292302430101518),(605,4243233072146943696927),(606,465561775529117575924051373723523234783266),(607,391858252256043039),(608,100617260679225),(609,2031713),(610,960673812940915499691307376719),(614,1585320401323098192),(615,1585320401323098144),(616,1585320401323032608),(617,17594266599438),(618,3948040130968699535377),(619,43432789852177),(620,2066251526631850164238),(624,19109721492803252088469610600157429766),(625,194621209362531),(626,4206335084794386399238),(627,129208120270962),(628,15705358563),(629,15436898419),(630,15705333875),(631,4665494005707380626330798604795936),(636,3579078221300412710943),(637,123709286916303),(638,1612415116274950179),(639,123709622419609),(641,1753174),(643,166029410254883),(656,100948884998028436179247118),(657,1117019716348993582),(660,247614305093061503704348508170),(662,517973337956999210),(663,175931524382750),(667,1058470169796796570),(668,11437373169657520209951),(669,8486430071511235362848),(673,8670987641972487217325),(676,26297162157928486757777430),(679,12765561280206480253002),(680,1630361895557357613),(682,58830382293040),(683,136354475753503),(684,15033630753),(685,15906472108),(686,1121523865061097589),(693,1040455773166624921),(694,3925385788800913608120100188999533370135543831),(695,3689785682599610654746),(696,32342455289248690408390690),(698,136903762043084),(701,63779392602162),(703,1504313882482171974),(704,23575750736071234615853062),(705,34760528474056617219178528),(706,8634112177563386011744),(707,134155586650226),(708,134154512908402),(709,124258908258418),(713,11437373169107428753439),(714,136905641074802),(715,136905640812658),(716,579421831557859770564293869599),(718,136355884990579),(719,134704403030131),(720,1058466322378367130),(721,8560329705974532849870),(723,7748465774756885626994),(724,5030607102133806601609147729567770),(727,136903627563122),(728,75264229494205337832972438),(731,12617998506),(735,432),(738,213857293385734),(739,30790016974870),(740,216056316641286),(741,218255339896838),(742,4421711386238358975924283461820422),(743,282280554242613596177798856738),(744,222653386407942),(745,224852409663494),(746,15089887040847405711394),(747,3449143),(748,13577857593819712462878),(749,3514655),(750,3547451),(751,4243228573493239406624),(755,517967289569173578),(757,12322888955435275247623),(758,247611886318976961277103169558),(760,32342455257719094366240774),(761,100949106358957323512569887),(762,5030490702218178994472247483424794),(763,1121523315976298665),(764,1012721393541430119660534218762),(765,1747451636638908488),(766,1769969634775760968),(767,121510733349021),(768,1121523315976560841),(769,103915862761628),(770,136903761952921),(771,557135886064202096774431907871),(772,3186987),(773,55497419007053436558229603100800909382),(775,3350827),(776,8043465012764586795031),(778,8523382166934332498065),(779,100616656707630),(780,3547439),(781,3186995),(782,1837523629186318408),(783,70730425102266168143790112),(784,202317320814639),(785,120960977182834),(786,23689691153),(787,247605841542286926641138581510),(789,123624987840968476691021847),(790,3547447),(792,3383611),(793,1585320401255530513),(795,3959832602),(796,7895909108658951815200),(799,986402131404865678),(801,3547457),(802,121510330515570),(803,120410819068061),(804,1053965465758203936),(805,1044962122311327951),(806,3219787),(807,4317051569790144544820),(808,70730203741337283226517536),(809,10551929453568162258970),(810,1058472920723660914),(811,396364600662482975),(812,70730683775565250262589585),(813,100616455241842),(814,123159932919838),(816,3383631),(817,247617025508246573941046968348),(819,4021768550023289962530),(820,3514703),(821,69823841746828046554751146),(822,16617195862012035674647215643683971087),(823,554652754386361290527830343824),(824,8523382168583801094294),(826,14161477815),(827,1657453312712507422),(828,27506272499040244306853919),(829,127008023109787),(830,3514711),(834,124259512541298),(835,120410080870557),(836,3514715),(838,15089702383366206349318),(839,53331615809565),(840,3948067152569081397327),(843,71032915275520298536501362),(844,202317321011280),(846,118761685475478),(849,950379),(850,416),(851,3481959),(853,134705007009907),(854,103367400792108542871592982),(856,123159127916625),(857,1053944579131490446),(858,3416427),(859,123709286916241),(860,3481963),(861,1035948325248549047),(862,8634085150470546735193),(864,7181303856),(865,8080583733670604152890),(866,916146359274931756155043266610),(867,3416435),(868,3449203),(869,2140029502325308604422),(870,75264635128894884081279129),(871,126457998663854),(872,842272098311438490),(873,1053945129088696474),(874,128657021952174),(876,428),(877,11409670193),(878,70730425570698803507068954),(879,424),(880,827043686533867342118183862342),(881,106393515591103980252037152),(882,12322888965331752706122),(883,995413729243398294),(884,59378997002272),(885,247617327739620395210714185762),(886,9150548930937900752922),(888,199018786078762),(890,12617969311018801094687),(893,1837523630058872904),(894,113259361976353),(895,1823983689890258959),(898,1040432130981847154),(903,14021155919491226230882),(904,846825948758500336892750979094),(905,1121499123700424818),(906,986399382491603098),(908,2028377149487147582856308617043978),(910,8523368653384993406999),(916,7932536850888888934426),(918,129207784415402),(919,14351832620417824284678),(923,128652524994609),(924,69823399137573463825432678),(925,1121523313090617497),(927,1053968771340230770),(928,10469253151),(931,30226429398166602210934808),(934,15052993577442018517068),(937,30226724537062931430776866),(939,8265069172313534234654),(943,463918595677175822),(946,1053960524197716082),(948,8671010166567828119727),(952,9663938590),(955,8276094658304262991257186722897949),(956,1053942376013676576),(958,96768433111086),(960,69823546729544850863652978),(961,126458870415393),(962,6368924221388166768519781139169286),(963,282282973902249921840582918178),(964,91268994965550),(965,12618090910408166268998),(966,103366643630194),(967,1058448728514576498),(968,972895731106570441),(969,10402357290),(970,13577857603715317104687),(971,1040434330542137494),(972,3858185466848698294028083097479201133080797199),(976,123159127375905),(980,123709890822301),(983,1053944578527313966),(985,16644177952),(987,7896044216647773003834),(991,136901614207129),(994,10551893412126692425739),(996,986388934245425266),(997,2031840),(998,7342497225312352008643822783381510),(1001,93694961001327506592374815),(1002,3813583975953095399874167421898407295639011343),(1003,886440028281458438018995904582),(1004,253969),(1006,9187537021625127215218),(1010,1121520563573293170),(1013,13355960682153648021583),(1015,8043744286519219970071),(1016,7181451306),(1017,1666451723256750181),(1018,6510018591),(1020,2176972536115204710426),(1021,1058473471284658290),(1024,8080516178031825715357),(1027,15100739608),(1030,103916399558813),(1033,123159932805150),(1036,1035926881885814886),(1038,995414828620832910),(1039,30225064149929771279663110),(1040,98967926169768),(1042,116562259992721),(1044,103372308143959300899389462),(1046,1013393482733314071),(1048,1364706691409035286),(1049,842274846687944858),(1050,75263048690874751508447377),(1051,1504255607157899334),(1052,8523382166934332252302),(1053,123324010890775817366544477),(1054,1360112928807968785),(1055,7464191684445751428183154479087648),(1056,981897974974627872),(1057,1630431714076123171),(1058,393248),(1060,1558361475721682970),(1061,1058459725644046478),(1062,932357836364963985),(1063,752164366870962246),(1064,71032915316054894205812850),(1065,31738066301526758991953954),(1066,1058466322848104590),(1067,981897974974750798),(1068,30512035821975053840924863109280808301809214152731),(1069,8486484160886587252763),(1071,17594266632214),(1072,1058466323385409693),(1073,409860003831472150),(1074,1504253408134668358),(1075,413),(1076,1058466873409683661),(1077,29319698112917294823981078),(1078,1121523315238363340),(1079,10551974489564368805902),(1080,53332220182560),(1081,3959832618),(1082,581901642269121693330260320282),(1083,486439341250658330),(1084,136903292002418),(1086,8670987648019868516524),(1087,1040449725651321031),(1088,1117019716349255887),(1089,1008909132612509726),(1090,123709756686493),(1093,1121523315909517519),(1094,101167351930994),(1095,1035945575932575886),(1096,3547423),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,7181500496),(1104,63779392733266),(1106,1040440377856114857),(1109,10551929453568162258958),(1110,1013423728900579470),(1112,32039412254177977467748358),(1115,120410080764018),(1119,3514721),(1120,58827831918639),(1122,3481935),(1123,93693927983656080322551830),(1124,255041945181199821217651351566),(1126,3383643),(1127,3416379),(1128,86322065391674),(1131,3481903),(1132,216198623187435534),(1134,12349530278),(1135,29058531360),(1136,981897974974726225),(1138,3449175),(1139,10588822941716789379103),(1140,463901001410535438),(1141,1040432131183337622),(1142,3416445),(1145,15089918592433411866656),(1146,1062978718233223343),(1147,1058472919716937842),(1148,123157785034785),(1150,3416411),(1151,8043600154838469697559),(1153,108203104070562660382826534),(1155,1040432130981970062),(1158,199018785882154),(1159,385056),(1161,1053905541636317214),(1162,8634112118189757710366),(1163,8264934056631018258465),(1164,1040455772025569454),(1165,8265118744350733107257),(1166,8265123215508995563547),(1167,103366643654770),(1170,102816686727321),(1171,3481969),(1172,123159933321309),(1173,1121520564580032626),(1174,15385386260885707923482),(1175,8265123183072328810526),(1176,120410080493651),(1177,1053962173465280654),(1178,1008926168667389982),(1179,1053962723422486682),(1180,1053945128820097138),(1181,8670987641972487307438),(1182,102816753819802),(1183,34760565381070958293868591),(1185,53332421574688),(1186,1040455773166624934),(1187,55616786528941771532173456),(1189,136349642858551),(1191,199018786078794),(1192,1612398074918617126),(1193,842268247806033966),(1194,13208332681418425950255),(1198,11031603344631304355874),(1199,26391433527334),(1202,120410953302203),(1204,120960977658043),(1205,1044962121573064870),(1206,1058470169796755610),(1207,103915594293390),(1208,96218677321870),(1209,124259512311922),(1210,3984978645767281827866),(1211,13355960682153647882282),(1212,517972787932512298),(1213,113808983597131),(1214,1058466323049865370),(1215,7416487435123968778406),(1216,25502244956),(1219,134153036587122),(1220,1117016964818419826),(1222,3449191),(1227,120410617782426),(1228,8486511180284925698087),(1230,3579078225698459222047),(1232,118761685926041),(1233,486447589735653418),(1234,9187518983037898793074),(1235,1914056233065988110),(1238,208914390720603),(1240,842273747041992818),(1241,436899196801646618),(1242,1058472919582457970),(1243,986407080079573106),(1245,71032952232058840738758770),(1246,1058466322915647686),(1249,124257364795506),(1250,911156513674562002119505051682),(1252,124259243876466),(1254,8634085152673193787434),(1255,53332421525578),(1258,842274297670320242),(1259,3959767066),(1265,1040449725517127830),(1268,544759813907237043329574289551),(1269,15089887043596923052066),(1270,74962034734607802572284018),(1271,1504255607157899278),(1272,1657384043413250121),(1273,1711543786435682336),(1274,8486475169637500305608),(1275,16375799922),(1276,63225878470682),(1277,7785504860),(1279,1121530463204868153),(1281,126455716888743),(1283,534855079685923427629079453713),(1285,129208119345182),(1287,53332220174368),(1288,10551893420373096783894),(1289,96768432914478),(1291,57179973746720),(1293,124259512279154),(1296,21476286496),(1297,53332488683599),(1303,1657384043010449455),(1305,8633859946850014077069),(1306,1121523865060548665),(1308,129207784661199),(1312,15167873138),(1313,9664077854),(1314,9150625516330419536014),(1317,12322906976431257542670),(1319,129207784677578),(1320,846779546565058674),(1322,100953275899579284265820174),(1323,96768164479022),(1324,2028466291749552967052931537059846),(1325,1121511768352768114),(1326,571992983282041853086264336499),(1328,14765744330),(1332,96766553079847),(1333,846779546565034098),(1334,127008090284239),(1336,15033663521),(1339,1121523315976626377),(1340,856725237389638826925274415130),(1341,1121520566325100658),(1342,10551893412126692392977),(1344,13208337187768711716937),(1345,981863890114265169),(1347,8523287577596651708530),(1348,127005942538286),(1349,120960977617053),(1350,129207382008015),(1353,53332488618016),(1354,208913383956529),(1355,8154429267762761384050),(1360,1842027226665984034),(1363,4243215057748501389391),(1367,1013430323218956363),(1368,481935193209544730),(1376,70729761325728686972256298),(1377,70730646877534465519370282),(1378,102816619479190),(1379,75263602025646816876478609),(1380,1062978719843696715),(1381,114363101986891),(1384,571994192503022884788084400151),(1385,70730646787462470421659686),(1386,1058459725644292241),(1389,100065222246431),(1390,1058460275534569670),(1391,1008919572671488015),(1392,8265069188805604884512),(1393,10552181678238582693913),(1394,102816485294234),(1395,1058449279075868826),(1396,10551893411576601034759),(1397,1035927981598785678),(1399,124807925784691),(1400,1044962122311000233),(1402,8670987648019868377263),(1405,9529860139),(1407,1040428282691272873),(1408,10551947455322220896270),(1412,3800385095994014294027),(1413,1585320401323024416),(1414,120410617757847),(1415,118209849516213),(1416,12214255663),(1418,98967590600734),(1419,644071375254192175),(1421,1040455773099507878),(1425,101716571013289),(1430,8634112154473641828406),(1433,15704367134),(1435,1040432681274695833),(1437,1035927976699158551),(1438,123709756661965),(1441,1008903635055517729),(1442,990912328639144093),(1444,119853277749278),(1445,1008921775722152029),(1447,55497419007054343473973257905663180870),(1449,13208386729564038815782),(1451,481938492617252896),(1453,70730646931632093518160014),(1455,8707921672960638042284),(1456,129207784276138),(1460,129205234262062),(1462,6368939089060275454118814315561000),(1465,12986944727088460570656),(1466,124806650757288),(1468,7453326878976280207414),(1469,990912328102273181),(1474,129207784317098),(1475,118209849516210),(1476,1040432681274720431),(1477,25503178859),(1478,1035941169831927838),(1479,11437499272096421175318),(1480,8375664084311025746090),(1482,1053941280395296874),(1483,103366643802285),(1484,927840490828922958),(1485,8486430115490425069607),(1486,101167352160422),(1487,58827831894042),(1488,8265123242997524987979),(1489,963872585039691799),(1490,1008905284121591904),(1491,824251650273296430),(1492,1117019163639275559),(1493,11437373169657520111647),(1494,16711286817),(1498,12550840477),(1501,202317387923503),(1505,1630361895557537869),(1506,129207784399023),(1510,747805852612901954708832616486),(1511,29319808793396580555415574),(1515,1414224295198384181),(1517,8634112156672665083962),(1522,108211921663782136115421222),(1523,121502545084448),(1525,78617229123610),(1526,1711496515891724378),(1527,128657893728352),(1531,6368958896100904042723409526079528),(1534,777516413888008653463013933100),(1535,67963150245877619886192060354712141858),(1536,111829881547431942942285874),(1538,936862535234707471),(1540,113256207884318),(1541,101167352111273),(1542,65289705903524282327285908),(1547,108202661326189092844003375),(1548,117269494108169190139822114),(1550,104576326557677776622018591),(1552,109416420787301503696896074),(1553,1058442131310518414),(1554,16644243489),(1556,65889777844154731103076358),(1558,824254950418817166),(1559,21475295279),(1560,12618469225971206258775),(1561,118210050850999),(1562,287),(1563,17044175241230),(1564,981863890114289680),(1565,127005942538409),(1566,458800),(1568,884828),(1569,369),(1575,851283145185796126),(1576,128656685768782),(1577,75263491412736369298186390),(1578,1121498023584800798),(1579,111829881506892948957519927),(1580,1053962166686457949),(1581,129207314800791),(1587,981883686357368922),(1589,927827291655610446),(1590,123313975794438577060413468),(1591,1711496515086417998),(1592,8670987648569691291822),(1596,6510313504),(1597,16711385121),(1598,202317320953873),(1599,63229100089386),(1603,120411020517559),(1604,1053962723153895575),(1606,517964540790104090),(1607,116010759012502),(1608,103366643867802),(1609,6789108968389319205000),(1610,118210050842790),(1611,56825306493165181198278796),(1612,458784),(1613,12765664862997775466522),(1615,102814739865633),(1617,8671005662968670707854),(1619,203417369329699),(1623,69521130730622216419066004),(1624,120410617757789),(1625,104580717400684026562592794),(1633,93469629595694),(1634,166029410222094),(1636,202317388120111),(1637,1116978475602010139),(1639,128657893703713),(1641,119857237147681),(1642,12765664863547799822362),(1643,876636),(1644,53332488683552),(1646,1450016),(1648,123159932780577),(1650,114905475416096),(1655,6979977264),(1657,343),(1661,47834259308566),(1664,10551893420373029634070),(1665,199018785882147),(1667,1515552),(1669,1585320401255989280),(1672,121510598287392),(1675,8486322025807343861928),(1676,1585320401322639377),(1677,1585320401054588960),(1678,114905475383328),(1680,8670960626971792859293),(1681,53332421509152),(1688,53331682918429),(1689,262161),(1690,463919145969901590),(1695,3221479453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c05287d701dd 0x8a431b821d025a 0x1f1c3f6811505de 0x1164281877f1056) (w 0x4e44c686d90cfa 0xfcc24d824b002a 0x1342ab80950236 0x83c59e84fe822b)) (q (w 0xfcc24d8c250e1a 0x46c0928557022a 0x412026c04d012a 0x244339866511ca) (w 0xbbc08381090d1a 0xb5a04ac0150a06 0x1e942f681d90012 0x45602182d6820b))) (q (q (w 0x202c3f081050ff9 0x8c2082c7bb0eea 0x84c16641259886 0x1ed41128468825b) (w 0x23842df839f0bba 0x348c3dc420f82e2 0x108446688488453 0x134404b80330d26)) (q (w 0x12045e789f90a06 0x1732166c0d7133a 0x84c10880a104f6 0x27e442285ed1932) (w 0x49416687730f46 0xb343ef43458452 0x4141078229068a 0xe7c3da420f8246)))) (q (q (q (w 0xc4c34c86e0859b 0xd1632685fd0616 0x238416684f91081 0x4b613e812c873b) (w 0x348a1dac0430779 0x1dcc2f6439d873a 0x19421dec7b90ffe 0x1ffc3b983bd087e)) (q (w 0x83c1ce87df0f46 0x10fc30f43bd8246 0x202c3fe87a510c6 0x48c1de87bb0eea) (w 0xa24587420f841e 0x2463348090877b 0x348a1e4c0af03ed 0x35c394445b859a))) (q (q (w 0x56c2e244b988b6 0x2a4c2ed84c505e6 0x1f0c36c8871092a 0x1db43e087b5059a) (w 0x1d343c542f38f7a 0x243cc85290ba6 0x7644d9847d0042 0x35c2488c1d10c6)) (q (w 0x1a2433e852b08b6 0x4e43648ca70db2 0xbac3c544d1879a 0x174c30e874d0a76) (w 0x26cc23e80210012 0x124460e886303b2 0x329c26882f301ae 0x19f434486c90fe6))))) (q (q (q (q (w 0x140c1e686d90272 0x2fa179c20f0972 0x10cc259830b0c56 0x84434080d30652) (w 0xab41a283ab0426 0x1ffc3b988450592 0x19a44388a9307de 0x14ac21e852b0db2)) (q (w 0x219c35f86930c76 0x2fe3b986d90cd2 0x1a8c164851d1469 0x10ac251447d912e) (w 0x11f440244918a06 0x21c431d8427017e 0x200c47087df10ce 0x13410782f30f72))) (q (q (w 0x224452a8112817f 0xbce34986610d36 0x116c1e4899d0a05 0x58222dc0bf041e) (w 0x242251cc23185a 0xeac17780a3021a 0xf2428182510db2 0x1dcc3ef87b90a56)) (q (w 0x1ffc1e840919006 0x116c04888050ee6 0x1eea048c20f017e 0x246048841d0756) (w 0xa5205fc2cd0451 0x19a404b87ef05ae 0x1b642f680a1084e 0x23843ef87a310e2)))) (q (q (q (w 0x2fc1ce87730ffe 0x24604881050122 0x285a082ca4f08e9 0x16443a9420f841a) (w 0x1dbc1e842958916 0xeaa1cec7e90fc6 0x13f440b8403021a 0xe6a22dc139131a)) (q (w 0x1aec248439b8e9a 0xfbc3498669131a 0x21c443386d90272 0x11643e082cd1526) (w 0x12ce1468c0a8923 0x12e604881230d75 0x134636c86690a41 0xd541cd44f988b6))) (q (q (w 0x10c01e85d3055a 0x219c36b869309a2 0x4e44c684fd09f2 0x24424884b90a06) (w 0x1aec04844918246 0x147c1d4831489f3 0x1bec009874d05d6 0x1f6463c8213091e)) (q (w 0x1cbc34685e1108a 0x134c08880a3013a 0x1dbc3da87e30fce 0x4e36c85db0272) (w 0x160404980ff17fd 0xeac10880d3021a 0x4c42287d918f2 0x1a4c3b787e303c6)))))) (q (q (q (q (q (w 0x19f43da87e710ce 0x140c2df85dd0db2 0x2d4091849109f2 0x4c09183c88027) (w 0x2194315874c813b 0x142b68a0e816b 0x1ef43e082cd05de 0x1b6433488670d26)) (q (w 0xbae09c898d09fa 0x116c17780b50009 0xe7c5078b0b0462 0x140c27e82eb09a2) (w 0x1afc334898d013a 0x219c36c81390d26 0x244009812308b2 0x11ec3118c6a800b))) (q (q (w 0x244009800518f2 0x211457d8c7e800b 0x14242b1837e8027 0x237423c8163065a) (w 0xeac13c80c90cea 0x140c17788450592 0x4e4334898d0972 0x203c433863b0db2)) (q (w 0x1f843dd80910246 0xd7442f4005800a 0xa5c1cb8776813b 0x33ec01e87d50ba6) (w 0x22ac32983b50856 0x1e6c12982ef014a 0x1ef43b687c10f6a 0x19f42ed88670d26)))) (q (q (q (w 0x206c2c140b58db2 0x2941aa84028247 0x174a18ac8670dae 0x1d34051868d0f8a) (w 0x1e9c12982ad0806 0x1a4c27e83150f56 0x263436c85db10ce 0x85450342538272)) (q (w 0xb5c346811086bb 0xdfe36c85db076a 0x2bbc102853d1619 0x11bc210841f0062) (w 0xcc102c3e109da 0x122c00143978f3e 0x23642a98b0b0626 0x8340e882f3001e))) (q (q (w 0xe2048047041e 0x6c2ff83bf03ad 0x1ec0558473132e 0xf8423784210062) (w 0xe5c007ca770bee 0xd7437b80030002 0x1e7c3b5803302e2 0x13400285010122)) (q (w 0x109c10280008007 0x326200dcae1121e 0x107c28680ab93fe 0x133c1a38cb083a3) (w 0xf140e884270aea 0x8942bc857d0b1a 0x4e436488670d26 0x1ed20e8c4ed09ba))))) (q (q (q (q (w 0x200dc1d10036 0x243c37c8427001e 0xdc048801b15c2 0x177a007c003009a) (w 0x48a00dc52b024a 0x219c31d890f08fa 0x1fc43bd4037873e 0xda092c14d02a2)) (q (w 0x6e00d8a0f084e 0x3e0268003001e 0x9ec223875308f9 0x2114164848b0e36) (w 0x1dbc17a85df18f2 0x18ec00787e30f6a 0xe026800310ce 0x5c420182ad0399))) (q (q (w 0x1e9c3cd876b016e 0x19a443386930f3e 0x1a3c04e400f8db2 0xc5201bc0a50eda) (w 0x175c01b81850296 0x2c2c0409d8272 0x1dbc0c2890f1a66 0x194c00e809d0f6a)) (q (w 0x176c2eb800f1156 0xc28186d90272 0xe002809108b2 0xc1c31b80c901a1) (w 0x1eb414284330446 0x84431786810652 0x61c23e873108f6 0x2114156848b068a)))) (q (q (q (w 0x12640b8868f18f2 0x1e6c3b58033016e 0x18ec22c879f0f4e 0x19a443386bf0d26) (w 0x1d1a0e6c4090db2 0x217c2a5809b13e2 0x34423680c90a7e 0x102443386bf13ea)) (q (w 0x4743a340d1884e 0x3443e141d187de 0x744183851f112e 0x2c2c399847b07de) (w 0x2b84166868f055a 0x219c34987bd0f82 0x34627581cd0812 0x219c31d847d0bbd))) (q (q (w 0x3420ebca0f084e 0x20ea00dc1cd0036 0x20fc42240d191e6 0x1dbc2ef820598f2) (w 0x6c3f387e30f6a 0x6e43386bf039a 0x740e6cd330b01 0x194c3b7800b1736)) (q (w 0x3c12981851156 0x175c00d8503016a 0xc36c81390bb6 0xe0028091009a) (w 0x16543c0807b132d 0x2d61ef89b708e2 0x265c04d80c910d5 0x109c22385750e2e))))))) (q (q (q (q (q (q (w 0x18c1ef82cd016a 0x49411882d6816b 0x1afc2ed83b508de 0x139c1ef88670db2) (w 0x1a1427380b5073a 0xc002809100c6 0x3c28140b5809a 0xb5c0a683a0801f)) (q (w 0x134c02180370462 0xde43386bf014a 0x211463c89eb0125 0xdc3f1876f1932) (w 0x219c36c86930cfa 0x2d4281800f014a 0xde002809108b2 0x5ba007c063001d))) (q (q (w 0x238205ac1830296 0x21fa0b7c4a71a16 0x83e210842307a6 0x8945c780b504d1) (w 0x29b421c8738816b 0xc1c17142538a02 0xb36220882c850b 0x26f409b80791819)) (q (w 0xbec18f842f12fa 0xd2408b85ff01c6 0x1fc062407998b6 0x99c10e82790b16) (w 0xc6c00b816304d2 0x139c1a3869705c6 0x15f423b8980826f 0x31fc4a7829b065a)))) (q (q (q (w 0xa6e06487ab165a 0x26041e7848f0775 0x15f42a883ed06e6 0x1b5c11284df0d8a) (w 0x1ad409c86c90bae 0x1ffc3b980d30d4a 0x1afc2a689f101ae 0x1ca440142d790ce)) (q (w 0x2c2c68c804a85e7 0x172c2e985e50df6 0x5460a884e48097 0xbd61e2847b096d) (w 0x2d4c68c830d0919 0x16042e980df15a6 0x1ef422c86b302c6 0x263443386930eda))) (q (q (w 0x2f6c0b281e30272 0x1f0c26980ff0062 0x115a07fc3770f82 0x79c23d87b905d6) (w 0x1ef43da8a0f1616 0x176c43386930eda 0x59606486d90cd2 0xf4088802513dd)) (q (w 0x1242e485e283cf 0x2f9c54640498012 0x1be2175c9bd072a 0x1bca186c7b90c66) (w 0x2d3a18ac7590c66 0xe7c58582ef0462 0x24ba18dc42b0852 0xf844d0431f9812))))) (q (q (q (q (w 0xd8418d85028653 0x29c17c8cfa8637 0xbbc60b8b0902a2 0x26342df862d0a56) (w 0x152c56443458272 0x6ee0dd800086bb 0x7020dfc1bf0001 0x5e400041c183c6)) (q (w 0x7ee0fd800082f3 0x2029c1e300a5 0x864000417582ea 0x7d60fa80008433) (w 0x21cbc5430001 0x2134000439d92de 0xeee4b880008743 0x1b3a1dfc1e30da9))) (q (q (w 0x23d400043c983c6 0xf4e56a8000879f 0x24621efcaeb0001 0x2bfc00043ed83c6) (w 0x10ce59180008807 0x221ccaf50001 0x2de400044579126 0x11b6483800088b7)) (q (w 0x2237cb970001 0x78c5af44719722 0x12363ee800088ef 0x31c2248cc0b0001) (w 0x78c50144a783c6 0x5f60f1817c896f 0x211ac2350001 0x78c36944b98bee)))) (q (q (q (w 0x13460f18938899f 0x2272c1e31465 0x14dc00044f995ce 0x14de52e80008a43) (w 0x229dc8eb0001 0x78c1ba45439a2e 0x155e578800086eb 0x22b1cb890001)) (q (w 0x2cdc000406980d2 0x6660cc80008adb 0x22c5c78f0001 0x2f1400045c98e0a) (w 0x17360f1893a8b97 0x22efc7970001 0x47c00045e18cd6 0x30e0618000823f))) (q (q (w 0x622056c0ad0001 0x2b44000418983c6 0x178e522800083c7 0x22f2c8830001) (w 0x5fc000416d82da 0xb4e169800082ff 0x20c6c18d0001 0x3ec00042038406)) (q (w 0x17de5a1800081f7 0x22fec73b0001 0x128c00040ff81fe 0x12ce25980008947) (w 0x210bc2170001 0x1854000461f8ed2 0x18be32c80008c2b 0x140a000c1930001)))))) (q (q (q (q (q (w 0x315c2734193802a 0x3354281464d89ba 0x196602687668ca3 0x1112330c1631985) (w 0x10ac1e68cfb001a 0xc442a82d50f72 0x22ac05280c9003a 0x1ef43a887bb0ca6)) (q (w 0x224443386930eda 0xb5628183770b7e 0xa461488ac71629 0x111627b84f10af1) (w 0x1602278c089018d 0x7442a8229075a 0x134c42f80310192 0x1f043b6826102d6))) (q (q (w 0x14742ae44f786ee 0xb941e285090af6 0x9a404b84230842 0x4e44c685bf0c5a) (w 0x250c1f387468abb 0xea41d283d30502 0x2154114830d0f72 0x134c42f80310192)) (q (w 0x111c27b855d04be 0x1fd413c827f0e2e 0x1d4400182d50812 0x1b6445f87bb0f7a) (w 0x160a140c7c10cb2 0x4e436482d5888a 0xa041f3c2250a56 0x13de1a486868503)))) (q (q (q (w 0xd72140c90f0501 0x21cc4e78c410346 0x27e406b875b1026 0x8940c98ce1079a) (w 0x310423d810086bb 0x1504396854b03c2 0x21cc4fc81a30192 0xa0427588f9044a)) (q (w 0x1712080c6590b82 0x82c13480a7053e 0x32436180ec83c3 0x1db443082d10e66) (w 0x140a076c3490f7a 0x176c08080ed08d6 0xcb42a740ed8db2 0x27cc1c785bd0cce))) (q (q (w 0x250c24083950752 0xc343dc83d51a46 0x22fc344876d01da 0x18ec09686d70db2) (w 0xd8428140ed90ce 0x1ed40b280bf0ca6 0x1b642ed88bf01da 0x3b608087bb0ea2)) (q (w 0x3363fc80cd09a5 0x1d843ad895105d5 0x2db412e825f019a 0xb241aa818704f6) (w 0x14ac51c84dd108a 0x177443386d70c76 0x33609c898d0b7e 0x157c0b2c00d0a11))))) (q (q (q (q (w 0x216c69981970b02 0x263426987f9003a 0x1b5c1aa88450272 0x219c31d82c904f6) (w 0xa0623f875a8417 0x53c12e825f0416 0xd540c3827b16da 0xddc06688450592)) (q (w 0x18ec07681010a56 0x16fc2ee88670dae 0x157c0b287e6819b 0x1f640cb85ed0b02) (w 0xd544228139131a 0x34c269827b0dae 0x219c31d82c90ff2 0x2db412f825d029e))) (q (q (w 0x61c2df85dd04f6 0xd5431d82c9108a 0x140a0b2c8670dae 0x2a8463c83610126) (w 0x97c0b2875b0eaa 0x61c13d8b6d029e 0x14ac42282c906aa 0x219c36b86930c76)) (q (w 0x1b6433e85bf0bba 0x53e18f875a8127 0x33404981658122 0xbd2049c0ed0202) (w 0x21544be84750062 0x243c04940cd8692 0x328a049c6590b82 0x3b600a813b07aa)))) (q (q (q (w 0x5ac00683030a15 0x30dc4eb801f0b02 0x1d6c052841d08d2 0x26342df85dd0eea) (w 0x27dc148420b8272 0x4a4257858d042e 0xf5442586050416 0x4ec2ac8ce100aa)) (q (w 0x19640ef878311f2 0x3b41bb8193022e 0x3b612d81010126 0x10ac62085530c15) (w 0x302420584bd098e 0x82e0c982ef0252 0x11ec33188690509 0x16542dc85bb0aa6))) (q (q (w 0x97e1aa84590b1a 0x18dc134816b0129 0xfa412f8589043a 0x29432b8cfb078a) (w 0x11641aa820b0eb6 0x219c36b86930a56 0x19f433485bf0c5a 0xbbc0ef80eb0db2)) (q (w 0x26343d084fd0f06 0x193a04ac1930272 0x152c215854517ae 0x288c205832d065e) (w 0x302425786e51882 0x1a4c0c981291692 0x19a42df85dd10ce 0x147c21a420b8db2)))))))) (q (q (q (q (q (q (q (w 0xf42e985050d06 0x30dc57482bd078e 0x1074234865719f6 0x3384105875b014a) (w 0x2c417784fd012a 0x1e0c47c85590f42 0x224404981930202 0x4e44c685bf0bba)) (q (w 0x13da01ec0ed0cb2 0x142c17289bd076e 0x119204ac4a709ba 0x68c0d58049118e) (w 0x1d2c10681ed11d2 0x4ec02a81291692 0x189a058cce102d2 0x6ac0d2827d0082))) (q (q (w 0x7b4617846911d2 0xd54058875b041a 0xd143d0809519c2 0x1e0c47c813b02d2) (w 0x24c0c9810103be 0x186443386d70c76 0x1a242df85dd0c5a 0xf409c898d0db2)) (q (w 0x33201ec6590b82 0xb3a049c6530192 0xcfa04ac27f0136 0x179c3dc409b8856) (w 0x1c2f440b18f76 0x18dc14f80a701ba 0x1e2df85dd0b8e 0xf642268645080d)))) (q (q (q (w 0x1e454640cd8b2a 0xf4074876680f3 0x17740f282c681bb 0x9a2074c6430c5a) (w 0x16fa076c0a702ce 0x63c0b0410181d2 0x4e43648416831f 0xafc68382588357)) (q (w 0x166c03e80730c8e 0x29dc2ba82e3041e 0x2743da41e5802a 0xb5204ec7510f76) (w 0x1b24295809d044a 0x28e422c820b8272 0x89443942598a06 0x7940d1825911f2))) (q (q (w 0x156c23b84b902c2 0x79601e80dd16c2 0x7960f2834705b1 0x2ec2be80c91261) (w 0x2ee09c86c9044a 0x9663dd80030ea1 0xf142d9850d083d 0x15e42be82790b1a)) (q (w 0x18b426e8225171e 0x96409c86c90b7e 0x25c436801503ca 0xf406e8575041e) (w 0x1d4447c8092841f 0x15140d180bb0f76 0x24e2df88910692 0x2ea04ec8f90139))))) (q (q (q (q (w 0x2ee26e81a30a7a 0x1044018866104d1 0xe1212fc83713de 0xa7c08480b50022) (w 0x1d6c0c280a513f2 0x2ec2a2832d04be 0x8942be820b0f42 0x116401e8501013a)) (q (w 0x19a42df85dd0c5a 0x24c09c86c90db2 0x7042a2401189ba 0x154c14b40938692) (w 0xfc1738bbb0e96 0x27bc41b839f008e 0x1dd404580e88383 0xcb448787a10382))) (q (q (w 0x3b42be84450a8a 0x116404e82250176 0x18b443386bf09ba 0x1b6433485bf0bba) (w 0x4404981390d92 0x29c2008c50303ca 0x83c008409380f2 0x23e412c409d8ab6)) (q (w 0x29840f480108383 0x7a601e809d068e 0x4400a80bb04b1 0xd1c0f2854503d2) (w 0x4604e823b013a 0x2761ae864d19c1 0x4e4364803d07ce 0xe4c1ea83c28177)))) (q (q (q (w 0x16cc292850d0716 0x18143df81ab0b1a 0x12c429f871709ba 0x1ee405883cd065a) (w 0x1b6433e80bb0f76 0x21b4281855b0022 0x1eea058c0dd007a 0x4405dc3e7017e)) (q (w 0x2740c940bf8162 0xf404ec1390d92 0x2fc0e080110357 0x189418640b18162) (w 0x1d6a05fc7bb0df2 0xf9c05f415d82ba 0x4ec00880b107a6 0x702058c0b107a6))) (q (q (w 0x2c405d81ab8356 0x27447c40b18022 0x2c404ec90f007a 0x2e453040118022) (w 0x6ec1a485450a96 0xc243a840b18022 0x1ee405f83d310da 0x37401e850104b6)) (q (w 0x243c1f380b106ee 0x187418586e08163 0x243c1f340b98cbe 0x24c058c0b104b2) (w 0x9f412740bb807a 0x18dc003802304f6 0x14ac3a5875d10e6 0x4a409984590326)))))) (q (q (q (q (q (w 0xa740a6881e817f 0x9f4076829f088a 0x18b42ee86c904f6 0x2fc2df81390202) (w 0x306205fc2250326 0x18240c285390306 0x64c29581b50eb6 0x3b64058775044a)) (q (w 0x1774076808b185d 0x18dc011863b0c5a 0x1f8443988670b7e 0x89405f87751016) (w 0x2c400881c711f2 0xf54509408b8176 0x440dd813b0bee 0x46045809d0162))) (q (q (w 0x4404581ab0161 0x29ea008c0dd0b82 0xe5c171408b87ba 0x1804246808b0fca) (w 0x374487809d89ce 0x1eea058c03d0022 0x4543f040bb806e 0xdc26987751016)) (q (w 0x40c05880bb087e 0x170401e80110a56 0x173417140b181ba 0x180404e808b8116) (w 0x68c3c940bb89ce 0x195409b89b5020a 0x5405d811709ce 0x16fc316803d0022)))) (q (q (q (w 0x21d205fc0dd0162 0x10fc09480bf083a 0x14ac081813b0ab2 0x37400880bb09ce) (w 0x170405888f9007a 0x3fc329401181ba 0x22443dd8751014a 0xf628180110b7e)) (q (w 0x1be4058c3d507bd 0x1eec63f8c7d0346 0x1afc12d87c10f86 0xca205dc01110ce) (w 0x34439040bf888e 0x4744228c410e4a 0x219c35f81230a9a 0x4e43648225088a))) (q (q (w 0x4405d80bf024a 0xf601e80bb8cb2 0x2d419681a912ed 0x34c005888f03b6) (w 0x22ac32981850062 0x16fc3168891014a 0x111428186a50d6a 0x2fe09c86c9044a)) (q (w 0x16442a889f10dd5 0x244c48a8b3318f2 0x1542068c7610eb6 0x34c05a81db09be) (w 0x224405288ab0ca6 0x1a9435a85bf0c5a 0x4e43648225088a 0x18ec092812d01a2))))) (q (q (q (q (w 0x1a9435a88670d7e 0x4e43648225088a 0x3ec3b040d18246 0x344053826902d6) (w 0x2ec281803d044a 0xf600885bf0c5a 0x15f419883eb18d9 0x16146108c4106fe)) (q (w 0xecc3ba8bef0fc2 0x1a9435a825b0036 0x1b24112844508b2 0x74200dc0110272) (w 0x31e450782ad0a3e 0x1d843ad87550bb2 0x1afc34984090036 0x894222865910ce))) (q (q (w 0x440e081390d92 0x1dd42f687e08037 0x8942228003014a 0x75a05dc1390d92) (w 0x2ec3ad87551812 0x1114091801b0a06 0x1b2401e81c1044a 0x6e32c80110272)) (q (w 0x8a44a783d512f5 0x2f6c3e187bb061a 0x1a9435a88670d26 0x27e201ec01b0022) (w 0xbca05dc01105ae 0x2ee05d80d190b6 0x2fa06ec4690ff9 0x49409680dd0176)))) (q (q (q (w 0x1774433863b0246 0x89400d80110b7e 0x59400d8281007a 0x34c4fc401b8036) (w 0x18b40c2814b06e6 0xf611281930b7e 0x1d2c2b882c5000d 0x1ad42a88591007a)) (q (w 0x11142bc8c570d4a 0x89409c86c909be 0x23e453880eb0326 0x4400d8ccf0f06) (w 0xf610888528037 0x1c1a05dc5c10099 0x170432c40bf9a66 0xe343da401b8036))) (q (q (w 0xcb41be83950062 0x253c3108cc505ca 0x2f6c3e1816912aa 0x186443386bf0f82) (w 0x1ad409c898d0b7e 0x37600d80110d4a 0x2302076c90f0035 0x7840c940fb844a)) (q (w 0x209c07680e902d2 0x89422280fb0ef6 0x1774364801b01ba 0x16fc09c86190c5a) (w 0x2c05a401b8022 0x294455865301a6 0x2b8c38b40b5830a 0x1d4412c856b04a6))))))) (q (q (q (q (q (q (w 0x16fc448801b09da 0x1d9a06ec7bb0022 0x12a437740e98496 0x94c213891b07aa) (w 0x3b653b8a6d0ad6 0x9a467d85730d45 0x742c0800b001a 0x140c05288ab0ca6)) (q (w 0x31f41bb860101ba 0x1afc27687bb0382 0x1db42df862d1122 0x13400888670f86) (w 0x1342e0801b0ea2 0xc4c37d400b8ea2 0x84414f8718809b 0x1dd43f085710bda))) (q (q (w 0x16fc2ee801b006e 0x4e43648225088a 0x176401e8d1a806f 0x1d6c3a58755108a) (w 0x1a4c00d8501006e 0x9ec00888670d7e 0xf5457d403784fa 0x2d4297884510e6)) (q (w 0x96c01b80ed0a06 0x219c349863b09da 0x8942df862d1122 0x326413f80110246) (w 0x6c00580e90a02 0x2e00d80e90b82 0x23e401bc0bb0ea1 0x1c22c865c807b)))) (q (q (q (w 0x16442b882c50a72 0x16fc31681930d46 0x3ac09c86c9088a 0x894439814d14e2) (w 0x2c01e8011199e 0x1704074801a8017 0x6e487800b8016 0x6a05ac14d0a0d)) (q (w 0x333a01bc03711f2 0x2c008801b1182 0x6c2005c037044a 0x2e00580110b82) (w 0x1f0c3de876d07a1 0x6e01e800b0022 0x101a01bc44714d9 0x165424e844d07b2))) (q (q (w 0x142205dc615007b 0x157c413816b05da 0x122c12787850836 0x31e4108819707a2) (w 0x26342df85dd024a 0x1b5c1aa88450272 0x18ec164827d04f6 0x9745f240dd90ce)) (q (w 0xa7c2af86a1104e 0x3740cb8aa107a2 0x26342df85dd024a 0x1b5c1aa88450272) (w 0x219c31d82c904f6 0x376008801b0016 0x21c405d80b918a1 0x31643a287270e12))))) (q (q (q (q (w 0x122c240848f0ac2 0x65c55083d10926 0x21140928c791a66 0x1b5c1aa86d90cd2) (w 0x47464c827b10ce 0x3742e180110016 0x243c008800b0c92 0x65c10f80068177)) (q (w 0x132424086c1058a 0x4a4092854d19ae 0x219c36b83550266 0x1d6a003cccf0326) (w 0x1e1c13d821f0a72 0x1c3ba880b17de 0x64c66785bf0c5a 0xf601e8838800f))) (q (q (w 0x4400580070035 0x1e32c85c10176 0x1d8c3a5875d07a1 0x69c10488948017) (w 0x6e2ff86228023 0x1e943d1848118f1 0x13ac51c80bb800e 0x8bc5c387b681bb)) (q (w 0xf5425180650512 0x1a4c3dc830d1286 0x2e1450940e990ce 0x3b61de81610376) (w 0xc41ea81d906cd 0x3b627580ec81f7 0x90403287530dc5 0x211463c84a30916)))) (q (q (q (w 0xcb460e877306ce 0x3b428187f3111e 0x1b1c34980e901f6 0x1a94433828111fa) (w 0x170c2758a390966 0x10741d540ed81ba 0x28e407687bb0eb6 0x50206ec4eb01ba)) (q (w 0x2ec24c829b0316 0x1eb43d3876b0e9e 0x1eac43386d7165a 0x1b244c680070f36) (w 0x37435286b50272 0xe3c103815e81db 0xcb437c83d51426 0x31fc4a78c7d0346))) (q (q (w 0x1f043dd8bdb0a9a 0x1ad443386bf0f86 0x34741a540ff8d4a 0x15d41a183a1071e) (w 0x3b42e18c87084e 0x40e62c8c788203 0x34606881058026 0x34440780131021)) (q (w 0x27a2009c0dd0202 0x3ec1f08c871a22 0x4441a580970192 0x4c01883d509a6) (w 0x3b407f85bf1122 0x19d4239401381ba 0xeac23d82790192 0x219c31d8c790592)))))) (q (q (q (q (q (w 0x344082880281a3 0x223c1968c21183a 0x1a9435a86d90d12 0x140c06e80ed01fe) (w 0x1cdc42240d18026 0x31e41aa883a81db 0x17e405f80ed0a9a 0x219c36b86bf024a)) (q (w 0x16fc448811101a6 0x34401883d50696 0x37407f80130a06 0x1d6c10287628027) (w 0x4c3b0874b0eba 0x4e06e88670d7e 0x4c05d80631945 0x1c0098779000e))) (q (q (w 0x18c1ea8ada80c7 0x1eea031c0070e9e 0x2fda05dc5c301d2 0x84c10886db0346) (w 0x17741aa88450592 0x219c2df863b0dae 0x223c1a480bb000e 0x18c2e180130b5e)) (q (w 0x1eec4d687b8817f 0x34643386d70f86 0x34e4028c7d0e01 0x18c00980bf0ec9) (w 0x1b5c1aa83d081bb 0x1a9435a8d0310ce 0x223c19686490206 0x2fc2748a1b01ba)))) (q (q (q (w 0x9c205fc01300c6 0x8f462d83e514b6 0x3ec05d40dd8e7e 0x4c03180dd02ba) (w 0x2ee05f83d50b86 0x57405d80fb01a1 0x18c05f83d501ba 0xdb2009c5c30026)) (q (w 0xd24530847b19ca 0x1bdc31283fc80c7 0x298423d806307aa 0x1a8a031c7a50692) (w 0x211463c847d052a 0x18c3d688670c76 0xcc3d287a70ed6 0x18c18487a280c7))) (q (q (w 0x1c019874f14da 0x4c28085c306ee 0x20841448a8880c7 0x5e4259846d14ae) (w 0x2e8c64789e28177 0x1be410a84d9012e 0x2bc2d840bf8ea2 0x5e4536894512d6)) (q (w 0x13640008610815f 0x5840dd877d040e 0x187c0ae803102f2 0xa2405f80af0a06) (w 0xf545448279051e 0x5e425980bb0062 0x62e1801300c6 0x13b428b85ad1511))))) (q (q (q (q (w 0x18c0bc8001015f 0x1de2000c5c30026 0x170c0098001013a 0x7142d34063800e) (w 0x8f41f283250ac6 0x5e404e87ae8177 0x170c000801300c6 0x25c16785be817f)) (q (w 0x8f42b1853b04f2 0x2ec05f83d502ba 0x170c0bc8001013a 0x128a000c01300c6) (w 0x4ec2ac83d500ca 0x4e003800101de 0x284c03285f702c1 0x223c19689790346))) (q (q (w 0x4ec2ac878307aa 0x2d6c4994063802a 0x2e9c0318a1b013b 0x333c274813b07aa) (w 0x407780150026 0xa1c2b64013800e 0x4ec2ac83d50946 0x18c317813a80c7)) (q (w 0x4009800701de 0x2c42000c6590b82 0x2009c001000e 0x2b741714063921e) (w 0x314c00b8caf104a 0x45c0548c930112 0xa3c09d8a71002a 0x4c04980bb8ab2)))) (q (q (q (w 0x137445040938cb2 0x152c2da832d0a8e 0x68c0d289c5183a 0x30f447e86bf0446) (w 0x219c31b89d7191a 0x10743ba820d0d4a 0xf3428080010252 0x23e40c9809319c2)) (q (w 0x18c00986590176 0xea421584cc817f 0xd6445f80d9067e 0x310436c8c8d0b1e) (w 0x1d6c5a484af139e 0xddc1e680bf0eba 0x338447c81930a56 0x22a049c0630126))) (q (q (w 0x2ec04984e70c02 0x18c32c80130002 0x31fa045c6590b82 0x22c47c8ccf035a) (w 0x932049c0630002 0x314c64980fd00b2 0x17fc054808901c6 0x1564147813b022e)) (q (w 0x338406b8b9e80b3 0x22c66788f90002 0x7e402c40bb80c6 0x24c3c186010176) (w 0x196427686a50d6a 0x333c0d680130e82 0x18c47c80010116 0x2ee3e4855880b3))))))))) (q (q (q (q (q (q (q (q (w 0x188412483110c9d 0xd5c3ca8c2f0b72 0x21dc4ba8481090a 0x18ec31a89270a9a) (w 0x6b415086310dae 0x16405d8ce101ae 0x22c00088f9199e 0x170400980630e82)) (q (w 0x24c3c140598cb2 0x147433b409380c6 0x1afc0b180930a2e 0x834276886712be) (w 0x40458763035a 0x1d8a000c0590ea2 0x29c405d80938cba 0x22c03180130002))) (q (q (w 0x632c85c100b2 0x1e92009c3e310f1 0x4003874f0006 0x17543078bfc8007) (w 0x123c10982110172 0x348c46288cf07de 0x1a944388a93108a 0x1d543ad839f0dbe)) (q (w 0x964002874b0eba 0x166001852b0002 0x1d3c3d2800f0121 0xc6a007c001000e) (w 0x283c49388c50d26 0x116429586df10ce 0x282c3b080010eaa 0x4002875b063e)))) (q (q (q (w 0xe0a02cc059001e 0x162031c1f106d2 0x23cc0264059921e 0x1d743a58a0f112e) (w 0x2ccc5ab86e9073e 0x1d6c3aa839f0ec6 0xc0008059000a 0x3c00080048007)) (q (w 0xc02c800b0006 0x1669187a28007 0xe32c85c10005 0x314c41a81bb07ad) (w 0x2a4044806502c2 0x13ac1478a71022e 0x1c07786590966 0xb02007c0030ab2))) (q (q (w 0xa3c0078ccf04e6 0x1e0c3d082ef0ab2 0x3bc32c80010326 0xa3c44680070006) (w 0x1c00180ef0ab2 0x12dc48b400f8cb2 0xc4038404d82fa 0x45c0b1817d009a)) (q (w 0x1360c9878305de 0x1662f986e50eb5 0x32422f847919c1 0x87467d83c50c6e) (w 0xa3c13a826f012e 0xcb40c982ef0ab2 0x151c2a58a2e80e3 0x6b426e8adf199e))))) (q (q (q (q (w 0x7b428581f10346 0x43d082ef11f2 0x1c2045c20d0326 0x164196808b02c6) (w 0x235c46286a7001e 0x23e43c186df124e 0xc07781930f42 0x17040008659000e)) (q (w 0x2eb432c400f8cb2 0x17f400740598006 0xc077855900b2 0x1b2038c659000e) (w 0x325c0ee836b01ee 0x58404082e30052 0x14c6298271106a 0x4054808900ca))) (q (q (w 0x30ec0388a71022e 0x15641478059001e 0x1964003800301de 0x11e2000c6590b82) (w 0xa6400040038792 0x41a488b6800f 0xa627585ca801f 0xd2420784eb001d)) (q (w 0xa400040538002 0x1662c580008053 0x1b6000802901ce 0x14b2038cc7f1055) (w 0x1d0a040c80f17de 0x22663f87e70d1e 0x415b8085126d 0x246196863e8117)))) (q (q (q (w 0xd0c2ff85750f21 0x44b2896907c2 0x5c09e84f08173 0x2d1403f8c528177) (w 0x4f405d85ff05c6 0x1af431f87bf0686 0x22ac1e08031084e 0x39405c8503014a)) (q (w 0x1eb40dc85bf1122 0x2a5205cc0010ec6 0x1d144228d310926 0x219c36b80ed0172) (w 0xc404885348173 0x31fc3d588ab0a9a 0x1b7c35c85bf1122 0x31fc3b040918a06))) (q (q (w 0x1b5c5c589688177 0x217a05fc00110ce 0x24463f80c91676 0x2ec0d180bf0a06) (w 0x68c2e1806d0172 0x20604088108123 0x2e66678c7f0f05 0x68c03680810122)) (q (w 0x2ee11980008123 0x205fc2b90001 0x6fc00040d1837a 0x36611f800081af) (w 0x206ec0e70001 0xaac00040e381ca 0x39e153800081cb 0x2070c0e10001)))))) (q (q (q (q (q (w 0xacc00040e9855e 0x3ee15a800081ef 0x207fc2b10001 0x1c1134101856e) (w 0x41600381b28207 0x208ac1b90001 0xa94000411d8472 0x49615d80008247)) (q (w 0x234209bc2a90001 0x2494000413d800e 0x52e1df80008283 0x20afc3cf0001) (w 0x16dc000416583fe 0x6164b680008307 0x1b2a0c5c92b0001 0x2b140004197800e))) (q (q (w 0x69e21c8000834b 0x20d4c9870001 0x74c00041ab88ae 0x6c649e8000835b) (w 0x20d9c22d0001 0x275400041b588b6 0x6ee4f680008373 0x20dec0071799)) (q (w 0x11c400041bf88de 0x7165da80008383 0x30a20e9c9730001 0x1c06f41d7800e) (w 0x7664a9800081bf 0x206dc00701b5 0x30cc00041db989e 0x786648800083bb)))) (q (q (q (w 0x20f2cc9f0001 0x294400041e9923e 0x7fe11a800083f3 0x2102c6d10001) (w 0x13440004209899e 0x83e5bd80008417 0x2109cc950001 0x2da400042159362)) (q (w 0x88e27c8000843f 0x2059c0b30001 0x322400042258a42 0x8a64008000844f) (w 0x2116c7130001 0x29ac000422f901a 0x8d61ba80008467 0x2016c02d0001))) (q (q (w 0x70c0004239934a 0x8ee41980008387 0x173a027c04f0001 0x1a4000423f800e) (w 0x926543800080d3 0x2125c9c90001 0x270c000424f8b96 0x9662ef800084a7)) (q (w 0x20c8c1910001 0x47c000425b8bc2 0x9765728000823f 0x2061c0c30001) (w 0x62400040ad815a 0x6de00381b68313 0x212fc78d0001 0x179400042739a42))))) (q (q (q (q (w 0x9fe1b7800084eb 0x20b6c16d0001 0x5fc00040998132 0x86e10d800082ff) (w 0x2115c0070455 0x66c0004281869a 0x60c680008337 0xa8a003c0070f99)) (q (w 0x1d140e8820f05d2 0xe7c23d8d31055a 0x206c21e8a0f1616 0x1dec3b187e9104e) (w 0x1a4c22c87ad1022 0x1b436f88c510ce 0x11ec107418d8122 0x2b0c29a8b0b065a))) (q (q (w 0x219c34980890a9a 0x204044c6df0d72 0x2440d1806d031a 0x24603681a30172) (w 0x1bda05cc3bb02c1 0x1dbc0e6418d9a66 0x65c0e48844839b 0xc9c22a4197803e)) (q (w 0x10cc01886e701ea 0x58405c8a8b132e 0x494042807d00ee 0x38c12e80f70202) (w 0x32404b835e81eb 0xf7c018811109a6 0x2e2142c5bf1122 0xc40d6c25d035a)))) (q (q (q (w 0xa1e32988ab0192 0x1eb439884931301 0xa1428182870f4a 0x224443386d701ea) (w 0x3d603680910b7e 0x1d8c63e80b10de5 0x219c35f80f50eb6 0x1fa2058c06d0122)) (q (w 0x22207ac7450d1e 0x34fa044c0f5032e 0x38c044873d0db6 0x224408880090062) (w 0x22c064885f0b7e 0x243ab875a8013 0x244058808b01c6 0x137c387400980da))) (q (q (w 0x333c538878301c6 0x1b7c36b86b90012 0x20ba004c06d10ce 0x13a40e94089921a) (w 0x26004806d0123 0x22ac134803103f9 0x2c63168891014a 0x1dac3d3856f0e61)) (q (w 0x65e06e810081eb 0x33641d683230291 0x2d2c31c8503005e 0x5140fa81fb08f2) (w 0xef45ce86750102 0x58414481c500ca 0x68c08a80dd1436 0x1f2c259806d09d2))))))) (q (q (q (q (q (q (w 0x2408e81970012 0x1961478140805f 0x2401785590b86 0xbe0ab82c28013) (w 0xfcc3a5875d0add 0x25e441741458ca6 0x22440a280f48293 0x8ec0ee41458b7e)) (q (w 0x31fc3d541978426 0x7d61ea838e83bb 0x120fec2310fc5 0x604417400582e2) (w 0x27320b8c0890fda 0x3a20c0c1a301ae 0x2940c6421381b2 0x326c3f7418d89a6))) (q (q (w 0x140c36c885f0d12 0xa161a788aa8463 0x49a143c5bf1122 0x16042e989b30e9a) (w 0x843f780a30ed6 0x8c408786530222 0x1a4c2df88910a06 0x4e436487f310ce)) (q (w 0x2c2c42188588043 0x16fc448839f141e 0x1b6433488670d26 0x7f4093c6df0d72) (w 0x75a118c8670d7e 0x1c0405083ad1a62 0xc41ea811109a6 0x253c0d1802707be)))) (q (q (q (w 0x200c40284df18fe 0x1ae42df88910f46 0x9e275824f0dbe 0x273c6538cd71161) (w 0xe942138421078a 0x28469189430902 0x1b241bb84d3012e 0x9a2050c0d50272)) (q (w 0xcb40b589cf1206 0x1dec40d838f0096 0x348c63f83950752 0x24cc17283df0346) (w 0x18b40508031021a 0x1a9c43386930b7e 0x354275824f0dbe 0x26b4413404b804e))) (q (q (w 0x1bda050c8670dae 0x18cc196839503ea 0x1eb4596894f1a46 0x219c34980a10096) (w 0x13ac12786df0d72 0x12e0138729004e 0x40c199861b0bf5 0x15dc2158429048a)) (q (w 0x2cb40958c01129e 0x13bc1e682870f5a 0x9c02585030fe6 0x1b2436f86b906ee) (w 0x9e275824f0272 0xe5429883d51595 0x1d8c59983151226 0x219c3498761126a))))) (q (q (q (q (w 0x13ac12786df0d72 0xf7a013c009004e 0x16fc44881110062 0x384395404b81ae) (w 0x1d2c3ae856f0143 0x35c0b280c90096 0xa143d1404b804e 0x40e2df88910a06)) (q (w 0x120414389810f59 0x140c35288ed0206 0x12c04984e90496 0x412013c009004e) (w 0x27c40e485fb0c12 0x31fc2a685550916 0x20141568b0b03ce 0x22443ef87ff1006))) (q (q (w 0x219c35f86930b7e 0x2b0a025c6d90cd2 0x40e1cf809398a2 0x13ac127823118dd) (w 0x1ca424088670dae 0x10641bc8370820b 0x29445580d508c2 0x4142818453079a)) (q (w 0x12041d68103029a 0x19f4344804b1a46 0x16fc36c80051122 0x40e275831f049e) (w 0x2c2c0e883131501 0x1a4c3ef8803055a 0x1afc0fe86df0d4e 0x32402c412b90ce)))) (q (q (q (w 0x1a4c0b7812b0e52 0x102412784dd10ce 0x240138103000a 0x140c61a82808257) (w 0x9c00480050256 0x324018821a8257 0x742087c10f0226 0x2c2c156854d13e2)) (q (w 0x1f7c4018805141e 0x1afc0fe84090d26 0xe7c637414d90ce 0x1b5c0a68d230902) (w 0x9443ef414d90ce 0x8c42408c6e82d7 0x2940b588670dae 0x22440a685030ca6))) (q (q (w 0xc7c09580050b7e 0x9e00480270206 0x9d2081c3d502fd 0x108a013c0270252) (w 0x25c48d826112a2 0xa0408782c90a06 0x1b7c32188910d4e 0x1e9412784dd0b7e)) (q (w 0x43e013880f0eb6 0xc44c0845d0221 0x20461081a307be 0x202c3ad83d11022) (w 0x224440887fd0eea 0x1b7c35c88670dae 0x9c004810f0b7e 0x204081813a8103)))))) (q (q (q (q (q (w 0x2e9410c877c8207 0xf14285887902c6 0x13ac36f8cfb0d4e 0x1f84177824f09ba) (w 0x35c09d8103042e 0x64c052880f0b86 0x9c3d2875b0102 0x43e1ea809c8207)) (q (w 0xe64336412b802a 0x34d43af8679061e 0x1f845d082ef0d22 0x40c408813b0256) (w 0x1ff40408193014a 0x1d6c407880b0eea 0x9e00480270f4a 0x213a040c4eb034d))) (q (q (w 0x68c1c98cc305ca 0x253c63f83d5065a 0x200c40284df01a6 0xf2c3a9884481a7) (w 0xe541c7832d139e 0x3b454989f307aa 0x190c3bd881b18b2 0x1ae406986d70b7e)) (q (w 0x93c43386bf0dbe 0xef40b040ed89d6 0x40e25983d503b2 0x1ae4069848119ad) (w 0x93c43386bf0dbe 0x762069c0ed09d6 0x43c09d40ed87aa 0xa2446e412b802a)))) (q (q (q (w 0x12cc08a81fb02c2 0x93c09580d2829b 0x43a069c00909d6 0x40e275824f0206) (w 0x34c0818d330e05 0x13ac12780090256 0xe6a069c0270b86 0x2dcc17786ad0c56)) (q (w 0x20143f487f7073e 0x19a4349877b104e 0x1afc0fe86d90cfa 0x414025410390ce) (w 0x215c6374105863e 0x210c00685c4821f 0x56c5858a4b098a 0x43c1cf8a0f092a))) (q (q (w 0x1b5c33486b903fa 0x12c44886930d7e 0x1b6436f81050206 0x2418f85bf10ce) (w 0x12e275824f01a6 0xcd426f85eb000d 0xf3419a8678800f 0x33843d0827505de)) (q (w 0x40e0c98ccf0f06 0x19a435c815b000d 0x1f8436c86df0bb6 0x1d6c40787fd1022) (w 0x93c06981030096 0x1b6a003c00909d6 0x444165804b8062 0x190c448892d0eb2))))) (q (q (q (q (w 0x24a4585869b0d2a 0x2cc04c83f30192 0x34e11e802d01ae 0x34c081c4e904a5) (w 0x34e01380070012 0x17bc165804b1601 0xfcc064892d0c7a 0x8f406b80b30132)) (q (w 0x34c3ad87fd0206 0x2601380070012 0x29c412980e102d9 0x170c25980070012) (w 0x5244154007804e 0x9e2418c8c8013 0x68c025c071105d 0xf543d9405380a6))) (q (q (w 0x24da029c05307be 0x12a069c0d707c2 0x22a025c1a301ae 0x14c275804b044a) (w 0x125c1ec847280a7 0x4160c687668207 0x14e02980590121 0x176c089813111fd)) (q (w 0x31fc3b140918db2 0x31fc402410f8ec2 0x27c41441139006 0x12c08f412b8a06) (w 0x47e0da8ac08097 0x41601883d50209 0x12c1258503013a 0x52602980d709d2)))) (q (q (q (w 0x29411583b50fd9 0x5ac0188a6882d7 0x47c3d1416b9156 0x68c125850302d6) (w 0x176c0a480d706a2 0x35c27485bf0db2 0x268a08fc0530096 0x1d8c3aa87591666)) (q (w 0x5ac66e811e82d7 0x35c0d180530292 0x140c455844880a7 0x59208fc6d90bb6) (w 0x1eb2029c04b00a6 0x374029414983ba 0x140c220869c82df 0x217c3298097105a))) (q (q (w 0x1b642ed80c9000e 0x43c0d180d70292 0x52606b81a300a6 0x2b20bfc339103d) (w 0x1a7428141498292 0x1b6434485db08a6 0x324040885f012e 0x217c281882d0882)) (q (w 0x32400384530892 0x1b6434485db00a6 0x1d9c0b781490102 0x52603d81f68103) (w 0x87c2a180e1005d 0x14c66e80d705a6 0x5be3298448805f 0x6d628186d90bb6)))))))) (q (q (q (q (q (q (w 0x20401784e90495 0xbc0da8766805f 0xbe00380530192 0x77a029c02900b1) (w 0x14c017805981c2 0x1c40d180ac8103 0x642038c081105e 0x1c40e4c08109d2)) (q (w 0x4bc08d806880e3 0x75e07181d187e6 0x3240eb85a914f1 0x1c36c86890096) (w 0x204038802f0326 0x5cc3aa402f8392 0x12ec413404b8ec2 0x1c608980930d5a))) (q (q (w 0xbe00385c1005d 0x2e62040c5c1000d 0x319c40c8b950fd6 0xddc014802c82e7) (w 0x17d44014029805e 0xb4352892d0ece 0xfcc0a48503047a 0x13ac07085c103be)) (q (w 0xbc003806d034e 0xa602980c90052 0x185c03f8d0704d9 0x784003822f110a) (w 0x22029c02f023a 0x6c433a8479065a 0x47408081a3040a 0x14c0178377005a)))) (q (q (q (w 0x1fc0d240098052 0x1d0411788850c2e 0x68c2e08009021e 0x1c0f0811d0202) (w 0xbc1bb802d0052 0x9e424881608013 0x78405f81251932 0xcf404e4053805e)) (q (w 0x68c5878113021e 0x9e408e8101040a 0x2401483f31932 0x14c0178377005a) (w 0x9bc145813480a7 0x58404e861707aa 0x402036c0150246 0x494036809d823a))) (q (q (w 0x1d9c3a081e1017e 0x1c00480530b82 0x9da004c02f0052 0x47411386750476) (w 0xa449b8115005e 0x14e017809d0012 0x65a036c4c11931 0x1742087c02f022a)) (q (w 0xfcc0a981310086 0x8440b9822f0482 0x32644228617030e 0x176c08a815b00da) (w 0x1b7c35c88430db2 0x10e0d181130126 0x1c4036c1070b51 0x10c36c867d0326))))) (q (q (q (q (w 0x4e436487f30346 0x1c07f84e904a6 0x13a4129804b005e 0xbc0048053021e) (w 0x274017811d0052 0x1e00385c1005e 0xb2413c80670ecd 0x1c06485bf0c86)) (q (w 0x3840034009805e 0x243b3811b07e6 0x1e040802f023a 0x222004ca2114ad) (w 0x1ae4082863f065a 0x140c0d180298dbe 0x2cc27680071102 0xf3425f402f8506))) (q (q (w 0x10e28188090f62 0xb9449981fb0a35 0x13b444087670086 0xbe003802f0166) (w 0x1c44080290a05 0x2022014c0b309da 0x217c0a1805b1996 0x1ec43b387b3014a)) (q (w 0x41449982e50256 0x13b400388810a06 0xa405986d90cfa 0x178a014c1a3005e) (w 0x7140b081750186 0x7442768115000e 0x22014c0290166 0x262df81050c86)))) (q (q (q (w 0xbe08183e50875 0x29b41f184370875 0x2428989328087 0x6440598009820a) (w 0x10e07f80430a06 0x12e52b821900dd 0x12c1ea86f1027d 0x5b40ba86df0d72)) (q (w 0x170c017804303be 0xa407f819109ba 0xa60d180b3000e 0xbe42280310f11) (w 0x1dfc04483b502fd 0x20bc13d82111046 0x4b464c88450fda 0x176c0d187670f62))) (q (q (w 0x1ae42df86430db2 0x10e05980290dbe 0x1d9c0448aaf00c1 0x1ae40d181710166) (w 0x10c2e180b30dbe 0xf9449b40298052 0xa601481008087 0x178c018811f0ecd)) (q (w 0x170c06b84ed1102 0x45405d816102ea 0x5c2025c0070052 0x1b7c35c8085126e) (w 0xa40d1804b00a7 0x2f409a404b81ae 0x178c0ce819f07aa 0x1f40b081750aae)))))) (w 0x45400380770176 0x14c08b80d709da 0xa406b81a30096 0x14c02901b2))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8670951612623296028718),(1,8486488673287744471087),(2,8043708257722670956576),(3,1884206),(4,41210814525176559284718801056178749472),(5,128650511122462),(7,129207314800754),(8,11142315362309238022189),(9,136903627546738),(10,1761313),(13,120409946300530),(16,36225803771439073490311464117971705882),(19,4243188036150669582362),(20,1116992774622887982),(22,12281856078),(23,91262552375311),(25,119309226369078),(27,1121523315238363289),(28,79170139185167),(30,5050891985803742064346595903783026),(33,1053962723153625202),(36,23575307996202915434979338),(38,569520124079038965223455580193),(39,100615649935474),(43,120960977641626),(44,1269793),(45,68009715026031669142495374),(46,1058472921126355058),(49,6775072593529606585026371066912782),(50,16711606425),(52,79717680291870),(53,15033622624),(54,5030607102133806601609147729567767),(55,16644177953),(60,71032915307048244773888033),(69,1053962723153756314),(70,65289926773522866186215450),(71,569520124632220564321810636822),(72,65893172468404857925246990),(74,130872344540039350153633817),(76,100616723734642),(77,17614299425297769913979851183625953290),(78,12282314906),(79,117659959230487),(80,10402119708),(85,1121530463204868128),(86,136353334771758),(87,75264266387669292573155374),(88,8782719164657559062241960068907039),(89,129204562903086),(90,20267261987),(91,1008919578443186230),(92,810742502336348206),(93,1482931),(95,12685058205),(97,16644169774),(101,1012721393541430119660534341646),(102,75263712904279538611200114),(104,15772000427),(105,8080642291465842802734),(107,15771983918),(108,1466482),(109,1254513720396045434886),(110,1794203),(111,3320567071050024697862),(112,1286299),(114,12013887643),(115,12685041819),(116,12617924778),(118,113811064496174),(119,12214255649),(120,1558361475654434842),(121,1245217),(122,6715317457702084673562),(123,12617859226),(125,103366039781530),(127,12617924762),(128,11946770586),(129,1013430326977052786),(136,1288047087694594062),(138,11611234350),(140,67707889498576275437781023),(142,1499315),(143,8301998703547261378574),(146,12684992669),(147,579386165110126555680758554651),(151,10470162465),(154,10201727009),(155,12684976283),(156,420),(157,15033565217),(158,10537361498),(160,12349530265),(162,6715317457704299266074),(165,15705202735),(166,1121496924005982254),(167,1008926177123106846),(168,513468638280368134),(172,463901001343295505),(174,1008926172962357278),(175,129758144315438),(176,12081004712),(178,11409768562),(181,1053962173396893726),(182,8375578500523533156398),(183,86446497956982118374694938),(186,127004935774254),(188,127005875298350),(189,1117009268505239666),(190,126455045496879),(192,8265123243001819955246),(193,1540266),(194,129207784259738),(196,74962034928262586548764719),(197,136904365744242),(198,6715263409007521685518),(199,101716906573991),(201,704545),(202,8265123215508593377328),(204,1040455770146414638),(205,15772000413),(211,1058470171877425198),(212,16376103026),(213,129203757498414),(214,93468824289326),(216,12416622746),(217,824252201572737178),(218,8301998703547261378586),(219,1342132619454013450),(220,101167352037490),(221,9150639004040094359666),(222,91284894117780385517895718),(223,12617883694),(224,1022418831782789166),(225,129204428587054),(226,1482909),(230,62262557609412077239222278),(231,824258247879999602),(233,15168397426),(234,8302021240248908120221),(237,103915124400158),(239,1277985),(240,12617965722),(241,571994192503022838055887429655),(242,10402668577),(244,12617752690),(246,166029410254886),(252,103366375219314),(253,94019452526638),(255,846769099258085422),(256,69520835506110756309753871),(257,833264898251276334),(260,128654807089199),(261,128653196148783),(263,120960977551517),(265,12617859186),(266,100616723710066),(268,97318121644078),(269,129202952192046),(273,129205233991726),(276,986388935117963421),(278,136901345632370),(279,12684951709),(281,103366375194738),(282,128657558978607),(283,12148170866),(284,1121523313090568306),(286,12282388594),(287,34458075442046894512341026),(291,1121523314097201198),(292,1040440377856041074),(294,954876934013198478),(295,15772434478),(300,127005875159086),(301,8523418179786486661166),(302,12148097178),(303,12617728114),(306,481935193746874447),(309,103371201177185291808202822),(313,1058466873409642653),(319,129208119345198),(320,86446866464004036719018015),(321,16644833313),(328,5050854833395951128523527764975646),(329,1843230),(352,517972787932479526),(358,8302012232489628852247),(368,1053965467771535390),(369,14228750536),(379,1035907085977788447),(380,7261870192064704909931283600498710),(386,9150404763523022577690),(396,106393737249296278226206736),(411,12765556771658379026443),(416,127248593081348227167084566),(426,3113061),(433,113813212414094),(434,9150639022733335093335),(448,1504246261309063182),(462,103915459821614),(465,27808651527870649867673614),(467,113812742193227),(471,247617025176164644919093821456),(472,554663029665478130531295748128),(484,126457998663727),(490,113809185431598),(494,14295916658),(497,14430134386),(498,14698569842),(502,1040455772025569327),(504,1504255607157866510),(505,1277980),(506,6774572423133787505701355407032334),(507,64383085321286005657092240),(508,50583642456090),(509,1711496516294574176),(512,557107777653434323411017146399),(513,1040428282355720238),(514,517963990832963606),(515,73752592536779443454320793),(517,1585320400987529296),(518,856683826994317094600625569815),(521,1540279456911474758),(522,1540279456911474710),(524,1540278906820018198),(534,8043708210992822616093),(535,1040445326933696657),(536,8043613682685285965914),(545,1013430876934242385),(549,12322780866295170981919),(551,481935193209561117),(552,127008761389254),(553,470998320466051795553780915749505871372314),(554,7896026202244900970510),(560,1558296054712647754),(561,1558296054712647706),(562,940939010205192681889120657434),(563,1558295504352788506),(592,118209782366374),(594,24696889392),(597,11141234737),(601,136901479964718),(602,1751943688910815247),(604,1121523315976249390),(605,4243233072146943696927),(609,2031713),(614,1585320401323098192),(617,17594266599438),(618,3948040130968699535377),(619,43432789852177),(624,19109721492803252088469610600157429766),(625,194621209362531),(626,8633846428353745231919),(627,129208120270962),(628,15705358563),(629,15436898419),(630,15705333875),(637,123709286916303),(639,123709622419609),(641,1753174),(657,1117019716348993582),(660,247614305093061503704348508170),(667,571992983282032842037309366318),(676,26297162157928486757777430),(682,58830382293040),(684,15033630753),(685,15906472108),(703,1504313882482171974),(707,134155586650226),(708,134154512908402),(713,11437373169107428753439),(714,136905641074802),(715,136905640812658),(716,579421831557859770564293869599),(718,136355884990579),(719,134704403030131),(720,1058466322378367130),(721,8560329705974532849870),(735,432),(740,1040432129639333934),(744,222653386407942),(745,224852409663494),(747,3449143),(748,13577857593819712462878),(749,3514655),(760,32342455257719094366240774),(765,1747451636638908488),(767,121510733349021),(768,1121523315976560841),(769,103915862761628),(770,136903761952921),(771,557135886064202096774431907871),(780,3547439),(784,202317320814639),(790,3547447),(796,7895909108658951815200),(799,986402131404865678),(805,1044962122311327951),(807,4317051569790144544820),(808,12766110732555360362522),(809,10551929453568162258970),(813,100616455241842),(820,3514703),(823,554652754386361290527830343824),(824,8523382168583801094294),(829,127008023109787),(830,3514711),(836,3514715),(850,416),(853,134705007009907),(854,103367400792108542871592982),(856,123159127916625),(858,3416427),(859,123709286916241),(860,3481963),(868,3449203),(870,75264635128894884081279129),(876,428),(878,70730425570698803507068954),(879,424),(884,59378997002272),(886,9150548930937900752922),(890,12617969311018801094687),(894,113259361976353),(895,1823983689890258959),(904,846825948758500336892750979094),(906,986399382491603098),(910,8523368653384993406999),(916,7932536850888888934426),(928,10469253151),(934,15052993577442018517068),(943,463918595677175822),(952,9663938590),(958,96768433111086),(961,126458870415393),(970,13577857603715317104687),(976,123159127375905),(980,123709890822301),(991,136901614207129),(1001,93694961001327506592374815),(1015,8043744286519219970071),(1017,1666451723256750181),(1021,1058473471284658290),(1027,15100739608),(1033,123159932805150),(1038,995414828620832910),(1048,1364706691409035286),(1054,1360112928807968785),(1061,1058459725644046478),(1064,71032915316054894205812850),(1067,981897974974750798),(1071,17594266632214),(1075,413),(1079,10551974489564368805902),(1084,136903292002418),(1086,8670987648019868516524),(1088,1117019716349255887),(1090,123709756686493),(1093,1121523315909517519),(1098,11142297321521979711530),(1106,1040440377856114857),(1109,10551929453568162258958),(1110,1013423728900579470),(1119,3514721),(1122,3481935),(1124,255041945181199821217651351566),(1131,3481903),(1134,12349530278),(1135,29058531360),(1136,981897974974726225),(1138,3449175),(1139,10588822941716789379103),(1140,463901001410535438),(1142,3416445),(1147,1058472919716937842),(1150,3416411),(1159,385056),(1161,1053905541636317214),(1166,8265123215508995563547),(1172,123159933321309),(1177,1053962173465280654),(1179,1053962723422486682),(1183,34760565381070958293868591),(1187,55616786528941771532173456),(1189,136349642858551),(1191,199018786078794),(1198,11031603344631304355874),(1199,26391433527334),(1215,7416487435123968778406),(1220,1117016964818419826),(1222,3449191),(1227,120410617782426),(1228,8486511180284925698087),(1235,1914056233065988110),(1245,71032952232058840738758770),(1250,911156513674562002119505051682),(1254,8634085152673193787434),(1255,53332421525578),(1265,1040449725517127830),(1277,7785504860),(1285,129208119345182),(1288,10551893420373096783894),(1289,96768432914478),(1303,1657384043010449455),(1308,129207784661199),(1312,15167873138),(1313,9664077854),(1323,96768164479022),(1324,2028466291749552967052931537059846),(1325,1121511768352768114),(1334,127008090284239),(1336,15033663521),(1340,856725237389638826925274415130),(1341,1121520566325100658),(1342,10551893412126692392977),(1345,981863890114265169),(1349,120960977617053),(1353,53332488618016),(1355,8154429267762761384050),(1363,4243215057748501389391),(1368,481935193209544730),(1391,1008919572671488015),(1399,124807925784691),(1419,644071375254192175),(1421,1040455773099507878),(1433,15704367134),(1444,119853277749278),(1445,1008921775722152029),(1466,124806650757288),(1478,1035941169831927838),(1488,8265123242997524987979),(1492,1117019163639275559),(1493,11437373169657520111647),(1494,16711286817),(1501,202317387923503),(1505,1630361895557537869),(1525,78617229123610),(1526,1711496515891724378),(1527,128657893728352),(1538,936862535234707471),(1540,113256207884318),(1547,108202661326189092844003375),(1554,16644243489),(1559,21475295279),(1560,12618469225971206258775),(1562,287),(1563,17044175241230),(1564,981863890114289680),(1565,127005942538409),(1576,128656685768782),(1578,1121498023584800798),(1591,1711496515086417998),(1597,16711385121),(1598,202317320953873),(1606,517964540790104090),(1619,203417369329699),(1625,104580717400684026562592794),(1633,93469629595694),(1636,202317388120111),(1639,128657893703713),(1641,119857237147681),(1643,876636),(1644,53332488683552),(1646,1450016),(1648,123159932780577),(1655,6979977264),(1657,343),(1661,47834259308566),(1664,10551893420373029634070),(1695,3221479453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6b2025c2190805 0x4ba014c0290186 0x6b40b083d5024a 0x24ca029c0f704ba) (w 0x18606b8a570a22 0x1cc2033c5990f3d 0x1eb43cf87a3089e 0x122464640718e9e)) (q (w 0xc14040c75900ef 0x140c07080dd07e6 0x35c27680071102 0xa2044c0290192) (w 0xb3442f409381ba 0xcc216816b0302 0x20c1f98421084e 0x68c064807b01c2))) (q (q (w 0x24c06b80890052 0x140c2298a788067 0x176c34480930066 0xa406480890db2) (w 0x1dc669403381ae 0x32406e80e107e6 0xa401980778326 0x1cc401387a48067)) (q (w 0x140c42f80a503c6 0x140c06b8008804f 0xa406e867b1482 0x1c2004c0070066) (w 0x201c0b585bf012a 0x109428985c30882 0x290403d80830842 0x4dc0d180dd03d2)))) (q (q (q (w 0x2400380d70052 0x1bb40b540898066 0x68c06480890126 0x2600480d70052) (w 0x77c014813703d1 0x2b4004c0330012 0x2265f58cc28067 0x25603d80830849)) (q (w 0x32404480ad95de 0x2401981a70ece 0x47a044c0930052 0x33740e140bd8062) (w 0x1d9c04485c3017a 0x38469f83f28113 0x4440188a13040e 0x176c00480290192))) (q (q (w 0x2ac405040bd8db2 0x2f43b187590eaa 0x32404480930066 0x1dc01440338052) (w 0x2540da40338066 0x29042e185130ece 0x1c01980090efa 0x16466e80290192)) (q (w 0x47412d40098052 0x2429184ed01ae 0xb740bd4029800e 0x6c40b082490602) (w 0xddc0dc865b0466 0x8f42508115005a 0x8f412d85c902f2 0x1c00485230052))))) (q (q (q (q (w 0x109c679826a8013 0x21bc1f8871a8053 0x6042ed8669000a 0x35c0d1816b0db2) (w 0x2d2c549806a8067 0xe5417183db010e 0x7ec030839106c6 0x7142e085150a36)) (q (w 0x58405d80ff04aa 0x2430081150972 0x16606b84ed000e 0x16cc171881d00ad) (w 0x18fc28883870686 0x134a02bc00714ae 0x1dc42d580c70e3a 0xf5428b8019028e))) (q (q (w 0x170402b803103f6 0x95c12a81b1038a 0x12e40b080bb01fe 0x1c0048601022a) (w 0xa6014850280af 0x51c3b880c70121 0x18401883d50032 0xbfc02b80290b66)) (q (w 0x1704300805905ca 0x9540e283f30362 0x58405d80ff04ae 0x2406b84ed0972) (w 0x1e9200cc115000e 0x22ac3d380b70e9a 0x3d43d240298196 0x2fba02bc10d014a)))) (q (q (q (w 0x159202cc4f50e9a 0x174c02c81cd06f6 0x105442f800d003a 0x176c014805719f6) (w 0x219c35f86d90cfa 0x342ec875a801b 0x147429282e306a6 0x219c35f8009000e)) (q (w 0x342d185b2801b 0x140c09c86c9194e 0x24dc06983c507b6 0x7141f981b10b82) (w 0x58405d80ff04ae 0x1c00484ed0972 0x3606b8019022a 0x238421380cf0119))) (q (q (w 0x5ac0c08a93085a 0x238200ec0d70346 0x9c014ca93019e 0x24a40b58181003a) (w 0x7141f98019001a 0x58405d81a30b82 0x2406b84ed0972 0x3666e8115000e)) (q (w 0x5842e081c514e1 0x1c06b84ed0972 0x360068009022a 0x9c040401981ba) (w 0x19ec00e40278a06 0x3841f98929004e 0x170407280c90032 0x660048007001a)))))) (q (q (q (q (q (w 0x170400c80e114e1 0x1dc2006c009001a 0x6601883d5031a 0x12b428783ff0155) (w 0x12c0b0822f0a6e 0x6449b8051049e 0x265c33886ab0a06 0x170403e808508e6)) (q (w 0x97408080f7035a 0x6600680070012 0x91c0b0812501ed 0x237c33f401d85fe) (w 0x167c2d9842704d6 0x81c0af855b05be 0x149c20182e50712 0x66c11781c1048e))) (q (q (w 0x9e127821b0446 0x1eb43d28c7d0ded 0x16fc43380b10d7e 0x1d6426a86f280af) (w 0x166521875b0ec6 0x13b40cc822f01ed 0x74281802700c3 0x6400680070012)) (q (w 0x9e4738280803b 0x9c3d183cd0745 0x140c0b1815d004f 0x180c49489e30efa) (w 0x21403e803107aa 0x88c2e083f3043a 0x1c00480b30436 0x1ae00e8019001a)))) (q (q (q (w 0x14741708cd90231 0xdc3258929084e 0x1c004888b14da 0x15a01bc0ed09da) (w 0x3dc02c821d0c06 0xdc28180ed0202 0x1c276819902c2 0x7403585c1001a)) (q (w 0x3412e80190012 0x66c0008160803b 0xde2c980668003 0x34003800100c1) (w 0x53a000c01d0032 0x2bbc2128503004e 0x180c494877d02c6 0x1f42e083f30062))) (q (q (w 0x86c111821d010a 0x34004824f0166 0x9e000801d0032 0x2fb41aa81271239) (w 0x5841ce80310222 0x1b5c36c85db18de 0x15e0a7892910ce 0x13b40cc800101ee)) (q (w 0x74013800d000e 0x170400440018032 0x6006825d0002 0x660b780810e55) (w 0x32343ac80210ff9 0x176c00c85031252 0x37433d85030db2 0x324003837701c2))))) (q (q (q (q (w 0x122465940198002 0x6aa00ec7590e56 0x176c0888031015a 0x1fba010c0c90db2) (w 0x217c01088fd0ca2 0x93c064814f0d4a 0x2382010c5c11252 0x24a436e8a930e52)) (q (w 0x194c28180c90b82 0x1b642ed8689003a 0x38401080c900e2 0x24000801901ba) (w 0x66c02581608003 0x662e08a710276 0x13b40cc80530115 0xf5405c401d800e))) (q (q (w 0x245d6802181da 0x290c13d89c4804f 0x98c3a580691666 0x8bc07d821d006e) (w 0x16fc316816301de 0x71c0c988670d7e 0x9c58d816118f6 0x642768199003a)) (q (w 0x3400080150a02 0x31ea00cc0070012 0x24000801d81c2 0x74006825d0032) (w 0x295a000c0090002 0x632006c3d50432 0x66281800b005e 0x91c0ba82ff001a)))) (q (q (q (w 0x1c000827f0012 0x295c02f80fc803b 0x9e10c802b0342 0x190426b88bf0631) (w 0x12ac37482cb18a2 0x9c02880590d62 0x1084171809700e6 0x162452d85a50b2a)) (q (w 0x170454b83e305fa 0x242938175048e 0xc40194027800e 0x4540d08a570f7e) (w 0x86400c402b8b82 0xc7408a81610056 0x10c1a880270602 0x97c06c82c3003a))) (q (q (w 0x149c0ba800104fe 0x4540b0824705ca 0x30e200cc0070012 0x176c052885714fa) (w 0x273436c80051526 0x592002c6b100b2 0x217a00cc0010032 0x169402c80c1013e)) (q (w 0x6a406e814714b6 0x7a403d808300ea 0x3242e082ff001a 0x9fc0728175026e) (w 0x1c00482470002 0x1410c897e801b 0x169421085030602 0x20c0d480dd14b6))))))) (q (q (q (q (q (q (w 0x68c13f85c100f6 0x2412380e5026e 0x4006800702ea 0x1600c811502c2) (w 0x36407480e10585 0x7609281e8801b 0x296c02c866f08a9 0xc4041807501ba)) (q (w 0x9fc2e080e7073a 0x1ec000801d02aa 0x6fc00380090cf6 0x640008021001a) (w 0xb0c109400d800a 0x37402b81828043 0x1704070802102aa 0x64003827f0012))) (q (q (w 0x16000800d000a 0x58429984dd0971 0x1c0b2801d0346 0x153436f86b901c2) (w 0x170400281df199e 0x1c000827f0012 0x118446f868a800b 0x16cc1038427032a)) (q (w 0x144c286832d14ae 0x165c1ea8933049a 0xf740d883c504fe 0x170443c83e51252) (w 0x140c5815702da 0x3600380090002 0x46431c83b11505 0x140c0a3894700b2)))) (q (q (q (w 0x60401481448033 0x24a400c800b001a 0x4c1f2807f0a06 0x6c443c827f0b82) (w 0xfcc0ff825504ba 0x140c5815702da 0x8b400380010012 0x2e0008009000a)) (q (w 0x77c2ac80bf0d99 0x1411b85970016 0x600480010b82 0x2cc11181b30c05) (w 0x854259877d015e 0x23741448203029a 0x4003800902f2 0x1403d8258800b))) (q (q (w 0x1c32000c0070002 0x163b3882b02b2 0x802003c90f0001 0x8340f681ef112a) (w 0x235c5d481ec8013 0x68c005c0010dbe 0x4e2758184801b 0xc4612805b0009)) (q (w 0x20ac08b800111d2 0x4a40008815041a 0x20ac49f87ec800b 0x4c1f9882f000a) (w 0x64c07787670236 0x16000800d000e 0x360e5895d036d 0x4e110827b04c5))))) (q (q (q (q (w 0x266200cc1a30201 0x6200ec0010b82 0x7413481ed043a 0x3bc0c980a50252) (w 0x4e42eb86df11ae 0x17043ad40198002 0x345dd85bd0992 0x7b40f8827d003e)) (q (w 0x5a4617820d0026 0x643a5875d0ec2 0x1a9447680ef0a56 0x235c43386bf0c76) (w 0x409c85d70dbe 0x862e08cce8033 0x7c413e80410be2 0x745d5801303da))) (q (q (w 0x41068129094a 0x219c35f80ef0326 0x4e42eb86df11ae 0x2e341ca8c048027) (w 0x8344a781f105ca 0x244c0b482c10c42 0x6400987610ec6 0x1b7c35a86bf11ae)) (q (w 0x64c00086a510ce 0x16002800701de 0x1b7a009c16912bd 0x175c3e94019934e) (w 0x9e17c8418803b 0x3322014c28d1875 0x822015c4f309ea 0x37a017c001023a)))) (q (q (q (w 0x7c4011803382ce 0x1e8456f8d010032 0x186436c85db014a 0x2d42e081930b7e) (w 0x4a422c85bf0c32 0x4003820d0236 0x14740db85668047 0xb942e885190c1a)) (q (w 0x35467d816302ce 0x34041e6801903e2 0x2943d08ce115be 0x16fc30c86d90bb6) (w 0x17040c988670d7e 0x8c2df8619016a 0x1c0778129041a 0xfb2011c52b0002))) (q (q (w 0xb9404281010a7a 0x126c1e2820f19f6 0xfcc07185c3110a 0x40c980ef014a) (w 0xde003811b0046 0x11841c0847b0885 0x33ec18582f109c2 0x45c0238809079a)) (q (w 0x2d436c86890cd2 0x1afc01585bf0c32 0xd04213800110ce 0x1fb40c980a50272) (w 0x3bc01180370b86 0x8d4011c501000e 0x12ec67040378002 0x64c01085c10f42)))))) (q (q (q (q (q (w 0x8c01b8365000e 0x1182010c0070326 0x14a452c83f506b6 0x38c1f9402385e2) (w 0x1062e087ec806f 0x4a461b804715be 0x1c0c980ef014a 0x8400280c90002)) (q (w 0x8a401485c28043 0x2b7c10680190346 0xe02021c12914e2 0x7541ca87ed008e) (w 0xf1408b8415084e 0x126c107832d110a 0x64c36c867d0cd2 0x13b429e809c8097))) (q (q (w 0xb941ca84db08a2 0xcb408b844b0702 0x19a4025810b0fda 0x170424d820f0db2) (w 0x46c01b804307e6 0xde0008021000e 0x170c021c28f11b9 0x2b7c10681f102c6)) (q (w 0x4a42df86190ab2 0x1c01085c10097 0x1d0400340518002 0x13841f7846080a7) (w 0x33ec18582f10046 0x1b643448669080a 0x10041fa4023879a 0xfe4270848505ce)))) (q (q (q (w 0x8c08380a308ce 0x140440483cd066e 0x2d436c86890cd2 0x1b243f985bf0c32) (w 0x14400a81930272 0x8400080370096 0x8e02887ed000e 0x8c01bc0470fd9)) (q (w 0xa011c00100a2 0x38c023875f065a 0x64c3c18a710f42 0x14c1e488848007) (w 0x8c01080070006 0x5f406240038002 0x25c213828f0086 0x33843568aa70506))) (q (q (w 0x45c3c187a10ab2 0x10e0c986d90cfa 0x1b6433e806d0e21 0xc02185c10326) (w 0x400380210046 0x1c00180430082 0xe00080230042 0x86071842f0e29)) (q (w 0x17fc17183db1515 0x18042e1402394e2 0xd241a184ed0046 0x29c409d80030042) (w 0x28e40174041800e 0x38c02084eb000a 0xbe001800714e2 0x126c10783490295))))) (q (q (q (q (w 0xc0008053110a 0x1e4003402f805e 0x34409280fa8083 0x16cc2938b748087) (w 0x87407f87bf017e 0x13742bb857d0b1a 0x4e4364819b07da 0x64c1e68cfb05ca)) (q (w 0x119c01883a68097 0x14636c8689186e 0x32402584ed07d9 0x33ec21382e500a2) (w 0xc07780a50dea 0x33841e6855914e2 0x64c00086d90cfa 0x1564032802f000e))) (q (q (w 0x62025c5c3000e 0x4040d18057841a 0x1b2426e857d043a 0x32408483ed0272) (w 0xf3467d82e500a2 0x3bc05280011012 0xc2e0802f0326 0x50202cc04b000e)) (q (w 0x78438f81250862 0x101a02fc13d0242 0xee427d813507ee 0x181c3d48097084e) (w 0xb9417d8cfb0826 0x1b6433e8003022e 0x1860038193079a 0x2dd42be821d1149)))) (q (q (q (w 0x5dc0b0406789ba 0x167403080670a36 0x17040f08125017e 0x17c1e681390d92) (w 0xbc025805300b2 0x14c07080070326 0x33ec17280508097 0x3bc00280a50192)) (q (w 0x33841e6804b0006 0x1940038193005e 0x1c14180070ab2 0x252c02d870c80a3) (w 0xc401a81eb1756 0x2c05280c9186e 0x18b408b80ef000a 0x64c000804b0b7e))) (q (q (w 0x14c00380030b82 0xc402b400b80a2 0xee430382e5115a 0x68c41e870d0326) (w 0x186408e80e10202 0x2c000805f0b7e 0xc02885c100a6 0x17ea001c02f000e)) (q (w 0x38c2d084b5060e 0xc3ae874b00c6 0x28bc2a9851d0002 0x22fc30c86bf0816) (w 0x219c67787630cd2 0x64c2aa86d90b7e 0x8340038a710eb6 0x3232005c0010006)))))))) (q (q (q (q (q (q (w 0x1d643a580db1026 0x11400381930006 0x16fc30c8063007e 0x33bc28e86d90cd2) (w 0x1d54604800b041a 0x1c3ad81330002 0x7940f0400b8006 0x29c43ad802903b6)) (q (w 0x13b430080228053 0x4ec01080410686 0x26a011c00714e2 0x15a420584cd0aa6) (w 0x132c618838a805f 0xcb4012802f072a 0x14ac40989cf08c6 0x19f4106875b0eba))) (q (q (w 0x1afc36c88bf0d12 0xf341bb800110ce 0x64c00180230eb2 0xcec2304025800e) (w 0x29c263840d01b6 0xfb4172841904d6 0x3bc01284ed0ec6 0x19f43ad81330e96)) (q (w 0xf3400086d90d12 0x64c00180230eb2 0x1c0018029000e 0x12005c00b0b86) (w 0x2c003875b03ca 0x1942ac40058006 0x1d6c00380050986 0xc3b385c10006)))) (q (q (q (w 0x25c064804e8007 0xb40008a110222 0xb400080470006 0x74a002cc350006) (w 0x26ea005c00309ce 0x21f40b082db0a4e 0x2144273818b01a2 0x3cc003402389ce)) (q (w 0xa624f8272804b 0x9e472898d004d 0x612011c0030045 0x30dc00c80c90346) (w 0xbe00184e70002 0xb8c19680f114f5 0xc4084884b11ee 0x23f40118601005e))) (q (q (w 0x2c1068ce10d4a 0x29409d80150002 0x139c00380ef0326 0x1c09488150006) (w 0x184c2eb80268017 0x1e8456f82ef03e2 0x3a00ac0010326 0x147c327400f8006)) (q (w 0x16e46648485090e 0x9f413d800d08ca 0xec08481a31756 0x1a2447686bf0bae) (w 0x219c09c88e90026 0x3c67086d90d4a 0x14ac001820d002a 0x202c0778193014a))))) (q (q (q (q (w 0x1e0c09489990eea 0x2e00080070016 0x68c54588310011 0x31c07f810101f2) (w 0x406682e3002e 0x94014860501c6 0x260018a0b171a 0xf14462857f08f1)) (q (w 0x4e13485490c52 0x8740218c550011 0x1d840b480250026 0x282c5c680e30002) (w 0x18640de40098006 0x71c60b860d0d52 0x25c14881510ba2 0x232401f80450012))) (q (q (w 0x45c2958c09041a 0x1d840b4874b0326 0x181400080ef1416 0xc00381df0052) (w 0x4ec00787a1004a 0x26005875b000e 0x460b804502a1 0x342de400f8006)) (q (w 0x99a006c27d04f6 0x7c007800d0092 0x64c10681ed11d2 0x263446b800102d2) (w 0x4e436f88ed0bae 0x14ac00488130d4a 0x1c077813b00aa 0x282c3b0875d0e96)))) (q (q (q (w 0x1c14180030016 0x2e05480248013 0x196c13881cf031d 0x8f404c80d10016) (w 0x22006c0250006 0x1c0ef800d0b82 0x83446482f6801f 0x1adc3fd86fd0072)) (q (w 0x7541908317072a 0x40c27f834905c6 0x126c0718029041e 0x3bc0c981170002) (w 0x77c012800d0012 0x20aa009c003000e 0x3c009801580ba 0xc0ef800d0012))) (q (q (w 0x74474401f800e 0x5a40c980470272 0x3c000801f0fda 0x1c0ef800d01de) (w 0x560018014803b 0x1bc1628b1700b5 0x5a409c85d71756 0x4009801d002a)) (q (w 0x34004819301de 0x9400381df022e 0x260078767001e 0x640f881af0065) (w 0x2943d08adf1a02 0x1b7c46b81290eea 0x360c986d90bb6 0x6c30280170655)))))) (q (q (q (q (q (w 0x8401e83430712 0x188428e8395001a 0x4ec0128795041a 0x4a443386bf01d6) (w 0x24667800303be 0x1164000800701de 0x161c2c683fa801b 0x34274808f043a)) (q (w 0x4a443386d7014a 0x3bc00480010006 0x14a2006c0070326 0x9941cc844b035e) (w 0x333c3d08ba1139a 0x1b7c46287751016 0x335a007cce10326 0x4e5e183af090a))) (q (q (w 0x1a7c0b186ff03e1 0x4c26e84e30a2e 0x1b7c46b80030002 0xc4400783770a02) (w 0x1e5410686210a3a 0x1dd4405813b00aa 0x1ad466788670d7e 0x2400081290d4a)) (q (w 0x36003800d19c2 0x2eac121827d047d 0x1e0c4cc808f0022 0x1b7c2eb88d7001a) (w 0x4a440587750272 0x240008ccf014a 0xc003819301de 0x16341f28588801b)))) (q (q (q (w 0x188426489fb01b2 0x219c35f875b0006 0x1c0048ccf001a 0x335c667400f8002) (w 0x1c0078b490012 0x1c141800d0eb6 0x58c005865a801b 0x68c001800103e6)) (q (w 0x6ea005c6df11ae 0x9400182390516 0x4600181f8801f 0xa2c007804d0371) (w 0x264272802d004a 0x77c0048001001a 0x4e003813b0006 0x2c02381db0021))) (q (q (w 0x3401680990026 0xc000800703be 0x82a006c5c10017 0x59c2f840118192) (w 0x7c4417827d04f6 0x18ec1068c2f03de 0x1afc01586df11ae 0x34004800110ce)) (q (w 0x3401b800701de 0x4461b40138002 0x4009805b0062 0x64c07780a50012) (w 0x94003811703be 0x3403780030016 0x360058293000e 0x8bc1194005800a))))) (q (q (w 0x15c000401181c6 0x140ef80990346 0xc0168001008e 0x440b54005801a) (w 0x77c04c800f0346 0xc0168377000e 0x160028009001a 0x1427489890311)) (w 0x2c006823d0b82 0x180010012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h60 h61 h62 h67 h73 h79 h95 h96 h97 h123 h125 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4126,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3495⟩,⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1406 32),(R u62 Z2332 62),Z3726⟩,⟨Z721,(R (R Z1794 u67 67) u97 97),Z2594,Z3908⟩,⟨Z970,(R Z1982 u55 55),Z2948,Z4017⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4148,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,(R (R Z2219 u111 111) u123 123),Z3561⟩,⟨Z529,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2368,Z3774⟩,⟨(R u32 Z783 32),(R u98 Z1837 98),(R u56 Z2654 56),Z3931⟩,⟨Z1021,Z2020,(R Z3017 u126 126),Z4039⟩⟩,⟨⟨Z317,Z1288,Z2256,Z3618⟩,⟨Z614,(R (R Z1550 u96 96) u126 126),(R u63 Z2402 63),Z3829⟩,⟨Z818,Z1877,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2060 u120 120),(R u128 (R u127 Z3296 127) 128),Z4059⟩⟩,⟨⟨Z385,Z1349,(R Z2297 u61 61),Z3680⟩,⟨(R u73 Z650 73),(R u98 Z1740 98),Z2511,Z3880⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1922 34),(R u56 Z2875 56),(R Z3975 u79 79)⟩,⟨(R u82 Z1121 82),(R u73 Z2103 73),Z3351,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4131 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1184 32),Z2170,Z3517⟩,⟨(R u73 Z486 73),Z1424,(R u62 Z2339 62),Z3739⟩,⟨Z726,(R u34 Z1800 34),(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨(R u18 Z983 18),Z1997,(R (R Z2961 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R Z1259 u9 9),Z2224,Z3577⟩,⟨(R u73 Z541 73),Z1481,(R Z2379 u126 126),Z3792⟩,⟨(R u32 Z787 32),(R u98 Z1841 98),(R Z2699 u120 120),(R Z3938 u60 60)⟩,⟨Z1032,(R u56 Z2028 56),Z3112,Z4043⟩⟩,⟨⟨Z322,(R u18 Z1303 18),Z2261,Z3633⟩,⟨Z618,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2450,Z3837⟩,⟨(R (R Z828 u79 79) u96 96),Z1892,(R (R Z2752 u119 119) u125 125),(R Z3959 u60 60)⟩,⟨(R u18 Z1077 18),Z2067,Z3319,Z4079⟩⟩,⟨⟨Z400,(R (R Z1367 u31 31) u59 59),Z2307,Z3686⟩,⟨(R (R Z668 u69 69) u79 79),Z1752,(R (R Z2537 u81 81) u97 97),Z3884⟩,⟨Z935,(R u98 Z1938 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3981⟩,⟨Z1135,(R u34 Z2119 34),Z3446,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2185,Z3536⟩,⟨(R u73 Z492 73),Z1436,Z2344,Z3756⟩,⟨(R Z748 u31 31),(R u34 Z1811 34),Z2630,(R Z3919 u79 79)⟩,⟨(R u82 Z999 82),(R (R Z2009 u111 111) u119 119),(R u62 Z2972 62),Z4027⟩⟩,⟨⟨⟨Z300,(R Z4165 u60 60),Z300,Z300⟩,Z1265,Z2241,Z3589⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),(R u63 Z2388 63),Z3800⟩,⟨Z792,Z1855,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z1043,Z2039,Z3117,(R Z4048 u60 60)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R u82 Z1325 82),Z2267,Z3641⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R Z2459 u64 64),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1904 u69 69) u97 97),(R u62 Z2762 62),(R Z3965 u79 79)⟩,⟨(R u82 Z1103 82),(R Z2089 u9 9),Z3325,Z4087⟩⟩,⟨⟨Z405,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3703⟩,⟨Z706,Z1764,(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z941,(R u98 Z1948 98),Z2921,Z3995⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3463,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4142,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1214,(R Z2196 u59 59),Z3543⟩,⟨Z517,Z1447,Z2357,Z3763⟩,⟨Z778,(R u98 Z1827 98),(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R u82 Z1009 82),(R u56 Z2014 56),Z3001,(R Z4032 u60 60)⟩⟩,⟨⟨Z310,(R u73 Z1273 73),Z2252,Z3613⟩,⟨Z607,Z1532,(R u63 Z2396 63),Z3806⟩,⟨(R u32 Z796 32),Z1868,Z2732,Z3950⟩,⟨Z1051,Z2046,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4055⟩⟩,⟨⟨Z380,Z1337,Z2276,Z3661⟩,⟨Z638,(R u34 (R Z1729 u2 2) 34),(R u128 Z2475 128),Z3874⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),(R (R Z2801 u120 120) u126 126),(R Z3971 u79 79)⟩,⟨(R u82 Z1114 82),Z2096,Z3335,Z4097⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1394,(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨Z716,Z1777,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨Z961,Z1962,(R (R Z2934 u59 59) u61 61),Z4005⟩,⟨Z1161,(R u98 Z2148 98),Z3488,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4127,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3496⟩,⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1411 32),Z2333,Z3732⟩,⟨Z722,(R (R Z1795 u67 67) u97 97),Z2597,Z3909⟩,⟨(R u18 Z972 18),(R Z1983 u55 55),Z2958,Z4018⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4149 u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),Z2370,Z3784⟩,⟨Z784,(R u98 Z1838 98),(R Z2671 u60 60),Z3933⟩,⟨Z1023,(R u56 Z2021 56),(R u128 Z3108 128),Z4040⟩⟩,⟨⟨Z318,(R u18 Z1290 18),Z2257,Z3619⟩,⟨Z615,(R (R Z1552 u96 96) u126 126),Z2435,Z3830⟩,⟨Z821,Z1880,(R Z2749 u119 119),Z3955⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2063 u120 120),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4060⟩⟩,⟨⟨Z386,(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3682⟩,⟨(R u73 Z651 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2512,Z3881⟩,⟨Z917,(R u98 Z1932 98),(R u56 Z2878 56),(R Z3976 u79 79)⟩,⟨Z1129,(R u73 Z2106 73),Z3384,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4133,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1187 32),Z2172,Z3521⟩,⟨(R u73 Z488 73),Z1428,(R u62 Z2341 62),Z3741⟩,⟨Z729,(R u34 Z1801 34),(R (R Z2620 u55 55) u59 59),Z3915⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨Z288,(R Z4156 u60 60),Z288,Z288⟩,(R Z1260 u9 9),Z2228,Z3578⟩,⟨(R u73 Z542 73),Z1490,(R Z2380 u126 126),Z3793⟩,⟨(R u32 Z789 32),Z1850,Z2700,(R Z3940 u79 79)⟩,⟨Z1037,Z2029,(R u128 Z3114 128),Z4044⟩⟩,⟨⟨Z323,(R u82 Z1316 82),Z2262,Z3635⟩,⟨Z620,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2453,Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u69 69) u97 97),Z2753,(R Z3961 u79 79)⟩,⟨(R u18 Z1083 18),Z2070,Z3321,Z4081⟩⟩,⟨⟨Z401,Z1375,Z2311,Z3688⟩,⟨Z671,Z1754,(R (R Z2538 u81 81) u97 97),Z3885⟩,⟨Z937,(R u98 Z1942 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3983⟩,⟨Z1141,(R u34 Z2122 34),Z3456,Z4111⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z4138,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u56 (R u32 Z1200 32) 56),(R Z2191 u59 59),Z3539⟩,⟨Z497,Z1440,(R u62 Z2345 62),Z3758⟩,⟨(R Z749 u31 31),(R u34 Z1813 34),Z2636,Z3922⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R Z2989 u60 60),Z4028⟩⟩,⟨⟨Z302,(R u73 Z1267 73),(R Z2247 u60 60),Z3591⟩,⟨Z599,(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3801⟩,⟨(R u32 Z793 32),Z1860,(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨Z1044,Z2041,(R Z3121 u123 123),Z4051⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R u82 Z1329 82),Z2268,Z3642⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R Z2460 u64 64),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R u62 (R u56 Z2767 56) 62),(R Z3967 u79 79)⟩,⟨(R u82 Z1107 82),Z2091,Z3327,Z4088⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z1391 u123 123),(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨Z707,Z1765,(R u34 (R u18 Z2557 18) 34),(R Z3897 u79 79)⟩,⟨Z948,(R u98 Z1950 98),Z2922,Z3997⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2132 34),Z3464,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4143,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1230 u96 96) u120 120),Z2198,Z3553⟩,⟨Z518,Z1464,Z2359,Z3764⟩,⟨(R u32 Z780 32),(R u98 Z1828 98),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R u82 Z1010 82),Z2016,Z3007,Z4034⟩⟩,⟨⟨Z314,Z1274,Z2253,Z3614⟩,⟨Z611,Z1534,(R u63 Z2398 63),Z3809⟩,⟨(R u32 Z797 32),Z1872,Z2736,Z3951⟩,⟨Z1053,Z2052,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4056⟩⟩,⟨⟨Z382,Z1341,Z2281,Z3663⟩,⟨(R Z639 u9 9),(R u98 Z1735 98),(R Z2483 u111 111),Z3875⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),(R (R Z2805 u120 120) u126 126),(R Z3972 u79 79)⟩,⟨(R u82 Z1115 82),(R u73 Z2097 73),Z3337,(R Z4099 u60 60)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1395 32),Z2329,Z3721⟩,⟨Z718,Z1778,(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨(R (R Z964 u67 67) u81 81),Z1965,(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨Z1167,(R u98 Z2151 98),Z3489,(R Z4122 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4128,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3498⟩,⟨(R u73 (R u65 Z452 65) 73),(R Z1418 u60 60),(R u62 Z2335 62),Z3733⟩,⟨Z723,(R (R Z1796 u67 67) u97 97),(R (R Z2615 u55 55) u59 59),Z3911⟩,⟨(R u18 Z974 18),(R Z1984 u55 55),(R (R Z2959 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4150 u60 60),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨Z531,Z1478,(R Z2376 u126 126),Z3787⟩,⟨(R u32 Z785 32),(R u98 Z1839 98),Z2681,Z3934⟩,⟨Z1025,(R u56 Z2025 56),(R u128 Z3109 128),Z4041⟩⟩,⟨⟨Z319,(R u18 Z1297 18),Z2258,Z3620⟩,⟨Z616,(R u32 Z1623 32),Z2446,Z3831⟩,⟨(R (R Z826 u79 79) u96 96),Z1881,(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨(R (R Z1074 u69 69) u81 81),Z2064,Z3317,Z4062⟩⟩,⟨⟨Z388,(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3683⟩,⟨Z654,Z1746,Z2513,Z3882⟩,⟨Z922,(R u98 Z1936 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3978 u79 79)⟩,⟨Z1130,(R u73 Z2109 73),Z3385,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2174,Z3524⟩,⟨(R u73 Z489 73),Z1429,Z2342,Z3745⟩,⟨Z735,(R u34 Z1802 34),Z2623,(R Z3916 u60 60)⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),Z2965,Z4025⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4159,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1262,Z2230,Z3579⟩,⟨Z548,(R Z1494 u95 95),(R Z2381 u126 126),Z3794⟩,⟨Z790,Z1852,Z2706,Z3941⟩,⟨Z1038,(R u56 Z2031 56),(R u128 Z3115 128),Z4045⟩⟩,⟨⟨Z336,(R u82 Z1319 82),Z2265,Z3637⟩,⟨Z621,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2456 u64 64),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1901 u69 69) u97 97),(R u62 (R u56 Z2755 56) 62),(R Z3963 u79 79)⟩,⟨(R u18 Z1088 18),Z2076,Z3323,Z4083⟩⟩,⟨⟨Z403,(R Z1388 u95 95),Z2320,Z3691⟩,⟨(R Z694 u30 30),Z1756,(R (R Z2539 u81 81) u97 97),Z3886⟩,⟨Z938,(R u98 Z1943 98),Z2912,Z3985⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3460,(R Z4112 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4139 u60 60),Z184,Z184⟩,(R u56 (R u32 Z1202 32) 56),(R Z2193 u59 59),Z3540⟩,⟨Z498,(R Z1442 u96 96),Z2351,Z3759⟩,⟨(R Z750 u31 31),Z1824,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R u82 Z1007 82),Z2011,Z2994,Z4029⟩⟩,⟨⟨Z308,Z1268,(R Z2249 u60 60),Z3594⟩,⟨Z600,(R Z1498 u125 125),(R u63 Z2392 63),Z3803⟩,⟨(R u32 Z794 32),Z1866,(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨Z1046,Z2042,(R u62 Z3194 62),Z4053⟩⟩,⟨⟨Z353,(R u82 Z1331 82),Z2269,Z3651⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R Z2461 u64 64),Z3868⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R u62 (R u56 Z2768 56) 62),(R Z3969 u79 79)⟩,⟨(R u82 Z1109 82),Z2093,Z3328,Z4091⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3716⟩,⟨Z713,Z1769,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z950,Z1955,Z2932,Z3999⟩,⟨Z1156,(R u34 Z2134 34),Z3465,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4144,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,Z2205,Z3559⟩,⟨Z519,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2362,Z3765⟩,⟨Z781,(R u98 Z1829 98),Z2647,Z3929⟩,⟨(R u82 Z1011 82),(R u56 Z2017 56),(R Z3013 u126 126),Z4036⟩⟩,⟨⟨Z315,(R u73 Z1277 73),Z2254,Z3615⟩,⟨Z612,(R (R Z1548 u96 96) u126 126),(R u63 Z2399 63),Z3823⟩,⟨Z814,Z1874,Z2745,Z3952⟩,⟨Z1058,Z2055,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4057⟩⟩,⟨⟨Z383,Z1343,Z2285,Z3665⟩,⟨(R Z640 u9 9),(R u98 Z1736 98),Z2488,Z3877⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),(R u56 Z2871 56),(R Z3973 u79 79)⟩,⟨(R u82 Z1119 82),(R u73 Z2100 73),Z3339,Z4103⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1399 32),Z2330,Z3722⟩,⟨Z719,Z1780,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R (R Z966 u67 67) u81 81),Z1971,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨(R Z1176 u95 95),(R u98 Z2152 98),Z3491,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4130,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1182,Z2166,Z3505⟩,⟨(R u73 Z455 73),Z1423,(R u62 Z2337 62),Z3735⟩,⟨Z725,Z1799,(R (R Z2616 u55 55) u59 59),Z3912⟩,⟨(R u18 Z981 18),Z1985,(R (R Z2960 u123 123) u125 125),Z4022⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4153,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1256 u9 9),Z2223,Z3575⟩,⟨Z532,Z1479,(R Z2378 u126 126),Z3789⟩,⟨Z786,(R u98 Z1840 98),Z2682,Z3935⟩,⟨Z1027,Z2026,(R u128 Z3110 128),Z4042⟩⟩,⟨⟨Z320,(R u18 Z1302 18),Z2259,Z3632⟩,⟨Z617,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2448,Z3835⟩,⟨(R (R Z827 u79 79) u96 96),Z1886,(R Z2751 u125 125),Z3958⟩,⟨Z1076,Z2065,Z3318,(R Z4063 u60 60)⟩⟩,⟨⟨Z392,(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3684⟩,⟨(R u73 Z663 73),Z1751,Z2525,Z3883⟩,⟨Z934,(R u98 Z1937 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z3979 u60 60) u79 79)⟩,⟨Z1132,Z2117,Z3445,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1192 56),Z2179,Z3525⟩,⟨(R u73 Z491 73),Z1430,(R u62 Z2343 62),Z3749⟩,⟨(R Z747 u31 31),(R u34 Z1810 34),Z2624,Z3918⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R u62 Z2971 62),Z4026⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4160 u60 60),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u73 Z1264 73),Z2236,Z3582⟩,⟨(R u73 Z554 73),(R (R Z1495 u95 95) u125 125),(R u63 Z2385 63),Z3799⟩,⟨(R u32 Z791 32),Z1854,Z2719,Z3943⟩,⟨Z1039,Z2033,(R u128 Z3116 128),Z4047⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R u82 Z1323 82),Z2266,Z3639⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R Z2458 u64 64),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1903 u69 69) u97 97),(R u56 Z2757 56),(R Z3964 u79 79)⟩,⟨(R u18 Z1089 18),(R Z2086 u9 9),Z3324,Z4085⟩⟩,⟨⟨Z404,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨(R Z695 u30 30),Z1763,Z2541,Z3895⟩,⟨Z940,(R u98 Z1944 98),Z2920,Z3993⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3462,Z4114⟩⟩⟩,⟨⟨⟨⟨Z185,Z4141,Z185,Z185⟩,Z1211,(R Z2195 u59 59),Z3542⟩,⟨Z512,(R Z1446 u96 96),Z2356,Z3762⟩,⟨Z777,(R u98 Z1826 98),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨(R u82 Z1008 82),Z2013,Z2995,Z4031⟩⟩,⟨⟨Z309,(R u73 Z1271 73),Z2250,Z3596⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3805⟩,⟨Z795,Z1867,(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨Z1048,Z2044,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨Z361,(R u82 Z1332 82),Z2273,Z3654⟩,⟨Z634,(R u34 Z1719 34),(R u128 Z2473 128),Z3873⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2789,(R Z3970 u79 79)⟩,⟨(R u82 Z1113 82),(R u73 Z2094 73),Z3333,Z4093⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3718⟩,⟨Z715,Z1770,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z952,Z1958,(R (R Z2933 u59 59) u61 61),Z4002⟩,⟨Z1158,(R u98 Z2145 98),Z3467,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4147,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z522,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2364,Z3773⟩,⟨Z782,(R u98 Z1836 98),(R u56 Z2653 56),Z3930⟩,⟨(R u82 Z1012 82),(R u56 Z2019 56),(R Z3016 u126 126),Z4038⟩⟩,⟨⟨Z316,(R u73 Z1280 73),Z2255,Z3617⟩,⟨Z613,(R (R Z1549 u96 96) u126 126),(R u63 Z2401 63),Z3826⟩,⟨Z816,Z1875,(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨Z1064,(R Z2058 u120 120),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4058⟩⟩,⟨⟨Z384,Z1344,Z2294,Z3670⟩,⟨(R Z643 u9 9),(R u98 Z1739 98),Z2499,Z3879⟩,⟨(R u82 Z914 82),(R u34 Z1918 34),(R u56 Z2872 56),(R Z3974 u79 79)⟩,⟨(R u82 Z1120 82),Z2102,Z3341,Z4104⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u32 Z1400 32),Z2331,Z3724⟩,⟨Z720,Z1789,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1979 u55 55),Z2946,(R Z4013 u60 60)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3493,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
