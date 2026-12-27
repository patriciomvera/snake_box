import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2562325 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (lf 100617059377319) (lf 1663051) (lf 110016382146554406048989228)) (node (node (lf 43431850270727) (lf 827422) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 53331750412305) (lf 136905641238713)) (node (node (lf 12282175639) (lf 128655343566906) (lf 12282175639) (lf 12282175639)) (lf 4094074901) (lf 16711950537) (lf 3408175)) (node (lf 10551960966121102983190) (lf 103366643761306) (lf 123709823778976) (lf 3375457))) (node (node (node (lf 2617434119) (lf 128652524994576) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 129207314768011) (lf 1695919)) (node (node (lf 113811198697611) (lf 14630469667) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688749) (lf 132505178579089) (lf 3227907)) (node (node (lf 17044376608787) (lf 15369617486) (lf 17044376608787) (lf 17044376608787)) (lf 101717107957927) (lf 120960977617098) (lf 3506487)) (node (lf 2214830105) (lf 103916399599773) (lf 1941733) (lf 3211625))) (node (node (node (lf 92919001391241) (lf 15369175064) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 14832738507) (lf 1990771)) (node (node (lf 5570256915) (lf 100067235512366) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 14698569875) (lf 3211543)) (node (node (lf 102814874558603) (lf 126458870415456) (lf 102814874558603) (lf 102814874558603)) (lf 66524279136281) (lf 53332555702301) (lf 3178821)) (node (lf 319523) (lf 696397) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 13624270987) (lf 10469810204) (lf 13624270987) (lf 13624270987)) (lf 3020251149) (lf 12322848423588720623630) (lf 66528306159701)) (node (node (lf 99516339626131) (lf 119858981978166) (lf 99516339626131) (lf 99516339626131)) (lf 133602945179827) (lf 1728711) (lf 3522847)) (node (node (lf 88521223397517) (lf 131956831289446) (lf 88521223397517) (lf 88521223397517)) (lf 1116994424494424216) (lf 6510338127) (lf 3457359)) (node (lf 1876137) (lf 13893165191) (lf 59930565173291) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 9663963152) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 50033081278475) (lf 1080994218402152652)) (node (node (lf 25840603750411) (lf 16107044894) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 53331750363153) (lf 7852630109)) (node (node (lf 1253401) (lf 13825065027) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 1794139) (lf 3522863)) (node (lf 1318945) (lf 4094124077) (lf 106994141352965631956762658) (lf 3514795))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 15637749927) (lf 1053962173263995018) (lf 62129722695729)) (node (node (lf 7674566190327676371080) (lf 1876003) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703087) (lf 132506252353681) (lf 3326211)) (node (node (lf 50031738724379) (lf 133054732320846) (lf 50031738724379) (lf 50031738724379)) (lf 101167352135846) (lf 990912328639266970) (lf 3391803)) (node (lf 6509830173) (lf 4094107681) (lf 57731273482279) (lf 3391851))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 15906513101) (lf 1666395641519816754)) (node (node (lf 14161191059) (lf 119858445107246) (lf 14161191059) (lf 14161191059)) (lf 63225610018867) (lf 6241820755) (lf 3522841)) (node (node (lf 120409073868939) (lf 136354475212896) (lf 120409073868939) (lf 120409073868939)) (lf 8120639529) (lf 123709890977997) (lf 3293509)) (node (lf 1368227) (lf 1876169) (lf 108807456308923179341512744) (lf 3391859))) (node (node (node (lf 7453250302387237781643) (lf 131951865233436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 14027448523) (lf 8121131093)) (node (node (lf 954862087250813074) (lf 126456051843126) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213631667) (lf 14094483606) (lf 3260709)) (node (node (lf 121508719763613) (lf 133056611369066) (lf 121508719763613) (lf 121508719763613)) (lf 33539064422427) (lf 6375989279) (lf 3260753)) (node (lf 1026919682631073954) (lf 5436416071) (lf 1630362445917470762) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 102264245534736) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 99740291233316286277107722) (lf 1974503)) (node (node (lf 43432789794823) (lf 11678277678) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 114912858316945) (lf 208914994790492)) (node (node (lf 10268893333) (lf 15435874371) (lf 10268893333) (lf 10268893333)) (lf 1499191) (lf 12765570287955625001034) (lf 3162419)) (node (lf 53328528793629) (lf 4094124085) (lf 1089999767986790562) (lf 3342691))) (node (node (node (lf 11208351879) (lf 95667712540696) (lf 11208351879) (lf 11208351879)) (lf 12416524425) (lf 6241755211) (lf 1657386792527921200)) (node (node (lf 7674638256168252833928) (lf 15704342563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 63228026183699) (lf 3482023)) (node (node (lf 50029859659787) (lf 15369715802) (lf 50029859659787) (lf 50029859659787)) (lf 100617260679318) (lf 53332555817037) (lf 3350935)) (node (lf 6509830161) (lf 175925887434784) (lf 1612345298024710182) (lf 3539307))) (node (node (node (lf 2885902347) (lf 10940022812) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 8707854109071898132620) (lf 133605898215603)) (node (node (lf 12013756563) (lf 126455514972206) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 1745107) (lf 3391773)) (node (node (lf 981886983818403978) (lf 15705350250) (lf 981886983818403978) (lf 981886983818403978)) (lf 101717107974297) (lf 123709890928797) (lf 3342663)) (node (lf 368681) (lf 1630279) (lf 136904835915977) (lf 3539315))) (node (node (node (lf 112710479093899) (lf 1335326) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 13893165199) (lf 1103514964915290292)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 8929043885775664726162) (lf 1843401) (lf 3211559)) (node (node (lf 8117414157133615939732) (lf 136355683172466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 1585320401457348640) (lf 3342675)) (node (lf 56628540153895) (lf 1646791) (lf 15772442795) (lf 3506557)))) (node (node (node (node (lf 1006706695) (lf 123154966773776) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 120410282221707) (lf 1925327)) (node (node (lf 96216999387275) (lf 12483584058) (lf 96216999387275) (lf 96216999387275)) (lf 11745419407) (lf 132506252353743) (lf 3129438)) (node (node (lf 12416458905) (lf 16643981379) (lf 12416458905) (lf 12416458905)) (lf 1396146674501828646) (lf 121510733439179) (lf 3359031)) (node (lf 2214846481) (lf 499765) (lf 893029) (lf 3457383))) (node (node (node (lf 13356032135) (lf 113259898847256) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 7315529805) (lf 16175145137)) (node (node (lf 1812127763) (lf 16241279011) (lf 1812127763) (lf 1812127763)) (lf 97318524526737) (lf 16309199059) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 133055537627226) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 3825655849) (lf 6241869853) (lf 3473729)) (node (lf 123705863905425) (lf 614467) (lf 1908841) (lf 3375473))) (node (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (lf 8633913991695749628042) (lf 44535523106831) (lf 1099011914909499570)) (node (node (lf 46731190542357) (lf 136351119769646) (lf 46731190542357) (lf 46731190542357)) (lf 92487031301390908245950482) (lf 2007253) (lf 3408159)) (node (node (lf 85835946946058649289785356) (lf 16242221170) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136901614297241) (lf 1008927827197264028) (lf 3342667)) (node (lf 1417379) (lf 13893181639) (lf 8855486620552901755048) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 548894) (lf 112711552868493) (lf 112711552868493)) (lf 12684992653) (lf 62127843434573) (lf 206716307144808)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 4094074931) (lf 1646745) (lf 3244331)) (node (lf 18144022454295) (lf 102816351084699) (lf 15101305041) (lf 3490139)) (node (lf 56628540137479) (lf 14027399305) (lf 7315742797) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 50033081294923) (lf 132507057873101)) (node (node (lf 25840603766799) (lf 1875998) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 62127843434513) (lf 16712114361)) (node (node (lf 12282159251) (lf 131953878499386) (lf 12282159251) (lf 12282159251)) (lf 7852236853) (lf 15101141145) (lf 3440943)) (node (lf 10551960966121102983182) (lf 102816283967642) (lf 1859683) (lf 3408225))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 1053962173398221003) (lf 1080992568866095278)) (node (node (lf 783705509597364358) (lf 14631067738) (lf 783705509597364358) (lf 783705509597364358)) (lf 3288719401) (lf 132506252353737) (lf 3260675)) (node (node (lf 17044376608779) (lf 126457662455886) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957911) (lf 990912328639266970) (lf 3522871)) (node (lf 53328528777241) (lf 103916332548268) (lf 2007269) (lf 3309929))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 90067113590792198824411146) (lf 15906480331) (lf 64329148555315)) (node (node (lf 5570453523) (lf 102266258800686) (lf 5570453523) (lf 5570453523)) (lf 1080961229026328744) (lf 16309182611) (lf 3375385)) (node (node (lf 120407060603019) (lf 128657893703776) (lf 120407060603019) (lf 120407060603019)) (lf 3825639449) (lf 6510321693) (lf 3195205)) (node (lf 352291) (lf 11953940565911115726914) (lf 66527500754985) (lf 3506545))) (node (node (node (lf 11476885643) (lf 15369207836) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 12322848423588720590862) (lf 66528306159669)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 102816485367955) (lf 1728663) (lf 3178789)) (node (node (lf 121506840682651) (lf 133056342933606) (lf 121506840682651) (lf 121506840682651)) (lf 1531963) (lf 6510338079) (lf 3490127)) (node (lf 1482925) (lf 15503777927) (lf 59930564976683) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 58829174300683) (lf 1080994218402152620)) (node (node (lf 43432789794827) (lf 16241279006) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 62128917192721) (lf 7852630077)) (node (node (lf 10330428900450345598996) (lf 14630469699) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12685090997) (lf 51133398278219) (lf 3178801)) (node (lf 18144022470681) (lf 4094124061) (lf 133606435250403) (lf 3539297))) (node (node (node (lf 11208302727) (lf 10200793112) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 1053962173398212746) (lf 62129722499121)) (node (node (lf 7674638247921714299016) (lf 1335397) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688721) (lf 8855446076609906966728) (lf 3350935)) (node (node (lf 32437673615379) (lf 136353267253326) (lf 32437673615379) (lf 32437673615379)) (lf 101167352135830) (lf 120410617757850) (lf 3473723)) (node (lf 2214797329) (lf 4094042145) (lf 1612345848116297798) (lf 3441003))) (node (node (node (lf 1812062219) (lf 136349643374616) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 14027432077) (lf 1666395641519685682)) (node (node (lf 10403111059) (lf 123156980039726) (lf 10403111059) (lf 10403111059)) (lf 63225878454323) (lf 7852433491) (lf 3244315)) (node (node (lf 837755303000948874) (lf 15435874405) (lf 837755303000948874) (lf 837755303000948874)) (lf 8120639513) (lf 123709890977949) (lf 3342661)) (node (lf 1400995) (lf 1745101) (lf 108807751456828358694338600) (lf 3424627))) (node (node (node (lf 9887797121270329483274) (lf 133051376877596) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234829) (lf 14027448463) (lf 8121131061)) (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 133602945163411) (lf 1843413) (lf 3309861)) (node (node (lf 121508719730829) (lf 136355146301546) (lf 121508719730829) (lf 121508719730829)) (lf 11584825526706189451290) (lf 1843297) (lf 3162451)) (node (lf 1368103) (lf 7047028807) (lf 1630362445917274154) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 9664225296) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 120410416455883) (lf 1974479)) (node (node (lf 43433863536647) (lf 12214255651) (lf 43433863536647) (lf 43433863536647)) (lf 11879702699) (lf 123709085573321) (lf 208914994790460)) (node (node (lf 10268893321) (lf 15704342595) (lf 10268893321) (lf 10268893321)) (lf 31339772796967) (lf 12765570287955625000986) (lf 3277107)) (node (lf 18144022437905) (lf 4094124077) (lf 1876069) (lf 3359079))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 7315497035) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 15704809578) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 12470404363979179180050) (lf 3514795)) (node (node (lf 50031738740763) (lf 126458467762266) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 6510321755) (lf 3375425)) (node (lf 88521223381137) (lf 175925887369248) (lf 15504007367) (lf 3244397))) (node (node (node (lf 5033385995) (lf 95667980976156) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 1695823) (lf 134156727894226)) (node (node (lf 14161240211) (lf 128654538260526) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 14832804051) (lf 3490077)) (node (node (lf 981886983751221386) (lf 16107044965) (lf 981886983751221386) (lf 981886983751221386)) (lf 136901614297269) (lf 123709890863261) (lf 3162443)) (node (lf 827445) (lf 56630151028807) (lf 136904835915945) (lf 3309941))) (node (node (node (lf 112711552835723) (lf 11677319198) (lf 112711552835723) (lf 112711552835723)) (lf 12685025453) (lf 936862535504150670) (lf 1117027413064843444)) (node (node (lf 30238650327059) (lf 12482797626) (lf 30238650327059) (lf 30238650327059)) (lf 8929061900174174208146) (lf 2040033) (lf 3309863)) (node (lf 8117414157133615939724) (lf 1414162721943142426) (lf 12986944728738600452128) (lf 3359067)) (node (lf 30239724199943) (lf 13490512009) (lf 1062978719843958954) (lf 3539325)))) (node (node (node (node (lf 1543626759) (lf 9664503824) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 129206375243915) (lf 1925295)) (node (node (lf 113809185431691) (lf 1335363) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 123709085573265) (lf 3162371)) (node (node (lf 12416393353) (lf 119860592590926) (lf 12416393353) (lf 12416393353)) (lf 1396146674501828630) (lf 121510733439131) (lf 3408183)) (node (lf 53328528793617) (lf 499757) (lf 958565) (lf 3506535))) (node (node (node (lf 7305658333200028598407) (lf 119856968712216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 7315628109) (lf 132507057856721)) (node (node (lf 3422740499) (lf 16241680498) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 14295916691) (lf 3244303)) (node (node (lf 85232590957988797898440714) (lf 136354072559706) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 3825655833) (lf 6510321749) (lf 3506497)) (node (lf 88521156264080) (lf 680003) (lf 66528037642343) (lf 3408241))) (node (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 52232104534087) (lf 133605831098546)) (node (node (lf 46732801187861) (lf 102266795671606) (lf 46732801187861) (lf 46732801187861)) (lf 92487031319405306755432466) (lf 1745045) (lf 3440927)) (node (node (lf 85837127663781805736280084) (lf 16643981413) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 995415378645057692) (lf 3359055)) (node (lf 1482915) (lf 15503794375) (lf 9150634525732254580904) (lf 3408249))) (node (node (node (lf 1171471) (lf 13825064990) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 53331750412361) (lf 1693419988130267192)) (node (node (lf 10268893331) (lf 12483076154) (lf 10268893331) (lf 10268893331)) (lf 7852171315) (lf 2039961) (lf 3309867)) (node (lf 18144022421519) (lf 846779546229620890) (lf 15101304993) (lf 3539291)) (node (lf 88858040197222780681601030) (lf 1908937) (lf 7315742765) (lf 3441023))))) (node (node (node (node (node (lf 155659) (lf 85771570872336) (lf 155659) (lf 155659)) (lf 100616656707719) (lf 58829174317131) (lf 130307900154029)) (node (node (lf 43432789811215) (lf 15435874334) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 62128917192781) (lf 16712016057)) (node (node (lf 12282159239) (lf 133053390143546) (lf 12282159239) (lf 12282159239)) (lf 12416622771) (lf 16711950489) (lf 3457327)) (node (lf 10551960966121102950414) (lf 1548349) (lf 63229100089443) (lf 3440993))) (node (node (node (lf 4765048839) (lf 133050571571216) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 981897982156300426) (lf 1974385)) (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 123709085524113) (lf 3285391)) (node (node (lf 32437673631771) (lf 128656685744206) (lf 32437673631771) (lf 32437673631771)) (lf 101717107859607) (lf 120960977617050) (lf 3211577)) (node (lf 2214830097) (lf 103915929829532) (lf 1892455) (lf 3342697))) (node (node (node (lf 900812294652502150) (lf 128653061865496) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884478223274941366282) (lf 13758980237) (lf 64329148424243)) (node (node (lf 82814444134824463330082835) (lf 11677491246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 133605361344659) (lf 3424537)) (node (node (lf 120409073885339) (lf 131956428636256) (lf 120409073885339) (lf 120409073885339)) (lf 8120639541) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 417827) (lf 1679561) (lf 66528037642313) (lf 3539313))) (node (node (node (lf 13624369291) (lf 126454307012636) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 12322848423038629232654) (lf 7852679253)) (node (node (lf 99516339658901) (lf 12214640694) (lf 99516339658901) (lf 99516339658901)) (lf 133603213615283) (lf 1630359) (lf 3195173)) (node (node (lf 103914386186389) (lf 136354877866086) (lf 103914386186389) (lf 103914386186389)) (lf 33539064487979) (lf 6376087631) (lf 3539279)) (node (lf 1876141) (lf 1035941177416278150) (lf 58830516477995) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 95667175669776) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 99739700883462732043010058) (lf 1080994217999302828)) (node (node (lf 43433863536651) (lf 16643981342) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417102) (lf 101553901283135817486237712) (lf 7852499005)) (node (node (lf 10330428900450345598984) (lf 15033172035) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16443187381) (lf 51133398278171) (lf 3211569)) (node (lf 18144022470673) (lf 499771) (lf 1053968771944571042) (lf 3162467))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 1679437) (lf 62129454063665)) (node (node (lf 7674638256168252850316) (lf 15435874339) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702993) (lf 1728595) (lf 3416479)) (node (node (lf 50029859659795) (lf 123159932829786) (lf 50029859659795) (lf 50029859659795)) (lf 828762948696850582) (lf 1810525) (lf 3506491)) (node (lf 53328528744465) (lf 3825606689) (lf 1612345848116297766) (lf 3457387))) (node (node (node (lf 2885804043) (lf 10469228572) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 15906611405) (lf 1666395090623021106)) (node (node (lf 12013723795) (lf 11677769774) (lf 12013723795) (lf 12013723795)) (lf 63225475784723) (lf 7852499029) (lf 3293467)) (node (node (lf 981870491076804746) (lf 15436914790) (lf 981870491076804746) (lf 981870491076804746)) (lf 66524279021593) (lf 121510733455517) (lf 3162439)) (node (lf 1466531) (lf 1876173) (lf 108807751488355205353373736) (lf 3473779))) (node (node (node (lf 86321394720907) (lf 136349911810076) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 13893198023) (lf 112434528969722038816768052)) (node (node (lf 17044108140563) (lf 131953610063926) (lf 17044108140563) (lf 17044108140563)) (lf 133603213598867) (lf 2040021) (lf 3326245)) (node (node (lf 6936696433977169445004) (lf 133057014022256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272303001642) (lf 53332555735073) (lf 3277139)) (node (lf 30239724216359) (lf 7047094345) (lf 1630361895557480490) (lf 3391869)))) (node (node (node (node (lf 89070240874630) (lf 113259361976336) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 113813212455051) (lf 1974447)) (node (node (lf 43433863667727) (lf 12215148598) (lf 43433863667727) (lf 43433863667727)) (lf 11745452199) (lf 132505178595529) (lf 208914994659388)) (node (node (lf 10805780629) (lf 16107044931) (lf 10805780629) (lf 10805780629)) (lf 31339772796951) (lf 12765570287955624935450) (lf 3309875)) (node (lf 2214846489) (lf 4094124061) (lf 827491) (lf 3408231))) (node (node (node (lf 11208417415) (lf 102264782405656) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 5167996941) (lf 1657386792259289136)) (node (node (lf 1543675923) (lf 16107044899) (lf 1543675923) (lf 1543675923)) (lf 7583703057) (lf 12470512450370236071954) (lf 3547567)) (node (node (lf 50031738707987) (lf 128657491050586) (lf 50031738707987) (lf 50031738707987)) (lf 3825655861) (lf 53332555816989) (lf 3408193)) (node (lf 123705863938201) (lf 175925618933792) (lf 15504007335) (lf 3309933))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 6862972516324592599178) (lf 44535523139655) (lf 134156727894194)) (node (node (lf 14161436819) (lf 131953073193006) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 16443416787) (lf 3522845)) (node (node (lf 1286173) (lf 16108003440) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 1008927827197329612) (lf 3244363)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 136905372803241) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 12214255646) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 1712209) (lf 2039929)) (node (node (lf 30238650327047) (lf 113262180548666) (lf 30238650327047) (lf 30238650327047)) (lf 1482805) (lf 1843353) (lf 3326247)) (node (lf 8117414155484147122316) (lf 103916399648939) (lf 1585320401457250336) (lf 3391835)) (node (lf 56628540203047) (lf 1712329) (lf 1941613) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 15369109520) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 129207314800843) (lf 1892559)) (node (node (lf 96216999387271) (lf 13825064995) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 132506252353741) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 123159127523406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501730326) (lf 121510733373595) (lf 3424567)) (node (lf 6509830175) (lf 499741) (lf 1876195) (lf 3539303))) (node (node (node (lf 84122371432583) (lf 123155503644696) (lf 84122371432583) (lf 84122371432583)) (lf 58827831894059) (lf 7315496973) (lf 132507057856689)) (node (node (lf 5570224147) (lf 16643981347) (lf 5570224147) (lf 5570224147)) (lf 132503030849681) (lf 133605361361107) (lf 3490067)) (node (node (lf 102814874558611) (lf 15033213024) (lf 102814874558611) (lf 102814874558611)) (lf 8120639543) (lf 53332555767837) (lf 3522881)) (node (lf 123156108116120) (lf 811075) (lf 62129454243913) (lf 3441009))) (node (node (node (lf 10403045515) (lf 119857237147676) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 43435743043599) (lf 2007157)) (node (node (lf 10182981059645284720658) (lf 12214362166) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816619602099) (lf 16443482325) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 16644874360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 833265998702641304) (lf 1008927826794610844) (lf 3408207)) (node (lf 1417385) (lf 13490512007) (lf 9150666052578913616040) (lf 3424633))) (node (node (node (lf 17043571204107) (lf 14630469662) (lf 17043571204107) (lf 17043571204107)) (lf 15906218125) (lf 62127843434569) (lf 206716307144760)) (node (node (lf 100615582834823) (lf 15369453626) (lf 100615582834823) (lf 100615582834823)) (lf 4094107701) (lf 16711950549) (lf 3326251)) (node (lf 17044242358287) (lf 103366643826858) (lf 123709890896033) (lf 3342685)) (node (lf 88859811084653856798556166) (lf 1646729) (lf 7584194637) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9663922192) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 43433863553039) (lf 15704342558) (lf 43433863553039) (lf 43433863553039)) (lf 26941189316623) (lf 62128917192777) (lf 136905574121656)) (node (node (lf 819738705199775878) (lf 136351925076026) (lf 819738705199775878) (lf 819738705199775878)) (lf 12685058227) (lf 1117015867118911640) (lf 3506479)) (node (lf 10551960965571011592206) (lf 4094124085) (lf 106993846205060452603936802) (lf 3490145))) (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (lf 11342766217) (lf 1053955576194228362) (lf 62129722695761)) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 132505178546321) (lf 3293443)) (node (node (lf 50029859676187) (lf 131955220676686) (lf 50029859676187) (lf 50029859676187)) (lf 100617327796375) (lf 120960977551514) (lf 3359035)) (node (lf 53328528777233) (lf 4094107697) (lf 57731273482311) (lf 3359083))) (node (node (node (lf 900812294652559497) (lf 131951596797976) (lf 900812294652559497) (lf 900812294652559497)) (lf 90068884532266470469812234) (lf 14832771277) (lf 1666395641519816786)) (node (node (lf 10403094675) (lf 113261375242286) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 1089990970819895442) (lf 3490073)) (node (node (lf 120409073868947) (lf 133055940280416) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 123709890978005) (lf 3260741)) (node (lf 811043) (lf 1745097) (lf 66528037642281) (lf 3359091))) (node (node (node (lf 13624500363) (lf 128653330300956) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 114912858300615) (lf 7852679221)) (node (node (lf 117108525703317) (lf 15369420854) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 14161600663) (lf 3227941)) (node (node (lf 121508719730843) (lf 131957099724906) (lf 121508719730843) (lf 121508719730843)) (lf 33539064487963) (lf 6376087583) (lf 3244369)) (node (lf 1876149) (lf 1646665) (lf 1630362445917470794) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 100065222246416) (lf 1204363) (lf 1204363)) (lf 8486322024707362447522) (lf 99740291179273090748661770) (lf 1974507)) (node (node (lf 25840603750407) (lf 11677319203) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 123709085573325) (lf 7315628093)) (node (node (lf 84122774184073) (lf 1876035) (lf 84122774184073) (lf 84122774184073)) (lf 16443220149) (lf 51133398212635) (lf 3309873)) (node (lf 2214846493) (lf 33539064504349) (lf 1089997568963535010) (lf 3309923))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 5436448843) (lf 1657386792527921232)) (node (node (lf 7674638256168252850312) (lf 15436374118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703085) (lf 63228026200147) (lf 3449251)) (node (node (lf 32437673615371) (lf 14630559834) (lf 32437673615371) (lf 32437673615371)) (lf 101167352037526) (lf 53332555817045) (lf 3522875)) (node (lf 6509830169) (lf 175925887434800) (lf 1612345848116068390) (lf 3506539))) (node (node (node (lf 5033287691) (lf 10469269532) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 14832738445) (lf 134706483585203)) (node (node (lf 14161207443) (lf 15369355310) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 6241820693) (lf 3375389)) (node (node (lf 981886983818403986) (lf 15704342629) (lf 981886983818403986) (lf 981886983818403986)) (lf 94300641405253634983526424) (lf 121510733389981) (lf 3211591)) (node (lf 1859747) (lf 125358554317000) (lf 136905372803303) (lf 3506547))) (node (node (node (lf 95118293049483) (lf 286750) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 13893197967) (lf 136905641320629)) (node (node (lf 17044108140551) (lf 133053121708086) (lf 17044108140551) (lf 17044108140551)) (lf 6863008549520194945170) (lf 1745049) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 136355548954736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272303001626) (lf 1585320401457348688) (lf 3293523)) (node (lf 56628003282983) (lf 14027399367) (lf 15772442827) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 119856431841296) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 129207314784459) (lf 1925351)) (node (node (lf 81605370723237347941498886) (lf 12482723875) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11745452175) (lf 114912858284177) (lf 208914457788476)) (node (node (lf 10268876937) (lf 16241279043) (lf 10268876937) (lf 10268876937)) (lf 31339772698647) (lf 12765570287405265141786) (lf 3326259)) (node (lf 53328528793625) (lf 4094074909) (lf 860261) (lf 3424615))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 6241787981) (lf 16175145169)) (node (node (lf 1812111379) (lf 16107462768) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 14698586323) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 131956025983066) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 66524279136309) (lf 6241869909) (lf 3440961)) (node (lf 123705863938193) (lf 581699) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 10403029131) (lf 102265050841116) (lf 10403029131) (lf 10403029131)) (lf 8633859947400709554314) (lf 44535523139599) (lf 134156727763122)) (node (node (lf 7748434236364146507923) (lf 133052584837166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92484965266054652776169490) (lf 1810645) (lf 3359007)) (node (node (lf 51131384569877) (lf 16241279077) (lf 51131384569877) (lf 51131384569877)) (lf 136901614297257) (lf 1008927827197329564) (lf 3293515)) (node (lf 1384611) (lf 12027628456416746422278) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 12482723870) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 53331750412365) (lf 66528306077753)) (node (node (lf 10256632912558071889926) (lf 119859250413626) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3825639475) (lf 2040009) (lf 3162411)) (node (lf 8117414157133615890572) (lf 103916399648923) (lf 1585320401323032608) (lf 3473755)) (node (lf 56628003266567) (lf 15638077641) (lf 7584194667) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 126453501706256) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 120410416439435) (lf 1892527)) (node (node (lf 113809185431687) (lf 13825761358) (lf 113809185431687) (lf 113809185431687)) (lf 3288719405) (lf 123709085556881) (lf 3195139)) (node (node (lf 1269787) (lf 13825253454) (lf 1269787) (lf 1269787)) (lf 1396146124410372118) (lf 120410684874907) (lf 3473719)) (node (lf 18143888220177) (lf 103916399665309) (lf 1908965) (lf 3178857))) (node (node (node (lf 92919001325703) (lf 10201374744) (lf 92919001325703) (lf 92919001325703)) (lf 58827026554891) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 3422773267) (lf 16644333688) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 16309248211) (lf 3178773)) (node (node (lf 120407060603027) (lf 15369764960) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 6510321741) (lf 3547567)) (node (lf 1335331) (lf 630857) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 11476787339) (lf 123155772080156) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 12322848423588720623686) (lf 8121131123)) (node (node (lf 86321931657363) (lf 113261912113206) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 14832803989) (lf 3490079)) (node (node (lf 85837127663781805736230924) (lf 128658296356966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1116994424628740264) (lf 6510338139) (lf 3440975)) (node (lf 1482921) (lf 15503843527) (lf 1925227) (lf 3449251))) (node (node (node (lf 17043571204103) (lf 15033171998) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 62128917192783) (lf 206716307046456)) (node (node (lf 10268893319) (lf 126456320278586) (lf 10268893319) (lf 10268893319)) (lf 7852204085) (lf 15101239449) (lf 3359023)) (node (lf 10551681742394114621454) (lf 103366643826842) (lf 15101206689) (lf 3318163)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 7584194605) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ce40c82ab1195 0x25d615a82a91019 0x25de23f856108bd 0x25e61db83bd0b55) (w 0x25ee0e081c70b59 0x18d24bec3f5079d 0x1fdc3c9497f92ea 0x260e3fb86d69303)) (q (w 0x261e0c089858e66 0x26264a085bb1291 0xeca4c5c7f70e65 0x4cc0c0498d930a) (w 0x1cf635a873c931f 0x1b7c1da86b30e75 0x264e3ef87dc9323 0x1f7c3de49958e6e))) (q (q (w 0x4cc47c49978fba 0x266e1fa85069333 0x1b8433e86b50fc9 0x267e27c83ce933b) (w 0x1f644d0c7f70dfd 0x1f743ef87849347 0x6742b185748f0b 0x26962dd86788fbb)) (q (w 0x1a624d3c9830f01 0x1f624d4c6b70fea 0x1fdc3fa49ab8fee 0x26be34c8781135b) (w 0x26043ec49b18aea 0x16ec4d285ab1367 0x26de3fb8726936b 0x26e64b0848b103d)))) (q (q (q (w 0x26ee444848b100d 0x7543a4877f0dd5 0x1ac43cc49bd8786 0xcaa4e0c5b1137f) (w 0x26b43ec49c3844a 0x1bfa4e2c699135b 0x26ac38c46ff9316 0x271e20e85209357)) (q (w 0x14824e4c3330655 0x10fc4be49cb897e 0x27363fb87b892fb 0x273e2488497079d) (w 0x1b824e8c0d10cb5 0x7d414546e18d6a 0x27564d087b893a7 0x1a624ebc2a90769))) (q (q (w 0x276e35989d98ffe 0x1f0436e49dd8dbe 0xe2c43449df8e0a 0x278e075832a93c3) (w 0x27962d881eb0661 0x25fa4f3c1330305 0x158c43e497f8b76 0x159c43f49e98abe)) (q (w 0xa324f4c9e9125a 0x66440c49eb847a 0xbb400a49ed833a 0x1f9c38849ef839a) (w 0x75416c86e30e23 0x27ce19e831893e3 0x19ca4fac38d075d 0x171c31849f7861a))))) (q (q (q (q (w 0x27343c949f9854a 0x19fc4cb86308f27 0x27f62fb85bb13f7 0x6124ffc9df0305) (w 0x1cca500c19701e2 0x13444be4a03936e 0x281629385250b02 0x281e1d989850309)) (q (w 0x28263f687ef0f05 0x472505c6b70fd5 0x1e243c34a0d86aa 0x1d82508c73b141f) (w 0x284e3fe87618f82 0x1c1c3b1c7890ec5 0x2856357871c8e0f 0x15ca36bca0b0dad))) (q (q (w 0x1fbc39a4a17934e 0x50c00a4a198fda 0x1fdc3b94a1b827e 0x1cb250fc781143b) (w 0x1fbc3944a218d66 0x1de2512c6d91447 0x286c47b4a219442 0x228c00a4a1b9132)) (q (w 0x51409e81411147 0x28743f54a1b9436 0x28a64538014944f 0x1d2a44cc8990029) (w 0x1fec34c4a2b8d56 0x267a517c6af145b 0x1ac4382499f89de 0x1ce4519c28f1463)))) (q (q (q (w 0x544007814e946b 0x54624783ce829f 0xc7251bc7f70e31 0x265433e49ab9356) (w 0x28ee51b87329473 0x5fa51ec2c506dd 0x1acc390499d933a 0x1b6a390c6df063a)) (q (w 0x225400a4a3f942a 0x1c143e087fc912b 0x290614787058d32 0xcc2384c6b50e11) (w 0x1fbc3f64a438416 0x1ace35986de948b 0x1b7e471833d1291 0x75439287e90dc9))) (q (q (w 0xb6c35287128e4b 0x1d041e146a58dd2 0x75435586ec948f 0x1bb62d186548d57) (w 0x28441d94a498b3a 0x7240e683309497 0x293e5048576949b 0x1d6a528ca350765)) (q (w 0x29563c08a538fee 0x1b7252bc7ef0ee9 0x11042c04a598ec2 0x231c2b4887294b7) (w 0x297e20f852094bb 0x1a641d9898b0fe9 0x219a531c39d14c3 0x159c49d4a65873a)))))) (q (q (q (q (q (w 0x16ec2d74a67911a 0x22342b4892a94d3 0x26464c8818494d7 0xd3a3c9c7930c69) (w 0x521a7c95b0e4a 0x293400a47259122 0x227e44f80149123 0x29364a085631109)) (q (w 0x222c536c585110d 0x29c62c2894294df 0x29ce5378563128e 0x29d64418563127d) (w 0x229e453856310e1 0x194a53bc54f02dd 0x84253cc59d0b46 0x27740c242118392))) (q (q (w 0x167c2d1868694f7 0x3e4173832a94fb 0x2a0635887be94ff 0x2a0e42f85391259) (w 0x1f64542c7f70f4d 0x18bc4cb867e950f 0xe5411e83709513 0x2a3615383b49517)) (q (w 0x2a3e1538a350769 0x1f2a548c9d50c61 0x17c05347cb8fbe 0x1fdc3e3405980b2) (w 0x1e9e4c587a69527 0xec24c5c3e10075 0xe7434a8a959432 0x2a6654287ea952f)))) (q (q (q (w 0x1c6a54dca930f71 0x1f1a38dc7c90fde 0x16ec54447c79416 0xc2c1bf4a0b8bee) (w 0x29143ed4a89860a 0x2a7e39983b0953b 0xec4550ca0306dd 0x2a963f3869a9547)) (q (w 0x2a9e0ea80070dc6 0x2232554c239047e 0x1fbc3e44aab8cbe 0x2ab654987d88f93) (w 0x25aa557c23d0521 0x1bfc1d94ab1867a 0xa9c1c68ab3851a 0x1a7434d8006956b))) (q (q (w 0x1a7652287ba8d37 0x1c0255bc65f0c95 0x2aee3948ab98fde 0x212a55ec4d30ab9) (w 0xdc255fc33b067a 0x2b0e1d88ac19406 0x11a107c1c9041d 0x83e107898b07f2)) (q (w 0xfe6483823d11b1 0xdca562c33d1181 0x1ad43974ac785a2 0x1cbe1a0867c8d6b) (w 0x163a564c1f50b61 0x1faa2c7c1cf0b3a 0x2b361b78acb936e 0x1a52567c38311f1))))) (q (q (q (q (w 0xaac31a4acd959a 0x16ec33f4ad18916 0x1d6e4e6875a95a7 0x21ea4e6c6b10e71) (w 0x21fa56ac5610ac6 0x2b5656a891d0ad2 0x1efa56bc9e9083a 0x2b661da89cd939a)) (q (w 0x2b6e41585631079 0x2b76471856310e9 0xa3256fc9a30cfd 0x2a4646589731522) (w 0xc6a453c8a70029 0x21ca51dc3b11476 0x2062570c8cb0ac6 0x2b9643f8ae38106))) (q (q (w 0x221a573c1470a49 0x1eb2574c9430ac6 0x2bb63958aeb8f82 0xdc2577c2d106dd) (w 0x1ea2578c5eb15da 0x2bb42f44af38fde 0x1ad41b64aed86e2 0x27564ea828c95eb)) (q (w 0xc6255ccab90f51 0x1f9c3b54af783ea 0x1d4a57cc7410ed7 0xf0c20687410fce) (w 0x235415388228ea7 0x2bf614082a915f7 0x1a5a57dc97515f5 0x13ac1e74aff8bee)))) (q (q (q (w 0x2c0e27483d91603 0x1e5c2f6845b0b61 0x1c0c35686af0f52 0x161411e82910e02) (w 0x1ea625f852a88b7 0x1e5a582c5f70c65 0x270c1084b078fbe 0x2c262a483ce9387)) (q (w 0x2c2e01a803909d1 0xfd4586c4d7079d 0xe42394b0f888e 0x17843184b118062) (w 0xf3a589c28b0b5a 0x13a258ac4eb09e2 0x14041e74b1787c2 0x2c6e556867c9633))) (q (q (w 0xd8258ec2c50661 0x2ab43254b1f83ba 0x2c52590c65f0cfa 0x134c1e74b23891e) (w 0xa2c2d485e8964b 0x1ee438087ad0c62 0x1cac35b86ad0d62 0x17dc1b887270e52)) (q (w 0x2c222d4c23d072a 0xb141c146ad8a8e 0x1c9e20984728e03 0x1ee438187991625) (w 0x1c7c35b86af0d62 0x16ec18e87190e3a 0x1abe15581f50682 0x542358caeb0bd5))))))) (q (q (q (q (q (q (w 0x89410841518926 0x1c0e4e183308927 0x1a5a38cc82f0029 0x1d0235bc6b70fd6) (w 0x1c7e1e18007154a 0x1ca630f861b0b19 0x1cae16382cf154d 0x16ec0fa87930b59)) (q (w 0x1e4e18786728e83 0xf3a0ebc1d70029 0x8f457644a38946 0x1eb62c186548f33) (w 0x296a417c2e90661 0x11a630c842908d2 0x160252dc3330651 0xba41c14aa592fa))) (q (q (w 0x16362ce858c95db 0x2c2646385611195 0x1562525ca4b0ae1 0x14922abc5570796) (w 0x1e243e14559897e 0x2c9e26e86529627 0xeca594c4bd0a4a 0xfc42744aa19542)) (q (w 0x1a9635281d49657 0x604596c9a70ae1 0x14ac2208524965f 0x2cce174865a9663) (w 0x19f259ac7ef0db1 0x197c59bc699135a 0x2cee4d785709673 0x144459eca570ff1)))) (q (q (q (w 0x157c2998b3f8d32 0x100c204871e9683 0x148403284268807 0xe741d844098a4a) (w 0x28e651c83b09687 0x1ade28886b70ee5 0x1123b9c5f70bcd 0x1dd21f9c02d07e6)) (q (w 0x13fc1e74775966a 0x13f458c4b358a06 0x128e24e84a289fb 0x2c6620381270a29) (w 0x2d16184830f06f9 0x12040c189a70ae9 0x4940c04b47810a 0xf3c25b84249693))) (q (q (w 0x200c0c68828884b 0x2b401380449697 0xf7c27440278162 0x1aa43988758969b) (w 0x19fa207c007081e 0x2c4c3c34b4f8696 0x2d4615986309627 0x18ba5a9c2e90ca9)) (q (w 0x2d425aac5bd090e 0x28bc38e4b518b8e 0x295422f471d8636 0x27740c04a2f8aea) (w 0x2d6623f862e96af 0x2bb25adc06d00d1 0x11ec2ba4b5d84a6 0x2d863c1857096bf))))) (q (q (q (q (w 0x2cea5b1c7f90d31 0x14cc59d4b658a86 0x1fb43f787f896cf 0x1fe634887ed8d32) (w 0x4723a5c74b0785 0x1fac3494b69807a 0x16ac4d9867e96d7 0x26ce46888d50b76)) (q (w 0x20025b6ca190d2d 0x1a641b98b6f8d6a 0x26944cb862e96e3 0x2dd639e8b4296e7) (w 0x1cfc3914b778f16 0x2de60d78b3a8e47 0x15ba5bdc39506dd 0xc7a5bec62f1626))) (q (q (w 0xdc1974b7f8e46 0x11fc3194b818072 0x2e164d7856e9707 0x8425c3c9c51349) (w 0xca41958b89806a 0xcac0ef8b889717 0x11fc5c24b898652 0x235430c88c7170b)) (q (w 0x1a625c6c55f0a66 0x1efc3e087fd8ffa 0x19fa3e0c62f0f7f 0x1f645a749c5938a) (w 0x159434c87f50fee 0x12fc27a88c91062 0x16aa5a7c8d90b76 0x8ac1974b8f8b76)))) (q (q (q (w 0x2e4e067832a9723 0x2e5633782e10ca9 0x1a623a2c7450785 0x1e243ff856b1612) (w 0x2c2423f856f0f0e 0x14842968619118e 0x15ac5c688c9082e 0x1ffe46a88cf079e)) (q (w 0x1ffe3ff84f31195 0x2a25c6c6830655 0x15242904b97807a 0x2e6e4648b99882e) (w 0x20325cec2290bb1 0x11d42418581036e 0x19bc1708656973f 0x2e8e5ce832e9743))) (q (q (w 0xf0a5d2c1330a29 0x1dfc1e987498e92 0x7542c186eb0b56 0x19a4335821b0ca6) (w 0x269433f86350cba 0x1e243f1879b0f86 0x2df42b785ff0f0e 0x14823c3c47f0b76)) (q (w 0x14cc46487c3882e 0x231c58487870a5a 0x223c46288cb0c32 0xf3c21688d1119a) (w 0x1ffc46c88d5119e 0x2e9e2b386988fc7 0xd045d389ad0cfd 0x2ea62c18652935b)))))) (q (q (q (q (q (w 0x194c32d83090ce5 0x23641a589b29757 0x26ce4678bab0b06 0x7ec1e18a2b0de9) (w 0x19fc2d68669069a 0x1f7c3ec8797134a 0x2e9c3fa87fb0fee 0x223c4628873135a)) (q (w 0x160c46c85bb119a 0xf4c1ea88cf1756 0x2e6c46888d51366 0x186446384f51062) (w 0x233c1e7842d0fc6 0x1e1433c41fb8ffe 0x16c410c85cc869b 0x183c0fd42198b56))) (q (q (w 0x1bd60ce887283f7 0x1de23cbcaf90785 0x13b40fd47e38f12 0x1fde0a4852a8feb) (w 0x23523fdcb6f0d31 0x7ea3ffc8d1170e 0x17f45be49ad89b2 0x16ec46485330f0e)) (q (w 0x17bc46a852108fe 0x233444788c50c1e 0x13ac4658619118e 0x194c46887f511b2) (w 0x17be4d681fb09ae 0x17bc30c84eb1611 0x2ddc2b841fb83f6 0x1e1e3fd836e8bdf)))) (q (q (q (w 0x144a3fac9af0ae5 0x7ea3fdc699167a 0x276c3bc41fb8c2e 0x26b60428a7a8ef3) (w 0x23524d7ca130d31 0x183c27988d1169e 0x7ee0fd8619118e 0xed24d9c0850305)) (q (w 0x127c4bf49db8676 0x73c2c6497f88ea 0xbce0e682f28b1b 0x1642338c5a30ce1) (w 0x7341784591839e 0x9560e5825485e3 0xbba12bc1cb04ad 0x168c4fb42ef839a))) (q (q (w 0x19ce2d1867293ef 0x176212cc1cb04b1 0x167c2ee45d98b3e 0x18362d0860c8bbb) (w 0x182a304c5a10c11 0x167c2ed460b8b42 0x1ca60e787288bb7 0x9123c9c4dd0f25)) (q (w 0x165c2e442458386 0x10461dc84108b93 0x91a206c3b90819 0x165c2e542478386) (w 0x17362cb85cc8b97 0xb6a336c59b0cd9 0x71416c42db838a 0xb5e0e282d685b3))))) (q (q (q (q (w 0x12ca300c5990c01 0xeec25a44b38776 0x90e0e18242896b 0x7f20ffc1c103fd) (w 0xedc1eb41fd8382 0x16260e3858887af 0x28022c3c1c70b0d 0x159c4c74a018ac6)) (q (w 0x27c60e289f0931f 0x103a1a7c8bd069d 0x70c554440f8772 0x100e1dc84029427) (w 0x2d1a515c561145d 0x157c5b34a2f8ad2 0x15de24585769553 0x1a353c6a7000d))) (q (q (w 0x1a7c00346a98d52 0x1a8635080068d3f 0x312003c6a3000d 0x1b8c0ea40c58d7a) (w 0x1af637281d48d47 0x752371c6e703a9 0x1bac0ea46e58dd2 0x1b9e3a183c283ab)) (q (w 0x1a621e1c7470785 0x1fbc36846999002 0x1b163ef86c48da3 0x1b4a363c7890d8d) (w 0x1e2406246d38f12 0x1b2639f86c8818b 0x1e3236ac73f0da9 0x1f9c3a646e98fce)))) (q (q (q (w 0x1bbe3f386ee8dd7 0x1a7a37bc7e70ded 0x1fa435e469f8fd2 0x1b9e3f486e68d7b) (w 0x1b8a350c7d70d41 0x1f5c3a246e38fae 0x1d0e3db87688e7f 0x1b92003c7b7000d)) (q (w 0x1edc1e146e58f6e 0x1b363bf86cc8787 0x1dba3a2c77f0ead 0x1dfc35347478efe) (w 0x1d263bf87488d4f 0x1c5a37ec7310df9 0x1cc435447178e62 0x7260e480148d53))) (q (q (w 0x520edc1db0029 0x6fc00a41cf839e 0x72e0e58014837f 0x520e6c1cd0029) (w 0x226c00a41d983b2 0x1d3645580148e63 0x523abc8710029 0x22ec00a4769915e)) (q (w 0x1dfe45b80148edf 0x523c4c8510029 0x22cc00a478d917e 0x5640580148f6f) (w 0x7a2006c00d03d1 0x4c0f440118022 0x7a61de85888027 0x7a22c3c3bd0b0d)))))))) (q (q (q (q (q (q (q (w 0x16542c341e98b2a 0x16262ce85908b0f 0x1e4a2c8c59d0e51 0x66c51747298b46) (w 0x7ee30b81fa8f27 0x16ec3ebc5f70c5d 0x2dea3efc1fb11a6 0x233c58047e78252)) (q (w 0x1fbe01582108fd3 0x732400c0310661 0x2352405c011001a 0x160423a849d0fbe) (w 0x288c3f388530aa6 0x1f7e3fe8b631502 0x194a3f3c56710e5 0x21ca428c1fb0b1a))) (q (q (w 0x21c61a0871d01e2 0x230244dc7e71191 0xb14174887190e2 0x22ac3ef88c29157) (w 0x232427a88311136 0x11cc46347df858a 0x145c03d8401080e 0xec2455c1330306)) (q (w 0x22ac43948af8716 0x1f8c43882e91186 0x62416289d90d66 0x13d42bf88310fce) (w 0x163432a87df09c2 0x23243f481fb11a6 0x236442884ad11a2 0x101c59f47df89e6)))) (q (q (q (w 0x21c64678baa90a3 0x1f9e46487e70ffd 0x1fa41e5858d10e1 0x2a744d247ff83f6) (w 0x17042e189bc9157 0x1ffe27987fe9167 0xcc245bc06304ad 0x33c38148bb8926)) (q (w 0x9bc1d248bf8016 0xdfc13782569187 0x3c0698a2f8706 0x2be64d48732953b) (w 0x18ca580c3d108e5 0xcac5624b098f7e 0x26a43ec867d0666 0x184c463856509c6))) (q (q (w 0x1ffc32787e71192 0x1f7e3ef865d11b2 0x1f7a3f3c4e30655 0x1dd40c147df89e6) (w 0x2b1635387148fff 0xf2c2c684f310e1 0x1fa43ef81fb097e 0x21c615981d48fbf)) (q (w 0x2c9a59ec7230635 0x135432d4b2789a6 0x29640c144d58caa 0x1ff25a3c465167f) (w 0x234c46a877315d6 0x2dbe15a8632969f 0x14525bbc39b0d55 0x14e40948697144e))))) (q (q (q (q (w 0x1b5c34b4b7b872a 0xe344e683b28daf 0x2df629c8b18939b 0x196a5cdc4ad1751) (w 0x1aa43c84ba78b06 0x24404580ed03d2 0x2bac0c181810ee6 0x62c3bd87770dc2)) (q (w 0x101c29c81271632 0x26be4d784609633 0x6dc2c04ba9810a 0x2ebe2a9849f175b) (w 0x2e7c5d78ba91019 0x20c458c88530aa6 0x190444788c509ea 0x21cc469840711aa))) (q (q (w 0x7ec3f487df0b4a 0x2e7e57c83b49633 0x1f7c58c861d118d 0xed44ca867e9633) (w 0x2c6430887de9753 0x2ec625686569633 0x2142418b3f08c1 0xb142568ba6967f)) (q (w 0x2ece11d89bc974f 0x27223d6c2c50f59 0x17dc58449c9858a 0x28e02e80a29613) (w 0x2eac2c18611169d 0x12fc2908401119e 0x15241e587df03f6 0x7ee3f48b191192)))) (q (q (q (w 0x7ea3efc43f0a41 0x130c27441fb89e6 0x2ed61f184e89633 0x12fc290841314b9) (w 0x1fa40fd889b0a92 0x100e258840283f7 0x1ade2fb84070d6d 0x1a525dbcaf90761)) (q (w 0x3ac5ab4bb98fda 0x2ef61a58b389777 0x2efe35e87a10b91 0x16144d28a870ee5) (w 0x10cc2074a878cbe 0x17fc2fe89bc9783 0x2f0e16286488bfb 0x144a5e2c38d14c1))) (q (q (w 0x22fa5e3c1270a72 0x2a044bf48bf81aa 0x2f2601984e892ff 0x236427a8bbd1061) (w 0x2f2e0fd88d7177b 0x15ba3cbc7970969 0x8842e44bcd941e 0x2f4659b8679179f)) (q (w 0x19ea5e9c1af0761 0x2f562e386350436 0x18025ebc5f70d21 0x10b43a447b38f66) (w 0x2f6e3b684b497b3 0x7a425a87470f1d 0x2f7614e83b4896b 0x14cc5efc6f51675)))))) (q (q (q (q (q (w 0x136425c865297c3 0x28b44c98bd097c7 0x19f25e8c6e70f42 0xb5a5e7c679179e) (w 0x9943494be5862a 0xbdc0ea85ff0c66 0x1d243c785870c92 0x2ce45ea86790b8a)) (q (w 0x28b44c987cb0cbe 0x1ff45408b63148a 0x2f9e1d68b3897ab 0x12ca5f4c4ad0ca5) (w 0x2fae32486470186 0xeca5f6c0ff09d1 0x7541cd869304ce 0x223c466856d068a))) (q (q (w 0x117c027841097df 0x169c2c28bf188c6 0x1d543b58bef17d6 0x170439f8749148e) (w 0x2ce432f86790b86 0x1a6439e88c5119a 0x291451689930f96 0x14fc4ec876316c6)) (q (w 0x111405445a78a76 0x20c40d9899f17df 0x1aa427480ed005a 0x60403d808b01d6) (w 0x11ec2b6874b0306 0x231446688cf08ea 0x214c29d853f111e 0x20c25f9c0170a86)))) (q (q (q (w 0x117c0cb83d117da 0x1e4c4068bf30aea 0x19409f88730e4a 0x14842928401023e) (w 0x150c429852d097e 0x11fc2d38bd08f27 0x14fc46288cd08f6 0x2342406c65f0a76)) (q (w 0x235c46c86110b4e 0x27643b18a0f0f26 0x2f8446486990dc2 0x17dc5f386328b4f) (w 0x169c46a89a517aa 0x235c32f880d0aea 0x233429f853b0f26 0x232446c888f118a))) (q (q (w 0x264c34c86e117c2 0x27645078763145a 0x2ed22d3c7fd1502 0xe34349480d820a) (w 0x10ec21885e697a3 0x2f8635587a497ab 0x2f7a5f3c1430ab9 0x28242b845a78b4e)) (q (w 0x15c25f6c6951413 0x197c5eb4bf39422 0x2fde0a187a897eb 0x2fe60a484210a4d) (w 0x2e2633989f71711 0xbc25fdc30f0ce5 0xe0c1c08bfd860e 0x300650b818097ff))))) (q (q (q (q (w 0x94c601c1410701 0x301e39983b4980b 0x1602604c0df01ad 0x47c51e4c0b8946) (w 0x27d2606c5250cae 0x2a72607c2b30692 0xacc1d74a9d81aa 0x19ac33485fd0692)) (q (w 0x302a608c6970d2a 0x13c45e54c1389d6 0x7ea2d3c5a71196 0xad431a4bcb89e2) (w 0xba41944c158906 0x153c2a683ce982f 0x1b8c37c82449833 0x307623f89b09837))) (q (q (w 0x179a60fc2d50c95 0xc141794c218d12 0x20c2611c331065e 0x15d4612c19709f6) (w 0x13dc27683ce984f 0x235423f8c269853 0x21cc46585a70c1e 0xec2613c9d9141e)) (q (w 0x4fc2924c2b871a 0x30be1c683b2985b 0x235460e8c250b4d 0xb2c3244c318c22) (w 0x1bf435582430cce 0x1a4237ec88f119a 0x1bf43a5853b0cca 0x18bc319825d0b7e)))) (q (q (q (w 0x102c2028b550bd2 0x23545a7847f0bee 0x1ee42c288c5119a 0x28b43e589a90fd6) (w 0x1bf64698b6315e6 0x86422a8c2117d5 0x291c3d1876b111f 0x11ec23b853b0e92)) (q (w 0x1e042c285751676 0x28b43e58b071352 0x18946128b6315e6 0x233461888d10dfa) (w 0x235c2d38675118a 0x309c46988731196 0xe0406882f08dfb 0x185c2c7476b86fa))) (q (q (w 0x309635487589843 0x309e35186f70485 0x30c651687cb0c8d 0x1bf62d384f30df9) (w 0x40c619c2e70661 0x30de1878670986b 0x100a4e6c9cd0c69 0x6bc5544403895e)) (q (w 0x169c27d88311873 0x232a37ec8cb0dfa 0x169c27d88311872 0x169c27986fc9877) (w 0x2e365c686548dfb 0x18fa61ec4c50cb5 0x60261fc607057e 0x111c1e74c4181e2))))))) (q (q (q (q (q (q (w 0x3116174837e9887 0x1acc3b1879316f1 0x20c44d489d90f02 0x232446585a709f6) (w 0x195a3c9c6fd1876 0x18d261dc66f05ca 0xba45c547bf8f7e 0x1bf428081fa988f)) (q (w 0x1d4a280c5a70f26 0x1af438645a780aa 0x18b41da46fd856e 0x1d4e066837e8e1b) (w 0x149a3c9c30f06fd 0xb243244c499832 0x40c5a64c4b8cce 0x313e32f8694989b))) (q (q (w 0x15c2233c4670a41 0x12b427447858f0a 0x1b9e373874e98a3 0x314e15782b30d55) (w 0x31562e181f10b59 0x19b262bc2f713e1 0x232a3e9c7490fa6 0x5245ae4bdf97be)) (q (w 0xba44e1882e98b3 0x3176176838298b7 0xb5a592c4411649 0x2c4c2ba4c5f8e26) (w 0x2d542d34c618c5e 0x2d3c5798a810bd2 0x23342c28b630ffa 0x23542fb8501118a)))) (q (q (q (w 0x186446345a791a6 0x18744684b4f8a02 0x14044638b4f0b4e 0x2f7c299853f0a76) (w 0x231a2d3c8d71196 0x169e2d385010c26 0x2d3e1c682d11475 0x2c5a120c2410bd9)) (q (w 0x4fc43987251776 0x12fc52f8525023e 0x231c2a188530a5a 0x14cc46485a70a02) (w 0x30b2280c8cb17be 0x134426345a7898a 0x34c0658b4c8e4b 0x2eee3ec867890a7))) (q (q (w 0x1a1a1a6c34d0ae9 0x2e8e1ab84e31746 0x1ccc2ba870d0cfd 0x28b44d48a0f1326) (w 0x2c4c31a470d93b2 0x232c37a850097bf 0x1bd65d78b148a03 0x28e2465cbcb11ad)) (q (w 0x27bc1bf4a398cbe 0x14042798bbc9797 0xdc2280c5011196 0x1ec23948cb9442) (w 0xb5c38b874a977b 0x1ffe3ff8b7c985b 0x19c2631c6b506e1 0x8bc2ee4c6589b2))))) (q (q (q (q (w 0x19a42fe4c6787f6 0x1b7c33d4c698cd6 0x1a8c37b824698d7 0x31be127838098db) (w 0x292a2f7c5430bdd 0x23c2638c39d0a86 0x9441c14c738696 0x17142e385fc98eb)) (q (w 0x17f65b68c2e8b8f 0x2db6095812f0d51 0x31de1a283990761 0xe641d882ff0d29) (w 0xa7c15186a298f3 0x2b065608c2e98f7 0x4c43534c7d871a 0x15441e74c7f825a))) (q (q (w 0xd0c1d84c818aa6 0xa8c0ea4c83870e 0xc1c1c14c85853e 0x4444a4c878702) (w 0x2152644c8e70026 0x3222645c553073a 0x34c2904c89801a 0x287c2884c8d8a4e)) (q (w 0x239c6444c8f8ae2 0x3246176837e9913 0xfca649c13d02e1 0xfce05480ad045a) (w 0x2ea2070c0e11925 0x9a5d4c2a90b76 0x9e058823507fe 0xffe04f809b1129)))) (q (q (q (w 0x324e44a89ef1879 0x19be172866f0ca9 0xdf25cdcb9b0ee5 0xa3264ac38101a2) (w 0x159c0c14c978556 0x13ec41e4c99824e 0x327619d86df1937 0x2a1c64fc6131111)) (q (w 0x2b5c5748401111a 0x27a456a84131852 0x2cf2650c56314ea 0x1cbc58b87e501d6) (w 0xb14068865d114e 0x3284445865b0ca6 0x107c56b85a50b1a 0x30a444683410a3e))) (q (q (w 0x2b54209899f15b6 0x1cbe2b18a7513d2 0x1cbc59ec61d1109 0x2b72397c56315aa) (w 0x2b1c1b98b1d963a 0x2ba43108ae1047a 0x11a1b9cad50c32 0xeca023c11b0462)) (q (w 0xbc408dc37d070a 0x8dc27d820f03be 0x7d43a0828b111a 0x69c023832f15ba) (w 0xdcc43b8145109a 0x222c005887f1316 0x2c5c25f861914e6 0x11d430e8a4d13d2)))))) (q (q (q (q (q (w 0x201c155811f08d6 0x184c444862115c2 0x1ad4384873d15aa 0x1f345408b04808f) (w 0x69c08d82c50c9a 0x8f443b8145109a 0x11c0f5828b046e 0x12b443f873d0e12)) (q (w 0x18645398ae91116 0x29344f48b17097e 0x201c15584750c3a 0x184c444862115c2) (w 0x1f14582404795aa 0x149c40382ab008e 0x29d423a8b0f0922 0x188457086131112))) (q (q (w 0x2b544f4861915d2 0xcc456e4047878a 0x19340fa8b1c8237 0x1ee43848a93051e) (w 0xaac58281a78f8a 0x1ec04f88070916 0x21fc02384731622 0x222444584ad07c2)) (q (w 0x2ba43108ae10c26 0x2c5c25f861914e6 0x2b5430e8a4d13d2 0xaac0d38ad0808f) (w 0x2c4403d809f100e 0x22344cd85bb08e6 0x29cc0238c29133e 0x18644448a4d15c2)))) (q (q (q (w 0x29d4309861d0c42 0x12dc25683e110fe 0x2b5458b84bf1116 0x2c3c233404793d2) (w 0x135c290420f89d2 0x29d44f483cf096e 0x229c0828adc86e7 0x1494233c0cb0e5e)) (q (w 0x83c1b9841f161e 0xf3c25b887f15aa 0x124424b89e914ea 0x32c453420f95aa) (w 0x161455589b486e7 0x14844f4446b911a 0x1d061ca87988e5f 0xf8458b802f08e5))) (q (q (w 0x196c53987408f33 0x27a40a380d110ee 0x2bfa3a0c5df023e 0x266e1ca8a8b1596) (w 0x1d04453814910ee 0x27a42ef85f70b1a 0x2ba23a0c11f149a 0x213429587410c32)) (q (w 0x2b84397852d1832 0x18744f48a750c42 0x2b5410787991112 0x26c1b9852a8e5f) (w 0x1cbc1ec84e908e6 0x83c4f48ad50f32 0x1cbe270847286e7 0xdcc1078ad50136))))) (q (q (q (q (w 0xf8404f8472958f 0x1304309837295a3 0x2b1a1b9cad513d2 0x2b441b988a70c26) (w 0x2b52107c20f15aa 0x7ac14743738c26 0x7d44d58ad2958f 0x18743108a4d15c2)) (q (w 0x41445349ab95aa 0x119c2744b1d8206 0x119e56a89e9083e 0x196c614846b1115) (w 0x11aa650c4c101a2 0x3284594888b09da 0x29342c688a7079e 0xf441ef83e107b2))) (q (q (w 0x27a420f841314ea 0x2ba41b9888915aa 0x2eaa1efc20f15ae 0x2a1c44584bf1652) (w 0x2c1c2d6446b911a 0x11aa650c7ab1653 0x29d42d2858d1852 0x2b544f484130802)) (q (w 0x22241078ad715d2 0x187456a446b86e6 0x11ac28f84669947 0x83c1ef8ca3149a) (w 0x282a107c87f13d2 0x2b741a08c9f0916 0x201c43f8ad5163a 0x22342748ae9041e)))) (q (q (q (w 0x29d44cf8adb1852 0x14ac26b8be687bf 0x2b541ef841f0a42 0x1e6405143df93d2) (w 0x14842958b0f08e6 0xf7c20980a38c42 0x83c4f48ad514ea 0x1e0c5228afe87bf)) (q (w 0x122c5278afe88cf 0x30643a0884c88d7 0x14ac4448ae10a5a 0x29d430986210a42) (w 0xf8457485a513d2 0x11b456a83df07b2 0x18ba1efcad507be 0x2aac2dd86471536))) (q (q (w 0x150c2354741911a 0x50c43b884d072a 0x2b6c45381ad0292 0x149c27184fb008e) (w 0x29d46148413088e 0x83c403887f15aa 0x11e44489e90982 0x1f140d38709158d)) (q (w 0x2b8427182ab160a 0x104c239862100f6 0x30a44f484ad15aa 0x122c3a08a75008e) (w 0x17dc43f820f100e 0x29cc1b9888915d2 0x12b44f484bf1116 0x11e1ef84e107be))))))))) (q (q (q (q (q (q (q (q (w 0x11a0d3c61915a9 0x1932023cad50c32 0x1c6c18e420f8e02 0x2b540238b3c86e7) (w 0xf7e26b8524808f 0x23e40a48147114d 0x14b460c885f1336 0x11b42958521023e)) (q (w 0x29d42748b1707b2 0x158c309894513d2 0x2ba43108ae1008e 0x26aa235cad50c32) (w 0x11b64a48adb0682 0x2c7456e8c29133e 0x29d4598852b083e 0x2b54309894513d2))) (q (q (w 0x11ac07580470ac6 0x1c6e04d88a68e03 0x2c3c05184730f32 0x32c56a8a7509ca) (w 0x1c044f4851d08d6 0x3fc614846c8147 0x2c74453841315ba 0x32c0518a5f0a42)) (q (w 0x251423580eb0e02 0x27a456a8a750c26 0x191a051c0470ac6 0x252432f89a5155a) (w 0x11c2b18947095a 0x28c25f861914e6 0x2b5430e8a4d13d2 0x3b416680c488d7)))) (q (q (q (w 0x1cfc37186a101b2 0x10340a2875510be 0x8f411f823911f2 0x142422985e70bd2) (w 0x12b4452893d121a 0x47c0238563128e 0x29cc574862115c2 0x27a405184bf0c32)) (q (w 0x1f3c56a861d149a 0x17a2062c7cd15d6 0x2bac31885ad0506 0x46a06cca81137e) (w 0x187452681eb03ea 0x46e56a862115c2 0x18bc4b9847515a1 0x16b44c087b90c62))) (q (q (w 0x1f3432682c50236 0x158c4a384ad01b2 0x2ba43108ae1008e 0x28c25f861914e6) (w 0x2b5430e8a4d13d2 0x17a455c828a859b 0x1d2c35582a10472 0xb1417d86650236)) (q (w 0x16f4062864d0c8e 0x2b6c2fb82cd0b7e 0x11ac61484fb085a 0x24f44868a75002e) (w 0x158c4a384ad114a 0x2b8428f84e3008e 0x18645398ae90c42 0x29344f480a3097e))))) (q (q (q (q (w 0x16a2062cad50c3a 0xfd41e7849112e6 0x50c23988f910be 0x314453805d0292) (w 0x18645268ae115d2 0x2b5453a861d0c42 0x12dc26080470ac6 0x28c28f811f09c2)) (q (w 0x2b5c29340c593d2 0x11bc293411b93d2 0xb3606289e915aa 0xec2f381eb1941) (w 0x229c1fe89890bee 0x104c20f83cf1852 0x29cc16685270802 0x46c5748ca3149a))) (q (q (w 0x158c56a8a75018a 0x12dc25f84c1008e 0x28c27184e113d2 0x31630989448077) (w 0x11c2b18ad50076 0x2c1411e89d48077 0x1e5457987728237 0x8f45ff88f8859b)) (q (w 0x158c56a862115c2 0x146c25f84c1008e 0x8dc4f480a30076 0x16c403d8b0085f7) (w 0x1eac3848b070522 0xbec2fb85e90f62 0x158c30989450622 0x188457081f5008e)))) (q (q (q (w 0x146456a861d149a 0xbee4f480a30076 0x2b5417d86191285 0x2b3a17dc0470ac6) (w 0x193411b823d058a 0x2b5404f871a87fb 0x11ae4f480a30982 0x8f43e6820f11f1)) (q (w 0x12b454880d9046e 0x2ba401d851b128e 0x11c2b181a714e6 0x29344f480a3097e) (w 0x83e235807b15c2 0xccc3268b750fa1 0x11b6198832f058a 0x8440ef86711745))) (q (q (w 0x217c0c9846d1622 0x13dc27d854f15b6 0x83c4c484e31852 0x251c25b84ad14ea) (w 0x12fc53982fb15ba 0x18942358819149a 0x18740d38ae90bee 0x27a401d851915aa)) (q (w 0x31402385630146 0x1cbc023856315aa 0x28c01d851915aa 0x31656a862113d2) (w 0x25144b984751609 0x18645748497092a 0xec0628447079e 0x29d44f480a3096e)))))) (q (q (q (q (q (w 0x69e56a80470ac6 0x1c2454983fd0519 0x29cc0d387c50f72 0x187430c8a4d15d2) (w 0x12b457089730106 0x251428d84bf128e 0xf3c24b8819092a 0x28c25b803b088e)) (q (w 0x2b540628a7513d2 0x2b5431080470ac6 0x11e1ef83ce8077 0x2c5a051c3270705) (w 0x3340e640c58e4a 0x149c2698c42834f 0x130c4e8420f8a56 0xe242fd869285f7))) (q (q (w 0x13a41f883e487fb 0x196a236c4c108d7 0xc2432d446f897e 0x2a9a24ac4bf0ca6) (w 0xbbc32d449784be 0x30a2177c4bf092a 0x93c5ff45199662 0x11e59880468a37)) (q (w 0x20ea28ec20b065d 0x2aec1b845a9835e 0x1c062618c088ce3 0x2c5a38dcc9d11c5) (w 0x113430644d189a2 0x1cbe55c85ea8c1b 0x77c11282f30655 0xa2a3a0cc230422)))) (q (q (q (w 0x26944a447558552 0x7dc0f78aa68f2b 0x1f3e2c286468f33 0x2572453c40108e5) (w 0x1bdc351497394fa 0xedc37383d69357 0x274627187f68dcf 0xa2a4eac7c90c95)) (q (w 0xb4418c49e98e12 0x293630e894c9417 0xa2a4edc2a913b5 0x165455346ff8dfe) (w 0x30942064a4f877a 0x29ce19d831c881b 0x29d63a080311845 0x2ada548c65f0cf5))) (q (q (w 0xf6c0234a9b858a 0x8f455a404789d2 0x240c41188d512ce 0x2ad611b806887b7) (w 0xe46163839106d9 0x192255cc5f70d25 0x2544034abb8b0a 0x20c40a4ac7810e)) (q (w 0xea563cac710f6 0x2aa448d4acf89e6 0x7d4382829095ab 0x2b6e23f8c6095af) (w 0x290256ec09514f5 0xe7442f4a4183ea 0x105c2a4852695c3 0x2bde57b850095d3))))) (q (q (q (q (w 0x216a58ec4bf0ca5 0x2cf647a887b024a 0x240c444812510d1 0x2f9e2a185709747) (w 0x1182612c0f11321 0xaa43184c4388fe 0x2bd657a869898c3 0x1a9c37d4c9d871a)) (q (w 0x343b74c9f8486 0x1d5a650c9590022 0x4c441800d0022 0x13544fb4ca39106) (w 0x1e1433e4ca58caa 0x329e185837c8f0b 0x2172654c0d30cad 0x329a655c5430a66))) (q (q (w 0x122c4934ca7860a 0x13cc1b04cad8902 0x32c62c88654995f 0x11aa2edc3fb0bb5) (w 0x7a2659c61f0c42 0x117a65ac6ab0f22 0x101c2304cb7880e 0x32ee261846a9973)) (q (w 0x32f62958b31084d 0xf3a65fc2090661 0x197c49444bb8976 0x330e32f88249983) (w 0x331630786110b19 0x2ec2663c58511d1 0xf1c2ad4bb18cba 0x32ac54143c7878a)))) (q (q (q (w 0x32a66548c909507 0x1d5a664c5f7110d 0xa6a665c09d0132 0xaec1018ccd813a) (w 0x127c25283ce8407 0xfdc31d84aa894b 0xfec5ce43f78892 0x2e76632863b8d0e)) (q (w 0x15ca667c1430a4d 0x16ec3184cd188fe 0x328a66ac2a919a7 0x2f9266bc2bf0582) (w 0x1a8a5f2c2f70176 0x101c4d74cd98dd6 0x1940a549af8aca 0x15ac01d8b7899b7))) (q (q (w 0x337e203887c99bb 0xf3a670c4070a29 0x51429244a7894e 0x1f062fb87c099c7) (w 0x1a1411983fb0bb9 0x1a1611e85e88bbb 0xcaa672c53310f9 0x1c443514ce7994a)) (q (w 0x6bc19d8b9e99d3 0x16144e087fc99d7 0x193c06a82f29383 0x1ee4317464f8612) (w 0x1f1e3e3869299db 0xcbc19480cd05e5 0x33c6080832e99df 0x3102679c3c51669))))))) (q (q (q (q (q (q (w 0x93c0d34c418316 0x21fa67ac37f0702 0x6c64f688070362 0x27b6476847f11bd) (w 0x2c5267bc54b1409 0x25446f4cf98a92 0x30de26e8c3699f7 0x2e9261fc4a1187d)) (q (w 0xe7c0704ba58ace 0x202e009880a81c3 0x2f1a65fc105197d 0x15a44d94bc78ace) (w 0x2df62b28b7c9367 0x27624f3c56713cd 0x158456d4cfd8ac6 0x293e0e38a4e95b7))) (q (q (w 0x1e5a5d5ca791755 0x166c3e947978776 0x327e0e18c9e8fa7 0x31c231dca7d0c75) (w 0x15a459f4c718352 0x171e2cb85c6967f 0x1e62634c59918d1 0x165c45947998382)) (q (w 0x310e2b08c429167 0x32a2668c56119a1 0x3c28d4ca985da 0x2e162b08b848a37) (w 0x25a428c56510a1 0x195267fc6a10d76 0x2f22680c4d50ce6 0x8246114bc9805e)))) (q (q (q (w 0x24005814a9a07 0x341e2dd88ec9a0b 0x842684c5850b59 0xcba685c2f30016) (w 0x82c31d4d0d805e 0x344608181ca9a1f 0x172a689c47f1281 0x16d432a4d1597c2)) (q (w 0x173e2e786869a2f 0x346634383090655 0x25c268dc1011055 0x25aa68ec9630b76) (w 0x1e3268fc95f0b76 0x257400680110026 0x348e20385ec9a43 0x34965e38a270d29))) (q (q (w 0x3292693c1010655 0x81c2c64d2985d2 0x34ae1748c171a02 0x2562696c5531629) (w 0x3282697c95d0cbe 0x44009878d0cbe 0xdf2698cd2f001a 0x73a190c29b0642)) (q (w 0x167400680110026 0x34d616e880a9a67 0x309a69bc65f12d9 0x197c4784d3984be) (w 0x2c5269ec8ef1a77 0x16ec33d4d3f8826 0x17dc30d88ea9a83 0x48c09086a89a87))))) (q (q (q (q (w 0x119e2338cd08243 0x149a6a2c0ef0d51 0x10843fb4d47828a 0x2bfc34e8b049a93) (w 0xe041d08d348d3b 0x30842f94d4b8706 0x3536082832e9843 0xdf2035c06b02bd)) (q (w 0x40c195415f85d2 0x305c01a832a9a9f 0x34d41954d5185d2 0x1d2a01ac035040a) (w 0x2743ab4d5398a6 0x13a41f88b0c9aab 0x34360188d0c961b 0xcaa6abc2e71a9d))) (q (q (w 0x3566173837b0196 0x14aa6adc2ab100d 0x82c1944d5d8802 0xcbc1038d349abf) (w 0x1fb46274d618656 0x144c5d886949ac7 0x26a43f187eb1763 0x16ec2d64d6593b2)) (q (w 0x185c4434d6794de 0x35ae63286869ad3 0x34ca3e3c7c70c91 0x2d4a6b6c35306ae) (w 0x1d8c23247938f26 0x19c3d44d6f93b2 0x19c41464d7180c6 0x20ec2b3882a8ce3)))) (q (q (q (w 0xec4208cf89ae7 0x28d41d74d759ae6 0x4400687b6946b 0x32526bbc9510026) (w 0x340e54c958492 0x3444f4d798026 0x35ee49080130022 0x35f649181f511bd)) (q (w 0x279c6bfc12510b9 0x1cbc4f54d818306 0x494433472f847a 0x288c1b6836f047a) (w 0x2bc26c0cd810db2 0x16144994af1847a 0x2474203892c9b07 0x35fe0998d7e9b0b))) (q (q (w 0x361e46d823d11d5 0x362601d8b3b11f1 0x44009800d1451 0x4a4099884c9b17) (w 0x15942b3887a9b1b 0x7d407888429b1f 0x23ac65c88de9b23 0x64c0cb88189973)) (q (w 0x5600880149b27 0x1da26c5c93f1b15 0x25340088013001a 0x32860098ca09b2b) (w 0x1c1e146870708c1 0x25924f4c9e90d31 0x14926cbc8f103ea 0x366625f8b31161a)))))) (q (q (q (q (q (w 0x125a5a3c569168d 0x366e147828b009a 0x33526cec1251881 0x1eb256cc2a915b2) (w 0x19ec4f985ad0cba 0x1eb64c98a15160e 0xeca6cfc4d913ed 0x6541d84da18552)) (q (w 0xd41974da38676 0x369e04a891c9b4b 0x36a615380831321 0x27ac47581f512bd) (w 0x8ac1614dab851e 0x1a162fb86849b5b 0x2b4054822d0585 0x2e7e19e8b9e9b5f))) (q (q (w 0x34961ce85391a49 0x95a6d8c2e90cad 0x2c7a6d9c5910be2 0x232c28a4b1f83c6) (w 0x9f413b80ac9197 0x36d6296817284fb 0x1d22300c7b50c01 0xd2c5e947b58a76)) (q (w 0x2dde1cc8b769b6f 0x1f526dcc6690f2d 0x1341234dbb98a6 0x14fc29d874a9b7b) (w 0xbfc6dd866c9b7f 0x37065bb86929b77 0x36f61458dbd051d 0xcba3dac53f0f69)))) (q (q (q (w 0x7a26e1c20d01fa 0x19ac65a4dc58f1e 0x17143a54cb58cbe 0xa3400e81fe9b8f) (w 0x840fe4dc98516 0xcfc19b86aa9b97 0xcfe05d82da866f 0x373633d868b0c61)) (q (w 0x2cea6e7caeb0bd1 0x31dc5af86ab1b7e 0x26a439989a90f02 0x374e39183189ba3) (w 0x1eca6eac12f0d35 0x373c3fe47b38dc6 0x318c34c4dd78bee 0x158c0ce8bb698c7))) (q (q (w 0x376e5d78b349bb3 0x377634b85e30a29 0x2ec65228a571761 0x2cd26efc0f50d35) (w 0x1bbc3514de1891e 0x37626780dc9bc7 0x1292267c48b0c65 0x26ca6f2c58109fe)) (q (w 0xfac2e649dd93ba 0xc7a6f3c5ad0b62 0x37526f4c29102fa 0x37ae3518dd58256) (w 0x37a41c981f303da 0x1c245b8836d0722 0x7ce34c86b50e46 0x1a521c9c0f31bbd))))) (q (q (q (q (w 0x8f457a4ddf8a66 0x37a62a984fc95eb 0x16026f6c2ab1609 0x198c3244de99bd2) (w 0x198e3c781d50b0e 0x37be04780890d4d 0x18cc31883ed0b95 0x2eb22e5c26504d2)) (q (w 0x16242db4bad8952 0x277c1464df18c2e 0x14cc0998bb093bf 0xa2a6f9c133147a) (w 0x37d64f887990546 0xdb2253c4a1094d 0x2fc62b4df7847a 0x117a62bc37106da))) (q (q (w 0x1d2c20883d308f6 0xc245ce44118eb2 0x14b459d43098c76 0x37e60f5832c8eb3) (w 0x379a6fdc1b302e5 0x37fe3558dfd8f4a 0x3806183830b0651 0x279a701c2a91789)) (q (w 0x37bc6424e05812a 0x3826075832e9c0f 0x3792705c49f09f9 0x8f43384de58372) (w 0x383632f886a8ce3 0xb6a707c33d10a9 0x14cc49d4ac5958a 0x384e63f81d49c23)))) (q (q (q (w 0x352a601c24f1805 0x230c1c14e158282 0x1b2c09d48c386fe 0x1a9c6424e178d42) (w 0x386e5d886d89c33 0x2b160e280bf1589 0x216a70ec2b10769 0xcd43514e1f873a)) (q (w 0x22c0488e169c43 0x205423f88229c47 0x49c5974cad995a 0x38962998bb8965f) (w 0x20ca67dccfb10e9 0x612639cabf18e6 0xaa45304e27812a 0x35e60088d789c53))) (q (q (w 0x202a715c5351675 0x2cba716c2bf0582 0x25646504b2f8a6a 0xa9c0438ab29943) (w 0x2e0e1548b829c5f 0x3342718c1c90651 0x3342589cb831626 0x205a5efc47f17be)) (q (w 0x2be45464e338a66 0x2be61ce8868951b 0x38d64348127126d 0x38de6688a1113ad) (w 0x14f62a0853d0e95 0xeec48588511225 0x223419e8bb68a83 0x4cc5ab4e3990ea)))))))) (q (q (q (q (q (q (q (w 0x38f616287869c77 0x38fe48d812910b5 0x318c359828513cd 0x4cc1c689d9178a) (w 0x166c2cb86789c83 0x7ac199832e9c87 0xda61b4828c9c8b 0x39161478e450769)) (q (w 0x1cb41d9828506e1 0xb146934e478e76 0x392e1038c169c93 0x536004800b0299) (w 0x39361d889d715f1 0x393e0a48147113d 0x52728cb771b7d 0x21b200ac00d0026))) (q (q (w 0x2c0a94e53873a 0xe1413f4e558012 0x396609988da9caf 0x396e2a680e702dd) (w 0x227a72ec0e50239 0x38c272fc143027e 0xfe44b54e31839a 0x3de36080f687f3)) (q (w 0x1b061a882e11a4d 0x39861db83b9168d 0x2e7a3e9c3ed0fa5 0x1bbc0ff4e638552) (w 0x1b40544e6598f6 0x39a616887869ccf 0x4da735c47f1611 0x4de06086a10d96)))) (q (q (q (w 0x144a365c47b0add 0x1a9a201c5150806 0xe7c6514e6d809a 0x17dc4934e6f8742) (w 0x383c4364e71924a 0x237c19e892a9c1f 0x322419e8d209ce7 0x34009877e9913)) (q (w 0x242c4de4e758022 0x26f273bc92f1142 0x26f645a8953122a 0x1fba73cc07b0159) (w 0x14cc49a47ef844e 0xe8c13c816e9cf7 0x100429685289cfb 0x9b61368d788a53))) (q (q (w 0x2cfa73fc1f51a11 0x222259fc407024e 0xc3c32a4d5b9ab6 0x240c11e89669d03) (w 0x208408d88229d07 0x25443b4e859022 0x46c4444e8791ea 0xaac40a4e8990ee)) (q (w 0x6bc4234e8b924e 0x6740d7882a9d1b 0x4400688a29d1f 0x255473a4e918026) (w 0x3a464988e909ceb 0x21a200ac81d0029 0x6b44154e938a86 0x65c40141ad8336))))) (q (q (q (q (w 0x1a5a0d6c1ad100e 0x1dd46704e959ce2 0x137c0744e978306 0x20ba26fc16d02e6) (w 0xe42354e99805e 0x2eaa74dc32f09d2 0x11040344e9d97c6 0x38ce0418e329d3f)) (q (w 0x3a860818105039d 0x2192751cb3912d9 0x60a706ce0d134a 0x1acc384829100a2) (w 0x3a9604489d90d32 0x16da628c3d118a1 0x3a8c4b74ea78bba 0x208c66189a49d47))) (q (q (w 0x1c0a4dcc8271372 0x141a754c80b001a 0x2712283c4e907e2 0x2aa443e4eab8b76) (w 0x26a43448cec9d5b 0x11fc2dd8b87170a 0x215c09388f699db 0x2fde2108bf69d5f)) (q (w 0x33ba3dfc5bb0f7d 0x2aea677cb8b1a16 0x342e4b689671a6e 0x258c4af865f1571) (w 0x17dc3fc4ab992c2 0xca408281a69d63 0x3ad60368db49d67 0x25ba4ffc9ff0519)))) (q (q (q (w 0x38c2267c827099e 0x2bfc49b4eb7883e 0x37b65408dec9d73 0x182c304844904f9) (w 0x182632f8b8684fb 0x329619885b51949 0x32da75dc4bf1791 0xd4c68c4cb78aca)) (q (w 0x1e4e16e87929a33 0x34525afc56116bd 0x70c6134d158b2e 0x34e60e18d38984f) (w 0x1eca65ac1c71969 0x6646d447b38b32 0x2cfe0c68b3e9b53 0x172a2b1c5631801))) (q (q (w 0x71439541d183a2 0x1cae2af8b2e8b97 0x2e7256ec56915b9 0x77c6954b2f94fa) (w 0x30062b28d6e973b 0x2772184ca7d0611 0x157c6f949dd8ad2 0x33ce1e48cf29a57)) (q (w 0x3382365c5610d95 0x166c65a4ce18aca 0x157e2af8e24996b 0x17ba395c1910e55) (w 0x159420145ef8352 0x10462b084108807 0x249c4918cc11349 0x25bc68589608ac3)))))) (q (q (q (q (q (w 0x26e624589b88acb 0x342e31885f71041 0x149a6b7c7251791 0x17dc4a14df39d6e) (w 0x14841758cda9c4b 0x19c275ec65b0a4a 0x64c41d4671872a 0x201275fc87d102e)) (q (w 0x2d2c4154ec18326 0x22240c588689697 0x3b162568ce29d87 0x62e5a5818b1d81) (w 0x334a27fc4ff1815 0x120c08d4ec18bee 0x266e094899a8237 0x265e66989971349))) (q (q (w 0x317a763c2e70399 0x2ce468e4c5f800e 0x215a764cea3138a 0x211a765c8f916ca) (w 0xbf469c4ec39d86 0x1a4c33d821700aa 0x264c2d685e70bd2 0x1ef44c08a85148a)) (q (w 0x197c31887b90f76 0x234c2dd85f70b0a 0x233446c88d111ae 0x16143e347bb91aa) (w 0x359c44247bd8cbe 0x26414d47c79112 0x3b363a883d69acf 0x2c52767cadd10fd)))) (q (q (q (w 0x3b4e25f8ed19732 0x46a76ac11f1365 0x120c744411b8556 0x221c6ad880710f6) (w 0x4941b74e89958e 0x14e44cd4ed7872a 0x21dc443884d10fa 0x127e24f8b149337)) (q (w 0x22226cfcd9f0cb1 0x2c9c5d54ed99d12 0x3af625f8ebd1db7 0x201a626c4c31899) (w 0x62c5a5884d033e 0xbe410a8d388317 0x19242d685e900aa 0x17dc2c28a870d26))) (q (q (w 0x16ec46687bb11a6 0x1f645498a851302 0x23444d287db148a 0x235446c88d70cbe) (w 0x25ac2fb84ce833f 0x26e44d844cf92de 0x24123ddca2d1326 0x1f6e48188ff0c12)) (q (w 0x141a466c2eb1a9d 0xbac081865709b2 0xd2c5d445078986 0x1da43bf871911a3) (w 0x2ac03681bc91a7 0x89c10849b9815e 0x210c30488489697 0x3b76764834b108e))))) (q (q (q (q (w 0x2d1276fc1af1069 0x34a46808c17052a 0xa5617485911962 0x2d742c687931a01) (w 0x380c47b479385d2 0x107c3114ee19552 0x19ac4594ee38842 0xa7c4d884370a76)) (q (w 0x2f145bc8b37138a 0x258448188470696 0x3b9628088b5122a 0x20e4773c38d1b6d) (w 0x211a774c62111ea 0x2c02773c9031dce 0x40c3814b0188ea 0x6047564eeb85ce))) (q (q (w 0x32ac2b8878b0dc2 0x1e4c08f81490282 0x1c0c075850111a6 0xba474782950a0e) (w 0x234a756c56b1dba 0x141c292852100ca 0x2cec770852d097e 0x140476e856b1dca)) (q (w 0x3ba2283ce8f1d5a 0x26a43998ee7183a 0x141e75685071d1e 0x234e3b786090ed1) (w 0x3ab653f84931865 0x383450d806d1bf5 0x26a43ec8b651552 0x1eec1c28b3b0a5a)))) (q (q (q (w 0x1eee28083631c52 0x222a6fdc0f91d59 0x18260ce88850c12 0x141c6fd88d30f76) (w 0x50477185268f77 0x2cec43489370a5a 0x2222469cb651552 0x1dfc4698e0d833a)) (q (w 0x1eee2838dfb0f76 0x1ed45bb8c8514c1 0x1582469cb3b1b7e 0x26a460e87d90c42) (w 0x30c22b0c6090f76 0x14b443489371d8a 0x2cec5b28aa90b0a 0x186c706896112ce))) (q (q (w 0x1eec2b08d3712da 0x1eee08088908ac3 0x1e4a6a9cd5319a5 0x6743ab884d0282) (w 0x34a47184ead8352 0x40462d4ec5839e 0x15862838561052a 0x2f1432f862b0d25)) (q (w 0x298276ec963071a 0x1d2c0ea8c530712 0x25ec5c384cd0e92 0x390c76e85bb12f2) (w 0xd241a28485090e 0x2cec3ec87eb160e 0x26a45168ec91362 0x18262b087db0c12))))))) (q (q (q (q (q (q (w 0x22cc1338e0d14c1 0x14fc29d86790d26 0x358c3ec87eb068a 0x245445a89a91d92) (w 0xe344b68d3712c2 0x18262b087db0c12 0x23fa3edc38d1209 0x1ee4701868f19aa)) (q (w 0x3b764d48e291676 0x334c31a848718d1 0x16ec4bc897b170e 0x28b458389a90f72) (w 0x22144bcceab0692 0x14041548edd033a 0x188447a4edd8ac2 0x36fa770c8ff19da))) (q (q (w 0x70c31086ab1212 0x31dc1d88e4318ae 0x1ad424382b3055e 0x26c45e287330fb2) (w 0x26a434c8c1d1676 0x3b841c686410622 0x3aac1d689789dc3 0x3b74770819d110a)) (q (w 0x31224bcc5610c12 0xf9c74184210286 0x169c4698c570efe 0x21a449b82a3053e) (w 0x2f1463b83b10a5a 0x190459d8b651552 0x25544a98915116a 0x1ad44d48733071a)))) (q (q (q (w 0x140470689030d32 0x1b40564edd8622 0x188465681b30132 0x24dc14e85a70efe) (w 0x2f14296847510d2 0x2cec4d88b651552 0x25e44818edd1c1a 0x141e30485610a0e)) (q (w 0x158617389c31865 0xdfc11b83851565 0xb9c0e546098706 0xeca4bcc38106fe) (w 0x19043a046ff8dfe 0x37c0d9811c9387 0x32b61aa8d269867 0x5b23ddc7bb0e31))) (q (q (w 0xb9c1c14e0d8366 0x4241b04edd84a2 0x1eec71881d703b6 0x6a40ce884c8f77) (w 0x3b8e0ce887a9dc3 0x1d5a772c19d1109 0x3b8409e8ee7833a 0x3bb602180a89dd3)) (q (w 0x39b60ea801b1cd9 0x17a404d84011569 0x39ac2c2892b0ee6 0x133c4b5806d0bee) (w 0x2bcc1c2886d180a 0x2d8c7148c710f72 0x25943c989711352 0x133e46c896f0552))))) (q (q (q (q (w 0x133e2678eeb0f19 0x241c4b78e0311b1 0x24aa267c507099e 0x307449548d98c42) (w 0x141c4b784cf0c42 0x2ad61758c3c899f 0x30f64368e2b1275 0x133c28381410292)) (q (w 0x141c5b3893a98e3 0x1e1c07589c896cf 0xe2c4468b571bb2 0x50c715c90710da) (w 0x47c2838c7116ce 0x51c61e4c71899e 0x141c638878d027a 0x4fc7154c3d899e))) (q (q (w 0x31c43c68c3d16ce 0x133e267811f0a0e 0x133c5b3c19d1119 0x339459d44cf8a0e) (w 0x7140e3864c8a0f 0x31c66558b3a987b 0x3ac655c72508d5 0x133c309891b15ba)) (q (w 0x141e2838aa9001e 0x133c28386151191 0x1eea283c7931552 0x38ae28387939dd6) (w 0x3b7412881cd0705 0xd242e088d29cd7 0x197c59c8c770cf2 0x26a43998a2d1326)))) (q (q (q (w 0x19242e08c2c9dbb 0x197c63b853b0cf2 0xd8c1888b3b17aa 0x1614059892f1216) (w 0x1ccc51687cb1326 0x24cc5b18af31352 0x24e47158e6b126a 0x30b655485071146)) (q (w 0x20ec43e834b1bb1 0x18546488dfb070a 0x141c55488a3185a 0xd2470e4507899e) (w 0x7145b88896985b 0x99c4594e1d8386 0x2f1463b86790d26 0x1ccc29d865f071a))) (q (q (w 0x10dc4d487eb0fb2 0x242c715c9b11676 0x23dc49c89331142 0x16ba735c5071552) (w 0x242c4598e7707d2 0xa8c62b82831142 0x31dc29d83b1053e 0x1ccc497838d178a)) (q (w 0x1ad45168b071352 0x2cec4d884370d32 0x140449986410622 0x39ac30a8e7791ee) (w 0x141e26785071552 0x37424bccc6f12f1 0x197c66089171172 0x245c45c88d298df)))))) (q (q (q (q (q (w 0x31bc33c864b07da 0x390c51687cb1362 0x2984151829f0fb2 0x26a439983b1068a) (w 0x1cc476e876e91a7 0x31be3a68769037e 0xe0c1c282c511a5 0x12b420f80670702)) (q (w 0x2cec29685250a4e 0x185428387930a02 0x1a3459b48d3899e 0x1ccc59d834b1b6e) (w 0x20b476e468d9352 0x1a344218849106e 0x26a43ec8e430202 0x234c280800f0e82))) (q (q (w 0x1a342608c6e8d1b 0x140459d852d0a4a 0x3545c9468d8a0e 0x133c30a868c91a7) (w 0x2e4e45f87408d1b 0x1d6428385590d19 0x1e4c0a08c708a0f 0x3b7449c45598a0e)) (q (w 0x2aa4721890b1266 0x140470e89a90fb2 0x1854283811f0ab2 0x150c6b14559899e) (w 0x5243c4876f073a 0x219a346c145028e 0xe34631823d16ca 0x14023c4c56b1d96)))) (q (q (q (w 0x50c3c4c7890c2a 0x6fc7154793823e 0x22643b787310ed2 0x31bc09f878898df) (w 0x1a36346811f0f26 0x15623c4c3331bb1 0x183c28384cf0d1a 0x2d146804559899e)) (q (w 0x2d4c06987bb00c6 0x156428382e91666 0x2aa473b468d8b1a 0x133c30a85590d1a) (w 0x1e4e6cf8d4e8d1b 0x2ccc0e681431d79 0x1a3417d84bf08de 0x141e28385590b1a))) (q (q (w 0x141e283860f099d 0x15664438ce110f5 0x21dc555838d0abd 0x32aa346c87d1116) (w 0x1eee74781010c26 0x1eec775819d0d19 0x3ba2346c507099e 0x3ab23ddcee10282)) (q (w 0x11aa5a2ce8f1bf6 0x14cc28984ad0c26 0x2bd42fd8df498df 0x221a638c38d047a) (w 0x4d43358c710c1e 0xe34637855f0d2e 0x26a43f5864119ca 0x2d8c52b86990e12))))) (q (q (q (q (w 0x21e4440887d0092 0x3b9c080819d10ee 0x3b9474784cf0622 0x1c02638c50718df) (w 0x2d1463882eb01f2 0x141c2808e8f1dc2 0x1eec63747018d1a 0x2d2c08e4b458a0e)) (q (w 0x32c06388bb065a 0x3a3c2808b4501a2 0x141c0c4868d0e02 0x267c20c8c48818f) (w 0x3b9c0ce888309f2 0x141c0638ee11d1e 0x11ac2098522865b 0x358c260899f0a5a))) (q (q (w 0x220c4458877071a 0xcb407c8eeb033a 0xcb628380c71d1e 0x14ac210858d1755) (w 0x6240368e5b097e 0x3b842b581b11d1e 0xbac07c8c088d1b 0xcb43468ee7098a)) (q (w 0x141c0638ee11d1e 0x50c09f8ee681f3 0x141c0638ee101f2 0x3e62c28d22818f) (w 0x31e2678615018d 0x37e2196c19d1105 0xe3469545078666 0x40c6cc468d9446)))) (q (q (q (w 0xec44e4836e8e03 0x37da396c73b0e5a 0x15a448d48bb858a 0x35424e4cd8f10fa) (w 0x13ac3394b459a52 0xec24a8b1d0ce7 0x29d42394b4b959e 0x3643f04a758826)) (q (w 0x16ec4d285850bee 0x25444ac89551a5e 0x2c543f4895d129a 0x123c53a47e98076) (w 0x2d2c567800b0fd2 0xf8401d84f10b1a 0x248253ac621020a 0xea604c8830ad2))) (q (q (w 0x23444154c6f962a 0xaa44cb4c719112 0x24944938cc10bee 0x248a695cc710ad2) (w 0x3a126c7c8850ad2 0x3b6457e8ac70332 0x6242c08475093e 0xec27a8c091a56)) (q (w 0x29746c78acf14d6 0x302463785491a06 0x414005803b14ea 0x27f253ac58d1696) (w 0x222444388731ab6 0x20946618aba90e7 0x1f6454989fd0556 0x2adc4b449fd95a6)))))))))) (q (q (q (q (q (w 0x2b4c3ec8a9313fa 0x34dc58d856493fb 0x27f459089629637 0x3b420649fd9636) (w 0xa340bf8773047e 0x1f3438486e115d6 0xaac2c2864d0fa2 0x25ac4b8884b111a)) (q (w 0x2464413896512de 0xb140cf89fd117a 0x3434198818b0666 0x2c4408f814500f6) (w 0x104c2938ad108e6 0x1fa42168549091e 0x2d2c2848acf002e 0x114c53a83630b1a))) (q (q (w 0x12b401d84f509e2 0x188408283e1162e 0x221c5558aba881b 0x330455d47cd9116) (w 0x1f342b489251252 0x2c6c56987d91526 0x32fc19782c50666 0x29ac08286230412)) (q (w 0x249a3e6cd8f159e 0x1f323e8c8890ad2 0x10362c68b4b081a 0x3a1c32f823d12d1) (w 0x264c145828f0cfa 0xed439987371342 0x1274221863f053a 0x116c40a47cd8076)))) (q (q (q (w 0x2a3c41288211022 0x149c68281b7158e 0x302c0c48d8f0f9a 0xec60483cb0a92) (w 0x20ac2b4883888b7 0x29ac1a5845a8f9b 0x302463784f50f9a 0x7ac20686130076)) (q (w 0x2d2c61182050bb6 0x2b3c082800b0b1a 0x116e206861314ba 0x222c426839d1471) (w 0x216c1ce87bc93fb 0x27f42b489251252 0x17d42218527028a 0xd84119822b0c7e))) (q (q (w 0xcc419782c505ba 0xd2c01d8549093a 0x5d2119ca6b0f9a 0x6ec1398275028a) (w 0x181c61f80e90c7e 0x2c195803505ba 0x329a0ddc3cb020a 0x6ec58f836104ae)) (q (w 0x116c11982050bb6 0x16345a58acf0012 0x62427a849d1b1e 0x31bc1e585491816) (w 0xec3098c09020a 0xe7442b41bb881a 0x18540dd4233871a 0x177419741bb881a))))) (q (q (q (w 0x12fc2c485b70c22 0x6ec106880d07c6 0x29e463741bb820a 0x9d601d84bf1732) (w 0x302412a841d0be5 0xa3a12ac1e50b42 0x1f3457e834b15be 0x7ac27a85bb158e)) (q (w 0x363c3e88a6b14ba 0x341430c8c23175e 0xec12a8c6f15d2 0x163c567800b0012) (w 0x95608281bb04ea 0x103663786191811 0xde422dc6051841 0xf34082832b006a))) (q (q (w 0x116e126845a8b1f 0xccc61085f513f5 0x176e198832f06f2 0x8dc33f89a30515) (w 0x163c7548333194e 0xaa42ed81eb040a 0x29ac52e85bb08b6 0x105c30c8d8f0fa2)) (w 0x95420683cd15d2 0x6ec13a8acf0076 0x9560dd861b020a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,810742502202146832),(19,70427603630808318149271692),(26,68915671629080378624761991),(29,1835103),(35,8523422703179470684310),(44,6494024117452704669832),(53,386605299826214757733571640212996262854666),(81,6899906535768877908119),(98,8929206030203710750855),(99,74961887142613322434355294),(108,1052283189531956009201350492207),(110,10183021592041931055122),(112,8117409665079062012051),(123,14462490561363849658374),(124,109412029908202684592807978),(141,34156102363161857339039758),(144,123615100178952994481725446),(155,1683603422718953213516427619811334),(166,119857237680263),(167,119859250954395),(168,1026944424327389391),(175,1094478076094898346),(197,85772108693537),(207,614091408353126425563939422254),(211,98416425255046),(214,83572548182049),(216,15033565217),(221,1053962721609965663),(223,80273610948643),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,111234457600773039487164461),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,194621209362531),(249,16617256657240110539194005292897812511),(253,1094498417932353582),(254,10847144907794660253702),(255,10847144912192706764806),(257,788223404620783751),(263,8412701700842472407194),(264,1035923583082487942),(268,7302553858654636807934968194465862),(281,12483526717),(288,13355924648406880313355),(289,10994520702001000833034),(290,10994736874783114616842),(291,10994736881380184383498),(298,8855473103703685259359),(299,1053937981860438154),(300,1053944579064422538),(310,1026919682966642856),(314,133606435151967),(318,8855504637145870639246),(330,1117026310801514671),(358,1616854395814428746),(363,11289668611578937106450),(364,11289920813158069854226),(365,11289920815357093109778),(375,8966135553747634798738),(376,1089971177462849682),(377,1089973376486105234),(381,133605830647955),(388,75264561576132708304052391),(400,465521978879489530049099808910),(406,15368724513),(411,123617129618052973334986786),(415,11289920815357093109783),(422,36574286156395327020204064),(423,614054529363309102598229131288),(436,91276150149420264703877134),(441,1670866251771330582),(456,1414162722278776874),(457,117570471175457090184601610),(481,14794739153262386675778),(483,121510666248348),(491,1468216364308684806),(493,594281947880402488685769261070),(495,120410819149978),(505,62871485144761566481203340),(507,1067481219825541326),(508,9150639005139001606187),(510,1711431637256331309),(511,7637771781922016583734),(513,57491443542417847953778846112267059206),(516,8634067138824709456076),(519,262466865186225991416331452422),(520,4549806655356813774617112663118893514687528970),(530,68916557171886655438127242),(557,8929282590301354418349),(563,34156102444244794721402912),(564,8302016731701142880394),(565,1035943376841785478),(566,8486488675484553076870),(567,133605831172274),(585,1035929630799093894),(586,133605831172277),(587,16616688737389691836617105506075492358),(591,125359426773137),(593,1085492869623087313),(594,1026944424327389329),(595,1085492868750647441),(601,1522266157712302098),(602,4206317070399232958482),(605,1026936727209050259),(615,74962256289190918019096670),(616,117111881121927),(618,133605831123122),(623,465519862336850895076083253388),(638,136904500322508),(639,8892357587952867737753),(640,11677712430),(643,824256598410469415),(652,1121521666239381658),(653,8929066404873044705419),(654,1040432681274695830),(660,986403777450582091),(670,123314123386407213708361757),(672,1053962165746786371),(683,123160135155868),(684,104580717400684026562592794),(687,63778184716348),(688,69520134534379144305860742),(689,29319845686869884500394006),(690,916150591401302634678472015922),(699,12987016787981905428497),(707,194620672491619),(708,16242262243),(710,15705358563),(712,1859759),(723,1094495670428213395),(724,981868288160776225),(739,299615645683329272013247643682),(740,13282160193960348811304),(741,2028404386284037923462673126735878),(742,13282196226605859799080),(743,1121530463808970936),(748,1080992019110232232),(759,53332622639133),(766,3984911084076289884192),(768,14905473674646081077292),(772,56523849801454888566390798),(773,131957302050988),(774,131957301944492),(797,9187577558973266985127),(807,134704335896755),(817,549957784193497929607120731413282958934050),(822,13724918087124272185396),(823,1121529913046163637),(824,32340942606690650733887502),(825,136355885359284),(834,13355951674954057474095),(838,15385678985515638415391),(844,3539038),(845,14351864145614343323654),(846,4169446096401391386672),(847,14499438098204019736582),(848,14647012050793696149510),(849,14315123789751604543522),(850,2312442300355490579888528234397714),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,1026944424931451080),(855,2454451368833296568934078905237521),(856,1914089222441615402),(857,3514655),(858,3547451),(859,279806791112572900514021892156),(862,14499591230488700059682),(864,133602945179801),(866,3449113),(867,3514649),(868,3547417),(869,1585320401323024457),(870,3318043),(872,3416349),(873,3514653),(874,3547421),(875,157787167096892),(879,1117015865104793657),(880,3547423),(881,14647165183078376472610),(882,14794739135668052885538),(883,30226244894692669781499910),(884,3187043),(885,3187015),(886,133606032556210),(887,3186983),(890,125359426347153),(891,3186987),(894,2271877479334687806636249575604240),(895,2213825487468602114080),(896,8966144560946687983763),(897,8486326530506415587462),(898,2482270),(899,232756908816962640674497576974),(900,3547439),(902,4464621025928226996256),(904,3186995),(907,3350835),(908,684627416971264024),(909,123157516910649),(910,423369154989801494),(911,2028448957264014187361744988487686),(912,1292563883072208918),(913,3547447),(914,133055538421906),(915,8080610766820489085070),(916,136355885326525),(917,436899193714614294),(918,129361814882669232803545114),(919,32644945066125572801159182),(920,80273610948675),(926,3547457),(927,14647165200672710262850),(928,599232499111764944048062873734),(929,3285329),(930,3318091),(931,3318099),(932,14942313105852063088706),(933,15052993570294320398402),(934,80273610948709),(937,846779544618852499),(938,1360149213027319846),(939,80273610948638),(940,121502545199136),(941,3023183),(944,3481935),(945,3514703),(948,1035908187906162790),(949,8929070911221921120426),(951,1089951383434608754),(953,1630365194696540234),(954,2842911),(956,2842718),(959,1080944184179867760),(962,36574286124868480226754592),(963,423371354281492506),(964,101711335620639),(966,1116972981198831736),(969,74962366951655808462897299),(970,113648177637705798149529696),(971,34458075586179676921987090),(972,2089335797133173826439968242941962),(979,2974017),(980,133605361270938),(982,1042418959786412277014991396902),(985,277331515939561726010775109666),(986,14942313113000029519938),(987,1053922586415644778),(989,842258351462817825),(991,4464621029226762076208),(992,508965588745044048),(993,1058466873409683661),(995,886438216995910086038189817886),(996,3416435),(997,3449203),(998,113259898986520),(999,13651113095330943262802),(1000,131955220676703),(1001,2434178864865653283477311055216692),(1003,1657386792460812368),(1005,133053390143549),(1006,193520556703775),(1007,990912328639324365),(1009,3514715),(1011,116010826260658),(1012,5030636817228811678236293952028767),(1014,3121246),(1015,126455515504777),(1018,436900847076114464),(1019,986403780672577675),(1020,63778922938460),(1021,423388948615282714),(1022,3473502),(1023,2170450587824091512782729209135118),(1024,824256598411174023),(1029,1026919683100868776),(1030,127007687368839),(1047,1094477526070509718),(1064,481935743771099215),(1065,127007485812883),(1080,122105677195626758332055586),(1081,594281947437545510282931404830),(1095,1247046469598402444110914919839952431605977935049799202810015844524104),(1096,824241204979908742),(1098,819735405792378934),(1100,837749804301860922),(1101,119858445148206),(1103,927821796849270862),(1105,981864992377716826),(1107,936862535235256395),(1109,1715937986267193447),(1111,1441184320109936669),(1113,2454431560583041301546289728946210),(1115,1053937981860438171),(1117,11585361481450796834863),(1119,1035943925054292115),(1121,842272098311438490),(1125,232760536037143348928926007322),(1126,133603012305043),(1128,4464621029223607566361),(1129,116010826260627),(1132,136351186878542),(1209,15369437304),(1210,95667176218673),(1211,12322934001327489499206),(1212,6936818045462168944774),(1213,196819561537571),(1214,125358554357963),(1215,1052317043181588912955169054823),(1216,3383655),(1217,3383583),(1218,2629919),(1219,11843233051280771596310),(1220,9150621011627119288416),(1221,7637699726526800527495),(1222,157783945510944),(1223,10551947470165694996502),(1224,28411823012470417455759374),(1225,3449209),(1226,3088705),(1227,4464634545524142039088),(1228,8264979067335235330075),(1229,70730204065627244266381342),(1230,299616550422010319259375419406),(1231,15302492313),(1232,3383599),(1234,1693419988130340967),(1235,2892063),(1236,3383390),(1237,11031603344631304355874),(1238,3468343687822224572433),(1239,481935193277063182),(1240,53332622835744),(1241,10551893412126692425745),(1242,4464634545523806453830),(1243,3383611),(1244,554660008236408864685138469000),(1245,1080943081916342302),(1246,594245071879327059109264850984),(1247,3481959),(1248,4243233078744483151910),(1249,569508639874179046496250413171),(1250,66527433572408),(1251,1058466873409683663),(1252,14631419999),(1253,133605428519114),(1254,4169432579004030124064),(1255,1026937277300465809),(1256,986399381619138699),(1257,11142297321521979711530),(1258,1878064824006098994),(1259,1441214006924009504),(1260,3506270),(1261,11806425144171730042905),(1262,355801964828901393),(1263,1292559484488859662),(1264,1080949679992578107),(1265,101167352135703),(1266,108205613165563492789141574),(1267,10551947470165694996494),(1268,423364756406353958),(1269,11142315338119512449038),(1270,8855364996965891448886),(1271,1094477525801844870),(1272,282280554095039643588122443794),(1273,1396182408629731366),(1274,175925820325936),(1275,136355885252793),(1276,13577348635934796931113),(1277,4464621031976212037680),(1279,232747236229669978938445873166),(1280,10551974489564368805902),(1281,2629947),(1282,8412728728488691105946),(1283,28411970586423007132172302),(1284,1715924790651093024),(1285,11437499272096421175334),(1286,55314591967526261657600136),(1287,3514721),(1288,2892097),(1289,2170465435547780508135207559380998),(1290,3449143),(1291,10588867999156358742048),(1292,3121473),(1293,707150362641645626),(1294,3383643),(1295,2892123),(1296,2842939),(1297,3416379),(1298,2580767),(1299,3121499),(1300,1008886590141939808),(1301,3579028681705518579744),(1302,3440734),(1303,8633918497494601515146),(1304,3481903),(1305,1914056233065955342),(1306,2213861516815712436238),(1307,3383607),(1309,2213861520664204410902),(1310,1414228693312036890),(1311,2547999),(1312,3800452647788931833870),(1313,1040432131183337622),(1314,3416445),(1315,14315123807345938333762),(1316,16309330098),(1317,3579091739246187642912),(1318,15369625702),(1319,29922832695026112912244742),(1320,2213825487468333629454),(1321,3383631),(1322,2892111),(1323,3416411),(1324,2744607),(1325,100617260679225),(1326,113261375381550),(1327,990912328639307915),(1328,51681073430560),(1329,51680267993117),(1330,128653330300989),(1331,136354072559711),(1332,13208413754460270542886),(1333,136353267253343),(1334,1053905541636317214),(1335,1089999759597133854),(1336,8634085096041432768608),(1337,1396146123604959254),(1339,66196252509633430609363084),(1340,16309330130),(1341,423355959239426062),(1342,16711983288),(1343,842274297670213779),(1344,3481969),(1345,123159933321309),(1346,3383659),(1347,4464630041924447559754),(1348,102816753819802),(1349,11585037195888474431514),(1350,423369154452783121),(1352,1693419988063158328),(1353,3383667),(1354,209460992081952),(1355,522468138068213789),(1356,3121515),(1357,1666430276538884178),(1358,1053958323832209555),(1359,226503422312480),(1360,2213875028714173235226),(1361,2213875032012842336282),(1362,8412728728488221696160),(1363,2028404384168011861222355525255174),(1364,6510305312),(1365,136347294523422),(1366,3088755),(1367,11142315338119445266446),(1368,1117021357562339383),(1369,2213825487468602064910),(1370,1094498968963309715),(1371,1666398390298755122),(1372,940907578724466818133751808060),(1373,13651113095330943262770),(1374,1008927826727501980),(1375,136349642858551),(1376,2213875027614258954266),(1377,2213875032012305465370),(1378,282270278373146871828672757766),(1379,113259361722383),(1380,13208332681418425950255),(1381,3121467),(1382,4280058989255642726426),(1383,2039903),(1384,936862535503716487),(1385,1693419987928932408),(1386,981897974974627872),(1387,3800452647788864684046),(1388,36574175493948579256852512),(1389,4169450606599229530144),(1390,355810211233259542),(1392,123155772080189),(1393,8264789916147932979215),(1394,1008885487811026959),(1395,990912328639144083),(1396,1058469622188712090),(1397,3481963),(1398,1094477526070542490),(1399,11585073225236054728730),(1400,32644945066126123295170586),(1401,3416427),(1402,3948026603128125538351),(1403,93698170950993854387904562),(1404,131951865233469),(1405,131953073455153),(1406,131951059410991),(1407,1711429987989159996),(1408,932356183070220359),(1409,8412728722990328021142),(1410,1657386792460615728),(1411,3449191),(1412,508965588073840688),(1413,14094229639),(1414,1026942225169875094),(1415,15302631633),(1416,936862535503896711),(1417,34156139337732942140399648),(1418,15302664396),(1419,115462613680263),(1420,133603951558803),(1422,134156727894235),(1423,136351858401432),(1424,544998782333812786),(1425,125359426773199),(1426,1026942225236975816),(1427,133605831188693),(1428,1896072624640639014),(1429,14094508182),(1430,1292586425678266400),(1431,75264561576132708304060583),(1432,120410617782426),(1433,1094498968359362743),(1434,125359426732185),(1435,66528238878776),(1436,66528171769912),(1437,53332622934048),(1438,927843788289327131),(1439,34156102417216046910119953),(1440,53332421525578),(1441,175925618802717),(1442,9150679559526753427591),(1443,23879015370781403396653070),(1444,86441664356061815668711446),(1446,127007687565462),(1447,4243016880121228558358),(1448,1657391190910009385),(1449,1099011914909311159),(1450,13577312604388663763017),(1451,423355959239458838),(1452,13577312604388730871887),(1453,61057026490673648194666635),(1454,8966176068551893532811),(1455,1585320400450560032),(1456,1873550777609060384),(1457,3407966),(1458,53332622442525),(1459,136347495702561),(1460,55616491349509745386070151),(1461,226507180834876),(1462,123615100291544634567647238),(1463,1657386792527724561),(1464,423370803921633306),(1465,36574286196933771651768400),(1466,238048025772061),(1467,1842027227269890082),(1468,53332622934041),(1469,3984920108318981578781),(1470,12765628834200219279389),(1471,1950088878576943126),(1472,109413756493959),(1473,13577312604388260962351),(1474,62128917282895),(1475,544999334170386526),(1476,74962440756647601322213550),(1477,8486331036855090659496),(1478,9187573047673904054422),(1479,13208413754460270772294),(1480,824256049930616982),(1481,599232500034115663481835536518),(1482,1121529913046130869),(1483,62870046267194771252543623),(1484,1058469622188753101),(1485,109416789780668749611425866),(1486,74962366987671961165291689),(1487,544987235649716256),(1488,1121529911972389045),(1489,1080966175620202523),(1490,12765561280205473407007),(1491,133597307232307),(1492,4464621029224211669024),(1493,1117026313418997970),(1494,1085491220019650705),(1495,123708816728209),(1496,1032515441575013017177448480794),(1497,145657470096019569166547312004427082432546),(1498,127007687098503),(1499,51681073496096),(1500,63777983397948),(1501,226507516444776),(1502,936862535504150543),(1503,2271889873848535090615370251567138),(1504,269902967976462551764787347462),(1505,1666430276203339874),(1506,51681006321696),(1507,1558295504352436253),(1508,14094033031),(1509,8965964399367460831366),(1510,1932097572764876880),(1511,113652309244507547402813512),(1512,208914994790459),(1513,1441205211099496473),(1514,1630361895557636173),(1515,1711431637659377756),(1516,14942785992609566883906),(1517,1801502528748806162),(1518,175933739171872),(1519,34155991763780352463994912),(1520,13318999609771288756258),(1521,16309305557),(1522,1378133375638200343),(1523,1585320401456857117),(1524,134156727894099),(1525,111838108835827811588194388),(1526,4280081525947691925536),(1527,62871706699349633019265160),(1528,6775141880085588885621298107613254),(1529,1445708813008863264),(1530,14020070494803673833564),(1531,1094503916765421707),(1532,1058466873409495179),(1533,136355885252797),(1534,1089975025887764626),(1535,8929066404872709161106),(1536,409871001766641678),(1537,846779546028187787),(1538,1058449279075721355),(1539,226503153811488),(1540,15369617503),(1542,777500098112323837167787278395),(1543,1441218408795824169),(1544,63144820470472317848695823777978089506),(1545,1085492869623152800),(1546,1657386792259280913),(1547,1094477526137757862),(1548,1026942225773822109),(1549,2150183021712667094620374800023562),(1550,508960090515693600),(1551,13651113095329265180691),(1552,1090000867967975594),(1553,8929061901822569136274),(1554,232749654376484134973912326158),(1555,247605539200129040543652315146),(1556,16711975116),(1557,175925820325920),(1558,1441218403963764753),(1559,175925820260384),(1560,522480785271013458),(1561,55616380669045303061651592),(1562,102816619479187),(1563,134706416558269),(1564,6510305305),(1565,1121529911972421813),(1566,203417369329699),(1568,86441664338046867269173273),(1569,12322934001327489499150),(1570,1094478076094898330),(1571,73450729886136926427529384),(1572,8412701696994047139994),(1573,1666395090622799925),(1574,1094501716937072787),(1575,1711434386572542012),(1576,10067009607),(1577,15089945614031377539106),(1578,13208413748962376736809),(1579,52174511276858908223245567086349860904),(1580,8966176086144348250251),(1581,73450729886136376067539078),(1582,1094477525197996179),(1583,1338782651207984607975840436797446),(1584,1657386792527921199),(1585,423371354281426970),(1586,16443654324),(1587,136355549880497),(1588,299616854756740847033538379810),(1589,931005871208383140415272714336),(1590,2150183023526277184971203076702218),(1591,15302492255),(1592,72541157532068341101101086),(1593,136351656902713),(1594,1058448728716075162),(1595,175929981050912),(1596,1711543786435682336),(1597,14315123789751940145186),(1598,265738769112760346),(1599,122407096840658888262115334),(1600,1026944424931295389),(1601,1441184319908610073),(1602,14905419600110645796898),(1603,102816485294234),(1604,9150404814659709632569),(1605,8302030241399103266870),(1606,120960977551507),(1607,29319919527921813883011104),(1608,1094478076094660755),(1609,601707171482019217629267410998),(1610,846779546028318867),(1611,11142342353119804006414),(1612,10551947455322220896270),(1613,136904230830104),(1614,51681006338090),(1615,163425616307353245215308726278),(1616,1089970077414260850),(1617,98967590600734),(1618,74962366974160062704402582),(1619,102816753819818),(1620,1099011912359174291),(1621,73148498570856949995421830),(1622,100617260703897),(1623,1013411633064902808),(1624,134156727500975),(1625,115460466196614),(1626,4464639043075850993704),(1627,12322906976431257542726),(1628,6774904225824438227951665614864398),(1629,8966153560996902494342),(1630,8634062630277010899082),(1631,100617260753031),(1632,1089984367642452046),(1633,1089950282781990928),(1634,1974499),(1635,8486321992267675230262),(1636,128650444644382),(1637,788210208870621214),(1638,6494042137350181625991),(1639,990912328102027403),(1640,12987016787981905813536),(1641,13577348635934797389872),(1642,13577348635934797389871),(1643,1085466478122246174),(1644,12064621012759039246370),(1645,914332989407846546),(1646,6510313497),(1647,981843547941068830),(1648,12765628834750780792858),(1649,990912328639144093),(1650,119853277749278),(1651,9150679559526484951190),(1652,11326751249810657181730),(1653,436900844592824345),(1654,4464621029226963517519),(1655,599232499111769452597506064552),(1656,101167352037529),(1657,15101141145),(1658,6936818041062713122950),(1659,8412728727934975844506),(1660,125359426871515),(1661,927841582420713487),(1662,28723388447),(1663,1582191371073917348503010435743750),(1664,1117026313418735794),(1665,73146875099735434166681735),(1666,102265051635847),(1667,8855256877040266960950),(1668,13208386729564038815782),(1669,111229809129352855871160336),(1670,101167351849095),(1671,75264635363083714307678375),(1672,824252750187544710),(1673,8486511142352177471567),(1674,297137347494716228791800496162),(1675,1099011915244781735),(1676,1121523862846480534),(1677,100615447625752),(1678,9150675058121249792105),(1679,9150639029324163661929),(1680,1116991675178483832),(1681,13355924648408021327914),(1682,522467590057222173),(1683,101167352135833),(1684,9150679559526753444023),(1686,125359426871453),(1687,136355684065397),(1688,9150675030637351862389),(1689,124806650757288),(1690,8412557571359201657000),(1691,1090003059340124272),(1692,247606446115881703097323814922),(1693,1116992770998689846),(1694,1117025760709615670),(1695,1026944424797135051),(1696,13872496542763753201720),(1697,819751347033055286),(1698,1012654900665982928595003260938),(1699,990912328102273181),(1700,1058466323049701515),(1701,68915671624569631903293594),(1702,101167352037511),(1703,101167352135827),(1704,1094477526137757831),(1705,4103501831972760588003893858323376422833782818),(1706,6457018031068129869854),(1707,102816686727315),(1708,6936818046012461760659),(1710,120410617364555),(1711,1040432681274720431),(1712,69823878640316744065187990),(1713,544998783139414076),(1714,73448811005867911578877978),(1715,6494042137350181625995),(1716,15503015966),(1717,1121529363692978356),(1718,1121521114201645228),(1719,1089990966390153351),(1720,133605361016971),(1721,119856968753176),(1722,121506236194840),(1723,1053941280395296874),(1724,1026919682631098536),(1725,927840490828922958),(1726,8486430115490425069607),(1727,981870484633411611),(1728,318540520065172189792365734151937308483598),(1729,8486484121854260568154),(1730,8265123242997524987979),(1731,8633913996085943459883),(1732,1008908577286864928),(1733,1008905284121591904),(1734,85768014356507),(1735,126457662455903),(1736,69518842685763405895426071),(1737,1008885483583037465),(1738,1035926881885814886),(1739,9150620988537844391975),(1740,1094500068474699926),(1741,3367548648892260790728930442054176270729756678),(1742,86441664356074460052430873),(1744,1441214007192444960),(1745,1441184869798633497),(1746,68915671629080378624622727),(1747,8265069139324829949967),(1748,3468240113277132259345),(1749,747786514375139103323181146126),(1750,1080965627274182828),(1751,594274089419844137426158207116),(1752,1099011913835569335),(1753,124806113878154),(1754,6936696433977169379421),(1756,299616854793593808832296452114),(1757,2434178864865948503441732438204450),(1758,747805852612901954708832616486),(1759,15052993577442286829634),(1760,123626685103568789487026210),(1761,1040432681274515591),(1762,222109000056931),(1763,1010195646232350740450671951938),(1764,747804643539490373091471999016),(1765,10847144907794660253719),(1766,931042135182631542382517485616),(1767,1914089222441812010),(1769,1950089428668399654),(1770,117570471193471488694116358),(1771,508965588342390826),(1772,53330340937759),(1773,1026944420635943057),(1774,7708172336237054321208571025776666),(1775,1711431636585504828),(1776,1026944424126046361),(1777,10884029392041627942946),(1778,1026944424863801489),(1779,891425031574052344718489354278),(1780,9187505493131415257245),(1781,16616688732437931716369072554770653190),(1782,15680241428240252919825),(1783,122406174417886809864421391),(1784,1089998668676251814),(1785,544759813611972031365770264710),(1787,11585037196439035723823),(1790,1010267275345448851108805279782),(1791,487304290122605574901487157182466651111458),(1792,103916131229862),(1793,508958438899179552),(1794,86441553765684210439553055),(1795,2028404384168196360188290884845583),(1796,101167352037399),(1797,1121521666642026641),(1798,56825306493165181198278796),(1799,1116992773615460380),(1800,1117012562409168989),(1801,16617195810009183558124995084640542726),(1802,68915671624569631903293579),(1803,1825580289944514897476308764278790),(1804,2028404384168196360188290012364806),(1805,710651031360814145703676182554),(1807,113260167282749),(1808,117269494108169190139822114),(1809,14955417426364607916704153666395979791),(1810,1053965465691201632),(1811,86441664446142054620454934),(1812,508958438966288416),(1814,8892357563211104788625),(1815,2914855805465093472273),(1816,828762946549137542),(1817,65891770268190812672352271),(1818,8855419025868774957083),(1819,34155733486838174024327200),(1820,9150404767373192331294),(1821,3468397745861227175958),(1822,806196014372839450),(1823,8043708243427744768027),(1824,3468397745862233817119),(1826,792372905794208177751364730894),(1827,129357276573792385525563407),(1828,101167351930931),(1829,8966158054153451397289),(1830,11806997156850347401248),(1831,8080601748622762098766),(1832,247617327739620402908436430882),(1833,136349911810109),(1834,119859250946183),(1835,8707655931444491026493),(1836,6863008500583537827867),(1838,55617266144289887205113992),(1839,8080601732130087682126),(1840,2914887322415409610766),(1841,4464621024276342235168),(1842,16949685320931284633034605010952142854),(1843,62870046285209169762017416),(1844,4243174508307478405146),(1846,16616688715104353277841031299877453839),(1847,851283145185796126),(1848,1080992567254687822),(1849,1117005969499996217),(1850,1080962878159519856),(1852,7674638256168252833807),(1853,1053962166686457949),(1854,544750745893543643508466991252),(1855,108203104088588605979025455),(1856,1094498966950027442),(1857,8855491099955487432747),(1859,927843781712404495),(1860,594281948618326294829747003422),(1861,8855364976073895190575),(1862,1080947480969617441),(1863,10201341985),(1864,981883686357368922),(1865,1080949679992873053),(1866,114856808354500720858873916),(1867,2170450588126765901213887908495374),(1868,8965959893569615552647),(1869,8486448143090188738710),(1870,136355751149778),(1871,66800715464475091397607563),(1872,124806851911818),(1873,9150675063618673557560),(1874,3468199575932750782475),(1875,8855477611152610369702),(1877,544997684231782456),(1879,8043618171433854951451),(1880,522479686363365468),(1881,828762947891421322),(1882,56825417187140971892138077),(1883,66196326490279354777616518),(1884,114856808282388700995469372),(1885,133605360787591),(1886,74962366951660756466589852),(1887,981868291314892833),(1888,13577348635934730281008),(1889,1080949682677350433),(1890,74962366776000577105117318),(1891,842273747645841542),(1892,74962330121229046781820984),(1894,1837511533753065478),(1895,8264573734019970367510),(1896,1058471271858921682),(1897,1094503917369958619),(1898,10552235711536962986001),(1899,1414162721943052317),(1900,72544183180948034036293662),(1901,1117026313419071698),(1903,837753100084658209),(1904,10469777441),(1905,113256207859745),(1906,126450683093025),(1907,657601420891791393),(1909,8486344547653704114310),(1910,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2562325,get4 s2562325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2562325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952206c38d1541 0x6ec30b81bb0c1e 0x24cc2b388848377 0x24dc75f8ba884ab) (w 0x262c04f88730ace 0xb8419983610462 0x6ec5338331065e 0xec0fd84f5159e)) (q (w 0x163e0828c6f078a 0x159c49b88d11075 0x2c44234818918e2 0x299c00481fb0b1e) (w 0xf140dd8255159e 0xec27a8c6f091e 0x2c58b84c70c42 0x4140dd89c909a2))) (q (q (w 0x220c2b3893088d3 0x11a60dd84690b1f 0x35ba062c00b0189 0x62446845db8016) (w 0x17ce30c89c88bbb 0x2722234c4690376 0x11a40dd86058c26 0x1ef630e89c888d3)) (q (w 0x1eda0ddc4690376 0x37da234c77f17ae 0x93c1c1498b871a 0x27f627b83ce9347) (w 0x14842a485471756 0x6ec01d83231d6e 0x12fc32d8ab514f2 0x7342a48a5e9473)))) (q (q (q (w 0x6ec01d8a391606 0x12fc32d8ab514f2 0x1d5c2b4889e9473 0xec5988b1494eb) (w 0x3af2547c4bf14f2 0x14842a4854713fa 0x29d454780650286 0xec55a8b331472)) (q (w 0x151e25f8a790376 0x16324fec38d06dd 0x29e401d85471da2 0x159c4514a39897e) (w 0x159c44448a38eae 0x138c5d54a8f926e 0x1032550c4f309d6 0x266c2b388f71afe))) (q (q (w 0x2a8401d440d8552 0x2a862f9858c9337 0x299a4cdca391336 0x19742c183d1136a) (w 0x195c32d84e909e6 0x26d601d82eb0986 0x21ca2eec5dd0b01 0x226c1a58ba9032a)) (q (w 0x35cc23986210136 0x13cc27a84e114ce 0x13c425c83cf082a 0x26d4451858f0076) (w 0x28e44cd8255151e 0x13cc33948738376 0x21cc32d865305c2 0x2c0a170c03b0c32))))) (q (q (q (q (w 0x19ce24781510972 0x163c3398aa105c1 0x272401d8a391336 0x17dc56c42e19472) (w 0x18843a046738696 0x13c425d8b0290e7 0x266e27185208977 0x22444cd8401150d)) (q (w 0x197c45584690a5a 0x11a60dd87b70efe 0x1da423484f30f19 0xb840dd803b0ede) (w 0x2544543895c88d3 0x12ec4a6895512b2 0x1fa24dac4010826 0x32342a48a398c42))) (q (q (w 0x11ac27984f1136a 0xec23481030982 0x1c0a234c2e10376 0x26d608180d50c42) (w 0x62412a86731135 0x160427a8d730c42 0x163c08184bb091e 0x19ce547803b1392)) (q (w 0x2a8649a8567110d 0xfcc162818b0819 0x11c444d87030ac2 0x113c2a98a8f0c42) (w 0x26d4274857b09ea 0x12ec2478aa10ce6 0x6ec4e4803b0b1e 0x11a40dd88a30206)))) (q (q (q (w 0x62c2798a668317 0x29d20c5c03b08d2 0x186423543f38c32 0x6ec1f981030982) (w 0x62e0c585f30316 0x149c0a4899b10e5 0x107c00782e10376 0x22ac5fa43f38316)) (q (w 0x2544697895d081b 0x11a64a6895512b2 0x13cc29682e118de 0xfce01d83f30a92) (w 0x2c54238c4190a41 0x24a225dc03b09c6 0x29bc2c285538ad2 0x18bc3dc8a850ee6))) (q (q (w 0x15a449245618bee 0x154c4454673910e 0x2a4c25687ce8aa7 0x18bc20087b90a42) (w 0x17dc2dd865f0ac2 0x62a2b0c5530ce6 0x21ce1f98c090976 0x197c3e78aad1349)) (q (w 0x228e01d84f314d6 0x6ec439846b095a 0x19cc17085530fa2 0x1032439c3f31b1e) (w 0x33e401d440d8cbe 0xfcc43988ab9812 0x186c25d8b9287e7 0x10840dd8bf90a42)))))) (q (q (q (q (q (w 0xfcc30c82e11812 0x18646048cf90316 0x17720c5c03b07e6 0x13d42758d7302a2) (w 0x226c2c78a8f04aa 0x299c01d89c90c42 0x159c44543f38316 0x14b420645dd9272)) (q (w 0x2a3c12a8a6707e6 0x62c55082e10bba 0x272430c803b09e6 0x17dc5b9418b8316) (w 0xb862dd89511a5e 0x62a1f9c39510b5 0x40c23648738c26 0x10640a4852688db))) (q (q (w 0x12ec58a87411337 0x11b453a8c090076 0x33142a386150376 0x33e443989c90316) (w 0x21cc4e48c090076 0x12ee6048b148317 0x16240e78ea11631 0x1d0630e818a8a8f)) (q (w 0x40c0688ca51199 0x1494290806514ea 0x1d040c581bb097e 0x3a2c33888f490e7) (w 0x3a242b48b3d10b6 0x19c656386730fa2 0x29d44dac4c115cd 0x21cc2a94aad9336)))) (q (q (q (w 0x1cdc4c9867d0cbe 0x1f34154834b076a 0xec2c084f50312 0x187c52e8a6b0fa2) (w 0x21da39bc7410316 0x1022439c8f50ad2 0x33e439b447188e2 0x13cc3a0803b1812)) (q (w 0x8e40ea47378076 0x1cdc4e44ad98e92 0x1cde0c586110e82 0x1d0640a8569100d) (w 0xec24c849d0975 0xaa44e6449d8e6e 0xec2bf87368977 0x19c42b48e5e939b))) (q (q (w 0x129455689c91db2 0x185c52e84eb162a 0x62c01d861f140a 0x2724604849d0e6e) (w 0xec2bc89cd0376 0x293458a41bb8e6e 0x6ec247818b0b4a 0x237a0c5c03b0e6e)) (q (w 0x6ee0c588750ad2 0x1cf430f89db14b9 0x62432f867d0fca 0xec27a87cd0682) (w 0x18443e881bb14d6 0xec27985810aa6 0x16645098a5c893b 0x5c2f385ed0c2a))))) (q (q (q (q (w 0x21cc2908aad0802 0xb4416984ad0776 0x315455d87cf0592 0x1f644c08a851526) (w 0x302458a865f0cfa 0x29ac27a87cd0682 0x16140dd803b09e6 0x15a66c785530ce6)) (q (w 0x1154264891f0dcd 0x10344518a8707d2 0x302458a842d0ac2 0x26042d68b8f004a) (w 0x1f341a08ad30fb2 0x16ec0dd803b09ea 0x1f442a986730b0a 0xec2798a6b0ad2))) (q (q (w 0x2972206c49d1b1e 0x183c3e8861b1752 0xd0424e8d8f081a 0x160427a81890f9a) (w 0xec2798a6b0376 0x127654a8692881b 0xd0429084ad1641 0x13ac53587cd12fa)) (q (w 0x302401d84f309ea 0x10222b0c1bb0aa6 0x37b43f045698fbe 0xd0430f867d14ba) (w 0x29ac3e68d8f0cbe 0xec27984f51146 0x154c3e884ad0376 0x1d04251867308ea)))) (q (q (q (w 0x30242b484b7094a 0x325a2b4c03b081a 0x1f9452e8709158e 0x21cc33e823704a2) (w 0xd043e887411842 0x129422482d10cbe 0x25f453587cd0946 0x13d42758b150ac2)) (q (w 0x154c604803b09e6 0x10362b4840d0376 0x26722a9c0f11089 0xb844aa456181e2) (w 0x104c51c42e1929a 0x15a630e803b09e2 0x29145408cd31571 0x31f439a873907f2))) (q (q (w 0x17d41b1838d185e 0x5842288afb07b6 0x47c1b1814b175e 0x52e01d85810312) (w 0x191c1a080f106e5 0x2224423858503ea 0x259c4b688ed1a6e 0x265a0b0c18b12c2)) (q (w 0xffc40785f70556 0xdce4758d3d11d2 0x210c32f83410ac1 0x5fa1edc88512c6) (w 0x2a4c3e387cf0aa6 0x1f943ec86e11302 0xffe1ed865f134a 0x3c456886af1049))))))) (q (q (q (q (q (q (w 0x212444589690ede 0xdcc1ed81f507fe 0x1ec30e818b02c2 0x1b741558a3282c3) (w 0x3c4568817f104e 0x2234425878d1b2e 0x5840c588f112de 0x1fa40c4814b033e)) (q (w 0x188403d805d0b02 0x12b4270811f08e6 0x15a464685210a4e 0x13cc30e84f109ea) (w 0x186420686130076 0x1874170414b881a 0x13cc58a895d0c32 0x11d424c848f0076))) (q (q (w 0x52e01d840d0296 0x62c43a856711c1 0x5fe0a5860482c3 0x1f8406c86211135) (w 0x17dc32f89c9134a 0x9542c28a8f0b76 0x27240bf861d0bba 0x17cc0a58aa114ce)) (q (w 0x36601d84f30296 0xc6c53a80eb1769 0x197432b82c501a2 0x1eac39189930cfa) (w 0x13d43e683410f62 0x1f420a5c1bb0076 0x10040a587730c22 0x12fc292852100ca)))) (q (q (q (w 0x2eac2c1858d01b2 0x19cc53584090796 0xec69f80d9097e 0x36425f852114f2) (w 0x9d406c414b959e 0x52e3de80d98296 0x95431088d11135 0x6243098a8f0296)) (q (w 0x13d46b989c90b02 0x36401d84f314ce 0x163c4e4803b1646 0x52e45580d981b2) (w 0x5fe01d8cf901b1 0x152429684691629 0x186401d84f301b2 0x52e0a586130c3a))) (q (q (w 0x52c25f8a7902fd 0x27ea0bfc6050297 0x13d46ba83410552 0x58406c803b0bee) (w 0x52c5338a8f0b76 0x187431082551136 0x52c55089c902fe 0x13cc0a589c90c32)) (q (w 0x21c08d403b8076 0x46e0fa89f281b3 0x10220a5c2c913e5 0x25820b0c3cb097a) (w 0x32f208dc8ed0236 0xe7457f417f8982 0x46e08d88d48317 0x79c0f0835d14f9))))) (q (q (q (q (w 0x215454588da833f 0x17dc2f541bb91d6 0x24040c5890284ab 0x13d4420427590ae) (w 0xb864aa83ce8557 0x215a064c0c901d1 0x26a21aec8350342 0x110421143738076)) (q (w 0xffe1c68bb687b7 0xec5e2440d8076 0x12f675c893488d3 0xec5228a570a26) (w 0x154e01d8e388a93 0x15860cc818f1009 0x21f443d8851110d 0xec09985128acf))) (q (q (w 0x15e625688508ad3 0x6b441e8d9310fd 0x257c04a8a40835b 0x163e01d888711d6) (w 0x37622eec38d0aa5 0x24722f9c33d071a 0x6744a146059dc6 0x2e945138afe8ce3)) (q (w 0x250c6c2887f071a 0x21f2339c945125a 0x19c444346af833a 0x28745228ddc8dcf) (w 0x2b0c61587330e6a 0x20e4640834b1c7e 0x13d4278838d1256 0x2494490891b09e6)))) (q (q (q (w 0x1cde01d852d123a 0x320441c81a110b5 0x247449084f509e2 0x1d0601d87788e73) (w 0xec2038d8d1195 0x1eae0ca88288ef3 0xec09483951195 0xec3ac47b1880e)) (q (w 0x1ef60d788448eb3 0x2cea3e3c38d0979 0x2f343f847cd8076 0x24dc3e3847f0f9f) (w 0x1f3c57f47d18076 0xe340ce888908fe 0x15ac3e686e70076 0xec71e8d648f9f))) (q (q (w 0x25442bc8a788fbf 0x1de611e87788fcb 0x360470282c51c35 0x221c4338095031e) (w 0xec1c68d8d0ef2 0x368c07889868ef3 0x28f45d847e98076 0x17b45d385108fe3)) (q (w 0x26dc203823d1bee 0x201601d8a85143a 0x4cc439c38d0fbd 0x1dd63ba8ce09137) (w 0x2b5a451c1330fbd 0x17e43cb48ab8076 0x1abc49647978d96 0x1cd44db87f09197)))))) (q (q (q (q (q (w 0x260c70247f18e66 0x285c4d948d18e66 0x1a5a46ac03b0902 0x283c09a86690f2e) (w 0x159c3ef855f148a 0x22043208b6313b2 0x3b6a09ac03b110e 0xe3474a47978b06)) (q (w 0x1ade01d86b69303 0x1de63bc861f0a01 0x4a61ca81290fbd 0x33423f8c03b0fe1) (w 0x167468049878f06 0xf4c5f8499783ce 0x185c0ea89330e8a 0xefc23e85ff0cd6))) (q (q (w 0x303c60886970d2a 0x276439e8a450ec6 0x177c296869916c6 0x246c450892f1216) (w 0x24ec49b803b071a 0x226e44d887a8e8b 0x22224cec3591a4d 0xec3fa49c99992)) (q (w 0x1cde39c87368feb 0x185c39b852d0ef1 0x1f1a39bc03b0ad6 0x2d0c39a8a450c22) (w 0x20ec42e834b0342 0x14b430b87371276 0x255239bc4f509e6 0xe344a886b70c22)))) (q (q (q (w 0x248453c8617095a 0x14b439b8d2d1262 0x1ce60c787aa8e6f 0x1de6154861b0a01) (w 0x1eae1c68d8d0fbd 0x21741a581a107fd 0x14b43d5893b1076 0xffe01d84f309ea)) (q (w 0x3aac4a8860f12a9 0x2104256834b10a2 0x248453c895d129a 0x1cdc1ff8d2d1262) (w 0xec27a84f30a5a 0x18443f6898087ff 0x1cde01d86170a5a 0x223443f838d0269))) (q (q (w 0x18443e78672826b 0xffc30b852d0e6e 0x21cc09981348ce7 0x1a340ce8b60826b) (w 0x282239bc949111a 0x247441c8981035e 0x38944a247ab8076 0x2de45c288468f8f)) (q (w 0x291434b87c70f9f 0x24b23efc03b16c6 0xcec5e947d18fa2 0x226e44d891a90e7) (w 0x4d449686af1675 0x2d8209ac03b1136 0x226e43d86050d1a 0x273601d852d123a))))) (q (q (q (q (w 0x1cda451c8a310fd 0xe3445147378076 0x2d8c34688889147 0x228c5548ee519da) (w 0x273401d87370c1e 0x183c3a2468d8a5a 0xffc29681350d1a 0x1ad445d41358ce6)) (q (w 0x19743c585010caa 0x6bc5f685710c2a 0x24943d5868d871a 0x1cde01d891d1072) (w 0xb142888a211bed 0x19743298655095a 0x101c40287eb0d2a 0x1d1601d8943071a))) (q (q (w 0x211432e8be910a1 0xe3401d8b790abe 0x1854280858d0e8a 0x1d1601d858d0e6e) (w 0x13ec296838d0fbd 0x19cc2c687370e8a 0x14b41ff813509f6 0x24d434687d08e8b)) (q (w 0x1cdc3a2883b125a 0x4d427d83ff0a5a 0x19ce01d86730b1a 0xec48e889b1235) (w 0x183c3bc89448d1b 0x4cc0ca87f1185e 0x24b443f883d071a 0x1cde01d84fb0a5a)))) (q (q (q (w 0x99c3d9847f0fe9 0x31e434b88a10436 0xe345548c2f1856 0x1e2c39e85df085a) (w 0x14b42b88783148a 0x1a3439b8e8f0076 0x14b409a84fb0ce6 0x4d626b83ff0aaa)) (q (w 0xffe48d847f126d 0x1dca339c03b0f9d 0x15c44a1468d880e 0xec4ec8851141e) (w 0x1d163de89428e6f 0x3b8442f818f10fd 0x21ec23f88888ef3 0x1ef666e88388f57))) (q (q (w 0x29823e7c7e51241 0xba45c447d18076 0x21444af47df96a6 0x322c18c8d7d03ea) (w 0xdfc162852d18e6 0x295c3918513023e 0xe142968b630d32 0x15e45d547e58076)) (q (w 0x23d448086110b1a 0x1ce41d845798a5a 0x1a6439e856718e6 0x12b40fd87df0fca) (w 0x18442c68bab0c2a 0x135c27a855b0af2 0x155c1e381350a5a 0x160c34645798076)))))))) (q (q (q (q (q (q (q (w 0x12b45428bab0fcb 0xe7413a86b70fd6 0x23d448088571206 0xec6398bb684eb) (w 0x322c7318e528fe3 0x1fc63f8803b15f2 0xd2c5a18bb10e69 0x21a442388891c6a)) (q (w 0x1822402c03b12de 0x1a5c08f89c9012a 0x1cd45228bb11d2a 0xec40282a90766) (w 0x95c58f8d568c13 0xdfc0a680630396 0xba4304838502be 0x187c0fd855b0fe2))) (q (q (w 0xf1c296813504ea 0x213213ac5570af2 0x15e639c882b0342 0x2144433427584ea) (w 0x295c289812710b6 0x182601d856716c6 0x182214ac2950fbd 0x9d42c68bab095a)) (q (w 0x1fb474a42758a5a 0x13d413a46098076 0x19745cd42758aae 0x2d8c758885115e6) (w 0x13ac13a4739880e 0x15ec2ab42758aae 0x1a6419e8b748af7 0x204473c8182900b)))) (q (q (q (w 0x29844ee86e1053a 0x23d443b81270d32 0x226e01d8857073a 0x113c44d84f506b9) (w 0x4d42ab855b088e 0xd762ab84eb0af6 0x2bb4271814d0e05 0x1f7c5c485f10cae)) (q (w 0x183c27a87f105d2 0x156c1ae861b03f6 0x155c13a861709d6 0x13d42bc414d878e) (w 0x5362ab814d04eb 0x13ac14a880511c1 0x4d447b86110b1a 0x155c0a6885d1276))) (q (q (w 0x13d441d42958076 0x21742ab82950342 0xec5b14295829a 0x156e0c7887c86bb) (w 0x14b414a87ed0979 0xec0a6885d073a 0x7ec2ad8e28852b 0xa5430789370c36)) (q (w 0xf1c0a6885d073a 0x194a0a6c03b0aae 0x1ce20fdc4ad0fca 0x49c62042958076) (w 0x212c436888d11e2 0x28646d043c78076 0x222471a87fe897b 0x22aa2adc03b12ce))))) (q (q (q (q (w 0xec5dc457b812a 0x155c279814c8e73 0x1f966018bca829b 0x1c123dec7bd1239) (w 0x20409b47058076 0x11842888ce10096 0x15cc3c08a53143a 0x201c01d84070902)) (q (w 0x206443887910de 0x3d43358e1319c1 0x2cdc15682b114ae 0x1b7c5cf8b63135a) (w 0x250c43f881911c6 0x24f448688a5123a 0x4de01d87cd1292 0x23540c187751041))) (q (q (w 0xec74b47758076 0x1fc64f78a2e8fdb 0x3d40988c791c31 0x1fb452287330182) (w 0x2d8c4d4885115ba 0x21fc4718095173e 0x229448e89431292 0x2cec01d893d121a)) (q (w 0x95a3ffc03b0a02 0x2cb212bc06d00ea 0x41441748058076 0x4f40e5485d841a) (w 0x226e0af8c4500c6 0x228e47c819d10ed 0x267c59b842d1b71 0x1e0467086cb0182)))) (q (q (q (w 0x2d8c4d4885114ae 0x22344408875067a 0xec747819d110e 0x22ee42889428d97) (w 0x2402338c8510ce1 0x34b246ac8f510a2 0x2736296814d0f9e 0x27ee2c687df0ffd)) (q (w 0x27ec30286710acd 0x12b430a88d5139a 0x2c9c09a852d1756 0x3622338c6110b1a) (w 0x2aa24e6c52d1146 0x13cc4e649fb833a 0x24724e6c671026a 0x2bda502c03b1676))) (q (q (w 0x196c50a871b058a 0x238c45d84ad145a 0x282601d858d1282 0x13cc2968a050f9a) (w 0x285e30a86110ce2 0x181450484fb1d1d 0x13cc30a852d142e 0x2e32504c6110ce2)) (q (w 0x285e1748b3309c6 0x163433889cd1412 0x9a467446718c22 0x1fe434a82db0b86) (w 0x340432e82f50cf6 0xc7416280bb0caa 0x29143ec8a1513e6 0x26a4516833d03ea)))))) (q (q (q (q (q (w 0x23243ef88e116c6 0x1904296893b0c2a 0x23dc450892f164e 0x385a134c03b1266) (w 0x2b740c180f301ea 0x21f435780951d4a 0x5540fa89d90d66 0x170e01d88a11216)) (q (w 0x23242e18a1711c1 0x9a4279892d0c2a 0x19c448d88f71266 0x53409a86110b1a) (w 0x1a445a88cb484d3 0x2a0457587eb0d1a 0x14441cd8777143a 0xec2fb84070d6e))) (q (q (w 0x11fc5e687ae8ce3 0x1e5c34646918076 0x12b469688f90d22 0x240448189070ce2) (w 0x169429688fd11ea 0x2554338895c8d23 0x1674696467192a2 0x27364908d2c8f2f)) (q (w 0x14b44e686711a59 0x1e5c5d584ad0b4a 0x1ca444d46718aa2 0x73a3cbc85d16a6) (w 0x6c409b4a09827a 0x1ffe30287fe826f 0x28864a182951289 0x1ffc51086cb1675)))) (q (q (q (w 0x187c320852d0d97 0x16740a682690ce2 0x2b1c55947ff8076 0x1642808afd0362) (w 0x34cc6d68231046e 0x5a42a38c1715da 0xe140b3839f0742 0x217444d85b30b6a)) (q (w 0x1a44338861f0ffe 0xec09a814d04d2 0x151e23f89668463 0x1e5c01d86410d95) (w 0x8c45938555079a 0x14b434886710c3e 0x8c6134814d026a 0x1ee466883ab1609))) (q (q (w 0x11fc3d78a85141e 0x1a3454c8afe8757 0x202338c943128a 0x72c1be46918eea) (w 0x1f94365c9ef027a 0xeac34e47759806 0x140434682a908fe 0x23d4480890311f2)) (q (w 0x2fcc4ed43ab8076 0x249c46f8839035e 0x275a3cbc03b123a 0x251438d868d0f4e) (w 0x276c42247e59286 0x2a1469188eb12ce 0x15c43c587810e7a 0x137c11b81890fca))))) (q (q (q (q (w 0x160c0e781410702 0x4f464847ff8076 0x50450447ff8ffe 0x118c203854693b7) (w 0x1e5a2a3c03b08ca 0x14b444d85010ffe 0x113c27d8c3b09e6 0x1ffe01d859d1852)) (q (w 0x6c456386910fc9 0x14b408f81630152 0x1a34444416382aa 0x1b845428e27110e) (w 0x1f942b8878b0f02 0x1e5c0b184df0312 0x13a407580290a02 0x2c1f1885d1792))) (q (q (w 0x30a4587844f0ffe 0xeac2ce8c3b09f6 0x8c4279861f0b06 0x14b409a8269029a) (w 0x276c1bf41638076 0x250c3a285708d23 0x3a3c2b847458076 0x1d1420385e70f8e)) (q (w 0x1ddc50e8aeb0f02 0xdfc01d811f0a26 0x217428084fb0f2e 0x58c25686510d22) (w 0x13cc30f85830756 0x4d4134814d0462 0x36820b1c03b0a5a 0x3a543f9873d0c0a)))) (q (q (q (w 0xca2348c927118e 0x1d161748d6d040e 0xec32b865d17d9 0x1ec1e885468fcb) (w 0xdd4083806909d2 0xe143f282ed13de 0xec2b8878114a6 0x101c6d0896685db)) (q (w 0x1cf417684ad191e 0xe1474785710f16 0x13ec3cb86710076 0x5ac0b3838507b6) (w 0xe7c69987450a02 0x160c1d581630742 0x4d4134814d09e6 0xec30f82310a5a))) (q (q (w 0x2b1c503808085db 0x36bc0758afd0362 0x19445e484e9161e 0xf8c3488a2f0ce2) (w 0x5a428082ed0012 0xe140b3816b0742 0x160c2ce83ab02c6 0x9a40aa81350a5a)) (q (w 0x187c0a6823109e6 0x13ec76f40818076 0x23e428085f71626 0xec47a89011206) (w 0x50409e889e82c7 0x5ae25e8afe82d3 0x2f7a176c1410d95 0xbb43f843ab8552))))))) (q (q (q (q (q (q (w 0xaa404a8c2487b7 0x251438d887f107a 0x389a25ec03b11c6 0x23b4444884701e2) (w 0x19cc25e46718076 0xbb400784df0312 0x14043cb866f07b6 0xbb601d84fb1136)) (q (w 0x21fc41e81950979 0x12f63cb867307b7 0x14b4176885d0a02 0xec27d844f09e6) (w 0x1b846d0867085db 0x3a3c2b8878b0e7a 0x1a4427d850107b6 0xbb41c28a170076))) (q (q (w 0x204593855502c6 0x14b411884f30c3e 0x206134814d026a 0x24b20b1c9311a59) (w 0xbb60b18231970a 0x20448d89370a5a 0x2352040c269029a 0xe6443843db8a5a)) (q (w 0x30446e68c7f0736 0x16ec19e83e70a26 0x291439987b90fb2 0x23ac4b38c8114ae) (w 0x22c44a7896b12be 0x1f3c5b189a90a82 0x2d144e6856710a2 0xf6c2968775002e)))) (q (q (q (w 0x16345938bab095a 0x4d40a682690102 0x31a44b344df8076 0x1a5c34a88b112d6) (w 0x291442883e70426 0x18242a08c811016 0xe8468087cf16c6 0x12b42968385073e)) (q (w 0xec2c68b271756 0x249c66a892287cf 0x259a2a0c92b1ce2 0x1504428858f0552) (w 0x1f7c28089a90f72 0xf6c1f3852d09be 0x16345938bab095a 0x53409a82690102))) (q (q (w 0x2745cb43e78076 0x1cda09bc1370366 0x4dc3de88bb1d1e 0x22ea09bc58d168a) (w 0xe142b3860913f6 0xf6c29681370eea 0x5341348bab095a 0x15542278447026a)) (q (w 0x2042c68b2707ce 0x20613480810c46 0x20448d82ed126d 0x206134814d0a5a) (w 0x20209bc24f0395 0x181459d42ed89e6 0x15c21edc03b123a 0xa5450789451d1a))))) (q (q (q (q (w 0x250a14ac03b13b2 0xf6c27d82950ce6 0x14b4134808105da 0x14b417682308103) (w 0x20413489371236 0x532118c61b0103 0x4d447e82699a5a 0x23e44518aa8852b)) (q (w 0x334214ac135052a 0x183c04042ed833a 0xf9e19e87ac87b7 0x25742dd81f5145a) (w 0x25544a688e7119e 0x8c4040861704d2 0x34b226fc03b07b6 0x53426f82e9132e))) (q (q (w 0x17c468044df852a 0x15061bf8383073e 0xdf425685f11755 0x150408f81670a26) (w 0x1c32289c03b0a5a 0x365c4a089611dca 0xec280831915ee 0xcf45c2896e8aab)) (q (w 0x28542aa871b1ce6 0xec29682c5145a 0x238c17688748aab 0x144a176c8df11da) (w 0xbb45b18a570aaa 0x14b426b89d9141e 0x185c14a814d0076 0x8c426f83db0102)))) (q (q (q (w 0x17c40b3815e85db 0x53426b87df0a82 0xf6e17480810c2e 0x8c614a823105da) (w 0x8c2176c1991365 0x7d447644d789e6 0x13ec25e44df92c2 0x183c01d85010a5a)) (q (w 0x20426b861b0462 0x23b42bd8888897b 0x59c57644d792c2 0x53450b85f102be) (w 0xa540408231097a 0x8c449882688463 0x24dc3578e3684d3 0x14b430d860f1192))) (q (q (w 0x8c449680811236 0x24ec470833d04d2 0x2322134c4f30462 0x24b4499861b0b86) (w 0x2040a682690c2e 0x8c447081351236 0x7ac37c8dbc84d3 0x17fc60b86e30e12)) (q (w 0xccc1a383430f16 0xaa471b8cd11626 0xa543078936852b 0xf6c4ce883b0b52) (w 0x228449785df0a5a 0x232448d892d05d2 0x9a40a681630c36 0x8c4040813511ee)))))) (q (q (q (q (q (w 0x4d601d8a2c8103 0x53601d87211c4d 0x201a0b1c03b173d 0x25120d2c84d034a) (w 0x8c601d89491cc6 0x21d2134cb671291 0x1e0214ac8e3033a 0xec3fd43db86e6)) (q (w 0x144e66f8886897b 0x251440c8b3f10fd 0x1506496885f1286 0x1556622806302bd) (w 0x6922bdc9851b41 0x330449541a58ac2 0x16a601d87848b1f 0x170e1988cbf1a21))) (q (q (w 0xcc419982c51545 0x60228ec20b0a3a 0xec0c241818076 0x15d601d8574830b) (w 0x60a2b8c03b0ae1 0xec0c341838076 0x145601d8514830f 0x15ca288c03b0a21)) (q (w 0xec2b745738076 0x145e01d85168adf 0x118a230c03b08c1 0xec22f44638076) (w 0x119601d846488bf 0x29ea304c03b140d 0xec4c846738076 0x1abe01d8a628d23)))) (q (q (q (w 0x2ce2365c03b1495 0xec5a446e38076 0x1c7601d871c8e43 0x1a6239bc03b166d) (w 0xec4ec46998076 0x1e1601d87fc8e8b 0x2d5a3cbc03b16e1 0xec5bd47ad8076)) (q (w 0x140601d85008f7b 0x32723e7c03b1361 0xec3e047df8076 0x1f9601d89c08f83) (w 0xd323f8c03b1861 0xec675434d8076 0x1ff601d8b868ff7 0x32e23ffc03b1881))) (q (q (w 0xec38348718076 0x1fe601d87f88e0f 0x1e1a44dc03b1ac5 0xec6ce47878076) (w 0x231e01d8dd69177 0x2c22464c03b15e9 0xec70148cf8076 0x264601d8bb091ab)) (q (w 0x27a20f9c03b03e5 0xec52049978076 0x17be01d85ee9353 0x36a24d8c03b18c5) (w 0xec4d649c18076 0x273601d8e40935b 0x38a24ecc03b1cc5 0xec73449e98076))))) (q (q (q (q (w 0x27fe01d89fe93f7 0x3aaa503c03b1d91 0xec7514a098076 0x288601d8eb0942f) (w 0x2712513c03b17cd 0xec5b249c58076 0x31e01d80c6945b 0x2fb2519c03b1519)) (q (w 0xec2674a398076 0x28f601d8c1c899f 0x1efa386c03b0e19 0xec71d47bf8076) (w 0xee01d8e269483 0x2df22e7cc650b9d 0x101c39747418e82 0x292e0f58de68e5f))) (q (q (w 0x21aa52ec0850309 0x269c2b94a619bb6 0x299e036816e94c7 0x29ae4f389851855) (w 0x368453ac61f0a01 0xb7e16f8d4e94f3 0x1ee42b9843b0c65 0x118a53dc4850f02)) (q (w 0x14c42b94a85812a 0x28c14d4a8788ee 0x2bfa051c24f0292 0xe744354a8b8a5a) (w 0xfee1fd85d8951b 0x60a2ecc2b51049 0x5146a54a8f824a 0x2a5650785749527)))) (q (q (q (w 0x1c7a4efc9df0309 0x125a54cc4c90182 0x2e40288021042e 0x6140c1828f051a) (w 0x125e17e86e10e12 0x1aa2550c4c11699 0xa3405c802100a2 0x268401d8183051e)) (q (w 0x15ca551c0951306 0x22fc2354a5594aa 0x88468a48bf8016 0xed424b83b2955b) (w 0x2dc0c044978e7a 0x391205bc0ed0216 0x222a55cc73d0e12 0x2c3c0b74ac3833a))) (q (q (w 0x2b4e58780b0959f 0x61c56bc6e10d31 0x2b7e2248c20830f 0x2564445818f14c1) (w 0x1cca530cac3128e 0x2b9e1d78ac386e6 0x29141ae4af5853a 0x5bc08b80b095ef)) (q (w 0x6644454b0380ee 0x222a530ca61104a 0x29865308849032a 0x1e5a584c77d0a89) (w 0xe746d04b13847a 0x14d415486ca9633 0x1b2e13286aa8a6b 0x1c0a58dc5330a21))))))))) (q (q (q (q (q (q (q (q (w 0x32c1c148019002 0x33c65e4b2185ce 0xe145454b23828e 0x82417381c89517) (w 0x170a596c32f0656 0x1d6c2304b37849e 0x2ce62c2896a8eb7 0x60a59dc28f0a01)) (q (w 0x240a3b2c7650dc2 0x1d942304b3f85a2 0x2d261b98c068ecb 0x36ac47f89a911b5) (w 0x289651283709697 0x28ca54fc373153d 0x1f2c09a4b518356 0x2d86296857296af))) (q (q (w 0x1e123f4c1950fd1 0x14e40944b639502 0x264629c89908253 0xe841d8818f10b5) (w 0x27541ae4b65870a 0x2d9e09387fe93ab 0x1e125b8c41d0a55 0x320427f46b18d62)) (q (w 0x3f450644ff99e6 0x14cc2b8403f807e 0x2dce4c28180941b 0x128603b84a10161) (w 0xb0e0ef81e30585 0x2daa5bacaeb0f09 0xbc25b5c5f706e6 0x2ec3524b7981aa)))) (q (q (q (w 0xc6418e839916f7 0xabc39e87230762 0x2e165a486990566 0x15d2352c2f90d49) (w 0x87c5df4b8788fe 0x13fe0da84fe9713 0x1ac25c6c7630e89 0x3d409046b1880e)) (q (w 0xdf25c9c183030a 0x1a6245bc37f116e 0x3a0445b4b979ba6 0xb940f1860f198a) (w 0x2e6e203851685cb 0x2a9a5cfcaf70d2d 0xdc4026801b0476 0x1d1435987ad0306))) (q (q (w 0x1d2a5d2c35d1446 0xbc223cc47d08f2 0x1fd25d3c4c1097e 0xc045534bb18a86) (w 0x42c10e801904ca 0x61408683b5016e 0x2de1c68b9e8033 0x1492086c65f0ff1)) (q (w 0x22ba10ec52119b6 0xc2c1954301831e 0x8044aa8d351cea 0xccc5618b42954f) (w 0xddc444818f0656 0x2e7e55383a110d2 0xcac16283090ac9 0x1f2c39e83b10666))))) (q (q (q (q (w 0x2ed61c281350d32 0x2ede434818f1111 0x2e7c576861b176a 0x82c553826f0742) (w 0x2e7e5ab8564954f 0x2ed6553820912f1 0x14e43f28c510979 0x24dc30d886912ce)) (q (w 0x3443bf81490282 0x2ed408f896103d6 0x57c105896d0412 0x5043bf4bb9954e) (w 0x2a9c64a4bbf827a 0xae42b086ae978b 0x9244348321053a 0xcac1248bb88643))) (q (q (w 0x2f143bf805d0642 0x2ed45df8889154e 0x18c1be43218412 0x25bc69b8a9680c7) (w 0xc341a98ec31952 0xcac434833306a2 0x1dfc0a389370a72 0xc8469a8e7500c6)) (q (w 0x21a4553820112aa 0x18e1048bb5177e 0x264411430d865e 0xec414e81990536) (w 0xccc1b98733075e 0x18c4448321870a 0x32aa2b0c30d049e 0x188430f89790292)))) (q (q (q (w 0x18c0078009105e 0x186c5cf45618ac2 0x18c4178a978c3e 0x3b544444aa7858a) (w 0xe1404e83811046 0x2d2414e83b10536 0x1d143598621124e 0x22225cfc6990e7a)) (q (w 0xccc5cf8bb5832a 0x39d41248359108e 0xb741868aa706ae 0x18c2b082e70efe) (w 0xd441aa8e74861b 0x18c18683308ac3 0x6600c83b080c7 0x19cc03d8b370535))) (q (q (w 0xc940758889032a 0x211c11580630646 0x329a186c5611cea 0x170c6534aa7849e) (w 0xc8c192830d154e 0x2dcc1d8430d80c6 0xe1408f8195154f 0x3ac1be83831112)) (q (w 0x92403183230666 0x2cde1ac8847061a 0x2c7c07e83210efd 0xdf45908b371112) (w 0xc94191830d0492 0xc86194830d80c6 0x21a4444818f0f59 0xc841048bbf064b)))))) (q (q (q (q (q (w 0x18c0758383023e 0xba41628a968643 0x300c1924a978642 0x26b2192c381023e) (w 0x249c41188890332 0x1dfa050c0a10132 0x93c7594b1f9aae 0x2cde54b8063061a)) (q (w 0x93c59b8209163d 0x1dfa54bca97061a 0x18c58fc103020a 0x2e7e5ab8648966f) (w 0x258430d89670b0a 0x197419482c512da 0xa6a5dcc30d182e 0x2ee4343822f0142))) (q (q (w 0x93c03180eb0c3e 0x2861868a97166e 0xa6c0c7807b0ce5 0x34d46a5827310d2) (w 0x3ac4aa83770142 0x222459b824f00c6 0xc92050c30d0652 0x18c07580a1049e)) (q (w 0x93c19040a1966e 0x2840318327166e 0x2865ba85ec80c7 0x21b2186c33d120d) (w 0x4cc4814321831e 0x1ca42924325926e 0x2a5e5bf86988e53 0x244a3cbc2d10f2d)))) (q (q (q (w 0x2cde1dc83bd0bce 0x1a4c336c4cd0cd9 0xdcc3f5838d016e 0xe246f5818296ff) (w 0x1b8407a83350672 0x1a643398b490fa2 0xdbc1c386a29773 0x38825dfc17d0726)) (q (w 0x2efc3d6871d1baa 0x172e34c86b50b96 0xe2419c808b0122 0x1ccc1d983b51772) (w 0x1d6c3194bb986e6 0x2efe21f8bee8eb7 0x3c0a38a9d1979 0x1d4e0658752953b))) (q (q (w 0x267a5e2c0f11481 0x4f40b64bcb878a 0x269e4d38180979b 0x14aa5e9c09508c9) (w 0x1e1a55ec527157a 0x4d25ebc32b058a 0x2b6c43f4b299652 0x19cc4e4887b15b7)) (q (w 0x67451e4be78362 0x26444f87571452 0x1ec07584f317ce 0x18c30d85b9005e) (w 0x35ac114832f0baa 0x13962728df08453 0xc8c17386210451 0x35aa114c2e905ba))))) (q (q (q (q (w 0x2f9e16e82e907f6 0x8a430f86150646 0x2fa623f88ce8453 0x21fa2adc55b126d) (w 0x2fb6747883d032a 0x377a538ca711281 0x2c1250cc3b31432 0x2ebc27e4b058552)) (q (w 0x22244e48630975f 0x2b7e21f8ade97df 0x7525f8c1051d8d 0x7bc61483d317b2) (w 0x16b443d84cb0cce 0x184c324864d0b56 0x1f244df860f14de 0x1854280835d0f0a))) (q (q (w 0x1754442880b04b6 0xb146b585cf0b72 0x21bc1918a7d05ba 0xba4445888110f2) (w 0x9c563867283df 0x1de428080eb037a 0x13cc0f783a10202 0x184c2ea880b00e6)) (q (w 0x185461486390c6e 0xba46b58bf114fa 0x9fa013c2dd0646 0x1cc31c80270c0e) (w 0x1754405824b1852 0xc8c53e82e91ad6 0x24d2013cbf105ba 0x219a039c9391576)))) (q (q (q (w 0x1cc093886b1576 0x2194093893280e7 0xd743d687c900e6 0x30a461b899a80e7) (w 0x9cc405822f0d0e 0x5244bc82290146 0x2fc400482dd05d2 0x1502051c32314fa)) (q (w 0xe143e841ef947a 0x2fc4127829b053a 0x1cc43d4541864e 0xaec343865d03de) (w 0x15046018be7045e 0x3ac162861f0536 0x93c0318323064e 0x9c17480a317e2))) (q (q (w 0x13cc30d8bed0452 0x2f9a039c1010a02 0x8a430f829b045e 0xc8c16e82e91ad6) (w 0x2fc41278027064e 0x7be08085788147 0x32040b980711851 0x14142bc42298282)) (q (w 0x62453e85d70452 0x174411481ee8a83 0xba46b5854117ce 0x9c53e8bf105ba) (w 0x2fb20f7c3230312 0x24da0f7c1ef0202 0x8a644489670fda 0x21fc4a187ed1259))))))) (q (q (q (q (q (q (w 0x21fa114c22917be 0x8a404a888917be 0x15063e68ece8453 0x28122e7c24b04fd) (w 0x1cc075852d0a82 0x136c074454183de 0xb9c0ba8173022a 0x174c311411585ba)) (q (w 0x35ac01380730502 0x136e17482dd0646 0x174643d8e1f0c11 0x39c436e8a8118c1) (w 0x181e43d89270302 0x173c0de827d15f9 0x2a0c3038229053a 0x47c02e814900ae))) (q (q (w 0x16e407581010702 0x452114cd6b0496 0x202c114814100de 0xb74174854109b6) (w 0xc8c53e802717e2 0x2222037c1ef00e6 0x2b1c2e887ad15b6 0x8bc11a80ab15fa)) (q (w 0x17d41fb861717ce 0x17403280571842 0x94c6028381023e 0xba46b585b900de) (w 0xc8c5f880eb05ba 0x1be0f7802700e6 0x249a08acaf90765 0x13cc03742298552)))) (q (q (q (w 0x38544e8855680df 0x113461086230ba6 0x1a1c61484f30882 0x30a21fbca7d186e) (w 0x3082220ca7d1336 0xeac43f444d8836 0x24da1d5c88910f6 0x136e4a288690e56)) (q (w 0x246a2a0c57b0075 0x150442d891d0e56 0x14d443e44db89b6 0x136c444887f109a) (w 0x11041c280eb0ef2 0xa04037837507ee 0xc8c5f8802700e6 0x33941d544db85d2))) (q (q (w 0x2b7449343ab90fe 0x12aa1d5c3ab13d2 0x1b4058862315be 0x8bc1d581890362) (w 0x175c2dc85d3046a 0x110426d8d4b1ad6 0xe1453e80eb05ba 0x1bc1ba837707ee)) (q (w 0x2fc401380730502 0x1be27982e90646 0x2f4a039cce510fd 0x28621bbc03b14b2) (w 0x222443f887d0552 0x6c40a08a668757 0x22121fbc1890ef2 0xcb449f4441812a))))) (q (q (q (q (w 0x8d411780a6865b 0x6c40a08d4b00da 0x136e2cf81890ef2 0x14d60c480a70361) (w 0x15060a481411505 0x13cc0d8809b09b5 0xc8c16e82e91ad6 0x7bc1ba806f17e2)) (q (w 0x22145378b9e83df 0x5246f944db9116 0x1ee45f745578012 0x2bf42bdc3730ce6) (w 0x2fc4075807b0136 0xc8c6b585b903de 0x1864174850105ba 0x173e01380a300de))) (q (q (w 0x13cc61484911371 0x208a2e8ca7d0202 0x15ec5f780831a16 0xdcc3dc85d115fa) (w 0x3ac5f3822f046a 0x35ac2dc81ef17e2 0xba428082dd0646 0x9c051806f0c32)) (q (w 0x9e037861d0b9e 0x1be1ab85d51ad5 0xc22051c2a91691 0xd5c037832f1ac2) (w 0x9c16e82e91016 0x7be56b89e680df 0x37a2117c0eb17ad 0x8d60db8883094a)))) (q (q (q (w 0x21a444480950ab5 0xd5c7254323924e 0x15ee1f68aac8ab7 0x173e1128a891af1) (w 0x17461f483eb0c5d 0x377a2eacd4f1c61 0xdbc2ebc5690c8a 0x1b645118a57148a)) (q (w 0x181e29989e70266 0xcba117c22f0f59 0x1a04680462f804e 0x9c413686378c7e) (w 0x7745c5865502be 0x9cc31b426d85d2 0x7745c5826d04f6 0x3402136c2e90caa))) (q (q (w 0x13cc5ce427186ae 0x183c1368d7b04e2 0x128c30a861105ca 0x24841748cc509aa) (w 0x1a0c32a426d8c26 0x2e2c1728cc51a02 0x184430a82e903ba 0xec419987e684e3)) (q (w 0x22dc1c283730e66 0x2ccc30a82710c1e 0x24740d782e9198a 0x20e2136c26d0c26) (w 0x9c46bd826d195a 0xba430a861305ca 0xe401b882e84db 0x9c60188e988073)))))) (q (q (q (q (q (w 0x128e590826f0ea5 0x6046b88c7f1235 0x3ac44e890910f6 0x173c69986ec8c6f) (w 0x8941748aed04de 0x2644426426f8616 0x1cd44c1818310fa 0x72a2e7c3b10e66)) (q (w 0x21fa31cc15f0ea6 0x2cca1d5c3ab1d1e 0x2c8406784a31b66 0x9bc62240cf801e) (w 0x9be174832b0662 0xbec2c885b518b5 0x2c067833104de 0x46441c40cf85d2))) (q (q (w 0x63c0c080a701da 0x1be4350887b158e 0x26843aa8dbd009a 0x9cc399885b1306) (w 0xebc12d83a104f2 0xaa41c28d33146a 0x2274493815f194e 0x177c30c85f11212)) (q (w 0x16343f78801002e 0x16442da85010926 0xccc0f5826d06c6 0xba4198832b044a) (w 0x2d1208cc26f023e 0xba419586550d06 0x216c692887a844b 0x52430e825b9236)))) (q (q (q (w 0x8940e48c5b0282 0x12b4198826f019e 0x46432a865d1666 0x393c12d422585d2) (w 0x894104862102d2 0x2ccc32a84ad0cba 0xba4198826f0232 0x393c1998d508233)) (q (w 0x2644399891b16ca 0x63c0c086d91306 0x47c1c2885b10f6 0x78c17483a11186) (w 0xeac2b18ae2844b 0x11d44e781510a82 0x17427385cf08e6 0x4140ec814900ca))) (q (q (w 0xccc32e83590af2 0x2ccc32a84d51a52 0x1874280858d1716 0x33c11286210c32) (w 0x7940ee838501d6 0xba41d088c3023e 0x345c108422583c6 0x77c1878e011962)) (q (w 0x9e65b98da084b7 0x9b411281410749 0xc3e08c82e904b6 0x18840ca82790a01) (w 0x1dfc3ab889f0e32 0x9b408f8101061e 0xe1408c80eb019e 0xd5c2678ae484f3))))) (q (q (q (q (w 0x2acc37f81eb182e 0x273c0a88afd035a 0x35e408084e708e6 0x2ccc32a84d50b46) (w 0x93c2c685010c46 0x72c02f806716ba 0x33c13c8aed046e 0x9b408c8225070a)) (q (w 0x37220a8c2e904b6 0x2bb411b86370de6 0x18240c0808f023e 0x1ccc0ca89831342) (w 0xccc1aa83af1072 0xaa41098207182e 0x249c6bd887b113e 0x169430f861d0a02))) (q (q (w 0xba4188825b02a2 0x8941c280eb019e 0x464082826d0232 0x1554082863882a3) (w 0xcba08cc11902a2 0x188c10683e31d4e 0x13946b04151820a 0xd5c0ee85d3040e)) (q (w 0x89630a8500835b 0x38c212dc62f0651 0xd5c12d426d8aae 0xaa47414279840a) (w 0xb9630a82e4861f 0x11b21aac00b1dd5 0x155431c43ab8016 0x11c652f847088db)))) (q (q (q (w 0x2c8a249c5390f61 0x70c60d44a3801e 0x139e2cb8b8889cb 0x2c0a2abc3bb1531) (w 0x156c0d645638366 0x31e33a80c6835b 0x22fa1e4c3c91795 0x19d4503455b8206)) (q (w 0xa9c4c681828b6b 0x25428045cf8106 0x17c60a489a28ba7 0x139a304c33d10e9) (w 0x47c6da4623853e 0x18ea288c5170a22 0x10fc211462f8c9e 0x251c5388b288847))) (q (q (w 0xcec54f46379282 0x20ec07888e08c73 0x53c02b81768c77 0x39f40b8405782a6) (w 0x20d41a58906829f 0x246c09988f48c8b 0x4cc5cd464f90f6 0x88e1118b908d03)) (q (w 0x60a02ec05d02a5 0x1cc3fa46ed95ae 0x250c3e386b08e57 0x1fd23d8c92d123a) (w 0x1de20cdc19b0902 0x31aa3f3c18902e6 0x1fb64a289491312 0x236a3f7c6091119)))))))) (q (q (q (q (q (q (w 0xcf44b7430d861a 0x3504446480191da 0x7d45cb480b910a 0x25ba45fc8431066) (w 0x230e4958949147a 0x24ec4bcc33d1855 0x26461998a9e931b 0x268e44482b5100d)) (q (w 0x3a3a4dcc0fb1865 0x369c43f49d1933e 0x237c3fd8838940b 0x222404a8926940f) (w 0x28d607d80d69433 0x246a02bc05702e1 0x22cc2734a578a66 0x296608f87ac89cf))) (q (q (w 0x1e7a2fec38d0bf9 0xf442d746eb8dd6 0x7d403d862d08e6 0x16be23a88ab13a6) (w 0x240a52fc04b0031 0x2bec3e84a8988fe 0x15d423d8dbe9533 0x99c3514aad8ae2)) (q (w 0xec410d869718f2 0x9742724adb8766 0xdbc1b6805115bf 0x27c400284e495c7) (w 0x20ac1a5888c800b 0x2b961998d2709cb 0x2c0e15c82bb1945 0x2712590c14519ed)))) (q (q (q (w 0xebc29f8c531b8e 0x19a4522873315fe 0x2dac1ae83730cd6 0x22044378879110e) (w 0x223430a861b1112 0x1044dc833306b6 0x12aa1adc77910fe 0x29c22583af87ea)) (q (w 0x18841ad8ccb015e 0x2c0c02083850c2a 0x1dc4e8435b8312 0x1eec3ab80df02da) (w 0x21fc441809d0132 0xeba255c1890ef2 0x29c22586150c42 0x1041ad84ab015e))) (q (q (w 0x62a1adc1891606 0x14b4426818b95ee 0x37946ed8889110e 0xd6c44186150c36) (w 0x22341a586e286b7 0x38c0b84235846a 0x1dd444582350aa2 0x6240058579027a)) (q (w 0x127c05740e39056 0x2c0c44182270532 0x1952113ce6f073e 0xa6c537809913de) (w 0x197411b868d0406 0xd745b586b115e6 0x21ec442887d110e 0x187c59088891392))))) (q (q (q (q (w 0x220c2c886150c42 0xa6665a85e8846b 0x8d21d7c6b110f9 0x39bc581861b044e) (w 0xe145f68579073e 0x220c5d742278312 0xd045048888846b 0x82405788750952)) (q (w 0xae04e81890056 0x2be4e483af10f5 0x185431082371642 0x8d4446802b0536) (w 0x6240718757013a 0x2214443882b1106 0x2232015c2271806 0xac5f640e39412))) (q (q (w 0x38c442402b8c3e 0x21d419d861f175e 0x2224415888305ba 0xac5818bed057a) (w 0x38c149837c81c7 0x15e430d82270056 0x38e57b8afe8057 0x89e01581df06b5)) (q (w 0x8d601584f50ef1 0x233c57f856d10fd 0x1fbc1d683a90a0a 0x285408e80eb0636) (w 0xd7409a803d148a 0xb8c18288750eae 0x3940c482c505ba 0x1ac4310887a823b)))) (q (q (q (w 0x8dc0a2887d110e 0x272408e837d06fe 0x300c30d88871112 0xac11a82271cde) (w 0x355413e402b8c2a 0x1d413f8c950c2a 0xac5818ca30492 0x39bc30d81891806)) (q (w 0x2f32015c235044e 0xe544fd411d81be 0x23343418658844f 0x31342c6879305d6) (w 0x226a11ac2eb0986 0x7ec2b3427d873a 0x1974579861d10f6 0x18444448a2106ba))) (q (q (w 0x21f42968d690c2e 0x2aaa0fdc8830d5a 0x14b44438a2109e6 0x185c44481fb1116) (w 0x14b413e41fb8c22 0x220c4468c81109a 0x197439c427d9116 0x3204426839d0a5a)) (q (w 0x13cc13e427f9106 0x220c356808084fb 0x16ba16ec61304fa 0x16ec1c087c1046e) (w 0x12f44468501023e 0x21d404084f30c42 0x2d4c1c284ad164a 0x221c2c68aff0ca6)))))) (q (q (q (q (q (w 0x1fac0fd88850a5a 0x26fc34c870906e6 0x4a443b827f0f0a 0x320442686ad10fa) (w 0x9f416e88831112 0x4a430c80808253 0x4a613e88830d5a 0x3aba0fdc40708c1)) (q (w 0x8f44d8427d9afe 0xb7621683c284ff 0x2092171ce5911c1 0x125a182c96d182a) (w 0x245457e88230332 0x2dba1adc8b512a6 0xaa431943958906 0x18742c481508753))) (q (q (w 0x54630b861f0c22 0x32ea1d7c3591b85 0xd2c414449f8016 0x10bc21c85e68957) (w 0x88410b85ac885f 0x10e62c582fa842f 0x265c399831313e9 0xe3411e83731192)) (q (w 0x24042c288fe8627 0x154666388ea897b 0x17322b3c23d13a5 0x1bec12345898f4a) (w 0x196628186ac8b5f 0x348c02883d50e3d 0x10bc1f484b1095e 0x21442c28ce108ca)))) (q (q (q (w 0x2bac3b0840703f6 0x10be3a287e30f0a 0x12c641181991111 0x18d238fc1330a2d) (w 0x20c24b473996c6 0xd2c5044793854e 0x1f3c3ca89408f77 0x1dca3cac3730fb2)) (q (w 0x23364a2894314e2 0x21924e8cb11065d 0xdc4e84a6f873a 0x2aac405403788e6) (w 0x25c4760896895ef 0xbc4e84b0392c6 0x2bec5a4402f806e 0x212c0ca888c806f))) (q (q (w 0x22240ce894493a3 0x2c863c986989623 0x2c8e47c88d51289 0x26166158985131d) (w 0x24ca594c00b1a05 0xa3a5b2c885139a 0xcbc38481eb1c66 0x12fc4dd86990f9a)) (q (w 0xa040828b1715f6 0x122c40e49bb8c26 0x31420983cf05c2 0x134423a802f1376) (w 0x1f3c30984f7020a 0xbc1998036805f 0xb82017c6130502 0x1f3c15484750e4e))))) (q (q (q (q (w 0x134406284f71692 0x27c309810507c2 0x11d454a42e1805e 0x10a44eb8ad10e76) (w 0x10a600483cd12aa 0xed41d8829d1cad 0x37dc50688f68917 0x39ec72a8175070a)) (q (w 0x26dc50785711506 0xb1424587330e76 0x2b4432a8b250886 0x3461489cf00f2) (w 0x18642c682590852 0x13dc34184bf01d2 0x41458b84d10232 0xd641a9835705c2))) (q (q (w 0x2c00484530666 0xa0430984f30c3a 0x18bc195402f805e 0x18740828b17065e) (w 0xc245c540798c26 0x187413c8d5104b6 0xa0401780790c26 0x30ac3d385ea805f)) (q (w 0x23e43e38333047a 0x104c392811900f2 0x186456889430802 0x2c5c309800b139e) (w 0x24fc614810509a2 0x114c3108501005e 0x2c8443f407989e6 0x24f448680791032)))) (q (q (q (w 0x1404279802f114a 0x13ec5f6402f8c42 0xbe279802f00f3 0x2c5a074c3511cb9) (w 0x9d43bc4259820a 0x1fd431580b684eb 0x155411942e188d2 0x8cc54f4351870a)) (q (w 0x110e5088b868853 0x189c086448b93ae 0x13461b987810ade 0x213c43086271b81) (w 0xbf4365462f8442 0x198a365c6930c66 0x17dc2ff85c705ee 0x36fc3da862f0d96))) (w 0x1ff433c82210b8a 0x197c42c884f10c2 0x1fac3ec87b90a76 0x171609a87cb06e6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,18943649122957368540276134029824450600),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,810742502202146832),(12,3568508561317665513105349144517811958295216138),(19,1121499123834839191),(21,842269347316768798),(23,136903090692231),(26,68915671629080378624761991),(27,1080959577744670752),(28,1094484123408851079),(29,10551893420373096783894),(31,6752269527285920596103),(35,8523422703179470684310),(43,544759510679549847462585991314),(44,6494024117452704669832),(46,981886983751221391),(49,1080966727188471920),(53,386605299826214757733571640212996262854666),(55,9187505472239016763564),(57,123159932805150),(60,16711942177),(64,133605495619790),(80,58830449360938),(81,62126165450784),(87,72544183235002222197948446),(91,7248511035),(98,1089990970483851399),(99,1035928528602734689),(100,954879131560116373),(103,133603213631635),(108,4169446089253156413457),(110,10183021592041931055122),(112,8117409665079062012051),(113,62129588371516),(116,55315034689386229911437448),(123,14462490561363849658374),(124,109412029908202684592807978),(134,66528171884636),(138,11806997156854105505824),(140,133603213631566),(141,767595368392434672892147269682),(142,56826413324833400894414988),(144,123615100178952994481725446),(148,123709890822174),(154,420),(155,842269349062525062),(165,11437526324480443850790),(166,195611453197918226425913270294),(167,66497783078335928956305556),(168,133056410607751),(175,1094478076094898346),(176,8966171583096624423118),(177,66524144861216),(180,7600900817820719300686),(181,4169446096400049102880),(191,8634062628074497925258),(192,1288047087694594070),(193,1288047087694594062),(194,1288047087694561294),(195,17044175241230),(197,62129588371485),(205,436899746691670033),(207,136904567079064),(210,10470162465),(211,98416425255046),(214,9187519005578155712681),(216,15033565217),(221,777497073694674804761036185626),(223,80273610948643),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,111234457600773039487164461),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,194621209362531),(247,409860003831472142),(249,2028404386284037918960722901221407),(253,12322906976431257542670),(254,10847144907794660253702),(255,10847144912192706764806),(257,788223404620783751),(263,8412701700842472407194),(264,1035923583082487942),(267,1612345298024603689),(268,7302553858654636807934968194465862),(270,8117553796211801292946),(273,100617193595030),(274,1974318),(275,517946396431851546),(276,1080977165501472815),(279,55617339480852335115362330),(280,74962256262121486197055520),(281,12483526717),(282,1094503366204514451),(288,13355924648406880313355),(289,10994520702001000833034),(290,10994736874783114616842),(291,10994736881380184383498),(298,1630365194696343594),(299,8633859946850014077069),(300,115462613950599),(301,1121499123901980838),(308,136354475212833),(310,544759813611985542716354347142),(311,1094477526070411414),(312,1094477526070321287),(314,1277985),(316,1121499123834757255),(318,981886983817388059),(319,481918149437284378),(330,123157516566561),(332,7342531893376476957884493351698472),(341,15369773080),(353,131953543487662),(358,1616854395814428746),(363,11289668611578937106450),(364,11289920813158069854226),(365,11289920815357093109778),(366,14795212040019890470978),(367,101167352160403),(368,508960090381312032),(369,8043618185727237677083),(370,133606837543093),(374,1288072926217846801),(375,8966135553747634798738),(376,1089971177462849682),(377,1089973376486105234),(381,133605830647955),(384,1441184320109928477),(386,111230104709620642553331791),(388,75264561576132708304052391),(390,1116994974383554617),(391,8855491099951259574315),(393,481917599413043247),(400,1116978477548183583),(401,594281949061138231188326309920),(402,8855419042361449373723),(406,15369764897),(411,123617129618052973334986786),(415,11289920815357093109783),(422,4464634540575601328160),(423,614054529363309102598229131288),(424,1094475325235093565),(426,1035930730914758803),(429,130875075059018910893596686),(430,416),(436,91276150149420264703877134),(441,413),(443,23879015370789649801011222),(456,1414162722278776874),(457,117570471175457090184601610),(458,1657386792527716369),(468,1657386792527724591),(469,1035948324644380819),(471,1121523313090437255),(481,14794739153262386675778),(483,86447346507247450219020379),(484,1646745),(491,1468216364308684806),(493,353),(495,120410819149978),(499,127248408177052279909048358),(505,927827290380279867),(507,8265132239754171080737),(508,9150639005139001606187),(509,131957033582760),(510,1711431637256331309),(511,8855419053355559501905),(513,57491443542417847953778846112267059206),(516,8634067138824709456076),(518,3959881760),(519,262466865186225991416331452422),(520,4549806655356813774617112663118893514687528970),(529,1053962173599563979),(530,68916557171886655438127242),(532,102265050824736),(535,19109822912281631034617071769791774734),(540,1094503917570711699),(544,1035883994690215951),(545,1445717609303105568),(550,8929287110393857392779),(557,8929282590301354418349),(559,1504246261309063238),(560,1504246261309063182),(561,1504246261309030414),(562,1504245711217672206),(563,34156102444244794721402912),(564,3959816224),(565,1035943376841785478),(566,8965964399369407094918),(567,133605831172274),(568,1053963273782313099),(572,123314603015258981840576578),(581,4169401053256681381920),(585,3948013102774603825181),(586,133605831172277),(587,8782530966338077492384473463119886),(590,522476934429868064),(591,1094501167113879699),(592,72845344589573134576918664),(593,8634062628076712550547),(594,1026944424327389329),(595,1085492868750647441),(597,702645112874147868),(600,131951059927073),(601,1522266157712302098),(602,4206317070399232958482),(605,4169432579004030115872),(606,8634112156672665083962),(615,9150666050926625734753),(616,4464630041924313292892),(618,133605831123122),(619,72544035498868367010684970),(621,8929278100439849910302),(623,8855473083357954695207),(626,136349642858526),(627,164715276911536210420766502787198669389858),(638,136904500322508),(639,1085492869622636697),(640,1425454),(643,824256598410469415),(648,856711332602670283501880361034),(649,1053962164874338334),(650,1558296054712582170),(651,1558295504352788506),(652,1121521666239381658),(653,8929066404873044705419),(654,571983612963129055019895357466),(660,986403777450582091),(666,8264934056631018258465),(670,123314123386407213708361757),(672,1008909131271200861),(675,827016490425324027076103684110),(676,1032514536947242088814227193882),(680,8634112154473641828406),(681,1116992767172804638),(682,1094478076094898315),(683,2028471242300489109506482273075206),(684,104580717400684026562592794),(685,1035941176275222675),(687,63778184716348),(688,8855270421928506237040),(689,544756488992145071750031548561),(690,916150591401302634678472015922),(691,91277847448039477437923375),(692,12765561280206010277919),(695,193520556802128),(696,193520556802080),(697,1585320401323032608),(698,193520556703776),(699,12987016787981905428497),(700,10470228001),(701,297137347494756763937762803746),(707,194620672491619),(708,15053083657681976754216),(710,15705358563),(711,1117025762320228430),(712,1859759),(723,1094495670428213395),(724,4464634536726974890016),(727,14905446625006609326090),(730,1090003066655023160),(737,6752310067930112245898),(738,386273866506342085344706895900),(740,13282160193960348811304),(741,1115127104275570395223909618900013957127421958),(742,13282196226605859799080),(743,2213820975621899239441),(744,1657386792527667271),(745,95662813470735),(746,828762948696621190),(747,63145347798261896322271409214503411743),(748,1089950282312196145),(749,133055537864839),(750,1116992767105695774),(759,6510018589),(760,986391134678147211),(761,544988885185650719),(766,486439341250707488),(768,14905473674646081077292),(770,123159127375905),(771,284755528844340787814806577166),(772,100063678767134),(773,131957302050988),(774,131957301944492),(785,277330306866150144393750110242),(795,73148646198862627717513254),(796,32989040082969),(797,8043600154838469697559),(802,1116994972370288697),(807,981897980947316763),(812,1026944424931451033),(822,13724918087124272259124),(823,1121529913046163637),(824,708174244735713846544371671072),(825,17594266599438),(832,104576031409769848825667615),(834,13355951674954057474095),(838,13355951674954057736271),(840,2066251526631850164238),(844,432),(845,14351864145614343323654),(846,4169446096401391386672),(847,14499438098204019736582),(848,14647012050793696149510),(849,14315123789751604543522),(850,2312442301262406305528384630046738),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,1026944424931451080),(855,3221487645),(856,486447589735653418),(857,3514655),(858,3547451),(859,34156102421726247030218812),(862,14499591230488700059682),(864,133602945179801),(866,3449113),(867,3514649),(868,3547417),(870,3318043),(872,3416349),(873,3514653),(874,3547421),(875,157787167096892),(879,1117015865104793657),(880,3547423),(881,8121114680),(882,14794739135668052885538),(883,128657893703713),(884,3187043),(885,2957639),(886,17594266632206),(887,3186983),(890,125359426347153),(891,3186987),(894,2271877479334687806636249575604240),(895,2213825487468602114080),(896,8966144560946687983763),(897,8486326530506415587462),(898,303),(899,24181431311148993462222862),(900,3547439),(902,544997683828817952),(904,3186995),(907,3350835),(908,684627416971264024),(909,123157516910649),(910,30790016974870),(911,12765556771658043711519),(912,10551803340134145040406),(913,3547447),(914,133055538421906),(916,9150688562879261024410),(917,8265123183072328810526),(918,129361814882669232803545114),(919,267427390608980068933149515790),(920,80273610948675),(923,8121122872),(924,62129386946608),(926,3547457),(927,14647165200672710262850),(928,481935193209561117),(929,3285329),(930,428),(931,3318099),(932,14942313105852063088706),(933,15052993570294320398402),(934,80273610948709),(937,103366643605651),(938,1360149213027319846),(939,80273610948638),(940,14831853600),(941,34156139261164601313984526),(944,3481935),(945,3514703),(946,24181431311140196295327758),(948,1035908187906162790),(949,8929070911221921120426),(951,1089951383434608754),(953,1630365194696540234),(954,8965964399368870273158),(956,15033663521),(959,1080944184179867760),(962,424),(963,32989308665882),(964,101711335620639),(966,1116972981198831736),(969,1072086299601811589398001868817),(970,74961887327251011014885408),(971,517946396431958042),(972,2089335797133173826439968242941962),(980,133605361270938),(981,1080977166776803358),(982,17594266632214),(984,72544183262030423676157994),(985,277331515939561726010775109666),(986,14942313113000029519938),(987,1053922586415644778),(989,66528037625881),(990,486438792501616669),(991,544997684231667760),(992,62129588469840),(993,1058466873409683661),(995,1080992568462647392),(996,3416435),(997,3449203),(998,6510313504),(999,6510215200),(1000,4026925088),(1001,2434178864865653283477311055216692),(1003,1657386792460812368),(1005,133053390143549),(1006,193520556703775),(1007,3959832618),(1009,3514715),(1010,517972787932479526),(1011,8265132240304329556001),(1012,270246216292581401),(1014,931005871798895180185370263648),(1015,136351656124446),(1016,63779392733266),(1018,53332488618016),(1019,986403780672577675),(1020,7785513052),(1021,53330005327897),(1022,66528239034471),(1023,10551785325185745502233),(1024,1117024661197946937),(1026,157786428899360),(1029,113648177664727395913367582),(1030,127007687368839),(1047,1094477526070509718),(1064,481935743771099215),(1065,127007485812883),(1070,1094501715594895495),(1080,827014676003959742973000204302),(1081,1441205211099488281),(1095,1247046469598402444110914919839952431605977935049799202810015844524104),(1096,824241204979908742),(1098,819735405792378934),(1100,837749804301860922),(1101,66528171753532),(1103,927821796849270862),(1105,123157785034785),(1107,936862535235256395),(1109,463901001343385614),(1111,1441184320109936669),(1113,2454431560583041301546289728946210),(1115,8633923006042299809964),(1117,10551803352778528759833),(1119,69519949927261940864114712),(1121,9150666047629634240544),(1123,62129588420650),(1124,481918149437308975),(1125,123159932780577),(1126,896341132625904374340834295882),(1127,62129588273200),(1128,97019654687312215718232095),(1129,116010826260627),(1130,62126366777376),(1132,136351186878542),(1209,15369437304),(1210,95667176218673),(1211,12322934001327489499206),(1212,1441218405171912736),(1213,196819561537571),(1214,125358554357963),(1215,1052317043181588912955169054823),(1216,114856808354500720858873915),(1217,3383583),(1218,3357573164581626568726),(1219,15348200029416728420384),(1220,9150621011627119288416),(1221,1414189110826254383),(1222,96723216136065094663987232),(1223,10551947470165694996502),(1224,12415631392),(1225,3449209),(1226,3088705),(1227,26391433527334),(1228,8264979067335235330075),(1229,990912328303599755),(1230,136901480038553),(1231,15302492313),(1232,3383599),(1233,131951059410974),(1234,1693419988130340967),(1235,1589788262728417302),(1236,463901001410535438),(1237,11031603344631304355874),(1238,355801964828868625),(1239,481935193277063182),(1240,32989308600346),(1241,10551893412126692425745),(1242,120960977428627),(1243,3383611),(1244,6789108968389117878408),(1246,594245071879327059109264850984),(1247,3481959),(1248,252227419736555537),(1249,569508639874179046496250413171),(1250,8121024568),(1251,1058466873409683663),(1252,131957099700254),(1253,133605428519114),(1254,409860004838113311),(1255,1026937277300465809),(1256,136349643374625),(1257,11142297321521979711530),(1258,63779392602162),(1259,1441214006924009504),(1260,544997681010171936),(1261,1022419930287661190),(1262,355801964828901393),(1263,14508844018487257410486286),(1264,1080949679992578107),(1265,101167352135703),(1266,108205613165563492789141574),(1267,10551947470165694996494),(1268,62126433886240),(1269,11142315338119512449038),(1270,8855364996965891448886),(1271,1094477525801844870),(1272,282280554095039643588122443794),(1273,1396182408629731366),(1274,175925820325936),(1275,136355885252793),(1276,13577348635934796931113),(1277,517946946456313882),(1278,172627285393434),(1279,14508844018487257410519054),(1280,10551974489564368805902),(1281,2629947),(1282,1008919572671488015),(1283,7600878297069910605872),(1284,66528037625912),(1285,11437499272096421175334),(1287,3514721),(1288,2892097),(1289,2170465435547780508135207559380998),(1290,3449143),(1291,1117025764601888824),(1292,1080977167783157775),(1293,707150362641645626),(1294,3383643),(1295,2892123),(1296,63779258589276),(1297,3416379),(1298,1292566082363932698),(1299,193520556310557),(1300,1008886590141939808),(1301,3579028681705518579744),(1302,6509821981),(1303,8633918497494601515146),(1304,3481903),(1305,30789479956497),(1306,7748434236364347834515),(1307,3383607),(1308,522470889263431712),(1309,2213861520664204410902),(1310,62128917176352),(1311,2547999),(1312,409860003831472150),(1313,1040432131183337622),(1314,3416445),(1315,14315123807345938333762),(1316,16309330098),(1317,891425033308082321392344514600),(1318,15369625702),(1319,29922832695026112912244742),(1320,2213825487468333629454),(1321,3383631),(1322,1508759207657734176),(1323,981897974974750798),(1324,85214298890262),(1325,100617260679225),(1326,10551893412126692392977),(1327,29233222134314315883359020191889915563454123655183),(1328,16241279009),(1329,1292586425543950368),(1330,128653330300989),(1331,66496823744058005491163275),(1332,13208413754460270542886),(1333,3357573164581626568718),(1334,1053905541636317214),(1335,126454307012669),(1336,8634112177563386011744),(1337,1396146123604959254),(1338,1892398),(1339,66196252509633430609363084),(1340,1441278881935360032),(1341,15200626076826045120544),(1342,16711983288),(1343,842274297670213779),(1344,3481969),(1345,123159933321309),(1346,12322785372643577421855),(1347,12986944727088460570656),(1348,8855274878243026100282),(1349,1711489367120158827),(1350,133051376877629),(1351,10551803340134145040398),(1352,1693419988063158328),(1353,68916852234211894783967389),(1355,30239925518358),(1356,1080959577744703520),(1357,1666430276538884178),(1358,8634062628076712738963),(1359,4026990624),(1360,1040451924338589843),(1361,8377647825138995449960361045000223),(1362,8412728728488221696160),(1363,2213861508018545573910),(1364,6510305312),(1365,136347294523422),(1366,123323420558933361697505312),(1367,11142315338119445266446),(1368,1117021357562339383),(1369,2213825487468602064910),(1370,1094498968963309715),(1371,1666398390298755122),(1372,130872972157180921396854798),(1373,13651113095330943262770),(1374,8265127745504016564378),(1375,136349642858551),(1376,2213875027614258954266),(1377,321),(1378,282270278373146871828672757766),(1379,113259361722383),(1380,13208332681418425950255),(1381,3121467),(1382,4280058989255642726426),(1383,68916483177718935928864908),(1385,68916925971635947659427976),(1386,981897974974627872),(1387,287),(1388,145657470096019569166547280476480911769634),(1389,960756330244685100811729256480),(1390,355810211233259542),(1391,262473513392673069347169959946),(1392,123155772080189),(1393,52174349017582079009859655311515041832),(1394,1116993324847669278),(1395,4026990640),(1396,1058469622188712090),(1397,3481963),(1398,1094477526070542490),(1399,11585073225236054728730),(1400,32644945066126123295170586),(1401,3416427),(1402,11878760504),(1403,113648177664726846157553694),(1404,131951865233469),(1406,131951059410991),(1407,1711429987989159996),(1408,932356183070220359),(1409,911198831244134089774303420464),(1410,1657386792460615727),(1411,3449191),(1412,123313975794438577060413468),(1413,14094229639),(1414,1026942225169875094),(1415,15302631633),(1416,131956428636193),(1417,481917599077490714),(1418,15302664396),(1419,115462613680263),(1420,1441214006319906845),(1421,1558298803491717194),(1422,134156727894235),(1423,1080964526017429616),(1424,30225580672271335360290833),(1425,8855446063958139985952),(1427,133605831188693),(1428,8929061901823173116039),(1429,14094508182),(1430,6899911046515867697290),(1431,75264561576132708304060583),(1432,120410617782426),(1433,1094498968359362743),(1434,125359426732185),(1435,199027308986435),(1436,9150638968851158327395),(1437,1360182748199043086),(1438,927843788289327131),(1439,8855274888140710928435),(1440,53332421525578),(1441,175925618802717),(1442,9150679559526753427591),(1443,23879015370781403396653070),(1444,3758489632),(1445,747786514375157185341655736334),(1446,127007687565462),(1447,4243016880121228558358),(1448,30789479899153),(1449,1099011914909311159),(1450,13577312604388663763017),(1451,371),(1452,13577312604388730871887),(1453,61057026490673648194666635),(1454,8966176068551893532811),(1455,1585320400450560032),(1456,1585388571379499040),(1457,369),(1458,8486484114704213336096),(1459,10551947467966604615705),(1460,55616491349509745386070151),(1461,63779258589244),(1462,123615100291544634567647238),(1464,1058466323049865370),(1466,363),(1467,1842027227269890082),(1468,1089987120515678387),(1469,2312442300355490579888528234397719),(1470,12765628834200219279389),(1471,13724918085474601885748),(1472,109413756493959),(1473,13577312604388260962351),(1474,2312474499490454489182211777249312),(1475,1585329197751590944),(1477,8486331036855090659496),(1478,335),(1479,13208413754460270772294),(1481,8296213649545309759541139105619982),(1482,1121529913046130869),(1484,1058469622188753101),(1486,74962366987671961165291689),(1488,1121529911972389045),(1489,1080966175620202523),(1490,1193225992035504769351963476334033625973735442),(1491,986404329086156979),(1492,4464621029224211669024),(1493,1117026313418997970),(1494,1085491220019650705),(1495,1121521666641600657),(1496,53331682918429),(1497,145657470096019569166547312004427082432546),(1498,131948911796249),(1499,131951865233441),(1500,2028436574840827119644608366379039),(1501,226507516444776),(1502,936862535504150543),(1503,7564079388915934544008),(1504,269902967976462551764787347462),(1505,1666430276203339874),(1506,3357573164031870754841),(1507,1558295504352436253),(1508,14094033031),(1511,113652309244507547402813512),(1512,208914994790459),(1513,12322780866295170981919),(1514,1630361895557636173),(1517,1801502528748806162),(1518,175933739171872),(1520,13318999609771288756258),(1521,16309305557),(1522,1378133375638200343),(1524,508965588275159088),(1525,111838108835827811588194388),(1526,15033630753),(1527,13577884630810639073310),(1530,14020070494803673833564),(1531,1094503916765421707),(1532,1058466873409495179),(1533,136355885252797),(1534,1089975025887764626),(1535,8929066404872709161106),(1536,409871001766641678),(1537,846779546028187787),(1542,777500098112323837167787278395),(1545,1085492869623152800),(1546,1657386792259280913),(1547,1094477526137757862),(1548,1026942225773822109),(1551,13651113095329265180691),(1552,1090000867967975594),(1553,8929061901822569136274),(1555,247605539200129040543652315146),(1556,16711975116),(1557,175925820325920),(1558,1441218403963764753),(1559,175925820260384),(1562,102816619479187),(1564,6510305305),(1566,203417369329699),(1569,12322934001327489499150),(1570,1094478076094898330),(1571,73450729886136926427529384),(1572,8412701696994047139994),(1573,1666395090622799925),(1575,1711434386572542012),(1577,15089945614031377539106),(1578,13208413748962376736809),(1579,52174511276858908223245567086349860904),(1580,8966176086144348250251),(1582,1094477525197996179),(1583,1338782651207984607975840436797446),(1584,1657386792527921199),(1586,16443654324),(1587,136355549880497),(1590,2150183023526277184971203076702218),(1593,136351656902713),(1594,1058448728716075162),(1595,175929981050912),(1596,1711543786435682336),(1597,14315123789751940145186),(1599,122407096840658888262115334),(1600,1026944424931295389),(1601,1441184319908610073),(1602,14905419600110645796898),(1603,102816485294234),(1604,9150404814659709632569),(1608,1094478076094660755),(1609,601707171482019217629267410998),(1612,10551947455322220896270),(1613,136904230830104),(1615,163425616307353245215308726278),(1616,1089970077414260850),(1617,98967590600734),(1621,73148498570856949995421830),(1623,1013411633064902808),(1625,115460466196614),(1626,4464639043075850993704),(1627,12322906976431257542726),(1630,8634062630277010899082),(1631,100617260753031),(1633,1089950282781990928),(1634,1974499),(1638,6494042137350181625991),(1639,990912328102027403),(1640,12987016787981905813536),(1641,13577348635934797389872),(1642,13577348635934797389871),(1643,1085466478122246174),(1644,12064621012759039246370),(1646,6510313497),(1648,12765628834750780792858),(1649,990912328639144093),(1651,9150679559526484951190),(1655,599232499111769452597506064552),(1656,101167352037529),(1657,15101141145),(1658,6936818041062713122950),(1660,125359426871515),(1661,927841582420713487),(1662,28723388447),(1663,1582191371073917348503010435743750),(1664,1117026313418735794),(1666,102265051635847),(1667,8855256877040266960950),(1668,13208386729564038815782),(1670,101167351849095),(1671,75264635363083714307678375),(1673,8486511142352177471567),(1674,297137347494716228791800496162),(1675,1099011915244781735),(1676,1121523862846480534),(1677,100615447625752),(1678,9150675058121249792105),(1679,9150639029324163661929),(1680,1116991675178483832),(1681,13355924648408021327914),(1683,101167352135833),(1684,9150679559526753444023),(1686,125359426871453),(1687,136355684065397),(1688,9150675030637351862389),(1690,8412557571359201657000),(1691,1090003059340124272),(1692,247606446115881703097323814922),(1693,1116992770998689846),(1695,1026944424797135051),(1696,13872496542763753201720),(1697,819751347033055286),(1698,1012654900665982928595003260938),(1699,990912328102273181),(1700,1058466323049701515),(1702,101167352037511),(1703,101167352135827),(1704,1094477526137757831),(1705,4103501831972760588003893858323376422833782818),(1707,102816686727315),(1708,6936818046012461760659),(1710,120410617364555),(1711,1040432681274720431),(1715,6494042137350181625995),(1717,1121529363692978356),(1720,133605361016971),(1723,1053941280395296874),(1724,1026919682631098536),(1725,927840490828922958),(1726,8486430115490425069607),(1729,8486484121854260568154),(1730,8265123242997524987979),(1731,8633913996085943459883),(1733,1008905284121591904),(1736,69518842685763405895426071),(1738,1035926881885814886),(1740,1094500068474699926),(1741,3367548648892260790728930442054176270729756678),(1744,1441214007192444960),(1745,1441184869798633497),(1746,68915671629080378624622727),(1752,1099011913835569335),(1757,2434178864865948503441732438204450),(1758,747805852612901954708832616486),(1759,15052993577442286829634),(1761,1040432681274515591),(1762,222109000056931),(1763,1010195646232350740450671951938),(1765,10847144907794660253719),(1767,1914089222441812010),(1770,117570471193471488694116358),(1772,53330340937759),(1773,1026944420635943057),(1775,1711431636585504828),(1776,1026944424126046361),(1777,10884029392041627942946),(1778,1026944424863801489),(1779,891425031574052344718489354278),(1780,9187505493131415257245),(1781,16616688732437931716369072554770653190),(1783,122406174417886809864421391),(1784,1089998668676251814),(1787,11585037196439035723823),(1790,1010267275345448851108805279782),(1791,487304290122605574901487157182466651111458),(1792,103916131229862),(1794,86441553765684210439553055),(1795,2028404384168196360188290884845583),(1796,101167352037399),(1797,1121521666642026641),(1798,56825306493165181198278796),(1799,1116992773615460380),(1800,1117012562409168989),(1803,1825580289944514897476308764278790),(1807,113260167282749),(1809,14955417426364607916704153666395979791),(1814,8892357563211104788625),(1815,2914855805465093472273),(1816,828762946549137542),(1818,8855419025868774957083),(1827,129357276573792385525563407),(1828,101167351930931),(1830,11806997156850347401248),(1832,247617327739620402908436430882),(1840,2914887322415409610766),(1842,16949685320931284633034605010952142854),(1843,62870046285209169762017416),(1846,16616688715104353277841031299877453839),(1848,1080992567254687822),(1849,1117005969499996217),(1850,1080962878159519856),(1853,1053962166686457949),(1855,108203104088588605979025455),(1857,8855491099955487432747),(1859,927843781712404495),(1863,10201341985),(1864,981883686357368922),(1865,1080949679992873053),(1866,114856808354500720858873916),(1869,8486448143090188738710),(1870,136355751149778),(1871,66800715464475091397607563),(1872,124806851911818),(1882,56825417187140971892138077),(1885,133605360787591),(1889,1080949682677350433),(1890,74962366776000577105117318),(1891,842273747645841542),(1894,1837511533753065478),(1897,1094503917369958619),(1899,1414162721943052317),(1906,126450683093025),(1907,657601420891791393),(1910,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2562325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b42e286e310d9 0x13445dd45c590be 0x197c42f85c506e6 0x1b8a268c4f510da) (w 0x12ae43684d10956 0x3712268cde10b01 0x8f44f589d31bde 0x37bc45581e88b8b)) (q (w 0xa9435181d50dd2 0x8f434285c50542 0x239446e8ba48b8b 0xbdc0e180bb062a) (w 0x26c43c387ad0562 0xac61c68469153e 0x70c0e38d231161 0x17fe29987f48b8f))) (q (q (w 0x190c317c7d516fd 0xe442f487df18a6 0x1ad43c28aeb0bee 0x198e1c68b6b0d32) (w 0xc6a317cc530c5d 0xb1c615878702f2 0x1a64391873d066a 0x4cc2a24179871a)) (q (w 0xb4457784871dae 0x314c317877d0e96 0x10dc1c686990d6a 0x18c22a2c179016e) (w 0x1f7c33186430fa6 0x2bac54083910bd2 0x133434c86b50f0a 0x2dc21b838d16d6)))) (q (q (q (w 0xfb45d943918bee 0x18c419c84370722 0x1e1454089f5119e 0x2dac26686990e7a) (w 0xe462fb80b7071a 0x179422f861d1255 0x30425946438ec6 0x190c32687730a16)) (q (w 0x1d2c1f585bd12ca 0x2bac3a2895b1232 0x13341ae87c90f0a 0x17dc05b838d16d6) (w 0x3452285c771120e 0x142c1df8bd50b0a 0x2dc3c28aeb0c5a 0x241c2fb862f18a6))) (q (q (w 0x256c15988bd055e 0x1f042a2888c877f 0x18bc1688aef077e 0x246445e83910cc6) (w 0x133434c86b512b6 0x17dc05b838d16d6 0x22321c8c90712d6 0x5e6483839102f2)) (q (w 0x6140c0807f1ba9 0x66415a8b4880ff 0xefe6ed88268723 0xd36314862b0699) (w 0x233a285c7050519 0x37a44128475056a 0x21aa2a2c959175e 0x6dc2ec46298dea))))) (q (q (q (q (w 0x2ddc1a18a9e8bb3 0x18b64ab88b90d56 0x25c2321cc831bd5 0x235a331c34b09e6) (w 0x1a161a581af0146 0x99426683ed09cd 0x2d2439b89c50606 0x15c42ba8437153e)) (q (w 0x6bc48b88b907b6 0xf6e42486850696 0x315a273ccdd1091 0xa8c615833b074e) (w 0x1ad439e8957053e 0x235c4b4823d0d32 0x15d634c873d185e 0x1a6439e81af185d))) (q (q (w 0x15d60d785748d0b 0x255c48b862d1559 0x184c494462d835e 0xa7c3a28a0f0c5a) (w 0x222a316c8d70546 0x7ac494828f012a 0x23bc199825b0c26 0x241431687fb076a)) (q (w 0x25c442481af0aea 0x1a64384873d07b6 0x9b22bac60f11ae 0x265c01782371ab2) (w 0x96c5c181eb1252 0xe14154852d0d1e 0x9b646b87851502 0x23bc13686851209)))) (q (q (q (w 0x28c4f487fb0666 0x235c2ba896d0552 0xf6c4b88849035e 0x30e449c426d89ce) (w 0x1d2a136c26d1092 0x1f343e7852f08f6 0xf6e3a28a0f150e 0x139e15183471691)) (q (w 0x1a6439e86630761 0x9b44a3884914c2 0x15d437a8a8c8aeb 0x1a644458793104a) (w 0x22e4136894714c2 0x235c4ac8957122e 0xe022bac4f504db 0x6cc0a2817304ae))) (q (q (w 0x9b454686190eb2 0x24a44f48385128e 0x245c34c8497012a 0x22e42ba8a610552) (w 0x27a43ed88d712ae 0x145a12bc8d714c2 0x251a316c7ad017a 0x298412b89391552)) (q (w 0x4b431642578aea 0x25b2316c7450fc6 0x267a12bc2570c26 0x125c14e89590ac6) (w 0x255c45c8699122e 0x235c04a8183023e 0x1f3c23a826d0d66 0x15c429682571252)))))) (q (q (q (q (q (w 0x29843a28a0f128e 0xe5c035426d8aea 0x14f464286b901b6 0x484353869b0e96) (w 0x11841f4802308ee 0x2e414f809517a6 0x1d64293406b8246 0x49c49c806b0802)) (q (w 0x60c08f826d10d6 0x24a404a8add092e 0x1b4c359876304ae 0x245c45c87450d32) (w 0x29844a388d712ae 0x1182035c0a50aea 0x1494200852d14aa 0x2d8429040a58a56))) (q (q (w 0x1d944c184010f02 0x296052811f0306 0x255c48b88b91641 0x235c035882514c2) (w 0xd9c18d406b9116 0x1a6439180f10f5a 0xe0c01384ce81b7 0x2962090c61f17fe)) (q (w 0x1854090412394c2 0x24007824f0246 0x48644580eb00d6 0x69c066810517f9) (w 0x1eb408f83830702 0xf4c65b412381d6 0x28452381e908f6 0x143c494869b0f1e)))) (q (q (q (w 0x4b42988c7f0a5e 0x245c45c89390c42 0x1d8c4b4806b12ae 0x10fc05542578e8a) (w 0x95c2938427088a 0x1eb4025811f0052 0x26b441286730122 0x14b40758a611252)) (q (w 0x1dbc25182568053 0x12c66880910052 0x19cc4b689290f02 0x185431083730f5a) (w 0x48c11b8293052e 0x222c0758a6100d6 0xa6035861b0242 0x222a090c61b00d5))) (q (q (w 0x3ac530811f0f5a 0xa746b383048247 0x34741b987d10f72 0x24a40138327070a) (w 0x146c1c1838112da 0x93c30a861f0c42 0x48e530812300d6 0x1dbc06581a70705)) (q (w 0x84c15b42578246 0x32842fb85fb0fa2 0x49c387886b073e 0x26b40c0809118fe) (w 0xa0448b88b90ce6 0x1d14359838500d6 0x128c49c86b11116 0x25a40758a611252))))) (q (q (q (q (w 0x95c12482370242 0x1dbc065806b19ea 0x48e03586210246 0xd2c47780fd1091) (w 0x6d42a24213867a 0xa4279894684af 0x25c410985b48053 0x48c30a861f0052)) (q (w 0x187c035402980d6 0x47c162837e8247 0x9b623f8bb08427 0x2a7a149c2370535) (w 0x314c5bb8b6b05fe 0xc1619e8a9e852f 0x24a21cbca610f9d 0xfa6035847f0c42))) (q (q (w 0x12240ea87b50f99 0x1ccc63b8c2d055a 0x82c06342ad86e6 0x1854035420b8412) (w 0x12241f4896c8913 0x2145354397872e 0x13cc0b1897087d3 0x128e1cb894714c2)) (q (w 0x1c72287cb8d196d 0x14863d68a9f06ce 0x251c4ac8c811519 0x382c4124545872e) (w 0x233c3eb82b51a3a 0x48c1cb894712b2 0x304c4b6457588ea 0x251c4ac8b0f0aea)))) (q (q (q (w 0xdcc3dc8969072e 0x209415a84a28cc7 0xe14109468592da 0x22ec6d1871d120a) (w 0x212407887ff0676 0x6dc0dc888b10d6 0xdcc3998397128e 0x222a109c6990dc2)) (q (w 0x1ae65308929135a 0x212435c80f11115 0x24e420085268d73 0x26cc64c8461023e) (w 0x13fc435888b010a 0x1a1424c89290d72 0x198c2be8213104a 0x1a643a286e10ec6))) (q (q (w 0x251c530895908ea 0x62c4354213872e 0x251c4ac852d1902 0x12244b68969072e) (w 0x61419d8a5e8317 0x222c42480f10ffe 0x1764412886b0372 0x1ccc36186e1056a)) (q (w 0x16041b986990946 0x255c48b88b90316 0x84c1cb894714c2 0x18a20c5c48912da) (w 0x140c424833b1686 0xe5c4a38a6112b2 0x62e1b987330316 0x251c1ce825710d5))))))) (q (q (q (q (q (q (w 0xcec4b88849072e 0xad43e88b4902c6 0x25a4530818b104a 0x62c30a896c8317) (w 0x21220c5c12100d6 0x13f459a89710f76 0x258c1cb894712b2 0x379442442138246)) (q (w 0x16d415a834b104a 0x251c4ac89711606 0x25b41b987b9072e 0x19b45b541238246) (w 0xa5c1d387d515fe 0x1fac53089571172 0x34646b5425786e6 0x18c448285b90052))) (q (q (w 0xd0c1a3825708d2 0xdcc3dc8a610666 0x19d42fb818b11de 0x2d0c2ec886a8053) (w 0x14144248029076a 0x48439989690246 0x251c530896d06e6 0x251c2c08615072e)) (q (w 0x25a2014c06b072e 0x151457f81218c36 0x84c1b983c50fd6 0xa4296848912da) (w 0x15d4090402980d6 0x1ac4b683730f72 0x15fc5878c130052 0xe5c4a389590052)))) (q (q (q (w 0x1ae0c98a5c8053 0x8dc2938a8b0701 0x17dc3b985e90802 0x48e32f87fc8243) (w 0x14020c5c6191071 0x1402109c6210552 0x184c41c42578c42 0x17dc1098630872f)) (q (w 0xe5c42382138b76 0x211441c83730f72 0x1874279884b1086 0x16020c5c18b1072) (w 0x19fc0c487e112fe 0x11e21cbc5bb1752 0x2ddc3fe87390cd2 0x16ec41f8837105a))) (q (q (w 0x66440143c58552 0x6242c084a51056 0x1a6439e83c50766 0x140415483970692) (w 0x13ac4208b150c36 0x114c04084f31096 0x210c4208ed30316 0x212c0918028872f)) (q (w 0xe5e2798843072e 0x185c1cb860f108d 0x14dc19b8dc6872f 0x32d451087370cf2) (w 0x1f6434686b10472 0xdcc3dc85f713f2 0x276219bc78515d6 0x217455288330312))))) (q (q (q (q (w 0x13cc42584eb1396 0x21043568611108e 0x54463943c589e2 0x1c641e280290dc6) (w 0x13c43568a9d1336 0x13cc4258841162a 0xe5c418818b08a6 0x14dc23e8ad882a3)) (q (w 0x233c35883450692 0x17dc15486e3021a 0x345c271882e878b 0x1c642aa8bfb1b62) (w 0xa442e82e9019e 0x20ec19b8833078a 0x1844418884702a2 0x20fc41b882d0c3e))) (q (q (w 0x10b4279884b09d6 0x21140c58841162a 0x30320a8c5a5072e 0x18444234337897e) (w 0xcdc01443c596d6 0x212c1e2865d0cbe 0x2104356883509e6 0x54434c86b509e2)) (q (w 0x20d41c68397108a 0x1bd4401433782a2 0x8f42498e2f1052 0xe5c422818b1082) (w 0x36453a43c5871a 0x1ef441486f51006 0x101c30888470bee 0x54441a83371076)))) (q (q (q (w 0x62c1cb88451082 0x54632f8b6a81b3 0x1ee417f86691aa5 0xdcc4e287fd08fa) (w 0x20dc41685f70f82 0x210458a842d107e 0x16ec1cb818b108a 0x36442184f31096)) (q (w 0x132434a4337908e 0x192416588b3071a 0x1fac3e5867907fa 0xdcc09a87f10fb2) (w 0x20b401485850cbe 0x212c421842d106e 0x315c11e822488f3 0x8841fe833d071a))) (q (q (w 0x190441f87370cf2 0x210458a833708f2 0x1fac3ec86990d6a 0xe5c422883506e6) (w 0x11f6279884b01b2 0x304c0c483c50449 0x197458e883b0102 0x11e42c6845308fa)) (q (w 0x62c06c8337106a 0x210458a8397108a 0x2e7462343c589e6 0x7ac1d6828e88f3) (w 0xca40758add012a 0x12b41628e9b15ca 0xa42c287f10c92 0x1c243e5833308f2)))))) (q (q (q (q (q (w 0x20c434c81350e6e 0x212c422884308a6 0x31cc39b44798c2a 0x3640c5884b08f2) (w 0x13cc1cb83c5066e 0x20c463988be8317 0x2d4c32a8615058a 0x62c32e865f0052)) (q (w 0x3642c68337078a 0x366279884b072e 0x28a0c5c2c51abd 0x66423443378666) (w 0x16143464397856a 0x117c2b68514878b 0x14bc2988a4688f3 0x1226747883c88fb))) (q (q (w 0xb44505828306d9 0x126616887de8927 0x17120f9c23d03e5 0x2bac16882c7059e) (w 0x1a643c281f30e12 0xb1e2a78c2883e7 0x20f2167c46f0051 0x21446f446f81b2)) (q (w 0x21449544a3901e 0x1f3c43f44a5904e 0x13f607880d889d7 0x229a298c79f1bcd) (w 0x348c748454587a2 0x196c014456d9af6 0xe3c165836e8aeb 0x15f66808028871f)))) (q (q (q (w 0x1f322bfc6550051 0xd822e2c9491c22 0x26bc49d43618202 0x2e9c39445d992d6) (w 0x13d43ca4629963a 0x32cc32981070cba 0x1bd443646558b22 0x145c23e81271292)) (q (w 0x1a6c32a84ad10a2 0x143c252809107a6 0x22f44ad89190bb2 0x18544b7896512ba) (w 0x24ac4b584070c5a 0x186c3a287e31276 0x379437a83c68bb3 0x11fc2418949104e))) (q (q (w 0x2043a286b30bb2 0x24ac4ae86291276 0x188430a896f0b22 0x2bb4643838318ba) (w 0x223402480090702 0x9a40cc83be878f 0x2744446895d0642 0x65451d43bf878e)) (q (w 0xe1442580f118e6 0x230a1e3c8f1111a 0xf1c31084f50c2a 0x2bb41c08383058a) (w 0x209c1018d20878f 0xf1c19081990742 0x27bc4468381190e 0x25ba190c383077e))))) (q (q (q (q (w 0x2bac1e283bf8c2a 0x186c4b543c78f0a 0x24ec310892b078e 0xf1e19089650052) (w 0xefc57f85290ee5 0x1fac575864d095a 0x4d41b987850f96 0xf1c30d896b0b0a)) (q (w 0x25941628381070a 0x1fc2190c3210052 0x2bac2f388510d12 0xe0a1dfc4070f0a) (w 0x127c01443218642 0x127e4d18b48878f 0x240c4f08bb70fa1 0x33cc0948de48a53))) (q (q (w 0x176604a86ec8253 0x176448d89cd11e9 0x195613387b28c53 0x196e40381951005) (w 0x196c0d581991055 0x196e68f89668333 0x2b8a331c13313f9 0x19b610d82d1066a)) (q (w 0x2a5a342c09916b5 0x1a263cb82d10512 0xbca25fc4bf0051 0x194c01442f38c82) (w 0x195e32b80288ca7 0xa22c5c58b0051 0x1944014468d93de 0xbc632082f08ca3)))) (q (q (q (w 0xa2263c641098d 0x131401444b98972 0x130e2618028898b 0xa2174c2e90051) (w 0x1ea401442eb85d6 0x1ae659980288d5b 0xa2361cbab0051 0x20bc01446cb96ba)) (q (w 0x1c165d080288da7 0xa2387cb270051 0x311c01444d589aa 0x1ca65f180288e4f) (w 0xa22d3c5a70051 0x125401442ef85de 0x1d663208c22892b 0x146a337c66f0051))) (q (q (w 0x324c014451b8c82 0x1dbe3208b2e8ecb 0x330a3b8cc910051 0x34a4014477d8c82) (w 0x1e5658e80288f27 0x34da3cbc6411a5d 0x354401447a78c82 0x1ef63208d308f53)) (q (w 0xa23e0cb530051 0x305c014415f82be 0x1f563208c648fa7 0xa23ebcd710051) (w 0x190461047db9b32 0x200e5ca80288fc3 0xa2184c6410611 0x1b04014481d99ce)))))))) (q (q (q (q (q (q (q (w 0x16d632085b48d83 0x33ba412c641142d 0x3b4c01448298c82 0x15963208564905f) (w 0x176a418cab50051 0x190406245db8c82 0x21263208caa818b 0xa2427cb450051)) (q (w 0x1c0401448519d8a 0x116e320845a8e03 0xa217dc2fb0051 0x217401440818102) (w 0x1dd63ba802890bb 0xa20b0c1610051 0x155401448619396 0xf9e1f380288aab))) (q (q (w 0x37c22c7c6410b1d 0x2bb4014486b8c82 0x1dae320876a9117 0xa245ccc450051) (w 0x46401442e585ca 0x22ee3208d6a8233 0xa2392c6410e49 0x11b4014426f84de)) (q (w 0x1136320844c88db 0x18da45fc64117fd 0x190426d46378c82 0x33e067802889b7) (w 0xa2138c2710051 0xe401448c39492 0x235e5fb80288073 0xa211ac2350051)))) (q (q (q (w 0x10e4014435186a2 0x23be3208b288873 0x2de2482cc590051 0x3a7401446418c82) (w 0xa675d8028922f 0x3792494c9751675 0x9741d946598cb2 0xc54351838906d6)) (q (w 0x1ad439e8339066a 0x24e64f0890286d7 0xe024a3c1b314ed 0x23324abc771026e) (w 0x12fc65e49599b0a 0x25a627d884492c7 0xaee15d82b90021 0x1c724b6c4f501b1))) (q (q (w 0x1ac446f497185a2 0x1e142c28dce92eb 0x266e491892512ff 0x2bac3588d830bd1) (w 0x2b2c34946b18f0a 0x26be32f8bd0935b 0x26ee1b987eb0bea 0x34224bac97511d5)) (q (w 0x15ec31849cb8b76 0xb743b6457b8c66 0x236a16ec4b31852 0x274648088ff1cfe) (w 0x28aa244c1af0911 0x28f447a49e188fe 0x237a4f7c90311f2 0xcec4b849f9947a))))) (q (q (q (q (w 0x2c4a506c84711da 0x65c43a4a1785a2 0x23c463986e29477 0x31cc27a88e29493) (w 0x23c442a86e3145a 0x2976516885494ab 0x20cc47181a31459 0x68e42a84fb09e6)) (q (w 0x297642a81a914b9 0x13d406c81a114a9 0x68c42a8a5d11c6 0x1b8c27a8c728347) (w 0x13cc4784a558cea 0x45c0544a5594aa 0x68427a883294bb 0x6a642a81a911c6))) (q (q (w 0x195a14ac4f50529 0xe8a52fc0d301a2 0xc2c1af43a384e6 0x17dc203875a8617) (w 0x1d6e0c4858086bf 0x6a4530c8e70de9 0x6a40d5880e8353 0x238a0d4c2951066)) (q (w 0xa5441981a91476 0x188451988c08353 0x2984639880f0352 0x6a46398a328357) (w 0x2984407861b1182 0x2cc408f86ec9467 0x6a44738b15097e 0x2302376c87514aa)))) (q (q (q (w 0x120c47686151642 0x28cc3a2876310e2 0x203c46e889311ca 0x23840d588df14c2) (w 0x1bb637681a910ea 0x203c376808510e9 0x13d40d588df14c2 0x152c04041ab89e6)) (q (w 0x21c620b8d468ddb 0x26a2519c2211ca1 0xa8c6ff4a3b80f6 0x19ec4ca83b094c3) (w 0x49c2ec4995867a 0x372c18c4127831e 0x1d40584a6b8636 0x13e45f642bf857e))) (q (q (w 0x1a26344818694ef 0x1a8c0f682a5051d 0x1f6a152c17b0726 0xbbc16782fb019a) (w 0x203c71680aa85df 0x239c23f848111da 0x12fc27986c2950f 0x269c5134a8b8e52)) (q (w 0x149442a811f10ea 0x13a407581a919c6 0xbbc54588e3097e 0x12fc28c49a791ce) (w 0x6f4054451991ce 0x13a458b802d0946 0x6040c180eb00f6 0x1e044c188750352)))))) (q (q (q (q (q (w 0x111c22784fb0ae2 0x5140a4855d0eca 0x6a43618519023e 0x15ac47382ef097e) (w 0x2a2c471870f0a5a 0x11145438a2a837b 0x25f41e788df11c6 0xf8401687291516)) (q (w 0xf443b2802907ba 0x14944d384010292 0x125417781bd10c2 0x12fc47381a9059e) (w 0x11fc30788ec837b 0x163441788e31456 0x2c5c1e883e311be 0x12fc47381a909d2))) (q (q (w 0xf764308401037a 0x3ac0d487ad10e9 0x12fc292811f07ba 0x104c2d983e487bb) (w 0x195c1f884d9079e 0x225406580d109d2 0x2184292806507ba 0x6f60de84bf11ce)) (q (w 0x238c29681a90f99 0x6f647381bd19f2 0xf762fb897f11d1 0x18644758d870c3a) (w 0x68c2a78d471182 0x184447643f18826 0x111e30988ec888b 0x542227c8e71851)))) (q (q (q (w 0x1d243d18bcf1ca2 0x1b8c33c83ed0442 0x224c472853b1a76 0x10dc52a88e311ba) (w 0x267c524443791e2 0x10da227c44f11ce 0xf0c3b68beb0b0a 0x23c44c9867907da)) (q (w 0x237421688e50f9e 0x1f3429d81350f96 0x6a44718aa91a76 0x341a21bca55089e) (w 0x10dc47585870c1e 0xf0c3c7876d17d6 0x1f2c33c83ed0f6a 0x4d43e7853b1326))) (q (q (w 0x23c469d8aa90f9a 0x238c0d488dd11ca 0x10de227842d14aa 0x238422783f113f1) (w 0x295447181a91552 0x183c222855087e3 0x23a224ac3f111da 0x19d44758445111e)) (q (w 0x4d43e58b07086e 0x1e8c24a835d15e6 0x11ec1e1876d0f6a 0x2aa41f8844711be) (w 0x1f3429d88e50f9e 0x10b452a88e30352 0x11421e1c8dd089e 0x1dc1e184170c06))))) (q (q (q (q (w 0x111c46f8481101e 0x14b423a83f111da 0x2aa43e687cf11c2 0x295447181a30352) (w 0x185447641a3889e 0x188446f81a9147a 0x68e0d18a5511c6 0x2ae21e1ca1f0ae5)) (q (w 0xcf41d843f181d6 0x1116203893a886f 0x2b9a223c5f712fd 0x12a400a444f8666) (w 0x79c14e82a70c7e 0x16842cf81e503c2 0x91a00ac2a912aa 0x5444a8449584c6))) (q (q (w 0x19fc1a588408953 0x13cc4ae85bb09ea 0x7946ca81351326 0x89226cc1e703c2) (w 0x6541554519802a 0x79c0f281e11946 0xed41a582aa8b0f 0x13644aa85190b0e)) (q (w 0x13cc4ae86990e7a 0x25442038bd28557 0x7ac2db861707a2 0x167c2ce8095051e) (w 0x136430e892089b3 0x543c28a310ec2 0x328c155861f0a02 0x24c40f281e703c2)))) (q (q (q (w 0xccc53e8c888557 0x13660f281e103ce 0x58a0cfc505033d 0x257447385190b0e) (w 0x103447e419f833e 0x1686279895d067a 0x149469384c105e5 0xccc1a5852d1082)) (q (w 0x13cc4ae8a9f1136 0xe342ce85a30f2a 0xbce0f382ab11fa 0x47c117c333045d) (w 0x328c17985b3953e 0x79c0f088fd071a 0x186c25442f383ca 0x5428c850112aa))) (q (q (w 0x1e54279895d0fa2 0x12a62ce82ab0b46 0xdfc25682c513a9 0x218c2a5814519c6) (w 0x1ef42548385073a 0x7940f381e105e6 0xaac2d1879509e6 0x109c6a342f38b3a)) (q (w 0x186c6018a4d0a96 0x264c2808d4110c6 0x544aa8385073a 0x58c0cf8a9f026a) (w 0x1ef426c895d079a 0xbcc47385a109e6 0x167415585a30f2a 0x560f281e103ce))))))) (q (q (q (q (q (q (w 0x520cfc54b19c5 0x168c3ca40158b0e 0x117445542ab8b3a 0x51445f82370bda) (w 0xbc43f288b7074a 0x7940f3831103ea 0x2bcc4a885850a02 0xcb454f42f186ba)) (q (w 0x22dc5c583850666 0xbce00a81e503c2 0xd642968cdd1081 0x12b43cb84091176) (w 0xbcc162864d0c92 0x4d43e582f111ce 0x36544908a9d0b0a 0x1854308861312a2))) (q (q (w 0x24fc2cf83cd0c1e 0x7940f082ab002a 0x25444142ab83ce 0x164c3098921085e) (w 0x24c4299890f1152 0x140400a893f0556 0x183c4a842ab8c2a 0x18444a642ab8556)) (q (w 0xccc4b942ab8556 0x4d450a831913e6 0x14043088d9503ea 0x7940f381e10c2a) (w 0x230c3e082c511ce 0xaae2d1859d0556 0x79c0f0844f1051 0x230c16287de85e3)))) (q (q (q (w 0xc4c47382f105e7 0x140447e823d071a 0x23f411e82f285e3 0x2abc048813885e7) (w 0x1e6436686a702aa 0x101c2b68c85157a 0xb2c08f840100a6 0x2843848af3017e)) (q (w 0x1a641ae88c904fe 0xbc414f82f30b0a 0x25446ca8921047a 0x140430786110c26) (w 0xaac47e838d0c2a 0x243c4548593079a 0x540f281e703c2 0x78600a832c8273))) (q (q (w 0x133c0f2c10511dd 0x31608280c483cf 0x17dc14b8b551b7d 0x24fc48788a90b26) (w 0x4e44aa82b3002a 0x5451e893e8557 0x2dda178c13912aa 0x1f445a486310442)) (q (w 0x22a42c982ab1b7e 0xdcc3dc8b55121e 0x24fc09c89550bee 0x248452687cd002a) (w 0x5449f81e105e2 0x24fa110c61b12a2 0xaae0f080150f9a 0xea431884871465))))) (q (q (q (q (w 0x243c45485930d1e 0x27a41548015127e 0xdcc3dc81e10146 0x4e44aa82210a02) (w 0x13d427e40158556 0x7867738a288273 0x11ca110c1b10136 0x2a7a155c09b139e)) (q (w 0x28c48142f18696 0x16c032816e85e7 0xaae00a82aa80cb 0x202a189c1b314cd) (w 0x1de2196c88d0c12 0x2082032c18900ca 0x204c40d880903e6 0x3bb41e741f39022))) (q (q (w 0x26c155841500b6 0x28a02dc015139e 0x2021acc8890fde 0x3a7c0b943a9898e) (w 0x5437a407180e2 0x102600a8c28879b 0xea61e5854f0751 0x267a1e5c015079d)) (q (w 0x5458743cf802a 0x109e00a8b14882b 0x4a212c0150849 0x540084013802a) (w 0x3600a800c8023 0x83a227c0151831 0x54023420f802a 0x12a600a8d34808f)))) (q (q (q (w 0x2c3201ac0150069 0x546d244c7802a 0x146600a87da89b3 0x376a2b6c0151bc9) (w 0x546bc4587802a 0x167600a882e8b27 0x1c022cfc0151891 0x5469f45a1802a)) (q (w 0x19fe00a8e2c8b47 0x3202347c0151a59 0x5425346f5802a 0x1c0600a8ad2894f) (w 0x2a4a387c015159d 0x5427f4729802a 0x1d9600a89ce89ff 0x6b2037c01500dd))) (q (q (w 0x545d741ad802a 0x134600a84d08edb 0xb1a32cc0150cb1 0x5409442c7802a) (w 0xaee00a82ba8253 0xbba16ec01505b9 0x5467c42ef802a 0x1f442668dba802b)) (q (w 0x13365b580e3153e 0xeca3c7c58d059d 0xd412d47979346 0x2d220f1c1e306a6) (w 0x2dd43b947bd862e 0x1fc23edc3bd0772 0x202e1dd83bd0cbe 0xee4280823d0141)))))) (q (q (q (q (q (w 0x30ba409c8f3077a 0x20a61c68c2b0cda 0x1c7a417cb8d17a5 0x20ba38fc3bb0772) (w 0x2c6a417c3b9076e 0x1e12420c3bb0772 0x7d42d88863937e 0x18444888615118a)) (q (w 0x2b22441c3bd076e 0x2452447c3bd076e 0x24423edc8830fb6 0x4d4583888f0c2e) (w 0x1f6e46287db1226 0x31b2447c0eb0a31 0x1864484489584be 0x22de31087da9153))) (q (q (w 0x117c313861b166d 0x2c1c3b08aeb0b56 0xee41db81350f0a 0x22dc48487db077a) (w 0x117e44189151222 0x244a313cb570c99 0x187c22f48838ee6 0x1c7c43c445f8fb6)) (q (w 0x25413a8e608fb7 0x1cc443c8909027e 0x2184238811f0826 0x109c00a8b991662) (w 0x203430f88c5097e 0x22de22f88dd097e 0x216411e838b1581 0x5240a1827511e6)))) (q (q (q (w 0x2e3a42cc913023e 0xef41dc83b7059a 0x1dca166c615122a 0x22ee48983bd0772) (w 0xb34460c4f31231 0x186c45b89111226 0xedc4318b8e859b 0x22dc4608911077a)) (q (w 0x230c30789149187 0x12fc35c88129187 0x244c166845f11ba 0xb3645b88c30b1a) (w 0x13ec41b81af13c1 0xb3448683b9076e 0x2bcc44141af922a 0xb3448689770eba))) (q (q (w 0xef448a83b70772 0x24645c789110c2e 0x25dc3af8b07035e 0x24341de83b9076e) (w 0x22a40d7c915059a 0x231415488588ebb 0x1cc420f86ad0c42 0x24243ae823504b2)) (q (w 0x237448a84bf035e 0x1cc630981af88be 0x2543aec6151189 0xee41db811f168e) (w 0x243443c819d035e 0xddc3ae475f859a 0x6743af851901d6 0x24341dc83b710f2))))) (q (q (q (q (w 0x1cc448481af059a 0x210429983c2835f 0xeec1dc8b40859b 0x15ba1bbc1af1216) (w 0xddc48643c38a5a 0x183c409891286ef 0x13cc2be456f8c2a 0xba4307858d05ca)) (q (w 0x237430883770ade 0x1224166437788be 0x2674279890d08fe 0xba41bb89151216) (w 0x6bc22f88dd0232 0x24442c58912859b 0x26fc5758b8f0ee6 0x207408f85170eee))) (q (q (w 0xef41dc83b704de 0xba41bb89150776 0xb3448c845f11ba 0x2a7a244c1af1216) (w 0x21e41c2834b032a 0x404082846d106e 0x246422f88dd0912 0x1f8c3ed42cd859a)) (q (w 0x244c11e85ed0f5e 0x23cc1de83b91152 0x12260d7890b059a 0x186c1bb88bb1229) (w 0x21e438f877715d6 0x6bc48582cd11e6 0x8d2244c489118a 0x187c46242358c36)))) (q (q (q (w 0x1c7c3bb876117a6 0xb3447981af1216 0x15be1dc83b70912 0x15bc4888b8f1181) (w 0x1d844df8977121a 0xee41db871f0eee 0x23cc0d7890b077a 0xddc48a8489059a)) (q (w 0xef431341af90f2 0x2792166c1af0776 0xb3409a82c5160e 0xccc12d88f286ef) (w 0x6743e88b4906ce 0x7ac166890d10f2 0x237409a8b070b62 0x24441db83bd08be))) (q (q (w 0x8dc0508912859b 0xa1c462829b0c36 0x31c48c82cd053a 0x1ec2d8810503d6) (w 0x4d433987ad160e 0x6741de83b9076e 0x243422f88dd10f2 0x24441bb80eb1222)) (q (w 0x117c46e83bd076e 0x14921bbc61d059b 0x113c2108417084a 0x24221dbc4f70b3e) (w 0xdde43c8377105e 0xddc462861f0599 0x6bc40588c0859b 0x9e42c941af859a))))))))) (q (q (q (q (q (q (q (q (w 0x4c40c142cd83c6 0x3b46a243778116 0x3c43d643b9835e 0x321ddc83d10fe) (w 0x3a8436943bd84f2 0xef40068793040a 0x3ac55344258f52 0x724448819514b6)) (q (w 0x1d5c428899d0e32 0xba40a0813d023e 0xe141cf83a1084a 0x3332212c14102be) (w 0xa8c35542b98572 0xd40e5445f853e 0x11a01ac253049a 0x9362ad84c10206))) (q (q (w 0xf2a1efc4b707bd 0x11046be4489896e 0x26d406684c68883 0x107620e86ac8ab7) (w 0x15e42b7c3cd0331 0x28940c0458b97da 0xe143ba8ae08c4f 0x1c7e55488e28e33)) (q (w 0x240a0d0c1a1115d 0x1cc6476896f12f2 0x1ccc6d08801153d 0x39cc051475d86e6) (w 0x239424b475f924e 0x25414781c10f7a 0x1e14518869915ba 0xaa43f78775835e)))) (q (q (q (w 0x1a6a3bbc75f0146 0x2360d78093011a 0x6bc2ec80510725 0x23414888890127) (w 0x58c05d82f918f6 0x25bc400831d0632 0x254c45a88ed09be 0x4d450a875f0eee)) (q (w 0x2363ae87851462 0x37bc14880510305 0x31ec64283590726 0x46c18e80bb05f2) (w 0x58c50a8a310d66 0x4d43c287450eba 0x22d44a9828109be 0x6bc400896f11da))) (q (q (w 0x170433c411b8c3a 0x17062c682ee86b3 0x2a7a1dec1e30779 0xe4c23e422f845e) (w 0x1f34359847b06ee 0x19e60d787450f9e 0x1dde18d8a3f0301 0x14044a281970ce1)) (q (w 0x2224423861f079a 0x1ac5b3882310d2 0x2224423885d11da 0x3fc30e8ad7124e) (w 0x2d02338c93701d6 0xf8c33884e9095a 0x185c4b38937080e 0x16dc3288a2e8f27))))) (q (q (q (q (w 0x271428b85b9023e 0x211c3a283410fc6 0x251427984f512de 0x217447680090f26) (w 0xf8c33884e9095a 0x185c4b38937080e 0xb1451745b78c3e 0x1c8c28b8319023e)) (q (w 0x1d1434c83410fc6 0x13cc27a896f108e 0x19464b3840711da 0x7ac3288b411289) (w 0x2174004861f0b6e 0xf8c33884e9095a 0x185c4b38937080e 0x16dc30e89268b6f))) (q (q (w 0x6742c389448b6f 0x60a328c8890962 0x22245db8af90dae 0x10f621e87b28ce3) (w 0x19c436bc15d18f2 0x29143688af9116a 0x21a45a1821b0db2 0x60c4c18733022a)) (q (w 0x5243bf47939112 0x99c3c947af828e 0x260c39981150ce2 0x1802338c8890306) (w 0x10cc027826b0d4e 0x57434b80bd0036 0x29140c08bc70a2a 0x1cd44c18a1d0da2)))) (q (q (q (w 0x9ae0d785390e66 0x2f1c28a80bd1781 0x1fac36b44338a72 0x10cc3bd8a1d0daa) (w 0x10d420744338a72 0x5740ad8515016a 0x1fcc3f586d5143a 0x2d629c84330d2e)) (q (w 0x57463c843d0d2d 0x60436c86d1148a 0x2540478089016a 0x86c30d8501053e) (w 0x19c41358b43022a 0x177c45a8af90a72 0x2d649b88691112 0xc0410d8c831749))) (q (q (w 0x1a6439e89390a52 0x22244818953116a 0x2a7a0adc1af10d2 0xa14547426b9272) (w 0x1d1429489b10d66 0x24e443489031112 0xa04381440f976e 0x344065800b0867)) (q (w 0x10d641885910a02 0x97410d8e6d151d 0x9ac29486b30596 0x1d143d687871362) (w 0x240c4448953116a 0x6bc5db893910d2 0x47c059843504d7 0x89a21ac13f028e)))))) (q (q (q (q (q (w 0x21a40a38903023e 0x10d621a88ed027e 0xb3c1e386190b19 0x10d4065c0d10196) (w 0x251432c8822886b 0x22247618191031a 0x286453a418d90d2 0x1d143598a8f10a6)) (q (w 0x21a40a389031112 0x64621a813f031a 0x86c62b44358b42 0x1cf435a83b30762) (w 0xd040cb85a8887b 0x13dc00a896f128a 0x186c28041978a5a 0x13740cb83ca8683))) (q (q (w 0x222442386570cba 0x2cc428c80fb019a 0x23b426281910a4a 0x1dc70640cd886a) (w 0x69c02383aa832f 0x64406a800b001e 0x13164008824886b 0x13ec4a28873108d)) (q (w 0x23b41c684c509e6 0x14a6078888889bb 0x3322d4c04708d5 0x10d41b9873309ba) (w 0xf0c29144359206 0x25142d5841307da 0x13cc16e83d10812 0x254c05984e90aca)))) (q (q (q (w 0x26fc1b987810a12 0x192432684cb0f0a 0x259c55089610b0a 0x2dc41ae87c9058a) (w 0x69c06a8191086a 0x6bc066800b001e 0xf0e0ca884685bb 0x6340ce819f1289)) (q (w 0x2cc42ad43ed9112 0xb760c880d505ba 0x265a135cba304d5 0x1e145188aaf1c0e) (w 0x2cc4448435835e 0x2dc44b38953116a 0x13043ef82cb0322 0x2c7c19844cb819a))) (q (q (w 0x1f7c16284cb03d6 0x14047418903001e 0x132e0c884c116e2 0x3a0c265849911d9) (w 0x13045b880cd0a02 0x2d3a24cc9030322 0x132e19d80f1032a 0x9aa0adc15b12cd)) (q (w 0x188424c44dd8166 0xf0e32883c28933 0x28ba263c0fb098d 0x2dc4310800f05ba) (w 0x126626081910932 0x2c00781a70b51 0x8dc26b40d581aa 0x644023824d0706))))) (q (q (q (q (w 0x3ac1408499124e 0x1264493888915ba 0x31d465e404787da 0x126400780470a02) (w 0x64406a84c10322 0x16144b340478932 0xccc2c58c2a81ab 0x9ac06b8d4f01be)) (q (w 0x644059800f163e 0xdcc39984c105ba 0x35e0238903019a 0x222442380f11419) (w 0x37c135424d91da 0x2cc06b824d146a 0x33402389030322 0x1bd2066c4c105ba))) (q (q (w 0x7ec4b340d78a06 0xe1431c4191924e 0x4f43b8819503f7 0xf34411424d9112) (w 0x9344818bc50326 0x64e44480cd126e 0x64e0c984f5108d 0x109a06bc0d709a1)) (q (w 0x9363478581091e 0x160430b84750321 0x1d8458f86ed078e 0x208c04282ed0dba) (w 0x249c0678325079a 0x33449b800f049a 0x2160c988ed1112 0x173c49382350a01)))) (q (q (q (w 0x33449b838d07d2 0x33c48183251112 0x208c0c48889019a 0x6461998085036e) (w 0x240c192838d0fd1 0x4f40fd89568327 0x13f44e085010326 0x334005819111da)) (q (w 0x6d442381891112 0xccc04281b71046 0x249a0c8c2eb1a9e 0x260c03581938c42) (w 0x255c1c28da30e66 0x2704280800b027a 0x6dc41188470676 0x6d40c888ed09fa))) (q (q (w 0x1fa2035c889010a 0x1ac481832501b6 0x211c0c888ed0676 0x3340428189036a) (w 0x26cc0c9406b9112 0x222419283cd1046 0x2c7c39686b3019a 0x3344448325001e)) (q (w 0x6d406b40859206 0x2734042850081af 0x24dc4818889071a 0xe840b84085819a) (w 0x4f406f81b50ac2 0x3860708cae81b7 0x3840db8b511045 0x1a3c19980db108e))))))) (q (q (q (q (q (q (w 0x30d43818d57040e 0xb9c0318501163e 0x216007800b010a 0x36e0d78b210a01) (w 0x65442385870961 0x1312042c889010a 0x1ae035808509e6 0x22240358e350f59)) (q (w 0x4e40358bb7019a 0x187419140859112 0x18c05a850106aa 0x2edc06688891c6a) (w 0x1ac04288ed09ba 0x23b427e87ac810b 0x140430d815a816b 0x211c05980cf081e))) (q (q (w 0x222471a84f51d86 0x2d40358085019a 0x222471a84f51d86 0x24da035c06b019a) (w 0x1f424640859552 0x1cfc1c9876706ee 0x2d60d7852f08fa 0x28d2070c4fb108d)) (q (w 0x6bc509415b8986 0x64e0d786a08323 0x1a9a003c1af000d 0x6bc3544195835e) (w 0x7ee0d78748836b 0x1d2a103c1af148d 0x6bc34d4235835e 0x9ae0d7869e849b)))) (q (q (q (w 0x2db216ec1af18fd 0x6bc64f42eb835e 0xc8e0d7879885db 0x1ed21f4c1af1165) (w 0x6bc6cd43ed835e 0x123e0d78dbe88fb 0x37ba208c1af0821 0x6bc1c94499835e)) (q (w 0x12c60d78dd48727 0x385a268c1af0a79 0x6bc56244dd835e 0x14be0d78e228a07) (w 0x2a8a24bc1af092d 0x6bc5d2453d835e 0x15860d785ca8ab7 0x622c0c1af1725))) (q (q (w 0x6bc5dc4019835e 0x16a60d78cfe8b0f 0x2c822e5c1af1559 0x6bc2174601835e) (w 0xf6e0d783da885f 0x317a321c1af0c85 0x6bc03f4651835e 0xab60d782ac80ff)) (q (w 0xa92338c1af1ca1 0xcfc18e41af835e 0xcfe212888a854b 0x1ccc08f89830305) (w 0x1a5e3d78518884b 0x64500804b0301 0x1e2c39e86e10d92 0x23b44238571157e))))) (q (q (q (q (w 0x41407f852d0812 0x14642928b3101d6 0x67425f88b512a6 0x42c0ab85708d37) (w 0x1b6c4c186c50f02 0xcec07887e90ffe 0x414198410b833a 0x20042f7415785d2)) (q (w 0x21a4085884709f6 0x251434d811f028a 0x12fc585815711da 0xf3c083410b9112) (w 0x1dfc59887d71116 0x12fc08587af0d2e 0x542924107819a 0x63c52c84bf020e))) (q (q (w 0x12fc083819f10d2 0x1632085c88901d6 0x2a2c1f181578b3a 0x41c085869709d2) (w 0x14a418d4107897e 0x1f042bf88ed058a 0x4d439b8a150cba 0x211a085c34b0b1a)) (q (w 0xe6c1f4419d976a 0x1cdc54f866b0cd2 0x22d430b8961138a 0x25bc1a58427085a) (w 0x13d40ce884709e6 0x42e085896e833f 0x642aa80f111d9 0x1b1c359873d070a)))) (q (q (q (w 0x254c3a28699153e 0x1dfc4448049116a 0x1ac083810b0b6e 0x211c279896f0696) (w 0x660cf84f5033a 0x212035c4570305 0x645888945020e 0x254c45a80da8033)) (q (w 0x41e63c8c84810b 0xeca085c20d0eb1 0x1c240c1819d86d2 0x1d1434c86b30e7a) (w 0xc6e20f86ac833f 0x2b34481816b1201 0x194c2ba865d058a 0x18842c686130a02))) (q (q (w 0x14b413a811f0c32 0x12fc119800f043a 0xc6c0a184530232 0x27a4207416b8c3a) (w 0x1884280811f0c26 0x26c218dc2750466 0x138c4e14369824a 0x107c00780090a56)) (q (w 0xc6c30e816b82d6 0x50c0b5431b8c42 0x5ae18d86210c3a 0x2a62042c0851111) (w 0x24f406d431b8362 0x133c40c887f114a 0xe141c0824b00de 0x1be00481b10636)))))) (q (q (q (q (q (w 0x1bc155c4e10555 0x187427180090e06 0x1fdc00a84b70c26 0x5ac0a4841f0a4e) (w 0x2c64426406f8c42 0x107c00a852682d7 0x238c2bb880e8637 0x1c6c01b43e391da)) (q (w 0x2143a28a0f0aee 0x7cc2c28120806f 0x208c4038821103e 0x149c29683e3006e) (w 0x1fac3a28a0f0a02 0x1ab41ae8af306e6 0x6c4037841f0c3a 0xde31086190636))) (q (q (w 0x23ac480897912d5 0xde3098036810b 0xaaa0f9c41f0a55 0xdc0f9841f09a6) (w 0x218201bc41f0a4e 0x2ec442641f3882a 0x18642e042ab90fe 0xc6e03780370292)) (q (w 0x1ad40a1811f0375 0x1bc01b81490d32 0x6ee31085010c32 0x6d42de8ecd0fc9) (w 0x23fc44b89d103ea 0x219a1f1ca171206 0x3cc1f18901044e 0x2c1c0c1801b0376)))) (q (q (q (w 0x1d1409a87ad0d66 0x47c02484530636 0x184c31085010286 0x1bc01b81490c32) (w 0x21dc50b82ee8377 0x89e2c68875110e 0xf8c20fc2d3063d 0x23fc480808f03ea)) (q (w 0x1a643918689030e 0x6ba0c3c135160e 0x240443382a1071e 0xf8c5a588b1129e) (w 0x61c07980f502f6 0x4d438486b5160e 0x6a40c6831b0d32 0x186430982270376))) (q (q (w 0x1404037804908a6 0x5240a1811f0c42 0x149201bc61d006e 0xf45df406f897e) (w 0x179c13182ec82f7 0xa320c3c4071a46 0x34220c6c2a7010e 0x11b419541af90c6)) (q (w 0x1a8a0ddc2e90f52 0x1f445a4839b0692 0x89e1b9873318ee 0x902150cba3081d) (w 0xe4c44442418816 0x254c48183870d46 0x1441b7431b916a 0xf0c5db436d86da))))) (q (q (q (q (w 0xc543d643c39112 0x93435143158f0e 0x103e23f80a487c7 0x298c4f344d3812a) (w 0x2cfc47644e38a66 0x14a608084e48a4f 0x2e1a2cec4fb1055 0x280c21b45b78f02)) (q (w 0x4b40da466995de 0xee433987ad0122 0xddc44988e507b6 0x1fd21edc7450d66) (w 0x1d8c23b84610862 0x24420144318e8a 0x3b40ca44038306 0x2441ea84648cd7))) (q (q (w 0x151c1ff846288cb 0x60c05a840288c7 0x9ac07b40b58f5a 0x279c4c7809101ef) (w 0x14cc086440386ee 0x11ec23f80b48a8f 0x1d143f186b308ee 0xe2410a86fc816b)) (q (w 0x10dc0b189f3070e 0x1a2624b869888f7 0x1d3a34bccc50af9 0x12ac434469b84d6) (w 0x1a4c5428e708957 0x197c03987eb0ec6 0x113444d83730e8a 0xf4404c80590a02)))) (q (q (q (w 0x1c942ed84e903ae 0x1244224843f041e 0x128405380b108ea 0x10427c83cf00ee) (w 0x83e07f8b68814f 0x15f221fc4190b3d 0x13a2224c1cf039a 0x1634361459f8e4a)) (q (w 0x9d427a856e8d3f 0x6c40bd83ce8d43 0x62443086a117da 0x29dc227417b8052) (w 0x9d40bd868f0d4f 0xf261e4844e82f7 0x1aa600a8bed0ef2 0x334c68946c58eb6))) (q (q (w 0x147c22885f50c66 0xcc0188bc910d6 0x2d2c074800c8d8f 0x1b1c1e1860f0582) (w 0xcc01880ff10d6 0x114413b83730f72 0x1a643848bc90a3e 0x13ec134809f0c0a)) (q (w 0x274280814502f6 0x1aa4054807b053a 0x1de41e780770162 0x6c45f6803d0312) (w 0x18f463340318d8a 0x2f2428f84510062 0x2a405884fb0d52 0x6243bc83cf00ee)))))))) (q (q (q (q (q (q (w 0x1b140d88bed007a 0x2c440a886e68063 0xe8c1c2877910e2 0x394139800d0582) (w 0x2c4018894702e6 0x13ec1e7826900ee 0x1de4354817b0312 0x1b145f681b1007a)) (q (w 0x8ac139800c8063 0x2502019c0b102e6 0xc2c0bb417b9dca 0x3407280e9041e) (w 0x13ec07f82bf0582 0x1dc0c4803d0162 0x13d40d88779079e 0x54c0198d0c801b))) (q (q (w 0xb0c005800904e2 0x624054809d0162 0xce0d8877900ee 0x10ac22882770c15) (w 0x6a451d817b0c2e 0x176c1d4800d0066 0xc400580091792 0x27428080b1053a)) (q (w 0x62401e80a9013e 0x6c43bc83cf00ee 0x6c2004c58b09ea 0xc60cc800d89ea) (w 0x1ce2019caf71111 0x27e2dd8a09075a 0x233a0a9c6170dcd 0x187c37385010552)))) (q (q (q (w 0x11d404f817b0c2e 0x129c1e184fb04d2 0x2fb400484ef0362 0x4fc29140098d42) (w 0x333c0f0420f8982 0x1a9c3bc8009041e 0x3941d1420f8ef2 0x9de036831302e6)) (q (w 0xafe5f68419079d 0xf240b88307029d 0x78406f84c1146a 0x2fb40048189057e) (w 0x4fc0f0414f8ef2 0x1de4107814f0286 0x15bc27a813f8012 0x19640d2414f827e))) (q (q (w 0x4fe09f814f0af2 0x2a4056822d0089 0x53e1c689fa808b 0x226a0b8cb2b0795) (w 0xf342bc420f871a 0x232c23a850e845b 0x1a841e88605027e 0x241f286a102a6)) (q (w 0x2bc453a415387de 0x17dc35b80730266 0x232c30b86e7080e 0xf0c04f817b095a) (w 0x2fb427d8269071a 0x6c4253847509d2 0x14d204fcbed09de 0xe1402e8ae7053a))))) (q (q (q (q (w 0x6a402b816f067a 0x44c08080fb0222 0x1de409f8189013e 0x9a40a986051146) (w 0xf3c225841509f6 0x140202bc6a117da 0x12441e7409f8536 0x44602b8bed0362)) (q (w 0x126c0cc80d70349 0x1b7a02bc0570222 0x33c206bc3331a4e 0x39fc4e5829503d6) (w 0x2694199865d0ca6 0x1f6458385bb1412 0x1b9c2c685010786 0x18843098373026a))) (q (q (w 0x13d4134817b0c32 0x1f8c2b48aaa8223 0x5bc3a287f10a5a 0x37c26180d30b0a) (w 0x16c30c81e10dce 0x1dc08884ad09c2 0x228c465817b0796 0x13d427784f90ef2)) (q (w 0xc409f80090312 0x4441168bec8223 0x35c33d40318062 0xb2c1b283e90abe) (w 0xefc32484af058a 0x16142fc85fb01f2 0x1f2457986e70b8e 0x35e134865f06ba)))) (q (q (q (w 0x197c3fe860f0785 0x9a43f589af01ae 0x18140bd83730fb2 0x228c09f88cb0062) (w 0x8d206bc58b0d42 0x3ec1e341118d56 0x28241d68cd282a7 0x11442fa86030786)) (q (w 0x9a41b987b90836 0x158c3f78af4834b 0x21fc1c2811f018e 0x101c34085110a2e) (w 0x6241e781a50dce 0x5ec3a287e30012 0x12b40d8806d04d2 0x228c040805708d6))) (q (q (w 0x784302813f1196 0x24018858b02a6 0x14020d2c0d704ea 0xa7415d807b1352) (w 0x39408780b10152 0x44c054410f80da 0x6a4087816f00ba 0x78403681a50202)) (q (w 0x240c481b102f6 0x4fc040827500ae 0xc42c580d702a6 0x1e2018c58b09ea) (w 0x9a2018c03109e6 0x187404084fb041e 0xc409f86f51146 0x132425a40798a5a)))))) (q (q (q (q (w 0x2bcc28a85170bce 0x17d43a2835d0fc6 0x1b9c215840708a2 0x2cc00785a50872) (w 0x35e30288cb023e 0x1d8c3f184791409 0x6a2087c7451802 0x43c2808a4313f6)) (q (w 0x35c4dd84510802 0x9a4274860507a2 0x214c1c288a31196 0x13ec08f80d301a2) (w 0x1dc0b7817709ea 0x62427c83cb00f2 0x13bc07d8057027e 0x9d400680df0062))) (q (q (w 0x2bc415e8500801b 0x5dc02e8a5c80f3 0x6c43bc81890fce 0x1874107808081a3) (w 0xc402b80d10a5a 0x13ec134813f1146 0x2400681e100da 0x34627a81b10ef2)) (q (w 0x158a069c52d189d 0xd7452280d304ee 0x34e0d887790312 0x1b9c2fa829d0e5d) (w 0x20430b84510ac6 0x174302850101a6 0x1ec11080610132 0x232c451803100ae)))) (q (q (q (w 0x13bc27c83cb027e 0x78403684fb04d2 0x6c43bc8009001a 0x176068838509ea) (w 0x101c2fa80790c15 0x194373811f08a2 0x232c04086170626 0x18140d8877900da)) (q (w 0x1b4032845080f3 0x34a032c1b10ef2 0x1e44dd806502ce 0x2a4056811704e6) (w 0x3441c2805d0c3a 0x7841e5826900da 0x13ec3bc81b11146 0x3427a84ef09f2))) (q (q (w 0x15c09f80090312 0x399a006c58b0062 0x78402183f500c2 0x1ab459884c7089e) (w 0x6240a284bf00de 0x6c43bc8bed0012 0x37c0ad4031801a 0x240f0868d027a)) (q (w 0x10e3bc8bed001a 0x10c0a082530705 0xc6202bc00d0ef2 0x26a434c8723075a) (w 0x140403d817b03ea 0x1b434280690c2e 0x2ec1b10ef2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,18943649122957368540276134029824450600),(3,1805962143481282566),(4,1105953),(6,1523745),(8,98967590600843),(9,98967590600851),(10,15101305051),(12,131953945624688),(19,1121499123834839191),(20,120406120915058),(21,842269347316768798),(23,136903090692231),(24,123160000086049),(25,113648177709826064484073502),(26,71031291813405979613388946),(27,14698537099),(28,896319142465953906),(29,10551893420373096783894),(31,6752269527285920596103),(33,123154564268065),(34,515043508537341656271311437958),(35,1080984319642722416),(43,1058469069680689185),(44,6494024117452704669832),(45,64080706283422559432220811),(46,4766920915052768877145355794661409),(49,1080966727188471920),(53,86441184830811531334901786),(55,120960977158258),(56,507612241893141447603477659787),(57,123159932805150),(63,963203790936997240536834424849),(64,121510666289266),(66,96723216208175473514856480),(70,74962256289203565623631904),(73,7890052946971171092316472484290583),(79,792727004046802990),(80,58830449360938),(81,62126165450784),(82,542281209391555010140188172302),(83,20462985618267579332877781972294700867410990096444),(87,72544183235002222197948446),(90,156546506101198065766588267816342144671770),(91,7248511035),(98,981898530502271091),(99,1035928528602734689),(100,954879131560116373),(101,1035948321221533810),(102,131956093378672),(103,102816619323506),(106,8855491060922825105507),(108,15100739608),(109,6419917316307506421777),(110,10183021592041931055122),(112,136905304703000),(113,62129588371516),(116,55315034689386229911437448),(123,16321753051493542756696070),(124,109412029908202684592807978),(131,8195034411022887072626795648139296),(133,69822329095781459772366963),(134,66528171884636),(136,247613398103517349159771635746),(138,11806997156854105505824),(140,102816619053134),(141,74962256185607575356956704),(142,56826413324833400894414988),(144,940943845724080294948726726754),(145,66528171925607),(147,409870999954382877),(148,123705326968862),(154,420),(155,842269349062525062),(156,123698749366295),(165,11437526324480443850790),(166,195611453197918226425913270294),(167,63225878470682),(168,544998784414605372),(169,1035941174261735538),(171,1035952723966255218),(175,846779546565165170),(176,8634067138824910782578),(177,66524144861216),(180,7600900817820719300686),(181,11806618830841544179742),(184,116562327077014),(188,9150639005135377670199),(191,8634062628074497925258),(192,1288047087694594070),(193,1288047087694594062),(194,1288047087694561294),(195,60149737269758787654810196241998233606),(197,1040432681274695731),(198,1360130521329647633),(200,264949393471234821048244518918),(201,1787947744971800582),(202,1823976541990764550),(203,61964384938171274156474513),(204,10201727009),(205,436899746691670033),(206,792372901218956279758641651726),(207,2176931999320511864846),(208,1441184320109912089),(209,12214755382),(211,98416425255046),(212,12214255649),(213,123707273224246),(214,1121523313359118505),(215,517972787999858726),(216,15033565217),(218,1841990940500246534),(221,846779546632380530),(222,120408737988662),(223,80273610948643),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,111234457600773039487164461),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(240,1008886590141939745),(241,1121499123834855559),(242,837770147750010995),(243,614090803521065538154591576161),(244,194621209362531),(247,409860003831472142),(249,120410550648946),(253,1824012830304206920),(254,10847144907794660253702),(255,10847144912192706764806),(257,788223404620783751),(259,1747451636638908488),(261,824254950284402785),(264,1035923583082487942),(265,13577735949901133340775),(267,1612345298024603689),(268,7302553858654636807934968194465862),(270,8117553796211801292946),(272,8265073670418691309601),(273,100617193595030),(274,1974318),(275,14315218391732326776864),(276,1080977165501472815),(279,6751778579393078878234),(280,74962256262121486197055520),(281,12483526717),(282,1837523629186318408),(288,13355924648407215857675),(289,10994520702001000833034),(290,10994736874783114616842),(291,10994736881380184383498),(294,1751918947952836614),(298,1630365194696343594),(299,1695790),(300,115462613950599),(301,1121499123901980838),(308,136354475212833),(309,1769933346462318598),(310,508960089508675613),(311,842273745968218226),(312,842273745229897842),(316,1121499123834757255),(318,981886983817388059),(319,481918149437284378),(329,792729752825872427),(331,1012669108237898796818969673760),(332,7342531893376476957884493351698472),(336,1080966175620202543),(338,6288304630892586417713187142393894),(341,1008892083806928926),(342,299611716231585561064742584337),(344,55010072661427373574668305),(348,6457139642003507781767),(355,136904030511261),(358,9187320822454533054599),(359,124259512238194),(363,11289668611578937106450),(364,11289920813158069854226),(365,11289920815357093109778),(366,14942272545964605792262),(367,101167352160403),(368,508960090381312032),(369,8043618185727237677083),(370,132503701987442),(372,102816619585650),(373,15089702383366206349318),(374,17531121683048928624328710),(375,1017933924792713330),(376,66524480274457),(377,8855274856800871374880),(381,124255217016946),(384,1441184320109928477),(386,66524480462880),(388,75264487744095128089059443),(390,1116994974383554617),(391,8855491099951259574315),(394,18136064266755552825303066),(397,4868238852423188762918383685656586),(400,74961887160650264221007992),(401,255045873156951779398740230154),(402,8855419042361449373723),(406,113648177664763679998877726),(411,101712409255968),(415,842273747042017394),(416,1925166),(422,36574286196934320937377824),(423,614054529363309102598229131288),(424,824244503044833341),(426,1035930730914758803),(428,1693419988130259017),(429,130875075059018910893596686),(430,416),(431,34156102417216599887314958),(432,9150418327108396056727),(436,270248416054075421),(437,71952335094390630085134960507564015639),(438,1414163272303001611),(441,413),(443,10551947481160811274251),(455,11585073224685896048666),(456,62126165319697),(457,14351814606019314769930),(458,1657386792527716369),(459,62126366646289),(469,1035948324644380819),(471,1121523313090437255),(475,9187537015030137725082),(476,15089589791725851959306),(477,8264825944945488822298),(478,1121499123834781831),(481,16107044897),(482,109412029935226482185691215),(483,1035941174060408946),(485,14228750536),(486,15100780689),(487,1671321),(491,1468216364308684806),(493,450639494108667310295430193177),(494,69519949760660094558060586),(495,14698586266),(497,247603725516224686323537100806),(499,127243907139973097386860582),(502,1824012831176761416),(504,130872971697813208642543630),(505,927827290380279867),(507,8265132239754171080737),(508,9150639005139001606187),(509,131957033582760),(510,1711431637256331309),(511,8855419053355559501905),(513,47521746744197034613650580761506676754),(516,2040012),(518,3959881760),(519,542281209981927381692559122446),(520,555396320233986056471815510634630555992074),(526,1058466322848104562),(527,11437499269896189689875),(529,1053962173599563979),(530,1445740694684819470),(531,1843404),(532,102265050824736),(535,2332742054721878788405404268511246),(536,436892599731879950),(537,8486326530504804843567),(538,17780452830676257372643791779796344850),(539,1441218405239021600),(542,8782565638935489725668479102959648),(543,8080597252170094690443),(544,69520835506110756309753871),(545,1445717609303105568),(546,9150566911256583331915),(547,517976086736068650),(548,9150395788766475239538),(550,8707921661414691922035),(551,121510733349021),(557,8670893063630325391475),(559,15089887040847741313058),(560,1504246261309063182),(561,6774919089568719059797132448415758),(562,12322888955435275247623),(563,34156102444244794721402912),(564,3959816224),(565,1035943376841785478),(566,6936818045460558168178),(567,10201333784),(568,1053963273782313099),(573,3568541202006726980068712615176941253043683344),(574,411077715827796721407849408258558233034758),(580,120410684883144),(581,4169401053256681381920),(583,1837523630058872904),(585,6369444173129812637842476311650351),(586,10994750418568285085706),(587,1072086298937728802744458010638),(588,14942074387581001416719),(590,522476934429868064),(591,1080943079164477470),(592,72845344589573134576918664),(593,7600878292668978028559),(594,9150512881256066441231),(595,132505379938449),(596,842273747646120104),(597,1117024659453141020),(600,14351832620417824284678),(601,1522266157712302098),(604,14295916658),(605,4169432579004030115872),(606,8634112156672665083962),(607,14698569842),(610,1117024661197971568),(613,517946396431867929),(614,297140067983796383705364447264),(615,9150666050926625734753),(616,15052993577442286829597),(617,542281209981927381693565763615),(618,124259109585010),(619,72544035498868367010684970),(620,6899911046515666370695),(621,8634112118189757710366),(622,222846737750257574251306500102),(623,8855473083357954695207),(625,29319808793396580555415566),(626,136349642858526),(627,25841274978329),(629,123150671282206),(638,1013393482733314071),(639,132506251927705),(640,1425454),(641,34456525915544701768908806),(643,824256598410469415),(645,26391433527310),(649,1053962164874338334),(650,1558296054712582170),(651,1558295504352788506),(652,120406859235442),(653,6899902034917157068915),(654,571983612963129055019895357466),(656,2176968032515577339926),(659,8855274924974552252467),(660,1116993323035729950),(663,1825612476385536330874805383479311),(664,960749673774033640112840310822),(670,1022662088029581465168818470943),(672,1008909131271200861),(674,936862531476611143),(675,544998784078979163),(676,1032514536947242088814227193882),(680,8634112154473641828406),(681,1116992767172804638),(682,846779546564911218),(683,2028471242300489109506482273075206),(684,104580717400684026562592794),(685,145657469609199642671983077534381105168402),(688,136122750940485778154724214206602305159174),(690,916150591327488634579128811570),(691,91277847448039477437923375),(694,123709823328401),(696,193520556802080),(697,1585320401323032608),(698,124258908258418),(699,12987016787981905428497),(701,61146921975065661993044060364001869858),(702,1117016964482875506),(703,134155586650226),(704,1012721392360838498943123038222),(707,247611886318976968973818789919),(708,15053083657681976754216),(710,15705358563),(711,1117005965138223182),(712,1859759),(713,98967590625448),(718,16710352920),(719,981893580485443699),(720,986388934044049522),(721,123709756661963),(723,990912325082046578),(724,193132550029904561722414415878),(727,14905446625006609326090),(729,6752206421909246836767),(730,1080990362527227960),(731,1855545175393820704),(736,8634112174819372351602),(737,6752310067930112245898),(738,1117015867520909344),(739,1630431714076123171),(740,13282160193960348811304),(741,15054128486197920129056),(742,13282196226605859799080),(743,2213820975621899239441),(744,1657386792527667271),(745,95662813470735),(746,828762948696621190),(747,63145347798261896322271409214503411743),(748,355810211233259546),(750,1116992767105695774),(759,6510018589),(760,986391134678147211),(761,544988885185650719),(766,486439341250707488),(767,53332421509152),(768,3689560502618242146321),(770,123159127375905),(771,284755528844340787814806577166),(772,100063678767134),(773,131957302050988),(774,131957301944492),(785,277330306866150144393750110242),(787,18136064199188913963876374),(788,65894058065251029718655002),(790,409868250168680467),(791,2434171436923296868801944423374882),(795,70730646958599258543751206),(796,32989040082969),(797,8043600154838469697559),(800,950359589014364275),(801,435578046205519662110949182453532078579718),(802,1116994972370288697),(807,981897980947316763),(808,143617366974359995321851920390),(809,134155586912370),(810,277331515939561726011110653986),(811,134154512908402),(812,123709756219537),(813,9150666053128802877545),(817,1414180314733232159),(820,36574249064727902658232346),(821,122404993754203550075928582),(822,52174531574135881641439197620817240110),(823,1121520564580032626),(824,30226724577590380878692386),(825,17594266599438),(828,2028481148238765635681188743208983),(831,1085466478256726161),(832,104576031409769848825667615),(834,61057211016662830317445259),(836,30224916589484681816432654),(838,842271545871089778),(839,15101304989),(840,2066251526631850164238),(843,1117025210820083826),(844,432),(845,1472695771055865862),(846,4169446096401391386672),(847,9150639029330808291442),(848,1843233),(849,14315123789751604543522),(850,2312442301262406305528384630046738),(853,15089887040847405711394),(854,120410080493682),(855,3221487645),(856,69521277926230652866912298),(857,3514655),(858,3547451),(859,34156102421726247030218812),(860,1017928977057505394),(862,14499591230488700059682),(864,100617461899378),(865,1117016966630621298),(869,8670811988389457387634),(870,3318043),(873,842273746773524594),(879,1117015865104793657),(880,3547423),(881,8121114680),(882,14794739135668052885538),(883,128657893703713),(884,3187043),(885,2957639),(887,3186983),(891,3186987),(894,2271877479334687806636249575604240),(895,2213825487468602114080),(896,8154253602084701175944),(898,1121511768218574962),(899,24181431311148993462222862),(900,3547439),(902,544997683828817952),(903,7711459685072970612876),(904,3186995),(907,3350835),(908,67706745768906410875945021),(909,123157516910649),(910,30790016974870),(911,1008906378196467744),(912,10551803340134145040406),(913,3547447),(915,69520134538887693346340978),(916,8080516178031825715357),(917,8265123183072328810526),(918,129361814882669232803545114),(920,96723216235197071279128608),(926,3547457),(928,481935193209561117),(929,3285329),(930,428),(931,3318099),(934,80273610948709),(937,103366643605651),(938,1360149213027319846),(939,80273610948638),(940,6863013045421294633075),(942,9150666024530091565088),(943,74962256181103973447884832),(944,3481935),(945,3514703),(946,116562259992721),(948,1035908187906162790),(949,6936818044912748806259),(950,136904298438801),(951,75264487744095128156168307),(953,1630365194696540234),(954,6714970653592272502815),(955,16926990841650492131721238),(956,15033663521),(958,648584874647511056),(959,1080944184179867760),(962,424),(963,32989308665882),(964,101711335620639),(966,1116972981198831736),(967,1053968771340189810),(970,134155586986098),(971,11806997150253545947166),(979,1080930438875078768),(981,1080977166776803358),(982,17594266632214),(984,72544183262030423676157994),(985,277331515939561726010775109666),(987,1053922586415644778),(989,66528037625881),(990,247724370401951767),(991,544997684231667760),(992,1099002566443196530),(993,1058466873409683661),(995,1080992568462647392),(996,3416435),(997,3449203),(998,6510313504),(999,6510215200),(1000,4026925088),(1001,842274297670320242),(1002,16443146355),(1006,193520556703775),(1007,3959832618),(1008,1062978718233084019),(1009,3514715),(1010,517972787932479526),(1011,8265132240304329556001),(1014,931005871798895180185370263648),(1015,136351656124446),(1016,63779392733266),(1018,53332488618016),(1020,7785513052),(1021,53330005327897),(1022,66528239034471),(1023,10551785325185745502233),(1024,1117024661197946937),(1025,1121520564311597170),(1026,157786428899360),(1030,127007687368839),(1042,1117024656701653048),(1044,6491148534273734228532374280716320),(1048,1017933924591100018),(1060,69521278336081311319507059),(1063,9150602976892342558834),(1064,74960300722629581623836786),(1072,120960977551474),(1080,8670960626971792859293),(1093,842273747041992818),(1095,120406858940439),(1096,824241204979908742),(1098,2150183024433192946639856491315210),(1100,837749804301860922),(1101,66528171753532),(1103,927821796849270862),(1105,123157785034785),(1107,936862535235256395),(1109,463901001343385614),(1116,846779546565034098),(1119,6899902032168378056819),(1123,62129588420650),(1124,481918149437308975),(1125,123159932780577),(1126,896341132625904374340834295882),(1127,62129588273200),(1128,97019654687312215718232095),(1129,116010826260627),(1130,62126366777376),(1131,1058466319492538482),(1132,136351186878542),(1154,8670956105778502656114),(1163,136354610167922),(1172,11142617126028152455182),(1196,60152435166997779535108069646391926880),(1201,8634062628074497851506),(1204,136904902000664),(1206,1843224),(1208,517946396499173398),(1210,70729761325728686972256298),(1212,1441218405171912736),(1213,196819561537571),(1215,517973337956999210),(1216,114856808354500720858873915),(1217,3383583),(1218,3357573164581626568726),(1219,15348200029416728420384),(1220,9150621011627119288416),(1221,1414189110826254383),(1222,96723216136065094663987232),(1223,10551947470165694996502),(1224,12415631392),(1226,4464634540573118095392),(1227,26391433527334),(1228,8264979067335235330075),(1229,70730646877534465519370282),(1230,136901480038553),(1232,3383599),(1233,131951059410974),(1234,1693419988130340967),(1236,463901001410535438),(1237,11031603344631304355874),(1238,173180866887740),(1240,32989308600346),(1241,10551893412126692425745),(1243,3383611),(1244,6789108968389117878408),(1246,594245071879327059109264850984),(1247,3481959),(1248,252227419736555537),(1249,569508639874179046496250413171),(1250,8121024568),(1251,1058466873409683663),(1252,131957099700254),(1253,108203325485551235583762470),(1254,409860004838113311),(1257,11142297321521979711530),(1258,63779392602162),(1259,1441214006924009504),(1260,544997681010171936),(1261,1022419930287661190),(1262,355801964828901393),(1263,14508844018487257410486286),(1265,101167352135703),(1268,62126433886240),(1269,11142315338119512449038),(1270,8855364996965891448886),(1271,8855446074959296151584),(1272,282280554095039643588122443794),(1273,1396182408629731366),(1274,175925820325936),(1275,136355885252793),(1277,517946946456313882),(1278,172627285393434),(1279,14508844018487257410519054),(1282,1008919572671488015),(1283,7600878297069910605872),(1284,66528037625912),(1285,11437499272096421175334),(1287,3514721),(1288,2892097),(1290,3449143),(1292,1080977167783157775),(1293,707150362641645626),(1294,3383643),(1296,63779258589276),(1297,3416379),(1300,1008886590141939808),(1302,6509821981),(1304,3481903),(1307,3383607),(1308,522470889263431712),(1310,62128917176352),(1312,409860003831472150),(1314,3416445),(1317,891425033308082321392344514600),(1319,29922832695026112912244742),(1320,2213825487468333629454),(1321,3383631),(1322,123707272880182),(1323,981897974974750798),(1327,134150821666930),(1328,3991996744684384869592982791661288652735299618),(1330,128653330300989),(1332,13208413754460270542886),(1333,767611684168065468537604784168),(1334,1053905541636317214),(1335,126454307012669),(1336,8634112177563386011744),(1337,1396146123604959254),(1338,1892398),(1340,1441278881935360032),(1341,15200626076826045120544),(1343,842274297670213779),(1344,3481969),(1345,123159933321309),(1348,8855274878243026100282),(1351,10551803340134145040398),(1352,1693419988063158328),(1357,1666430276538884178),(1358,8634062628076712738963),(1359,4026990624),(1363,2213861508018545573910),(1364,6510305312),(1365,136347294523422),(1367,11142315338119445266446),(1368,1117021357562339383),(1369,2213825487468602064910),(1371,1666398390298755122),(1373,13651113095330943262770),(1376,2213875027614258954266),(1377,321),(1379,113259361722383),(1380,13208332681418425950255),(1382,4280058989255642726426),(1386,981897974974627872),(1389,960756330244685100811729256480),(1390,355810211233259542),(1391,262473513392673069347169959946),(1393,52174349017582079009859655311515041832),(1394,1116993324847669278),(1396,1058469622188712090),(1397,3481963),(1399,11585073225236054728730),(1401,3416427),(1404,131951865233469),(1406,131951059410991),(1407,1711429987989159996),(1408,932356183070220359),(1410,1657386792460615727),(1411,3449191),(1412,123313975794438577060413468),(1413,14094229639),(1416,131956428636193),(1417,481917599077490714),(1420,1441214006319906845),(1423,1080964526017429616),(1425,8855446063958139985952),(1429,14094508182),(1430,6899911046515867697290),(1432,120410617782426),(1436,9150638968851158327395),(1438,927843788289327131),(1441,175925618802717),(1443,23879015370781403396653070),(1444,3758489632),(1446,127007687565462),(1448,30789479899153),(1450,13577312604388663763017),(1452,13577312604388730871887),(1455,1585320400450560032),(1457,369),(1458,8486484114704213336096),(1461,63779258589244),(1467,1842027227269890082),(1469,2312442300355490579888528234397719),(1470,12765628834200219279389),(1472,109413756493959),(1474,2312474499490454489182211777249312),(1475,1585329197751590944),(1477,8486331036855090659496),(1479,13208413754460270772294),(1494,1085491220019650705),(1496,53331682918429),(1502,936862535504150543),(1505,1666430276203339874),(1513,12322780866295170981919),(1514,1630361895557636173),(1517,1801502528748806162),(1518,175933739171872),(1520,13318999609771288756258),(1522,1378133375638200343),(1524,508965588275159088),(1526,15033630753),(1527,13577884630810639073310),(1530,14020070494803673833564),(1532,1058466873409495179),(1533,136355885252797),(1536,409871001766641678),(1546,1657386792259280913),(1551,13651113095329265180691),(1555,247605539200129040543652315146),(1557,175925820325920),(1559,175925820260384),(1566,203417369329699),(1569,12322934001327489499150),(1573,1666395090622799925),(1577,15089945614031377539106),(1578,13208413748962376736809),(1584,1657386792527921199),(1593,136351656902713),(1595,175929981050912),(1596,1711543786435682336),(1597,14315123789751940145186),(1601,1441184319908610073),(1602,14905419600110645796898),(1603,102816485294234),(1613,136904230830104),(1630,8634062630277010899082),(1631,100617260753031),(1640,12987016787981905813536),(1641,13577348635934797389872),(1642,13577348635934797389871),(1643,1085466478122246174),(1644,12064621012759039246370),(1648,12765628834750780792858),(1649,990912328639144093),(1661,927841582420713487),(1662,28723388447),(1666,102265051635847),(1668,13208386729564038815782),(1671,75264635363083714307678375),(1677,100615447625752),(1683,101167352135833),(1692,247606446115881703097323814922),(1693,1116992770998689846),(1697,819751347033055286),(1699,990912328102273181),(1700,1058466323049701515),(1702,101167352037511),(1707,102816686727315),(1710,120410617364555),(1723,1053941280395296874),(1725,927840490828922958),(1726,8486430115490425069607),(1730,8265123242997524987979),(1733,1008905284121591904),(1736,69518842685763405895426071),(1738,1035926881885814886),(1744,1441214007192444960),(1758,747805852612901954708832616486),(1761,1040432681274515591),(1772,53330340937759),(1775,1711431636585504828),(1777,10884029392041627942946),(1779,891425031574052344718489354278),(1787,11585037196439035723823),(1790,1010267275345448851108805279782),(1791,487304290122605574901487157182466651111458),(1792,103916131229862),(1794,86441553765684210439553055),(1796,101167352037399),(1799,1116992773615460380),(1807,113260167282749),(1816,828762946549137542),(1818,8855419025868774957083),(1827,129357276573792385525563407),(1828,101167351930931),(1830,11806997156850347401248),(1842,16949685320931284633034605010952142854),(1848,1080992567254687822),(1849,1117005969499996217),(1850,1080962878159519856),(1853,1053962166686457949),(1855,108203104088588605979025455),(1857,8855491099955487432747),(1859,927843781712404495),(1864,981883686357368922),(1865,1080949679992873053),(1866,114856808354500720858873916),(1869,8486448143090188738710),(1872,124806851911818),(1882,56825417187140971892138077),(1891,842273747645841542),(1899,1414162721943052317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2562325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1402e841b079d 0x6a41298bed00ae 0x1de402181410d96 0x11441e74057801a) (w 0x2403482210102 0x1b40a08031001e 0x2fb400687790086 0xaa41af405d8362)) (q (w 0x2c44305805d08ea 0x140402b86e71196 0xe84302807b0d0a 0x1a411080810fce) (w 0x504018800f0012 0x340d8804300da 0xb04058405d8ef2 0x44020805d094e))) (q (q (w 0xfdc1d0839f01ce 0x1a411080810fce 0xc45f680090312 0x1b40068141001e) (w 0x1760d887790086 0x196072839f02d9 0x2541c280730d39 0x20420387070fce)) (q (w 0x1c3c07387650c0a 0xa7416084751622 0x4402080590152 0x92c127805f0a02) (w 0x1b9c01888cb046e 0x6c4036806500ae 0x2fb43bc80430282 0x1c3a034c189001a)))) (q (q (q (w 0x2a4211876501ce 0xf641e540798082 0x1c404080e700b6 0x441d0817302da) (w 0x1a402e806100f2 0x504036805700ca 0x340c480310086 0xc60d8877917da)) (q (w 0x7840a0824b0701 0x62403a83a1023a 0x1de45f6800d0012 0xe0400640438362) (w 0x40411180a680af 0x1de41c281b10312 0xc45f684fb04d2 0x17616084a080b7))) (q (q (w 0x17d42a3871b0dc5 0x1b9c21f844d1196 0x16c02e8b1102a2 0x13e427d83cf04d2) (w 0x50400780310312 0x2fb402180110082 0x1de400683850362 0x1de40a0806500ae)) (q (w 0x3e0c4800d17da 0xb0423a88cf1621 0x16437380a9053a 0x104007825300be) (w 0x6240a080650022 0x6c43bc8bed001a 0x8ac380400f8086 0x5bc00980411372))))) (q (q (q (q (w 0x78409e80df00ca 0x340048189001e 0x10c0d8877917da 0x2403b83ce8013) (w 0x1a845f687790362 0x360ed84488013 0x2492007c2a90d11 0x259c0048011947a)) (q (w 0xc604882ea8027 0x1f92020c12d0f59 0x28200ec01d003e 0x3212021c05100a6) (w 0x924280405785ba 0x16e1c6863880b3 0x176370803b0a01 0x1bca02fca1114f1))) (q (q (w 0x26644964061832a 0x1a61d3866c80cb 0x2582038c0cd0efd 0x1f3a03cc923147a) (w 0x31ec11340a7890e 0x2b60ca8c848153 0x288c1b987331051 0x34646a80b186ba)) (q (w 0x34e0e181c10521 0xb8206bc38d0999 0x1eac15540df80e6 0x43e6f18a6a81cf) (w 0xa3a089cc7718f5 0x140208bc291061e 0x115c28a411d8a3a 0xd2c0d0413f8fea)))) (q (q (q (w 0x23ec33c88da82b7 0x60c299813e82cf 0x7fa09fc7450d66 0x17243308387132a) (w 0x1e9411a8c7b0de2 0x840da824d04d6 0x59c47c416d8546 0x5be1e6881082cf)) (q (w 0x5de478838d15dd 0x14720bdc8e515bd 0x1c5ed41a181d6 0x338431684c9000f) (w 0x69604284070d02 0x261433183330315 0x62e4c786d91446 0x62a0d8c38d0cd1))) (q (q (w 0x62e099838d0342 0x23d4495897911bd 0x241c18686e28343 0x7860c5850083b7) (w 0x126438a420f939a 0xcf4206422185b2 0x8ae2ec8a748447 0x246c49b8a3d1259)) (q (w 0x7840998628845b 0x249c52b82e083c3 0x27bc0f0822c8493 0x11fc2ff41e18c22) (w 0x92e47a88f91206 0x4fa13ac3930d45 0x4fe09987450fc6 0x4fc49581b111bd)))))) (q (q (q (q (q (w 0x18440f0824b0266 0x22c15985608363 0xe2407a81ef02c6 0x251416886690eee) (w 0x1b7c452893d1292 0x4cc0d8891d11c6 0x8b40f086110496 0x2b7453a41b18c22)) (q (w 0x5f40078a7483c3 0x23d4481822b03c2 0x78630888fb112e 0x2b1a116c1330455) (w 0xfcc30f8501079a 0x1a640f7873d14f2 0x18440f0822d124e 0xe3453c41b18362))) (q (q (w 0x1cf449b88f703c3 0x25e4470424b8d32 0x18440d8824a84ef 0x1cf40f041b18c3a) (w 0x1c3447c41e18d32 0x1c3214ac907061a 0x240d842ab867a 0x249c192822a8363)) (q (w 0x8b448342bb8c22 0x314c113422d9256 0x31dc0f487910dd2 0x23ec48084070ee6) (w 0x169411585c70266 0x7a630b86990e7a 0x2bcc0f4820f11e9 0x6c415d835d045a)))) (q (q (q (w 0x1820f4c6110496 0x1a9438e8a6b01ea 0x101c15782b30c5a 0x24040b1843713b2) (w 0x23ec48388db061a 0x1b841bb87230e7a 0xd7457985c70d32 0x7bc04881a480c3)) (q (w 0xddc2e380610266 0x1f8c34c86e10e7a 0x1861ae8af30e8a 0x1cf447b82771275) (w 0x6820d2c1e90d32 0x1a6439e81a500c2 0x169415d861703d2 0x18c2030c61d0362))) (q (q (w 0x1820d2c5970b32 0x14fc2b940618012 0x1aac2e541b188ee 0x321452841e98686) (w 0x83e1a3834303fe 0x30ac39d8a0f0b95 0x9ac0ca86f1041e 0x83e1c680ef0772)) (q (w 0xb2c116c1e9069d 0x12c408984688497 0x254047891f113a 0x9ae1c9807e8227) (w 0x91612281950df5 0x307a13bc4810f9d 0x8d43d680bd0cc2 0x1a8c35584b1049a))))) (q (q (q (q (w 0x23c04483890f92 0xd141a48485090e 0x1f3c00789e906ba 0xacc08742bb8146) (w 0x1582087c389070e 0xabc159808b0122 0x14ba15ec5870ce6 0x10fc24442bf85a6)) (q (w 0x30aa160c1430a4a 0xb0e399878103d2 0x23c443682d11dad 0x268414642d9920e) (w 0xfe404a82a90b6e 0x1404495894912de 0x259c0b68aae860f 0x4bc09582a912a6))) (q (q (w 0x2d7c0cf80d30862 0x169404a822b15ba 0xdcc3c086990e12 0x227415d892682db) (w 0x3a0b6c16d123e 0x24f44a2822b940a 0xc1c4f7816d114a 0x184430b861f0a02)) (q (w 0x165c2cc8b5882db 0x43e08784368577 0x147440280eb0e41 0xc2e1c681250a86) (w 0x7fa0b6c00902d9 0x23c24c847d0de6 0x10d2187c19f0fa2 0xd241a2830f1cca)))) (q (q (q (w 0x18740b6430f847a 0x184430f830682db 0xc1e30e861704d2 0x4941c583150601) (w 0x1ba180c3730e66 0x1f343d6852d023e 0xc4e25f8b4d01d6 0xd7e47c8a2d10ad)) (q (w 0x15c430f805d0f15 0x146403780eb0a5a 0x142425f880d1436 0x1840b6835f11ea) (w 0x3a1c53a405d91f2 0x254154849686bf 0x73c36143658a02 0x5860b085a708e2))) (q (q (w 0x874547852d1009 0x29423f80cd10d2 0xaa456040a5812a 0x2cf41f98927047a) (w 0x26020e7c0a5124a 0x1e0c3708a450076 0x2cac07585710f16 0x73c0b0852d089e)) (q (w 0x187c28084bf101a 0x1740b680610c2e 0x47c28c41618c22 0x277c4ff821d81d6) (w 0x29d4502823d0552 0x18440b08943128a 0x5b430b806100ba 0xa944f9405d8012))))))) (q (q (q (q (q (q (w 0x1bf42e582150e2e 0xe641328a0f142a 0x376467e813504ee 0x225c47d862502c6) (w 0xc1c18688db11ea 0x586140816d00ba 0x61210ac5f30379 0x8540b0426581ea)) (q (w 0x174183816d00c2 0x2b7410e85d882c3 0x140410a821d91ea 0xc1c0b6806102c2) (w 0x1b7c206416180ba 0x58602e816111f2 0x854186870d1205 0x174183816d00c2))) (q (q (w 0x160c120421582c2 0xe1c0ea82ef032a 0xacc07a80f315e6 0xaf41ae8a9f055e) (w 0x238c36f89450b0e 0x23e4452893d123a 0x1840b082151286 0x2402e816d0c2e)) (q (w 0x36e06d881080bb 0x5860e087551169 0x1eb202ec61d00b9 0x6d2018c6730062) (w 0xc601880f501e6 0x25bc0b6c095001d 0x7064ad88bd1256 0x225c4818e87001d)))) (q (q (q (w 0x12c463d421591f6 0x60c0ce80d3054b 0x61408987ac860f 0x1d1435983730e66) (w 0xe8e46a8a188227 0x30ac1878021155d 0x4ac154895312ce 0xe8c0c1819d01a6)) (q (w 0x14040e082150226 0x1acc38486110c3e 0xdcc3a286990e66 0x2430b83110b4a) (w 0xc0425141138c3a 0x31cc7078a8f0cb2 0x1d1454f86b3061a 0x8cc089805d00c2))) (q (q (w 0x225c15f88f4833b 0x25c438e86730f5a 0x31cc27e82bf82aa 0x14240ce8a5509fe) (w 0x676089805d00c2 0xb66119815105b1 0x5e419e8139057d 0x1cc404282d914aa)) (q (w 0xdcc34c87330d6a 0x185c0308509033a 0xb6a0cec11300ba 0x1c4453581fd0006) (w 0xe6c15986a30dde 0x58c21b8b8518ee 0x241c46d830d043a 0x1842d288fb112e))))) (q (q (q (q (w 0x1cc409a8a15033a 0x44c30883730e66 0xbdc05d855a8007 0x3b5c39088e51126) (w 0x383c10d81250602 0x1acc1198a9f0fa2 0x18634c86b50e8a 0x5e419e81390a41)) (q (w 0x21400180610356 0x18441b987330e62 0xe089805d0c2e 0xa02ec5a310c1) (w 0xcf40bc40038c3a 0x2400141139002 0x5e60f280c68007 0x1ac44cd419d8a02))) (q (q (w 0x8761c5836883fb 0x234c15fc3331411 0xb660f2846b1092 0x4cc258892f0d45) (w 0x12c4045818285b7 0x2a7c1c386a30726 0x1a415782b301ea 0x79c4788587057a)) (q (w 0x256c49581c10a02 0x1acc4b78907117a 0x1a634c86b50e8a 0x4bc0958c8301ed) (w 0x2b7450c85d9060e 0x31c00b81790a02 0x1acc1b987330622 0x249c34c87090e8a)))) (q (q (q (w 0xc6a0bcc953116a 0xe240f889b3025e 0x10dc2908a0b08f6 0x23447688010a4e) (w 0x22d44a9896102f2 0x1acc1b98733124e 0xc09a8a150e8a 0x24f4452822a82f3)) (q (w 0x79e66c83d68383 0x58c19e89d9021d 0x252c45688e905a2 0x28541b9873312c2) (w 0xa74149410f826a 0x117428086350bda 0x1ee448e81c108b2 0x23da0f8c07b06e6))) (q (q (w 0x1954349422b9552 0x29142eb8662860f 0x1ccc39a89b7143a 0x48c47f430f871a) (w 0xc6e48381239206 0x2354280862100d1 0x23540ce406992de 0xc6c034861902f2)) (q (w 0x5e62ef860f0006 0x2a7c08787fd1001 0x1a40bc865f071a 0x183c2ef80030636) (w 0x2b8c724883c80d3 0xacc19983450696 0x11a454f88e30d6a 0x16ec1c689950d32)))))) (q (q (q (q (q (w 0x25044a28b230cbe 0x1a447c893d1292 0x1a600185df0c1e 0x1fd42fc82ad0919) (w 0xfb42e58227021a 0x1c5438b87110e86 0xc440ed41798e26 0x30c0bc82d7033b)) (q (w 0x1f2c63b83590c92 0x189439e8a0f0fb2 0x1d143f88373026a 0x12f418d86990cbe) (w 0x225c483890111fe 0x92c324417991f6 0x76e45e895b07fa 0x92e11d85fb0bd1))) (q (q (w 0x76c0f48667069d 0x10d20edc8bd12b6 0x4bc09582cb0646 0x14041fc827f1192) (w 0xab64b588bd12b6 0x1f2c18881db11b1 0xe3454f821b026a 0x9ac37e41db88d2)) (q (w 0x5dc19a812f0d46 0xab414081db11e2 0x1ad4579821b0496 0x2a7c3598a0f0fd6) (w 0x161434c835d08d2 0x25944b5874506e6 0xe34312895b117a 0x5de001806902f2)))) (q (q (q (w 0x14fc1a28349060d 0x11a43e68a9f0fd6 0x76e458838d06e6 0x4bc09581c507c5) (w 0x1854280827f1192 0x1a4c2cc826703b6 0x2a7c3f583450692 0x31c00b837308d2)) (q (w 0x442135c38d0c4a 0x23a4472889306b2 0xcf41a2834907fa 0x1f643f5853f0a76) (w 0xdcc3e68a9f03b6 0x197c135865f071a 0x1a40bc862502ee 0x2d5424741778006))) (q (q (w 0x2bfc0edc2970bee 0x22f44b2896b12de 0xdcc3f587b912b6 0xc1e1a6896684d7) (w 0x5444b083591379 0x14fc29d8267060e 0x197c63b87cd0d26 0x11a4615821b04d6)) (q (w 0x1ccc3ec87eb071a 0xc0bc817706e6 0x1324088417780d2 0xd641fe821b17aa) (w 0x2bcc54f889b18ee 0x1fc439987d90fd6 0xdcc1ae838d08d2 0x24f44a489410cbe))))) (q (q (q (q (w 0x29c44a188f9114a 0x1a6001806902ee 0x44611d82670bd1 0x190c0ca807d0305) (w 0x1bf403f80ef01da 0x91203ec1d50d46 0x974026801b05aa 0x2a3c76b81c3050a)) (q (w 0x1d14359821d0e42 0x1f203fc6990d6a 0xd3a03ec21b0686 0x21b41888125071e) (w 0x1f442584ff00c2 0x2bcc08882ad0502 0x86c35987330d6a 0x161434c835d153e))) (q (q (w 0xe34234874506e6 0x22f44b2890712d6 0x1894034800312b6 0x17ec37240618c1e) (w 0xb5c11987130d26 0x191419e834909fe 0x30c371889711f6 0x1fac3e58c770c92)) (q (w 0xdcc09a87f10e66 0x44632f8901097a 0xe3454f834b12d9 0x1a430780610222) (w 0x23541a040618006 0x16aa088c96f120e 0x199411a85bd0ba2 0x38c5b5829717aa)))) (q (q (q (w 0x4444b585f70b0a 0x2a044df8aeb0436 0xe343c28469153e 0x22f44b2890712de) (w 0x392457140e392b6 0x22d43d9411191aa 0x1fc25581ab0222 0xccc10d86990d6a)) (q (w 0x166454f8345067a 0x1a4c133889b0876 0x197c1c683730fd6 0x26f203fc46901c6) (w 0x16143f883590992 0x36403f85f712c2 0xd2c349843b04ce 0x1f643f5821b068a))) (q (q (w 0xdcc2348a9f1136 0x38c091838d0cbe 0x186001806100d2 0x156a034c0ef0cd5) (w 0x1eb43c380bb0596 0x38e105832e80ff 0x1464088c105018d 0xacc15785608247)) (q (w 0x3a6a0bbc5870116 0x22620bcc4bf057e 0xdc25f80cb04b2 0x9640e682ce8197) (w 0x82e4188037097e 0x7362ba84710399 0xbdc15782b30009 0x1ccc3318c2f1b42)))))))) (q (q (q (q (q (q (q (w 0x189c36c89831446 0x4cc1c68985131e 0x876359872c800b 0x3ac10e8e050681) (w 0xc44307896f000a 0x4cc1c6895b0bbe 0x1603089071276 0x8764788315153d)) (q (w 0x87400286191255 0x241c1c6893b0266 0x172c00b81b4800b 0x185406d421d818e) (w 0x36e44b88fb175a 0x19406d82150681 0x4c40968781043a 0x23ec44b88f706e6))) (q (q (w 0x4b6229808104fa 0x87441d84f500c9 0xdcc54f87810696 0x4bc09588a1125e) (w 0x4b6096838d0266 0x4b609686190c9d 0x140210ec5d90681 0x4b410e409d813a)) (q (w 0x8760018061000a 0x8ba11dc61911e9 0x87411d8245871a 0x1840028003025a) (w 0x7540fc82dc825b 0x183c19282b3170a 0x225c47f88f70736 0x25e419e843711f6)))) (q (q (q (w 0x1ccc63b82e302c6 0xacc481421d86e6 0x8cc1cd86a309fe 0x58c21b839309fa) (w 0x225c47b88db02ce 0xdcc3998c7711f6 0x26c41a4817a82cf 0xe342348c2b12f2)) (q (w 0x177c2ec808b02ce 0x1eb41b9873318ee 0x184002821d0306 0xc09687450d66) (w 0x1430c81a0800b 0x1609683730e66 0x5ba096c39b0fa1 0xc942fb8cd3056a))) (q (q (w 0x2aa4032868f01b6 0x23dc47f890704fa 0x36e1b987b91202 0x18b428b8537000d) (w 0x1f8c045840719c2 0x1d1435981830036 0x84c48140078f5a 0x36c00388f50c26)) (q (w 0x23dc48083730f72 0xc44b890711fe 0x140206dc061000a 0x31c0718017015a) (w 0x20ec08084f500ca 0x2a7c19983450696 0x24ec450892f08d2 0xe34099812f0256))))) (q (q (q (q (w 0xc06d838d045e 0xb8c099898c815b 0x16a420188e081c7 0x71405d804d0036) (w 0x26c40c1827f062a 0x38c15887ad0f0e 0xe346158c730212 0x2143a286b301b6)) (q (w 0x2b400283730e66 0x19142a58428800b 0x1464091810111f2 0x1408f890700de) (w 0x1632042c00300c2 0x3a1c48b85010c36 0x2b625f85190196 0x12641268c85044d))) (q (q (w 0xdcc3998c770112 0x60c07580ac8197 0x1d1435980850f5a 0x216001800500c2) (w 0x1e342a684210d3d 0xbc423740ad90da 0x40408280ad0246 0x168428c86ad00de)) (q (w 0x1a4a056c11f097e 0x2b206dc59b0b32 0x140308003024a 0x8b2056c085071a) (w 0x30bc17b821b04ba 0x288c399878106de 0x2a9c31386d91306 0x22f44ad838d0302)))) (q (q (q (w 0x140404a8b4681c7 0x1634430861b0802 0x245c682844f07a2 0x14642358b2b09d2) (w 0xc4422980e301d6 0x197451c40e3897e 0x10744e38a5f0a5a 0x82c12c858d0f1a)) (q (w 0xe34071892b006e 0x55c16740e3897e 0x426511836f058a 0x24aa091c4531d35) (w 0x3ac00a812300ba 0x1b6461581810666 0x38c4a481090e6a 0x27c202ec4bf071a))) (q (q (w 0xd1405d825d01b6 0x1e1c4d8821b0fd6 0x11a41b98a9f0f5a 0x2b41c6831100ba) (w 0x140308003010a 0x19cc05f852e80bb 0x225c2ae81550e3a 0x5447a80eb11b6)) (q (w 0x2cc42c6841d07be 0x12fc177851900de 0x18400285090006 0x1eb408f805d061a) (w 0x21842a78856810b 0xf3c47c84170bde 0x214078883509ea 0x18400182ef0b1a)))))) (q (q (q (q (q (w 0x17418688db000a 0x3fc07d878c810b 0x383c08f88d70a32 0xc044bc83150b1a) (w 0xe3454f81bd05de 0x2a7c63983730e66 0x1402e8085071a 0xe004800300c2)) (q (w 0x125a002c4ed094d 0x2d202ec70901a6 0xc9449388b512a6 0x6c0bb406187fe) (w 0x251447182bd03de 0x229449e891d125a 0x2d8c15d408591f2 0x62c2e98606815b))) (q (q (w 0x2d623f8903071a 0x295c1c6830f14f1 0x2d4071c92711ea 0x234428040b587fe) (w 0x25141c6818b14f2 0x3ee47c891d125a 0xd92084c2b30769 0x14cc2b9878b0c3e)) (q (w 0x23ec44b88f71206 0x138c0c585d28247 0x283c3ee4125926e 0x4941c68a790e76) (w 0x38c48d41238246 0x2d607d80b50246 0x1ad447a82d10cc5 0xffc030869908fe)))) (q (q (q (w 0x53c476406193da 0x23da071c3251206 0x27ec0d140fb8bfe 0xcd416d41238266) (w 0x2a7c15982af01ea 0x23844fd8587057a 0x2b41c681231142 0xe3409140ad81f6)) (q (w 0x38c07d80ad1236 0x184405a808500c2 0x21654488f480c3 0xffc042813f0491) (w 0x2d619c8108815b 0x17fa071c09104c9 0x35c49a40ad815a 0x228400186750c2e))) (q (q (w 0x2b447b8937125e 0x250a056c61100c2 0x251430b80fb81ae 0x2b447c88a5127a) (w 0xc33a861100c2 0x2b61a982de80c3 0x7a4084c4fb1075 0x2abc16583228247)) (q (w 0x90409580951bee 0x1614125807f0a02 0x86c30789350c2a 0x2bcc1c684691856) (w 0xd7439987090d6a 0x24cc47b83730d32 0x246c49788a100c2 0x4ac19141259552))))) (q (q (q (q (w 0x40c1e34133825e 0x24bc45081228207 0x7dc17585ca8247 0x260c4d08183155e) (w 0x1e2c0918c2b0e66 0x2acc151829f087a 0x18542808095047a 0x24bc45089330622)) (q (w 0x24d447b838d1236 0xc03081250c1e 0xffc3e740619552 0x18603081239552) (w 0x23e2092c67501ad 0x1860308065048a 0x23dc470805b0211 0x42603080031552))) (q (q (w 0x22c1c9836b1855 0x1a6452081ef0e66 0x24b403288e306e6 0x23e4452893d123a) (w 0x1f12030c0610212 0x14041548b05092e 0xd7c44b88fb0c3e 0x21448186171202)) (q (w 0x8cc02f40658c22 0x17e296844f19a2 0x3340388b1f0215 0x3b6076820e819b) (w 0xa7c01d89830585 0x12455980ed0546 0x3a0c0668847071a 0x169418888b512a6)))) (q (q (q (w 0x1e2c5c340cd812a 0xaa425d859700ba 0x13ec04a80cd08fe 0xc30b861f0a02) (w 0x336308806500c2 0x184406681e1124d 0xc2c28040cd80ca 0xb1c02f8869039e)) (q (w 0x17e0018617097e 0x1c4207809514e9 0x2034308805f08e2 0xc27b8617097e) (w 0x17e0308065019a 0x227430880d7124d 0x185c02f8925123e 0xc33a8065019a))) (q (q (w 0x7ac1dc8dfc80bf 0x10c27d8759106a 0xa8c3078901097a 0x176456e849701d6) (w 0xeac30a85011d0e 0x225c47d86250cea 0x23fc09a8b070d32 0x253c32140658006)) (q (w 0x5c0f580f7155e 0xa7c06989c30eb2 0x4bc09580eb0546 0x2b740cf87330e12) (w 0x2541b986990bb2 0xeac30a860f0a02 0x18402f80650622 0x21604287ce80cb))))))) (q (q (q (q (q (q (w 0xf4c10f82ff1379 0x30ac29d824b0c8e 0x16143f281af08d2 0x1f2c1b9873312ce) (w 0x7ac3e68a3d026a 0x11ac3ac861b095a 0xeac218867301d6 0x12c438540cd83ca)) (q (w 0x92c117821b056e 0x16141c684691856 0xdcc39988b512ce 0x24430d8277147a) (w 0xd745798281019a 0x17c032808500f2 0x3bc32140cd80c2 0xa8c14f8953108e))) (q (q (w 0x2b74069819f0552 0x140427d80950bb2 0x1a643998709019a 0x194042800306e6) (w 0x2abc165813280cb 0xe3449288c9010b 0x67c0c1829f0c1e 0x1c243a286b311ea)) (q (w 0x248c30a85010d32 0xb2c15240cd923e 0x11a414287df1362 0x1404066808f071a) (w 0x227447a891f0c2a 0xd9c4c8832a819b 0x11ac256864d058a 0x1acc339818301d6)))) (q (q (q (w 0x3b609a87cb0e8a 0xe5c117812b0b51 0x1614076801d071a 0x227c024861b124a) (w 0x23d4491828103ca 0x4261d58927113a 0x190c0ea866b0f59 0x2241a383870712)) (q (w 0x28c4f48839011e 0x42428084fb001e 0x227448f80610006 0x249c47a83730e66) (w 0x19602f8065019a 0x33625f8b310811 0x149459882c70ab9 0xdba084c4bf09da))) (q (q (w 0xb1432e811f135a 0x42e2ba86530a4a 0x240c1c685b30211 0x1840328615147a) (w 0x1a0c197413f8006 0x734082814f9616 0x260c3c085710a5a 0x1e54066811f0306)) (q (w 0x103c481860f0b1a 0x55e04a84bf0206 0x16342ba82c513f9 0x2f4a0b3c4bf0c1e) (w 0x153c1e888610802 0x50c58f840909d2 0x288c3b08167014a 0x47c0c186d90dba))))) (q (q (q (q (w 0x25425f840f019a 0xc09f850102ae 0x296030806500be 0xdc411e860f1249) (w 0x4fe47a86d91446 0x2ac20b867f0f1d 0xb42a7807710c2 0x11ac27481711a0a)) (q (w 0x6040c180eb00f6 0x173c40a84a7027e 0x14041c680cd023e 0x1c1427688f50c2a) (w 0x291474a402d897e 0x61444f86d911ae 0x1bc07581050a5a 0x1de08f8b3d0a32))) (q (q (w 0xb142808591059d 0x288c399836f1b42 0x1dc0c186d91306 0x1de47a838d124e) (w 0x2b32055c11f0211 0x42c32e82c50a5a 0x163473887950aea 0x53c32b4109897e)) (q (w 0xdbc07582c508d6 0x1ccc35989b70302 0x186c2808da11c8e 0xe3403b80ab0212) (w 0x12fc081802d124e 0x19405288f50006 0x250a016c06100be 0x27ac08f885f076e)))) (q (q (q (w 0x28141548183151e 0x260c4d0861f0a02 0x25141c68a790e66 0x23e403080030c22) (w 0x1f464d405f805a 0x24f445288f90502 0x2146fb40658c4a 0x92c0328501140a)) (q (w 0x183c4a18a7100fe 0xe342348c2b0436 0xdcc399893d114a 0x1c243a286b311f2) (w 0x1964a086990d6a 0x8dc32e8d0f0535 0x111c349829d0666 0x1f1c1c684691856))) (q (q (w 0x250c53880ed00f6 0x5b428081e50c36 0x24f44528065128a 0xdcc3f58733123a) (w 0x25041ae8af311f2 0x17e001802d00be 0x24f4452812511f1 0x18444a286171286)) (q (w 0x8f4307894280cb 0x60c36c8a2306e2 0xe3450280cd023e 0x18402f86150a02) (w 0x1de01688f90006 0x69c19380990525 0x3a6c40c843d020a 0xccc14e82b5055e)))))) (q (q (q (q (q (w 0x1a4c24e85fd0fe6 0xb3c085865d0a5a 0x186c2c687c70f2a 0x12fc4a2893d0622) (w 0x368203ec8f9071a 0x140450280cd084a 0x19447c838d00fa 0xb402f8077128a)) (q (w 0x14c2016c0610006 0x1dd456e82a30126 0x140474381f51156 0x236c30784bd0c2a) (w 0x19d444b88ff11ea 0x17e09a8b070c4a 0x2b6a032c94f0161 0x253c208838d0a76))) (q (q (w 0x8f43ef407792be 0xc41c9807700fb 0x4bc06981a305a2 0x14042ec8add012a) (w 0x1fac39985090c2a 0x1c243a2876306e6 0x183c216805f0d32 0xc627b84ed0796)) (q (w 0x1de26584fb1071 0x184402f803111be 0xc601680610006 0xdcc2c385b712a5) (w 0x5dc175818280bf 0x1fe3a286b301c6 0x27ba042c02d0345 0x4ac1f140938062)))) (q (q (q (w 0xdb419c833504ba 0xe3461587df13f6 0x1ccc45a895300be 0x38c34c86b506e6) (w 0x17e16887450d66 0x70c0e388c71161 0x24c51e805e8133 0xc6018808500bf)) (q (w 0x214018807711e9 0x17c0d140318006 0x11a405a81da80bf 0x227449380d105c2) (w 0x17c491891f11ea 0xdcc3dc87330346 0x1de02d80e080bf 0x25a042caa91265))) (q (q (w 0x1aec2478cd10aee 0x17aa049c193036a 0x24bc049804f009a 0x1e042fb8aa916aa) (w 0xd7457983730f72 0x24e3a286b30306 0x7e4339801f14d1 0x7e09a8b0701ea)) (q (w 0x2ec17c82210305 0x2c4c13f87ad0d66 0xfac1eb40978e8a 0x3cc34d83d6814b) (w 0xb240c840ab81ea 0x19cc18f808f05a6 0x140a058c135142a 0xbbc11540ed85ee))))) (q (q (q (q (w 0xc7c076831c8213 0x12e02581f5011e 0x14412e81950b5d 0x3d40be88ab1352) (w 0x14c621405181e6 0x612029c08b0306 0x1b8439181810096 0x22e3d5872a8097)) (q (w 0x248c495865f1575 0x21ec51e888881db 0x4ae2ff88e0824b 0x19342568d5d0141) (w 0x1402097c1350f96 0x944280413f8402 0x53e10485008287 0x8420abc24f0a01))) (q (q (w 0xa0439341678502 0x5de28d850082e3 0x14020bdc2030a01 0x350c280417d997e) (w 0x62e1408b8a8303 0x14020d0c28106a9 0x2cb428041a78b86 0x18e0318500838f)) (q (w 0x14020e6c2811539 0xac28041cf8be2 0x76e19085008057 0x14020f2c2811251) (w 0xae42804137826e 0x7e638c850083df 0x2a7a100c2d90a01 0x21dc3f7838d0012)))) (q (q (q (w 0x2252101c0030622 0x23fc4d489d3009a 0x16543244209912e 0xcd4104420b8b36) (w 0xbcc15489e9016a 0xdcc39988fb1206 0x2222104c6990e12 0x37c43f420f91aa)) (q (w 0x846045887e81bf 0x273449b421380c2 0x83c43b421b91aa 0x82446a8076841f) (w 0x242ef82030682 0x27d203bc6170c1e 0x1cf439186b50926 0x88c0ce4203871a))) (q (q (w 0xc443b419d911a 0x876451820991f2 0x88643f89cd1259 0x20d2111c22b11f1) (w 0x21fa113c33b0a0a 0x1324584422b824a 0x2dc03f864d080a 0x251448e8a71119a)) (q (w 0x17c18088a50f8e 0x14241ae8af30622 0x4d43e582d10416 0x19410e822b00ee) (w 0x17e03b8257043a 0x2402f82570425 0x1fe087896480bf 0x309a05bc3991a71))))))))) (q (q (q (q (q (q (q (q (w 0x2a7c3e88335055e 0x111c3b98055016e 0x12f44808903016a 0xdcc39988fb11fe) (w 0x15603b835d15e6 0x36206ac0d512c1 0xc555410f80b6 0x1614279807e8427)) (q (w 0xe343cb407f8622 0x84c282810e843b 0x1f2c032807f0c92 0xb4402f8077026a) (w 0x282a02ac00900aa 0x23240fa8567074e 0x11cc47a405f85a2 0x100422e847500f6))) (q (q (w 0x1dcc582811707a2 0x240448181f51592 0xdcc3dc88ff097a 0x4d458386990e12) (w 0x15403b835d15e6 0x1dc46a896680cb 0x1f203fc06500aa 0x2403f407d85a2)) (q (w 0x15602a806500fa 0x19602a861d0411 0x19403fc4f30005 0x29d402a406590ee) (w 0x43e0e1816080ab 0x45e2fb839b0af5 0xb4410580d112cd 0xb444c581350f96)))) (q (q (q (w 0x15434c86b500ca 0x19c202ac00900ee 0x19d426687cd014e 0x23ec44b88f9052a) (w 0xad40b7823280cb 0x1944838163086e 0x24041b98733016a 0xe42068c31100ee)) (q (w 0x240c1e68811044e 0xdcc39980b500ca 0x19d426682330622 0x240c47d889701a2) (w 0x21dc03b890100aa 0xe6c3dc857a80cb 0x28c4f48373066a 0x1182068c9d90552))) (q (q (w 0xe5404384830bc6 0x240324087831a 0x1ccc0898c2a80cb 0x19403b831106e6) (w 0x21a20b0c0090227 0x18ac3e7416f945a 0x11a433a80990c5e 0xe341b987eb01b6)) (q (w 0xe3454f833501c2 0x19402d805502c2 0x3ec4a2409980ee 0x15404c88a5127a) (w 0x58433a807700ca 0x26608985050012 0x2114423882d01ad 0x2641c6805b01b6))))) (q (q (q (q (w 0x44c33a83730fd6 0x2403b805500ca 0x16e18885c080ab 0x274a032cbe10b99) (w 0x25a204cc239053e 0x1a64391870900be 0xc0ce405f8676 0x36e112805481af)) (q (w 0xec45a4839914c1 0x4d458383730e66 0x44e19c8dfe81f7 0x7d404c80fb066a) (w 0x23ec48084bd11fe 0x1c2402a8625112e 0x1dc09a8b070d32 0x257c02f820282c3))) (q (q (w 0x19d406d816100fa 0x2403b869901ae 0x1634188810880bf 0x1f647c807700be) (w 0xc741cc82a316f5 0x1ccc1d88b490632 0x35e34c872306e6 0x20d403e85050619)) (q (w 0x7d404c80d70676 0x23ec48088ff01b6 0x1c2402f8311112e 0x177203ec0770d32) (w 0x16a084c3110006 0xb6a02dc07700be 0x22845578315011e 0x2aa40fa887d126a)))) (q (q (q (w 0x1c2402d822116ca 0xa8c14f838d0d32 0x30ac19a80db08d2 0x1f403b83730e66) (w 0x1f4279810880b7 0x15202dc00900b6 0x21da02ac05b0c22 0x238202dc88901be)) (q (w 0x268c5f7405f8e3e 0x23b203bc8890b76 0x15446d81a911aa 0xc107407d84ae) (w 0x37e004825701b7 0x1d52084c4750a89 0x37a0b0c0a30a0e 0x184c03e40df8c26))) (q (q (w 0x63627980de80fb 0x111c059808f0321 0x12f444c800f042e 0x2c1c47d890111fe) (w 0x28c4f482fd026a 0x1c2408788d504ae 0x95c10782570d32 0x37c01780710c32)) (q (w 0x7ea0cec03700fa 0x2d5424281d50cca 0x85c29982390ff2 0x17dc58289e905fa) (w 0x12f417988f7088e 0x23ec480890311fe 0x1c24583821b021e 0x1a6409a8b230f72)))))) (q (q (q (q (q (w 0x16c12b861906e6 0xe24099405b833a 0x8f404b8997070e 0x6fc3a682a913d2) (w 0x1c43db88990ed2 0xbc02a80371062 0x25e2c6825701be 0x95c04b821b0445)) (q (w 0x83c02d861900fa 0xbf408b405b84ae 0x25e01b807080fb 0x240c6861d00b5) (w 0x6f4030405b8c26 0xc447140df90ea 0x45e02d805510ea 0x45c02d802d0455))) (q (q (w 0x16c02a80de822f 0xaa42218c2e81bf 0x21dc43d888910fe 0xd0408b80df005a) (w 0x16c016413380b6 0x16320c6c11701be 0x42c08f8ea1023a 0xe3425f806f08e2)) (q (w 0xe34233852d00e6 0x222443f88871392 0x4cc0c6887710f6 0x37e08b80df00b6) (w 0x37e06f818d041d 0x2952085ca2d10b5 0x1d6208bc0df00aa 0x221c0d781eb0756)))) (q (q (q (w 0x221444685bb0682 0x16c08b80031112 0x221444681170402 0x476001888900b6) (w 0x56c099c3cd1099 0x3054403811d1a36 0xdcc2dd87330f72 0x223443b887b1112)) (q (w 0xc02d80df110a 0x45e06f84f3022e 0x6f208ec4f301bd 0x1394206418d80aa) (w 0x22340bc8101033b 0x16c0c6800310ee 0x5e606f84f3022e 0x37c0bc807f1109))) (q (q (w 0x5e403f888882f3 0x56c06c407f81be 0x2041e6856d109a 0x1a6439e887700b6) (w 0x16ec5408c15100e 0x223443d88890f0a 0x45c02d80df0006 0xa03fc11d00fe)) (q (w 0x1fe03f8885023a 0x85443b408181b6 0x67c10e40db80b6 0x1db457e8ac701b6) (w 0xdcc399807f01be 0x2132040c05b0102 0x6941f9838b02da 0x43c06d82a913d2))))) (q (q (q (q (w 0x2a0451880810542 0x1fe03f805b0f0a 0x211a040c129100d 0x78443b41178696) (w 0x47603f80031112 0x36a03fca7500fd 0x36e03f82a908d2 0x2864150876d06b5)) (q (w 0x36c02d86991112 0x1fe06f807f023a 0x36e07e814f065d 0xf3a03fc00900fd) (w 0x3f40748cd70942 0x13fc43f80c7007a 0xc43a888d00fe 0x184403f403d80aa))) (q (q (w 0x67443b403d807a 0x67201ec03d0006 0xc43b803d0366 0x120400184ea807b) (w 0x21ec03f84ff10fe 0xc01e880700b6 0xf42728c2a807b 0xc43b83730e66)) (q (w 0x1fe112807e807b 0x21fc5af84d10f99 0xa7c40386ab0252 0x283c1a28349054e) (w 0x22343a28a9f0fa2 0x21dc1c5888110de 0x139402d800310f6 0xf4426838b153e)))) (q (q (q (w 0x24001807f10ee 0x238c01881bc8007 0x16c02a802d00c2 0xb42798002805b) (w 0x30ac14f81e8805b 0x139c507873308d2 0x21bc43b874506e6 0x167402d887b1102)) (q (w 0x21fc001802d00fe 0x2400184f3005a 0xb60638a288007 0xa018c10b1239) (w 0x64001403d86c6 0x15622389648033 0x25ac32d8ab11521 0x16e1b987d911d6))) (q (q (w 0x186223826d1245 0x2ec405084570b01 0x249c44480d50b96 0x18447688b512a6) (w 0x1a6437083730f02 0x1fe02a896e80c3 0x23a44a580b50ce1 0x29c2238bf502a2)) (q (w 0x31e1b987eb0e66 0x37e06a87a70fe1 0x32f42568c3d018e 0x1f2c03084ab028a) (w 0xc02d807f026a 0x25043e3897e80c3 0x31c0048060818f 0x8dc0ab825700b6))))))) (q (q (q (q (q (q (w 0xe7425540618006 0x5441c28381028a 0x3a6001805b00c2 0x25240a2826d0955) (w 0x3a40ed82691256 0x2be2074c00300c2 0xf0c21b88bf028a 0x3a4476804712de)) (q (w 0xdcc399806104ae 0x2192023c0030682 0x186223892304da 0xe0c0bb86411979) (w 0x2212074c003190e 0x250a085c889088e 0xe7c00140c7818e 0x4a61298002823b))) (q (q (w 0xa0a1c1430005 0x524001415b8d1a 0x51e0a380028293 0xa0a2c1450005) (w 0x504001417986f2 0x4f609e80028283 0xa0c6c37d0005 0xdfc001419d8702)) (q (w 0x6ce1c18002833f 0x91a0dfc37b0005 0xf416b41e1807a 0x80601e824283f7) (w 0xa09dc03d0275 0x164001420385d2 0x55e0ab800280b3 0xa104c2e70005)))) (q (q (q (w 0xe84001420f86ea 0x85653f80028427 0xa10dc6b90005 0x2fe4001421d8da6) (w 0x5c60b880028443 0xa111c66f0005 0xf4176417782ee 0x8b601e8be4844f)) (q (w 0xa117cce30005 0x352400142338952 0x8f63e080028477 0xa0afc15f0005) (w 0xf46de42418fa6 0x91626c80028487 0xa123c03d09b9 0x355c00141a18342))) (q (q (w 0x92e42780028493 0xa127c8510005 0x5a4001425188b6 0x94e4ed800282d3) (w 0xa132c5550005 0x222c00142679a8e 0x71e0e3800284d3 0xa135c76b0005)) (q (w 0x18c00142778e52 0x9f645c800280c7 0xa0e6c1cd0005 0xb94001427f8ea6) (w 0x46608c80028503 0xa0e7c1cf0005 0x9e400141ad835a 0x96e12d800284f3))))) (q (q (q (q (w 0xa013c0270005 0x11b4001426f84de 0xa5645f80028527 0xa14bc5410005) (w 0xe4001427184e2 0xae01580028073 0x194214dc9050005 0x484001429d807a)) (q (w 0x76e0ed80028243 0x125209bc1370005 0x21c400142a1807a 0x78e0f18002854b) (w 0xa156cec70005 0xef400142b1859a 0xad619f80028567 0xa01ac0350005))) (q (q (w 0x33c00141f983f2 0x61e01e8186819f 0x142001c1bb0005 0xf43524051807a) (w 0x12e01e804a8377 0x35a05bc03d016d 0x444b3403d807a 0x4612b83411286)) (q (w 0x3344200852d04cd 0x1842fb899b0bd6 0x1e1457583730f02 0x1fd4123806a80c3) (w 0x99c097852d05a6 0x38c2848155028a 0x102c20086990dc2 0xce437e406b8142)))) (q (q (q (w 0x4545a18c790336 0x17ec03588691d26 0x249c4b080d512fe 0x18447688b512a6) (w 0x42c1b987eb0e66 0x8dc1a08011018e 0x1f42008c00904ae 0x1932035c25d04be)) (q (w 0x3cc05d80bd0aa2 0x1340358226818f 0x238c27d83ba80d7 0x219c136892481af) (w 0x42c03580608217 0x60c00d814501ae 0x1eb406386990dc2 0x4d43e580e9023e))) (q (q (w 0x1ae0b7894480c3 0x1ac03080e710fd 0x4412b80e9028a 0x460048341008e) (w 0x258a023c25512d5 0x245a030c2cf02f2 0x28f4018406b897e 0x47c0a284fb0776)) (q (w 0x640de806b019a 0x95c00883410b1a 0x161403c40118012 0x5f425682c50c9a) (w 0x1f2c2678157197a 0x5e40be40cd826a 0x12b454d896a81af 0x55c65e80cd02fa)))))) (q (q (q (q (q (w 0x35c09a87cb099e 0x55c2c68061099e 0xb140bc812e819b 0x29c431b81eb034e) (w 0x1844a18157046e 0x163412b80cd1312 0x55c00880630682 0x4444c8832e80c3)) (q (w 0x3360ed819d070a 0x1ec04e8183093d 0x27a04ec6990dc2 0x1ccc04ec09d17ba) (w 0xccc6a640d786e6 0x53c066811f01ae 0x1eec07b40cd899e 0x60c33980b90086))) (q (q (w 0x2e3c0f5802503e2 0x250c4c48a711396 0x21fc4a48941114a 0x1b844df8aeb019a) (w 0x18c18886990f0a 0x9410182ce804b 0x442c6806104ae 0x4fc12d40258682)) (q (w 0x2b42c9406186ae 0x18402c82b1026e 0x38c2056c011004a 0xe140be87570f12) (w 0x6340d981cf028e 0x96a066c011015a 0xe1454f83330612 0xccc04e40e7833a)))) (q (q (q (w 0x52415681c7029e 0xdcc39980e7023e 0x940668027015a 0x53c0f7409d8022) (w 0x28a440c82b3019b 0x73c08f814713ba 0x33440c40e78366 0x47c0a489dd055a)) (q (w 0x2bac07382330242 0x29c41b987850fd6 0x27443f891d1286 0x95c030834100c6) (w 0x2760088025015a 0x9cc0a78271013d 0x200c0e783a503b2 0x274101883102be))) (q (q (w 0x9403080ad04ee 0x2400883410b1a 0x1b7c54f4011844a 0x154469d8646804b) (w 0x27e59c8964813b 0xb43c640ad8cbe 0x54421b88ec805b 0x7f42fb84c4819b)) (q (w 0x8dc12b80e780b6 0x3b207bc0110682 0xe140df82c50b6e 0x1cf41b980cd098a) (w 0x76c09a87cb0d32 0x95c004834100b6 0x3dc12b805b12b2 0x441a0878515d6))))) (q (q (q (q (w 0x2d41818a4e81db 0x9400f83770c5a 0x1cf44a0894911c6 0x4aa07bc6990dc2) (w 0x11144b5410b93da 0x42c15580471256 0x2bac11b80ed0032 0x95c00881430f0a)) (q (w 0xc1408540478012 0xe140ed82570022 0x11e0048047033a 0x3b611b81430f61) (w 0x240ce83850049 0x4412b804701da 0x24dc07c8926804b 0x58c43a404792c2))) (q (q (w 0x45612f83b281db 0x134063822704ba 0x39c3d6818301ea 0x1f2c1a0808b0216) (w 0x1a6409a873d0dc2 0x95c012811f0022 0x16ec4bd809281cf 0x3d40798785137e)) (q (w 0x22f404941218f5a 0x1eb407a80f30242 0x22c08580850026 0x4407383410032) (w 0x2412b8025023e 0xabc07b81868027 0x2bac1da83770fda 0x18b439e86e10fb2)))) (q (q (q (w 0xdcc3c2801f0dbe 0x238c4a18d850d32 0x24b44a08949128a 0x95c0048341123a) (w 0x4e008801310fe 0xe4c055879f0431 0x963168186803f 0x97410386f70401)) (q (w 0x17dc5f4853b16aa 0x6c46688053088e 0x24bc49b8933126a 0x1e0434c86e11236) (w 0x1d143b183730f72 0x39e738899a8127 0x3de00882570245 0x3da085ca3d1235))) (q (q (w 0x2dc26640f78012 0x18b40c38a710f62 0x24746c2837701c6 0x1b8457580b504ae) (w 0x250c34c87850e7a 0x238c00986750682 0x229449e887f128a 0x2400880f7125a)) (q (w 0x42c0314013844a 0x38e088859e816f 0x26fc2c28b8f07a2 0x133c00580630f0a) (w 0x14c012407980f2 0x1e4495809f080e 0x1d143b186990dc2 0x5c031878515d6)))))))) (q (q (q (q (q (q (w 0x3342012c0b7099e 0x22c01289251cf6 0x2403183730f02 0xd040098011044a) (w 0xf54600402584ae 0x18b41bb81870122 0x29c46c2891d0012 0x21fc4a0892d1286)) (q (w 0x1e143708aeb004a 0x441a082570d32 0xb45fd8264804b 0x114c26a817d0206) (w 0x9408c8203047a 0x9600983410b1a 0x14e02c82b1026d 0x9c3d6811f0365))) (q (q (w 0x2aa4049402781d6 0xd0412b80110116 0x1614232818680f3 0x89403c408b880e) (w 0x2bac1bb808a80f3 0x18b43c286b30ec6 0x250c6c2891d0e8a 0x1e443f8941125a)) (q (w 0x441a082570012 0x2a0c2a4898680f3 0x57c15a811f070a 0x40c256805304d2) (w 0x441a0858d0436 0x894031811908a6 0x14e009802500f2 0x7e413482970d6d)))) (q (q (q (w 0x5f4256805903b2 0x88c10d8d8b0206 0x24b41a0858d1286 0x80c030801100a6) (w 0x894031811908a6 0x24009802500f2 0x47410985928023 0x1824019401384ee)) (q (w 0x50c0bf8136804b 0xcc1a080e88067 0x67a029c25702ee 0x1fc06683851536) (w 0x1f2c1b9873300b6 0x32f42568225026a 0x2c14a82370286 0x2e0bb825700a6))) (q (q (w 0x56008801500dd 0x111c443400b8016 0x111c49a4053910a 0x11a02cc9371266) (w 0x8dc02d81fd0bee 0x11e1a0878515d6 0x221c43d80f910f9 0x8940234061910a)) (q (w 0x672023c00b04ae 0x16c066806f870a 0x76c1a083730e66 0x25d2023c225008e) (w 0xe741d940798302 0x2232048c1ab10aa 0x1e4470409381da 0x2de5fd857e80f3))))) (q (q (q (q (w 0x13f438e40cd841e 0x1e400884f518e6 0x12e4066819f058a 0x95c11b8019122e) (w 0x2c02381430b1a 0x11c0578886808f 0x50c11b800b04ae 0x2df446f4047844a)) (q (w 0x23840d588eb10aa 0x1d143f1830500f3 0x95c008819d070a 0x76c00583410aa6) (w 0x2e023819d070a 0x11e47583dd11d9 0x2222057c1390f59 0x111c40f405380a6))) (q (q (w 0x14a074c8231042 0x89407bc047015e 0x2c11b811f0022 0x10dc25240f98286) (w 0x60c27e8659070a 0x23ac0a888ec8207 0xe14081810b91e2 0x5643ff80dc8207)) (q (w 0x97c130810b02ba 0x13412682270d7e 0x9ac17a80f70386 0x1eb4063801b0206) (w 0x1ccc08f80110306 0x1d1435983730d9e 0xd0412b81350f96 0x2c0a284ab01f2)))) (q (q (q (w 0x96012888c81bb 0x8941b987d901ba 0x44057807881bb 0x1d143f1800b023e) (w 0x37412b834100f3 0x8941b987d9004a 0x2465618090804b 0x941a0858d00d5)) (q (w 0x2de05b818c815f 0xd0412b80af00f1 0x194c32e832c80f3 0x21f42898517095a) (w 0x89400c807910f6 0x1d143f1858d004a 0x47c05783730fb2 0x2e12b83410016))) (q (q (w 0x2214446802b00ed 0x13cc004800a804b 0x13cc008400b8022 0x387c31c88388057) (w 0x39d41e28d7a80ef 0x1e67488d951aee 0xccc1a58d2708dd 0x2be0df8385153e)) (q (w 0xb1432680ad13a9 0xcc65e817d095a 0x5409a87cb02ae 0x13d423740158016) (w 0x6741c28a9f0696 0x15ac004801503b6 0x561a082570022 0xe4425583cd01d1)))))) (q (q (w 0x4140e383331686 0x14c00480630022 0x2c1a086990e7a 0x209c504881e8067) (w 0x29940458a6e815b 0x2a7c1c880ad079a 0x4dc05982490666 0x1d8c57583770066)) (w 0x39c3a287850d66 0x95c008805900a6 0x8dc00a80630682 0xce005800902ae)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,103366442541170),(2,136905372606609),(3,282282671080404618486969786394),(4,33),(5,15436529710),(6,1116972981198831730),(7,34155843964615892427595790),(8,15436873774),(9,986392234525261981),(10,1117019166123180078),(12,16107061360),(14,517972787932028935),(15,32702437332454480851705722888155690388986840408074),(18,911198831170347113474901155870),(19,9187302800907787567135),(20,120406120915058),(21,16711991342),(22,74961887327287846869483654),(23,136903090692231),(24,1008919576698273824),(25,74962256289184322291654702),(26,8670798477591716356242),(27,14698537099),(28,109413688991858),(29,10551893420373096783894),(30,2312442299751138332531257260654624),(31,6752269527285920596103),(32,409845160357314579),(33,58830448975883),(34,515043508537341656271311437958),(35,72544183289032224123830314),(37,1072090532207275337998464704534),(40,262474420197709230964178378775),(42,74961886858876100012761130),(43,2028466281170160629202035841130502),(45,74962256307231158273204330),(46,130869909538296972857040910),(47,1008926175512674336),(48,896339319089546946716262285342),(49,131953677172782),(50,2434166482744992814041768730624034),(52,14942015839136175546378),(53,136354610241650),(55,11409768509),(56,1080984316354281584),(57,123159932805150),(59,7600761203478323716128),(60,60152435166997779313693083276523405427),(62,7464223873909345674024313214599202),(63,74962256289156282127835178),(64,123705326026768),(66,1035947767908540448),(67,911224825362320089969479507985),(70,74962256289203565623631904),(72,1013409975340761120),(73,1116992766367498270),(75,1080984320984793200),(76,11142315362309238022189),(78,916150591106109664907825397814),(79,9150639029324633497699),(80,58830449360938),(81,62126165450784),(82,1468231208118312966),(83,62128917127200),(84,117270269065073420851757088),(85,193140409412957761349448032266),(87,55314924053956132512464928),(88,156547669236452464418905822690118446866454),(90,1441214006856851488),(91,9150602990635902648434),(98,981898530502271091),(99,916146359717950851494646571027),(100,954879131560116373),(101,2454419164255842100553733996929030),(102,9150602990636640854130),(103,12282126450),(104,34156139360230597164548128),(105,166029410197518),(106,8855491124144945102947),(107,594262604329243202902183641114),(108,15100739608),(109,828762947018874926),(111,72544183288998689019658322),(112,136905304703000),(113,569518311834178815936879812705),(118,819721655856398366),(125,163354147403327258089368422175683916349472),(131,8195034411022887072626795648139296),(132,932323193627697223),(134,66528171884636),(135,166042362306595),(137,3991996744684384869592982976155753736374108194),(138,1441178272057876512),(139,1080947481573720121),(140,12281856078),(141,74962256185607575356956704),(142,12685058205),(146,1080977166776401950),(147,409870999954382877),(148,15771984011),(150,3221594144),(153,123704789155868),(154,420),(157,10404368996933625331722),(158,10537361555),(160,10537361547),(162,14698127515),(163,14698111123),(164,14698111115),(165,11437526324480443850790),(166,195611453197918226425913270294),(167,100616522227758),(169,1035941174261735538),(171,11476754478),(173,98415552807026),(175,103366375325810),(176,747771098652333547634081218592),(177,66524144861216),(179,1035920284480225327),(180,927827845304074318),(181,11806618830841544179742),(182,34155844108738227463258143),(184,8486331036854419079215),(188,12013887643),(189,765704855117422638),(190,100617260425262),(193,1288047087694594062),(194,1288047087694561294),(197,8486331036855090610223),(198,12617924778),(200,264949393471234821048244518918),(201,1787947744971800582),(202,1823976541990764550),(203,61964384938171274156474513),(204,10201727009),(206,12617859226),(208,126456119320623),(209,12214755382),(210,202317723639856),(212,12214255649),(213,123707273224246),(214,136904701305001),(215,517972787999858726),(217,11946770586),(218,1841990940500246534),(221,282280554353289553171869614098),(222,120408737988662),(224,67707446465937139724189727),(228,91819019944070),(229,94018043199622),(230,1053962723153567791),(232,111234457600773039487164461),(234,14905419600110310195234),(235,92918531571846),(237,9150620981943056924718),(240,1342130966025822218),(241,136901480063111),(242,11142482000992471924750),(243,2028434100774579986650773856731142),(244,58488060295680909584238072413102014489),(249,120410550648946),(253,1378131176279400466),(255,10847144912192706764806),(257,12282388594),(260,12282388627),(261,203417369485362),(264,8855446081557707882526),(265,12684992669),(266,101167351931027),(267,1612345298024603689),(270,100616455241842),(272,129207382007947),(274,1974318),(276,1080977165501472815),(277,1080987069695918110),(278,168229104672791),(279,120960977617053),(280,74962256262121486197055520),(282,1837523629186318408),(285,129207314825355),(288,101167352037490),(289,91284894117780385517895718),(290,828762948294066311),(292,12349530259),(293,1117016964683849842),(294,1751918947952836614),(295,9150409299565357351026),(296,1058458625931321459),(297,124805107114118),(299,1695790),(300,115462613950599),(301,136901547188390),(308,100616723710066),(311,100615649935474),(314,2028377149487147582856308617043978),(315,986388935117963421),(316,136901479964807),(318,103366375194738),(319,12617703571),(320,16174719090),(329,846777345394131058),(332,7342531893376476957884493351698472),(333,1058466321237368946),(334,16322417255883433553510406),(336,1342132619454013450),(338,1058466873409642653),(342,100617327558790),(345,136901479989383),(346,100616723734642),(352,990912327967809675),(359,124259512238194),(366,14942272545964605792262),(381,124255217016946),(393,69823546688956921161187359),(401,255045873156951779398740230154),(411,101712409255968),(416,1925166),(424,824244503044833341),(428,1693419988130259017),(430,416),(432,9150418327108396056727),(441,413),(471,1121523313090437255),(476,15089589791725851959306),(486,15100780689),(487,1671321),(491,1468216364308684806),(493,450639494108667310295430193177),(497,247603725516224686323537100806),(499,127243907139973097386860582),(504,130872971697813208642543630),(509,131957033582760),(516,2040012),(527,11437499269896189689875),(531,1843404),(535,2332742054721878788405404268511246),(537,8486326530504804843567),(539,1441218405239021600),(544,69520835506110756309753871),(559,15089887040847741313058),(561,6774919089568719059797132448415758),(567,10201333784),(574,411077715827796721407849408258558233034758),(581,4169401053256681381920),(587,1072086298937728802744458010638),(588,14942074387581001416719),(597,1117024659453141020),(601,1522266157712302098),(607,14698569842),(615,9150666050926625734753),(617,542281209981927381693565763615),(618,124259109585010),(619,72544035498868367010684970),(621,8634112118189757710366),(623,8855473083357954695207),(626,136349642858526),(627,25841274978329),(638,1013393482733314071),(645,26391433527310),(660,1116993323035729950),(670,1022662088029581465168818470943),(680,8634112154473641828406),(681,1116992767172804638),(683,2028471242300489109506482273075206),(684,104580717400684026562592794),(690,916150591327488634579128811570),(696,193520556802080),(702,1117016964482875506),(708,15053083657681976754216),(710,15705358563),(711,1117005965138223182),(718,16710352920),(730,1080990362527227960),(738,1117015867520909344),(741,15054128486197920129056),(746,828762948696621190),(748,355810211233259546),(768,3689560502618242146321),(772,100063678767134),(774,131957301944492),(785,277330306866150144393750110242),(796,32989040082969),(797,8043600154838469697559),(824,30226724577590380878692386),(825,17594266599438),(836,30224916589484681816432654),(840,2066251526631850164238),(843,1117025210820083826),(844,432),(849,14315123789751604543522),(853,15089887040847405711394),(855,3221487645),(857,3514655),(862,14499591230488700059682),(864,100617461899378),(870,3318043),(879,1117015865104793657),(880,3547423),(885,2957639),(887,3186983),(891,3186987),(895,2213825487468602114080),(900,3547439),(904,3186995),(911,1008906378196467744),(926,3547457),(928,481935193209561117),(930,428),(931,3318099),(938,1360149213027319846),(939,80273610948638),(942,9150666024530091565088),(943,74962256181103973447884832),(945,3514703),(950,136904298438801),(951,75264487744095128156168307),(953,1630365194696540234),(954,6714970653592272502815),(958,648584874647511056),(959,1080944184179867760),(962,424),(982,17594266632214),(985,277331515939561726010775109666),(990,247724370401951767),(991,544997684231667760),(993,1058466873409683661),(997,3449203),(999,6510215200),(1000,4026925088),(1002,16443146355),(1008,1062978718233084019),(1009,3514715),(1010,517972787932479526),(1015,136351656124446),(1016,63779392733266),(1021,53330005327897),(1042,1117024656701653048),(1060,69521278336081311319507059),(1095,120406858940439),(1096,824241204979908742),(1101,66528171753532),(1103,927821796849270862),(1107,936862535235256395),(1109,463901001343385614),(1127,62129588273200),(1215,517973337956999210),(1217,3383583),(1227,26391433527334),(1230,136901480038553),(1234,1693419988130340967),(1236,463901001410535438),(1237,11031603344631304355874),(1247,3481959),(1248,252227419736555537),(1250,8121024568),(1252,131957099700254),(1253,108203325485551235583762470),(1257,11142297321521979711530),(1258,63779392602162),(1259,1441214006924009504),(1260,544997681010171936),(1265,101167352135703),(1268,62126433886240),(1270,8855364996965891448886),(1273,1396182408629731366),(1275,136355885252793),(1282,1008919572671488015),(1283,7600878297069910605872),(1287,3514721),(1290,3449143),(1292,1080977167783157775),(1296,63779258589276),(1300,1008886590141939808),(1304,3481903),(1307,3383607),(1310,62128917176352),(1314,3416445),(1317,891425033308082321392344514600),(1319,29922832695026112912244742),(1321,3383631),(1323,981897974974750798),(1327,134150821666930),(1330,128653330300989),(1334,1053905541636317214),(1336,8634112177563386011744),(1337,1396146123604959254),(1338,1892398),(1341,15200626076826045120544),(1359,4026990624),(1365,136347294523422),(1371,1666398390298755122),(1379,113259361722383),(1380,13208332681418425950255),(1386,981897974974627872),(1390,355810211233259542),(1394,1116993324847669278),(1396,1058469622188712090),(1397,3481963),(1401,3416427),(1406,131951059410991),(1408,932356183070220359),(1410,1657386792460615727),(1411,3449191),(1420,1441214006319906845),(1432,120410617782426),(1441,175925618802717),(1444,3758489632),(1448,30789479899153),(1455,1585320400450560032),(1467,1842027227269890082),(1472,109413756493959),(1479,13208413754460270772294),(1502,936862535504150543),(1505,1666430276203339874),(1513,12322780866295170981919),(1526,15033630753),(1573,1666395090622799925),(1578,13208413748962376736809),(1584,1657386792527921199),(1593,136351656902713),(1595,175929981050912),(1597,14315123789751940145186),(1602,14905419600110645796898),(1630,8634062630277010899082),(1642,13577348635934797389871),(1643,1085466478122246174),(1661,927841582420713487),(1668,13208386729564038815782),(1683,101167352135833),(1693,1116992770998689846),(1702,101167352037511),(1726,8486430115490425069607),(1736,69518842685763405895426071),(1744,1441214007192444960),(1761,1040432681274515591),(1772,53330340937759),(1775,1711431636585504828),(1779,891425031574052344718489354278),(1790,1010267275345448851108805279782),(1791,487304290122605574901487157182466651111458),(1792,103916131229862),(1796,101167352037399),(1807,113260167282749),(1816,828762946549137542),(1818,8855419025868774957083),(1830,11806997156850347401248),(1848,1080992567254687822),(1849,1117005969499996217),(1850,1080962878159519856),(1855,108203104088588605979025455),(1865,1080949679992873053),(1882,56825417187140971892138077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2562325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x80c13e84d50199 0xd042c6800b0066 0x36c08088488067 0x14e199834b08de) (w 0x824029806f153d 0x9a40ed8009015e 0x442b580150066 0x44279800b04ae)) (q (w 0xcc470083608023 0x89400840158652 0xce0be85d48023 0x1acc0c1801b0f59) (w 0x1544b5401b8e8a 0xcc19985b480a7 0x440bc81570016 0x2c031823700a6))) (q (q (w 0xbec12740338682 0x163400580330496 0x89400881570682 0x7240eb80148067) (w 0x2c019818d02fa 0x560088149028e 0xccc57289e30f59 0x14e34c873d0762)) (q (w 0x47c02983850319 0x14e00580330022 0x75c0bd803f0331 0x59408e821300f2) (w 0x4f40c483410016 0x12ac0c680110282 0x95c0298025031e 0xdcc3dc8033002a)))) (q (q (q (w 0x561a0878515d6 0x136a012ce090f59 0xccc012403f9556 0x2122012c14f01ae) (w 0x3ac01282ad0292 0x824019811f0f5a 0xb1401f82570022 0x240058341002a)) (q (w 0x80c26a80b68023 0xd042c6800b0022 0x2e01582250066 0x2152008ca3d0dbd) (w 0x23ac46f88e10e82 0x14e42ac401590ea 0x2a012c87d109a 0x2ba4213400b94ea))) (q (q (w 0xce046800a8057 0x1d5414689d30881 0x135c49340538552 0xcc51881a900a6) (w 0x8dc00586190f0a 0x2344ec811a8067 0x2402d807f008e 0xce11b800b0066)) (q (w 0x14633980510305 0xcc005806f0eb9 0x8dc0ce40338012 0x97c4d5824280ab) (w 0x98c4d582a080b3 0x28c430c805280b7 0xe1402a80538f0a 0x186467d406393d2))))) (q (q (q (q (w 0x224c472806f801e 0x1bdc0f0406380c6 0xe64351804d00f3 0x2d43aa828f0736) (w 0x21d40fa82a913d2 0x18c4378881110a 0xdcc3c287331462 0x1f44af40638bbe)) (q (w 0x1fc02a89d280ff 0x27a4051810f070a 0x28c41b987b90552 0x42467d40558f0a) (w 0x1dcc14487e500f6 0x11c475800f160a 0x224c47288e90aa2 0x1ee41ae8af300aa))) (q (q (w 0x2ef443d405586e6 0x1154147840100ff 0xaa43b983d108ea 0x7d453687e5160a) (w 0x1544428875110e 0x1e1457987b91462 0x19d4031835d06e6 0xb2419a831880ab)) (q (w 0x14430c8a1880c7 0x22e44488b50bbe 0x259c04c811301f5 0x2854031808b01aa) (w 0x4d43598a31137e 0x258426f87450f0a 0x15445a895311da 0xce01986750016)))) (q (q (q (w 0x165c0c840558012 0x31c07a82a3035e 0x1acc33989a900a2 0x285403187cb0e8a) (w 0x210a045c1c3026a 0x183c02a408d89f6 0x1acc06980508133 0x1463c28a310e8a)) (q (w 0x2b619e87d90cf9 0x65462a859703a9 0x8fc11c85851cfe 0x22ac02880c701ea) (w 0x26fc518867301a6 0x7d40a587cb0f0a 0x37f2057c135142a 0x3d410f823f036a))) (q (q (w 0x19cc4d488ab018e 0x7d42d681350f96 0x19ea059c785137e 0x31c19e80cb0b2e) (w 0x4d43e583730fb2 0x714057808f0cbe 0x285419e831d0632 0x24aa057c1f5026a)) (q (w 0x25ac05980950c26 0x189405788bd013e 0x2de32f80ac815f 0x2c1b980af12ca) (w 0x17ec02783e2819b 0x22ac4bf80a1003a 0xf54309887a809f 0x52c169804f0322)))))) (q (q (q (q (q (w 0x7d462a8ac90c92 0x2aac446888714da 0x3344378881110a 0x1f2c50a8785137e) (w 0x155a066c00b026a 0xbe444d86930876 0x1f9206bc0c3053a 0x10c06b81f70046)) (q (w 0x1d1435986730306 0x4d43e586490fd6 0x35e1b987d906b2 0x35c06dc61319f5) (w 0x15444788d3b11d6 0x23944748875013a 0x4d43e580cd1126 0x37602a800b0132))) (q (q (w 0x7d456480a50b59 0x19cc078808c814b 0x254309892281cf 0x1442c280b281d3) (w 0x1463c28a3101a6 0xbdc10b8191009d 0x1eb418e831f017e 0x39fc3f283eb003e)) (q (w 0x249448f889d0b0a 0x23c04a80890c26 0x19d431281f500a2 0x4d450a8785137e) (w 0x3a4073801f8016 0x192027c00b003e 0x26a4455821f0472 0x17d4002863e80cb)))) (q (q (q (w 0x21ec66b845d0bce 0x312c0328613158e 0x39fc56485b907d6 0x2204442888714da) (w 0x2bac3e5804f10de 0x2643c28135137e 0x37433a86250016 0x6d42c4400580aa)) (q (w 0xa3c01183eb043e 0x68a027c7e5035e 0x1a8a002c009000a 0x1643aa405580f2) (w 0xaa44f489d70672 0x21d403788ec80b3 0x2aa037c89311ca 0x2ac058407987d6))) (q (q (w 0x8fc0e185bf02da 0x26fc73f83eb0b2e 0x2660fa87e50f0a 0x97c04c808900a9) (w 0xce43aa808b034a 0xaa44f489d7021e 0x28c41b987b90e66 0x28202ac1f50f0a)) (q (w 0xa241e88475114e 0x26fc4e58b8f0f7e 0x265a045c07b0f0a 0x183c019409983ea) (w 0x2ae079841e8143 0x8e411f81ed04e9 0x28c4285828f0ce6 0x65c20440b18f0a))))) (q (q (q (q (w 0x21941c2884301ca 0x2d2435787d10676 0x2c0588083103e 0x2c64a588ad05ea) (w 0x39c14380ab0931 0xbd406680b1190a 0x4d450a8033000a 0x22144a588ad0016)) (q (w 0x782058c0a112be 0x1d440528585022a 0x2540c981b50df2 0x70c0fa80ab011e) (w 0xcec2ce404d809a 0x26a402680a59692 0x26fc1b987330132 0x2c409a8a150f0a))) (q (q (w 0xcc05080cd0016 0x934309889c809b 0xa7c5278de70f3e 0x23c04a80890546) (w 0x189417a80ab00a2 0x4d450a8785137e 0xa7c6ff405183ea 0x21bc4408a6d0546)) (q (w 0x33433a804d00a2 0xcc312800505ea 0x7d40508785137e 0xc8a026c00b0162) (w 0x19cc11f8239018e 0x1e14518850b051e 0xc8a028c1350f96 0xbd433a804f053e)))) (q (q (q (w 0x26647288930c4a 0x23c404e8d3b01ad 0x14406380430132 0xbd406d86730306) (w 0x1e1451887450d66 0x239444981350f96 0x23ac2a8887511d2 0x2c01980a1009a)) (q (w 0x209a002c009000a 0x20c404881b0196 0x2d41cc805a8067 0x25844f480d100a6) (w 0x1ccc2ef88ad1296 0x2d423e404d86e6 0x22740318da10552 0x7d430c8a19123e))) (q (q (w 0x60c0798089009a 0x47c2ec87ad0036 0x1ccc3a286b3000a 0x28543c28a3106e6) (w 0x136005860f026a 0x22240fa806300b1 0x1344378881110a 0x28c41b987330bbe)) (q (w 0x183c09a8a150f0a 0x2c307806f0016 0xcd418b847c809b 0x36841548051816a) (w 0x22b44a5896113ae 0x2b2403c85ac80a7 0x1e144df88b501aa 0x2144a0405983ea))))))) (q (q (q (q (q (q (w 0x248c309805280b7 0x1e1451883730e66 0x1eb4005801b0bb2 0x7c057401b823e) (w 0x47c3d680c70036 0x2c02681350f96 0x18c02a401f800a 0x6c0fa801f00b2)) (q (w 0x1eb40c180c70112 0x1acc002811f0bb2 0x4d43e58a150e8a 0x64200dc00b009a) (w 0x197c62a864905a6 0x1f2c62588ab00ca 0x7d43f283eb026a 0x7e3c289bf1cfe))) (q (q (w 0x7c30480230639 0x22044378a1500ca 0xfac09a87cb1896 0x26fc73f81f50fca) (w 0x294049401f8f0a 0x21ec22e85ed050a 0x2bac312801f0c26 0x221c3f2878514da)) (q (w 0x1fa00fc88503ea 0x26a4200845d08ea 0x22241548773160a 0x7d43f283d1003e) (w 0x6c442888714da 0x1e1457583730f72 0x16c200dc00b009a 0xa1431984011602)))) (q (q (q (w 0x11c2fb87730512 0x2c1c1b987b911da 0x15441ae8af3026a 0x184c03d88eb11d2) (w 0x21d42ec818311be 0x47c34c86e10036 0x160058005009a 0x8a44eb805113d1)) (q (w 0x3cc30e891f124e 0x1ccc04a808f0f5a 0x1a64384810f06e6 0x1e8c0e881d48037) (w 0xa1c18e401f85ba 0x1363de828e808f 0x14621081290fc1 0x25ba029c6170009))) (q (q (w 0xdcc3ba82a9016e 0xaa407040558ebe 0x1c2433980f1009a 0x342026c00b0d32) (w 0x25450c889d1ce2 0x2c00285a5009a 0x154005404d80a6 0x644148404d809a)) (q (w 0x16619a831700ab 0x13600286110099 0x169444489c901a1 0x14c437800b000a) (w 0x18740028611009a 0x1832002c1a3000a 0x4a4028819d04f6 0x2b72026c2210292))))) (q (q (q (q (w 0x14604a869907e2 0x227a029cc7700ad 0x94202bca29147a 0x15c1598409082e) (w 0x18e00581a1009a 0x1f541fd83370d0d 0x9a032c27903c6 0x19442480570252)) (q (w 0x1430b81a100c6 0x2ddc2e540278016 0x283c0f48dd900af 0x1443a284e7053e) (w 0x22d44938945108e 0x2c27d802712a6 0x81413b4027800a 0x24ac70f80e3006a))) (q (q (w 0x1442678b811a9a 0x27a415481c10666 0xd600581a10146 0x18e63b845f0b95) (w 0x249c4a2896f0d12 0x43c01a89531432 0x1a64507873d0e12 0x185c00580270e8a)) (q (w 0x1d41224027800a 0x5142a58173020a 0x216c7188ac7036e 0xccc02881a50d12) (w 0x275c1548385073a 0x1cf400581a11b42 0xd61b987b90d32 0x28640c1811f0055)))) (q (q (q (w 0x1d14359804d006a 0x9c34c8709021e 0xae00580050c2e 0x24ac1a584f51071) (w 0x1cf44eb82a900a2 0x5c16e40358d32 0x31dc0758c851092 0x24dc33981830d12)) (q (w 0xd44a98a1912de 0x1cf4384810f0056 0x13cc3a286990d66 0x2c00281a1004e) (w 0x6940b640178c2e 0x9e1b987b90552 0x792015c0170249 0x96c3b681eb158e))) (q (q (w 0x2aac4d240358016 0x1f641998035111a 0xdcc051884d0e12 0xac43f86af0d32) (w 0x5c44288890552 0x5e00580050c2e 0x2c015c2a900a1 0x27a43dc807c806b)) (q (w 0x8a449283730146 0x2c33a85a5113a 0x5c00580050056 0x28843328234809b) (w 0x121c10b867116ee 0x233c2c28a7b160e 0xdcc09a80a313d2 0x247c44e891d124a)))))) (q (q (q (q (q (w 0x134154802b1246 0x13600b800b000a 0x29c51083490ce1 0x163c49280a313d2) (w 0x247c44e891d1256 0x2c002804d0056 0x254c2e5404d802e 0xebc0644065928a)) (q (w 0x1d425b807102ea 0x3a4c11782c10026 0x199c73a86950a5a 0x13dc03286ab05ea) (w 0x1ccc4c18183023e 0x6b445a89530762 0x2c151829f15fa 0x4e4a2878b0fe6))) (q (q (w 0x4c3338ddf126d 0x1fcc0328b770d56 0x251445a89530f16 0x4e00582a3053e) (w 0x8dc00081ff0521 0xc4428482770276 0x118c01182dc8003 0x1e045298001126e)) (q (w 0x31ec03286cd0dde 0xe645bb80b9190a 0xec472681850306 0x1cf438486e11686) (w 0x249c45a89530026 0xa8c0d685a5128a 0x1a40c240018016 0x7a4642878b0dc2)))) (q (q (q (w 0x12427d88470686 0x96c124820d0efe 0xa7c15180010666 0x249c45a89530016) (w 0xd1c0704001928a 0x1ccc1d983b516ee 0x1743c580650a7a 0x22d44a9800b0002)) (q (w 0xee42e54001924e 0x17644238a0f0086 0x35427d87450ce6 0x22d44a9800b0002) (w 0x64b38945124e 0x1a2439e8a0f00c5 0x44b786990e8a 0x22d450c8927128a))) (q (q (w 0x2c002804d12a6 0x4e2798001802e 0x227c51081691d69 0x6e46e1865f1c3e) (w 0xd2c1c28839042a 0x28c4f488150666 0x227449589250c02 0x2c002802b123e)) (q (w 0xae0098001002e 0x248c4958e7119a9 0x1c243dc810f004e 0x4c015869906e6) (w 0x2092009c0170016 0x13cc4b784f5022e 0xae06b87f0804f 0x60008013004d))))) (q (q (q (q (w 0x9e27980138456 0x1ee427280870101 0xdcc05187090ec6 0x4c01386990e8a) (w 0x222400b888710f6 0x1844000c00b0002 0x7a402b8a9e8027 0x23400bc745141e)) (q (w 0xa8c14f894b1282 0x1a6438480d300a2 0x5c4224027812a 0x10c19140499286) (w 0x1242c2839901f6 0x34c151829f0172 0x13654f86990e12 0x20fc02180ef0539))) (q (q (w 0x16540e9894f0416 0x15e05c81350f96 0x10c12d81eb009d 0x12402685850666) (w 0x2e433a831100ae 0xa8c14f85d915ba 0x1a6438480d300a2 0x189401384fb012a)) (q (w 0x2ddc1d840278c1e 0x172c14f82a303d2 0x152024c7330f02 0xa8c63d86ef03fe) (w 0xfac37583d6809b 0xa1c3f28d091bce 0x2f0a028c585011e 0x7ac19183310cce)))) (q (q (q (w 0x3ac05c8043009e 0xa8c02886730306 0x1d143598585053e 0x1f2c58386990e12) (w 0x1e845254051826a 0xccc10b86bd04b6 0x1f445a4839b0732 0x15609a8b070cea)) (q (w 0x24942c2805180a2 0x9c491891f113a 0x13cc30786750c4a 0x4002800b0026) (w 0xa442f28648804f 0x8c01081fb17a6 0x8663d804d0e22 0x82011c1e10521))) (q (q (w 0x4d43e587450ec6 0x25434c870901a6 0x13630780008043 0x32c06080bf156d) (w 0x1f2c3d68673011e 0x2f44ea4057826a 0x23c06540638176 0x13243d9810c80cb)) (q (w 0x7ec55b84b30782 0x321463d87470e22 0x34c24b829f0546 0x1a639e8c770e12) (w 0x31ec19186f70045 0x1c240698497053e 0x8c09880688047 0x1f2c3a286b30306)))))))) (q (q (q (q (q (q (q (w 0x1a6439e8c77026a 0x2a7a011c05700c6 0xe6438a8649045a 0x7dc19181950cce) (w 0x125c021829f009e 0x256c4b58965013e 0x25406981350f96 0x176405c86990e12)) (q (w 0x8424b404f95ba 0x254069894b12be 0x176405c86990e12 0x1614015402195ba) (w 0x1a6438480d30046 0x7dc14e40238cbe 0x253c1058d090086 0x8401185970b2a))) (q (q (w 0x2e4027865f18ee 0x25456e85d901a6 0x2c1c34c87090e7a 0x192010c1350f96) (w 0x163c011805700c6 0x248c48f889d1256 0x9c009860f0042 0x189400283110016)) (q (w 0x19c0d940218002 0x10ba011ccbd0a56 0x47c011887d0a1a 0x221c43d888110de) (w 0xccc0c54027895a 0x1d5c42682791686 0x7340118149028a 0x10bc3b680728047)))) (q (q (q (w 0x9c011887d004a 0x136c3f882c5095a 0x1cf43a287e3110e 0x15415388070d32) (w 0x2214440886f14da 0x1894307887b0026 0x84002800b0002 0xccc3458a9e804b)) (q (w 0x7ac141825b12fe 0x199c35e87a11bce 0xa7c09a8b070cea 0x182013c0550546) (w 0xb1425682850046 0x9c26d87f1004a 0xd7439e8af300aa 0x183c4438a6d0d32))) (q (q (w 0x220443780010c4a 0x4c442800b000a 0x1c4405440018042 0xfc3f880c303f6) (w 0x29b439e865f18ee 0x4446804d0d32 0x21bc4408013110a 0x14188800b0042)) (q (w 0x254a009c6190003 0x862cb859918c2 0x1dba011c61d0001 0xccc12d816703be) (w 0x142012c00b0146 0x944b3896101aa 0x114c005810f0042 0x1a64384802f0cea))))) (q (q (q (q (w 0x8c30983730f72 0x9600980050002 0x8dc0e5827f02c1 0x2c4f48385031a) (w 0x9e01b8097055a 0x29c400782a90115 0x25044a289431292 0xae1b987b90042)) (q (w 0x6dc03684f50089 0x18c020402f8936 0xcc41388170efa 0x38c458c84ab005e) (w 0x28c03d808f0666 0x18040d0873d001e 0x13c41b987b90042 0x2c08784cf0056))) (q (q (w 0x1a643848619004e 0x10cc16285648067 0xbc71a87ad01d6 0xcc411877f0136) (w 0x84300802b09e2 0x1f2c1b987b90342 0x133c005810f026a 0x1a643848619004e)) (q (w 0x1400080250046 0x31842f08a64804f 0x8dc04f867704ee 0xb14145864d0c96) (w 0x353419581dd03d6 0x27a41548333048a 0x1ee434c87090146 0x41406281350f96)))) (q (q (q (w 0xae1b98259095a 0x12b401580df12dd 0x8c30c802704b2 0x9400280010016) (w 0x79a012c0010c26 0xa3c2de8239003a 0xaa42d685b10eaa 0x96c294832e803b)) (q (w 0x2204437801d03d6 0x27a417e82170666 0x29b422988890146 0x4d458386990e12) (w 0x4c4438023110a 0x14000800b004a 0x600480010c26 0x163af80110145))) (q (q (w 0x2546be8a731071 0x1ccc3488a3719f6 0x9ba008c9d70552 0xec0c180eb023e) (w 0x25400081190016 0x4e00081190016 0x7641c833b11bd 0x2fb4011c0a30015)) (q (w 0x1dd2012c0010032 0x2c00080190552 0xcec43a4027803a 0x2fb401280271056) (w 0x2d0c42a40258c1e 0x183c26f40278356 0x260c3998027029a 0x2382008c03b0022)))))) (q (q (q (q (q (w 0x6ac0de8855024e 0x4005801109fa 0x9e02586988023 0x4446f892309fa) (w 0x185c012800b0002 0xae14f803c8023 0x21d444281f51692 0x4008886f1102)) (q (w 0x31ca008c6170016 0x24012801109e6 0xa4411b82b48023 0x77c0ee81eb074a) (w 0x40b882410006 0x41414940258016 0x8dc14881eb043a 0xccc1d8838502be))) (q (q (w 0x260c5188733004a 0x46404a80130dba 0xbe30b800b0002 0x2c307848b0031) (w 0xce43f80010232 0xaa415a82370dfd 0x7ac1c28889074a 0xc30781df03ba)) (q (w 0xcc19981710482 0x2c0008bed005e 0x62001c0110c2e 0x1ccc012833313ae) (w 0x4c36e89831462 0x408c800b012a 0x183c0118888804b 0x8c27984e48047)))) (q (q (q (w 0xc3078617004a 0x2a001c0090022 0x281c48e40118eea 0x184400c40118022) (w 0x2c00080110552 0x16401e401197da 0x1dd4384829f0546 0x20fc41688450d32)) (q (w 0x3cc07880f51b22 0x2c04a800115ba 0x6f41ed88e08047 0x4011883311c6) (w 0x18e41cd803c8047 0x20e446f8d7d003a 0x4011891f113a 0x445f6800b0006))) (q (q (w 0xdcc02487fa8023 0x2fb4005888110de 0x20ac43a887f10f6 0x13f456e40118022) (w 0x6f40d58014803b 0x20541e68076802b 0x13f419d801d1382 0x2c0018001002a)) (q (w 0xe004801101b2 0x18e4403839d0265 0x20ac19d800b16a2 0x44001800910ea) (w 0x12409680168007 0x2204415887f09ce 0xdcc359801310de 0x408c800b0e8a))))) (q (q (q (q (w 0x1a5a008cbed0006 0x4101828109e6 0x401a81188027 0x13cc57280a2802b) (w 0x240098019002a 0xc00082030016 0xcec05140038022 0x1ee4010805c8023)) (q (w 0xa009c3730d32 0x186400140158c3a 0x104c0f98472802f 0x56c20483e10052) (w 0x163401b8001059e 0x5e00a8003002e 0x2c00880271085 0xc8c23e401d8002))) (q (q (w 0x23c04483430736 0x28c4f480410e12 0x238434c867309ce 0x224c472883311d2) (w 0x7600582a9003a 0x46415801110e9 0x3644079833908f9 0x24438f402385fa)) (q (w 0x23c010810f0046 0x4c31d87b90e12 0xdcc34c80a313d2 0xc2298119003a) (w 0x4400582a90002 0x114c08c800b0032 0x5c00a80010006 0x46a008c0030c26)))) (q (q (q (w 0x46400580a30c26 0x44639800108a6 0x400184530232 0x21bc01580ec8007) (w 0x21d4000800b1102 0xe00480028023 0x221449184d31281 0x403540138016)) (q (w 0x5e2a782a4802b 0x281200ec4fb0005 0x283c0b581830ae2 0x1e743cd873d0dc2) (w 0x3fc27483d11592 0x47c035800d0b06 0x5c3e18b310a5a 0x54c11d8013079e))) (q (q (w 0xc00084bf0032 0x6f430b800b003a 0x3630786190002 0xe407e84bf09d1) (w 0x3414d80cf005a 0xc0008617003a 0x4e0008018801b 0x17c00589d90b89)) (q (w 0x4e006801d0026 0x4101899d0005 0x114c0178210802f 0x3400080130232) (w 0x165c0e281ba801b 0x4e0fa83e713e6 0xa006c60f0019 0x24006802389ea))))))) (q (q (q (q (w 0x641898004801b 0x2c11880010016 0x23c00f801a800b 0x3c05a893b066a) (w 0x1d742d289d90146 0xdcc3dc80210e66 0x643c28a31021e 0x7400280010016)) (q (w 0x1f3c30e89ec800b 0x58a002c00511c6 0x19cc4958e73008e 0x3e09a8a1515ba) (w 0x47c0a285d90061 0x74000800f111e 0x40de861d0016 0x31dc31189c48033))) (q (q (w 0xdcc3c0873316be 0x28c40698163067a 0xb74083401b8f0a 0x6c48d8a57123e) (w 0xdcc39980d30306 0x58c07a87851462 0x6c04a8ad48037 0x247402980068037)) (q (w 0x24f44528943125a 0x3d42e281630036 0x291439986b3001e 0x2c1ae83730e8a) (w 0x189400085a5003a 0x184c0068019000a 0x1600c805f000a 0x14006858d0029)))) (q (q (q (w 0x11c3394007803a 0x4009800a801f 0x3c079805b142a 0x58c21b829f0546) (w 0xdcc39985c5067a 0x2c0038135142a 0x1c02f801d000a 0x2b43458298800b)) (q (w 0x7d4141829f15e6 0x154c1ae837303da 0x21d4005801101da 0x34443888d0fde) (w 0x2242002c01d000a 0x94c52f83b106a2 0xccc4fb858d041a 0x15f410e826f09de))) (q (w 0xc36081011a4e 0xdcc39980010406 0x240068005002e 0x46) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h119 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2562325 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,Z948,Z1852,Z2776⟩,⟨⟨Z307,(R Z3973 u79 79),Z307,Z307⟩,Z1129,Z2020,Z3112⟩,⟨⟨(R u107 Z548 107),Z4060,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u18 Z1305 18),(R u108 Z2266 108),Z3538⟩,⟨(R Z747 u31 31),(R (R Z1497 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3913,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z1898,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z342,Z3997,Z342,Z342⟩,Z1186,Z2053,Z3321⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,Z1369,(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨(R u32 Z789 32),Z1534,(R u98 (R u82 Z2586 82) 98),Z3794⟩⟩,⟨⟨⟨Z184,Z3933,Z184,Z184⟩,Z1043,(R u98 Z1936 98),Z2912⟩,⟨⟨(R u1 Z424 1),Z4017,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,(R u107 Z2103 107),Z3424⟩,⟨⟨Z652,Z4135,Z652,Z652⟩,Z1404,Z2344,Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1723 34),Z2655,Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3953,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1082 18),(R Z1982 u55 55),Z2968⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,Z1265,(R u108 (R u107 Z2198 107) 108),Z3467⟩,⟨⟨Z699,Z4154,Z699,Z699⟩,(R Z1446 u96 96),(R u63 Z2390 63),Z3684⟩,⟨(R u82 Z909 82),(R u107 Z1790 107),Z2707,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3898,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,Z1867,(R Z2800 u126 126)⟩,⟨⟨Z314,(R Z3977 u79 79),Z314,Z314⟩,Z1141,Z2029,(R u62 Z3194 62)⟩,⟨⟨Z565,Z4079,Z565,Z565⟩,(R u82 Z1323 82),Z2276,Z3543⟩,⟨Z777,(R u32 Z1502 32),Z2512,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1000 82),(R Z1903 u97 97),Z2872⟩,⟨⟨Z401,Z4002,Z401,Z401⟩,(R u32 Z1191 32),Z2057,Z3327⟩,⟨⟨Z628,Z4111,Z628,Z628⟩,(R (R Z1389 u95 95) u123 123),(R Z2327 u125 125),Z3591⟩,⟨(R u32 Z793 32),(R u32 Z1618 32),Z2598,Z3803⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,Z1051,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4024,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1239,(R u34 Z2122 34),Z3439⟩,⟨⟨Z664,Z4139,Z664,Z664⟩,(R u32 Z1412 32),Z2357,Z3639⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2670,Z3835⟩⟩,⟨⟨⟨Z244,Z3957,Z244,Z244⟩,(R u18 Z1094 18),(R u119 Z1987 119),(R u62 Z2977 62)⟩,⟨⟨(R Z509 u66 66),Z4044,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1274,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3493⟩,⟨⟨Z713,Z4159,Z713,Z713⟩,Z1455,(R u63 Z2402 63),Z3692⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3902,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,Z1877,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z318,Z3982,Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),Z2041,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u108 Z595 108),Z4091,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1341,(R Z2297 u61 61),Z3553⟩,⟨Z781,(R u62 Z1507 62),(R Z2539 u97 97),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3922,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z405,Z4007,Z405,Z405⟩,(R u32 Z1199 32),Z2083,Z3335⟩,⟨⟨Z633,Z4126,Z633,Z633⟩,(R (R Z1393 u95 95) u123 123),Z2331,Z3613⟩,⟨(R u32 Z797 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3942,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,Z1955,Z2958⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,(R u108 (R u98 Z2145 98) 108),Z3452⟩,⟨⟨(R Z668 u79 79),Z4144,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1423,Z2368,Z3651⟩,⟨(R u18 Z890 18),Z1746,Z2681,Z3841⟩⟩,⟨⟨⟨Z282,(R Z3962 u79 79),Z282,Z282⟩,(R u82 Z1109 82),(R u119 Z2003 119),(R Z3016 u126 126)⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,Z1285,(R u108 (R u107 Z2254 107) 108),Z3500⟩,⟨⟨Z720,Z4165,Z720,Z720⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2458 u44 44) u64 64),Z3706⟩,⟨Z926,(R u108 (R u98 Z1827 98) 108),(R u119 Z2739 119),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3909,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),Z1887,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z329,Z3986,Z329,Z329⟩,(R u119 Z1174 119),Z2045,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u108 Z610 108),Z4099,(R u108 Z610 108),(R u108 Z610 108)⟩,(R (R Z1363 u31 31) u59 59),Z2307,Z3572⟩,⟨(R u32 Z785 32),(R u62 (R u32 Z1513 32) 62),(R u34 (R u18 Z2560 18) 34),Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R u34 Z1917 34),(R u119 Z2892 119)⟩,⟨⟨(R u1 Z417 1),Z4011,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1211,(R u107 Z2093 107),Z3372⟩,⟨⟨Z640,Z4130,Z640,Z640⟩,(R u32 Z1399 32),(R u62 Z2339 62),Z3617⟩,⟨Z821,(R u34 (R u1 Z1666 1) 34),Z2647,Z3826⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3947,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1075,Z1965,(R Z2962 u123 123)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1259,(R u108 (R u98 Z2157 98) 108),Z3462⟩,⟨⟨Z692,Z4148,Z692,Z692⟩,Z1430,(R Z2379 u126 126),Z3670⟩,⟨(R u82 Z902 82),(R u107 Z1777 107),Z2696,Z3858⟩⟩,⟨⟨⟨Z289,(R Z3967 u79 79),Z289,Z289⟩,(R u82 Z1119 82),Z2014,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,(R u18 Z1293 18),(R u108 (R u107 Z2258 107) 108),Z3521⟩,⟨Z725,Z1490,(R u108 Z2472 108),Z3739⟩,⟨Z937,(R u98 Z1838 98),(R u62 Z2761 62),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,Z949,Z1854,Z2782⟩,⟨⟨Z308,(R Z3974 u79 79),Z308,Z308⟩,Z1130,Z2021,(R u108 Z3113 108)⟩,⟨⟨(R u107 Z554 107),Z4061,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u18 Z1306 18),(R u108 Z2267 108),Z3539⟩,⟨(R Z748 u31 31),(R (R Z1499 u95 95) u125 125),Z2488,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),(R Z1899 u97 97),(R u119 Z2855 119)⟩,⟨⟨(R Z347 u79 79),Z3998,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u32 Z1187 32),Z2054,Z3323⟩,⟨⟨Z620,Z4108,Z620,Z620⟩,Z1370,(R Z2324 u111 111),Z3579⟩,⟨Z790,(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3799⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,Z1044,(R u98 Z1937 98),Z2921⟩,⟨⟨(R u1 Z426 1),Z4018,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1230 u96 96),(R u107 Z2106 107),Z3432⟩,⟨⟨Z653,Z4136,Z653,Z653⟩,(R u32 Z1406 32),(R u62 Z2345 62),Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2656,Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3954,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R Z1983 u55 55),Z2969⟩,⟨⟨Z492,Z4041,Z492,Z492⟩,Z1267,(R u108 (R u107 Z2200 107) 108),Z3488⟩,⟨⟨Z701,Z4155,Z701,Z701⟩,Z1447,(R u63 Z2392 63),Z3686⟩,⟨(R u82 Z910 82),(R u107 Z1792 107),Z2710,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z1868,(R Z2801 u126 126)⟩,⟨⟨Z315,(R Z3978 u79 79),Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z2031,(R u62 Z3195 62)⟩,⟨⟨(R Z588 u44 44),Z4083,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1325 82),Z2281,Z3545⟩,⟨Z778,(R u32 Z1503 32),Z2525,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3919 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),(R Z1904 u97 97),Z2875⟩,⟨⟨Z402,Z4003,Z402,Z402⟩,Z1192,Z2058,Z3328⟩,⟨⟨Z630,Z4112,Z630,Z630⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨(R u32 Z794 32),(R u32 Z1620 32),(R (R Z2615 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3938,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4025,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1242,(R u34 Z2125 34),Z3445⟩,⟨⟨(R Z665 u79 79),Z4141,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u32 Z1413 32),Z2359,Z3641⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2671,Z3837⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3958,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1095 18),(R u119 Z1994 119),(R u62 Z2978 62)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1277,(R u108 (R u107 Z2250 107) 108),Z3495⟩,⟨⟨Z717,Z4160,Z717,Z717⟩,(R Z1468 u31 31),Z2435,Z3697⟩,⟨Z917,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z1880,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z319,Z3983,Z319,Z319⟩,(R u119 Z1159 119),Z2042,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R u108 Z600 108),Z4093,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1343,(R Z2299 u61 61),Z3559⟩,⟨Z782,(R u62 Z1509 62),Z2541,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,(R u32 Z1200 32),(R Z2086 u43 43),Z3337⟩,⟨⟨Z634,Z4127,Z634,Z634⟩,Z1394,(R u62 Z2332 62),Z3614⟩,⟨Z814,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u119 Z2632 119),Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3943,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z1958,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4029,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,(R u98 Z2148 98),Z3456⟩,⟨⟨(R Z670 u79 79),Z4145,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1424,Z2370,Z3661⟩,⟨(R u18 Z898 18),Z1752,Z2682,Z3848⟩⟩,⟨⟨⟨Z283,(R Z3963 u79 79),Z283,Z283⟩,(R u82 Z1113 82),(R Z2006 u111 111),(R Z3017 u126 126)⟩,⟨⟨Z524,Z4051,Z524,Z524⟩,Z1286,(R u108 (R u107 Z2255 107) 108),Z3505⟩,⟨Z721,(R (R Z1473 u31 31) u61 61),(R Z2459 u64 64),Z3733⟩,⟨Z934,(R u98 Z1829 98),(R Z2751 u125 125),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3910,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),Z1888,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z330,Z3991,Z330,Z330⟩,(R Z1176 u95 95),Z2046,Z3317⟩,⟨⟨(R u108 Z611 108),Z4104,(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R Z1364 u31 31) u59 59),Z2309,Z3574⟩,⟨Z786,(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2561 18) 34),Z3791⟩⟩,⟨⟨⟨Z139,Z3930,Z139,Z139⟩,Z1032,(R u34 Z1922 34),Z2897⟩,⟨⟨(R u1 Z420 1),Z4012,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,(R u107 Z2094 107),Z3385⟩,⟨⟨Z643,Z4131,Z643,Z643⟩,(R u32 Z1400 32),(R u62 Z2341 62),Z3618⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 (R u1 Z1668 1) 34),Z2652,Z3827⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3949,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,Z1969,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,Z1260,(R u108 (R u98 Z2158 98) 108),Z3463⟩,⟨⟨Z694,Z4149,Z694,Z694⟩,Z1440,(R Z2380 u126 126),Z3680⟩,⟨(R u82 Z903 82),(R u107 Z1780 107),Z2697,Z3859⟩⟩,⟨⟨⟨Z300,(R Z3969 u79 79),Z300,Z300⟩,(R u82 Z1120 82),Z2016,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u107 Z542 107),Z4057,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u18 Z1297 18),(R u108 (R u107 Z2259 107) 108),Z3524⟩,⟨Z729,(R Z1494 u95 95),(R u108 Z2474 108),Z3741⟩,⟨Z938,(R u108 (R u98 Z1839 98) 108),(R u62 Z2762 62),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3896,(R u1 Z12 1),(R u1 Z12 1)⟩,Z951,Z1855,Z2789⟩,⟨⟨Z309,(R Z3975 u79 79),Z309,Z309⟩,Z1132,Z2025,(R u108 Z3117 108)⟩,⟨⟨(R u107 Z558 107),Z4062,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u82 Z1316 82),(R u108 Z2268 108),Z3540⟩,⟨(R Z749 u31 31),Z1500,Z2499,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R Z1900 u97 97),Z2859⟩,⟨⟨Z353,Z3999,Z353,Z353⟩,Z1189,Z2055,Z3324⟩,⟨⟨Z621,Z4109,Z621,Z621⟩,Z1375,(R (R Z2325 u111 111) u125 125),Z3582⟩,⟨(R u32 Z791 32),(R (R Z1552 u96 96) u126 126),Z2594,Z3800⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3935,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1046,(R u98 Z1938 98),Z2922⟩,⟨⟨Z429,Z4020,Z429,Z429⟩,Z1235,Z2109,Z3434⟩,⟨⟨Z654,Z4137,Z654,Z654⟩,(R u32 Z1407 32),Z2351,Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2664,Z3832⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3955,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R Z1984 u55 55),(R u62 Z2971 62)⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,Z1268,(R u108 (R u107 Z2205 107) 108),Z3489⟩,⟨⟨Z703,Z4156,Z703,Z703⟩,Z1452,(R u63 Z2396 63),Z3688⟩,⟨(R u82 Z912 82),(R Z1795 u97 97),Z2719,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z1874,(R Z2805 u126 126)⟩,⟨⟨Z316,(R Z3979 u79 79),Z316,Z316⟩,(R (R Z1153 u31 31) u55 55),Z2034,(R u62 Z3196 62)⟩,⟨⟨(R Z590 u44 44),Z4085,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1329 82),Z2283,Z3546⟩,⟨Z779,(R u62 (R u32 Z1504 32) 62),(R Z2537 u97 97),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3920,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),Z1905,Z2878⟩,⟨⟨Z403,Z4005,Z403,Z403⟩,(R u32 Z1196 32),Z2064,Z3331⟩,⟨⟨Z631,Z4124,Z631,Z631⟩,(R Z1391 u123 123),Z2329,Z3595⟩,⟨Z795,(R u32 Z1623 32),(R (R Z2616 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3940 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4026,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1245,(R u34 Z2134 34),Z3447⟩,⟨⟨(R Z666 u79 79),Z4142,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1414,Z2362,Z3642⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2673,Z3839⟩⟩,⟨⟨⟨Z275,Z3959,Z275,Z275⟩,(R u82 Z1103 82),(R u119 Z1996 119),Z2989⟩,⟨⟨Z513,Z4046,Z513,Z513⟩,Z1280,(R u108 (R u107 Z2252 107) 108),Z3496⟩,⟨⟨Z718,Z4162,Z718,Z718⟩,(R (R Z1469 u31 31) u61 61),Z2450,Z3703⟩,⟨Z922,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3906,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),Z1882,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z320,Z3984,Z320,Z320⟩,(R u119 Z1168 119),Z2043,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u108 Z604 108),Z4095,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1344,(R Z2300 u61 61),Z3560⟩,⟨(R u32 Z783 32),(R u62 Z1510 62),(R u34 (R u18 Z2551 18) 34),Z3786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3924,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),(R u34 Z1912 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4009,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1202 32),(R Z2088 u43 43),Z3339⟩,⟨⟨Z637,Z4128,Z637,Z637⟩,(R u32 Z1395 32),Z2333,Z3615⟩,⟨Z816,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u119 Z2633 119),Z3816⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1070,Z1959,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4030,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,(R u98 Z2151 98),Z3458⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1428,(R Z2376 u126 126),Z3665⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,Z2691,Z3849⟩⟩,⟨⟨⟨Z287,(R Z3964 u79 79),Z287,Z287⟩,(R u82 Z1114 82),Z2011,Z3071⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,Z1288,(R u108 (R u107 Z2256 107) 108),Z3506⟩,⟨Z722,Z1478,(R (R Z2460 u44 44) u64 64),Z3735⟩,⟨Z935,(R u108 (R u98 Z1836 98) 108),Z2753,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3911,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),Z1892,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,Z1182,Z2051,Z3318⟩,⟨⟨Z612,Z4105,Z612,Z612⟩,(R (R Z1366 u31 31) u59 59),Z2311,Z3575⟩,⟨(R u32 Z787 32),(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2577 82) 98),Z3792⟩⟩,⟨⟨⟨Z172,Z3931,Z172,Z172⟩,Z1038,(R u34 Z1924 34),Z2898⟩,⟨⟨(R u1 Z421 1),Z4013,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1218,Z2096,Z3408⟩,⟨⟨Z650,Z4133,Z650,Z650⟩,(R u32 Z1401 32),Z2342,Z3619⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 (R u1 Z1669 1) 34),Z2653,Z3828⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3951,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),Z1971,Z2965⟩,⟨⟨(R Z483 u2 2),Z4036,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1262,(R u98 Z2160 98),Z3464⟩,⟨⟨Z695,Z4150,Z695,Z695⟩,(R Z1441 u96 96),(R Z2381 u126 126),Z3682⟩,⟨(R u82 Z906 82),(R u107 Z1781 107),Z2699,Z3860⟩⟩,⟨⟨⟨Z302,(R Z3971 u79 79),Z302,Z302⟩,(R u82 Z1121 82),Z2017,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨Z546,Z4058,Z546,Z546⟩,(R u18 Z1299 18),(R u108 Z2261 108),Z3525⟩,⟨Z735,(R (R Z1495 u95 95) u125 125),Z2476,Z3749⟩,⟨Z940,(R u108 (R u98 Z1840 98) 108),(R u62 Z2767 62),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3897 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,Z1866,Z2795⟩,⟨⟨Z310,(R Z3976 u79 79),Z310,Z310⟩,Z1135,Z2028,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z559 u79 79),Z4063,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1319 82),(R u108 Z2275 108),Z3542⟩,⟨(R Z750 u31 31),(R u32 Z1501 32),Z2511,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z999 82),(R Z1901 u97 97),Z2871⟩,⟨⟨Z400,Z4000,Z400,Z400⟩,(R u32 Z1190 32),Z2056,Z3325⟩,⟨⟨Z622,Z4110,Z622,Z622⟩,Z1381,(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨Z792,(R u32 Z1617 32),Z2597,Z3801⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3936,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1048,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,(R Z2115 u97 97),Z3437⟩,⟨⟨Z663,Z4138,Z663,Z663⟩,(R u32 Z1411 32),Z2356,Z3637⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2665,Z3833⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3956,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),Z1985,(R u62 Z2972 62)⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,Z1273,(R u107 Z2211 107),Z3491⟩,⟨⟨Z707,Z4158,Z707,Z707⟩,Z1453,(R u63 Z2398 63),Z3691⟩,⟨(R u82 Z914 82),Z1799,(R (R Z2721 u55 55) u61 61),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3901,(R u65 Z28 65),(R u65 Z28 65)⟩,Z965,Z1875,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z317,Z3981,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),Z2039,(R u62 Z3197 62)⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,(R u82 Z1332 82),Z2285,Z3550⟩,⟨(R u32 Z780 32),Z1506,(R Z2538 u97 97),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3921,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z404,Z4006,Z404,Z404⟩,(R u32 Z1197 32),Z2070,Z3333⟩,⟨⟨Z632,Z4125,Z632,Z632⟩,(R (R Z1392 u95 95) u123 123),Z2330,Z3596⟩,⟨(R u32 Z796 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3808⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3941,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,(R u98 Z1949 98),Z2948⟩,⟨⟨(R u65 Z447 65),Z4027,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,(R u34 Z2135 34),Z3451⟩,⟨⟨(R Z667 u79 79),Z4143,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1418,Z2364,Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z3840⟩⟩,⟨⟨⟨Z281,(R Z3961 u79 79),Z281,Z281⟩,(R u82 Z1107 82),(R u119 Z2000 119),Z2995⟩,⟨⟨Z517,Z4047,Z517,Z517⟩,Z1282,(R u108 (R u107 Z2253 107) 108),Z3498⟩,⟨⟨Z719,Z4163,Z719,Z719⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2456 u44 44) u64 64),Z3704⟩,⟨Z924,(R u98 Z1826 98),(R u119 Z2738 119),Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3908,Z88,Z88⟩,(R u18 Z972 18),Z1886,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z323,Z3985,Z323,Z323⟩,(R u119 Z1171 119),Z2044,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R u108 Z606 108),Z4097,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1349,(R Z2302 u61 61),Z3561⟩,⟨Z784,(R u32 Z1512 32),(R u34 (R u18 Z2557 18) 34),Z3787⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u34 Z1916 34),(R u119 Z2891 119)⟩,⟨⟨(R u1 Z411 1),Z4010,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1205,(R u107 Z2091 107),Z3341⟩,⟨⟨Z639,Z4129,Z639,Z639⟩,Z1398,(R u62 Z2335 62),Z3616⟩,⟨Z818,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3945,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1072,Z1962,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z455,Z4031,Z455,Z455⟩,Z1256,(R u108 (R u98 Z2154 98) 108),Z3460⟩,⟨⟨Z690,Z4147,Z690,Z690⟩,Z1429,(R Z2378 u126 126),Z3668⟩,⟨(R u82 Z901 82),(R Z1768 u43 43),Z2693,Z3854⟩⟩,⟨⟨⟨Z288,(R Z3965 u79 79),Z288,Z288⟩,(R u82 Z1115 82),Z2013,Z3086⟩,⟨⟨(R Z536 u43 43),Z4055,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u18 Z1290 18),(R u108 (R u107 Z2257 107) 108),Z3517⟩,⟨Z723,Z1479,(R (R Z2461 u44 44) u64 64),Z3738⟩,⟨Z936,(R u98 Z1837 98),(R u62 Z2755 62),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3912,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),Z1893,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z333,Z3994,Z333,Z333⟩,(R u32 Z1184 32),Z2052,Z3319⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,(R (R Z1367 u31 31) u59 59),Z2320,Z3577⟩,⟨Z788,Z1532,(R u98 (R u82 Z2583 82) 98),Z3793⟩⟩,⟨⟨⟨Z175,Z3932,Z175,Z175⟩,Z1039,(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4014,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,(R u107 Z2102 107),Z3412⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,Z1403,(R u62 Z2343 62),Z3620⟩,⟨Z830,(R u34 Z1719 34),Z2654,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3952,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),(R Z1979 u55 55),(R u62 Z2966 62)⟩,⟨⟨Z486,Z4038,Z486,Z486⟩,Z1264,(R u98 Z2161 98),Z3465⟩,⟨⟨Z697,Z4153,Z697,Z697⟩,(R Z1442 u96 96),(R u63 Z2385 63),Z3683⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),Z2700,Z3861⟩⟩,⟨⟨⟨Z305,(R Z3972 u79 79),Z305,Z305⟩,Z1126,Z2019,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4059,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u18 Z1303 18),(R u108 Z2262 108),Z3536⟩,⟨(R Z745 u31 31),(R (R Z1496 u95 95) u125 125),(R u108 Z2479 108),Z3756⟩,⟨Z941,(R u98 Z1841 98),(R u62 Z2768 62),Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
