import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1360113478899384334) (lf 12617996333166656798742) (lf 83572547584016)) (node (lf 927837190414786698) (lf 1396146674501828630) (lf 127558852591782) (lf 1884262)) (node (lf 963870386419851410) (lf 106115557073053) (lf 1693419988130267224) (lf 963870386419851410)) (node (lf 4362346521) (lf 14027432077) (lf 3440961) (lf 4362346521))) (node (node (lf 1812062219) (lf 35737416605713) (lf 5973385241) (lf 113259898847256)) (node (lf 5570224147) (lf 66524816023607) (lf 128108608430249) (lf 5570224147)) (node (lf 1269787) (lf 12953518256) (lf 3129438) (lf 1269787)) (node (lf 127005875314855) (lf 1712209) (lf 3490127) (lf 127005875314855))) (node (node (lf 86321394720907) (lf 106114751733905) (lf 1810635) (lf 105563719991326)) (node (lf 117108525703317) (lf 106115288719529) (lf 62129722695729) (lf 117108525703317)) (node (lf 990878240020267148) (lf 126457663258823) (lf 3424537) (lf 990878240020267148)) (node (lf 12416524425) (lf 132505178579089) (lf 3309929) (lf 12416524425))) (node (node (lf 43433863536651) (lf 1482805) (lf 6376054815) (lf 136351656640566)) (node (lf 47830836371463) (lf 172627352436762) (lf 203417436569650) (lf 47830836371463)) (node (lf 18144022470673) (lf 181424519471114) (lf 3309867) (lf 18144022470673)) (node (lf 7315267629) (lf 6241853525) (lf 3449251) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 97318524477583) (lf 118211661586583) (lf 100065222246416)) (node (lf 97316511015049) (lf 101717107859607) (lf 62129454243913) (lf 2031736)) (node (lf 84628054252200188107210760) (lf 1581121) (lf 136905641238745) (lf 84628054252200188107210760)) (node (lf 1482921) (lf 44535523106831) (lf 3547567) (lf 1482921))) (node (node (lf 5033385995) (lf 62126769446929) (lf 136903762043093) (lf 131951596797976)) (node (lf 14161191059) (lf 35737953542169) (lf 1117020816129196200) (lf 14161191059)) (node (lf 87421711769747) (lf 1745101) (lf 3227907) (lf 87421711769747)) (node (lf 126456052383911) (lf 5436465169) (lf 3490135) (lf 126456052383911))) (node (node (lf 112711552835723) (lf 7084346957107568115856) (lf 1663131) (lf 1294366)) (node (lf 954862087519248530) (lf 136901614297241) (lf 1657386792527921200) (lf 954862087519248530)) (node (lf 990895282651824268) (lf 7047094345) (lf 3408159) (lf 990895282651824268)) (node (lf 3154485291) (lf 1080978823360118928) (lf 3375473) (lf 3154485291))) (node (node (lf 87420906365067) (lf 12416622771) (lf 1585318752055656528) (lf 1572928)) (node (lf 87421443301523) (lf 4362575917) (lf 991349) (lf 87421443301523)) (node (lf 35736342749209) (lf 13893197963) (lf 3359031) (lf 35736342749209)) (node (lf 15906218155) (lf 16443416787) (lf 3391869) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 96768768655502) (lf 118211594469526) (lf 126453501706256)) (node (lf 114910844559497) (lf 101167352037526) (lf 66528037642313) (lf 114910844559497)) (node (lf 101715094462601) (lf 1441187618913452064) (lf 136905573990584) (lf 101715094462601)) (node (lf 30239724216359) (lf 12322848423038629232654) (lf 3342661) (lf 30239724216359))) (node (node (lf 13624254603) (lf 106114751783081) (lf 136903762043033) (lf 105563585773596)) (node (lf 12013756563) (lf 66524816023577) (lf 7584194605) (lf 12013756563)) (node (lf 10537361547) (lf 56630687948871) (lf 3416479) (lf 10537361547)) (node (lf 7046897705) (lf 7583965257) (lf 3408225) (lf 7046897705))) (node (node (lf 918828892453732493) (lf 3691421747) (lf 761933) (lf 1425454)) (node (lf 30238650343447) (lf 136902151184553) (lf 132506789224625) (lf 30238650343447)) (node (lf 10551960966121102983182) (lf 13490512009) (lf 3522847) (lf 10551960966121102983182)) (node (lf 11678351531) (lf 5839167571) (lf 3539313) (lf 11678351531))) (node (node (lf 113810124972175) (lf 12685090997) (lf 23757373539) (lf 126457662455886)) (node (lf 118208171548823) (lf 499765) (lf 8121131061) (lf 118208171548823)) (node (lf 4362346527) (lf 6241787981) (lf 3211577) (lf 4362346527)) (node (lf 12684992653) (lf 16443482325) (lf 3539325) (lf 12684992653)))) (node (node (node (lf 109962438246537) (lf 35737416622121) (lf 8120901719) (lf 85772107743256)) (node (lf 936845489248256140) (lf 31339772813337) (lf 132506789404873) (lf 936845489248256140)) (node (lf 972878684850667668) (lf 106115490054320) (lf 208914994790492) (lf 972878684850667668)) (node (lf 56628003266567) (lf 936862535504150670) (lf 3244363) (lf 56628003266567))) (node (node (lf 11476885643) (lf 132504104607919) (lf 1117012018962530456) (lf 1277980)) (node (lf 86321931657363) (lf 94300641436780481642561560) (lf 16108069036) (lf 86321931657363)) (node (lf 85837127663781805736280076) (lf 127007486189767) (lf 3547567) (lf 85837127663781805736280076)) (node (lf 15637749927) (lf 114912858316945) (lf 3539297) (lf 15637749927))) (node (node (lf 43432789811215) (lf 417811) (lf 778327) (lf 117659958689846)) (node (lf 30238650327059) (lf 4093992987) (lf 132506722107568) (lf 30238650327059)) (node (lf 10671571086) (lf 15638143177) (lf 3309861) (lf 10671571086)) (node (lf 4094009387) (lf 14430134419) (lf 3539315) (lf 4094009387))) (node (node (lf 113811198697611) (lf 16443220149) (lf 128108608413863) (lf 126458199326806)) (node (lf 118209782145171) (lf 4362575925) (lf 16443408564) (lf 118209782145171)) (node (lf 2214830097) (lf 14027432139) (lf 3506491) (lf 2214830097)) (node (lf 26941189349391) (lf 48934106587159) (lf 3441023) (lf 26941189349391))))) (node (node (node (node (lf 1204363) (lf 1360112928808026126) (lf 12617996332616565440534) (lf 85771570872336)) (node (lf 927837191354318991) (lf 1396146674501730326) (lf 15503769766) (lf 131956831289446)) (node (lf 1253401) (lf 105565801316508) (lf 1693419988130267192) (lf 1253401)) (node (lf 4362346513) (lf 15906611405) (lf 3473729) (lf 4362346513))) (node (node (lf 2885804043) (lf 62126769446957) (lf 8120901705) (lf 117657945423896)) (node (lf 5570256915) (lf 31339772715033) (lf 136905372803273) (lf 5570256915)) (node (lf 2080612379) (lf 178126521466952) (lf 3162371) (lf 2080612379)) (node (lf 127005875364007) (lf 5436465229) (lf 3539279) (lf 127005875364007))) (node (node (lf 95117487743115) (lf 132504104607913) (lf 14832722075) (lf 113260301500446)) (node (lf 117110136316053) (lf 106115288719513) (lf 62129722499121) (lf 117110136316053)) (node (lf 990895282651873428) (lf 126458200129735) (lf 3391773) (lf 990895282651873428)) (node (lf 15637881001) (lf 132505178546321) (lf 3244397) (lf 15637881001))) (node (node (lf 25840603750407) (lf 4094107701) (lf 6375989279) (lf 113262583201856)) (node (lf 47832447049751) (lf 172626681348122) (lf 203417436438578) (lf 47832447049751)) (node (lf 35736342749213) (lf 13893214411) (lf 3359023) (lf 35736342749213)) (node (lf 7315365933) (lf 5973385237) (lf 3187075) (lf 7315365933)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 118761685926086) (lf 105562780467216)) (node (lf 97316510998665) (lf 100617327796375) (lf 62129454243881) (lf 136355548954736)) (node (lf 84122774184073) (lf 35738222010417) (lf 136904835801273) (lf 84122774184073)) (node (lf 1482925) (lf 12322848423588720623686) (lf 3178821) (lf 1482925))) (node (node (lf 9597722763) (lf 106114751783085) (lf 119311441764505) (lf 136349643374616)) (node (lf 10403111059) (lf 66524816023605) (lf 1117024664621220008) (lf 10403111059)) (node (lf 87421711769739) (lf 14228750536) (lf 3293443) (lf 87421711769739)) (node (lf 3288670247) (lf 62127843434513) (lf 3539287) (lf 3288670247))) (node (node (lf 95118293082253) (lf 8855234388183685070992) (lf 120960373571738) (lf 131951999451166)) (node (lf 1237015) (lf 106115288703129) (lf 1657386792527724592) (lf 1237015)) (node (lf 1302559) (lf 14027399367) (lf 3440927) (lf 1302559)) (node (lf 3154468875) (lf 1080978823360086160) (lf 3457393) (lf 3154468875))) (node (node (lf 96216999387275) (lf 12685058227) (lf 1585318752055656480) (lf 131954281152576)) (node (lf 100615582834835) (lf 4362575901) (lf 8121131093) (lf 100615582834835)) (node (lf 2214846489) (lf 113263389532298) (lf 3424567) (lf 2214846489)) (node (lf 12685025453) (lf 14295916693) (lf 3416479) (lf 12685025453)))) (node (node (node (lf 22541666230281) (lf 96218677297294) (lf 1777753) (lf 1179664)) (node (lf 792713258540826760) (lf 100617260679318) (lf 66528037642281) (lf 792713258540826760)) (node (lf 119307280507017) (lf 1441187618913386528) (lf 136904768684216) (lf 119307280507017)) (node (lf 56628003282983) (lf 114912858300615) (lf 3162439) (lf 56628003282983))) (node (node (lf 10403045515) (lf 97318524493969) (lf 136903762026649) (lf 113260167282716)) (node (lf 14161240211) (lf 66524279021593) (lf 7315497005) (lf 14161240211)) (node (lf 10671579283) (lf 12027736546106405347334) (lf 3449251) (lf 10671579283)) (node (lf 11879653543) (lf 5436416017) (lf 3440993) (lf 11879653543))) (node (node (lf 1171471) (lf 434227) (lf 761885) (lf 131953073193006)) (node (lf 47830836387863) (lf 136902151184537) (lf 132506990739664) (lf 47830836387863)) (node (lf 10551960966121102950414) (lf 14564335817) (lf 3178789) (lf 10551960966121102950414)) (node (lf 11544125578) (lf 5839151123) (lf 3359091) (lf 11544125578))) (node (node (lf 113811198713999) (lf 12416622741) (lf 1892455) (lf 1687630)) (node (lf 118209782161559) (lf 4094009373) (lf 136905641074869) (lf 118209782161559)) (node (lf 35736342732825) (lf 5436448781) (lf 3277113) (lf 35736342732825)) (node (lf 15906349229) (lf 14832803989) (lf 3359103) (lf 15906349229)))) (node (node (node (lf 109962438312073) (lf 35737416622097) (lf 5973401625) (lf 86871619387416)) (node (lf 936845489248256136) (lf 66524279136309) (lf 132506789404841) (lf 936845489248256136)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 208914994790460) (lf 7969822186296669536392)) (node (lf 10847144907794660253702) (lf 114363102478478) (lf 3342667) (lf 10847144907794660253702))) (node (node (lf 13624369291) (lf 132503030849681) (lf 1117012018962432152) (lf 131951865233436)) (node (lf 117108257235091) (lf 106115288719541) (lf 15906472108) (lf 117108257235091)) (node (lf 103914386186389) (lf 127008023060679) (lf 3383707) (lf 103914386186389)) (node (lf 12416589993) (lf 132505178595529) (lf 3309923) (lf 12416589993))) (node (node (lf 43433863553039) (lf 100617462112403) (lf 778319) (lf 126456051843126)) (node (lf 47830836371475) (lf 3422904347) (lf 1085497268139327664) (lf 47830836371475)) (node (lf 10671538318) (lf 14564270217) (lf 3326245) (lf 10671538318)) (node (lf 7315234859) (lf 117661972979858) (lf 3252619) (lf 7315234859))) (node (node (lf 113811198828687) (lf 9002857885867424759956) (lf 15571148998) (lf 1753174)) (node (lf 118209782210711) (lf 4362575917) (lf 2039929) (lf 118209782210711)) (node (lf 4362346525) (lf 15906480331) (lf 3522875) (lf 4362346525)) (node (lf 11142049619144025096206) (lf 48934106488855) (lf 3473791) (lf 11142049619144025096206))))) (node (node (node (node (lf 1196170) (lf 97318524510375) (lf 119311441748167) (lf 86871082516496)) (node (lf 927837191354310794) (lf 1396146124410372118) (lf 1908841) (lf 136354877866086)) (node (lf 48932092846103) (lf 105565801250972) (lf 1693419988130136120) (lf 48932092846103)) (node (lf 160532187676712) (lf 8707854109071898132620) (lf 3506497) (lf 160532187676712))) (node (node (lf 5033287691) (lf 35737416572945) (lf 5973286937) (lf 126454038577176)) (node (lf 10134659219) (lf 66524279136297) (lf 136905372803241) (lf 10134659219)) (node (lf 2080595987) (lf 1679561) (lf 3187075) (lf 2080595987)) (node (lf 100067236446375) (lf 5436465225) (lf 3408215) (lf 100067236446375))) (node (node (lf 95118293049483) (lf 132503030800529) (lf 1728715) (lf 117658348077086)) (node (lf 117110136348821) (lf 136902151184567) (lf 62129454063665) (lf 117110136348821)) (node (lf 990895282651873420) (lf 5436416071) (lf 3490077) (lf 990895282651873420)) (node (lf 15637749897) (lf 1080978823360118984) (lf 3309933) (lf 15637749897))) (node (node (lf 43432789794823) (lf 3825639445) (lf 6241853521) (lf 117660629778496)) (node (lf 47832446984199) (lf 1548349) (lf 203416228479026) (lf 47832446984199)) (node (lf 2214846493) (lf 113813212455051) (lf 3457327) (lf 2214846493)) (node (lf 11879686315) (lf 7852433429) (lf 3219847) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 96768768688294) (lf 118761685926038) (lf 113259361976336)) (node (lf 114908697043081) (lf 101167352135846) (lf 66527500755017) (lf 114908697043081)) (node (lf 101715094462613) (lf 35737953509409) (lf 136905574121688) (lf 101715094462613)) (node (lf 12081004712) (lf 12322848423588720623630) (lf 3260741) (lf 12081004712))) (node (node (lf 10403029131) (lf 97318524526737) (lf 136903762043081) (lf 86871887822876)) (node (lf 12013723795) (lf 35737953443865) (lf 1941613) (lf 12013723795)) (node (lf 10671595675) (lf 1630279) (lf 3326211) (lf 10671595675)) (node (lf 3825541159) (lf 7583965261) (lf 3318163) (lf 3825541159))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 1810525) (lf 136350046027806)) (node (lf 30238247673875) (lf 136902151184565) (lf 1657386792259289136) (lf 30238247673875)) (node (lf 17044242358287) (lf 14564270279) (lf 3473695) (lf 17044242358287)) (node (lf 1342097980676988938) (lf 1080978823225868432) (lf 3482023) (lf 1342097980676988938))) (node (node (lf 113809185431691) (lf 12148170901) (lf 1585318752055590944) (lf 136352327729216)) (node (lf 118207768879251) (lf 532541) (lf 8121131061) (lf 118207768879251)) (node (lf 35736342749201) (lf 1679437) (lf 3506487) (lf 35736342749201)) (node (lf 11879686285) (lf 14832836821) (lf 3441021) (lf 11879686285)))) (node (node (node (lf 110511187435657) (lf 1450033) (lf 5973401685) (lf 131951059927056)) (node (lf 936828446616682632) (lf 1515577) (lf 13282160193960348811304) (lf 936828446616682632)) (node (lf 828746454143238280) (lf 1441187618644951072) (lf 1121530463204868280) (lf 828746454143238280)) (node (lf 30239724199943) (lf 114912858267791) (lf 3211591) (lf 30239724199943))) (node (node (lf 11476787339) (lf 132503030849705) (lf 136903761928345) (lf 117658213859356)) (node (lf 14161436819) (lf 94298575369917379513745432) (lf 1639371844329504812) (lf 14161436819)) (node (lf 10671579275) (lf 12027736550504451858438) (lf 3482023) (lf 10671579275)) (node (lf 12416524455) (lf 7583965201) (lf 3490145) (lf 12416524455))) (node (node (lf 17043571204103) (lf 3691405331) (lf 14832803997) (lf 105565330604086)) (node (lf 30238247673863) (lf 4094058539) (lf 132506990739632) (lf 30238247673863)) (node (lf 87421510402190) (lf 15638077641) (lf 3195173) (lf 87421510402190)) (node (lf 1417261) (lf 14430150867) (lf 3391859) (lf 1417261))) (node (node (lf 96217938911371) (lf 16443187381) (lf 1612345848116068390) (lf 131955220676686)) (node (lf 100615985488019) (lf 499757) (lf 16645005524) (lf 100615985488019)) (node (lf 2214830105) (lf 7315628109) (lf 3359035) (lf 2214830105)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3383707) (lf 1433647)))) (node (node (node (lf 1138699) (lf 62126769446959) (lf 66526426882073) (lf 100065759117336)) (node (lf 1543675923) (lf 35737953558569) (lf 136904835915977) (lf 1543675923)) (node (lf 972878684850667656) (lf 12953551032) (lf 208914994659388) (lf 972878684850667656)) (node (lf 100617059377319) (lf 114363102445710) (lf 3359055) (lf 100617059377319))) (node (node (lf 13624500363) (lf 106114751766673) (lf 1117012018828214424) (lf 136349911810076)) (node (lf 117108525670547) (lf 101717107974297) (lf 1974385) (lf 117108525670547)) (node (lf 103914386137229) (lf 127008023109831) (lf 3490065) (lf 103914386137229)) (node (lf 11879653513) (lf 114912858284177) (lf 3342691) (lf 11879653513))) (node (node (lf 25840603750411) (lf 12081062034) (lf 778271) (lf 1490998)) (node (lf 47832446984211) (lf 172627352502314) (lf 7852548179) (lf 47832446984211)) (node (lf 87421510402190) (lf 15638012041) (lf 3162407) (lf 87421510402190)) (node (lf 4094042157) (lf 1744981) (lf 3375481) (lf 4094042157))) (node (node (lf 783713206245908618) (lf 1499191) (lf 15571148966) (lf 131955757547606)) (node (lf 819742003801809042) (lf 4362575901) (lf 66528305946681) (lf 819742003801809042)) (node (lf 35736342700049) (lf 14832771277) (lf 3350935) (lf 35736342700049)) (node (lf 1360113478899417126) (lf 12617996333166656897094) (lf 3506559) (lf 1360113478899417126))))) (node (node (node (node (lf 1543626759) (lf 97318524510351) (lf 119311441649815) (lf 95667175669776)) (node (lf 82209907429036952849055752) (lf 101717107957911) (lf 66528037642343) (lf 1966192)) (node (lf 48932092846089) (lf 103915929829532) (lf 1693419987324829752) (lf 48932092846089)) (node (lf 1417385) (lf 1695823) (lf 3522881) (lf 1417385))) (node (node (lf 2885902347) (lf 62126769446953) (lf 8120901657) (lf 1245208)) (node (lf 12013707411) (lf 66524279136281) (lf 1080992019110232232) (lf 12013707411)) (node (lf 2080595979) (lf 1745097) (lf 3195139) (lf 2080595979)) (node (lf 126455515512999) (lf 7583965263) (lf 3424599) (lf 126455515512999))) (node (node (lf 112710479093899) (lf 132504104607889) (lf 1728667) (lf 126454441230366)) (node (lf 954862087250813074) (lf 136901614297257) (lf 1657386792527921232) (lf 954862087250813074)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 3359007) (lf 8117414155484147122316)) (node (lf 1400875) (lf 941365585509941392) (lf 3285391) (lf 1400875))) (node (node (lf 43433863667727) (lf 7852204085) (lf 6241853473) (lf 126456722931776)) (node (lf 84022336846697872777953286) (lf 4362575925) (lf 2007157) (lf 84022336846697872777953286)) (node (lf 18144022437905) (lf 13758980235) (lf 3522863) (lf 18144022437905)) (node (lf 12684992683) (lf 14564368595) (lf 3375485) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 118761685827734) (lf 117657408552976)) (node (lf 114910844559501) (lf 101167352135830) (lf 66527500754985) (lf 114910844559501)) (node (lf 119307280507029) (lf 1441187618913452080) (lf 136905574121656) (lf 119307280507029)) (node (lf 1368103) (lf 12322848423588720590862) (lf 3293509) (lf 1368103))) (node (node (lf 11476770955) (lf 132503030849709) (lf 119311441666201) (lf 100066027552796)) (node (lf 14161207443) (lf 66524816023593) (lf 7584194637) (lf 14161207443)) (node (lf 10537361555) (lf 56630151028807) (lf 3350935) (lf 10537361555)) (node (lf 3825606697) (lf 5436448785) (lf 3375457) (lf 3825606697))) (node (node (lf 918828891648401546) (lf 1466419) (lf 761941) (lf 105564793733166)) (node (lf 17044108140551) (lf 106115288604825) (lf 132507057856689) (lf 17044108140551)) (node (lf 10551960966121102983190) (lf 15638012103) (lf 3490079) (lf 10551960966121102983190)) (node (lf 96218878664843) (lf 1728595) (lf 3506545) (lf 96218878664843))) (node (node (lf 96217938927759) (lf 16443154611) (lf 1585318751787155488) (lf 117661569302606)) (node (lf 100615985504407) (lf 4094074909) (lf 958549) (lf 100615985504407)) (node (lf 2214846481) (lf 6241755211) (lf 3522871) (lf 2214846481)) (node (lf 15906250925) (lf 16443449557) (lf 3506557) (lf 15906250925)))) (node (node (node (lf 92369178460297) (lf 35737416622125) (lf 5973401673) (lf 136349106503696)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 136905372803303) (lf 7674638247921714299016)) (node (lf 972861642219094152) (lf 106115557171377) (lf 7852499005) (lf 972861642219094152)) (node (lf 56628540203047) (lf 114363102478534) (lf 3162443) (lf 56628540203047))) (node (node (lf 13624270987) (lf 106114751783057) (lf 977398781112287384) (lf 126454307012636)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 132507057627309) (lf 7748434236364146507923)) (node (lf 85837127663781805736280084) (lf 118211393167559) (lf 3514795) (lf 85837127663781805736280084)) (node (lf 11342766217) (lf 132505178595533) (lf 3514795) (lf 11342766217))) (node (node (lf 25840603766799) (lf 450611) (lf 14832738461) (lf 113261912113206)) (node (lf 47832447000599) (lf 4094058523) (lf 132506990543024) (lf 47832447000599)) (node (lf 10671571094) (lf 14027399305) (lf 3227941) (lf 10671571094)) (node (lf 3288703019) (lf 118211795902611) (lf 3424627) (lf 3288703019))) (node (node (lf 113810124955787) (lf 12685058197) (lf 1612345298024710182) (lf 136353267253326)) (node (lf 118208171532435) (lf 499741) (lf 16645005492) (lf 118208171532435)) (node (lf 35736342732817) (lf 6241755149) (lf 3391803) (lf 35736342732817)) (node (lf 26941189349415) (lf 1761367) (lf 3408255) (lf 26941189349415)))) (node (node (node (lf 1006739467) (lf 62125695688721) (lf 8120901717) (lf 105563317338136)) (node (lf 1812127763) (lf 35737953558553) (lf 136904835915945) (lf 1812127763)) (node (lf 972878684850651272) (lf 12953551024) (lf 208914457788476) (lf 972878684850651272)) (node (lf 127005338443943) (lf 113813011087502) (lf 3457359) (lf 127005338443943))) (node (node (lf 7453250302387237781643) (lf 132504104607917) (lf 1810643) (lf 100066161770526)) (node (lf 99516339658901) (lf 136901614297269) (lf 62129722695761) (lf 99516339658901)) (node (lf 846763051944411276) (lf 117661570236615) (lf 3211543) (lf 846763051944411276)) (node (lf 15637815465) (lf 132505178595473) (lf 3424615) (lf 15637815465))) (node (node (lf 43432789794827) (lf 12215279762) (lf 6376054863) (lf 131953610063926)) (node (lf 30238650327047) (lf 172627352502298) (lf 7852417075) (lf 30238650327047)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 3244331) (lf 18144022470681)) (node (lf 3288702989) (lf 6241820755) (lf 3424633) (lf 3288702989))) (node (node (lf 927828394321764490) (lf 1396146674501828646) (lf 127558852591782) (lf 136353804124246)) (node (lf 963857191877664914) (lf 106115557138589) (lf 66527500640313) (lf 963857191877664914)) (node (lf 2214797329) (lf 15906513101) (lf 3375425) (lf 2214797329)) (node (lf 1360113478899417102) (lf 12617996333166656897046) (lf 3539327) (lf 1360113478899417102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a3610f82290c9d 0x1a34303821d0c15 0x1a3622d838a8c0f 0xe6a347c3530655) (w 0x7fa348c39f0696 0x17d42a3469380ae 0x189234ac57f0a8f 0x17d42bf4697884e)) (q (w 0x1a6e34a83128d33 0x1a7634584270c51 0x1a7e03983b90735 0x1a122c3c5390b0d) (w 0x17842ef46858d2e 0xcaa2c0c5810d2f 0x17d42b146a1885e 0x177c2f085b28ac7))) (q (q (w 0x177e24385008b67 0x1a8e0a985470b5d 0x14ee29d85f30a41 0x16ba352c5f50bb9) (w 0x17d42f946a78bea 0x1aae29085af0d53 0x17d42ba46ad88de 0x1a0c1da86108aeb)) (q (w 0x192c1da86048d5f 0x1aa635485dc8d63 0x1a942b446b38a42 0x1a960dc84aa8ad3) (w 0xde61ce83790d1d 0xcaa35ac5f50b91 0xcaa1dcc3b9077a 0x14e42a8436586ca)))) (q (q (q (w 0x14f62db853c877b 0x148235bc19703f9 0x14e42ff46b98bfa 0x15322a8c5510a42) (w 0x18ea2a6c5650b9a 0xcb41ce46bb85d6 0xde61bc839e8d7b 0x11bc35fc4ff0999)) (q (w 0x15fc2d785c9062a 0x1b0e07d815c8d83 0x1352187c2ed061d 0x69a362c4d906fe) (w 0xedc19546c78676 0x54a364c34b0682 0x1352365c16b01a2 0x68c23e46cd892e))) (q (q (w 0x195433384970d9f 0x1b46336866b0c9e 0x1b4e189869502a5 0x56a36ac0f102ad) (w 0x1ec0ac46d781e2 0x1b6e03a80048db3 0x161436ec5b70b69 0x167e2e6859e8dbf)) (q (w 0x1682370c2430641 0x14cc2b545a18b6e 0x15ae2f585768a67 0x156c191852f0b21) (w 0x1b8e19e83968aef 0x1a822fcc5f90a41 0x14d42b246a18856 0x1b9e09a80048dcb))))) (q (q (q (q (w 0x160428246e98266 0x1bb629b856c8dd7 0x152c2d3c5e10b4d 0x14cc2a546ef8802) (w 0x133429c85d08de3 0x15942e685fa8ba3 0x173610085658a42 0xc7a379c5390acd)) (q (w 0x68c14946f58456 0x1be612b82848def 0x1bee32c84190cc1 0x153a37ec5eb0bd1) (w 0x10c428845378a6e 0x15c42f285548a9f 0x1ec0ae4555830a 0x1c062c583228dff))) (q (q (w 0x14be0c2852f0ab5 0x99619182650b22 0x156e29885d509c5 0x1d40ac45a58b4a) (w 0x1c1607481568e07 0x1032383c6df0625 0x1dc002470987b2 0x1c3603a815c8e17)) (q (w 0xb7a387c2390635 0x4cc0ab471184ae 0x1238ac0f50e27 0x17d42ce47178266) (w 0x8fc18f47198b5e 0xe5c01b807c8e37 0x1bbc0a9407d873a 0x1c760d182128ddf)))) (q (q (q (w 0xe741cd8343007a 0x1a642f9471f80f2 0xbf434cc5210626 0xade2aa82b685fb) (w 0x322390c45d0c91 0x115c0a040c984da 0x8042a681528e47 0x1b2636484d88a9b)) (q (w 0x12a21ebc3d70819 0x1c9626b84d506aa 0x18da393c26f04b9 0x17f2394c6470246) (w 0x15440a945fd8b6e 0xd4c1ac84d88e57 0x1cbe29a85ca8e5b 0x1cc61dd849906bd))) (q (q (w 0x1cce19383290799 0x175a39ac21b0629 0xd404945d78bc2 0x17d42e94737805e) (w 0x13541bf84ba8ba7 0x13a428e45f589b2 0x14c629885e90e73 0x141a124c1bb0491)) (q (w 0x3dc002473b8bba 0x1cfe2f185228e7b 0x1d060c280010aa6 0x17523a1c4e90c99) (w 0xd6c00c45d58bd6 0x1494291800086b7 0x14961a583428a47 0x138a3a2c12d02b1)))))) (q (q (q (q (q (w 0x14941cd474789d2 0x7940e94525873e 0x1d2e12b82808e93 0x1d3614f82a10c55) (w 0x90c3a7c3070635 0xcaa3a8c1870312 0x14e42bd47538776 0x15ee15083148a73)) (q (w 0x1d561da821f0999 0x160a2cec6b50b39 0x83a29ac5cb0a6a 0x14e416e45838366) (w 0x165e2f185968b97 0x1ad626c84850a0d 0x194e329821b0c29 0x194a3abc1f5043a))) (q (q (w 0xa9c33646538c0e 0x1d6e07a81568eb3 0x1044206834d0681 0x16fe2f085be8ebb) (w 0x18c23afc33d073d 0xcdc1cb476185ee 0x135c0df84a88ec7 0x9d427c476589a6)) (q (w 0x5623b3c50d0a26 0x70c2534769826a 0x144a3b5c50d0a22 0x1b940ff476d837e) (w 0x159e2e885668edf 0xa4c14781b5034d 0x1dc610a83208ba3 0x1dce1908271063d)))) (q (q (q (w 0xc8c000873f0b15 0x1cfe135831c8b17 0x94612882550e81 0x1160228301027d) (w 0x6123bac06902b1 0x7ac18e45778aee 0x116c33947778642 0x1dee1a6833e8ef3)) (q (w 0x11ba383c70708d5 0x16dc2e7477d876a 0x14340e185108b9f 0x1e0612d828e8eff) (w 0x1aa629086a90a09 0x1aac235478389d2 0x4c15981088f0b 0xa0437881528027))) (q (q (w 0xace37583108213 0x6a375c3830975 0x125c26c435186a2 0x85424284d88f0f) (w 0x134c0f786ea8f13 0x73c0c6478b89b2 0xcaa3c6c19f000a 0x1e3e39684d5096e)) (q (w 0x10423c8c123029d 0x160c1094793867a 0xec019839a8b07 0x7060e080188f2b) (w 0x16a22dac5cf0b69 0x1bc414045cf8dda 0x1bc61d384c68ddb 0xc823cbc3a508dd))))) (q (q (q (q (w 0x17f42d447998482 0x14822fec4010a42 0x114c3c2479b8bee 0x17a42f585f68f3b) (w 0x17de28c85e98a42 0x146a2c8c5910645 0x1a9c234479f8bce 0x16dc2d445f38be6)) (q (w 0x17f607185fc8b53 0xb8c353c5390bfd 0x16242b742e38a42 0x148414085ff0adf) (w 0x1e8614a83208b13 0x102a3d1c56f0509 0xd0c1cb47a58682 0x1ea635985de8f4f))) (q (q (w 0x53a3d5c1a70519 0x68423e47ad81c6 0x11ea3d8c49f0f5f 0x1a9424147b3867e) (w 0x125c28646a588f6 0x1ede0dc84a68f6b 0x14022c7c58f0645 0xf0426b45b38b66)) (q (w 0x17ce2f985208f73 0xa02353c6a70a41 0x1a9c16f47bb81c6 0x1ef624285008d4f) (w 0x134a3dfc33d0815 0xcb41c747c1892e 0x1f1616285108f87 0x194a064c0a70191)))) (q (q (q (w 0x117436546538612 0x1cc619c87308d97 0x2295c52b0001 0x149c000452d8a5a) (w 0x629480008a4f 0x612294c5530309 0x15640c245538aae 0xc8e2c68322830b)) (q (w 0x14822abc5ff0a41 0x17ac2a145218bf6 0x15062f085408a87 0x164a2a2c5b70a89) (w 0x178c2ae45598bc6 0x149e2f285268abb 0x154a000c5db0001 0x171c19145538bb6))) (q (q (w 0x14ae2d6852a8647 0x14b22c6c5ad0b1d 0x11843d6452d8afa 0x163e23085fc8afb) (w 0x7bc0c384a909b1 0xd1c2bb45938976 0x123424785768b5b 0x16de05785d0891f)) (q (w 0x1e9a2e3c53b0afd 0x7bc25d45db86c6 0x14b22f0c4d309b2 0x178e0a980e101b6) (w 0xc7a17dc2fb0a5d 0x14d418945e58602 0x171c18a453585da 0x17ee1b1839a8bd7))))))) (q (q (q (q (q (q (w 0x17f635c8537029d 0x1e822e3c5c70621 0x1c2c0ac45ff842a 0x1e9e065840e8f43) (w 0x17123d6c0d707fd 0x1af22e2c4b50b1a 0x63235ec40100a6 0x12bc2bb47c785fe)) (q (w 0x7ac12544af8962 0x1eca258c321063a 0xbb434c47c9892e 0x1f3616285128f97) (w 0xc7a2dbc0b50b6d 0x165419a47cf842a 0x16561d385f2866b 0x10322f9c1b10929))) (q (q (w 0x60418847d181e2 0x12d62e184b48fa7 0x170e19d849908f5 0x13623eac247063d) (w 0x3cc20747d7848e 0xdc41b7838a8fb3 0x1f761bd836a8fb7 0x17ce28085f30a09)) (q (w 0xd823efc2470641 0x961c7838b004a 0x11f23f0c32d081d 0xc523f1c483069e) (w 0x2c414747e58afe 0x136e25684da8fcf 0x136a3f4c4fd0a39 0x12642f044db890a)))) (q (q (q (w 0x115419547eb864a 0x157c0e6445788ae 0x1aac236455f8aa6 0x942cb87008fdb) (w 0x1fc612c84e28fdf 0x11f23f9c2c50635 0x9a412e47f5834a 0x103a3fbc2930522)) (q (w 0x14423fcc33b085a 0xa5418a47fb8826 0x103c02987c28ffb 0x36c20147c382ba) (w 0x128c19540db87a6 0x10b4214832a8fff 0x200e24e847a9003 0x201623d834d0f65))) (q (q (w 0x10d621a84330655 0x1d9a403c2d30641 0xdf4347480987e2 0x128c3b3468f87da) (w 0xbb4188480b864e 0x203e1768312901b 0x11fc0da82890349 0x11d2144c513081e)) (q (w 0xb1c289447f890a 0x14d629a84cc9023 0x129e253818909f1 0x1faa409c3a109ad) (w 0xb24288481586a6 0x20660388158902f 0x69a40dc33d08f5 0x1eb240ec4a5092e))))) (q (q (q (q (w 0x139c28a47ad8836 0x207e01a839a8a2b 0x88e11182270a5d 0xc72410c0e302a5) (w 0xdec2694823858a 0x1d4e1db8752904b 0xcac1dd84a30bc1 0x1d8e1dd87628947)) (q (w 0xc7a1bdc37b0b25 0x20942f0459383e6 0xdee1bd8764904b 0x206a413c41908dd) (w 0x2ac3c94829892e 0xd6435240ab8166 0x16cc23746a588f6 0x200e19c88028b67))) (q (q (w 0xcaa415c3a10d59 0x764297482d86fe 0x141c2628314905f 0x1b7434b857f08de) (w 0x131635c85f90a76 0xed43be85b50999 0x20c624384cc8b6b 0x112a159c4e90565)) (q (w 0x14e4170483387b6 0x20de24b847a906b 0x1da241cc2d10a25 0x14c42d8483b80d2) (w 0xfbc27c453188d6 0x56a41ec50f0b63 0x1c40ad483f81de 0x210e05780049083)))) (q (q (q (w 0x77c1b983e304c9 0x77e09c8137035e 0x1982132c1290009 0xe400243e38562) (w 0x9960958264908b 0x14b2423c4e90cc1 0xc42424c125024e 0x1472425c2ab05f2)) (q (w 0xbe4188826784ce 0x85c10c8528909b 0xb9c1548310909f 0x85c10c818490a3) (w 0x1ef627487bc90a7 0x57242ac23b041d 0xe7a42bc13301d2 0x6a4109485980f2))) (q (q (w 0x1d24109485b8b06 0x34c37747498422 0x217611d82108ddf 0x10ea42fc19f08f9) (w 0xc8221cc439064e 0xc7221dc241059e 0x1792430c2ff0596 0xbfc18e4863847a)) (q (w 0x219e18087c690cb 0x832434c1b90351 0x7c4027486b833e 0x632027c1410286) (w 0x21be165886d859e 0x12438c3390655 0x5e431648738066 0x1436404850c90eb)))))) (q (q (q (q (q (w 0x1daa027c0bd009d 0x120a05ec767094e 0x159c10044a7867a 0x1c4e07b87128acf) (w 0x2b40024809800a 0x84c01c874890ef 0x21ee373815890f3 0x1d0243ec3d90eb9)) (q (w 0xdac225487f83b2 0x10f419483ed1103 0x22160d182909107 0x11ec24181b90349) (w 0x221e12b827e834b 0x222617581770625 0xcaa445c0f702ad 0x1ba40ac488d8676))) (q (q (w 0x224622c867a911f 0x1c2a449c33d0349 0x1de439088910e26 0x1c84448871310f6) (w 0x6d412e828e8e43 0x1de63fb81a70312 0xde243dc37d0799 0x103a1bcc3e7080a)) (q (w 0x1f82448c359069e 0x13a428148958826 0x226610d880e912f 0xeec2f0834f0739) (w 0x178624b847c8777 0x6240c381b30e9d 0x9723a7c28d034e 0xd341a1489b84d6)))) (q (q (q (w 0x227e0958158913b 0x228602d80670c09 0x228432180570c19 0x228e198838e9143) (w 0x1caa452c3ab0999 0x38c1ff48a780ce 0x19040b7860a9153 0x190c09186329157)) (q (w 0x4260718108915b 0x172e17685cb0aad 0x83a457c1330e09 0x1f8c19f48b190e6) (w 0xa4c058875a9167 0x199c1988664916b 0x6ec0da820c916f 0x22ce45984829173))) (q (q (w 0x22ee1d483b50ce9 0x22f631e84270c31 0x220a45fc8910951 0x220e1ec8411069a) (w 0x1e4a460c0b504b9 0x4a444548c387b2 0x231603480049117 0x231e33b83a90c2d)) (q (w 0x1032464c2d10641 0xd643db48cb81fa 0x144a466c50f0a22 0x13e41f783270f6e) (w 0xdc42d648cf919a 0x131c0ee81af04c6 0x776264851b0a32 0xf261e483250795))))) (q (q (q (q (w 0x121e5c329078d 0xe9c23644c780da 0x84401a81d28993 0x6ec0da81871172) (w 0x15662ac85288b5b 0x12aa1e1c3c30655 0xd6628581c306b2 0x104c20c85130c99)) (q (w 0xc0c0c583049173 0xc1613c83068607 0x18aa1aac3550955 0x188a468c4190836) (w 0x109c30d48d3884e 0x8c4160832091ab 0x22d607a88b491af 0x19fa460c26f1181))) (q (q (w 0x19ba468c8d111a6 0xa32469c6210836 0x106c31348d984de 0x237601a820c91b7) (w 0xa4414680ad04b9 0x237646e821091bf 0x238616882cd0319 0x238e0df81b90421)) (q (w 0x17d21ddc3250775 0x144c46848e5894a 0x60c30248e78826 0x3a400248e982e2) (w 0x22ae47488aa91d7 0x36a454c4611151 0x118441040db88c2 0x23960c388e49043)))) (q (q (q (w 0x1bba2edc3250bb5 0x11842f146ef88c2 0x1eb622c87ac8bc7 0x1652264c45b0991) (w 0x11e4434459588b6 0x180c1d4863291d3 0x23740f481d291db 0xaec18d48ef841a)) (q (w 0x23ce07a878091e3 0x9ac47ac1a711bd 0x23e60f3831e91ef 0x23ee0d1819d0e49) (w 0x233247ec1290eb5 0x2b444d48ff8346 0x18c2480c291051a 0xe4458490382ea))) (q (q (w 0x11f43f184aa920b 0x241e13583188957 0x1f9e07a87e70eb5 0x1b0a484c075113d) (w 0x3e443e490b8dd2 0x2436077815690fb 0x237a487c1a111bd 0x125c28749118366)) (q (w 0x2456037815a9227 0xa3248bc0790009 0x9bc147491984b6 0x219c18e491b8a1e) (w 0x247e0d184aa923b 0x248634084870d11 0x248e11582310319 0x6ec11582bb0319)))))))) (q (q (q (q (q (q (q (w 0x1ec63d8824c924b 0x1da2493c0f502b9 0xb94387476980ea 0x20f641e87cc8e1f) (w 0x13e2494c0f3051d 0xfc405e492b87d2 0x24be2438502925b 0x39a27ac3ef09e9)) (q (w 0x1642073c5270a7e 0x12dc26b453f8446 0x24ce079861a9263 0xa3a49ac21f0c09) (w 0x68c146493781f2 0x17a62f487389273 0x144a49dc3310c85 0x127c2d8c50f0b62))) (q (q (w 0x3ec442493d85a2 0x19c40cb8656927f 0x1fd624b87f48ce3 0x188a4a0c3c10655) (w 0x1802311c0e301a2 0x19624a1c17902ea 0x188e311861d01a6 0x1a8a32cc3bf09b1)) (q (w 0xa0a351c4c900ce 0x8c43f494581c6 0xc4a4a3c20103fa 0x9541424949843a) (w 0x20e624f883884ab 0x19aa3fdc4e70ff5 0x1a02303c7570c0e 0x8043abc65d032e)))) (q (q (q (w 0x253618786689297 0xc7a2f5c2a10bd5 0x1bc42a494f846e 0x254e11e831e92a3) (w 0x1632359c6b30a05 0xac43e9458d889e 0xbe617c82fa8fa7 0x1217dc4e90f51)) (q (w 0x114424749558256 0x1144227859092af 0x256e17c851a92b3 0x16323cbc4230f2d) (w 0xd24280458d88a2 0x66e006819a92bb 0x257e23e88e30955 0x4fa28cc58d0a31))) (q (q (w 0x4a438249618082 0x258e03781588e0b 0x83a48cc91911bd 0x14b44ac496580f2) (w 0x107c21184ae92cf 0x25ae095877492d3 0xe6a4b6c3691085 0x25c6036896f86d2)) (q (w 0x1f2a4b9c1270a45 0x154c25a4975842a 0x1b340f485f4896b 0x20d641a85568aa7) (w 0x25de22e81710b8d 0x18d422983a90fd9 0x25ee457800492f3 0x21b24bec3010319))))) (q (q (q (q (w 0x218418f83210602 0x21b4430892290db 0xc842d6886690db 0x114c3f645ad863e) (w 0x21924bfc721076a 0x1ec44742cd859a 0x260e06f85229303 0x27400383470b15)) (q (w 0x14741b9801f07ca 0x5440a7846b08da 0x1b742f38139026e 0x15e42ba85450a6e) (w 0xbdc091845305be 0xeb429f401f88ba 0x4641ad8114813b 0x14a209bc27104ee))) (q (q (w 0x85434c41398aba 0xdce390853a86b7 0x95c35343e58afe 0x1a4443d839a8a7f) (w 0x144c1f7878e8a8b 0x1f2a2bac9130bea 0xe0c1954579843a 0x19621c1c4d70e5a)) (q (w 0x64413f4659848e 0x4944b94191854a 0x260a3c7c5290e5b 0x4b40ab487b81b2) (w 0x260e0b8864492e7 0x61423884ed09c1 0x85410044e18b76 0x7f60e481fc89db)))) (q (q (q (w 0xe0a2ddc6230c89 0x1634429438387da 0x136425b87fe930b 0xf041e147ff89ae) (w 0xd6e390835a8783 0xd8419783a50715 0x1702197c59b0b22 0xa542e3438b8b1a)) (q (w 0x21da1e1c2ed0e42 0x68c442828d11ba 0x171e39087ca8b37 0x2336466826f119d) (w 0x1247dc8fb0419 0x70c3d7498781d6 0x26260ce88de8f5f 0x262e13582710519))) (q (q (w 0x4da04ac1130129 0x254c0c641138312 0x19da4a9c867026f 0x11ac23684190752) (w 0x38c376857c931b 0x1b4e02b86d28ddb 0x1b324c7c2970a51 0x1caa4c8c1f303d6)) (q (w 0x86c369499380b2 0x11ac20c86168da7 0x23b4413498d931a 0x209e4c684530c7a) (w 0x18521aec35d0031 0x22ee45d860d074e 0x263629d857f0e69 0xefc252824509b1)))))) (q (q (q (q (q (w 0x1d341f1861c848b 0x1d343ac861e87c7 0x188c06b861a8c3b 0x19c0a9474d87ee) (w 0x265610e86988eb3 0x1ab24cbc1970b99 0x22ec3564999874e 0x185c15086089337)) (q (w 0x1f7601e87dc933b 0x267e331805b0c15 0x17f24d0c37d078d 0xa42456c8a7115a) (w 0x80418a818f052a 0x269624b85129347 0x115622a80c10281 0x269e098812f0009))) (q (q (w 0x180a101c5650405 0x19da2b2c17b0306 0xbf24d4c6570542 0xe8435a42fd82f6) (w 0x15562aa82b88d6b 0x39a4d5c3d10b15 0x39e20083fd0142 0x13524d6c1650c61)) (q (w 0x7940c644d583e6 0x25e64bc860e935f 0x1a224d8c4190d51 0x24be3408687125e) (w 0x26ce0b2816f0c05 0x19ba49ac9350c95 0x62c125497992f2 0x21d4302424b8312)))) (q (q (q (w 0x114c35148759366 0x26ce0b287908d47 0x19f431a897f0c1d 0x26d6488832092ff) (w 0x26de0b8816b0c3d 0x26e60b881810c35 0x26ee0b581650c31 0x26ec30d81750c59)) (q (w 0x26f606988a69377 0x26fe31084270ced 0xea430b84270c01 0x2706235846d137e) (w 0x250c30c817f0c05 0x270e450872a9287 0x18ca4e2c4530c79 0x114c31d49c788a6))) (q (q (w 0x272e11e818c9393 0x11aa4e6c7830c99 0x23224e7c8d3138e 0xe9c34e49d18482) (w 0x26fe235846d137e 0x274e0b7817f0c35 0x274c302816b0c01 0x275e16086e093ab)) (q (w 0x31a4ecc41b0c49 0x276e09f814507e6 0x277611e823f1175 0x190c18d82471385) (w 0x18c09289669387 0x1cac2fe83b100ba 0x219c4e149df8cea 0x190c4e780d313be))))) (q (q (q (q (w 0x18124e1c10307ee 0x26f431649e1937a 0x1f7c4de864a93c7 0x270c1d483a713c2) (w 0x27742f249bd88de 0xfdc4e785e5831a 0x17944f149c38206 0x11bc4de82bb1386)) (q (w 0xc622f2c6ab08a6 0x169c35e49bd847a 0x34c35ec5f90e56 0x270c48e862c9387) (w 0x1ab42f284530742 0x1ab41d089c2939f 0xa5416289cd0bca 0xb144e645e5939e))) (q (q (w 0x26ec0b5891d052a 0x1e142f2c1030bca 0x17dc25f85009387 0x11a43a185f90d2e) (w 0x1f54325853b0b5e 0x219c30288230c9a 0x270c4dd89d302d6 0x1af225fc1030bca)) (q (w 0x12522f2c6ad0742 0x4c23783490716 0x1a5c2a085af0a02 0x15c0a9854b0a8e) (w 0x106c25f401382d6 0x1ab42fa89de8717 0x237c0dc81b30f0a 0x34c20d816b114e)))) (q (q (q (w 0x179416081870312 0xe2c069841b02d6 0xc6c18086348717 0x12560c6823f003e) (w 0x19bc33e88d11331 0x624183831c897f 0x7c418d4541830e 0x26f20f8c23d012e)) (q (w 0x7d425845e58602 0x102c284847a8bef 0x8fc26a831a8a13 0x103c23c86c489ab) (w 0x170c11f843d0656 0x1af621386888cdf 0x1794362c7c70639 0x1f56352840e8f8f))) (q (q (w 0x125c41b84070f99 0x1a1c3518638937b 0x26f42fb87c70ce6 0xb140fa87ab0cf6) (w 0xb1425846a38196 0xda4036875e9387 0x24dc4de89c3000a 0x7d43d586a30cf6)) (q (w 0x1a8e162838b02d6 0x26f612e826b1045 0x1532351c6a3015a 0x5ac3ef88a10ee2) (w 0x4c3c2454d8196 0x19fc468860f09d2 0xc82009c16b0206 0xcf440d807d09a2))))))) (q (q (q (q (q (q (w 0x32c1c581f50026 0xe5a009c4bd08e6 0x11e40f984bb06c6 0x91c32c84d70636) (w 0x1a8c2a68013077e 0x1f1c4564013831e 0x1536065816b0bee 0x102c1aa84450dc5)) (q (w 0x19ec19e881b0d4a 0xa343d580130a9a 0x4e351838b03ea 0x54c02b87830c2d) (w 0x63443188ac851b 0x1544146454d82d6 0xa36065816b0d7a 0xe841cc8351012d))) (q (q (w 0xda403680430d5a 0x1af40c6823d000a 0xa3433d80f90a9a 0x40c00982950576) (w 0x1a8c065838b02d6 0x10e098844a8027 0xa2c12e898b0639 0x4e00980ad050e)) (q (w 0x25e162891b1079 0x26f2143c1f51039 0xb141478411016a 0xa1c46684790cf6) (w 0xb141478291012e 0x23c410a85cc850f 0xa440c7828f04d6 0x13540c6428b9142)))) (q (q (q (w 0xf640d3841108f2 0x7d4145825d092a 0xa3c127816b0716 0x206a145c0130522) (w 0x141b486e309a2 0x96c478867b034e 0x69a146c1f504d6 0x97424a83d90f26)) (q (w 0x93c14881f5051a 0x1f7c1454495851e 0x5ac1c58013092a 0x103c1f387528517) (w 0x1f63c9833d00fa 0x125633f88d10f05 0x112a26ac4a71101 0x1d7445f84d90726))) (q (q (w 0xca40c6823f09aa 0x10341a6843d07da 0xc05880b50822 0x13621a6c7f70526) (w 0xf541e3841108f2 0x63411f866f0652 0x170c08181f500fa 0x104c41587d680fb)) (q (w 0xf54208840d08f2 0x1f4081818d0cde 0x69c08182bb069a 0xa5415d8495069a) (w 0x4c14381f50516 0x1f6081816b0716 0xca40c683c503e1 0x10341a886c7087a))))) (q (q (q (q (w 0xc05a80850822 0xa3a042c28f04ba 0x27120f8c2bb0e7e 0x266a145c46b0f06) (w 0x4c143807d0d7a 0x2121a6c16b0716 0x7d425f829103e2 0xe2c009828700fa)) (q (w 0x2712042c10302d6 0x1aac4df828b084e 0xa5415d818d10c6 0xe2c0098287010a) (w 0xd3403e810302d6 0x7c619e87d4810b 0xa1c03e867b010a 0x1a22042c38b0026))) (q (q (w 0x12c414a834d8f06 0xe2c00982870d7a 0x18da03ec1f500fa 0xa421a8c4e90bbe) (w 0xa2a1c9c1f5034e 0x63443186ab0d7a 0x1f41c982950576 0x5ac0098287010a)) (q (w 0x25b437140138716 0x206c35283550f7e 0x16dc3bc407d867a 0x243a143c40d010b) (w 0x20ac26c428b8312 0x6240b588df0372 0xe2e00982c10486 0x1b74309877d0d0d)))) (q (q (q (w 0xe2c0b587990d72 0xa1a1c5c0130582 0x185c02b872b0196 0x237c0dc88e70f9a) (w 0xb04145818903ea 0x109c16087990826 0x5ac08180130716 0xe2e276831a8027)) (q (w 0x1abc30a84e90bbd 0xb0414543938c2e 0xf1e19e840e878b 0xc72208c53b0e75) (w 0x192221ec7ab11ee 0x126c2fa40138026 0x126e430897c892b 0x63225fc4070ef5))) (q (q (w 0x9e441144d590c2 0x21844be831c8a9b 0x1e1422986388aa3 0x18e22efc5510b9b) (w 0x177c31345f782ca 0x15442fb828b0026 0x177e14580130c4e 0x13822fbc0eb0f01)) (q (w 0x125c3e644e184a6 0x19be00986268cb3 0x19fe34484190cf5 0x1a8e12582790fe5) (w 0x201c41181eb0609 0x4641f580c8860b 0x3260798929081a 0x144431385510609)))))) (q (q (q (q (q (w 0x177c20980131072 0x19fe064867e860b 0x189c33f828b0aa1 0x4c2ef8413060a) (w 0x177e46788de860b 0x1d5233fc26b0f55 0x6244da46a5890e 0x10f22a8c66f0aa2)) (q (w 0x154418281f50a82 0xc0438d43058c92 0xb0415d818d087b 0x12ba2a8c3050a83) (w 0x17a428d858d09c2 0x175429d85e709d2 0x12bc28c44e18f36 0xbc42704519830a))) (q (q (w 0x140c24384930a32 0x107c21185dd0bce 0x154431487830a76 0xb14315829509d2) (w 0xb0415d818d03aa 0x138600983050586 0x186422982f70bd1 0xb0c162862b09c2)) (q (w 0x16d2009c013060a 0x13a43594305843e 0x16bc413897889c3 0xed44e445198a76) (w 0x17743c286ad0726 0x10644bf43938a76 0x10da2a8c4fb0726 0x205404b83ef080e)))) (q (q (q (w 0x196424b8913106e 0xfbe1b48004812f 0x10de1f7870b0735 0xfd422583630655) (w 0xa3c27b80a7016a 0x10dc09980f511e6 0x1e1439883a1089a 0x234421c85190d5a)) (q (w 0xf1448e8943002e 0xe2a00bc0970026 0x97404bc6f304d6 0x2044e080030b72) (w 0x972053c05303ea 0xf143c9828d07b2 0x25c2ab428d87ee 0xa34040800304ba))) (q (q (w 0x63c374815d00a6 0x5c07d828f0522 0x23d200bc01303ea 0x25e43283210486) (w 0x1ab4121c45311d9 0x134421b828d8f0a 0x23cc3e2850f0826 0x23d4135831b04de)) (q (w 0x7d404b874f0ea2 0x114c45e431b8026 0x250c14689c10717 0x1ab2146c53b0b5e) (w 0x10dc1d087ed0716 0x23cc18d8943051a 0x25c4a1875111ea 0x5e00b801303ea))))) (q (q (q (q (w 0x25e314841b0cf9 0xa3630183b50c75 0x18d218dc8db0cf5 0x12c21c5c6190836) (w 0x7d443283211222 0x92c48343c5802e 0x1802125c5df0e9e 0x1a7439784270d4a)) (q (w 0x1a8c28743f58d0a 0xc1431d4437907a 0x183a182c79d0c06 0x11b41da86010836) (w 0xbdc28e85ef0dba 0x142404b838b08a6 0x237c27c847907d2 0x104c28884e70d46))) (q (q (w 0x7d421b8485060a 0x25e00b83c51286 0x1e1435684530519 0x242a182c943051b) (w 0x103c0c7833d014e 0x114c07d828f0522 0xc1420988bd11a2 0xf144a18013012e)) (q (w 0xfd42904097802e 0x25c12583930d12 0x7d400b83c51286 0x25e41d8004802f) (w 0x5e00980170fce 0x3bc0ab887302b5 0x1f9c00240a791fa 0x3bc0ab815b0066)))) (q (q (q (w 0x5e00980170497 0xa364a188d10519 0xcc04080ab0009 0xa460d388b48157) (w 0x24c04c83570035 0x177435a89c486af 0x8fc29d87850d5a 0xb0415d88d1031a)) (q (w 0xa5416182c51286 0x2ac0ad4393802e 0xe4a055c0fb02ae 0x2ac1c9c0170a82) (w 0x276a1e2c1f50026 0x4ac0ac802b12fa 0xc141f4c8fd000a 0x7d405588d1078a))) (q (q (w 0xb1416182bb0026 0x1de2055c0170582 0xa32148c0fb0522 0x2ac148839307d2) (w 0xb0c15d801303ea 0x2ae00b82c1058a 0xd5a146c7150025 0x1a40ac802d1396)) (q (w 0xb04055828d000a 0x5c16180130576 0x5e0fa86068027 0x228a016c27d0e99) (w 0x11744d940ab88be 0xa4615f891a851b 0x1e5a182c1891279 0x1184084439388b6))))))))) (q (q (q (q (q (q (q (q (w 0xf160b686d28213 0x229a00fc165003d 0x116441343e988c6 0xcbe22d832e87eb) (w 0xf2a21bc3a90155 0x7a40c643cb864e 0x116649d86468873 0x116e343821f0c25)) (q (w 0x63222ec3e70895 0xeac055445f8582 0x1a244a185508157 0x8c448f4461846e) (w 0x21d42a8868888c7 0xc74183811301de 0x8ac23184610586 0x23441a64113846e))) (q (q (w 0x44c19082950586 0x44c49286c48227 0x117a1a6c22b0462 0x1dcc18f83210602) (w 0x4c3288113069a 0xd363b9818c8227 0x117e4eb86510472 0x19440f981e711f5)) (q (w 0x44c22f823f063e 0xc0437a41138026 0x118619687a683e7 0x118e46f81b311e9) (w 0xc7423181890cfd 0x25bc00244638642 0x229426686730742 0x8243098687090e)))) (q (q (q (w 0x9ac4c58681126e 0x248c29d85c9063a 0x44c2318237042a 0x1942089c3210d12) (w 0x121c27042098026 0x1a1434e8113052a 0x44c16182950f06 0x6244c441138d12)) (q (w 0x77625781dc8587 0x129c0f881b900f9 0x48c16f407d9036 0x8c42cd41b985ee) (w 0x44c48f81f18582 0x164c22f41138412 0x8e40fa88d70e4a 0x632160c1130412))) (q (q (w 0x7c42cd82bb11f2 0x8e416081a3041a 0xe12089c1130412 0x8c419040498092) (w 0x8260c7874883e3 0x225a15dc19d11b9 0x1a1434e85dd090e 0x1c22160c7830a76)) (q (w 0x26e4320438581f2 0x5fc305445f936e 0x199c17d866a88c7 0x18a417d8624890f) (w 0xb0616084870562 0xb04258c4270c4d 0x1b6c0ad42c18226 0xbec32344e181de))))) (q (q (q (q (w 0xbe4429869885f7 0xbe63c289590b1a 0x93c4948295125d 0x3cc20683cf09c6) (w 0x106420984e90cf6 0x1e6c2ea853b0bba 0x5c405382fa89ef 0x87417e83510af2)) (q (w 0x192c090890c85fb 0x724284c17105c2 0x113c246848f05f2 0xbb428e850108a2) (w 0xaac17e868309d2 0xb042438783055e 0x14ec2f385dd0ca2 0x72608985570a72))) (q (q (w 0x106433d80f3050d 0x72616081c90826 0x1f2c27484c30a35 0x14ec35685e705da) (w 0xbec47e84e0850f 0x17740bd817106a2 0x724243853b050e 0x1a620e4c1130582)) (q (w 0x123c0f081db0a12 0x114422785010a36 0x17742f385390556 0x14ec2ab87830bd2) (w 0x121c17684e90d06 0x72616081c90226 0xa1e14980b50fed 0x7260e484f70581)))) (q (q (q (w 0x187a034c06902b9 0x24343ba829388c6 0x187c07987088583 0x104c20c84270cf6) (w 0xbf605c811485f7 0x18c407781750c3d 0xd46019812b02b6 0x19ea231c9ad0c81)) (q (w 0x121e2098419081a 0x123e09580ef0c31 0x118c0bd81710c59 0x9b43ba896108c7) (w 0x191a12ec25d04d6 0x1a22135c66702e2 0x1d436141c98392 0x23f44b5800484db))) (q (q (w 0x1461db805089c3 0x215227bc03d103d 0x123417c450980d6 0x1e0c4258501055e) (w 0x15fc2fc869709d2 0x8d415d42f98a76 0x17a421189848577 0xbb417c87cb1096)) (q (w 0x19e2287c53b0afe 0x146a17cc3ff05f2 0x13a426dc50109b6 0x1f4c28b86a88a33) (w 0x14ec2bf87850562 0x145c28786248a2f 0x212c4c2451781e6 0xbb428e4541901e)))))) (q (q (q (q (q (w 0x15062a0855189d2 0x14ec2f3857f0846 0x32c28b82f88b27 0x112c1e785b70ef2) (w 0x113435c85a90ca2 0x1ef441242f98f0a 0x19a435683a105f2 0x44c29d85dd0392)) (q (w 0x3cc287868485f3 0x106433d83850ef2 0x194433482f90826 0x12b44ad42f98226) (w 0x12141a484d312b2 0x13a43c18501055e 0x14ec2ee83a10bce 0x72433486ad0f0a))) (q (q (w 0x25d4107450f8226 0x1b2228bc037007a 0x1d8c42c84a912ea 0x3cc3f044a987aa) (w 0x165c3138673004a 0x12a435c85a10e02 0x113423284510896 0x107c21385170aa2)) (q (w 0x14ec2f382bb0846 0x19ec2098385000a 0xbe4334850f0832 0x198a012c1130392) (w 0x1d4c1cb42f9916e 0x11962298630883f 0x1462254c1310b99 0xe841768699042a)))) (q (q (q (w 0x1ab42ee85e708ca 0x14097853b0f0a 0x164c33444a98952 0x8543fe80c88a1f) (w 0x143c32886691162 0x104c29d857f0962 0x44c01c84190cf6 0x106433d83850262)) (q (w 0x19ec1c280050826 0x44c25484130832 0x1492012c0250392 0x180201dc03b0066) (w 0x1dd4064c1830302 0x1992160c2c101de 0x1064468890d1306 0x55c16080048953))) (q (q (w 0x60424742c18eb6 0xcc1a8815b02f6 0xb0638a82c1000a 0xd461df8369072d) (w 0x17a2247c32d05f2 0x123415a895905e2 0x13a43c185010362 0x14b42b8853b0bba)) (q (w 0x100406d80e10a4e 0x7433d8419091e 0x17420d8c5f90b4e 0x19040d882b581e6) (w 0x9ac08181c904fa 0x22ac002825d08be 0x6c608980250582 0xcb419883510c85))))) (q (q (q (q (w 0xc3426e850486a3 0x1c0cc820108ee 0xd4420083fd01ce 0x1e0b8801d0832) (w 0x1bcc00382b50cf5 0x155c2ee85a70b7e 0x9740d8853b0bf2 0x22ac0e4827d000a)) (q (w 0x1944135845f0206 0x1e08980250582 0xb94046808b09b5 0x5422b81430282) (w 0x13a43c1829505fa 0xbec29d85dd0bce 0x117c05c80eb1156 0x9400382c108c6))) (q (q (w 0x1922003c1130392 0x94160800702e2 0xb0423189a70226 0x182a003c0250226) (w 0x2362b2863102f2 0x115404c80151281 0x1424020806b0e6e 0xefc1ce40158476)) (q (w 0x44c334409980e6 0x146c0ed895681cf 0x172c15583d10bd2 0x26c428084e305da) (w 0x14ec2f385dd0e86 0x1d720a1c5f90bae 0xbb433d84db077e 0x2dc12787430286)))) (q (q (q (w 0x177405c80eb0476 0x39c0b8853b0bce 0x22ac2318015000a 0x9ac0e4800708be) (w 0x2de08980250582 0xcb419880990c85 0xf3c1ec867b07fa 0x5c42fc85a7016e)) (q (w 0x9ac00a800501ce 0x1c22f88ab08c6 0x44c01282c10392 0x104c1c284a88133) (w 0x118c00a80050132 0xb040e4845f1156 0x269c0898025000e 0x44c01282c108c6))) (q (q (w 0x961e989aa802b 0x103204cc3bf12e1 0xdc1ce40b7888e 0x50e063814681cf) (w 0x51e3a480390895 0x16ea0ccc7af0515 0x24b43b5402d805a 0x9760bb86008363)) (q (w 0x9ae0b9817d0c05 0xe6212ec25d0c31 0x125c402428b8886 0x11f40d988e4856b) (w 0x31a0d9c7f5092e 0x9ac12e40a98152 0x97630e8654818f 0x180a135c1ed0499))))))) (q (q (q (q (q (q (w 0x19a2160c16d02c6 0x60c30942fb82e2 0xbee17d8648861b 0x18c430f815f0c81) (w 0x5a60b4861882bf 0xd4633481810c4d 0x1e144bb86fd0fd1 0x80a1e9c7210f36)) (q (w 0x2042101c721032e 0xb244944447894a 0xb443b688c888bf 0x5a60b1816885a3) (w 0xa4a0f8c2cf03e1 0x1aec33542938192 0x186c0b9862c88ef 0x18220afc15f02d2))) (q (q (w 0x12520b4c611032e 0x65c32f4173830e 0xfc43b541878d06 0x123e086813e891b) (w 0x5de31681770c09 0x5da24ac1710c99 0x1c840a741778582 0x54e3908152829f)) (q (w 0x11ba160c72107f9 0x1c8423543fd8e42 0x546390815088d7 0x11a2236c72108d9) (w 0x1c8420044698e42 0x100e39084028803 0x1b021ffc72107fd 0x1c841c6446f8e42)))) (q (q (q (w 0xe3e390838e871b 0x1caa1c8c7210721 0x1c843c244a98e42 0x136e39087068963) (w 0x1e4226ec7210f05 0x1c842c444e38e42 0x145e39086a88a1f 0x17e228cc7210aad)) (q (w 0x1c843cd453b8e42 0x155e39086b88aa3 0xb8a290c7210a41 0x1c842fe42e38e42) (w 0x15c639087da8acb 0x1fba2c4c7210f85 0x1c8435645938e42 0x16d639085ca8b2f))) (q (q (w 0x1fb22d9c7210b65 0x1c843d445b78e42 0x172e39085e88b77 0x17aa2e6c7210d4d) (w 0x1c842bc45d18e42 0x17a639086988af3 0x20d22f5c721132d 0x1c841e245ef8e42)) (q (w 0x17e63908992878b 0x26fa2fec7211381 0x1c844ca46078e42 0x14fe390853e8c3b) (w 0x1042009c7210025 0x1c843ce44118e42 0x44e39081128c53 0x1a298c7210a61))))) (q (q (q (q (w 0x1c8400a40078e42 0x18d6390898c802b 0x26620e4c7210391 0x1c8426246438e42) (w 0x19663908758898b 0x1002337c20f0ca1 0xb431f46798b52 0x59c377402d8c46)) (q (w 0x19f60b3860a8c47 0xe3a33fc05902a5 0x9d4495446188c2 0x50234cc7b5134a) (w 0x10942c846a38082 0x1b7c1fe46a58842 0x8542cd86508d4f 0xc4c4a48311052a))) (q (q (w 0x7960f287b08d53 0x1aae15f88d90a21 0x68c46e81e50e39 0x222434a815083cb) (w 0x96c49b46958246 0xf5e07c83d684b7 0x122356c067071d 0x23c1264049896e)) (q (w 0x12de2038512811f 0xb0a357c12302a1 0xc07f46b38376 0xf7c051858a8d6b) (w 0x340d6887e8147 0x8040ff809f004e 0xef4379815302a2 0x7bc3c3400d84c6)))) (q (q (q (w 0x1a9c39a409f8f82 0xc54006831283df 0x1bcc4d1400d8b0e 0xef428c43df8b0e) (w 0x1a9e37e85508b17 0xe3a35cc0031209 0x1aee1d383fd0e32 0x19b2349c21f0d25)) (q (w 0x14401f46bd802a 0xca41ed40518736 0x1b160d184828d83 0x9c43bf81e70319) (w 0x1e401f41e78a22 0x9c61b4879509ee 0x76e0f181db05c1 0x1f920f1c3e304b9))) (q (q (w 0xf94188425d86e6 0x5f60be863485c3 0xd2e3d9834b08f5 0x1afa1f2c9a90cc5) (w 0x1afe290825d0e5e 0x100a363c1670951 0x87412e46c98b52 0x156e2ad85508da7)) (q (w 0x1482240c32d0901 0x86c2f446ef8b3e 0xc8416281128deb 0x1c261b9879e8e0f) (w 0x21c238cc1a90419 0xee41cd839d06c6 0x1c861d383fc8e37 0xe72392c2a70a2d)))))) (q (q (q (q (q (w 0x1a9c28f472b80e2 0x116e22d82008e63 0x1cd620a84170b21 0x16da39bc58b02a1) (w 0x19e42ab473b88a6 0x172a39fc3310cf3 0xbb4398474d85ee 0xebc1d987008e63)) (q (w 0x177c2a688fe875f 0xdd61ba84b48767 0xb8a2a6c7a30a31 0x54c49a42e384ae) (w 0x1d3e37983bd03fe 0x173e20085cf0e95 0x5421a9c3530799 0xa5c14e82e90f1e))) (q (q (w 0x9742f483bd01be 0x14a21e6c5190952 0x53443d82df05ce 0x143c396898e8ea3) (w 0x14e412887510aca 0xa7402f80650a32 0xc4c18a83cd05d2 0xd7a128c3730afe)) (q (w 0x1a3c1c1435f8942 0xf362f486408707 0xffa250c22f0319 0x106c30045a58b4a) (w 0x184439f860e8ea3 0x1d5630e864a8c1f 0x1b425480170799 0x93c2e643cd80a6)))) (q (q (q (w 0xe3a2e6c0cb051e 0x35c20043ab8756 0x79425547598836 0xeca0f2c1a30332) (w 0xece08982c50346 0xb141d989011045 0x4c32841138226 0x1592089c1130027)) (q (w 0x8e438342c58b9a 0x1eda009c1130026 0x1064235411388f2 0x90416783188767) (w 0x19040b0860a8483 0x25a0b0c1770c62 0xaf42fb4177915e 0x2d605a840c857b))) (q (q (w 0x5223cc1630d29 0x13ec003401589f6 0x2b605680b4800f 0x54205ac0770799) (w 0xf3602b821b0d36 0x1736348882d0735 0x44a2fbc02b13b5 0x21dc4424113869e)) (q (w 0x1cec1c546959272 0x1bbc055438b8b2e 0x165c12184b08157 0x1a6e226844a8487) (w 0x1bbe42f81bf10d5 0x1a2a24ac4950cd9 0x1c1e32f866b0542 0x54a3adc2a11019))))) (q (q (q (q (w 0x8a430240cf819e 0x3b417e475d8c96 0x1dae213861e85fb 0xb02250c2350941) (w 0x218443a476d8662 0xf3c1ff477193aa 0x19ac1d386628eeb 0xfb61f6848c8ef7)) (q (w 0x164a246c1f11155 0x17a22c9c68d06de 0xe944ac46538ca6 0x14a2346c46b07fa) (w 0x6bc28f884d03c2 0x157a3bec3130622 0xb7c16e802703ae 0x186c158864c8abf))) (q (q (w 0xa54147892901f6 0x1e0607d89328eff 0x1d8a0efc34703bd 0x39e19b875301ce) (w 0x17a21a3c48d13a9 0x15ec344448d8eba 0x19b22bdc6690cba 0x1d7633586671062)) (q (w 0x47608e8273022d 0x18ea246c48d0c81 0x18c20b1c64b02c6 0xa9c158862f0026) (w 0x11b40ef846a8f07 0x15fc2d783130622 0xbac2a485470a86 0x150e3c1861883bf)))) (q (q (q (w 0x14a23c1c80b0f49 0xa5c14e884f03fa 0x72c030820283fb 0x37606e825480c3) (w 0x72e366837f0f0d 0x2112101c4190b2d 0x24544b1895101d2 0xdfe2d0839084ab)) (q (w 0x1b3604687451155 0x165a0e2c1c506b9 0x321aec3a902fe 0x45a3c2c21b00ae) (w 0x15c325411787ce 0x1e1428c478f8c2a 0x1e462d483fe8f0b 0x45a37ac2ed0de9))) (q (q (w 0x21a446e411787d6 0x130c39847958bea 0x165a3cbc5c70b6e 0x12aa35fc21d0d7e) (w 0x7720e1c47d0386 0x77615582af09fe 0x13fe30982290cd1 0x22923cdc1a31165)) (q (w 0x154396459d8b3a 0x16ca02ac153029e 0x130626084c312d2 0x1962261c12d0da9) (w 0x2b439345b381a2 0x2b64d287ab0a22 0xab610c82ad04b9 0x41c3528377010d)))))))) (q (q (q (q (q (q (q (w 0x155c29e85b70b2e 0xac421381ee810f 0x8142fa41078302 0xe9c1fd838e83df) (w 0x125c1a543778c86 0x9a437b43fb813e 0x82e0e3820a8a7b 0x522a9c4970aa5)) (q (w 0xebc1fe46598346 0x161426d86dd089e 0x143a1d7c80f05da 0xb5e2b282e105ae) (w 0x135a26dc16702a5 0x68c0e186c5072a 0x204c1c746a58b36 0x1a9433185210b3e))) (q (q (w 0x1b1419681a30386 0x4c327859b00a6 0x68c1c288b28d4b 0x136a1c2c0130c9e) (w 0x182c320866501a6 0xe14039807b094e 0x142c30f8519077a 0x1b3c0d186a50592)) (q (w 0x4c327859b00a6 0x81c01a88ef000a 0x81e009864f0346 0x1b140d184bf0d55) (w 0x19e420986aa870b 0xcb41c284a70cca 0x4c32781a30d8a 0x59c33f43858196)))) (q (q (q (w 0x3cc1de86410c3e 0x198c45985190d86 0x8ec268860b04e2 0x1fdc06583850956) (w 0x26bc0018039005e 0x66410382110e92 0x4c32786cf0346 0x12a4039867c82cf)) (q (w 0x17e407989d4840f 0x1d433188b30c82 0x182c065871d00f2 0x83437784ab0476) (w 0x4c32781a302ce 0x190420e862280eb 0x3ac07a86650c3e 0x182c03a800501f2))) (q (q (w 0xcb433684ab0476 0x1bbc0d1820d0d8a 0x193c0b3871d00a6 0x81c32040758026) (w 0x3ac07a88b30c3e 0x14c0d1801301f2 0x16741d542078196 0x1ac331860b04e3)) (q (w 0x1b44103800500f2 0x11cc13e807509f6 0x1b1419686cf090a 0x83410a871d00a6) (w 0x4c32781a302ce 0x199406986c680d7 0x198c03d84a70c82 0x182c164861f04e2))))) (q (q (q (q (w 0x1284116866b0386 0x221437b8269031a 0x1bbc029821500d6 0xcb40b3871d041a) (w 0x68c36786c5090a 0x562035c0130c9e 0x13a42dd40758bee 0x39e19380e682cf)) (q (w 0x70e02c84610cfd 0x12103c3cf0e8d 0xb72106c96b1116 0x9a612b888703ee) (w 0x2022138c2570b69 0x4c0d943859076 0x1186460840c883b 0x94e177825305bd))) (q (q (w 0x17a2177c4f504f5 0x1286335847702c6 0x201a25fc0670e6d 0xc3c32044db846e) (w 0x12d60f084b489eb 0x6bc12b82970abd 0xda422b804289f7 0x11fe23f85128abf)) (q (w 0x116a2cdc8d50c99 0x10c4230459d9142 0xb242a7845f01e6 0xbae17582e088c3) (w 0x8b6119822d0319 0x143a119c70d0009 0x8e43ca45bb84ae 0x1b0422545f78026)))) (q (q (q (w 0xc0f486eb0976 0x7a40e985f98072 0x19a4176851a8c47 0x12b425c85f709d2) (w 0x179c0f481d103a6 0x194067464f86e6 0x14b431383510c92 0x1974197845f04da)) (q (w 0x93c12b8259089e 0x17dc33485b50e62 0x74425d84b906da 0x7a40e98039003a) (w 0x188c2ab85a10a6e 0x12b40e386730d02 0x33e32786890fba 0x10e426786ab123d))) (q (q (w 0x66410887f7080e 0xc0d186cf0d8a 0xd60f481d1006a 0x1c3a12cc6f30a31) (w 0x8142a9426d852a 0x9c433044078bc2 0x10e6176870884e3 0x10e20f7c1ef08f9)) (q (w 0x19b2138c27109d2 0x1d1c16e82950e1e 0x146a21cc257110e 0x198432a850304da) (w 0x175c2f38439108e 0xdcc2b785390d2e 0x63c13885190a76 0x7bc24284cf11ba)))))) (q (q (q (q (q (w 0x112c01a83cf080e 0x12b437584b90bf2 0xe406787dd038e 0x11f201ac1e903a2) (w 0x74a067c8ef099e 0x74a01ac1e9006a 0x7a425d83b709ee 0x7a60f484b9006a)) (q (w 0x272136c2570cb9 0x594324409d8762 0x23ac4b941658c72 0x18a2203c96b04e3) (w 0x114c3a6443982ea 0x12e6297895888bf 0x1e8218fc867063d 0x15c2f544bb84ca))) (q (q (w 0x198c1758632899f 0x17e60e789648aa7 0x140e28185810621 0xc542c286dd08d9) (w 0x12cc28f46238cda 0xa040cd827e8967 0x9fe3b888aa8337 0x240a0d2c88d0349)) (q (w 0x17ca0c0c6270302 0x19842c688470b82 0x1706471818c8b1b 0x6322f9c2b10c69) (w 0x8bc4d287b504ea 0xa841884275846a 0x199636485568c9f 0x19f63e482b51015)))) (q (q (q (w 0x133a33fc2ed0ec1 0x17fc2f5421f843e 0x148410d876e899f 0x14c26386410c0a) (w 0x17fe26388aa8bd7 0xaa4043882f0e9d 0x146405a82ad0d62 0x14c1ea841f02fa)) (q (w 0x18140c1821b006e 0x10243c080130c82 0x245c32880050196 0x64c15b4087815e) (w 0x76437282630402 0x40c29086350bd2 0x1c04380ff0bd6 0x86c13e80530c8e))) (q (q (w 0x60c05789170ca2 0x1e00986410c0a 0xccc0ec81ad0ab1 0x7fc10084170022) (w 0x1b9413183ff0806 0x148431a85e90b4e 0xf3c0c1821b0a76 0x11cc00986410c0a)) (q (w 0x194402980cb0c8a 0x192c2428566810f 0x129c414881b031e 0xe843c081070c9a) (w 0x21c00280370dc6 0x4c320821b000e 0x2bc48b86510c0a 0x3fa003c053070e))))) (q (q (q (q (w 0x131c0034087815e 0x169c201832d073e 0xf3c06583690a76 0x21c4c38645015e) (w 0x107a05ac3d5010f 0xe7a073c0e706ca 0x21c204896d000e 0x1b41dc8398800f)) (q (w 0x2d44b6800701ff 0x2bc0438409000a 0x2bc263839e800f 0x32c45584a8810f) (w 0x14c00380870026 0x15e02b84a8800f 0x2bc1f78007073d 0x32c332867a800f))) (q (q (w 0x1c204832d079e 0x1c0578100800f 0x2d6101866c810f 0x54a083c21f0c25) (w 0x5f630a878f02de 0x15e308816f00ad 0x5f402b81070cb9 0x224c2ab85370c92)) (q (w 0x210c07f88590ca2 0x102400380cb083e 0x1e222808707aa 0x19ea02bc6b30499) (w 0x32c19684090806 0x1c2c1cf4087879e 0x2bc2ab85a9010e 0xc72003c445000e)))) (q (q (q (w 0x10bc2054087891e 0x404003855f066e 0x1c8a057c01301fa 0x43c09886a1008e) (w 0x3fe00980fd0202 0x47c083c1bd0641 0x3f40888106821f 0x3f4088891d0026)) (q (w 0x11443741078026 0x4c07e8107023e 0x9644a5404581fe 0x21a083c651034a) (w 0x11c08340318062 0x41e0e8803e810f 0x8540608031010e 0xc6405f818d0462))) (q (q (w 0x20c4508013021a 0x63412082310ca2 0x2bc08083190eee 0x3f402280bf021a) (w 0x7dc34940318026 0x21e3248613030e 0x1bcc450859d1296 0x44632880130a32)) (q (w 0x219c088833b06bd 0xd9c08341118792 0xc0404181110656 0x3fc057810103e2) (w 0x4c07e80c10216 0x114018813d10ce 0x43401888670f32 0xc600980fd008a))))))) (q (q (q (q (q (q (w 0x219c09d886f021d 0xa542dd40458602 0xc4022831d0196 0x197400980fd01fe) (w 0xb3c37040318026 0x247421e886e808b 0x4c07e8031008a 0x20e11f89308063)) (q (w 0x2272057c0bf027d 0x1c1e340c1880a 0x13ec40740ff8f7e 0x842083c2ed101a) (w 0x1a3c371410b846a 0x67c085410d81fe 0x43e1e084d68217 0xcb419e858f0cf5))) (q (q (w 0x3e607c88c28223 0x19ac32f875b0d15 0x19d41f286d28277 0x5f616382c2827b) (w 0xe2c12183a90ea1 0x61e20d83fc8307 0xbdc29841938752 0xe9419a41a588a6)) (q (w 0x37c1c683910a4e 0x6f62ab84a90b42 0xe5c205806d06a5 0x7e435741d1873e) (w 0x155c25085ef0a6e 0x58c23b863b0c96 0xe242cb41638cd6 0xc01841d98cf2)))) (q (q (q (w 0x1d600180748063 0x7c6318858b0d5d 0x7de18982d903fd 0x14dc2c386f302a2) (w 0xe6a0fcc5570a32 0x1e436788dd09a2 0xb244d241ff8346 0x104c20c831b0d12)) (q (w 0x22642c286dd07fa 0x1d7c18683a10cf6 0x87e00986690736 0xebc16d83f909c9) (w 0x1fdc238818f03f6 0x3842f1872d0b7a 0x32c10d83cd0cf6 0x158c2a382ed078a))) (q (q (w 0x5b444c857f0ba6 0x39a0b6c0130cd2 0x5b419e879307aa 0x1dc32483c50196) (w 0x19a4176821f00a6 0x264009801d0006 0xda40ff865108e6 0x16da00ec0990c26)) (q (w 0x4c1cb85ff0742 0xd0c1a7878a81cf 0x112c22680e7072a 0x1dc03c8779000e) (w 0xc1fb803b0a4a 0x32c3bc40e786d2 0x1924455815302db 0x1dc03c85570a6e))))) (q (q (q (q (w 0x264009800300a6 0x104c1fe41fb803a 0xa5435c80ac83ff 0x17a41888447042a) (w 0x113423289c50896 0x161c00980150b6e 0x155c36e81ff0a32 0x234009867f07aa)) (q (w 0xe843a983d50abe 0x1d8c04c80130736 0xda400e80e70cf6 0x1d54320401d83f6) (w 0x39e2f48668815b 0x7ee00986b9042a 0x48400e861d02c5 0x19fc0fd8651026a))) (q (q (w 0x4c33441638026 0x4c09a846302c6 0x4c0ac846282c7 0x1b403b816083f7) (w 0x2b20b0c01303f6 0x18740f840ad8cfe 0x11e430a41f18026 0x2b40f8866b0c76)) (q (w 0x1dc03c8651002e 0x58400e805300da 0x2b6009867f02c6 0x4c33f861d0cd1) (w 0x79600981e483e3 0x12da02bc01300ad 0x17ba0fdc291057e 0x71c31c848d0246)))) (q (q (q (w 0x9ac4b241ff8026 0x1b0c0ff803f0b06 0x4c1b481e50a4a 0x7c4329866a83cb) (w 0x58400e81e50ca2 0x58c05680130cfe 0x187423285b683cb 0xda41cd86870742)) (q (w 0x1944009867f02c2 0x7c60b180ad003a 0x7220ffc3690a49 0x7fc1ea844b07da) (w 0x237210fc32b06d2 0x87c03581a306b6 0x7c40fa869f0d22 0x58c0b080ad03ca))) (q (q (w 0x7400983690cfe 0xf5405e81c8815b 0xa1c0d181ff0182 0x2164348855f000e) (w 0x2b400e836900f2 0xc9419b81d082c3 0x2120b1c3690abe 0x54a042c163000e)) (q (w 0x14dc06586490bfe 0x155c02980770ef2 0x4c001808503fe 0xe5c1aa847a810b) (w 0x116a0e8c3391006 0x1cca0f2c05300da 0x63c0f2839b0d46 0x1c1ed828707d6)))))) (q (q (q (q (q (w 0x1bcc0e8855f08ae 0xda400181990a32 0x58404286510262 0x5120e8c01d015a) (w 0x206c1ac828f1136 0x4340b1802b000e 0x2140e8875f01fe 0xc056813102c2)) (q (w 0x195200ec01d06d2 0x216a042c5e90a7e 0xda43af801d0072 0x172c31140ad80f2) (w 0xfcc286827b052a 0xc0c226868f07e2 0x6342af844b0cfe 0x13442fb86cd07aa))) (q (q (w 0x1a4404c8753046a 0xc12f839b0742 0x74056885b039e 0x85403c83690ebe) (w 0x118c33f85e882c3 0x6c411b875d02b2 0x1a4422b868f0a8a 0x8541b4839b0742)) (q (w 0x58e03c83730b92 0x16dc4e489210999 0x6c61b985c910ea 0x1334244848b095d) (w 0xf8434e86850996 0x98413f85b707fa 0x1b7410a892310c2 0x7461b985c90aae)))) (q (q (q (w 0x6c40e888ab0af5 0x30437f83b9017a 0x58c225800707aa 0x21640b085190b0e) (w 0x1d7c1cd83a10d22 0x1e41b480ad003a 0x24c39940c1842a 0x6a40db802f0736)) (q (w 0x216446e88e90bea 0x1d7c060885b039e 0x24e00e807906d2 0x17a418882291339) (w 0x19a417685190b0e 0xc8428c85870276 0x112c00386ff068e 0x24c19583b906fa))) (q (q (w 0x6d40c485f5119e 0x30446e81a911d2 0x1a44056885b039e 0xda43af839b10b2) (w 0x462049c01d00f2 0xf9c1f581170382 0x118c33f8084815b 0x7409a81310242)) (q (w 0x1922042c6b9042a 0x15f432e40c18aca 0x155c2cb85371172 0x19ec060802d10de) (w 0x8dc115892304fe 0x1ae410988e9010a 0x740908039026a 0x1e41cd83a110b2))))) (q (q (q (q (w 0xc1a042c09306d2 0x8dc4a787730b5a 0x1ccc2a288328183 0xda403c839b0006) (w 0x30208bc0850126 0x30608b82370bf2 0x17e40b0c8e90be9 0x74060823911ba)) (q (w 0x2372060c36910b2 0x251432a416182c2 0x161c2b7831509ea 0x95c3a3864c82c7) (w 0xb0420186fb01c6 0x62633d85ab0bb2 0x58c14a811b03c5 0xf9c37f86990312))) (q (q (w 0x157c06283cf000e 0x7bc23e8051031e 0x6340b0821509a2 0x7433d8859065a) (w 0x42c00c839b0ea6 0x1b3434880930a4a 0xda404280990182 0x8bc2fc401980f2)) (q (w 0x7b401f40198032 0x160c0474051839e 0x23e03c8051007e 0x39a04cc68f08b9) (w 0x9cc09f815f0cfe 0x2640f38511023a 0x24427981590202 0x127c2e0824d0772)))) (q (q (q (w 0xbc102847d12be 0xc10a8051011e 0x7404985250736 0x30403c808506d2) (w 0x115423140518032 0x1a8a047c15906ae 0x462062c457018a 0x1c0c08083570186)) (q (w 0x19fc33482e1052a 0xee404c808f018a 0x74060839b0d22 0xc46e878d033e) (w 0x83c01780930a4a 0x1e41b4808500a2 0x1a2200cc019022e 0xbe32e86690eb6))) (q (q (w 0x1d0c27486930d15 0x144274861680a3 0x2274347839880a3 0x23e0b78648810b) (w 0x71c028826d0ab5 0x2f41c086f3007e 0xde43a9832b0a32 0x64328875f07aa)) (q (w 0x741b486910736 0x2b4016403f879e 0xf6c33d83cf0cca 0xcb40018007007e) (w 0x741b48691073e 0x113443a85b6805b 0xe84016844b0abe 0x5641b486910736)))))))))) (q (q (q (q (w 0x16da01fc83b005b 0x11341cd83a102ca 0xfc1b4844b0abe 0x100c071864880a3) (w 0xcb41dc83d50cf6 0x155c2d4839f0736 0xb400e83690cba 0x1a4402883cf007e)) (q (w 0x23c309402d86d2 0xb403b806d007f 0x1d5c23a868080a3 0x792047c53b0b7e) (w 0x1b603b806d010e 0x13641968485011d 0x8540368753083e 0x224c28c86f31296))) (q (q (w 0x64328801d07aa 0x21e1b4802d00a6 0x103406581530c91 0x252c10a806d0706) (w 0x155c28c85370de6 0xda4043844b021a 0x14c00c8651003a 0x66028802d00ee)) (q (w 0x192429b88210cb9 0x14403b80530aae 0xb400e80190cf6 0x7600e865c8033) (w 0x7431c82570371 0x6409885190a72 0x6600c81350c92 0xe3a00ec0cb02a5)))) (q (q (q (w 0x137c3c8402d912a 0x35c392850f0aae 0xdc40514051854e 0x84005806d868a) (w 0x1b2c2be81870962 0x14dc1b985af02d6 0x155c2d480d707fe 0x141426f828080ef)) (q (w 0x19439640878542 0x1c042c58153029e 0x24e0ec84a8811f 0x9e16e802705bd) (w 0x26617a81db0a3d 0x2b6198837f0aad 0x1ed205ec2570cbd 0x15d2060c1cb1002))) (q (q (w 0x14f444240c5892e 0xe341b785b681cf 0x42e2ab85a10746 0x436315816b0c99) (w 0x197408bc2a709b9 0x5ac086859b0026 0x13a42138724821b 0x4c32e820d0c2e)) (w 0x18f2086c10d02fe 0x5d408688bd022e 0x86c0130cba 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(3,14161666199),(6,130868618266211813188427790),(9,1581239),(10,15436537977),(11,1080969473349263407),(12,1695883),(14,1288112508703596558),(15,3355697181),(18,3210107309380807507974),(19,172627352502283),(22,100953238713362108937527310),(23,1441288233086795808),(24,869281600038428811),(26,15906488491),(29,1035945575932190859),(31,10604380193),(33,990907380299702411),(34,132504104542361),(36,72845898136035275971076235),(39,544758000112440531846423511178),(40,544983939262373913),(42,14352854936433725718545),(43,8855261411430918094992),(48,463914196019830795),(52,716157013214765195),(53,127005874454574),(54,28110587830386968389304326),(58,56826155065912769400471691),(59,3247018809176816345113),(62,1117024664487125199),(65,1085481873164476589),(66,69521389066120537944178830),(67,931024605758134528724196319254),(70,105563586428961),(71,25390357139784015024480278),(73,3247018813573319352342),(74,65591900248762061748813964),(75,10671505553),(76,1711540487900733466),(78,4169342507561641214001),(79,1121528813870252205),(81,28110587807869520008265734),(83,100615985537177),(84,954879131560116373),(85,4169428079254035374094),(86,463918595677175822),(87,6936791009569344266380),(90,9150449799522517778464),(91,118761685475478),(94,131953610063923),(96,9187577559523090161840),(98,1121528813870055600),(99,702645114417717281),(100,83572547919905),(103,1085497817827762342),(109,1540278906014392339),(110,1396163716931960851),(115,1040432131384664214),(124,1040449725315604627),(127,127008090284239),(131,11807330373194926637088),(132,26296202859679909463449614),(133,43435876941838),(134,9150553440592895156249),(135,1085497266796888209),(136,8523328116583991533599),(137,131957033328807),(155,869298094256488593),(156,162181455118376),(157,96723216235200369814011936),(158,5030631855191235327246594361122848),(161,4462655056206179551408873255616652),(163,66498668621138906093764750),(168,1288047087694594062),(169,1288047087694561294),(178,10604478497),(179,66528037625944),(180,8486322008206566809616),(182,1035928531287293975),(185,132506654736553),(187,10671562897),(190,136901480013993),(192,105563586494497),(193,529900602249921688370739273760),(194,222104838832168),(195,1585314902959194137),(200,11437526291494759424041),(201,12986899684491962556433),(204,15503646889),(205,767611684168065468537604784168),(210,66526359322653),(217,1121528813870039214),(222,16949401429100484787218933895743520778),(225,6775032974612055878588697816588305),(226,15637545097),(228,136355549855927),(229,1121528813870227632),(238,63145794026134200302842725932959539257),(239,10588845465211276337178),(241,1116998272919207993),(244,1941675),(249,106114617548957),(251,792372901440317208643156271118),(252,2398292928205026484238),(253,9187523502031762809013),(254,117276946628804866067521574),(257,66526292607008),(259,203423812100146),(260,96216798019623),(261,792729752825872427),(262,118208171581585),(273,1842034374364004401),(278,98967926202513),(281,788217356300238994),(288,869298093518168209),(289,927827294809686048),(290,1121528812259319953),(292,7084382987553988771984),(293,101167351980185),(296,2914878327861679489055),(297,172626882568218),(298,1085463728135282833),(301,968375087236817043),(302,35737886392352),(306,10671595675),(307,1711418439962665013),(308,94912114091320857795633199),(312,87421711753354),(314,9187564043225642967215),(323,116010759012502),(324,75264192600711142965821614),(325,8154397743114857177230),(326,157232243384342),(328,1121523862846480534),(329,105563317993505),(345,4464508418343074988064),(346,9187564043225710379214),(349,1085468127255666827),(350,100617461899411),(354,6789226010844420366362),(358,136902151151773),(360,136903694753961),(363,2398328961400091959318),(368,35738154893344),(369,3691331610),(373,35737886261277),(375,74961407549812895940755604),(380,8486466157489234174016),(381,12886196257),(382,7932928700348475007112),(386,136904701386921),(390,9664208929),(391,175926222979120),(397,14362542169),(399,106114684616861),(401,220457719136328),(407,123322756489650360210259978),(421,1044962121505972430),(422,106114684649640),(424,12886147105),(430,48383813427217),(441,413),(442,4132561616001103659048),(443,100949475293838794884833294),(445,9150670554527931392200),(450,14429708433),(453,963856092365455392),(455,1504246261309030414),(457,1585333594590093344),(469,12322933991431280402446),(473,1585333595462623264),(476,116562259992721),(477,132505044328590),(478,3547423),(480,132505379938449),(481,12415672352),(485,117112015798416),(489,4464526432741584273439),(491,972895731307700371),(495,1072111387911702669827462397966),(497,1116992773347090489),(498,9150512907648506642489),(500,355810211233259542),(506,106394622638975222121422880),(509,9187564043225508987053),(510,193519952724000),(511,1540279456911474710),(512,1540279456911376406),(515,87421711753361),(520,66527433523256),(526,1121528813870129326),(538,136903761952921),(539,12322888959833657188366),(540,5905817625),(541,106114214731921),(542,132504104575133),(547,1121528812863414441),(555,14832697501),(556,8486430102296889712670),(557,11142914363599129722894),(559,991261),(560,136903627563161),(561,105563720744993),(562,105563586011200),(564,193520221225040),(565,193520221224992),(566,193520221159456),(567,124523824041323385426673696),(575,108208048306936699987476518),(576,127558852329543),(579,115458788237401),(586,1116998271308333089),(589,869298643206906009),(593,1121528812595175628),(595,127008023109798),(596,17594266599438),(597,1117024664486740134),(599,4169455099202062680104),(600,6174736416),(601,1711418441103540269),(602,4132561606655254863912),(604,418874351254077480),(605,113810125070482),(607,355810211233259546),(608,299616552525285932379987574816),(609,118208171581593),(610,4464621020978478514208),(612,1585329197416046624),(615,7120907114553278849038),(618,869289297358069913),(621,1121502421832638609),(624,100615985537169),(625,1288047087694618646),(630,1360184397399375886),(635,114363102224523),(639,105562780868657),(641,36574286156377732552261664),(644,1085463728873414795),(647,30790016974870),(650,1121523865061097589),(651,66528238829624),(652,432),(656,424),(657,213856219643910),(658,1035945575932575886),(660,213308745809960),(661,222652312666118),(662,224851335921670),(663,224853617901608),(665,3449143),(666,4169432579004432777248),(667,3514655),(668,3547451),(669,420),(671,4026982426),(672,114859759324572087403012128),(673,702645112874147868),(675,3383583),(678,30239925518358),(679,1121530462063755417),(680,416),(681,7600923335263932317728),(682,36270136028414079079350296),(683,428),(685,7785300018),(686,3186983),(690,17594266632214),(692,3088695),(693,3416379),(695,3547447),(696,1504253408134668358),(699,3099395317540793450536),(700,62126769430560),(702,10551929453568162258970),(704,3088705),(707,3547457),(708,827009236169709322316370542671),(709,287),(710,7626800084242770950576950026502198),(711,396364600662482975),(712,224306009833544),(713,100948737410565600530989126),(714,62128581705807),(715,5906235424),(719,3481935),(720,3514703),(722,4280040989702083723286),(723,3449175),(724,3514711),(726,106114684674205),(728,136904768422068),(729,86441110935733452277014553),(730,4362485802),(731,6174670880),(733,3758546966),(735,3449191),(737,132506655056073),(738,4132561611054912176172),(739,4362469408),(741,8120926268),(742,1067469673812541582),(743,3247018808627127836694),(744,544971292731113504),(746,3416435),(747,3449203),(749,1035945575999725773),(751,9187559539074112348340),(752,136905372786854),(753,123623216985036756824997898),(754,869295894763380881),(756,35738154827808),(761,4464404825654161514513),(765,114363102503054),(766,106394622638973023098208288),(771,106394622792125097779626016),(775,69521130482871455388450832),(782,508942496047685664),(788,5905842205),(801,62128313196576),(807,11806461178467179749408),(812,100617059360889),(823,96768432914478),(824,8486430115490425069607),(828,48384350666774),(830,1121528813870301390),(831,12886179901),(838,1837662167919878176),(839,14832836817),(842,1040432681274695818),(843,3449209),(845,115462278168669),(848,119311441690777),(851,381),(852,96722588789153246367678496),(854,12322785372643577421855),(855,1288047087694618638),(858,963857191877664907),(859,11142297321521979711530),(861,4169360520860974448654),(862,1117019164311478336),(863,4464621016580431929376),(865,968374535870169230),(866,127006882062511),(871,127558852468911),(873,508942495779250208),(874,118208171557017),(875,118208171548814),(876,113811198828698),(877,96217938935951),(878,3514721),(879,2892097),(882,3481903),(883,10671579282),(884,1302683),(886,26296202859679909463449626),(888,1657386792527921231),(889,3547439),(890,35737282281489),(892,170427993604118),(893,1117010367546597430),(894,3416445),(896,213310893555784),(897,96217939001483),(898,87421711753363),(899,9150666030035837517881),(904,172627352543258),(905,14429708435),(906,12282224787),(907,10671579274),(908,8486322025807343861928),(909,1040448076047851662),(910,1040432130981970062),(911,64685206127272410331078795),(912,1585329197147611168),(916,1035914786183626779),(917,936862535235395729),(918,213857092198406),(919,3481969),(922,224306345467980),(924,208915330203708),(925,5368971293),(926,118208171532426),(927,463919145969901590),(928,1918659564040838266886),(929,136350046003230),(930,10671595662),(931,203417771982898),(932,96218408665226),(933,170428060852246),(934,8120926237),(936,684626314170916880),(937,132505379938511),(940,1540278906014588953),(941,1441218405574565920),(946,9150670557827942711496),(947,136904768684244),(948,11745353867),(949,864774699459747904),(950,12618036865563303231567),(954,1540347076943732758),(956,1035928531287326866),(957,1080977173152145472),(958,117279825469317511861731360),(959,74961333740315296645193758),(961,75264524637600870110478542),(962,292759816450072593),(963,1121528813870252208),(964,132505110650929),(971,62128581517344),(973,1040449175492681903),(977,1950088878576943126),(978,8486475169637500305608),(981,8486331036855090659496),(982,1540278906819895321),(988,1085497266327126161),(989,11437373169657520209951),(999,12953550897),(1000,972895731106177177),(1004,972895730301067417),(1007,132504104665233),(1009,15503794342),(1013,132506654998729),(1016,203417436438547),(1019,100616455241874),(1020,1121523315238314134),(1021,136901546647641),(1023,9187564032779745624237),(1024,136903762043084),(1027,136902151110809),(1028,14429708426),(1029,136905372664009),(1030,175926222979104),(1031,175926222913568),(1035,1121530462130856089),(1036,113810125045905),(1037,127558852731087),(1040,10551929453568162258958),(1042,132506722107595),(1051,136905372786886),(1053,10671497355),(1055,100615985504398),(1056,113810125013137),(1060,224852208476166),(1061,1441218405574549536),(1063,1747432393037717551),(1064,1441187618443493401),(1067,87421443268750),(1070,1085463728604979342),(1075,106115557032093),(1078,106114617417881),(1084,96218408771726),(1085,1751930493697449994),(1086,1035946125621125267),(1089,5030574912670027676660826580869258),(1090,1040432681274695830),(1091,170428060852262),(1093,118208171581587),(1095,1302670),(1096,128107534688406),(1097,1040449725315596462),(1100,1441187618040840209),(1103,87421711663243),(1106,13577312602188029493265),(1108,12617969311018801094687),(1109,105563720646689),(1111,10671562899),(1114,100616455315603),(1117,131955220938833),(1118,1116978479696125980),(1122,87420973490319),(1123,1117005966950203473),(1125,65289927304997658451706002),(1128,136353804386393),(1129,963883580156223566),(1134,96768768655499),(1136,136902151184556),(1138,136905372336297),(1146,8486331036855224877224),(1150,100615985537171),(1156,96217939026059),(1158,100615985512601),(1163,113811198722191),(1164,101167352037523),(1167,9150666051476381884584),(1171,824246153319178382),(1173,16443400372),(1183,8523364137141049614495),(1185,85772108693537),(1187,6125438744705404038538038238920710),(1189,11142869348493644128270),(1190,175934745804848),(1192,1085463728873529489),(1193,869293695404581009),(1194,87421711769746),(1196,27381178440),(1198,13872496542762075299913),(1201,96217939001489),(1203,418874348972097542),(1205,87421711687819),(1209,10671595670),(1211,35738154893343),(1213,10671562890),(1216,13892968607),(1221,103916131229862),(1224,1121528813870096557),(1231,7600923328665922953231),(1232,995410430440046736),(1234,1121528813870317752),(1239,98967926169768),(1245,86871888822305),(1250,136349911810141),(1251,113260167405646),(1256,136902151053457),(1258,86871620321313),(1260,1035911484024758359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x254a08bc2a70b75 0x1cf208ec9d1059a 0x1e8a0a7c15b113e 0xc1428c825702d2) (w 0x14065807510ce 0x1b6c328812d02ae 0x250c166888b029e 0x5fc009865d070a)) (q (w 0x4744dd4075821a 0x189c086807513aa 0x436018800480eb 0xc7c08ec43b00e9) (w 0x4fc05882ee829f 0xbf408c808b0862 0xbba045c0bf01da 0xc408c843104be))) (q (q (w 0xb2c05f808b000a 0x47403a818d0026 0x474433814f047a 0x3b4086408b82ca) (w 0xfe045803e8163 0x1b5c01980050e26 0xfe03a803f0daa 0x26ba03ac7490ca1)) (q (w 0x22e10882130376 0x4361ec812f0895 0x202408ec03f05f5 0x130c41d8292829f) (w 0x53e08e803f029e 0x23407888c502a9 0x1c4c01f814f0302 0x47438986e7023a)))) (q (q (q (w 0x3c633f853e807f 0x194208ec2ed0b95 0x1d34336414f92a2 0x6b42aa41558c62) (w 0x57e039865082b7 0xb2428981130fed 0x1942079c0f30fb2 0xb432141138476)) (q (w 0xfc331877b005b 0x7e20b0c5570b42 0x101c31c4163843a 0xbec1a8830d02f6) (w 0x231408041698cd2 0xbfc21d818c82f7 0x13520c4c1690602 0x5a40c482410096))) (q (q (w 0x2560bd8094833f 0x192404281110515 0x25408a88410112 0x21622180130cba) (w 0x4c08c89550201 0x2142ca86728113 0x113404484130d1e 0x2fc343813f0292)) (q (w 0x179418c818d048e 0x5a40c48241007e 0xb2c09b4085833e 0x5a40c48241010a) (w 0x2e4097813e810b 0x2160c4819f010a 0x11340a080a502ad 0xc6c3ef86870b2a))))) (q (q (q (q (w 0x4a440c8673007e 0x189c0b5864902d2 0x16543434089810a 0x219c18b844d02e6) (w 0x55c052813f0282 0x19cc39f86810112 0x35c18d81291032 0xfc33d816b0c92)) (q (w 0x189c0b480130cba 0x5ac3248097010a 0x1922044c0850c4e 0x214313816b012e) (w 0x23840288688812b 0x1652028c0130cba 0x1443ef86870d36 0x4a440c867306d6))) (q (q (w 0x104026804b012a 0x16a43d683cf0112 0xc6c0b586490aae 0x197433d80850c4e) (w 0x12e01f81690026 0x10a026c31d02d1 0x1406580370eea 0x11a4226874512e6)) (q (w 0x6340228687076a 0x19ec02682ff0602 0xfc2ab86dd0b52 0x19240bf86270e0a) (w 0x12c309816902de 0x6fc28a851c8087 0x201c18e849b05ca 0x104c20c84670d12)))) (q (q (q (w 0x5fc313867b0086 0x184c01f85510dfa 0x12e2021c1690096 0x1244249846909e2) (w 0x75421e8687076a 0x63420c85050822 0xb4c16782cb0d12 0x1b742ee8043052a)) (q (w 0x5fc2ab83730c4e 0x5a433d804b0c26 0x5dc3134043807e 0x5940bc861302ea) (w 0x12025c0430c72 0x19cc457804d8032 0x184c02585970752 0x9e40c6405182ee))) (q (q (w 0x21618e851105a2 0x22601980b30009 0x201c18e81eb0109 0x22436a409585a6) (w 0x106433d86d70fa2 0x14420980950d12 0x14018863880a3 0x103406580ed09c6)) (q (w 0x14dc12b855b079e 0xb4c2a784e70aae 0x4c32e804b0862 0x1032018c0510c92) (w 0x15442ea82070162 0x226009865d04ae 0x14a42b081910399 0x8c179887b0a56)))))) (q (q (q (q (q (w 0x364171853f04a6 0xa34357812301be 0x22431c402384ae 0x4c32e804b0046) (w 0x15bc1de80510c92 0xc434485190a72 0x21b40d286388047 0x104c01886890096)) (q (w 0x16641b040898046 0x49c0de80df0002 0x12fc03383e9024a 0x22432888930ce6) (w 0x1924009865d0096 0x1a841b683f700a2 0xd32000c4730046 0x20c3098247008a))) (q (q (w 0x19cc2cb83a10752 0x14c26740458096 0x194427485cd0a2e 0xedc044876506f6) (w 0x1a8420980310d12 0x1a04011842b085e 0x114009865d0002 0x11601186a10826)) (q (w 0x1a0402281670d0d 0x104c01886890002 0xbc40ad40018046 0x1c4404c82850766) (w 0x15ac37e85330b5e 0x1bb42a4854b0a8e 0x8e12b80e30afa 0x15cc17a84b30645)))) (q (q (q (w 0x99a018c2b90aaa 0x105c018c03104c6 0xecc23581ad082a 0x14cc2d7874b050a) (w 0x15242a585470dfa 0x10542d2404584ae 0x12c2041c3d109de 0x433d804b082e)) (q (w 0xc40d6854c8113 0xc2408186a70112 0x19ec07182570106 0x197402886490002) (w 0x2429540318026 0xbd42b78185050a 0xa9414d87390b72 0x208435380310766))) (q (q (w 0x8c0928127008a 0x38c12b83090206 0x14432480010cf6 0x143c02580130cba) (w 0x4c32e80e304ae 0x433d80510c92 0x184c26d86508013 0x1c04424805500c6)) (q (w 0x38c02584170e6a 0x4c32e80010cf6 0x28a011c0510c92 0xc61fe83450016) (w 0x8407185cf1152 0x1b742d486ed0212 0x11612b87bb0ada 0x11420c80230d11))))) (q (q (q (q (w 0x424376856d0a6e 0x95c041804b0f76 0x1924009865d01c6 0x1144000867b00a2) (w 0x8c2be40458012 0x1924009865d0096 0x19ec20c868900a2 0x95c041858b0002)) (q (w 0x1924009865d01c6 0x1144000867b00a2 0xc420040238012 0x155c2d486dd1152) (w 0x8c2c5857d024e 0x433d80e30096 0x4c32e80510c92 0xff2011c00908a2))) (q (q (w 0x256439a8401068a 0x7cc042403188a2 0x194420984190d12 0x38c00881950802) (w 0x4c32e80010cf6 0x14ba008c0510c92 0x212438882f505e2 0xa140d680310022)) (q (w 0x15ac29985a70b5e 0x20842a4854b0a8e 0x2402282950046 0x12c12b801f0c72) (w 0x1974000867b01c6 0x602886490026 0x261ec80f70819 0x23a008c0651091)))) (q (q (q (w 0x64195867306da 0x1d9c07e80051122 0x192406888cb07aa 0xa1200fc6270cba) (w 0x12a42b780530412 0x34400f80030a32 0x1094210804b0c92 0x1a24009865d04ae)) (q (w 0x418d8627084e 0x1da400240038826 0x104c18d80030012 0x8dc2d640038002) (w 0x18a41da86390c26 0xc343804b0b2e 0x18a42d68638803f 0xc025801f0472))) (q (q (w 0x7e03b858e8007 0x8e00180131125 0x102c14a832d08fd 0x1e06580070506) (w 0x6420683d90009 0x15bc2df80068063 0x1e01885190a76 0x18e4226810d0009)) (q (w 0x20041b184390962 0x189c02580070826 0x8c34081970002 0x4c32e80030ca2) (w 0x219c3e740078032 0x125c25286391296 0xed434388250872 0xe7439580530c26))))))) (q (q (q (q (q (q (w 0x19243ac832d072e 0x7c2d486f30742 0x12c2ab85190b2e 0xc32886270cba) (w 0x1c18d80130cf6 0x107434340078002 0x35c39f86430d02 0x1974025867b0636)) (q (w 0x19cc00086270026 0x1a3200fc003000e 0x35406681050a5a 0x18412b8887050a) (w 0x19740258681032e 0x19cc00086270026 0x14642b783730b5e 0x8e0018651000e))) (q (q (w 0x144c24284af0de1 0x1d2c14a82a30532 0x1409a85890196 0x104c21084250012) (w 0x10743438721074e 0x15bc2d986490046 0x16bc2e485370b42 0x12c1b985570a32)) (q (w 0x431380130cba 0xc32880070ce6 0x45c32e4003803e 0x189c00186890026) (w 0x25cc32440078002 0x18e400380cb01a2 0x431380130cba 0x109c0258628800f)))) (q (q (q (w 0x189c00380030d12 0x8bc32840018002 0x1e17682b28007 0x1a009c6df0d51) (w 0x21c1ff40078562 0x7e34b85330b4e 0x2c258806d0b2d 0xffc2b284a90042)) (q (w 0x16a420085570b52 0x116433c400b8aae 0xa4056400b8016 0x1db4012805f02a2) (w 0x169c2cf8571074a 0x12c42cb80e1077a 0x1cfc28c853b0a42 0x66448f40218662))) (q (q (w 0x141c2b488868047 0x38c37c4025890a 0x38c01086568053 0x15fc083400b8016) (w 0xc62a8856b06e6 0x22c44240458af2 0x13241d9867680a3 0x18609c819a80ab)) (q (w 0x142036c84b109d 0x14c028c1a301ce 0x14dc2b281510196 0x1d6c32b40778aae) (w 0x1402041c6630cee 0x854242880f0b02 0x21627484d709a6 0x1a5c40787890a01))))) (q (q (q (q (w 0x146c2f885ed0b0e 0x13a41768085095a 0x104c0c78024810b 0x9607f84a71036) (w 0x21e25f80770ca1 0x22611483b508dd 0x104c20c80ff0cf5 0x23e37d84c48117)) (q (w 0x10435a898b015d 0x1c74028822d0072 0x1cc0d182110e92 0xe8c228846c8073) (w 0x1cb403685c68083 0xdd428d406d80c6 0xbb4274884b0b96 0x1b40fb8219042e))) (q (q (w 0x179c28c86f30b0e 0x104c0e1406d86e6 0x155c2cb83bd0b42 0x1b425f40958a32) (w 0x28427587f080db 0x1cb429185910aca 0xba42ea85290a5e 0xeb41d8806300ba)) (q (w 0x18742a882ab055e 0x17636986bf02c6 0x1942031c4fd03b9 0x89c03040998046) (w 0x1cd2030c2e905ce 0x1942d788490082 0x12a404983730aca 0x7e071801e8127)))) (q (q (q (w 0x113433f85cb0d11 0x16bc1d986888143 0x28e2e1867b06e6 0x1f62052c0e30125) (w 0x2b619d8607085e 0x19ec1d980550d15 0x1561b985af015a 0x16bc04184c90275)) (q (w 0x28c02a83730afe 0x15622680a108ae 0x113402a811d0929 0x102414340558296) (w 0x1c7401e87488107 0xdac11d87b8807b 0x33c01e803700fe 0x196409080830896))) (q (q (w 0xde0a580770d8a 0x1942036c06d0ce5 0x12f4344806d006e 0x1cd4346403780aa) (w 0x49c0a685e300ab 0x19dc04380930082 0x155c29b83730b5e 0x194419f86c480ef)) (q (w 0xdc33d807700da 0xd2c3f54037897a 0xde01b85c30932 0xba036c3a90129) (w 0xdc017c3730afe 0x7e410e8686806f 0x17433a407780ce 0x8c328868900ee)))))) (q (q (q (q (q (w 0x12fc0cd405d806e 0x6ac294855d0e5a 0x221c17482e701be 0x2f42e8864f05ae) (w 0x15fc33a865f0e0e 0x1de29d853306e6 0x190c1f080631019 0x16bc2bf83930992)) (q (w 0x1dc1b985e70b92 0x95c030406388e6 0x195c09e8977062a 0xdcc2bf806307ca) (w 0x11cc03b853b0a66 0xde01b805d0d12 0xda02ec1e10b89 0x1201bc66902e2))) (q (q (w 0x172030c01901f2 0x113c280851b0692 0x177417684e90b8e 0xecc1b883730bce) (w 0x16bc25e84190406 0x18433d868906e6 0xa84012405d806e 0x25742c640258cba)) (q (w 0xecc20c801f09d2 0x14ec25e84730406 0x19ec1b985dd0b5e 0xdc344805d004a) (w 0x1a1c2bc8650804b 0x203a011c0250046 0x15fc38d83dd013a 0x194202ec20306e6)))) (q (q (q (w 0x174029807302c6 0x23c04482ab0c12 0x14ec20c801f0cbe 0x19ec011868906e6) (w 0x5c401b802500fa 0x37c0a9401f8cd2 0x12a400885648047 0x37c06c852c8023)) (q (w 0x15e434340118022 0xde1058650804b 0x146a02ec05f02a1 0x114415582af096a) (w 0x171c1e982e10bce 0x1a2427482ed06e6 0x13043434061897a 0x1a24274884b0a36))) (q (q (w 0xbb42e3880d035e 0x1841b9857f0bce 0xde10a803680c3 0xb12030c0610cd1) (w 0x542031c2e1052a 0x5c4030407783be 0x163c35e865c80ff 0xbe433d866d0832)) (q (w 0x18403f801f007e 0x194403987488113 0x199c014818f032e 0xfc33d814b1156) (w 0x18435e86550032 0x14ec299807f003e 0x9d4124401f8112 0xfec15a8787134a))))) (q (q (q (q (w 0x8a030c4970696 0xafc12d402380ca 0x2004495840c80e7 0x31203fc1cb0182) (w 0x203c4068215052a 0x7c044c3730afe 0x132433f8012812b 0x14d2009c44d08ae)) (q (w 0xef400e409d843a 0xe3c20985a3081a 0x51a00ec3a70d76 0x74029871d007a) (w 0xcb404186870026 0x7c24e81a30d8a 0x7604184828027 0x27201ec0950d0d))) (q (q (w 0x4c328803d074e 0xa22009c095090a 0x1ab4390832d0826 0x87400685a30b72) (w 0x19440338687074e 0x25400f80130d9e 0x3844248054801b 0xf604980410027)) (q (w 0xf202ac2ed0d51 0x19ec04383730b5e 0x15fc02a400d801a 0x254006867506e6) (w 0x18dc3948076801b 0x7a4087403d8296 0x184400285090476 0x12c4209878280ab)))) (q (q (q (w 0x1e92033c44d087e 0x2a203bc3d50852 0x112c0a2814104ee 0x11e1b38131008e) (w 0xf601e84530c6d 0x1403b80470655 0x20e216880a808f 0x11c02a80590079)) (q (w 0x259a01ec01f00ee 0xa442428475001e 0xe841d28049031a 0xd9c20985970962) (w 0x14207818f033a 0x32c09381250fee 0x155c29b84a902a2 0x26a007c53b0b7e))) (q (q (w 0x6c30983c10476 0x3c02980050576 0x19c1a0803d00da 0x1dc195887d08c2) (w 0x3e00f800d0106 0x3c328816d07d1 0x542007c00d10fa 0x16bc08584a90026)) (q (w 0x4e2ab853706e6 0xbb4049814d00c5 0x8639a80208037 0x3c33d801b0025) (w 0x1a1c1d3802c801f 0x155c2d084a90196 0x1df439680628027 0xdcc2f3857f05da)))))))) (q (q (q (q (q (q (q (w 0x171c1118958805b 0x3cc3138851084a 0x15fc34386430826 0x4c032802d06e6) (w 0x7c006800f10fa 0x16841bb84a88027 0x6e341801b0aae 0x54407088490041)) (q (w 0x155c29b810b0952 0x14b40208020805b 0x36c016806500be 0x16a41b985af0662) (w 0x4c33d801b0aae 0x36339800d001e 0x3e0fa80310cb9 0xcbc176844f0ef9))) (q (q (w 0x1974008887b0d02 0x194425f83e9024e 0xdcc2f3857f001e 0xcac1b685570b42) (w 0x3e339808300ee 0x384424805d0a59 0x104049873501b6 0x29432d800b0662)) (q (w 0x14dc1b985af0296 0xda005c5570b52 0x16d4029818f0ce2 0x95c41080290b8e) (w 0x3c33d800b0cae 0x155c29d85370a66 0x2e006801f012a 0x1d02007c00d0cb9)))) (q (q (q (w 0xa7414b81d7024a 0x20342da853f004e 0xdcc2bf825105da 0x14dc01185190a72) (w 0x4600782570aae 0x3c00880450ce9 0x1214240400b8016 0x80445283ab031e)) (q (w 0x4638b86d8801f 0xe9c26483310b25 0x1472009c417082a 0x114c17b86290ff6) (w 0x18ca00dc3730bce 0x186430188bd06ba 0x8422985fc8043 0x8e0fa80808043))) (q (q (w 0x1942014c2110ca1 0x1bc328402d8346 0xf603c8650806f 0x1942020c07b0ca1) (w 0x7d40d34045839e 0x12638f8650808f 0x194202ac1f50ef1 0x245c328405991ba)) (q (w 0x17e38e865080bb 0x1942031c6cf0ca1 0x7d43d54065927e 0x1b60fa88f480cf) (w 0x6ca037c7030ca1 0x258c328407783ea 0x1ee36c865080f3 0x1942040c7190ca1))))) (q (q (q (q (w 0x1e6c32840879302 0x25612a86508127 0x194204dc85d0ca1 0x8cc328409d9212) (w 0x28e36d86508143 0x1942052c8790ca1 0x5f4328405780ae 0x14602886508153)) (q (w 0x1942056c6950ca1 0xe432840118022 0x2be01f867a8073 0xa1406e80e5128d) (w 0x1452058c2d5032e 0xf3c23a855b090a 0x32c207840d065a 0x16fc28c856f050a))) (q (q (w 0x28a059c4310a76 0xa7405840b981d2 0x17a412e86b704c6 0x2c628c856f0de6) (w 0xc3a05ec09d04e1 0x161c2b7853904d2 0x7c32440bf85da 0xc433440c18002)) (q (w 0x417d80318002 0x48409680f0818b 0x2e414940cd8002 0x33403c815902ae) (w 0xc600080c50062 0x2e6000801f0e85 0xdcc2bf864f0d11 0x1a040558612818b)))) (q (q (q (w 0x433440ab8ce6 0x3340128030819b 0x215c00240258096 0x9a067c0410032) (w 0x37405885230616 0x7f4059867b01ca 0x1bcc0cb82850c4e 0x95c28c85390ade)) (q (w 0x312013c29f052a 0x2c6000866905da 0x8540e388e50101 0x9f433485c70b6a) (w 0x401280b104ae 0x1a0401380be8103 0x146405880810cd2 0x1ffa013c04b0002))) (q (q (w 0x176c25140038006 0x1e430540818ea6 0x1194331812d0752 0x16bc05a83b3010e) (w 0xba059c66d06e6 0x12c058402f8002 0x9403b80308163 0x96058827d004e)) (q (w 0x9431f80150c99 0x1972013c001003e 0x1de0e48031804a 0x18fc04780cf07c5) (w 0x1f432a865f0cc2 0x400f80250132 0x62c2ef407780ee 0x85414a866f03a6)))))) (q (q (q (q (q (w 0xdcc2bf85c7101a 0xc400080190cd2 0x13fc2e3407d80ee 0x1f40af86870cd2) (w 0x10cc08f407d8002 0xee416480c30122 0x13dc35a89af00ae 0x17c03a8029008a)) (q (w 0xb425380a900a2 0xf41e180ac8053 0x1f4018806b0052 0x29403d402980ee) (w 0xa40208031005a 0xec037402980fa 0xa201dc03f0022 0xe423140298096))) (q (q (w 0x9432e803f1156 0xf5c19540398002 0x46a01ec0831002 0x16c427c81c50176) (w 0x10d440b82bd01d6 0x13c1c540458592 0xe741d083bf008a 0x14941a184410892)) (q (w 0x141dd84a3007a 0xc401480270032 0x12c1db85fa8097 0x115c027404b8052) (w 0x1862027c327025e 0x12a429b80d30d5e 0x106c21c40578aae 0x13c02b861b0c5a)))) (q (q (q (w 0x128c022803d0cf6 0x1cc0c6403d8032 0xca41db80810006 0x14c0af805d007a) (w 0xa401380a90096 0x140a001c0870062 0x2e405682ed052a 0x18c242806b0032)) (q (w 0x7c32680030062 0x1344024401f8002 0x10400f403d80b2 0x129c3f1803d00ea) (w 0xc016802900c6 0xb401485e10062 0x9a001c0310006 0xe200fc0030076))) (q (q (w 0x18c3f1803d0022 0xfc014801f005a 0x4601280030cba 0xc000803b05f5) (w 0xc01685e08007 0x9432e80290022 0x4600a86888007 0xe8404240158062)) (q (w 0x14c038845a803f 0x63c37489270de6 0xc25580050a32 0x6400a80c10332) (w 0x33400f8596804f 0xc400a808b004e 0x3bc42040158d12 0x12ea00fc08d0302))))) (q (q (q (q (w 0x7e32e801f11fa 0x9400080c1002a 0x3342bc8002802b 0x9e00082fb0d0e) (w 0xa5412280471231 0x143c2880d0c26 0x9c01880010cd2 0xc1b9857f0032)) (q (w 0x2240664019802a 0x19240138019002a 0x6600082fa802b 0x86c3094015802a) (w 0x14c038802787be 0x13407a8133124e 0xc40018519019a 0x400a801f002a))) (q (q (w 0x2c31f4003804a 0xc01280010caa 0x33400686488017 0x2e00580010006) (w 0x3601880990391 0x5646980a7138d 0x4c31b80bd13b1 0x165c2db80150e76)) (q (w 0x155c2d083730b5e 0xdc3a289c68027 0xc1d388bb0f2e 0x1ba4050401f8016) (w 0xc014c0fb10fa 0xee018800b0073 0x18c00e850b0819 0x3ec01d802d00ca)))) (q (q (q (w 0x3600680310016 0xc2cb80150b6d 0xc400580cd003e 0xe9c0094015801a) (w 0x3433d8093002a 0x36018800b0006 0x3ec3fb802d0051 0x3434340138006)) (q (w 0x104c05b86c2801b 0x198c0b0864300a6 0x4018800b01f6 0x4b433f40158006) (w 0xf7c02986c30002 0x146400a821d0c3a 0x2c01880fb001a 0x3bc4b98464802b))) (q (q (w 0x190c2db841b0c3e 0xc00086630ef6 0x5433d800b0062 0x542bc800c802b) (w 0x28c028400d8d0e 0x7609a8068802b 0x7e47e809d0009 0x3a014c715012d)) (q (w 0x1972007c60b133e 0xa606080250052 0x1a2431382b11299 0x20fc02980aa8077) (w 0xc06680c9015e 0x304012800d0cba 0x3bc00a403d8052 0x1ac00f88b5018e))))))) (q (q (q (q (q (w 0xcc0114015805a 0x54001890d107e 0x9432e80c1007a 0x198a011c029001a) (w 0xec0018001001e 0x1cbc372859f0afe 0x5400b852106e6 0x9432e80c1007a)) (q (w 0x8c0008029001a 0x64006400f8d0e 0x5e164824a802b 0x6600b84e10301) (w 0x6404680a70525 0x66012865d0002 0x36006800f002a 0x15fc2f383930a81))) (q (q (w 0x3e2ab83730dba 0x94000806b0ca9 0x125c0318030802b 0xbec0054023801a) (w 0x99403c400b8002 0x2c01b888e8053 0xe8404288c68067 0x29c46885970166)) (q (w 0x16bc006800107ea 0xe433d800306e6 0xce00580330062 0x195432b800f0cc1) (w 0x3e00180250002 0xee077801d12f5 0x3e0198011001d 0x4631085f30c19)))) (q (q (q (w 0xb431781e305d5 0xdc04a809b0052 0x9400a800b0002 0x108c2bb4029801a) (w 0x884228884b089e 0x165c2db8587044a 0x18241d485190b8e 0xc01286570cc2)) (q (w 0x24c45a80128067 0xc0148033005a 0x3e00780150016 0x4e000846502a9) (w 0x5622f854305c1 0x7400288830011 0xec00180fb0dd2 0x544e240098016))) (q (q (w 0xec00488d10962 0xbc270867f0026 0x1822004c00b0002 0x9400086550dea) (w 0x24343b585968027 0x19b430586e90752 0x4c00180010cc6 0xf3c1278746802b)) (q (w 0x19ec24382e10efe 0x25cc1fa82430cfe 0x52c001800101de 0x14ec2eb83730b5e) (w 0x1b0c0298026803b 0x1c300402781f6 0x19ec46882030752 0x44010812d004e))))) (q (q (q (q (w 0xdcc28c85af003a 0x1e00a80130006 0x5400386f50c2d 0x1e00780090016) (w 0xec04640098086 0x9432e800b0302 0x1e0048001000e 0x26005801f0061)) (q (w 0x198c30f81930c15 0x1892007c0030002 0x463108601086e 0x26441e589a10285) (w 0xa44015818d013e 0x125c3fc81a102ba 0x1402a87f70256 0x23f4006820d01f6))) (q (q (w 0x226430640138006 0xdcc2d7800f0afe 0x183a007c67b0006 0x61c00840158ea2) (w 0x3c00a805b0752 0xdcc2d7800512d6 0x19ec00185210b3e 0x4c47e80550196)) (q (w 0x144b58060801f 0x400b8013001e 0x23f4003800d0032 0x2400580030062) (w 0x6400d8638800b 0x2c00280310592 0xa5400d4009800e 0xc31980010aa6)))) (q (q (q (w 0x44c01a84d6801f 0xe2c0c183a1029e 0x3c33d800d0006 0x1401880190072) (w 0x8c00480070016 0x9bc0364009800e 0x34223851100ce 0x104c3148638801f)) (q (w 0x19fc1708295001e 0x2401880cd0002 0x2c00c8007000a 0x14c2764001800e) (w 0x3ec37986c300fe 0x14640c786e903f6 0xc2f088370cfa 0x400384970012))) (w 0x18800d0016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h48 h53 h55 h57 h59 h61 h62 h67 h80 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1154 u31 31) u55 55),(R Z2195 u59 59),Z3895⟩,⟨(R Z349 u67 67),(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),(R (R Z4153 u53 53) u117 117)⟩,⟨(R Z564 u67 67),Z1540,(R (R Z3092 u59 59) u64 64),(R Z564 u67 67)⟩,⟨(R u48 Z796 48),(R u98 Z1944 98),Z3616,(R u48 Z796 48)⟩⟩,⟨⟨(R u1 Z205 1),Z1196,(R u48 Z2236 48),Z3928⟩,⟨(R u1 Z421 1),Z1401,Z2683,(R u1 Z421 1)⟩,⟨Z618,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z618⟩,⟨Z952,Z2011,Z3686,Z952⟩⟩,⟨⟨Z275,Z1225,(R u125 (R u109 Z2310 109) 125),Z3966⟩,⟨Z498,Z1425,Z2872,Z498⟩,⟨(R Z719 u80 80),(R (R Z1795 u67 67) u97 97),Z3434,(R Z719 u80 80)⟩,⟨(R u82 Z1010 82),Z2053,Z3799,(R u82 Z1010 82)⟩⟩,⟨⟨Z316,Z1288,(R u63 Z2401 63),Z4048⟩,⟨Z530,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u57 Z2934 57) u59 59) u61 61),Z530⟩,⟨Z779,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3524,Z779⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3861,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1161,Z2211,Z3901⟩,⟨Z385,Z1375,Z2653,(R (R Z4160 u53 53) u117 117)⟩,⟨Z590,Z1606,Z3111,Z590⟩,⟨(R u82 Z907 82),Z1965,Z3620,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1202,Z2252,Z3936⟩,⟨(R u65 Z441 65),Z1406,(R Z2697 u114 114),(R u65 Z441 65)⟩,⟨Z645,(R u98 Z1739 98),Z3321,Z645⟩,⟨(R (R Z967 u67 67) u81 81),(R u48 Z2020 48),Z3722,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨Z283,Z1229,(R u125 (R u109 Z2322 109) 125),(R (R Z3976 u53 53) u117 117)⟩,⟨(R Z510 u66 66),Z1430,(R (R Z2881 u55 55) u64 64),(R Z510 u66 66)⟩,⟨(R Z723 u80 80),(R u34 Z1811 34),Z3462,(R Z723 u80 80)⟩,⟨(R u29 Z1025 29),(R Z2061 u112 112),Z3826,(R u29 Z1025 29)⟩⟩,⟨⟨Z328,(R u82 Z1316 82),(R (R u48 Z2456 48) u64 64),(R (R Z4074 u53 53) u117 117)⟩,⟨Z539,(R u29 Z1502 29),(R u62 (R u57 Z2966 57) 62),Z539⟩,⟨Z783,(R u109 Z1893 109),Z3572,Z783⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3874,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3912⟩,⟨Z398,(R (R Z1392 u95 95) u123 123),Z2664,Z398⟩,⟨Z599,(R (R Z1629 u31 31) u64 64),(R (R Z3120 u123 123) u128 128),Z599⟩,⟨Z922,(R Z1984 u55 55),Z3641,Z922⟩⟩,⟨⟨(R u65 Z227 65),Z1213,Z2259,Z3946⟩,⟨(R u65 Z449 65),Z1413,(R u62 Z2768 62),(R u65 Z449 65)⟩,⟨(R u109 Z653 109),Z1763,Z3331,(R u109 Z653 109)⟩,⟨(R u18 Z985 18),(R u48 Z2028 48),Z3759,(R u18 Z985 18)⟩⟩,⟨⟨(R Z299 u66 66),(R u29 Z1236 29),(R u62 (R u48 Z2343 48) 62),(R (R Z4029 u53 53) u117 117)⟩,⟨Z518,Z1438,Z2904,Z518⟩,⟨(R Z748 u31 31),(R u98 Z1829 98),Z3467,(R Z748 u31 31)⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R u57 Z2067 57),Z3832,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z335,(R u82 Z1325 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4108⟩,⟨Z545,(R u62 (R u29 Z1507 29) 62),(R u62 Z2978 62),Z545⟩,⟨(R u48 Z787 48),(R u34 Z1916 34),Z3582,(R u48 Z787 48)⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3879,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1187,(R u48 Z2229 48),Z3918⟩,⟨(R Z403 u80 80),Z1397,Z2679,(R Z403 u80 80)⟩,⟨(R Z614 u80 80),(R (R Z1653 u80 80) u95 95),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z614 u80 80)⟩,⟨Z936,(R Z2006 u111 111),Z3665,Z936⟩⟩,⟨⟨(R u65 Z237 65),Z1217,(R Z2272 u112 112),(R (R Z3956 u53 53) u117 117)⟩,⟨Z486,Z1420,(R (R (R Z2801 u114 114) u117 117) u126 126),Z486⟩,⟨Z695,Z1778,Z3339,Z695⟩,⟨(R u82 Z1000 82),Z2041,Z3764,(R u82 Z1000 82)⟩⟩,⟨⟨Z309,(R u57 (R u29 Z1254 29) 57),(R u63 (R u48 Z2388 48) 63),Z4039⟩,⟨Z524,(R u29 Z1455 29),(R (R Z2910 u119 119) u128 128),Z524⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1839 98),Z3495,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R u109 Z2103 109),Z3841,(R u18 Z1081 18)⟩⟩,⟨⟨Z342,(R u82 Z1332 82),Z2630,Z4118⟩,⟨Z554,(R u62 Z1513 62),(R (R (R Z3016 u114 114) u121 121) u126 126),Z554⟩,⟨(R u48 Z792 48),(R u98 Z1932 98),Z3595,(R u48 Z792 48)⟩,⟨Z1132,Z2174,Z3883,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1155 u31 31) u55 55),(R Z2196 u59 59),Z3896⟩,⟨(R Z351 u67 67),(R (R Z1366 u31 31) u59 59),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4154⟩,⟨Z565,(R (R Z1549 u93 93) u126 126),(R (R Z3093 u59 59) u64 64),Z565⟩,⟨(R u48 Z797 48),(R u98 Z1948 98),Z3617,(R u48 Z797 48)⟩⟩,⟨⟨(R u1 Z206 1),Z1197,(R u48 Z2240 48),Z3929⟩,⟨(R u1 Z424 1),Z1402,Z2690,(R u1 Z424 1)⟩,⟨(R u29 Z621 29),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3317,(R u29 Z621 29)⟩,⟨Z961,(R u48 Z2013 48),Z3688,Z961⟩⟩,⟨⟨Z276,Z1226,(R u109 Z2311 109),Z3969⟩,⟨Z501,Z1426,Z2875,Z501⟩,⟨(R Z720 u80 80),(R (R Z1796 u67 67) u97 97),Z3452,(R Z720 u80 80)⟩,⟨(R u82 Z1011 82),Z2056,Z3813,(R u82 Z1011 82)⟩⟩,⟨⟨Z317,(R u18 Z1299 18),(R u63 Z2402 63),Z4067⟩,⟨Z531,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u57 Z2935 57) u59 59) u61 61),Z531⟩,⟨Z780,(R u109 Z1880 109),Z3536,Z780⟩,⟨(R u18 Z1094 18),(R u34 Z2132 34),Z3866,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3903⟩,⟨Z391,Z1381,Z2654,Z4163⟩,⟨Z593,Z1617,Z3117,Z593⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),Z3632,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1210,Z2253,Z3938⟩,⟨(R u65 Z443 65),Z1407,(R Z2699 u114 114),(R u65 Z443 65)⟩,⟨Z646,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3325,Z646⟩,⟨(R u18 Z971 18),Z2021,Z3724,(R u18 Z971 18)⟩⟩,⟨⟨Z287,Z1231,(R (R u109 Z2324 109) u111 111),Z3977⟩,⟨Z512,Z1432,(R (R Z2883 u55 55) u64 64),Z512⟩,⟨Z724,(R u98 Z1826 98),Z3463,Z724⟩,⟨(R u29 Z1037 29),(R Z2062 u112 112),Z3829,(R u29 Z1037 29)⟩⟩,⟨⟨Z329,(R u82 Z1319 82),(R (R u48 Z2458 48) u64 64),Z4075⟩,⟨Z541,(R u29 Z1503 29),(R u57 Z2968 57),Z541⟩,⟨(R u48 Z784 48),(R (R Z1901 u97 97) u117 117),Z3575,(R u48 Z784 48)⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3875,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1181 u95 95) u119 119),Z2223,(R (R Z3913 u53 53) u117 117)⟩,⟨(R Z400 u80 80),(R (R Z1393 u95 95) u123 123),Z2665,(R Z400 u80 80)⟩,⟨Z600,(R (R Z1630 u31 31) u64 64),(R (R Z3122 u123 123) u128 128),Z600⟩,⟨Z924,Z1985,Z3642,Z924⟩⟩,⟨⟨(R u65 Z231 65),Z1214,Z2265,Z3949⟩,⟨(R u65 Z450 65),Z1414,(R u62 Z2773 62),(R u65 Z450 65)⟩,⟨(R u109 Z657 109),(R Z1769 u33 33),Z3333,(R u109 Z657 109)⟩,⟨(R u82 Z997 82),(R u48 Z2029 48),Z3760,(R u82 Z997 82)⟩⟩,⟨⟨Z300,(R u57 (R u29 Z1242 29) 57),(R u62 (R u48 Z2345 48) 62),Z4030⟩,⟨Z519,Z1439,(R (R Z2906 u119 119) u128 128),Z519⟩,⟨(R Z749 u31 31),(R u98 Z1836 98),Z3488,(R Z749 u31 31)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R u57 Z2080 57),Z3833,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z336,(R u82 Z1328 82),Z2594,(R (R Z4109 u53 53) u117 117)⟩,⟨Z548,(R u29 Z1508 29),Z3007,Z548⟩,⟨Z789,(R u34 Z1918 34),Z3585,Z789⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3880,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1190,(R u48 Z2230 48),Z3919⟩,⟨(R Z404 u80 80),Z1398,Z2680,(R Z404 u80 80)⟩,⟨Z615,(R (R Z1654 u95 95) u128 128),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z615⟩,⟨(R Z940 u17 17),(R (R Z2008 u111 111) u119 119),Z3670,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),Z1218,(R Z2274 u112 112),Z3957⟩,⟨Z489,Z1421,(R (R (R Z2804 u114 114) u117 117) u126 126),Z489⟩,⟨Z703,Z1780,Z3341,Z703⟩,⟨(R u82 Z1007 82),Z2043,Z3773,(R u82 Z1007 82)⟩⟩,⟨⟨Z310,Z1264,(R u63 (R u48 Z2390 48) 63),Z4044⟩,⟨Z525,(R u29 Z1464 29),(R Z2911 u128 128),Z525⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1840 98),Z3496,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R (R Z2114 u97 97) u121 121),Z3854,(R u18 Z1083 18)⟩⟩,⟨⟨Z346,Z1337,(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R Z4119 u53 53) u117 117)⟩,⟨Z557,(R u62 Z1515 62),Z3071,Z557⟩,⟨(R u48 Z793 48),(R u98 Z1937 98),Z3596,(R u48 Z793 48)⟩,⟨(R Z1150 u31 31),Z2179,Z3884,(R Z1150 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z1156,Z2198,Z3897⟩,⟨(R Z352 u67 67),(R (R Z1367 u31 31) u59 59),Z2647,Z4156⟩,⟨Z575,(R (R Z1550 u93 93) u126 126),(R (R Z3094 u59 59) u64 64),Z575⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1955,Z3618,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u1 Z207 1),Z1199,(R u48 Z2241 48),Z3934⟩,⟨(R u65 Z434 65),Z1403,Z2691,(R u65 Z434 65)⟩,⟨(R u29 Z630 29),(R u98 Z1735 98),Z3318,(R u29 Z630 29)⟩,⟨(R (R Z964 u67 67) u81 81),(R u48 Z2016 48),Z3718,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z281,Z1227,(R u125 (R u109 Z2319 109) 125),Z3970⟩,⟨Z504,Z1427,Z2878,Z504⟩,⟨(R Z721 u80 80),(R u34 Z1800 34),Z3456,(R Z721 u80 80)⟩,⟨(R u82 Z1012 82),(R Z2058 u112 112),Z3816,(R u82 Z1012 82)⟩⟩,⟨⟨Z318,(R u18 Z1302 18),(R u48 Z2446 48),Z4068⟩,⟨Z532,Z1500,(R (R (R u57 Z2938 57) u59 59) u61 61),Z532⟩,⟨(R u48 Z781 48),Z1882,Z3540,(R u48 Z781 48)⟩,⟨(R u82 Z1103 82),(R u34 Z2137 34),Z3868,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3906⟩,⟨Z392,(R (R Z1389 u95 95) u123 123),Z2655,Z392⟩,⟨Z594,Z1623,(R (R Z3118 u123 123) u128 128),Z594⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1982 u55 55),Z3637,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z225 65),Z1211,Z2257,Z3940⟩,⟨(R u65 Z446 65),Z1411,Z2753,(R u65 Z446 65)⟩,⟨(R u109 Z648 109),Z1746,Z3327,(R u109 Z648 109)⟩,⟨(R u18 Z972 18),(R u48 Z2025 48),Z3756,(R u18 Z972 18)⟩⟩,⟨⟨Z288,Z1234,Z2329,Z3979⟩,⟨Z515,Z1433,(R (R Z2884 u55 55) u64 64),Z515⟩,⟨Z735,(R u98 Z1827 98),Z3464,Z735⟩,⟨(R (R Z1046 u17 17) u53 53),(R Z2063 u112 112),Z3830,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨Z330,(R u82 Z1322 82),(R (R u48 Z2459 48) u64 64),Z4077⟩,⟨Z542,(R u62 (R u29 Z1504 29) 62),(R u57 Z2969 57),Z542⟩,⟨Z785,Z1905,Z3578,Z785⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3876,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z185,Z1182,(R u48 Z2224 48),Z3914⟩,⟨(R Z401 u80 80),Z1394,(R Z2670 u50 50),(R Z401 u80 80)⟩,⟨(R Z612 u80 80),(R (R Z1631 u31 31) u64 64),(R Z3123 u128 128),(R Z612 u80 80)⟩,⟨Z934,Z1991,Z3644,Z934⟩⟩,⟨⟨(R u65 Z232 65),Z1215,Z2269,Z3950⟩,⟨(R u65 Z452 65),Z1415,(R (R Z2776 u50 50) u53 53),(R u65 Z452 65)⟩,⟨(R u109 Z659 109),(R Z1770 u33 33),Z3335,(R u109 Z659 109)⟩,⟨(R u82 Z998 82),(R u48 Z2031 48),Z3762,(R u82 Z998 82)⟩⟩,⟨⟨Z305,(R u29 Z1247 29),(R u109 Z2362 109),Z4035⟩,⟨Z520,(R u29 Z1452 29),(R (R Z2907 u119 119) u128 128),Z520⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1837 98),Z3489,(R (R Z772 u80 80) u111 111)⟩,⟨Z1076,(R u109 Z2091 109),Z3835,Z1076⟩⟩,⟨⟨Z340,(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),Z4110⟩,⟨Z550,(R u62 (R u29 Z1509 29) 62),(R (R (R Z3012 u114 114) u121 121) u126 126),Z550⟩,⟨(R u48 Z790 48),(R u34 Z1922 34),Z3589,(R u48 Z790 48)⟩,⟨Z1129,Z2166,Z3881,Z1129⟩⟩⟩,⟨⟨⟨Z194,Z1191,Z2233,Z3923⟩,⟨(R u1 Z408 1),Z1399,Z2681,(R u1 Z408 1)⟩,⟨(R Z616 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z616 u80 80)⟩,⟨Z948,(R (R Z2009 u111 111) u119 119),Z3680,Z948⟩⟩,⟨⟨(R u65 Z239 65),Z1222,(R Z2275 u112 112),Z3959⟩,⟨Z492,Z1423,Z2859,Z492⟩,⟨Z714,Z1789,Z3397,Z714⟩,⟨(R u82 Z1008 82),Z2044,Z3774,(R u82 Z1008 82)⟩⟩,⟨⟨Z314,(R (R (R Z1286 u81 81) u93 93) u121 121),(R u63 (R u48 Z2392 48) 63),(R (R Z4045 u53 53) u117 117)⟩,⟨Z528,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u57 Z2920 57),Z528⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),Z3498,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),Z2117,Z3858,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z347 u67 67),Z1341,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4120⟩,⟨(R Z559 u67 67),(R u62 Z1516 62),Z3087,(R Z559 u67 67)⟩,⟨Z794,(R u98 Z1942 98),Z3613,Z794⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2191 u59 59),Z3885,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1158,Z2205,Z3900⟩,⟨Z379,Z1370,Z2652,(R (R Z4158 u53 53) u117 117)⟩,⟨Z585,(R (R Z1551 u93 93) u126 126),(R (R Z3096 u59 59) u64 64),Z585⟩,⟨(R u82 Z906 82),Z1958,Z3619,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1200,(R u48 Z2242 48),(R (R Z3935 u53 53) u117 117)⟩,⟨(R u65 Z440 65),Z1404,(R Z2696 u114 114),(R u65 Z440 65)⟩,⟨(R u29 Z632 29),(R u98 Z1736 98),Z3319,(R u29 Z632 29)⟩,⟨(R (R Z966 u67 67) u81 81),(R u48 Z2019 48),Z3719,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨Z282,Z1228,(R u125 (R u109 Z2321 109) 125),Z3975⟩,⟨(R Z509 u66 66),Z1429,(R (R Z2880 u55 55) u64 64),(R Z509 u66 66)⟩,⟨Z722,(R u34 Z1810 34),Z3460,Z722⟩,⟨Z1023,(R Z2059 u112 112),Z3823,Z1023⟩⟩,⟨⟨Z320,(R u18 Z1303 18),(R u48 Z2448 48),Z4073⟩,⟨Z533,(R u29 Z1501 29),Z2965,Z533⟩,⟨Z782,(R u109 Z1887 109),Z3543,Z782⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3873,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3907⟩,⟨Z395,(R (R Z1390 u95 95) u123 123),Z2656,Z395⟩,⟨Z595,(R (R Z1628 u31 31) u64 64),(R (R Z3119 u123 123) u128 128),Z595⟩,⟨Z917,(R Z1983 u55 55),Z3639,Z917⟩⟩,⟨⟨(R u65 Z226 65),Z1212,Z2258,Z3944⟩,⟨(R u65 Z447 65),Z1412,(R u62 Z2767 62),(R u65 Z447 65)⟩,⟨(R u109 Z651 109),Z1752,Z3328,(R u109 Z651 109)⟩,⟨(R u18 Z981 18),(R u48 Z2026 48),Z3758,(R u18 Z981 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1235,(R u62 (R u48 Z2341 48) 62),Z4019⟩,⟨Z517,Z1437,Z2898,Z517⟩,⟨(R Z747 u31 31),(R u98 Z1828 98),Z3465,(R Z747 u31 31)⟩,⟨Z1052,Z2064,Z3831,Z1052⟩⟩,⟨⟨Z334,(R u82 Z1323 82),(R (R u48 Z2460 48) u64 64),Z4103⟩,⟨Z544,(R u29 Z1506 29),(R u62 (R u57 Z2971 57) 62),Z544⟩,⟨(R u48 Z786 48),(R u34 Z1910 34),Z3579,(R u48 Z786 48)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3878,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1184,(R u48 Z2228 48),Z3916⟩,⟨Z402,Z1395,Z2678,Z402⟩,⟨(R Z613 u80 80),Z1643,(R u62 Z3196 62),(R Z613 u80 80)⟩,⟨Z935,(R (R Z2005 u111 111) u119 119),Z3661,Z935⟩⟩,⟨⟨(R u65 Z233 65),Z1216,(R Z2271 u112 112),Z3955⟩,⟨Z455,Z1418,Z2795,Z455⟩,⟨Z694,Z1777,Z3337,Z694⟩,⟨(R u82 Z999 82),Z2040,Z3763,(R u82 Z999 82)⟩⟩,⟨⟨Z308,(R u57 (R u29 Z1248 29) 57),(R u109 Z2364 109),Z4038⟩,⟨Z522,(R u29 Z1453 29),(R (R Z2909 u119 119) u128 128),Z522⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1838 98),Z3491,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),Z2094,Z3837,(R u18 Z1077 18)⟩⟩,⟨⟨Z341,(R u82 Z1331 82),(R (R Z2620 u55 55) u59 59),Z4112⟩,⟨Z551,(R u62 (R u29 Z1510 29) 62),(R (R (R Z3013 u114 114) u121 121) u126 126),Z551⟩,⟨Z791,(R u34 Z1923 34),Z3591,Z791⟩,⟨Z1130,Z2170,Z3882,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1192,(R u48 Z2235 48),Z3925⟩,⟨(R u1 Z417 1),Z1400,Z2682,(R u1 Z417 1)⟩,⟨(R Z617 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z617 u80 80)⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),Z3684,Z950⟩⟩,⟨⟨Z244,Z1223,(R u125 (R u109 Z2308 109) 125),Z3964⟩,⟨Z497,Z1424,Z2871,Z497⟩,⟨(R Z718 u80 80),(R (R Z1794 u67 67) u97 97),Z3424,(R Z718 u80 80)⟩,⟨(R u82 Z1009 82),Z2047,Z3787,(R u82 Z1009 82)⟩⟩,⟨⟨Z315,(R (R (R Z1287 u81 81) u93 93) u121 121),(R u63 Z2399 63),Z4046⟩,⟨Z529,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u57 Z2922 57),Z529⟩,⟨Z778,Z1850,Z3521,Z778⟩,⟨(R u18 Z1088 18),(R u34 Z2122 34),Z3860,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z348 u67 67),(R (R Z1363 u31 31) u59 59),(R (R Z2644 u113 113) u123 123),Z4122⟩,⟨(R Z560 u67 67),Z1538,Z3091,(R Z560 u67 67)⟩,⟨(R u48 Z795 48),(R u98 Z1943 98),Z3614,(R u48 Z795 48)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2193 u59 59),Z3886,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
