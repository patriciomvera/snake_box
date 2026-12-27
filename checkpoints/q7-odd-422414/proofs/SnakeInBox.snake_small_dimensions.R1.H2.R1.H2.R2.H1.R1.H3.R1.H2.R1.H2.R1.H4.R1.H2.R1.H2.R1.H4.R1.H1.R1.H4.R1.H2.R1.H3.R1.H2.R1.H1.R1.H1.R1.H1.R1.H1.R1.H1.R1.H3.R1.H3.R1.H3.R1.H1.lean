import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2539801 : Store4 := (node (node (node (node (node (lf 90119) (lf 26941189349415) (lf 7852466261) (lf 3449251)) (node (lf 3154239495) (lf 3825639445) (lf 999920078253801626) (lf 3244363)) (node (lf 1946378251) (lf 12550750362) (lf 1908841) (lf 102264245534736)) (node (lf 127004935774343) (lf 129207314784459) (lf 2007157) (lf 138554169589866))) (node (node (lf 10134610055) (lf 1071953480082833550) (lf 1540279456911376406) (lf 3408159)) (node (lf 7674566190327676371080) (lf 1396146674501828630) (lf 105181121517887267174711324) (lf 3539291)) (node (lf 120409073868939) (lf 1441222253865304120) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 7046897705) (lf 14027432139) (lf 1135041812513849524) (lf 7046897705))) (node (node (lf 2885902347) (lf 797232803100295312) (lf 1777753) (lf 3440943)) (node (lf 14161191059) (lf 66524816023607) (lf 1585337443753328720) (lf 3457387)) (node (lf 990879889489084564) (lf 56630687899719) (lf 1941613) (lf 138550679928886)) (node (lf 58827831861259) (lf 1712209) (lf 1121530463204868280) (lf 58827831861259))) (node (node (lf 112709673787531) (lf 102816485367955) (lf 1794139) (lf 3391803)) (node (lf 5838921751) (lf 1116998273120780468) (lf 131407277777123) (lf 3449251)) (node (lf 1482921) (lf 15638012103) (lf 64329148555347) (lf 1753174)) (node (lf 1417261) (lf 12470512451469814947858) (lf 1949918) (lf 1417261)))) (node (node (node (lf 1204359) (lf 1360113478899417102) (lf 14564368595) (lf 3383707)) (node (lf 96216999387271) (lf 12416622771) (lf 6241869909) (lf 3490127)) (node (lf 3959644179) (lf 35738222026781) (lf 1621361843598065704) (lf 126453501706256)) (node (lf 127005875298439) (lf 119860459298954) (lf 68727329415221) (lf 138555109113976))) (node (node (lf 13355901063) (lf 35737416622121) (lf 122610110881991) (lf 3522847)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 121510733389981) (lf 3408225)) (node (lf 981886983818403978) (lf 12953518256) (lf 131407546245291) (lf 138548935098396)) (node (lf 15637749927) (lf 14832771277) (lf 66528305946681) (lf 15637749927))) (node (node (lf 11476770955) (lf 1466419) (lf 729175) (lf 3178801)) (node (lf 12013756563) (lf 66524816023605) (lf 193522637144144) (lf 3309933)) (node (lf 1812127759) (lf 118210990497927) (lf 1639378441399271468) (lf 126456320278586)) (node (lf 96218878664843) (lf 14027423944) (lf 14020102025498824900700) (lf 96218878664843))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 12765561280206010400794) (lf 3350935)) (node (lf 5838659591) (lf 1531963) (lf 131407277777063) (lf 3391869)) (node (lf 30239724216359) (lf 14027399305) (lf 1666395641519816754) (lf 126458467762266)) (node (lf 4094042157) (lf 133605361361107) (lf 1056889) (lf 4094042157)))) (node (node (node (lf 1006706695) (lf 131403519221931) (lf 16443449557) (lf 3490073)) (node (lf 95667176464518) (lf 16443187381) (lf 68725718605909) (lf 3342675)) (node (lf 6107389979) (lf 68723570860061) (lf 136355080093864) (lf 136349106503696)) (node (lf 1035927981128999046) (lf 5436448843) (lf 136905641320661) (lf 1035927981128999046))) (node (node (lf 109962438189190) (lf 106114751783085) (lf 122609976631447) (lf 3260709)) (node (lf 1812127763) (lf 101167352135846) (lf 1135028616763703500) (lf 3539297)) (node (lf 10478164998020038606868) (lf 178126521466952) (lf 131407411962059) (lf 102266795671606)) (node (lf 12416524425) (lf 15906480269) (lf 13872528070709319761976) (lf 12416524425))) (node (node (lf 13624270987) (lf 32439284424723) (lf 729173) (lf 3309875)) (node (lf 116558702747794) (lf 106115288719541) (lf 15705358563) (lf 3391859)) (node (lf 19193315342) (lf 126457260597382) (lf 139104127393965) (lf 136351925076026)) (node (lf 129204227498123) (lf 50033618231379) (lf 139104597410012) (lf 129204227498123))) (node (node (lf 918828891648401546) (lf 1089973376620331187) (lf 122610379350227) (lf 3473729)) (node (lf 100065692762246) (lf 1414163272303001642) (lf 127008828350631) (lf 3383707)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 134706483716275) (lf 136354072559706)) (node (lf 11879686315) (lf 133605361344659) (lf 3187075) (lf 11879686315)))) (node (node (node (lf 9597689991) (lf 131403384971407) (lf 1761367) (lf 3391773)) (node (lf 114909770817679) (lf 31339772796951) (lf 6241820701) (lf 3359067)) (node (lf 102814874558603) (lf 68723839311917) (lf 59930564976683) (lf 105563585773596)) (node (lf 7046766631) (lf 6241787981) (lf 139104933028053) (lf 7046766631))) (node (node (lf 5033271307) (lf 106114751783057) (lf 999917878962176150) (lf 3211559)) (node (lf 5570256915) (lf 1515577) (lf 1135028616360984732) (lf 3309929)) (node (lf 121506840682645) (lf 14228750536) (lf 1071986469458690218) (lf 126456051843126)) (node (lf 1400875) (lf 183623811153990) (lf 136904835801273) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 11289920815357093109778) (lf 136903762043093) (lf 3424567)) (node (lf 3691175955) (lf 136901614297257) (lf 56631493189671) (lf 3342709)) (node (lf 12886220956) (lf 5973352521) (lf 16040943791) (lf 1572928)) (node (lf 129205167022219) (lf 50033618214931) (lf 139104597410012) (lf 129205167022219))) (node (node (lf 139279) (lf 3825639475) (lf 121510733373595) (lf 3178821)) (node (lf 1261056277933637652) (lf 102816351084699) (lf 8781695141208057757862) (lf 3506559)) (node (lf 96218610196615) (lf 6107521035) (lf 134156727894194) (lf 136354877866086)) (node (lf 15906250925) (lf 5973385299) (lf 3285391) (lf 15906250925))))) (node (node (node (node (lf 155655) (lf 26941189349391) (lf 5973385237) (lf 3482023)) (node (lf 122887) (lf 7852204085) (lf 990912328639266970) (lf 3342667)) (node (lf 3959660571) (lf 102816283967642) (lf 66527500755017) (lf 105562780467216)) (node (lf 100617059360903) (lf 120410282221707) (lf 68727597867123) (lf 1982578))) (node (node (lf 11208351879) (lf 1071952929991475342) (lf 1540278906820018198) (lf 3440927)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 139103053766869) (lf 3244381)) (node (lf 837755303000948874) (lf 1441222253865304112) (lf 1630361895557480490) (lf 1277980)) (node (lf 11879653543) (lf 14832738507) (lf 1135043461982617780) (lf 11879653543))) (node (node (lf 5033385995) (lf 864788446912544912) (lf 5973401685) (lf 3457327)) (node (lf 10403111059) (lf 66524279136297) (lf 193520221225040) (lf 3539307)) (node (lf 990879889489084556) (lf 6912925767) (lf 68726792478797) (lf 105565599039546)) (node (lf 10994520702001000833034) (lf 663629) (lf 136904768684216) (lf 10994520702001000833034))) (node (node (lf 95118293049483) (lf 133603213615283) (lf 51133398278171) (lf 3506491)) (node (lf 3691175955) (lf 1116994424628740264) (lf 128108608643271) (lf 3187075)) (node (lf 1482925) (lf 13490512009) (lf 64329148424243) (lf 133055269191766)) (node (lf 3288703019) (lf 12470512453668838203410) (lf 8658067577) (lf 3288703019)))) (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 14832804051) (lf 3244301)) (node (lf 783705509597364358) (lf 12148170901) (lf 6241869901) (lf 3539279)) (node (lf 6107127827) (lf 68723839311931) (lf 136904835915977) (lf 128652524994576)) (node (lf 819750800968704134) (lf 128656552321162) (lf 13724918087124272185396) (lf 819750800968704134))) (node (node (lf 13356032135) (lf 35737416622097) (lf 122610110881943) (lf 3178789)) (node (lf 1204243) (lf 101717107859607) (lf 139103053766813) (lf 3440993)) (node (lf 981886983751221386) (lf 12953518240) (lf 130307900334283) (lf 119858445107246)) (node (lf 12416589993) (lf 15906513101) (lf 13872528070710125199448) (lf 12416589993))) (node (node (lf 13624254603) (lf 32439284441139) (lf 5973401673) (lf 3211569)) (node (lf 14161240211) (lf 4362543145) (lf 1859683) (lf 3342701)) (node (lf 157231907782670) (lf 127008023044231) (lf 139104127639757) (lf 128655343566906)) (node (lf 129204361732267) (lf 14027423888) (lf 14020102025498824769596) (lf 129204361732267))) (node (node (lf 112711552868493) (lf 133602945163411) (lf 1558296054712647706) (lf 3375425)) (node (lf 5838921751) (lf 33539064487963) (lf 128108608413863) (lf 3416479)) (node (lf 56628540153895) (lf 15638143177) (lf 1666395641519685682) (lf 128657491050586)) (node (lf 3288702989) (lf 133605361377491) (lf 8658034753) (lf 3288702989)))) (node (node (node (lf 1543626759) (lf 131403519221927) (lf 14564368533) (lf 3522841)) (node (lf 95667109314694) (lf 16443154581) (lf 68725718605901) (lf 3424599)) (node (lf 85232590957988797898440714) (lf 35738221977629) (lf 128108541313192) (lf 138548129792016)) (node (lf 1384489) (lf 6241755211) (lf 136905641320629) (lf 1384489))) (node (node (lf 109962438246537) (lf 97318524526737) (lf 118211661586583) (lf 3309861)) (node (lf 3422740499) (lf 101167352135830) (lf 995415378645057692) (lf 3424615)) (node (lf 10478164998020038606860) (lf 1679561) (lf 131407411962027) (lf 105565330604086)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 136905641238745) (lf 15637881001))) (node (node (lf 11476885643) (lf 63225878470707) (lf 8120901705) (lf 3326259)) (node (lf 116560313360530) (lf 136901614297269) (lf 16242229475) (lf 3424627)) (node (lf 157231907782670) (lf 1646665) (lf 130307833036972) (lf 138550948364346)) (node (lf 102816082649227) (lf 63227757764691) (lf 16980541676) (lf 102816082649227))) (node (node (lf 918828892453707914) (lf 1089971177462849682) (lf 122610379350219) (lf 3506497)) (node (lf 117657878806662) (lf 1414163272303001626) (lf 131407143297191) (lf 3408255)) (node (lf 10847144907794660253702) (lf 1663051) (lf 134706483585203) (lf 138553095848026)) (node (lf 11611234445) (lf 981902380739747986) (lf 3195139) (lf 11611234445)))) (node (node (node (lf 10134560903) (lf 792729753094504590) (lf 48934106587159) (lf 3490077)) (node (lf 97317584773261) (lf 30239992635415) (lf 8389369933) (lf 3391835)) (node (lf 120407060603019) (lf 68723839311901) (lf 58830516477995) (lf 117658213859356)) (node (lf 3825606697) (lf 7315529805) (lf 139104933028021) (lf 3825606697))) (node (node (lf 1812062219) (lf 106114751766673) (lf 972895731106496662) (lf 3309867)) (node (lf 10134659219) (lf 35737953558581) (lf 14967070935) (lf 3342697)) (node (lf 121506840682637) (lf 1630279) (lf 1071986469458493610) (lf 128655075131446)) (node (lf 32438747504683) (lf 183623811153934) (lf 136905574121688) (lf 32438747504683))) (node (node (lf 9887797121271134789642) (lf 102816619602099) (lf 136903762043081) (lf 3506487)) (node (lf 188423) (lf 136902151184565) (lf 1612345848116297798) (lf 3252619)) (node (lf 12886220944) (lf 7047094345) (lf 16040911023) (lf 136352327729216)) (node (lf 837765199746654346) (lf 63227757748243) (lf 139104597410012) (lf 837765199746654346))) (node (node (lf 3154255887) (lf 4094074931) (lf 999920078253867210) (lf 3227973)) (node (lf 1261056277933637640) (lf 102816283967642) (lf 1044962122311188646) (lf 3539327)) (node (lf 127005338443943) (lf 7181262859) (lf 134156727763122) (lf 138553901154406)) (node (lf 15906218125) (lf 6241820755) (lf 3293443) (lf 15906218125))))) (node (node (node (node (lf 141838208024582) (lf 26941189316623) (lf 7852499029) (lf 3514795)) (node (lf 385039) (lf 4094074901) (lf 999919527894007962) (lf 3359055)) (node (lf 6107144219) (lf 35738222026805) (lf 66527500754985) (lf 117657408552976)) (node (lf 127005875364007) (lf 129206375243915) (lf 66528306159701) (lf 2031736))) (node (node (lf 13355835527) (lf 1450033) (lf 122610110882003) (lf 3473695)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 121510733455517) (lf 3318163)) (node (lf 981870491076804746) (lf 1441222253865271344) (lf 131407546245347) (lf 133051376877596)) (node (lf 12416524455) (lf 15906480331) (lf 2039929) (lf 12416524455))) (node (node (lf 9597722763) (lf 864788446912512144) (lf 5973401673) (lf 3506479)) (node (lf 12013723795) (lf 8120639543) (lf 193522637176920) (lf 3195245)) (node (lf 990878240020267148) (lf 5839052807) (lf 68726792478765) (lf 117660227125306)) (node (lf 10994736874783114616842) (lf 663625) (lf 2072701) (lf 10994736874783114616842))) (node (node (lf 112711552835723) (lf 133602810945683) (lf 51133398212635) (lf 3522875)) (node (lf 5838659603) (lf 1116998273120780456) (lf 128108608643239) (lf 3219847)) (node (lf 12081004712) (lf 14564335817) (lf 63228563054643) (lf 136353804124246)) (node (lf 4094009387) (lf 120410953392339) (lf 1056893) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 1360112928808026126) (lf 16443416787) (lf 3490065)) (node (lf 79174434898054) (lf 16443154611) (lf 8389369947) (lf 3162451)) (node (lf 3959644171) (lf 68723570860085) (lf 136904835915945) (lf 1179664)) (node (lf 1035927981531660455) (lf 128657491845258) (lf 13724936101522781667380) (lf 1035927981531660455))) (node (node (lf 7305658333200028598407) (lf 35737416605713) (lf 119311441649815) (lf 3195173)) (node (lf 1543675923) (lf 100617327796375) (lf 139103053717661) (lf 3490145)) (node (lf 1286173) (lf 12953452704) (lf 130307900334251) (lf 128654538260526)) (node (lf 11879653513) (lf 15906611405) (lf 13872528070710125199416) (lf 11879653513))) (node (node (lf 10403045515) (lf 63225610018867) (lf 8120901719) (lf 3162419)) (node (lf 14161436819) (lf 66524816023593) (lf 63229100089443) (lf 3285391)) (node (lf 19193348118) (lf 126458200129735) (lf 139104127639725) (lf 1523770)) (node (lf 102815948431499) (lf 14027391120) (lf 14020102025498287898684) (lf 102815948431499))) (node (node (lf 112711552966797) (lf 133603213598867) (lf 1558296054712582170) (lf 3408193)) (node (lf 118209782145171) (lf 33539064422427) (lf 131407143526599) (lf 3539325)) (node (lf 30239724199943) (lf 14564270217) (lf 1666395090623021106) (lf 1785946)) (node (lf 7315267629) (lf 120410953375891) (lf 1056833) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 96218744414351) (lf 16443482325) (lf 3244315)) (node (lf 10035389090457605750796) (lf 1098979476296319124) (lf 68725718605853) (lf 3490135)) (node (lf 102814874558611) (lf 68723839311925) (lf 136355079848104) (lf 100066027552796)) (node (lf 3288670247) (lf 7315497035) (lf 139104664576213) (lf 3288670247))) (node (node (lf 1138699) (lf 106114751783081) (lf 122609976533143) (lf 3326245)) (node (lf 5570224147) (lf 101167352037526) (lf 1135028616763703452) (lf 3457383)) (node (lf 121506840682651) (lf 1745097) (lf 131407411765419) (lf 117659958689846)) (node (lf 15637749897) (lf 5436432399) (lf 136905641238713) (lf 15637749897))) (node (node (lf 13624369291) (lf 63225610002451) (lf 729161) (lf 3359031)) (node (lf 1237015) (lf 106115288719529) (lf 16242262243) (lf 3506547)) (node (lf 106113677893777) (lf 5436416071) (lf 138554371571884) (lf 119859653066816)) (node (lf 129205167055019) (lf 63228026200147) (lf 16980541660) (lf 129205167055019))) (node (node (lf 1171471) (lf 1089973376486105234) (lf 122610379350171) (lf 3522881)) (node (lf 117659959222418) (lf 1414163272302936090) (lf 1071984270166999238) (lf 3441023)) (node (lf 10847144912192706764806) (lf 6107537483) (lf 133605898215603) (lf 128658296356966)) (node (lf 15906218155) (lf 1089988771796639890) (lf 3227907) (lf 15906218155)))) (node (node (node (lf 11208302727) (lf 1071953480082866342) (lf 1540279456911474758) (lf 3522845)) (node (lf 114910844559501) (lf 11437233557518980268054) (lf 6241755165) (lf 3473755)) (node (lf 120409073885339) (lf 95509714830349899516968988) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 3288670217) (lf 5436448781) (lf 1135043461982863540) (lf 3288670217))) (node (node (lf 2885804043) (lf 106114751733905) (lf 999917878962077846) (lf 3359023)) (node (lf 10403094675) (lf 35737953558569) (lf 14967062742) (lf 3359083)) (node (lf 720662262378037388) (lf 5839069255) (lf 1062978719843958954) (lf 1490998)) (node (lf 58827831877675) (lf 183623811121166) (lf 136905574121656) (lf 58827831877675))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 119311374647496) (lf 3522871)) (node (lf 450583) (lf 136902151184553) (lf 1612345848116297766) (lf 3375481)) (node (lf 160532187676712) (lf 14027399367) (lf 131407344877742) (lf 138551351017536)) (node (lf 1053937981860438154) (lf 63228026183699) (lf 3129472) (lf 1053937981860438154))) (node (node (lf 3154239499) (lf 7852171315) (lf 8191345281055680184474) (lf 3293509)) (node (lf 1269787) (lf 12550815914) (lf 1071984270166769830) (lf 95667175669776)) (node (lf 100616656707719) (lf 58829979607051) (lf 1099011914909499570) (lf 1917034)) (node (lf 1062946280693907596) (lf 7852433491) (lf 3326211) (lf 1062946280693907596))))) (node (node (node (node (lf 1138823) (lf 1360113478899417126) (lf 7852433429) (lf 3547567)) (node (lf 96216999387275) (lf 7852236853) (lf 1810525) (lf 3457359)) (node (lf 50031738724379) (lf 35738222026797) (lf 1621353597059530792) (lf 119856431841296)) (node (lf 127005338427527) (lf 129207314768011) (lf 66528306159669) (lf 2064508))) (node (node (lf 11208417415) (lf 35737416622125) (lf 119311441748119) (lf 3490079)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 139103053766861) (lf 3375457)) (node (lf 981886983818403986) (lf 106115288670369) (lf 131407546245323) (lf 136349911810076)) (node (lf 11342766217) (lf 13758980237) (lf 66528306077785) (lf 11342766217))) (node (node (lf 10403029131) (lf 864788446778294416) (lf 8120901719) (lf 3522863)) (node (lf 14161207443) (lf 4362543157) (lf 193522637176912) (lf 3244397)) (node (lf 990879889489035404) (lf 127008023060679) (lf 1639370194860736556) (lf 119859250413626)) (node (lf 102816082665643) (lf 663569) (lf 68727329235005) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 1558296054712647754) (lf 3309885)) (node (lf 3691175943) (lf 1116998273120764072) (lf 131407277777095) (lf 3375485)) (node (lf 1368103) (lf 15638077641) (lf 1666395641519816786) (lf 138552827412566)) (node (lf 7315234859) (lf 133605092925651) (lf 8658067521) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 97318524510375) (lf 14832836821) (lf 3424537)) (node (lf 95667176464522) (lf 12416622741) (lf 6241869853) (lf 3277139)) (node (lf 6107127819) (lf 68723570860077) (lf 136904835670185) (lf 133050571571216)) (node (lf 1035923583082487942) (lf 1679437) (lf 139104933028083) (lf 1035923583082487942))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 122609976631495) (lf 3227941)) (node (lf 1812111379) (lf 828762948696850582) (lf 139103053652125) (lf 3514795)) (node (lf 51131384569877) (lf 106115221553312) (lf 130307900137643) (lf 1425454)) (node (lf 15637815465) (lf 14832738445) (lf 13872528070710125068344) (lf 15637815465))) (node (node (lf 11476787339) (lf 63225878454323) (lf 8120901717) (lf 3277107)) (node (lf 1220629) (lf 8120705081) (lf 133606435250403) (lf 3482023)) (node (lf 19193348110) (lf 117661167575174) (lf 130307900154029) (lf 133053390143546)) (node (lf 129205167038635) (lf 1728595) (lf 139104664527069) (lf 129205167038635))) (node (node (lf 918820095555379338) (lf 837769598330101906) (lf 1558295504352788506) (lf 3440961)) (node (lf 118209782145159) (lf 32439015923739) (lf 131407143526567) (lf 3359103)) (node (lf 56628540203047) (lf 15638012041) (lf 134706483716307) (lf 133055537627226)) (node (lf 7315365933) (lf 133605092909203) (lf 3162371) (lf 7315365933)))) (node (node (node (lf 4764917767) (lf 131403384971431) (lf 14832803989) (lf 3293467)) (node (lf 88520417992845) (lf 1499191) (lf 8389369941) (lf 3539287)) (node (lf 120407060603027) (lf 35738221912093) (lf 1925227) (lf 102265050841116)) (node (lf 3825541159) (lf 5167996941) (lf 139104664576181) (lf 3825541159))) (node (node (lf 1006739467) (lf 97318524493969) (lf 999917878962176198) (lf 3162407)) (node (lf 3422773267) (lf 100617260679318) (lf 1135028616763637916) (lf 3211625)) (node (lf 121506572230797) (lf 1745101) (lf 1071986469458690250) (lf 119858981978166)) (node (lf 8560118009301034123400) (lf 5436399631) (lf 136905641107641) (lf 8560118009301034123400))) (node (node (lf 13624500363) (lf 11289920813158069854226) (lf 991321) (lf 3408183)) (node (lf 188435) (lf 136902151184567) (lf 1892455) (lf 3309941)) (node (lf 10805805200) (lf 7047028807) (lf 16040943847) (lf 128655746220096)) (node (lf 129204361715851) (lf 63228026216531) (lf 16980476124) (lf 129204361715851))) (node (node (lf 3154255887) (lf 1482805) (lf 121510733439131) (lf 3547567)) (node (lf 117659959222406) (lf 1414162721943142426) (lf 1071984270166999206) (lf 3473791)) (node (lf 100617059377319) (lf 7181393995) (lf 134156727894226) (lf 1884262)) (node (lf 11879686285) (lf 1089990970819895442) (lf 3260675) (lf 11879686285)))) (node (node (node (lf 13355786375) (lf 1071953480082866318) (lf 1540279456911474710) (lf 3359007)) (node (lf 6493974569610265067656) (lf 1396146674501828646) (lf 8389369885) (lf 3490139)) (node (lf 120409073868947) (lf 1581121) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 7046832169) (lf 7315496973) (lf 1117027414004367540) (lf 7046832169))) (node (node (lf 5033287691) (lf 864788446912544936) (lf 999917328870719638) (lf 3408175)) (node (lf 12013707411) (lf 4362543159) (lf 6241853521) (lf 3391851)) (node (lf 8117288054694580748428) (lf 6912811079) (lf 1071985919098699946) (lf 136351656640566)) (node (lf 58827831894059) (lf 183623408467982) (lf 136905573990584) (lf 58827831894059))) (node (node (lf 95117487743115) (lf 133602945179827) (lf 136354006204616) (lf 3359035)) (node (lf 712727) (lf 864792845495992488) (lf 1612345298024710182) (lf 3424633)) (node (lf 1417385) (lf 14564270279) (lf 1990771) (lf 126458199326806)) (node (lf 1053944578930204810) (lf 12470404365078758055954) (lf 1958111) (lf 1053944578930204810))) (node (node (lf 122891) (lf 4094107701) (lf 999920078253867162) (lf 3342661)) (node (lf 1946378259) (lf 12550815898) (lf 1071983720075411622) (lf 100065222246416)) (node (lf 127005875314855) (lf 12175328519691929477130) (lf 133605831098546) (lf 136355146301546)) (node (lf 1433647) (lf 5704933397) (lf 3350935) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x187a3c5c3eb086d 0x1e3e335878d8de2 0x19aa320c6e10c81 0x115c3c247918de2) (w 0x1e56088814c8f27 0x19d23cbc04f0115 0x181433946758c0e 0xbfa3ccc627064a)) (q (w 0x1b8436f479b81fa 0x13d2337c66f0f3b 0x1bc431e479f899e 0x1e8e37086aa8f43) (w 0x16bc26486df8dbe 0x1e9e3c686a68f4b 0x1bbc2ee47a982a2 0x1bc437747ab8c12))) (q (q (w 0x1ebe2ee86a70f5b 0x1bc432f47b18992 0x1ad630186b48cbf 0x69415947b389be) (w 0x1b723dbc2b70f6b 0x1ee62ee87ad8f5a 0xaca31ec7910c79 0x6a428a47bb8572)) (q (w 0x1efe1d983388f7b 0x53c314c6070c51 0x1bec3e1c1110f83 0x1abc30647c58bba) (w 0x1f1e0ea82228c1b 0xbf23e4c1b90601 0x123c39147cb84d2 0x1be42ee47cd8eda)))) (q (q (q (w 0x1f4631386050f9f 0x1f4e32186cf0c49 0x53a3eac3090e45 0x5fc39e47d78222) (w 0x6fc10447d98eee 0x1f7622387b08fb7 0x19323efc26d0019 0x57412b862b0dc6)) (q (w 0x1f86160829e8c9b 0x14ea3f1c2910b45 0x10f23f2c21f00a2 0x53a3f3c5e109e6) (w 0x1e6c0a747e98fa6 0x190c30186250fd7 0x1fbe06e81508fdb 0x174a3f8c28904dd))) (q (q (w 0x197c33547f383ea 0xc2c19082f10feb 0x61427b47f78bca 0x1fee2c7857a8ff3) (w 0x1ab2304c6090dcd 0x1ffe33987fd8d5e 0x1b3c3434801898e 0x1a2635786889007)) (q (w 0x180432c48058c8a 0x1826304861e8c03 0x19b230fc7a7098d 0x1a62403c6e90dd6) (w 0x202635386998de2 0x19fa405c6eb0cc1 0x203631a83310bfe 0xcb237ac6f50bb9))))) (q (q (q (q (w 0x190a407c5d703f2 0x19c410588118c06 0x4a400581268ce3 0x19ac3788654824f) (w 0x195612482f28253 0xa8c409c6050cb5 0x1b8434948158c4e 0x108440cc623102f)) (q (w 0x207630086229037 0x204e31388130549 0x177432186cf0ded 0x191a410c20b103f) (w 0x72410f46478c0e 0x2096118832c9047 0xce2413c185056d 0x111c39f4829894e))) (q (q (w 0x1ba2416c7351057 0x1814313482f8dd6 0x20ce0d481649063 0x131a41ac1af0b79) (w 0x52a302c6050d5a 0x17e4327414b9036 0xcc22fcc63104b2 0x17fc31a46318cf2)) (q (w 0xa0433f85ff82ba 0x13411142818662 0x1ab62c785be8c6b 0x20de19481f105f9) (w 0x16fc2e185931065 0x20e602982fc9067 0x75410e483b85fe 0x20fe0ea853a907b)))) (q (q (q (w 0x14e2420c58f0af1 0x19c41914843899e 0x21160c282208ce3 0x1a9c342c6f10d09) (w 0x1a6a424c3bd108f 0x178c3ad484b8dd6 0x163c2dd484d8bce 0x21464018624909f)) (q (w 0x17a43ad4853877a 0x17a439f48558bda 0x1906320865890af 0x54232cc85302a1) (w 0x180e32186030c4a 0x13f2321c81b02a1 0x88a429c1850ab6 0xc243944859830a))) (q (q (w 0x1e44377485b8616 0xc6c3c8c5dd0646 0x1e663cc815090bb 0x177c0e986350601) (w 0x217e2f487788c6b 0x82a430c1d3043d 0x40c38f46038c06 0x1abc37c48638e92)) (q (w 0x542313c6270df3 0x17a43c248658fa2 0x21a612d82fc90cf 0x1af2435c3ab0aa9) (w 0x6fc17a46bd8de2 0x584170486d8622 0x58c17142e185ca 0x1b8436942e582be)))))) (q (q (q (q (q (w 0x21be08e81568da7 0x11fc24283a30715 0x172c403832090e3 0x1cdc0b78768900f) (w 0x21d614482fe90e7 0x1fd619087f505e5 0x17ba43bc6410419 0x1431588798dc6)) (q (w 0x16142d7487b82ba 0x21fe22b85ae90fb 0x832368c6eb0da1 0x18f41914881837e) (w 0x924157463d8412 0x17c42f780049107 0x17c60f881de8bdf 0x832442c2bf0641))) (q (q (w 0x181c332488782de 0x1996162887e8c0f 0x14fa43fc49f0b91 0x14fa444c05300aa) (w 0x1752445c04f00a2 0x128c414488d8b02 0x1212414c47b0947 0x167a447c11f07da)) (q (w 0xa342ea48918822 0x225623b83009127 0x87a44bc6cf0d81 0x6fc29048998346) (w 0x1afe37586be9137 0x148a44ec40d07e9 0xdb40db489f899a 0x228e30382f09143)))) (q (q (q (w 0x1a32452c4150bad 0x1752346c6790dc6 0xd840db48a78b32 0x8ac38648a986c6) (w 0x1d6a455c72f0457 0xd7c1a848ad858a 0x22c621f8439115f 0x1aca459c3eb0909)) (q (w 0xac21f46b38dc2 0x103c19c48b5804e 0x22e61d1847e916f 0xce2123c163048d) (w 0xada45dc41106da 0x57c17348bd8492 0x14f42ab84d2917f 0x230e22685ae9183))) (q (q (w 0x90e122815f0485 0xb7a122c5010b85 0x6cc28948c58512 0x170a463c5bb0b7e) (w 0x75c11148c9835e 0xacc0d2818e9197 0x19e2467c2b7119b 0x19e6198800510f2)) (q (w 0x21e62ad855909a1 0x946125825110f5 0xcb419581ab05c5 0xae428085bc91a3) (w 0xc0a469c2a309ba 0x63c15848d584d2 0x57246bc16105a2 0x10442e8480d901a))))) (q (q (q (q (w 0x236e2c785d091b3 0x23762f285ed0eb9 0x12da46fc35f069d 0xada25ac4b5066e) (w 0x9a417f44b784d2 0x238e1f5843891c3 0x239625383810901 0x11fc473c4150aed)) (q (w 0x116c2dd48e987d2 0x6cc2df48eb8a1e 0xd7c21c48ed8b76 0x17e40ae48ef887e) (w 0xea41d780a28bf3 0x210e2ab884291e3 0x23ce07680ef0019 0x23d60a687a70989))) (q (q (w 0x23de23d80fd090e 0x53245cc8b90909 0x9a42bf48f981be 0x23f6375862091f7) (w 0x1eb62ee87ad0b5d 0x1ebc26248ff8b06 0x240e42586f29203 0x1234482c5dd08ce)) (q (w 0xde433c49078bca 0x133c2bb437586ea 0x11ec02a838a86f3 0x20740a8490988fe) (w 0xc6c190490b8542 0x15cc2cf490d8bce 0xd8c018490f851a 0x24460d8801f803e)))) (q (q (q (w 0x1e5434dc8fd0d35 0x19e247ec11108da 0x17721e8c3d907a2 0x41423643d98dee) (w 0x1b3c34e46f786ee 0x148c233869d8d82 0x7240b246c186ee 0x244e0c3817b001a)) (q (w 0x132248ac28d05f9 0x24660a789178f4e 0x53248dc079078e 0x112440d491d8206) (w 0xe2248fc8f901be 0xc2490c33907ca 0x6605480a50032 0x88a491c48d08d9))) (q (q (w 0x202426248999132 0x189c0a7492588d6 0x249e04286278bba 0xa82494c2690af1) (w 0x24ae0a6881d903a 0x1a4e34987a30989 0x1e8e20f881902a1 0x53240cc9170299)) (q (w 0x24b606e89178fa2 0x206e075881b0299 0x1322497c1d911a9 0x115c2624931878a) (w 0x24d624389009267 0x1bac379c6f30bb9 0x245a49cc6e9126f 0x1be434a493b8222))))))) (q (q (q (q (q (q (w 0xd0c37cc4210bba 0x1bac35484c4927b 0x7d40ed46a98dd2 0x24fe1a8843a8dd3) (w 0xcc24a0c9390b91 0x1abc34a467f8cfe 0x250e07586f88d2b 0x1bea4a2c1d90fbd)) (q (w 0x251e2ee82f70c0e 0x1bec32ec6770cb9 0xb144a4c5dd0542 0xa421c494b81c2) (w 0xd4421b494d886e 0xb642e1494f929a 0x254e013818e92a3 0x254a4aac2b10566))) (q (q (w 0x254e15882b302c2 0x16c24abc0eb0299 0x1a9436b47b98f72 0x2566198858d0cfa) (w 0xac24adc1ab0569 0x6942e1495d85aa 0x13da4afc50d09ee 0x97c2bc496182fe)) (q (w 0x102c2ea49638b26 0x259e2ab85e092cb 0x131233dc67b0661 0x1ef427f49698d4e) (w 0x24dc33047bd89ea 0xad249bc2f50cc3 0xe1429e496b85ae 0x25be2db82b292db)))) (q (q (q (w 0x131a4b8c11105ed 0x10ea378c6f10d4e 0x1bc437749738676 0x1bc624686ef8bba) (w 0x144a4bac4411201 0x97c2bd49778352 0x44423649798b26 0x25f622f843892f7)) (q (w 0x168a33ec67d0661 0x25fe2bb857f051a 0x16aa4c0c8b50569 0x66428449838dbe) (w 0x174a0ccc4db09be 0x179448045098b1e 0x211c2634985891a 0xf1c03c88478776))) (q (q (w 0x1b3c312814e930f 0x1a3419846878d0e 0x1a3642484c88663 0x11ea34fc6af0d3d) (w 0x3ac15046cf881e 0x14dc02b83889093 0x198417949898a72 0x1774481846a8cc3)) (q (w 0x262e0d983289207 0x53a4c6c07910c9 0xcec1de498f80f2 0xacc01382b09323) (w 0x265616b85be9327 0x1322459c4bb1165 0x17a433249978bda 0x21762f3885c8ccb))))) (q (q (q (q (w 0x122fdc5fb0009 0x17cc00245fd8bfa 0x17d62fa80048be7 0x572002c5f70009) (w 0x18b40ae45f78c56 0x18b6317815c8c57 0x17720aec63302b9 0x1bac30c45dd8df6)) (q (w 0x183e370860e8c33 0x186a308c6af0c21 0x19dc309461b8d5e 0x187633b861c8c27) (w 0x1b12317c6e30c6d 0x1b942f946338dca 0x18ae372862a8be7 0x18b22fac6db0be9))) (q (q (w 0x1b6c33d462d8db6 0x1636680048c6f 0x17ea30bc6a50c2d 0x1a9433e45fb8d4a) (w 0x194e33486528cef 0x243a2fec6690bf9 0x17943784669881a 0x19f614580d28cf7)) (q (w 0x11bc2118149077d 0xf6442588171006 0xfca352c6f30dea 0x1abe066800d0696) (w 0x15e2362c2a90fe1 0x1b362bb83f3019a 0x252236dc11111f1 0xddc23746e181ba)))) (q (q (q (w 0xc2419046e38222 0x1bae42586f28dcb 0x2032378c3771209 0x77237dc5030a0a) (w 0x31c467490580a6 0x32c17f490f8012 0x266e3d5866a9333 0x1bcc425879b08d5)) (q (w 0x267e34d814e933b 0x5424d0c5fb0ca1 0x102c47349a380f2 0x15e4206857e91cf) (w 0x269e34383be934b 0x26a621b84ed0bc1 0x17f24d5c69b08dd 0x26b60a880e901ca))) (q (q (w 0x19e24d7c3190bfd 0xc924d8c345067a 0x31c1f949b39336 0x26de2fe8690936b) (w 0x5424dcc3cf0af5 0x5fc17349bb8c52 0xeea4dec4b70566 0x26fe03c86878d0e)) (q (w 0x11b24e0c2c50f59 0x9243dd46eb8dd6 0x270e15c83288f77 0x11fa4e2c1a30561) (w 0x23e420f80fd079e 0x1f3c418869501be 0x27261a5843e938f 0x172a1bac3dd06e9)))))) (q (q (q (q (q (w 0x18242e449399272 0x266e4cd83209397 0xcb22b1c5630b95 0x24aa04ec143013a) (w 0x7d42aa49cd84a6 0x274606a843c939f 0x1b224e9c0230019 0x7bc364c5470cee)) (q (w 0x18ac35b850693ab 0xd0c03c814a93af 0x276607e89568297 0x1e424edc3cf0871) (w 0x125423549dd8616 0x33448749df820a 0xcc619883e0921f 0x278625684af0671))) (q (q (w 0x23624f1c5ff0d95 0x1ef246cc45f081e 0x31c1fb49e5885e 0x151a4f3c43d086e) (w 0x1b1c2a349e983de 0x1b1e04185fc8a8f 0x1e7a4f5c34709e9 0x4c1df479f8aae)) (q (w 0x14da4f6c3450842 0x27c62ab89ef899e 0x27ce2ca83e70aed 0x15e24fac88d0f59) (w 0xe4c1dc49f78b2e 0xe941c549f98732 0x27f60aa832c93f7 0x128631b86a30941)))) (q (q (q (w 0xdfa31bc4bb0bc1 0x1a8e1de83b9007e 0x53a4ffc0d70bf9 0x3bc4e44a01876a) (w 0x280e1af845e9393 0x3b42bd843f0822 0x281e19d843c940b 0x282619087ff0989)) (q (w 0x13da505c11b1165 0x254a506c4ff06c2 0xbfa4a9c5a30fc6 0x127c2624a0f823a) (w 0x27bc1d189889423 0xd2c21e49ef899e 0x28561a483389427 0xa8250bc61f0299))) (q (q (w 0x286e32e8a198492 0x76450ec1190601 0x120406583f4943f 0x288e088846e9443) (w 0x2662512c3430839 0x7c44824999819a 0x73c1804a2785fe 0x276e06a89da9453)) (q (w 0x277a515c3730901 0x1202516c6211096 0x9a41584a2f8716 0x12a425283389463) (w 0x14fc1d689ce9467 0x16042de49cf8a6e 0x28de1a4843c946b 0x62a51cc2d70651))))) (q (q (q (q (w 0x28ee27b84f50056 0xadc15a828904e9 0xd1c22d843c947b 0xf6c0728422947f) (w 0x116c22c83389483 0x27ae28589ea9487 0x16fa522c0ef1425 0x288423d4a478b42)) (q (w 0x29262a685d69443 0xc82525c54b0671 0x45c23f4a4d8616 0x29461858322949f) (w 0x9c0d282ab0315 0x16f2529c43d09f6 0x66252ac59b05a6 0x294c2e14a578d72))) (q (q (w 0x166c2ea4a53868e 0x296e01380f094b3 0x9ca52ec54b0bad 0x297e17e83010192) (w 0x298637a86d30acd 0x3b4531c267056d 0x299e16985be94cb 0xbfa534c3cf0875)) (q (w 0x3f448b4a6b84b6 0x29be52e833894db 0xdd2538c50d12a1 0x10a427a437587aa) (w 0x25be4b7857887ab 0xbf2533c59314cd 0x29d61348a73839e 0x236a53bc3f10afd)))) (q (q (q (w 0x15742f04a798946 0x29f606e814c94f7 0x29fe1d683a508f5 0x290a540c4a711b5) (w 0x2a0e1f584bb14fe 0x15ea542c0d30289 0x2a02543c59304c6 0x2552540ca431506)) (q (w 0x5242354a8384d2 0x2a2e00380f09513 0x53a546c1af0a25 0x18ac3254a8f81fa) (w 0x15342e9464b845e 0x229e45383389523 0x1762549ca330901 0x1b7c2624a958cd2))) (q (q (w 0x2a5e1e7843e8dbf 0x137254cc3350965 0x542282c50502d6 0x9e43264a9b81d6) (w 0x2a760aa832a84f3 0x162a54fc2d70655 0x22da550c6770dae 0x3b421c4aa38746)) (q (w 0x16442bb4aa587de 0x3ac3ca4aa787ce 0x2aae13683029553 0x293a556c99f08d5) (w 0x10241fb4a4f87e2 0x13d41b587bc955f 0x260e4c184c89563 0x107a559c3370aa5)))))))) (q (q (q (q (q (q (q (w 0xf5c20e4ab587ae 0x2ae63ef82fe956f 0x1e8e06f83d70f45 0x174a55dc59b0b7d) (w 0x3744854abd8b36 0x2b062cb85d4957f 0x267e082899f0ded 0x170a561c65d0545)) (q (w 0x7e42e94ac585ba 0x2b261128328958f 0x16f4565c4110b41 0xdac0d78514959b) (w 0x2b46083846a959f 0x31e01380c70019 0xa02569c1d30601 0x66c0f5839d0806))) (q (q (w 0x1cfa0f5c1330262 0x264421e4281859e 0x200452844038d0a 0x133c29f4801891a) (w 0x2b5e22b890095ab 0x282622b82cf1411 0x2b66084810d0bf9 0x2b6e16483150641)) (q (w 0xc5419082830b95 0x89c11485f695bb 0x42c08785fa95bf 0x131c404846895c3) (w 0xc14163832088d3 0x89c114815c9013 0x2b9608e830095c7 0x2b9e20884090aed)))) (q (q (q (w 0xc02574c0890441 0x133c5734aeb83aa 0x8842f8822295db 0x190e06f86428be3) (w 0x26d2577c17b09ed 0x98c17e49b58812 0x14e41d2838895e3 0x8ec1964af38a7e)) (q (w 0x2bde13682fe95eb 0x6257cc5ed0f9d 0x2bee05481b506de 0x15e257ec1f90bad) (w 0x87257fc2630b26 0x32417e4b0182f6 0x41c4364b038602 0x2c16082814e90db))) (q (q (w 0x82a583c4a308fd 0x9ca584c64702ce 0x31c21e4b0b851a 0x103c23f4b0d886e) (w 0xd7c587c8b90672 0x32588c43f0872 0xa341374b13818a 0x22c258ac57f0aee)) (q (w 0xfac2bf4b1787da 0x15dc146857e9633 0x79443d4b1b87d6 0x2c6c137857e83cb) (w 0x61415a4b1d87d6 0x13fc0d4818a963f 0x2c8e1a38b2189ea 0x1ba629f86e90a6d))))) (q (q (q (q (w 0x5bc44386410549 0x69413a82b28c83 0x221e51e818f02c2 0x174c592c3ad0965) (w 0x94c2b54b278baa 0x2cae368856a9653 0xa7a596c647040d 0xd8421e4b2f84a6)) (q (w 0x944574b3186d6 0x13fa457c43f0872 0x2c3a599c023004a 0x2c3e21f8439068e) (w 0x154a59ac02909fd 0x2cde19485d303f2 0x13fa59cc40b07e9 0xfa45834b3b89aa))) (q (q (w 0xc341784b3d8672 0x15442eb430d8496 0x22f60b388bc967f 0x24a25a0c4cd0ad1) (w 0x152c2e94b438b1e 0x225644a85d4968b 0x14a42f084710ba9 0x16f43f885d3112a)) (q (w 0xce4521836b0d9a 0x15e42bb80cd168a 0x592366cae70b1e 0x23b414488959522) (w 0x163c2bc86cd0b7e 0x14e41d2853e8d9b 0x2d1e06e8864968b 0x8325a4c3430779)))) (q (q (q (w 0x5bc2f3881f903e 0x1cf43ac87770f0e 0x2144324b4b810a 0x1d340818722969b) (w 0x2d4606e8798969f 0x17725a9c0eb1215 0x232a451c30b1146 0x17ec31d48cb8ab2)) (q (w 0x8c40b241c38386 0x156c0c84b55846a 0x24220c8c21f0436 0x1344e94b578bbe) (w 0x2c0c4e9c21f043a 0x2d6e0e38b598602 0x2d7623b840b07ed 0x2d7e2e984150b3d))) (q (q (w 0x71c0b24b618bae 0x15e44d287e296c7 0x1b7e36f85ae96cb 0x13fa5b3ca0d069d) (w 0x133c27b4b69899e 0x6ac0d2821c96d7 0x15345af8a4896db 0x2dbe20583f296bf)) (q (w 0x154a452c8a50b3d 0x17542e98b71875a 0x14e25bac7f316e7 0xa2417e4b778a9a) (w 0x1676452859c96f3 0x2296246848f0e51 0x1c9a5bdc8790af1 0x115c3b84b7d88ae)))))) (q (q (q (q (q (w 0x2e062ad85e096ff 0x1c5a3dfc3cd0f7d 0x156c4584b83891e 0x2e1e1bb83ba970b) (w 0xada5c4c3ef1161 0xb740b24b8b8306 0x15645794b8d85b6 0x2e462ab84fc971f)) (q (w 0x25f25c9c27305fd 0x25f6199833707ee 0x2e4a5cac1cd0601 0x127c3b94b9390ea) (w 0x17525cbc8a50e3a 0x1a4c55a4b99881e 0x2e6e26687388d27 0x2dc25cec1f10601))) (q (q (w 0x2dc62ea85d303aa 0x2e3a5cfc29116f2 0x15643e34b8f83aa 0x26e62c089b88f8f) (w 0xcba450c36b1141 0x32c2bd4ba185ba 0xa445b94ba395ee 0x2e7e5cf832a974b)) (q (w 0x3c25d3c47716dd 0x2ba25d4c439129a 0xd9c1e44bab82f2 0x9c1104bad8756) (w 0x2ec62ef8baf8042 0x2ece15a82b11626 0x16fc5dac36b12ed 0x25dc2e14bb78b7a)))) (q (q (q (w 0x2edc2d08411066a 0xe1c08d848092ef 0xf2c19983cc9773 0x245402982fe8797) (w 0x7e410e43cd851a 0x77a5ddc5df03ea 0x134a5dec221009e 0x1540914bbf8ae2)) (q (w 0x2f0e2f689009783 0x16f25e2c2dd0651 0xddc2364bc785ba 0x2f2e08e847e9793) (w 0xfdc4f3800906a1 0x6cc1b58514979b 0x6fc28f4bcf8b72 0xdac1af879e97a3))) (q (q (w 0x2c3e25d8b0e8f3f 0x4aa402c8050415 0x1240394bd380aa 0xd8c05380a302aa) (w 0x17a43c443638666 0xb5c1584bd58bca 0x17b415f89b297af 0x13343d983d897b3)) (q (w 0x1bae08386ea8f67 0x170a5edc44d0ea1 0xb541974bdd85ae 0x33413a4bdf846a) (w 0x2f8e146857317c3 0x1d925f2c5590bc1 0x1e025f3c44908ae 0xa341584be986ee))))) (q (q (q (q (w 0x21662ad885897d7 0x2fb62f082130651 0x2fbe21b8361129d 0xca25f8cb550651) (w 0x13c10e4bf38462 0xac40628274809f 0x154c2ed4bf5856a 0x1f960eb87e497ef)) (q (w 0x1c2027c04f0441 0x175c0238bf98762 0x8825fdc141028e 0x170a5fec1af0352) (w 0x2f9a5ffc43706c2 0x592600c4410b86 0x2c4a601c4d102f6 0x301617f830103a6))) (q (q (w 0x301e11d823d02c9 0x33c12485810529 0x20bc09882f30b96 0x33e18886191016) (w 0x17f239ac0df0e69 0x26d2604c67f00fa 0x32c5ae4c0b884e 0x1e2e25d878a96bb)) (q (w 0x294241fc559107d 0x156c5804a518bce 0x2e2e0778b8a9603 0x2e1256dc5e315b5) (w 0x58c5af4b858bbe 0x1f962ac87e4981b 0x2ffa607c5ed0641 0x58c5cf4bff88b6)))) (q (q (q (w 0x2d5e2ac8b56973f 0x201a2f1c5e311fd 0x17a450448078bce 0x28262f38adc91ff) (w 0x2424c1c5e91305 0x3da047c08f000e 0x2e8a048c0f50012 0x129c52e40f584da)) (q (w 0x2760aa809c81ef 0x20024f7c55713dd 0x179c4ee48018bda 0x228e2f388a293bb) (w 0x154a56ec3090f21 0xb941944ba383ea 0x26942d185789823 0x30560c18a3c9827))) (q (q (w 0x305e00380090245 0x201a60cc0dd0e61 0x121c23f48078636 0x137626684dc9837) (w 0x1c4a60ec2d10651 0x7d40ef4c1f878e 0x592610c21d009e 0xb440b24c23983a)) (q (w 0x63a613c2d5184b 0x10f2614c2750012 0x8415a4c2b86a2 0x30be0c28bb6985b) (w 0x283428a4c31856a 0x15c0ed4c3389ee 0x155261ac5390a6e 0x59261bc539168a))))))) (q (q (q (q (q (q (w 0x2d9c27f4c39846a 0x30ee1bb852296cf 0x49261ec40d0871 0x840464c3f8186) (w 0xc2620c221009e 0x4d40ab436f86de 0x311608a82fe9887 0xbfa623c2a705f9)) (q (w 0x241417f4c498186 0x312e0b18869120b 0x2d92626c14502ad 0x1a742914c4f84d2) (w 0x304c0bf84d08d3b 0xbf2628c2691462 0x68c5184c5383ea 0x311c10d4a839506))) (q (q (w 0x59262ac04d188f 0x10342d04c5784b6 0x1e1c2c1878298b3 0x316e10783288b07) (w 0x8d41944c5d90d2 0x492630c2dd18bf 0x318e581830100aa 0x31960ea855916b1)) (q (w 0x2532633c3eb0aed 0x3fc2fe4c6987d6 0x36c2fe40ff8202 0x31ae08e84808203) (w 0x315a460c8c10a75 0xc0a636c23b047a 0x9c15943038186 0x902637c2691462)))) (q (q (q (w 0x58c5d24c7182aa 0x19a45ae85d4974b 0x10fc1af88b698e7 0x1f2c6064c758872) (w 0x2e8c2e94c77839e 0x145417183330522 0x11dc1f94c798366 0x2d84559859e98f7)) (q (w 0xd2c27e4ab396e6 0x318a63ec4d110f2 0x103c2df4c7f88f2 0x8c6164c818b32) (w 0xd9c1b285c2985b 0x9a412d85a09907 0x321e0c18222990b 0x14fa644c26705f9))) (q (q (w 0x15644454c8b8ab2 0x7e45b04c8d8f8e 0x7e429c4c8f9566 0xdcc2424c91986e) (w 0x325607682b29927 0x306a64bc1850561 0x5fc62b4c1b879e 0x3ca64cc2b3056a)) (q (w 0x26e42e54c9b8856 0x2b345ee49b988d6 0x16f456585c2959b 0x327612982a09597) (w 0x327e16982d902c9 0x7d42ad852903b9 0x1f3c34483be9943 0x14c02b88b29947))))) (q (q (q (q (w 0x329e16f85be994b 0x2c0a654c0790f89 0xb540b24cab838e 0x32be12e82b0995b) (w 0x1f5c658c1030e39 0x163c2de4cb3829e 0x32c60888cb0996b 0x23f265bc5b50ba9)) (q (w 0x17a437748fd86ee 0x32ee2f48ad69973 0x1c5a65ec5e90f61 0x37c3a24cbf820a) (w 0x1cd606e87349983 0x1f5a661cb870e75 0x1482662c2090fa6 0x1772290c54106e6))) (q (q (w 0xfac5884b2d965a 0xd943c54b118976 0x2143d44cc786ba 0x332e04283be9993) (w 0x40c53e4ccd8686 0x334613189f6999f 0x7125bbc1cf16ed 0x334e17882f30082)) (q (w 0x57266ac3b10aa9 0x2b1266bc1970506 0x31240064ac58a1a 0xac41598027079a) (w 0x180a1e6c28d0522 0x2140a84cd9810a 0x4f403484b099b7 0x2140a74cdd8282)))) (q (q (q (w 0x338603e85fa99bf 0x1b62594c3d71651 0x9f412b858b0ca6 0xd0c1bb87748b17) (w 0x1d6236cc3bd0776 0x6ac11f422b8456 0x2840d6823e8eeb 0xb044d9423f814a)) (q (w 0xbf4153821c99c7 0x339e0e687ca99cb 0x22fa674c2690af5 0x59c61948bf82c6) (w 0x5e60bc822099d7 0x33b60888077029d 0x303a677c4970ced 0xc544d74cf1859e))) (q (q (w 0x177433a8cf0935f 0x88404487de99e7 0x125c33f4cf5809e 0xe1c29f4cf78936) (w 0x24c6229893099f3 0x2fd2677c49b19dd 0x23a419c4cfb8abe 0x5ce00a817299fb)) (q (w 0xbf267fc0b304b1 0x283419c4d0183a6 0x34160eb821e9a07 0x147a430c08710c1) (w 0x127c38d4d07912e 0x1fde12487f69a13 0x151a685c10d0bdd 0x35443245478c5a)))))) (q (q (q (q (q (w 0x1c6e081871a8c5b 0x11b2686c3c70ddd 0x26e228cc5cd0a32 0x8824dcc82f1096) (w 0x2ef45804d0f80ea 0x164c16d85be9a23 0x345624f86ee9a27 0x19e268bc0e70bdd)) (q (w 0x101c056801306b2 0x131c2e5839d006e 0x4c40a7814d098a 0x20c43fe86e70266) (w 0xbcc331865f0c36 0x17941888103093e 0x2b611c89fc806f 0x1794088848d142d))) (q (q (w 0x101e0fb813c873b 0x29f230dc69b0ded 0x252232fc66b0f1a 0x123c56849fd85d6) (w 0x346e2c785d49a33 0x26ca68ec2530cc1 0x20c46674d1f844a 0x348e07381509a43)) (q (w 0x1fba692c16305bd 0x5241524d27810a 0x4246854d29841a 0x5a4695c5f71a17) (w 0xc34694830f02da 0x1974323894705e2 0x345a0b4c5dd0c0e 0x114c260416d81c6)))) (q (q (q (w 0xc3e16d832a861b 0x266a260c48d0b95 0x34b615f8d178bda 0x82a697c4cf0d99) (w 0x15042844ac99592 0x17525e8c4cb17a2 0x2046704d318946 0x34ce066826e99c3)) (q (w 0x1b2e2fe86cb0a91 0x155c26785951a05 0x34d6042820c9a07 0x5720a9c7d102a5) (w 0x135427d4d378b0e 0x1f4c1044d399722 0x123408889b88fa7 0x33ce2f68cf29a77))) (q (q (w 0x195469d4d3d8616 0xddc4bd46558222 0x7c40fc853a9a77 0xbc405b82789a7f) (w 0x17b43c84d4185ea 0x13c5d78b129a87 0x35160c28b1f0562 0x2ede5db828d12ed)) (q (w 0x2eca6a3c2910ba5 0xdac5464bb3809e 0x2782546c6ad196a 0x1ab465a8d1b06d6) (w 0x144c1b585be9a93 0x2dca6a5ca550b36 0x25826a6c1630b36 0x97c4fb49618366))))) (q (q (q (q (w 0x340e2a58d029a9f 0x16b42d884010b19 0x15264f185488b1b 0x278e37986bf0a45) (w 0x2143eb4d51899a 0x226a6aac7d11aa7 0x5dc5fa489b86ee 0x35662cd8bf49aaf)) (q (w 0x356e105816717e9 0x5440b380d50569 0x357e3148d529abb 0x35862cc85271441) (w 0x182a6b1c0511a7d 0x268412c460b8bea 0x1e24246877084b3 0x35961e387b09343))) (q (q (w 0x13225fccbf90289 0x60c5d94d678f52 0x28760e98a1c9ad3 0x512672c1c719c9) (w 0x18540894d6b83e6 0x7d418046158bea 0x814110872e9adb 0x816112807502ce)) (q (w 0x25a212cc0b704b1 0x20744ab49698882 0x35ac180481d81d6 0x35be2678b449ad7) (w 0x17da2a7c54f0a75 0x20c30a4d718576 0x73c2a74d7380fe 0x35d65a6872e8a9f)))) (q (q (q (w 0xca26bbc3c70e19 0x41447a4b9d973a 0x35ee28684fc9af3 0x32126bec13505fd) (w 0xf1c2644d7f882a 0x103c1b5845c9b03 0xce26c1c5bf0b7a 0x123449c4d858a1e)) (q (w 0x361e119821e9273 0x2141044d89838e 0xa0615f82809b17 0x1cd2456c2bf1159) (w 0x37c66d4d8d8832 0x36463e788311b1f 0x364e11b81770441 0x36560bb895b0441))) (q (q (w 0x106e34f841b08d5 0x30226cbc0770e19 0xf741fc83910102 0x18a4235846d160a) (w 0x1774480884b06b2 0x41424786f30dde 0x1f3c20d891687bb 0xf342e9441b9202)) (q (w 0x30262478d78879b 0x245c34a8463083d 0xbf2231c7cf1202 0x11d417f4905920a) (w 0x14bc0ee4d798bae 0x19a46b6848300ae 0x4742ea82ff0bae 0x27ea334cae50956))))))))) (q (q (q (q (q (q (q (q (w 0x2d82297c0570a5e 0xbfc0b282691ada 0x35b633d875493f7 0x3666389848d0e0d) (w 0x366e391831b0f0d 0x367639181050ed9 0x186a6cfc3c70cf5 0x1df4042814f091e)) (q (w 0x186e3918d9d0eda 0x19fa6d0c48f133d 0xad224ec49d0932 0x44420d4b099612) (w 0x368e60f86ee8837 0x20160b788051691 0x21942ee80d51611 0x369612486609613))) (q (q (w 0x24da6d3c17f17e9 0xae415a4da9837e 0xbb41044dab82ce 0x82c6d5832485db) (w 0x36b608586789b57 0x17242e5839b13a9 0x36be629816493ab 0x36c6425839108d9)) (q (w 0x36ce24586f30dde 0x36d600380090249 0xbfa6dbcd9b0641 0xa340b24db998ae) (w 0x1c004812a9b77 0x36fe08887309b7b 0x2e426ddcdbb0ba9 0x99c6224dc18696)))) (q (q (q (w 0x20ec4c9800c988b 0x21de43b82a49b87 0xbf26e2cc850b7d 0x69427b4dc78a5a) (w 0x2bca6e4c5df0366 0xf141864af38bbe 0x11b41ba846a861b 0x372e01e85fa86eb)) (q (w 0x2b726e6c4ab0bad 0x12343b54add8bda 0x3343f84dcf8f02 0x15e26e8c5770af2) (w 0x16f2699c5771a66 0x25145a24dd38b26 0xf4e1e98678968b 0x175a6eac5710b79))) (q (q (w 0x6fc4b8447388e6 0x375e247871892e3 0x25ea6ecc48f0ded 0x11ba34ec1bf0d3a) (w 0x175a1bec10f06fa 0x7c40b24ddb8966 0x377e081814e9bbb 0x1c2a6f0c4470f59)) (q (w 0x32ca6f1c74b19da 0x2c126f2c747010a 0x2dca6f3c48f0c3e 0x21b43b84de982c6) (w 0x1d443bf87890e4e 0x37ae5828de490db 0x1df26f6c5e50f0d 0x1d4a6f7c74d037e))))) (q (q (q (q (w 0x58c1204df18fae 0x37ac38b4df382c2 0x32e26faccb31bd7 0x1c6c3a24df7878e) (w 0x1d161c3800c8e37 0x4926f1cde30ed5 0x17526fcc2ff1076 0xf544af4dfb9b06)) (q (w 0x37c23143d58bbe 0x8f461244638892 0x554196832b0476 0x143465a8bf492bf) (w 0x30fc1594c2582fe 0x55c63682ff1076 0x337a6fec3290656 0x31246e1471b8e36))) (q (q (w 0xca46368dff8566 0x380e1a187769c03 0x186a702cd910ec1 0x38140b28c770976) (w 0x131263bc2d505a2 0x381e3c686a70f9a 0x1e4c25d80851bea 0x31de7028c771c13)) (q (w 0x381425d8dfd1c11 0x11645924c7798ee 0x166c4ca85d50ba6 0x55c11d823d02ca) (w 0xb5c25d832b0652 0x1d82592ce0518ee 0x17542c08c779bc2 0x378625e84ab0f0a)))) (q (q (q (w 0x382640781551aed 0x121c2eb8daf18ae 0x1e3435384c50992 0x27ec07e8085029e) (w 0xb5416b82d10f26 0x13242438e0893f7 0x55457a4daf898a 0x1d346a9876c95eb)) (q (w 0x382e35886291c13 0x378425d81651b5e 0x378622b87509b5f 0x36ba706cb7f1aa6) (w 0xb5c16a89fb0f26 0x27ee59282b905a2 0x82a592c1350bad 0x357632386291aba))) (q (q (w 0x131c1e384570e21 0x2145844daf898a 0x27ec584c329044a 0xb4c55d49fb8eb2) (w 0x38466bb86ee9c1f 0x27c2709cd770f61 0x5924f8cad503ea 0xf1c6cc8e1595ea)) (q (w 0x385e23084c9098a 0x115c3c44e198f5e 0x257c3d78dae9c37 0xb4470c8e1b091a) (w 0x2146f5495f85ae 0x11845cb89009bd7 0x6ec36485cc9c33 0x1b9c1ac83770802)))))) (q (q (q (q (q (w 0x1bac6d98939126e 0x44418887ab0dde 0x2e5c5be8e1b1bc2 0xb5c4af8e1908c2) (w 0x59457a87068377 0x59457a87048d93 0x36446b286c90976 0x2dfa364c2d10376)) (q (w 0x1c6a375cbe70976 0x1d9a38dcde50976 0x257e5cb84bb1a12 0x131435886290e35) (w 0x127c393471b92be 0x1b246c8871a9a13 0x6ee16b81bb0dd6 0x1324262848d183d))) (q (q (w 0x54238dc7af0d93 0x12346d74d6580ee 0x1c6e38d8e1b0f5e 0x131c70cc48d0f0d) (w 0x12ec3b64e1d9aee 0x2c22710c7611c3f 0x127c39141bb8376 0x357c3584b098f0e)) (q (w 0x2f7438d86ea9abf 0x35dc264471b8882 0x6bc38d8e129c47 0x6ec16a8329047a) (w 0x388420c84bc8377 0x55c1208b9d023a 0xcac0dd8e0103fe 0x123470d471b8652)))) (q (q (q (w 0x5546fe4e019b5e 0x6ec38d84611c3a 0x18a40a6471b8656 0x34243c44dfd8d42) (w 0x38546c8895e9a13 0xb4437584c51c46 0x1b2270ac71b05ae 0x385c45246c99c02)) (q (w 0xb4470a8793098a 0x1c6e3d7871b05ae 0x18a41048a8f0f91 0x1bac26486b10c8e) (w 0x1b246ae86b08f93 0x2b340428d770f92 0x8f40d181af1462 0x58416a8329044a))) (q (q (w 0x2e820ddc1bb0e36 0xcba38dc23d02aa 0x229611e87c982aa 0x68c0d78a311599) (w 0xad2547c2d502c2 0x1bac4804d5d976e 0x38563c984c49c03 0x6ec3ac4e178f5e)) (q (w 0x1a6c5e441bb93f6 0x34a70ec14f13f7 0x50e09e8143082e 0x271a710c23b1aed) (w 0x359a4e3c901090e 0x1172712c0851aee 0x32d43568ae70a1e 0x3cc06188e09c4f))))) (q (q (q (q (w 0x9a463782b31c53 0x163c6c18d1a9c57 0x271e22489c69c5b 0x8ec0fc8dcd02ad) (w 0x1e8a717c32b0652 0x31b44aa47a380ee 0xc45ff8e149c63 0xf043c680a30d4e)) (q (w 0x22c406a8a17029a 0x305c11d805f009a 0x121c09a81570246 0x48e242847b01fa) (w 0xe1c00680ef1301 0xfac0b2832b0246 0x10fc01588b08247 0x1e9c70a4981856a))) (q (q (w 0x11ec07e8487029a 0x38d6277857e9c67 0x13846ea4e3797ae 0x2f74273878a9bab) (w 0xad4279843e9c73 0x38f621684fa9c77 0x319c71c85b3055a 0x38de1f58e371baa)) (q (w 0x121271ace350561 0x103c25c4e339c66 0x38e62208e2502aa 0x1e2c1a384ed19f9) (w 0xe0c02a89091c72 0x38d4589832b1c66 0x272471d80d51c6e 0x17842ae876107d6)))) (q (q (q (w 0x33f618f81bb03fe 0x253a71ccae712fd 0x11ea71fc3350822 0x15ec29887e3082a) (w 0x14c423d4e4196ca 0xd2422f8a3315ce 0x10fc21c88b1182e 0x259c72082a91622)) (q (w 0x117a298c3eb0bc2 0x10e41a384ed15ce 0x1f8a720c2a9087e 0x10544844e3f9c7e) (w 0x1d82721c7e3066e 0x255412f826b0246 0x6ec6c88cfd12ce 0x14c2091c1ff063e))) (q (q (w 0x1b3c22f453185ae 0x10e4006834700aa 0xaa44e48b11087e 0x15dc2bd84d104d6) (w 0x1d841f585311c86 0xc7c0dd812305ae 0x25a43c541239b22 0x2ffc0a683510f1a)) (q (w 0x11ec71980fd090e 0x3bc07687451166 0xfac4b3898101aa 0x3852367c2d50a63) (w 0x15423f84871992 0x35471b8e331626 0x15744e48e3b1c6a 0xfac16a81ff0bc2))))))) (q (q (q (q (q (q (w 0x381418f81bb0d9e 0x8f40ab41238246 0x25a619583290d9f 0x33f62de845b0a25) (w 0x3792702c2d7132a 0x1ac43148deb0f2a 0x5545cb84c51c8b 0x3545ee84411c4a)) (q (w 0x2f8c5ff89810a26 0xb5c4aa832b1c0a 0xc7c0dd896703fe 0x14f40fc83289c0b) (w 0x391e006816503a2 0x392619481f70289 0x55a725c23b0651 0x392c2588e4d9c92))) (q (q (w 0x117c19981650656 0x3bc15a802b087a 0x391470a4e4f9b7a 0x5947248e45972e) (w 0xe145e980d50962 0x63c0068e47056a 0x97c2ba80d31c9e 0x38144b381ff12aa)) (q (w 0xf9c1f7831f0376 0x7f419381469c8f 0x3f450b4e5180c6 0x121c1938e21027a) (w 0x39140318e5103fa 0x7fc467800d01aa 0x35dc70584c89ca3 0x37d45448de49c17)))) (q (q (q (w 0x1ac435386290d32 0x2a265cb8e451c2a 0x1104705815519b9 0x3bc15b802b087a) (w 0x14cc2928e511b7a 0xc7c0dd8b65195a 0x2dfa66ec2d101a6 0x1e3435384c90d92)) (q (w 0x5540428d77029e 0x37d60a2814701fa 0x37d425883ad12d9 0x14f24b6c06303a2) (w 0x7cc03681fb0712 0x1a9c22f84029ca3 0x385419980851aee 0x4f424384b102aa))) (q (q (w 0x25b40958e511bea 0x33742ba82a902ca 0x391c16880d31512 0x259c1e783ef07ce) (w 0x36443b085e11c0a 0x4f6091831f0376 0x378470d839d16fd 0x39140aa8d771c4a)) (q (w 0x26041cec0d50656 0x1a32201c31f0376 0x3792346c0851aee 0x1ac43148deb1abe) (w 0x28c0338b971c2a 0xcdc1e4868d0476 0xd2400f844108be 0x22bc21f84390676))))) (q (q (q (q (w 0x15ec0b282a91162 0x4f420182d11c7e 0x48c3b089671c0a 0x7e18f81bb1b22) (w 0x2f5c60584e917b9 0xad209ec2d70566 0x26542de842709d2 0x17842ae813d17c6)) (q (w 0x139c21b413d85ae 0x16cc71e440397ba 0xab46ea85770806 0x4f42ae8e3b1c6a) (w 0x360209ec5e105ae 0x36bc3648d9916fe 0x1a9c499886c89cf 0x2e5c310878d1016))) (q (q (w 0x379408889248d1b 0x2e5c3468e0d1bd6 0x3074638832a8d1b 0xac42778c1302c6) (w 0x4d41d180588d93 0x37d404781f10962 0xcac03181550652 0x34c727800d02ca)) (q (w 0xf9c1f786c904be 0x1d8409e83cf0d1a 0x48c00f81ff1b22 0x1b2618f81bb0bc2) (w 0x389403a823b11e1 0xc43148e0d02a2 0x12c470a83330d62 0x340318df5090e)))) (q (q (q (w 0x13bc15b80d501de 0xb440698b65195a 0x23c66f8877290db 0x13ea203c327080d) (w 0x12c419985151322 0x1a146bb80851bea 0x13ea4b6c4e70d4e 0xce435789919662)) (q (w 0x62357c06d00c6 0xccc4b6823b02aa 0x1abc6fa84b10752 0x15d415382a902ca) (w 0x1b2416880d310da 0x1a341f383ef0bc2 0x36443b0813d079e 0x7c0ff831f0376))) (q (q (w 0x7c2f0855d0246 0x1a360ff831f0376 0x7c09e839d1c75 0x7fc0918d910ec2) (w 0xc7c0dd85e10d1a 0x168c2088436873b 0x39045b2857b09da 0x4f42f0839d05a2)) (q (w 0x48c6c88761003e 0x1a340ff831f0376 0xcd4573894e873b 0x1a341ce84d112fe) (w 0x1d840ff801f027a 0xc7c0dd8d910246 0x2143d484e6803f 0x110438d8e24827b)))))) (q (q (q (q (q (w 0x39121cecac512d2 0x3541ce813d114a 0xe7616a817f056a 0x4f64b488a50279) (w 0x20cc346c4411c49 0x35416a815f12ba 0x2f8c60589948d5f 0xd4434684368d93)) (q (w 0x3bc35786c917fe 0xb5418f81bb01aa 0x1abe5f185bc8d1b 0xacc15a89810352) (w 0x6ec4b4871b0d1a 0xe761ce82d5063e 0x1a3611e87c912d1 0xe7416a80d50279))) (q (q (w 0xe760d18328827b 0x7c16a813d056a 0x7e0918d910ec2 0x48e3a981110ee5) (w 0x51209ec4d116c9 0x2a0c19446c980c6 0x1c6e53a8c2712ce 0x30c00680ef0ec1)) (q (w 0x312c0b28ce705fe 0x13423d4c2690e36 0x12dc16b8c4f09de 0x17843d482690566) (w 0xfac60547a98e36 0x13445ee88fb1c56 0x5fc0d48c510566 0x312c3d482d512ba)))) (q (q (q (w 0x7fc00f82690e36 0x7e6c8831f0376 0x1c6e0b182411839 0x1ea645c838311ed) (w 0x20823e4c0d51699 0x59c51c8225010a 0x2b22410c2d7056a 0x1d8a419c6b10c8e)) (q (w 0x1d9c3b28be70bc6 0x1e2401b87268ec7 0x392c0b2486d8ea2 0x1e1c2f18782914b) (w 0x25a6042820a91ef 0x19143fe8b090989 0xca40aa822512d2 0x7fc168871b0656))) (q (q (w 0x131447b8d088e37 0xadc0668b0e92d3 0x1e4c709496d947a 0x2a263e488211507) (w 0x1c6c22b8a9d10d9 0xad41248167114a 0x1c6e3e488210566 0x28f415b80c912d9)) (q (w 0x25a422b8d0890db 0x59457a87af1c2a 0x208438d82b905a2 0x1c6e544801f0f92) (w 0x125c2f783c50c61 0x53a410c3990f0e 0x20c4323820d0082 0x25b603e87cf0bba))))) (q (q (q (q (w 0x1d4c3a782b90bc5 0x53c0b3810d056a 0x20c4410807d12da 0x1ec448080d701b6) (w 0x178e3c28b4d0f9e 0x178a3a7c1611b4d 0x2fd43a789770f92 0x1c6c16a801f02c2)) (q (w 0x221c48784388bc7 0x1c4403b886501aa 0x5f40d48c0117ba 0x1d3c0b081ff17ea) (w 0xb54346844105aa 0x6ec38d85e308ae 0x312a2f1c01f063e 0x31b451c471b84b6))) (q (q (w 0x1c6c2748acc910f 0x25b64b382d70bc2 0x354712888717ae 0x2a2618f81bb03fe) (w 0x2a2416b896d0569 0x25b618f81bb03fe 0x592544cc6d0651 0x1322564ca89106e)) (q (w 0x20ce0428d771066 0x2b9e15a81671512 0x2f3c27d4b658566 0x734006834b1426) (w 0xbfc1808267054e 0x1ac4314814f01fa 0x6ec0428d770992 0xae43b184d5063e)))) (q (q (q (w 0x2bd43d789688ec7 0xae416881650ec6 0x6ec4b387c916ca 0x7c2f1896d063e) (w 0x23dc3c247639b22 0x221e4438bd68f5f 0x23de16b8d5d12a9 0x25a60ff8ae712a9)) (q (w 0x23dc4b482b90f5d 0x7fc3b185e3003e 0xdac52347638f92 0x96c5668513066a) (w 0x208247bc2d712aa 0x1ec448080d701b6 0x99c0068035169a 0x1f2415a82b302fa))) (q (q (w 0x1d8e2f1876305aa 0xef41c880430cf1 0x53c21e833b077e 0x21406a80d701b6) (w 0x11542288441169a 0x1f3c418868917ce 0x103420187609043 0x7fc2f0871b0b42)) (q (w 0x6ec4b382d70b7e 0x7c3c28441063e 0x36443b184570bc6 0x100c47b88208807) (w 0x7c18f81bb03fe 0xca200fc7630bc6 0x7c41082d5151e 0xc7c0dd85e30ec6)))))))) (q (q (q (q (q (q (q (w 0x100e4498274803f 0xad42bb8e371815 0x1ab427484e11c5a 0x2c4a2d0c58f196a) (w 0x38d4719847f00aa 0x1f3407780d507d6 0x1e3435384c5090e 0x1d847128a9d19b6)) (q (w 0x6ec2f085a101aa 0xccc59b45e3863e 0x38ec4f98be308be 0x13cc2778761087a) (w 0x16842f182b3056a 0xc7c0dd89670bc2 0x22ec66380a28b43 0x17c02a8051167a))) (q (q (w 0x1ea421b857b0476 0x13b447981651c66 0x3542f08b1907d6 0x2bd47038cda8bc7) (w 0x178c06a8e2502ca 0x35415487611c4a 0xb5c168831f0376 0x117a2f1c5a105aa)) (q (w 0x10fc1af84ed13e6 0x3f43e044ed8872 0x21426486c90d62 0x186a364cd7702ae) (w 0x186e40786c915ea 0x1a143b68b871bc5 0x1a9c6bb80850c52 0x12cc2628af50d62)))) (q (q (q (w 0xccc0b2861b090e 0x62400687e708be 0xfac16a8967056e 0xfbc16883e701a6) (w 0x6ec2f082d709da 0xd1c4c8461b863e 0x17542e983ad0672 0x186c153857517c6)) (q (w 0x178c3b084ed07ce 0x17846c885a105ae 0x13b600f831f0376 0x1f342f085310ab9) (w 0x336c3c686a7098a 0x7fc3b08e25153a 0x14c606a831f0376 0x15da2d0cac716e5))) (q (q (w 0x178e2c786ad1816 0x29ba30dc5250bad 0x2694213843306e2 0x121c1e0861b0afe) (w 0x3ec26284c9005e 0x188c3c6860f0d4e 0x7fc2ae876119b6 0xb54154851101aa)) (q (w 0x364429882b905ae 0x7c18f81bb0bc2 0xe740b2402f89da 0x1d844c08be31522) (w 0x17846c881ff0aba 0x13b400f831f0376 0xbc159825f056a 0x10e4501843e8a23))))) (q (q (q (q (w 0xd7c2518a488a63 0xfac21c843f02ca 0x153457a8dda8c37 0x2c3422f833302ca) (w 0x233c003802b1c16 0x17842ae861b056e 0x186e0ff831f0376 0x186c0b28be31521)) (q (w 0xb54168802f07ce 0x6ec2f081ff0aba 0xb5c3b0801f063e 0x186e6c884ed0a22) (w 0x5941af854d11b1 0x1d8430d8439087e 0x17846c881ff0aba 0x13b400f831f0376))) (q (q (w 0xb5416b82d1005e 0xe744aa402f8a22 0x1ab43c9439d8562 0xb5c3c944ed8882) (w 0x7c01784ed0a23 0x16fc2748d58805f 0x2a7470344ed97ba 0x1aba30dce2519b6)) (q (w 0x1d842f08e3b09d2 0xacc6c8831f0376 0x176a357c7c9056a 0xfdc0b185530816) (w 0x3345f1827512fa 0x1b260b18bf68bb7 0x22940648e4d0655 0x103c364827502ca)))) (q (q (q (w 0x14c419b84110826 0xacc3a789670872 0x9d42d08c1c8d93 0x1abc36480cd17c6) (w 0x1d843e4802f0566 0xc7c0dd801f12ce 0x6ec2f046af9b22 0x24d42ea46c9863e)) (q (w 0x1ea61f2859f0ec7 0x1ea421f84f310d9 0x1d8a3d4c31f0376 0x176c15b87e71122) (w 0x22445cc45db92ce 0x1ea42ed84390a62 0x1abc16882d70d92 0x7c0178d910ec2))) (q (q (w 0x176e3e4831f0376 0x1e4c22084ed0bc1 0xc7c0dd85db0a22 0x28a276c02f003e) (w 0x1d14240804d008e 0x25540d381a3001a 0x121c1e084030562 0x1e3435384c50992)) (q (w 0x3b4712861b19b6 0x6ec0ff80d501de 0x24d420141a7863e 0x69c1598981121e) (w 0x29ec0ff831f0376 0x69e18f81bb03fe 0xb540b28b5f14f5 0x1d840d382d105ae)))))) (q (q (q (q (q (w 0x69e0ff831f0376 0x63c4aa800904e9 0x16fc2cd8bf50352 0x11043c982d717ba) (w 0x7c6c881ff034e 0x1d1a017c4ed005e 0x30f42cf41a79706 0x18a466f42759122)) (q (w 0x121c26286b10807 0x6ec2f08ca10bae 0xbfc02980fd063e 0x32276c7cb04d2) (w 0x59448782d518de 0x29d42998d4f11f6 0x9a417f80530aba 0x291400645118f96))) (q (q (w 0x14242208be7154a 0x7fc2888ca109da 0x14c18f81bb0bc2 0xbc3e5826905fe) (w 0x8f456444ed803e 0x259c38d80d51c4a 0x167e0ff831f0376 0x38ec717826707ed)) (q (w 0x1d842cf8c990566 0xb5c51c85a10b32 0xc7c0dd85e112ce 0x9d463a85d48b3f) (w 0xc041548c730ec2 0xca42a881f505fa 0x167c6478ab316c2 0xc7c0dd89670e36)))) (q (q (q (w 0x2c94180427583fe 0x315c0ab81f103f2 0x2f742748bd7110e 0x167e51c8a9f158a) (w 0xc041548c730871 0x2f9c19481f505fa 0x167c6478ab316c2 0x178438d82750882)) (q (w 0xc7c0dd81ff12ce 0x31b40b3883284eb 0x2b222cfc2b3056a 0x3bc11e8c6d11ae) (w 0x167c06a87611c4a 0x176e0ff82d71472 0x354712823d1c61 0x309c0ff83290b3e))) (q (q (w 0x7fc2f0855d181a 0x9d42ed831f0376 0x292409a8a288b3f 0x25546368c5702ae) (w 0x28e454f8bdd035e 0x68c62b45db85ae 0x186e19482b3056a 0x176c60687c9184e)) (q (w 0x167c22085e10aba 0xc7c0dd81ff04ea 0x13b400f802f1b22 0xa421688de803f) (w 0x9060fc8240805f 0x1c5c13ac1050e8d 0x13b64bb8bf4885b 0x2fd22cfc02b031d))))) (q (q (q (q (w 0x2d022edc9551852 0x1abe3c1877d0b06 0x1b2648e87950e39 0x1e0c39183dd0ed9) (w 0x1d163f4820887bb 0x1d123b1c1d90019 0x11243b047a9810a 0x1c7444d87208f83)) (q (w 0x203e65d87508fcf 0x27c05283690061 0x6d60da836e814b 0x31a21b4c1fb19a9) (w 0x155c56a436f8976 0x20ce08c8b949043 0x1fe2436c55713e1 0x177c6ca47f98ab6))) (q (q (w 0x22462ef8d68910f 0x31221eac50d07a9 0x179443f489b818a 0x22962ad8d4490ff) (w 0xc3245dc5df1765 0xd741b1430d8bd2 0x235e16c8c2486c7 0x24e23d2c5e90f49)) (q (w 0x31fc18048d98bca 0x23de2f4893091bf 0x235a260c5e50981 0xb4462e48d782c2) (w 0x24c62f58ce2921f 0x59232ac5e50ca9 0x1abc3bb493590d2 0xcdc51749398f0a)))) (q (q (q (w 0x25a643883f50816 0x30724b6c1f502c9 0x149426849779be6 0x26460f881dc92fb) (w 0x31d24d2c2d10655 0x32b430d49f196ba 0xacc5f089809407 0xc040fa8ab29303)) (q (w 0x9ac5e04a1396c2 0x28be2bf847f08f6 0x2c12523c0df1239 0x1b6c3b94a6f80ee) (w 0x2141de46db8ea6 0x2a3e0ff855c94f7 0x26943e58ddd0659 0x5dc2ac883c958b))) (q (q (w 0x2b1e133800c907b 0x474006808902ad 0x32ac62383010242 0x156c6194ac9838e) (w 0x75449a4acd830a 0x1d845a788f8926b 0x2b9e5f2872e95ab 0x1cba586c5590a71)) (q (w 0x2e043974b37803e 0x1d24523871e967b 0x271c3b64b5f8ebe 0x2f9c3c38761130a) (w 0x83c53682fa938f 0x96c15982b101aa 0xbee1948bf31872 0x2cda5b2c0d514d9))))))) (q (q (q (q (q (q (w 0x115c3d742fb85f6 0x274217dc2fb0572 0xbec3c249d18676 0x85c4348c1285f7) (w 0x313c2f082691462 0x2cdc5f284d105f6 0x1bcc368893885f7 0x1c325cac2491707)) (q (w 0xacc06a8b99931a 0xca459b8239172a 0x2ece06a891c972b 0x2e5415c87930f5d) (w 0x1db406a8794972b 0x2d5412f8b1b0566 0x18a459b874d09a2 0xbec4e383290bba))) (q (q (w 0xfac7214b1b972a 0x146449b4bcf98ce 0x2f3c3b68495020e 0x1b9c3be87870622) (w 0x41e379884b0f56 0x41c3918af51505 0xb4416a874d02ca 0xbec26889c71636)) (q (w 0x7c5734107972a 0x14664c7870c85f7 0x253a4e3c1cb043d 0x5846ab4a8387ce) (w 0x41e17d810695cf 0x1d3a17dc0fd131d 0xfac23d4b1b85aa 0x26e624a89b8972b)))) (q (q (q (w 0x41c5e7cb81166d 0x1c5c5378700820f 0xc0ba4a6f8e8e 0x654315864d0c72) (w 0xbd410681e904f6 0x20440df87db12e2 0x44431086251016 0x18ae16a8ae68007)) (q (w 0x846647821110d1 0xc9c4878b65055d 0x8c462b8c8f05fe 0x19360838b37046a) (w 0x1a143b286d90ee1 0x13242c086a70f4a 0x55c09a8d770baa 0x2f9c00680891592))) (q (q (w 0x13403a8cab0572 0x594509896d188e 0xca460e82d516c2 0x193659b81070c9a) (w 0x303449a82351079 0xaa463988ae8db3 0x284c4b682fd188e 0xca460e82d516c2)) (q (w 0x84636c85e10422 0x193419689a5191d 0x41c59b86d90422 0x71c4ae81648423) (w 0x1f2c26889f7042e 0x8445f285e104d2 0x251a083c107166e 0x27144aa4211837e))))) (q (q (q (q (w 0x1b6612489708c9b 0x2b523edcbbd0439 0x1f3c6bb883102aa 0x243e0838be70f62) (w 0x24d64128bdf02c9 0x243e48789a5166e 0x1eb443e85870df5 0x7845f982b90f72)) (q (w 0x307411c8e1292ab 0x1b741cc895502ca 0x1e0c3d589010f62 0x41c31587850eee) (w 0xfac5174955966e 0x121c6bb81550f9a 0x41c4aa89010f62 0x2cdc4878be509a2))) (q (q (w 0x243e4d28934820f 0x2632083cb37020e 0x22f426f493581aa 0x10f41e7833b0ada) (w 0x1e4c08348bd8872 0x2140018d52820f 0x323c16a8ac48007 0x25564d2832d0656)) (q (w 0x3252083cbcf020d 0x20c4676495d84ce 0x3cc0618c04938b 0xac410782fc93ef) (w 0x133445e4a1398ae 0x2b161358c94945f 0x2812564c0871a09 0x28161f78aa504d6)))) (q (q (q (w 0x2b563d782cf0eb1 0x24525b2cbe7020e 0x313c6098a31042e 0x2ef6134887916f6) (w 0x24bc2688a6b1825 0x233425b492f84d2 0x2ef471488cd84d2 0x33c2535cb650bc2)) (q (w 0x1e1c3a68b658616 0x2f3e3d5866b0eb2 0x2b52535c10714d6 0x23d256ac1070f26) (w 0x3f40908119172e 0x35422b800d125e 0x9a45de8a05119e 0x23d65358ad50bc2))) (q (q (w 0x23d647a8107179d 0x1aa624686a90981 0x24be15b80cd1479 0x36e2502c1d30f95) (w 0xbfa535c301039a 0x119444f4ad5958e 0x2f0c48b87830d7e 0x1df40dc82690de6)) (q (w 0x1c8c50f830105fe 0x19fa232c76d1812 0x17f424584890a06 0x35c06d8bc30f72) (w 0xb3c01a876d08ca 0x12042438bc288cb 0x1e4c232830100ae 0x2b543bb81070eb2)))))) (q (q (q (q (q (w 0x3543c98c0888cb 0x1c8c3b683dd119a 0x140e39781190242 0x47c08a88cd07b9) (w 0x1194281800d0186 0x10e43b043dd8e5e 0x1cba232c441088e 0x140e3e788311c12)) (q (w 0x21410684d9077d 0xe1c3be8def0a46 0x80c49b44d986e6 0x1c8c0a7830915ba) (w 0x12042558b4f0407 0x191c35f850309b2 0x177437988310d12 0x41c3ac872f0f9e))) (q (q (w 0x1ddc1ee88f50e9a 0x140c08d820289b3 0x1d6439787cf1062 0x41c26c80fd0e9a) (w 0x20c4704420387ba 0x1d82281c7cf09b3 0x11fc1b983ed199a 0x1a2448084870902)) (q (w 0x3428187930f9e 0x140c07e89268a07 0x1ddc1ee872f0406 0x15640eb8cf88407) (w 0x140e1f3857a87bb 0x1eb244fc26705fd 0x375c3aa4bbd859e 0x2f76255847e979f)))) (q (q (q (w 0x2ef25efcbe71201 0xe645f0c4a1080a 0x23dc3ac8901197a 0x1e5422b87ab0d4e) (w 0x171408380d5123a 0x2fde3a687cf1062 0x20243dc83070df5 0x1eac33582cf19e2)) (q (w 0x30364808c058912 0x71437d851b09b5 0x198417b8307060a 0x10f423780b30676) (w 0x19fc1e7863b0bfa 0x114c5f384650cee 0x4c6068441089e 0x4443eb8db3038b))) (q (q (w 0xd40ff876d1276 0x181c3e7869f1062 0x1d3437a86b30bba 0x1196083875915a6) (w 0x18c400980b30bdd 0x247424c814f0cc2 0x20c43918b4f0612 0x2f8224cc74d0f9e)) (q (w 0xe6447b8499025a 0x1a9c01a8901197a 0x1df224cc4610f56 0x1e0c45e84cd07ba) (w 0x11045f38b1109a6 0x2b4c5fb84650932 0x1bcc37a86d10d66 0x1ddc08387590b8a))))) (q (q (q (q (w 0xe64602876c88cb 0x1d8224cc901197a 0x11fc1e783ed144a 0x1a5448084870932) (w 0x41c3ac87930f9e 0x119456a874d001a 0x119647a82030eee 0x1acc06a8441145d)) (q (w 0x245c480877d0da2 0x2f7c64586f30dea 0x28143e684d30f06 0x1ddc10181190242) (w 0x1194029805501fa 0x3540e287d68933 0x20c434f86070d66 0x177437a89171b66))) (q (q (w 0x41c3ac81ff0f9e 0x3f43b6874d006a 0x2cc0f1887a838b 0x198449b82c9059a) (w 0x1c8c1848add1a2e 0x53c00981c50236 0x1d343e789171062 0x1d6410180350932)) (q (w 0x119407e8777020e 0x110421c8be6838b 0x47c3e689008407 0x36cc6064499822a) (w 0x12643a680fd0eda 0x3406180cb0406 0x1d643bb8465038a 0x4c6e5451b820e)))) (q (q (q (w 0x78c0a788bd82ba 0x24dc41882c9059a 0x1f3c48b8add1a2e 0x146c08b87230612) (w 0x32c10184990e9a 0x71400680ab0186 0x119407e81070eb2 0x80e1358a76838b)) (q (w 0x2b220e2c1c50f09 0x102461544658ab2 0x261224cc3f7066a 0x1264458451b88ae) (w 0x16a457183248933 0x1bbc1c889d50cee 0x19ac2468adb120e 0x114c22787ab0dce))) (q (q (w 0x28165698ad491eb 0x1f2a517c1030941 0x32c2bf4a7780a6 0x133461d4ac98192) (w 0x2b7647384b095ab 0x19521e9c3db07a5 0x2c421edc80b0616 0x1eec1794bdf81da)) (q (w 0x1eee33986630642 0x88411181ab16c5 0x2fde015843c97c3 0x140a602c11d0289) (w 0x208c0b245038b2a 0xfbc2bf482396aa 0xad2612c26b181b 0xe0c23d4c27917e)))))))))) (q (q (q (q (q (q (w 0xcdc1d28a209853 0x2c5e0768b169443 0x1d3a484cc291211 0x7dc039474f92c2) (w 0x23b446285789853 0x10542be48c58b7e 0x304069457d8816 0x30ae5c6832a8183)) (q (w 0x1dca399c8ad0e65 0x1cba456c7811792 0x1e43834c39810a 0x11aa61ec93b10ca) (w 0x1e5434d8c4b8222 0x146e28d875a8d37 0x1dfc627cd771971 0x317606e893a98a3))) (q (q (w 0x2212633cd3b0ed9 0xcd4258465f8cbe 0x37dc3ad4c698666 0x5bc40f475b8e06) (w 0x224135800c903f 0x133c1d68adc98e3 0x187c4c74add93de 0xed44bd4c73878e)) (q (w 0x212c63fc7d718eb 0x1774379867b0c52 0x240264cc5e5090e 0x9dc2d14ca196fe) (w 0x331e1f7826e9973 0xb0e161816b0545 0x1952666c0c50d89 0x335631086559016)))) (q (q (q (w 0x33762dd84e30aed 0x132c30386d90af1 0xddc5e4869d0d42 0xb6c663469d8222) (w 0x26542df85770af2 0xb744648ba08db3 0x2e8666e84369193 0x1db2663c5590e5d)) (q (w 0x240264cc7871932 0x319c3be4cdf91ba 0x11042438cde98cf 0x1ff4499877e99c7) (w 0x2f0a499c7cf0de2 0x385a5bfc75516fe 0x20540a64bc3890e 0xeb44f984b299cf))) (q (q (w 0x2a624f7c9ef099e 0xb242fb4a998666 0x28de0778a3699db 0x1a7c06a8a691895) (w 0x31fa534c7cf1276 0x1f3c37788310d3e 0x121c5bf848710aa 0x31fe2058b2696ff)) (q (w 0x32645bf858f1742 0x13444f98b269743 0x2dfc2c78ba119e3 0xfbc3624ba19932) (w 0x2cc42688bef0af2 0xba45d089e10a16 0x2dfc2c785bb0d5a 0x163c59346c59932))))) (q (q (q (q (w 0x17b43ac4ba18816 0x1db406a869a8bdb 0xf3c5d089e11662 0x121c362896717de) (w 0x32645bf858f0b76 0x10c466687fa8d8b 0x33e666e843a9743 0x1ab45d0858f18fe)) (q (w 0x31fe2c78cf105d2 0x1cbc3b6869d0ef9 0x5943f985a1043a 0x15e46e882a70512) (w 0x31fc4f0850b09a2 0x1ab447682e9090e 0x32645bf858f0b76 0x231a34ec6c50bbe))) (q (q (w 0x1b162c78a9913de 0xd842f68a690ed9 0x16ec34e86c513c2 0x32642438b7f0b1e) (w 0x1b164338bc28d3b 0x41a534c8671699 0x1a7c6254b7f90ce 0x31fe4338e149897)) (q (w 0x10ea678c8671c2d 0xce420584371742 0x13441d6850b09c6 0xb6c0b28a910a12) (w 0x1ab42dd88ed0db2 0xba434e86c50b1e 0x1f543ac44e39932 0x1b6614083248d3b)))) (q (q (q (w 0x110424388671201 0x103c5934ba189c6 0x138c5d08c990b1e 0x2e8422d8c9913c2) (w 0x3746ba44e389c6 0x1e242f5875c9743 0x2fdc466484d909a 0x3743014bf7896e)) (q (w 0x1ca437b87809933 0x34160828a7c8def 0x29ba684cdfd08d5 0x1d1c3a98717145a) (w 0xddc4ef872094df 0x21440f49df88ce 0x34ee1318b62903f 0x351609a8d7d0602))) (q (q (w 0x2ae26a7c377130d 0x42c5e44d57943a 0x114c34f83c30662 0x2be437786f1089e) (w 0x367c3858711130a 0xbfa3adc4190eb6 0x2eac69dc3011a76 0x61c5744d599aae)) (q (w 0x23743ad8da295d3 0x53c4fd870a8eb7 0x121c40749fb98e6 0xf3c4b94d5d89c6) (w 0x25ce1bb86f1077e 0x23d46afc44f0661 0x53c08589730efe 0xf0c401883101aa)))))) (q (q (w 0x1f3c5a6844106b2 0x106448086ef07b2 0x12da47ac0850abe 0x326b4c18901de) (w 0x23840298d81822a 0x36566b48d918f96 0x5924b7cc0b12dd 0x1c2a6cfc90504c6)) (w 0x11041e380d512e6 0x200c48086ef169a 0x4b9c08507b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,34458333921665899053891631),(2,220453289410566),(12,62871522110316105037914252),(15,106115154051119),(23,14564253847),(27,68723436568605),(39,1071953480082833547),(71,11678122127),(72,14362787991),(78,8117508750867732578449),(82,53198934889708114599313542),(86,106114617417873),(96,116562393989269),(99,116009685147786),(103,8458220421365819853772541380501530),(122,134156727574675),(123,139103993290957),(127,224852074258438),(128,224851671531530),(131,1117014766332076160),(145,1135026965348057115),(147,119859250954395),(148,2629943),(158,76171477315285565692125362),(161,6641548528797816602764),(165,3800425643781877055505),(169,70370489188366),(174,222104838832168),(180,38690238179429178918953002),(182,213858702778378),(185,10847144907794660253719),(188,8781442908838773768327),(200,55012618834602977764950150),(204,108816532174561988473061446),(211,981886983817895994),(218,15637487750),(221,1004403330808021039),(225,17531121683048928624328710),(226,9150621010532305518720),(242,18438037404183536125165574),(245,47189460052425859839010432891090083866),(257,1094498968963309715),(258,130845172359183),(264,4722848400468722704410),(277,105562780344367),(287,515041091202301341315915432076),(288,1067450430144184464),(289,105564995960976),(290,136903694680169),(291,864790646137094288),(296,17833685210871661313736710),(300,34456525915544701768908806),(314,981886977240703003),(316,34456489031063754745643026),(320,136351656190009),(353,11437526317883373985814),(368,136352328261814),(370,136351858475181),(374,91276150149420264703877134),(381,19194404881),(385,842270998262898835),(390,193522167414857),(391,136902151151776),(408,34457559077345613054541842),(433,497712046973484638866670493838),(436,16913375373),(439,1094495120471548039),(442,104576326562183575138156550),(444,1099011915513651410),(446,1558304301049856011),(462,8486371569801828384942),(485,1712272),(486,1139540460647669941),(488,27506272503542194532073478),(489,34759827421229969580310534),(490,9187519004481060266153),(492,3473536),(493,15385679000908801253435),(494,1058470171944280203),(513,29058523162),(515,58337496888945382551404692),(525,576511335945920571),(534,981886983817609243),(561,8590680151),(562,1058442681200550027),(564,38689020838450347584864282),(569,1139540463063883979),(588,599232500440088165882096926854),(590,224306613780509),(592,37480131907821365445066780),(593,139103053766856),(602,138553297944732),(603,1094477526070509718),(608,1711436585662898236),(620,235859875414063),(622,13208386729564038815782),(625,1094496220117393467),(627,12987642871351694459008),(630,623997044361362731071933178036),(641,1139544310817661106),(642,13208413748962376736809),(644,139104933011692),(648,626471110940523609084204081326),(652,19194314778),(653,1116998269093503040),(656,1630433370859986986),(663,15906463915),(664,9150584977888942637206),(675,4021867631414115401768),(676,4575283464424284061736),(679,8781708637711678005421),(689,940873120095320660024565923891),(702,1094498969097773234),(705,138554706436213),(709,36272091640008663909163026),(710,7627107077052457967525339045756980),(718,1117027414004564148),(719,1035937327380496551),(720,139104597393585),(749,599232499111769452597506064552),(750,3539072),(753,76473745663672971553079447),(758,1572993),(759,213856219643910),(760,71939720181062681064751242),(761,216055242899462),(762,218254266155014),(763,213308745809960),(764,34456525915544702910005266),(765,222652312666118),(766,224851335921670),(767,224853617901608),(768,3449143),(769,216198623187353614),(770,235853834846288),(771,3547451),(772,3121439),(773,147885521977350),(774,3514641),(775,3449113),(776,3514649),(777,3547417),(778,27202970889757340920266758),(779,3318043),(780,3416349),(781,7121285486749557293206),(782,3547421),(783,157788509274192),(787,8590147598),(788,3547423),(789,8929093428670369226921),(790,10134487054),(791,3186983),(792,213310893555784),(793,3219821),(794,1004405532986228875),(795,15973703895),(798,38688024574640084908064782),(800,31131869222130632009891854),(801,48384350666766),(803,3547439),(805,1918682085339255078928),(806,8486331036855090684078),(809,3350835),(810,15385679000908801212475),(812,43985162911758),(814,3547447),(815,576496490458308634),(816,576493741612089370),(818,206716307144759),(820,9335169514413695025309),(823,3088705),(824,38688024574640084908032014),(826,3547457),(827,222656742391880),(828,3099395317538511470598),(829,8389353552),(830,116560246251666),(831,224306009833544),(834,3383631),(835,43985431379982),(836,3514703),(838,106115221495953),(841,38689869393186286190911510),(842,3514711),(844,3383643),(845,414381199000559638),(846,105563585749051),(847,3514715),(849,100957481266341228285886534),(850,4722776358269995270214),(852,4722929496600848564284),(854,1139547611231617208),(855,111834936563366109079461938),(857,3449191),(858,3481959),(862,3383659),(863,3416427),(864,3948044635120968810538),(866,2031837),(867,224851335962634),(868,1288149350664855574),(869,37480722140559335242153990),(870,9335174031210683580598),(871,869292046204280988),(872,3416435),(873,3449203),(876,11807033199945849511984),(877,10552672637127211581527),(879,4722911482202406191160),(880,70372502724658),(881,1558304301049856059),(882,11806492703664504242205),(884,71939757254709658328088714),(885,136354407858265),(887,8590688336),(888,576519582350270546),(889,3408000),(890,3440768),(891,104581381609606656260014171),(892,576509136654090262),(893,36573880323514957748928556),(909,1053945129424298158),(921,1116998272918487097),(922,14362787863),(930,216198623455821838),(935,73148793777319922036564137),(941,5111781309109799907628860060696667),(945,1058448728246075526),(954,864792845160399020),(965,1094495120471548102),(966,3383583),(967,2629919),(968,70373106745392),(969,2031705),(970,157236270161942),(971,783720353071489158),(972,4722659247634971279374),(973,12550815771),(974,3449209),(975,1094503917571219657),(976,3383599),(977,4243161012903638065169),(978,544999332492476472),(979,2892063),(980,26391433527322),(981,3383424),(982,576527280542253112),(983,1135043461780275256),(984,8590655568),(985,4722884455657577693222),(986,824256599686439062),(987,100617260703894),(988,576527279736946744),(989,1059731987519132603201716969498),(990,9150657044280013029574),(991,71334740879529738610278540),(992,1753177),(993,238050374803470),(994,70374851567630),(995,1058448728514674830),(996,10134487087),(997,133603213631658),(998,14631010397),(999,3506304),(1000,2351232),(1001,1292559484488859662),(1002,85766269542459),(1003,157236270161934),(1004,92919940562998),(1005,71939720181063231424790694),(1006,70376865062992),(1007,1094477525801844870),(1008,11437526296992653131814),(1009,1135043461982617785),(1010,1062978716488294539),(1011,896339318646545811890508259356),(1012,20334198798),(1013,157242713587726),(1014,166588562423822),(1015,19193585678),(1016,837771247731761298),(1017,139104596893867),(1018,38688024574646132826062874),(1019,6604497364079528575018),(1020,1044962122311065775),(1021,1139547611231568050),(1022,3514721),(1023,2892097),(1024,4612095889978306289712),(1025,3481935),(1026,31133049948863736691679246),(1027,4612208486566060294173),(1028,1441222253865295925),(1029,3416379),(1030,3099395317540793450536),(1031,136351924846650),(1032,3481903),(1033,1292563332980850710),(1034,1292563883072208918),(1035,3449175),(1036,576509136183967766),(1037,396364600662482970),(1038,391843957598208026),(1039,576517380843626538),(1040,1094503917571096746),(1041,71938207521027039251513483),(1042,106114617548960),(1043,1040432131183337622),(1044,9335052420824927125704),(1045,1116992769119412278),(1046,1117010367546597430),(1047,3416445),(1048,3514655),(1049,102815948316811),(1050,1121530459983323305),(1051,869297544769192109),(1052,102816283844747),(1053,12550815883),(1054,8670811988390934077609),(1055,1062978718233223343),(1056,1139547611231699122),(1057,1094504467595583658),(1058,8781690611216795689102),(1059,576511335207616526),(1060,1396163716999209010),(1061,3416411),(1062,138555109671041),(1063,1139547611231748312),(1064,2744607),(1065,1044962120432017583),(1066,16644571265),(1067,136351656714294),(1068,1040432130981970062),(1069,1134992872366907451),(1070,68723839205405),(1071,136354877939814),(1072,8781492448984833335435),(1073,1035930179346415643),(1074,8590114830),(1075,2031745),(1076,102816619602090),(1077,138554371612844),(1078,1094503917571096749),(1079,986391133537132688),(1080,8634076146023963771018),(1081,8486484158686758821927),(1082,102816753819802),(1083,16624574905800796888285198),(1084,16040878255),(1085,1918659564040838266886),(1086,113643749955256794804297784),(1087,1711436585663037469),(1088,11142315338119445266446),(1089,828762947891413043),(1090,1441222253865304119),(1091,8228072111824878878862),(1092,1071985919098314891),(1093,1071985919098216587),(1094,16980344949),(1095,8191340775256492564627),(1096,8228076619823022727303),(1097,139102986346675),(1098,1139544861915381928),(1099,3481963),(1100,1071952929991499918),(1101,12550594707),(1102,1103514963975757970),(1103,102816619380883),(1104,8006792252681929171110),(1105,562985691509047338),(1106,1040432681274704047),(1107,1139547609688015048),(1108,7416487435123968778406),(1109,95667175825457),(1110,104581381609640741120475162),(1111,8486502191235264069775),(1112,8486502191235264069766),(1113,1094495120404332698),(1114,999917328870465671),(1115,121510599164104),(1116,999919527894032538),(1117,8228076619823022727334),(1118,15717659162145441464860687),(1119,136352328261805),(1120,1090000867967975594),(1121,13872528070710125060152),(1122,75264635376617605148704950),(1123,1121530463070650568),(1124,1121515067424448672),(1125,1058442130840731787),(1126,73450729886136376067539078),(1127,8486326530506415587462),(1128,1116998822675251360),(1129,7261870236196289693586831184281622),(1130,1094477526070542490),(1131,9335174024610325127337),(1132,68727262109756),(1133,1139547611231781084),(1134,16913006721),(1135,995407130629849244),(1136,133603213631642),(1137,8966117539351138853014),(1138,9335110969269954388122),(1139,133605831188693),(1140,8966135555399117086874),(1141,1121530462063894697),(1142,136905573990569),(1143,999917328870744214),(1144,10552672637127211581454),(1145,118209782145162),(1146,41210997074287002287222776428392620079),(1147,23623311433),(1148,19193847834),(1149,1094498968359362743),(1150,481935743770910742),(1151,66526628028476),(1152,8590688344),(1153,576511335945879578),(1154,1053945129088696492),(1155,68725584314442),(1156,8634076146574324023435),(1157,252231819058135054),(1158,1441220604597829661),(1159,106115154436256),(1160,13356179593),(1161,8523206506205483950226),(1162,134702725243050),(1163,8590147606),(1164,576509136183967758),(1165,70374649970705),(1166,157234122432534),(1167,5839044634),(1168,7933050323380293140618),(1169,1558314196654440474),(1170,4722780864069048614938),(1171,8590319642),(1172,1099011914909311159),(1173,252231819058167830),(1174,8590385178),(1175,8929174493463661822102),(1176,66524816007216),(1177,9150638973247661236306),(1178,10134487057),(1179,576493741612023834),(1180,111834936590392112474538034),(1181,70374851567638),(1182,576517383058546710),(1183,69521204589670402100478086),(1184,576529479565672540),(1185,576509136654090295),(1186,8966176068551625236614),(1187,576493191252230170),(1188,576491542320398358),(1189,576527278595825714),(1190,999917878962176135),(1191,8486502191785355919560),(1192,1121523865061089449),(1193,623996742240588306150480822446),(1194,76473708729634283465400480),(1195,157236001693722),(1196,37481017459623294560436276),(1197,824256049930616982),(1198,968376736571383955),(1199,1135029712113606742),(1200,8781690634856899731625),(1201,1121529913046130869),(1202,139104597221587),(1203,15772475614),(1204,599233709365912283561411625098),(1205,1121502422369616022),(1206,130304208887976),(1207,616567590146571190968784445618),(1208,11585037213481465954351),(1209,70730093195996223087796271),(1210,14563672156),(1211,869295345544577168),(1212,1121529911972389045),(1213,1558296054712582203),(1214,131407546204387),(1215,9298276039463033012434),(1216,4908912643605091443856000754811030),(1217,544999333566283856),(1218,8389353560),(1219,70374918799377),(1220,8781713157805590659276),(1221,128106058088617),(1222,8590114833),(1223,19193348113),(1224,1053939631262097546),(1225,101167352135815),(1226,1121530462130938039),(1227,193519952724033),(1228,14161502355),(1229,70373106745400),(1230,6899883994675963191378),(1231,481935743770664974),(1232,1135043460169924701),(1233,19193315345),(1234,106115154485408),(1235,40686628061198),(1236,8523418201229513908434),(1237,1292583126337929242),(1238,1842129483595890698),(1239,1842040971433844776),(1240,3210111812980367835146),(1241,70373106712624),(1242,981904030141407383),(1243,186368428949510),(1244,8458366497383761163933457907425306),(1245,29058318350),(1246,5030639290387257434695406313685142),(1247,43985431379985),(1248,576527280542253111),(1249,12953452601),(1250,1932094271880814609),(1251,8781708621766947348622),(1252,8523395679382683443335),(1253,10589007627788848300124),(1254,4243016880121228509206),(1255,9298230999068712870090),(1256,999917878961037335),(1257,8781442908838840983698),(1258,7707632599820903803464735663988808),(1259,3874275662226906251304),(1260,157240565358647),(1261,999917878961135639),(1262,68723839295536),(1263,104580717175522187203534930),(1264,139103053611165),(1265,576519582752784426),(1266,614090199095229384965435842760),(1267,73148203422957272563351750),(1268,1639370194860736573),(1269,9187550532427432255689),(1270,12619077197077225750535),(1271,626471110792954175489398464668),(1272,73148203436467520950984854),(1273,1139544311555875029),(1274,9335043363591919697976),(1275,963873136339771526),(1276,183624683593798),(1277,70727473686260371016597518),(1278,38687876996188294187540502),(1279,224851671465990),(1280,157235599204378),(1281,7121285486199600152726),(1282,842273747377537158),(1283,999917878961684551),(1284,14020966716625669070901),(1285,8966104026352293486731),(1286,1071983720075436198),(1287,120409074057373),(1288,1585337445967921181),(1289,56524071293059089365827752),(1290,968390481809039495),(1291,576511335207223318),(1292,1396214294534086678),(1293,1950157048700657686),(1294,102816082534539),(1295,129205166907531),(1296,73148756843296081651089613),(1297,1558295504352788539),(1298,1540287703315832914),(1299,8633918497494803005611),(1300,129205167038618),(1301,999920078253408331),(1302,1292601818639646749),(1303,307037240588872625725987315739),(1304,1094477526137757862),(1305,121510733349021),(1306,136904768422005),(1307,8191327264457543311495),(1308,136902151168176),(1309,71939646596776408078729384),(1310,8929061901822569136274),(1311,9187519002281500024982),(1312,1540294300318351379),(1313,136903762043084),(1314,8523395679932774801543),(1315,157236001726493),(1316,139103993299117),(1317,1139541013624946888),(1318,11806492736650255753272),(1319,8966117539901095518355),(1320,1441220604597854256),(1321,5050894465311299362994449282572462),(1322,1139547610493149365),(1323,122114716190322909394829382),(1324,139104932823221),(1325,100066766545042),(1326,139103993299149),(1327,1089973926376145066),(1328,576524531696156754),(1329,842273746773524627),(1330,968376736504135827),(1331,1121529912375042229),(1332,16643383318),(1333,842273746907775115),(1334,10402922518),(1335,623987673119892091971343695919),(1336,1121523315305275561),(1337,129205167079597),(1338,1094503914618151085),(1339,1094477526070419595),(1340,9335174031210750632136),(1341,183623811121199),(1342,19193585690),(1343,1067475172176052429),(1344,9335174031209609765079),(1345,73450730043780507719344328),(1346,66498742309026112384155788),(1347,1121529911972421813),(1348,7121285486749557350545),(1349,100065692762251),(1350,9335174031210347692209),(1351,131407344877615),(1352,139104597401773),(1353,8191340768109532520602),(1354,9335169523761758757043),(1355,999917328065019987),(1356,121510666248348),(1357,157236001693710),(1358,106115221397649),(1359,136902151168160),(1360,36272091640008665385730100),(1361,121510599155912),(1362,8966117537701804040339),(1363,1121529913046393045),(1364,1288079527045980215),(1365,1094477525197996179),(1366,414381199000289294),(1367,1089990971155439762),(1368,9150657044280013168838),(1369,9335169527061232910508),(1370,12618090910408166268950),(1371,12618090910408166268998),(1372,1094477524124123270),(1373,1139547609419415733),(1374,139104932954293),(1375,30790016974862),(1376,139104530170037),(1377,1950089428668301334),(1378,1094492919300546707),(1379,842273747645841542),(1380,133605830647955),(1381,9298280542513306992820),(1382,9150625516330956480680),(1383,136355079987377),(1384,12765561280206010277917),(1385,102816082509963),(1386,13355960682153648021546),(1387,8590925916),(1388,224854087524358),(1389,1441220608355999797),(1390,9298253517067185266906),(1391,1747432393037717551),(1392,222657211752454),(1393,1819489987075645487),(1394,120409073991837),(1395,8929061902373466005673),(1396,8781690607368437637255),(1397,129205167055002),(1398,1094503917571219669),(1399,8781695141208057569449),(1400,133603213615274),(1401,8670987650769452613770),(1402,106114483200145),(1403,133603213394067),(1404,3506241),(1405,8597119583838905966732),(1406,139102986313901),(1407,1121529913046163637),(1408,1040428282691272873),(1409,12550750355),(1410,157236269916174),(1411,9335052420824927109274),(1412,16912711773),(1413,1103514961828012178),(1414,1062978719843737770),(1415,8523382168583801094294),(1416,1094495120403939478),(1417,98416425255046),(1418,8966135548799832473746),(1419,69521425968616432762773638),(1420,1094498968963571890),(1421,8929264569304701395113),(1422,73450582456316567458594962),(1423,1040432681274695830),(1424,71939609680754869359984774),(1425,589329282504820461436558229638),(1426,1139540458902626459),(1427,1139544860774793372),(1428,111829918476942290041921591),(1429,1878064824006098994),(1430,576487143736950822),(1431,11437499272096421175334),(1432,1049460773398061206),(1433,1071983720074961031),(1434,8781690634855624401031),(1435,106115154428032),(1436,1089992620221554834),(1437,8929296117045101379750),(1438,15503966254),(1439,139102986543277),(1440,13651113095330943262770),(1441,9335174031210079281335),(1442,601710798849949524908637053062),(1443,8590385166),(1444,1504258906229702670),(1445,9298194946629239693354),(1446,8590319638),(1447,12483526683),(1448,4722659247635441254414),(1449,391843957598208014),(1450,106114953126063),(1451,8818534579561804955823),(1452,1071959527463968938),(1453,1071959527463968941),(1454,133055739748507),(1455,10552573555736386437222),(1456,1139547061408858292),(1457,842272098110234792),(1458,1441220608355999803),(1459,8781690634858845749382),(1460,8966189605742276296870),(1461,8966189605742343676070),(1462,1071958427885191337),(1463,995415378779332754),(1464,9335151482422194176171),(1465,139104597393580),(1466,139104597393579),(1467,9335124487216131694765),(1468,102816753819818),(1469,1099011915781652655),(1470,136349911556124),(1471,136354341593271),(1472,15503966383),(1473,76171477310781966064287794),(1474,8818512056613516525702),(1475,1504261105521393678),(1476,73450730043779953600913542),(1477,968374537145409671),(1478,136902151184556),(1479,8670987648018593210506),(1480,1058473471284658342),(1481,8929066406522781909138),(1482,8966117539901095993546),(1483,138553096110173),(1484,9664725014),(1485,8486321992267675230262),(1486,869297544769151130),(1487,9334921798841600958624),(1488,11677990967),(1489,130307833036971),(1490,139103925903541),(1491,995413179554291858),(1492,8191327264458147283090),(1493,8781442908838773792903),(1494,15906709713),(1495,1071953480082710663),(1496,1004399485672153223),(1497,157240296693789),(1498,128108541452455),(1499,76171514204267911373545639),(1500,8670969634721742692491),(1501,1067475718978773158),(1502,576527280542253121),(1503,134705611301043),(1504,914332989407846546),(1505,16644808832),(1506,136902151110825),(1507,1121530463204679849),(1508,1558304301117038618),(1509,8191345281055680061597),(1510,4908912643605202259445476209877192),(1511,981890282352779328),(1512,896345062188278992540824723503),(1513,981896331680506002),(1514,16913465473),(1515,1121502422369714342),(1516,4362526768),(1517,1116994968142667834),(1518,9335052420824926757018),(1519,8966104026351018393747),(1520,71937986182618902122774670),(1521,134704335896755),(1522,15772401839),(1523,16644751449),(1524,1135035757280059467),(1525,1103483076057931942),(1526,999905232497795239),(1527,8597218688323234226386),(1528,106115221586095),(1529,106115221545133),(1530,8929061902373466046630),(1531,4929195053208780138374133886337174),(1532,586850075887736166076705276042),(1533,76472675432724834878128272),(1534,1071984816164249742),(1535,9187478466036227449016),(1536,127557711626329),(1537,8634098642579275219111),(1538,8117553783565471350924),(1539,106114953126033),(1540,576510785988304918),(1541,119861331779735),(1542,1094498968694833299),(1543,175926223011896),(1544,1116998822675218605),(1545,9298276039463032750258),(1546,73146875099735434166681735),(1547,102265051635847),(1548,102266795671575),(1549,999919524135018579),(1550,106115154485424),(1551,138548129792081),(1552,71939831077705953421156518),(1553,869295345209016488),(1554,1094498968694874259),(1555,9150449852305317871766),(1556,918831641232777354),(1557,136902151078048),(1558,101167351849095),(1559,9187577528183787217063),(1560,9187577528183787217046),(1561,9150657044280012767398),(1562,71939794188743396533059756),(1563,9298230999068712468650),(1564,1425423),(1565,1630361895557619754),(1566,981863892194385942),(1567,981870491076845706),(1568,8781442908838572515472),(1569,121506840666256),(1570,102816619405459),(1571,56524108186546687029100686),(1572,102816283811987),(1573,1932094823784398907),(1574,8117292556644537991308),(1575,9664667740),(1576,1117021360112877660),(1577,130304678707373),(1578,463045494264190460142392926347),(1579,842273747646120104),(1580,1135041812513841332),(1581,869295894897713319),(1582,70374851567671),(1583,106115221545129),(1584,136902151102633),(1585,981896331747737756),(1586,129205167063215),(1587,1558374128561127483),(1588,138553297944777),(1589,8191345281055143190685),(1590,7121285486199533084817),(1591,1094477526137757831),(1592,73448995856160250357997706),(1593,70374918406161),(1594,12765561280205943169039),(1595,963840697122586680),(1596,76473708729656273563730091),(1597,8154424767462272884882),(1598,70730720759141332610760839),(1599,23624351836),(1600,1139547609755197624),(1601,136903225057464),(1602,9298262511619103187123),(1603,8781474434036232470663),(1604,102816619511955),(1605,1058470170803429546),(1606,8670987630975357599883),(1607,9335169527061232910513),(1608,9298230999068712509610),(1609,999919527893614667),(1610,968375087236792467),(1611,1040432681274720431),(1612,247724370938871822),(1613,1004422024049868934),(1614,11437499272096421175318),(1615,136901614297260),(1616,1117012562945998938),(1617,70373710807054),(1618,1094495120404078731),(1619,75264635255001721230229672),(1620,70374851567633),(1621,102816082665619),(1622,869296445190471852),(1623,828762948898177171),(1624,119857236893723),(1625,1288149350664855566),(1626,1139547611231748280),(1627,1139547610560561337),(1628,1135043461982617653),(1629,991324),(1630,8120893520),(1631,837755298705260571),(1632,117660226895895),(1633,100953939833753197487767566),(1634,3357573160184586780686),(1635,16040943662),(1636,23689814038),(1637,183623408468015),(1638,102266997989527),(1639,157234122645533),(1640,1139544311555645621),(1641,777516413555760094553181634604),(1642,10589525541744317792315),(1643,1819518574713471015),(1644,26391433494550),(1645,19193520150),(1646,75264635376620353927921863),(1647,138551350755416),(1648,222654258888719),(1649,138553297936576),(1650,71937986182620551457398957),(1651,252231818252861462),(1652,1099011913835569335),(1653,9150657044280012767271),(1654,14315218372491477352488),(1655,222659493994568),(1656,2031708),(1657,8120705084),(1658,601710797078850408706309669009),(1659,224308761436232),(1660,616567893005273939377871536278),(1661,6863017558368784269427),(1662,75264635318065862123389096),(1663,11289920815357093109783),(1664,102816284008587),(1665,76473598089726430331855014),(1666,157236270129181),(1667,1914089222441812010),(1668,414381199000289302),(1669,213858971246598),(1670,8590688273),(1671,1071953480082833423),(1672,4827792911429812183138106617438374),(1673,1121529912375124149),(1674,70377133441053),(1675,4362567736),(1676,1558295504352665629),(1677,139104933011676),(1678,4722884429816101527578),(1679,97315369525304),(1680,235849204031517),(1681,157233853874183),(1682,864792845495935144),(1683,19193585711),(1684,767614100285683728870908674075),(1685,2176950012070290743302),(1686,4362567735),(1687,9335174031210683621558),(1688,139104597270728),(1689,9003105606937009897652),(1690,166029410254886),(1691,14905514211441377640488),(1692,1089998668676251814),(1693,1094477525533655194),(1694,68727597441083),(1695,1071985917487882413),(1696,6368958884011645846577117779017768),(1697,4362567728),(1698,73450397844738650846535837),(1699,139104060121269),(1700,1139547611231355037),(1701,76473745605103084304244904),(1702,139104932937909),(1703,576519582350270481),(1704,4722884455657577725994),(1705,157236270161967),(1706,70374851567663),(1707,8965959889170965151878),(1708,601710797078836897356463685777),(1709,6125886919503658430242193880244238),(1710,9150679556780054995130),(1711,299615947176828843780154654738),(1712,344407132515148118647215148768832901570774),(1713,8781708622316568699019),(1714,157233317068817),(1715,576509136183934990),(1716,8966158069546815512711),(1717,8117409660680814149780),(1718,981890280272298048),(1719,8966189605742276354218),(1720,14314966166514163875880),(1721,3320675157441081655311),(1722,11677990934),(1723,1179729),(1724,9335115473419337425074),(1725,9187550532425552830630),(1726,995398333932773533),(1727,9298262516566905512115),(1728,842259452384067718),(1729,1121530462466654392),(1730,1121524414548639913),(1731,8781438404139701903502),(1732,8781492448434943303822),(1733,166029477404714),(1734,12214525975),(1735,19193847855),(1736,1094477526070435974),(1737,8781474434036165386382),(1738,8966158069546815512733),(1739,9664061455),(1740,1135026962529230864),(1741,138548934615101),(1742,14631010331),(1743,8966171564951662330024),(1744,58829979230222),(1746,806214706070511642),(1748,4722848401019082498074),(1749,6491118844266153752437046743785486),(1750,27506161791550352840015878),(1751,1585403417940983900),(1752,15384998938672699645978),(1753,70374851715098),(1754,119857237680263),(1755,11807051200050707832888),(1757,1139531664017686696),(1758,119859250946183),(1759,837769592356388891),(1760,8671014676765061988487),(1761,842274297670418578),(1762,623997043402050974995499638963),(1763,1067482319538315442),(1764,1040455773703315625),(1766,139104060399773),(1767,1135035763588415581),(1769,1121529913448792245),(1772,190222692999197),(1774,98967926169768),(1775,157234122432526),(1776,136351924822074),(1779,576510785451433998),(1780,139104597393589),(1782,2064513),(1783,128655343083563),(1785,99517682008208),(1788,981887535050621074),(1789,1139547611298709688),(1791,102816686727346),(1792,1117015311725068378),(1793,15435751495),(1799,1139547609419407541),(1800,9664725084),(1802,193530690535516),(1803,16644046940),(1804,16912195675),(1805,138555109113945),(1806,481935743770640398),(1807,14967038042),(1808,106114751766609),(1809,193523711213656),(1811,76473745663672971284644009),(1820,9298276039463033053394),(1828,66498041350774506225090708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539801,get4 s2539801 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539801 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14526a2cd450659 0x10ec63e802117fa 0x368e2ad834b030e 0x355e50e8d811aad) (w 0x2240dc86c118a1 0x15d428a8bfd05fa 0x61c6d18c7d079e 0x121c265855b1aae)) (q (w 0x2b3c5744bfd8e9a 0x355c2ad818718fa 0x157c3a6875b17fa 0x27944bf475b890e) (w 0x156c5c0875b11ce 0x1d6447a87868eb7 0x1d6c243872f109a 0x1d6e27184b518d2))) (q (q (w 0x842868b630445 0xd2c0c3843b09fa 0x21365438d570ab6 0xbf40dc86c10ef9) (w 0x21341e785750996 0x1d44fd46c1890e 0x7f411980fd0446 0x14340b28d3b038e)) (q (w 0x156c6ab818718fa 0x156c0bd8d7a909b 0xebc543884c91eb 0x1b045218425075a) (w 0x121c3a688dd1702 0xd2c0c384fe8d83 0x1b046ab884d8ab6 0x12d43ad84e30e9a)))) (q (q (q (w 0x279661d877c8d83 0x6e426286a70d7a 0x237400681190602 0x2bda4fdc4410996) (w 0x360208ac9fb022a 0xddc3be4acf8232 0x121c08a4bfd877e 0x1cbc66484c4822b)) (q (w 0x4541a5843f01aa 0x1d3446e89a90882 0x121c27184b50d82 0x100e20186a0822b) (w 0x11ae24380fd08d6 0x26a64768d250b7d 0x1cbc628c46b05fd 0x4541e785751a4b))) (q (q (w 0x45627186c10e9a 0x15d42b889fb19f1 0x2b3c57b82ff01e2 0x8ac3d449fb9b22) (w 0x28407e81b90f53 0xbfc17e83a9075e 0x10542b884b11afa 0x13f428682df0b7e)) (q (w 0x10ec00d8021004e 0x35a41a585df150e 0xea639784e30e9a 0x15d42b789a91209) (w 0x138c3a68d690752 0xebe5e4877c8753 0x3f418081b913c9 0x1a9c34c86bd075e))))) (q (q (q (q (w 0x27ec1d48441098a 0x132c3a688dd022a 0x138c25a875b0d82 0x15cc4624115890e) (w 0x2bdc17f8ba90753 0xbfa35ec74d159e 0x25341e7846b0752 0x36543a6872f0d7a)) (q (w 0x20cc0b243a98e9a 0x1af65678ab888d7 0x10ec1e7857318a1 0x35a427f88c5004e) (w 0x1af4397874d0696 0xea42ef83d508d6 0x1cf21d4c74d15fe 0x25bc47d49a99a4e))) (q (q (w 0x338c1d4496f84d2 0x138c3ad86c1022a 0x234208ac76d096a 0xea61958acf10ea) (w 0x13f428a82351315 0x1d346ab834b030e 0x5544b941878ab6 0x364439783a90d83)) (q (w 0x31a40c3874d17aa 0x12d408a848709c6 0x6ac1728d9e8753 0x2e723adc32d0656) (w 0x4d418081dd05ca 0xea40038d690eb6 0x138c63481870e9a 0x61e3b68115096a)))) (q (q (q (w 0x34ec09a88251855 0x37b44b943a998c2 0x124131814302aa 0x1af41808af705fe) (w 0x1b020a1c72f159e 0x100c1d746bd890e 0x3f44c88300875f 0x37b435e832d075e)) (q (w 0x1cbc2438143000e 0x1db43a683a90287 0x12d42718115030e 0x121c5ea8932822b) (w 0x1344473897f079e 0x320c3c76d022a 0x15cc46343a983a6 0x110466f43af929e))) (q (q (w 0xf3c378877c8807 0x23746348403129e 0x3562201c487022a 0x3f43868d3b046e) (w 0x1bcc4258923130e 0x177c3c3877d06ee 0x138c3a688dd0806 0x26a2201c487096a)) (q (w 0x100c39787cf1062 0x2e2c6c8440391ba 0x23ec1e78d2504d2 0x12d43a6840304d2) (w 0x100e08a84d109c6 0x351235ec1350659 0x100c0a18c6116aa 0x12d4271874d15fe)))))) (q (q (q (q (q (w 0x1db40c3811509a2 0xeb41d1883e822b 0x102c207894e8287 0x100e5ea8bc2830f) (w 0x33a2299c5330f95 0x1d32360c40b082a 0xf3c4ce475b89c6 0x20fe46e894f075e)) (q (w 0x239e3bb816f0e79 0x23742438975107d 0x253c2b788c6907f 0x1d6c41f840291bb) (w 0x20fe08a8c6915ba 0x207e3bb881f0e79 0x73c09a88c902c9 0xebc2c982fd05fe))) (q (q (w 0x37b448043af918e 0x20fc3ad83af0882 0x31a420184b5090e 0x329a1d7c11515ba) (w 0x102c20a8a8711da 0x290c20a88c6907f 0x2d2a499cc690962 0x50c29d872f0372)) (q (w 0x1d3449983ad0746 0x45456e840309c6 0x2322271c3af0bbe 0x164c5df81651afa) (w 0x153c4808441118e 0x24cc1d683a30a6e 0x177c271875b1bda 0x100c25a8487075e)))) (q (q (q (w 0xebe08a8add18d2 0x2a9407787630a79 0x25ba25acbf711ba 0x31a42f084b50a66) (w 0x12c40a183a3075a 0x100c56e83af0d82 0x25743b144b5822a 0x14ec2a78c9f18de)) (q (w 0xeb41d184b50bbe 0x100c3ad86c10962 0x23ca08ac3af022a 0x4543b643af83ae) (w 0x37440a8cda822b 0x1d5a258c16f0807 0x1dda25ac719133e 0x1e1439e82c10962))) (q (q (w 0x19ac3c6814e8963 0xfbc2b98df889c7 0x1e343538dae8a67 0x33442968d468ec7) (w 0x23760d58a8c902b 0x1d6c593840f107d 0x103e08a86c50b1e 0x102c67c8db501e1)) (q (w 0x2c0c54c8b27118e 0x23b416d896d0602 0x174c1d68a430d5a 0x1b142c7875b081e) (w 0x1344462440f822a 0x163c52185bb0a16 0x14b45bc8164907f 0x23ac41f86cd0a9a))))) (q (q (q (q (w 0x27842c784af1a92 0x168435e8300907f 0x20fc16d889512da 0x14244f08d4911d6) (w 0x1d6c362858f081e 0x22fc637440f822a 0x29dc47046bd83ba 0x20fe13489bc8d8b)) (q (w 0x2ae441f80ed0249 0xeb46b483cd0d8a 0x49241fc6c10966 0x134461288e10d8a) (w 0x103c6ae8115107e 0x1b145c586bc907f 0x9a441f8d910f96 0x71235ec40f1aba))) (q (q (w 0x215422f8bf701de 0x2a644f784b30286 0x1d6c35e81150d82 0x27c3d4483f881e) (w 0x12dc3ba801d0046 0x3bc63781b90e5e 0x1f2c07e8135026e 0x20fc5f288e11b22)) (q (w 0x103c35e875b14ea 0x12dc0be88cc8047 0xf340ec816511e6 0xeb41d181430a76) (w 0x29d436089ef0966 0x27e2ef8115081e 0x12dc0be881505cd 0x36443e580ef18de)))) (q (q (q (w 0x1af43ad8023013e 0x10ea011c40f022a 0x298c26884f108be 0x37e429980ed184a) (w 0x1b041348b271532 0x4dc6be8954826f 0x357413481150046 0x259c2884137881e)) (q (w 0x9a417e81d50bc2 0x26940778a028287 0x50c04f8d7d1b22 0x3574134813714ea) (w 0x8e20781150046 0xfbc6b486c50019 0xaca04fc58f19d2 0x29d464f86ad1816))) (q (q (w 0x9a4674809f09a2 0x8c3ad858f1686 0x2f32011c115081e 0x27e011894f030e) (w 0xadc5c580ed0019 0xae412487f4822b 0x4de0c28b1f056e 0x59462b8b790565)) (q (w 0x3401082228287 0x321a173c267055a 0x2f8439743cd8042 0x13c610f872e881f) (w 0x962288c6950841 0x164447645338106 0x1b061a184228d7b 0x1d6e3af8b530e71))))))) (q (q (q (q (q (q (w 0x1d1c3a5899f0e2d 0x5343ca8cbe8ebf 0x10e444d8ba88eeb 0xca416d8a5e8feb) (w 0x205416d8b62902b 0x322a41fc329178a 0xef242ac1d518c6 0x115433f489593a2)) (q (w 0xa4416f48c588a2 0xb4c5f585be9267 0x2d9c0e584d4929f 0x156c1198ae9043a) (w 0x258441e84d492ab 0xadc45f8c570356 0x20f60c2855b163e 0x2586051806702b1))) (q (q (w 0x25be1e1848b098d 0x2c5a1e4c3a10791 0x1f4c0a849738976 0x1c00580f28fa7) (w 0x540cb81e492eb 0x82c10480b10082 0x18a43238151029e 0x1042fe41e584fe)) (q (w 0x82c10480b1002a 0x1e343d08cdb029e 0x2584053427f810a 0xc940f28322814f) (w 0x2bc0a641e58cea 0x36aa057c0d701f2 0x22624b0c6750c8e 0x19f244cc55903aa)))) (q (q (q (w 0xbfc02481450826 0x104e08c800b0602 0xb3c2f5c5eb13e9 0xac417382b48cfb) (w 0x262e2ac81d502ee 0x177c2a684731a7d 0x237e46f88c088e7 0x3ca181c2670605)) (q (w 0xbe44b4499d879a 0x358c111499f84ce 0x74c1568c57043a 0x60c56349bd8ab2) (w 0x13fa4e8c2b50566 0x61427f49e58ab6 0x178c54086ac93df 0x27d61eb89028bc7))) (q (q (w 0x177c03a8085081d 0x94c081881c881f 0x280e34a8ab693f7 0xe2253ac3d708dd) (w 0x82c3974a778746 0x1d841eb876c9573 0x2ba65bc8a5e95bb 0x1b2a58bc2530e99)) (q (w 0x175a365c1c1037a 0x79c17a43ab8756 0xa043994b4383de 0x138627084d08503) (w 0x1cce08889ab0fad 0x1d1a4d5c5ed10c9 0x2622364c6c90eea 0x131a3bac5370742))))) (q (q (q (q (w 0x1d40a74b4b890e 0x2d8e418814c96a7 0x8825dfc1cb1b0d 0x35ba5e1c5df16aa) (w 0x1a542114bcd8bbe 0x2fae2f687ce8847 0x1bca5fbc9270e5d 0xdf46d64b2b9656)) (q (w 0x212c249849108de 0x1bcc3788345067a 0x317a19ec3770d4a 0x284c194437d85aa) (w 0xcf2249cbf306fa 0x1234262433d87ae 0x69e0d3875e8d4b 0x284e0e3823116b1))) (q (q (w 0x170a605c2db1ba5 0x3192499c5bb1266 0x2143e94c2b83f2 0x9ca62fc1b918a3) (w 0x3f443a4c87819a 0x14245744ca7922e 0x17e265fc1f103f2 0x31840b245f984f6)) (q (w 0x71c5b9828d1566 0x338e6a38b6099bf 0x297a4ebc19f13ad 0x3d45d34ce982c6) (w 0x165c17f85d50af6 0x3fa67cc263174f 0x3fe0a7815101ce 0xbfc2bf8ac918f5)))) (q (q (q (w 0x11dc06583f298f7 0xfc33c43f38816 0x2b444bd80b507f2 0x53c009869f1b66) (w 0x40c48b87cf1062 0x19e6377890106b2 0xf400981bd10f5 0x20c448b814f05ea)) (q (w 0xf6379880b0f9e 0x2b4622184450cfd 0xcac692c1ab1bb9 0x179468a4d3b865a) (w 0x7a4142887a9a2b 0x2bc07c819d0022 0x460a880fb064a 0x2bca057c32b0bd9))) (q (q (w 0x2f0423f40fb899e 0x37cc194419d88f6 0x35dc1bb89be850b 0x2d6243dc70d0efa) (w 0xf5c2d08761170a 0x15a42b68581079e 0x1df437a84cd0da6 0x2fcc645876d0bda)) (q (w 0x1e0c269812100aa 0x3412482a718ae 0x5dc58182fd0f96 0x60c50281850eee) (w 0x25741678c76970b 0xa442f687590f0a 0x30746a6800d0b02 0x83c0b281d316e6)))))) (q (q (q (q (q (w 0x5dc5c281d5038e 0x60c5024b858306 0xcec54b87609783 0x27d63d989f51206) (w 0x12544fa8bb717a9 0x1db442a87230efa 0xa9c00681210232 0x1e1c3bb81670192)) (q (w 0x1e0c0c18bc101fa 0x2e143e5818509a6 0x8c442e875890ab 0x71c3918c47044a) (w 0x1d64112885c93eb 0x21542ef849316b2 0x1344fa81c70e46 0x2f045678cab001a))) (q (q (w 0xbf45c287870306 0x160c4034855838e 0xb4c3ac80f50f0a 0x1e1c15c82d10522) (w 0x1db424a89d10e46 0x59441c800d023e 0x1e1c0bb885518ae 0x2f045678723170a)) (q (w 0x316c64444958306 0x20e624a82b4900f 0xddc3b0869f14e9 0x4843b684990f9e) (w 0x1564502877d01fa 0x1c25b87830ab6 0x215624a86350016 0x2d5442ec9b30eb1)))) (q (q (q (w 0xae442a821d044a 0x74c41c82b704b6 0x31541804855892a 0x96c42a85ed16aa) (w 0x20e40e98495056e 0x22ec5098cac90ab 0x2d545bf89d18bbe 0x12544b5849504b6)) (q (w 0x27d66478b8292d7 0xae42f68d1f0439 0x25ac3ac8839092a 0xa1c1ca8548952f) (w 0x147c29185c50ad2 0x8b435784cd0642 0x1ddc3698675112e 0x1bd42ee83d91366))) (q (q (w 0x135462b8b330326 0x6e40ea81c70efa 0x2f84044870d152e 0x3412d82490f06) (w 0x1d642f6885504ce 0x1e1441c82b912d6 0x2aca116c495096e 0x1bd4369893904b6)) (q (w 0x15642ad896b0bda 0x92424a84b7045a 0x3f45a9821a8d5f 0x1abc0e3830113ea) (w 0x156c2ac87cf1062 0x92424a84b7045a 0x8b64b585ed04b6 0x22418082fb0e19))))) (q (q (q (q (w 0x20c44d982250436 0x25ac3ac85ed0f9e 0xb640b281c70572 0x3412d8839045a) (w 0x8b624a885504ce 0xada17dcba51565 0xc82116c495045a 0x20c433580118022)) (q (w 0x1eac48b803b0c22 0x1d642f688650f9e 0x86c0e98114892b 0x219422680750ec2) (w 0xaac15c80d5092a 0x17b40d5822d0552 0x18460b2878505aa 0x1252357c1d316f1))) (q (q (w 0x1abc08a8761089a 0x3543c2861105a2 0x8b415482ab0572 0x71c17e4611993e) (w 0x8b415486110d5f 0x20e62f689168c23 0xab4111804d05cd 0x86c5aa883885cf)) (q (w 0x20e618080fd009a 0x86c5aa85ed13e9 0x156441c8b130042 0x96c15682e70ab6) (w 0xbf43e583010492 0x23ea173c22d01aa 0x28c40c280c709a2 0x27da42ac1d303aa)))) (q (q (q (w 0x8540108b13022a 0x12524b5c22d03a6 0x1d842268759059e 0x2c4c5aa80ef092b) (w 0x35411082b104b6 0x8b430881d30f0a 0x12524b5c2e712d6 0x60c006880712ba)) (q (w 0x74c3c280d512d6 0x1256173822d0c22 0x1d8419ec33d0ed9 0x3bc4b4878717aa) (w 0x96c58982f91566 0x177c10b82b104ce 0x1df442a8783092a 0xb9c0ea81c703a6))) (q (q (w 0x136a10bc611045a 0x24f43598441048a 0x9161a184cd0dea 0x9a451880c70afd) (w 0x21e43bb82450f06 0x184411680d50ab6 0xc0c00640c7842e 0x18441168c6f10aa)) (q (w 0x61459a8b6685cf 0x8b406a82450eee 0x135420c82170c22 0x1df406382e70f06) (w 0x31e11688f30ec2 0x75418183cd0019 0x31a122c22d0ab2 0xac2063c2450bda)))))))) (q (q (q (q (q (q (q (w 0x8b4589800d100e 0x318462b42458c22 0x2fcc12280270562 0x31c10b8611045a) (w 0x85e2f686f2818f 0x8b406a81d31071 0x1844158825b018e 0xab468080c6848b)) (q (w 0x1d0a063c245045a 0x1c5a116c7510582 0x1d32122c71d12f6 0xca2173c76d0222) (w 0x12ac0ab430385c6 0x136e2948b74892b 0x2742294ca2d1a09 0x284c611816102ee))) (q (q (w 0xb4424946118bbe 0x2fcc1188ce48927 0x8d430847178bbe 0x1846249871702ca) (w 0x177c02788910019 0x20e60bb8634900f 0xb3c2b48a350e21 0x133410b89b30da2)) (q (w 0x262c429870b0e12 0x6bc41c800d0052 0x99c3878807044a 0xac451882b50492) (w 0x201e0bb87030bda 0xdec2fd81ef1a6d 0x35c28f85690642 0x1afc368866b13c6)))) (q (q (q (w 0x85c3d584cd10ca 0x20f4124870f0e12 0x3c5d782b7096e 0x1d438887030bda) (w 0x27dc53141ef8e16 0x7540f7800d14ca 0x6ac5f081b903a6 0x201c15c8b6d05b2)) (q (w 0x64c0b085df0c22 0xdac289419382ee 0xc1c695814e83df 0x18a407382bb057a) (w 0x177443289b30f22 0x17da15dc31f0bda 0x5240b682f3060a 0x25246858d708c23))) (q (q (w 0x181c1288611122e 0x184618f85ed0bba 0xc1c15e807f0106 0x19ac19183250576) (w 0xaee18f85ed0f56 0x2c08f899910e1 0x264451c82728e13 0x2d42385c30105fe)) (q (w 0x245452f470f857e 0x1dc30148078baa 0x22c02683008c07 0x2fcc0f88c6d0117) (w 0x8412d81650652 0x1e5c04548398552 0x8441c8bc518da 0x3712045c83918c2))))) (q (q (q (q (w 0x2b2c289833506d6 0x2632289c25b04d2 0x37746c981930bda 0x96c4488bc3079a) (w 0x2b1c61682ad01aa 0x5020c9c2a90bbe 0x28461484ab023a 0x26c2558c04879b)) (q (w 0x26e11e83cd02b2 0x2b943c18add0ad5 0x1f4c31081b90da2 0x55c397808502a2) (w 0x8942c08243153e 0x90c04d84bc8487 0x320c1998c2d036e 0x56204dc36b0b7a))) (q (q (w 0xc042eb80a1026a 0x29c6ee81f903ee 0x55a050c25b1512 0xca41958241164a) (w 0x17b46ba41b7973a 0x2860b280a1036e 0x9241b58acb0136 0x30b415680d504d2)) (q (w 0x320c0c9801b01de 0x2b1c19a80d30552 0x28204dc25b04ce 0x16fc2e18c850a1e) (w 0x6c61680d50136 0xcd41548c830326 0x362a00dc25b158e 0x21ac3ba409b8456)))) (q (q (q (w 0x17b43e440a18bbe 0x2d32121c72f03ef 0x31b443743cd8bda 0x9a4194870b153e) (w 0x2d32385c25b04ce 0x1c2c1e647979bda 0x12f40c982a901aa 0x64c3978ac701de)) (q (w 0x20e60d781648e17 0x10845bb83291802 0x17b431188171bda 0x96c1a18b4d19b6) (w 0x3bc26982a901aa 0x3bc3bb876104d2 0x64c39785df0e16 0x2784092470b958e))) (q (q (w 0x20f65248a290946 0x1e5a42acd7f1b05 0x13540b2872f107a 0x1c2c27f8d390a1a) (w 0x9a42ef81930036 0xab406a825b04ce 0x16fa00dcac70052 0x64e62c83f50812)) (q (w 0x3f406a8ded122d 0x99c12d819308fe 0x2b1c077885504d2 0x17420c9c01b0552) (w 0x11fc240889d0a4e 0xc0429a84848813 0xfd62048c8107ea 0x360c2e784791181)))))) (q (q (q (q (q (w 0x175c6b085d48813 0xfd61fa82f90812 0x128c4538a210bad 0x2a3c26a84fb0a16) (w 0x9a42f0819307ea 0x3bc15482ad04ce 0x64e563801b0052 0x205c4808c1b083d)) (q (w 0x267c10d43f58dea 0x96c13487c716aa 0xaa461682ad0e5e 0x64c00d8ac701de) (w 0x9a453689688813 0x6c07780d504ce 0x102439787c70bda 0x2b1c61682ad0326))) (q (q (w 0x31c397401b8552 0x7a0fbc1f70327 0x1e8c38644099bda 0x1e0c3b687610f82) (w 0x6c397832918da 0x7dc5f880ef04d2 0x6e12d82a9158e 0x1daa0fbca4301e5)) (q (w 0x1c82293c76f1682 0x149c08287251682 0x1c7c08287688a4f 0x85c48b86d10a4e) (w 0x48450245278bda 0x149a29ac01b000e 0x6bc2de870b8b02 0x144c38585a08e4b)))) (q (q (q (w 0x216410d8a1d0e4a 0x35412d824917e2 0x6c0e982a9055a 0x26aa289c2690a6a) (w 0x35428980750116 0x10d447a84d28117 0x9a45f289bd191a 0x3cc045801b055a)) (q (w 0x22e133801b000e 0x1cba206c40d07ed 0x2784542408b8116 0x104a287c5c30a1e) (w 0x166428781f7095e 0xc040af804916e6 0x1c50f811914d6 0x15740ec88c08093))) (q (q (w 0xeb459385b31a72 0x46619b84a70746 0x16cc2a58d390ab9 0x178408c85d50bae) (w 0x1c0fb802f1936 0x3cc25d85268233 0x6bc2ae83290bc2 0x9242a8816514e2)) (q (w 0x35412d826704d2 0x22c0ff801b000e 0xaa42e185bf0b02 0x48451c8526895f) (w 0xce418081f90a16 0x9242578ba30aa6 0x16fc2cc858101aa 0x96c02481190b86))))) (q (q (q (q (w 0xab400d808b03fe 0x12be154826904ce 0x29242a58d8502c9 0x16642e185d7095e) (w 0x96c02481190b7e 0xab400d808b03fe 0x12be154826904ce 0x1db2287c1d911bd)) (q (w 0x214289c77d1c3a 0xc0407e81210a4f 0x16fc2e7850f090e 0x12425782ad0232) (w 0x96c154808b03fe 0x12be134801b04ce 0x29ac0d783290799 0x4642e184af05f2))) (q (q (w 0x96c13382690092 0xaa400d82ad01aa 0x1e5a00dc08b03fe 0x6e00d808b01aa) (w 0xc8a024c43509fd 0x332a045c7591b36 0xf2208cccdb10a2 0x2224180426786ce)) (q (w 0xd9e2ef81d90553 0x17e003805f0149 0x6ea1e4c0fd0c4d 0x367429341bb8bda) (w 0x102439744af972e 0x2cda293c7170813 0x1c5c16b853590ce 0xca463681b68c4f)))) (q (q (q (w 0x149c38b815f0c4e 0x186c00d8534836f 0x96c0b2837d05aa 0x75458641b7836e) (w 0x124c0bb81648a4f 0x14d644d800c8927 0x594434871b03b2 0x5fc1ce461b8926)) (q (w 0x124c15989930c36 0xb5c0db8bd7106e 0x6de0db8dfe873b 0xb54168871702c9) (w 0x186e433801e8927 0x6dc249872f073a 0x307411c8c4e836f 0x5921cec5d7090e))) (q (q (w 0x18dc011449397e6 0x17a436f46278bbe 0x124c15c85810c6f 0xe742ce862717ce) (w 0xdf42e985d7090e 0x5dc16a88ba873b 0x187c0a842d5846a 0x124e46580751aee)) (q (w 0x1d8424a86930ed9 0x1e0c24988f317ce 0x35460e82390bd2 0x37a412f89a5056a) (w 0xac44498487051a 0x173c5fc449385a2 0x55c06180bb052a 0x2ee006825d0566))))))) (q (q (q (q (q (q (w 0x322c444804b1899 0x17542cb829309a6 0x4e40ab425d8bbe 0x4e612e85cf052a) (w 0x4e444984871c21 0xa3449a82b28273 0x2ec38681391bd2 0x124c0c18185041e)) (q (w 0x26941688c1d0472 0xe741be85e902ca 0x37843e186ea8177 0x4e62f48cbd0bba) (w 0x53c1ad8405145d 0x24041cc85af0fae 0x1e7431487930f72 0x17a437a85dd0272))) (q (q (w 0xae410f80750e9a 0x2ec5f9823103ea 0x17140db85df073a 0x1e9c50840bb8f0a) (w 0x12ec3b286eb148e 0x37c6b341398ee2 0x1c4437583c700f2 0x4e4393890f02aa)) (q (w 0x4e63b884bb0eca 0x554388811118e5 0x1d4409c848d121e 0x2ec3c48bd5036e) (w 0x12345ea867884bb 0x6dc3a887270f12 0x1d443c4813904ba 0x4e605d8bd5036e)))) (q (q (q (w 0x59212ec90f0e5d 0x2f5456b42d585aa 0xdf639780bb0272 0x386c38981111235) (w 0x12345cb825d02aa 0x2ec5ea846106fa 0x9760db874d0e5e 0x61415381cb0279)) (q (w 0x58c2ef8bc3043e 0x2f54700413d8462 0xcdc1c5437d8176 0x15ec06187e30906) (w 0xe761f8826b056e 0x16c43ce86ab1c45 0x22401288530a02 0x124e0c288bb0572))) (q (q (w 0x2e5c25d839d12a9 0x124c006808d15ea 0x72c45d804f090e 0x2f0c11885df043a) (w 0xe763758163030a 0x124e05d8bd50f9d 0x125611888311472 0x139a2cec2311471)) (q (w 0x173e5ea8b9715ea 0x1ff45ea86eb1c45 0x2ec0ff825d0926 0xd0c321461f8b3a) (w 0x187c57a895f16be 0x124c3fe85cf0976 0x2f5409c839d0dd6 0x6dc24a80bb06fa))))) (q (q (q (q (w 0xdf62ce81ff04ba 0xdf403a813d0f5d 0x9745f982b90dd6 0x4f60ff859d0176) (w 0x2b3212ec8311bbd 0x253c465825f09aa 0xdf61688185192e 0x219c1078c371705)) (q (w 0x30c460e84d30176 0x2c7c124828d04be 0x4f42ef82b50566 0x219c5cc439d85a2) (w 0x1f043d844938472 0x37b411c84bb1aee 0xf5c246869a892b 0x1e1c3b687830ec2))) (q (q (w 0x26d4533459d8e9a 0x3540db859d12f2 0x37b461e459d873a 0x1d2c2468d4e8b9f) (w 0x173c3a987470e02 0x253c269820f186e 0x1674218842b12f2 0x6dc2ef8ded092a)) (q (w 0x3542498239027a 0x10ac6fd420f873a 0x124c1078e0f0b36 0xca41ce80d505a2) (w 0x160c4c1420f85a2 0x140409c8be71aee 0x181c17b874c8273 0x35dc07e84c90d62)))) (q (q (q (w 0x117419b8071028a 0x26546c1850b0882 0x14b42e98ded0272 0x17c40dc885309fe) (w 0x25d44ce8c2d0052 0x32bc09e81b701e6 0x97c145828d0492 0x8e41ce8157192e)) (q (w 0x83c0c285df114a 0x1140a2407185a2 0x14541be804d18d2 0x214c4a7800d0176) (w 0x12ec21a842b01de 0x8e4145815700e2 0x6144528c97195e 0xb440b0839d041e))) (q (q (w 0xb52022c2d10656 0x1024022c045027a 0x68c46e8bf480e3 0x1c419488d70177) (w 0x1c616b81b702ca 0x82c3b689c50c89 0x2fd403b84ab02ce 0x14242eb870d02ae)) (q (w 0x28e411281f90476 0x7c0578ded0e9a 0xb5c0db80450e5e 0x3694159407180e2) (w 0x1c430d407781aa 0x2cda038c0450e5e 0x12ec25940f3808a 0x2a742a58d831902)))))) (q (q (q (q (q (w 0x35344bb85d30baa 0x1144338ded0b36 0x106a038c07105a2 0x340461f4139891a) (w 0x8cc397413d904e 0x1bfc2ad8d88841f 0x1d404280790e5e 0x69443a81648517)) (q (w 0xcbe11c832e85ab 0xdf60b281770fb5 0x28e21cec58f0b41 0x2ed45eb44098476) (w 0x124e12f8d131816 0x11b412283110ee5 0x1884405884b05e6 0x245a24accb11966))) (q (q (w 0x554142407780ee 0x1932280c2d1134a 0xb440db871b12ce 0xad212dcc1d04b6) (w 0xb5c5eb82d18036 0xac01484b68a2b 0x53c4dc86208053 0xc8438c87550eba)) (q (w 0x2332015c5ed09c6 0x2384564887909de 0x9a4004889b056e 0x2a60ac80a889c7) (w 0x13be19a85991a61 0x1dfa2cec4470989 0xb4415845cf859e 0xcd41f28b0685a3)))) (q (q (q (w 0x129e25389f08c37 0x187e19c8a43146d 0x19360be82d905a1 0x1a4e04287ed0419) (w 0x2e52038c0710bd9 0x163c2bb46ab8976 0x1c2e2ab8b6a8dbf 0x25ca388c5e51421)) (q (w 0x179c52647178012 0x1a962f286a48bcf 0x2bba29ac6c50a69 0x17a40e246c58ab6) (w 0x1aa62f286a88e33 0x17a293cc2b0a4d 0xcd40c3405f82be 0x15f62be8c7a830f))) (q (q (w 0x129a045c5ed0115 0x287c28744a788ea 0x1c6e0ea8cde8a1f 0x1c9618f85ed0645) (w 0x1d960a8878d0cd6 0xad427d802f12a1 0x1dae286817f05b2 0x186a38cc5a50e31)) (q (w 0xb4c6a5461b8976 0x1dbe047802c85a7 0x41a360c0eb0d81 0x3ce3c285e901e6) (w 0x1d404289c70e5d 0x9d66588274820f 0x58407982d70175 0x143465a8b1a8177))))) (q (q (q (q (w 0x2ec3d1c0f305ae 0x1e9e3f4820a8177 0x7e439785091ab5 0x3cc16b816317e6) (w 0x178c15a47c3844a 0x1344713862a8f8f 0x1f6e07982d70f46 0x1cbc12d8c071b2d)) (q (w 0x3cc16b80c70652 0x5dc3e387da8fc7 0x5943e3c4d10c56 0x2f9411c8c1d114a) (w 0x1c3420480850e5e 0xb5c03887e300f2 0x1e8c3e347db81e6 0xb5c5f98be502ca))) (q (q (w 0x178c71347c781e6 0x29e40118d828bc7 0x15742f1852511b6 0x1ab465a85e106d6) (w 0xb5c15a8bf50b1e 0x28e2292c7a301e6 0x178e07981650176 0xca43e1825d0c89)) (q (w 0x1f6c07982d70bc6 0x36843b6425d8e9a 0xdac4b38d310efa 0x166c52a8abb05a6) (w 0xb5c038825d02c2 0x1f0212ec7db01e6 0x2d7419d84c3087e 0x175c1de801b090e)))) (q (q (q (w 0x7e471088370f96 0x96c0b28ddd173a 0x191434487fd00e2 0x1cbc11281a30416) (w 0xb44063832902ce 0x3cc16b87db04ba 0x8941188ab88037 0x6e00d8dec84bb)) (q (w 0x2be07982d7015d 0xb5c2cd8c2f12ed 0x182c02d45e381e6 0x2541dd83970072) (w 0x36c06b860d0d12 0x974397864519b2 0x68c0b281e117e6 0x1e42f18329044a))) (q (q (w 0x5543868ded078e 0xb5c0b380af0e46 0x142201cc01b01e6 0x10245fa83290482) (w 0xb5c0b1815f17e6 0x59202dc0f30a2a 0x3cc28a805b0a4a 0x16c280872280b7)) (q (w 0xe46f680710036 0xbc2ad8b3a8037 0x58455d82d304be 0x3cc16b82b517ae) (w 0x6c5f287c7005f 0xe428a80711bda 0x28e4079401b81e6 0x5945f985da8073))))))))) (q (q (q (q (q (q (q (q (w 0xb5c54680bb05a6 0x6c59b405b81e6 0x2f940178164812b 0xb5c5f98185008a) (w 0xe402d80bb01e6 0x7a017c01b166e 0x353c395401f8036 0x48400f86fd0e5a)) (q (w 0x259c24384090036 0xc040b281f90bae 0x1784109825b1bba 0xb5c16881a3036e) (w 0x3401780f30072 0x96c6ee8b030312 0x68c0db85e10426 0xe407982d705a2))) (q (q (w 0x11e453b401b805e 0x6c2ae88c10a1e 0xc043e581f90bae 0x84c12d8ddd02ca) (w 0xb440db81a30bc2 0x3cc16b8039005e 0x253c0f785bc8037 0xb5c276862b051a)) (q (w 0x2540228b810036 0x6e079851517ae 0x6c2498b551471 0x3cc04a80451702) (w 0x2540228bec8037 0x6e07982d70036 0x1cca00fc5ed0f61 0xbe3aa8743010a)))) (q (q (q (w 0x12ba01cc59119b9 0x20c45f54045967e 0x2e5c3af8cb300b7 0x173a04ac01b0976) (w 0x10ac0df82b90d5a 0x1c43dd82f50642 0x1f9a057c01b0376 0x2bc18485d70a82)) (q (w 0x20c440586bf0cd6 0x32c465986210f1a 0x6ec31384bb034e 0x25639780950036) (w 0xae42bf88a509a1 0xc841248431044a 0x1f5417987bb0646 0x2f3c25a40af80e2))) (q (q (w 0x19ac05780bb8eaa 0x18843c688311016 0x6c0d38cb11966 0x172a057c0950976) (w 0xdc188824b1542 0x1cdc1e1845708a2 0xde1ac85e50e3a 0x19541888e1d0e41)) (q (w 0x179426384c5006e 0x212c41786a7115a 0x32cc00d86210f1a 0x32c45cb855f0176) (w 0x222c44c40378ebe 0x7e46dd8c9081e7 0x75c44588430322 0x2794006818502f6))))) (q (q (q (q (w 0xfbc2178579109a 0x177c3138379099e 0x3ce0798b8e8323 0xc2c52886550cd9) (w 0xc2c66a87d6834f 0x7be1b38b8e836f 0x87a109c5551311 0x976445825b9922)) (q (w 0x1cda16bc7c90875 0x3743a0431181ba 0x177c1548af286f3 0x1e2433287408553) (w 0x1dc43328736872f 0x1eac36e8397091a 0x1eac3538e1517aa 0x15dc2c08aa717aa))) (q (q (w 0xe5e4f984bb07ce 0x10263758bbd0ea9 0x123470d8bbd0eb9 0x1a9c70a89a10812) (w 0xe5c00d8bd50f56 0xf9c2bb8581154e 0x22b21cbc9f30976 0x11c0a344098246)) (q (w 0x252093c12b024e 0x11e63978095810a 0xde18f84bb006d 0x1a9c34c89df0ded) (w 0x11ac5cb8ca11c2a 0x13fc590817b0322 0x2f543ef83cf085e 0x12ec2ef897f0b46)))) (q (q (q (w 0x2d120c8c269072e 0x3cc59144938bbe 0x2ddc24981650672 0x9a41cb84bb0bbe) (w 0xd1c558843a896b 0x177c2ea83390ae6 0x270439e44ed8c4e 0xddc08c450188ae)) (q (w 0x1cfc3b8877f01ba 0x355c393450f8a02 0x1cbc2808771091e 0x10bc2bb85810a1e) (w 0x13b419987bd0676 0x3c425d85df10ce 0xe5c25a826d04d2 0x10ea0c8ccf10322))) (q (q (w 0x16fa25ac5770b66 0xb7c25a84250ae6 0x177c27a8b211426 0x9a407883d502ca) (w 0x12bc397450184da 0x149627586350a2b 0x149451d8a131265 0x1404214842f0dbe)) (q (w 0x1f7c19c846b0926 0x6441ea89eb02ca 0x9a41cb84bb0bbe 0x1b140d78b008323) (w 0x9244098cda88d7 0x177c27f816701ba 0x1c5403380a28927 0xf041e38dd90dfe)))))) (q (q (q (q (q (w 0x6e407d8cc30e76 0x200c105820d044a 0x1884312884b1022 0x3f46b5420b8e6e) (w 0x82c582814f0e2a 0x12ec24987370516 0x13fc0b382690c4e 0x34c59980070bbe)) (q (w 0x59400e826d072e 0x177c1a584ff0302 0x6060c8884d0e5e 0x1b41e0838d0765) (w 0x366c2a084691076 0x123426085c90eb2 0x11bc34c86e70f0e 0x1db417f80fd06ee))) (q (q (w 0x314c2eb41918efa 0xce42c081908417 0x15e42da883713d6 0x13d46f684bb079e) (w 0x82c2ef857f085e 0x73c07d41918c4e 0x168c0c885df1112 0x6a40b282ff0416)) (q (w 0x15e421784f509fe 0x12ec2ef81810afe 0xeca0c0c3970c4e 0x274c11981f90796) (w 0x4ac59081c9008e 0x1c1a023cdbd17a6 0x1c0438187131002 0x64417389be8323)))) (q (q (q (w 0x87c11282331aee 0x1461b980511046 0xb9c0e4c87b0ed9 0x14402c80870517) (w 0x59400380651642 0x14627f84f50352 0x2143b68e191559 0x3202cc2e71082)) (q (w 0x2104426891300a2 0x15e42da82b3008e 0xe5c4f583390862 0x13fc27a81a902ca) (w 0x6042bf83ef085e 0x1462ef84bb0c4e 0xf3c02880590e5d 0x14625d81810afe))) (q (q (w 0x2143b68cc514dd 0xbc05381451156 0xca4599801d01a6 0x72c0f8800d0e5e) (w 0xe841d383850372 0x1444368bcd06e6 0xacc0238841079e 0xce421885790b6a)) (q (w 0x6a40b2839713d6 0xfbc21784ff09ea 0x12ec31381810afe 0x1b8c3b6401d8bbe) (w 0x1d34379884b0efa 0x292425d83cf10ce 0x6a40b2801d1826 0x15fc21784f509fe))))) (q (q (q (q (w 0x760c086270bbe 0xbe53780850929 0x2eb40a280a3172e 0x12c421854d03f2) (w 0x222444581d106e6 0x28c0ad404790da 0x11e40a28147009a 0x189c0fc81fb175a)) (q (w 0x2143d340518036 0x3f402981fd044a 0x1cbc3138051028a 0x1d32028c47900c6) (w 0x1663b6877d0006 0x142031c48d11fd 0x34c0da804702ce 0x5940c4800d072e))) (q (q (w 0x13fc0c2872f02fe 0x10bc27a83ef04de 0x60400e8249079e 0x11e2ef84bb0c4e) (w 0x154461982ad09d9 0x163c2eb815f0bbe 0x10d415a40518c4e 0x177c27b84ff0b6a)) (q (w 0x10a427585c280cb 0x6d625a84f4828f 0x19415682a7028e 0xad2032c5770bbe) (w 0x5946e4817f0092 0x177c03285a300a2 0x11c2bb801d072e 0x11ac287872e8093)))) (q (q (q (w 0x175a028c86703be 0x16040b280511a06 0x2cfc27f833b0b1e 0x12ec2ef8a0d0672) (w 0x2c5400583970c4e 0x11c2bb81810092 0xcec07d805080cb 0x6a40bd84f503b6)) (q (w 0x13b2028c5df02be 0x1940288165167e 0xe5c31384bb0b1e 0x31400585770b02) (w 0x6040238049162a 0x177c0da4051803a 0x1d45cb803680cb 0x85404b81fc806f))) (q (q (w 0x181433141b5811a 0x37b43a682f103bf 0x32c40ef82f6842b 0x5141e08b970e9a) (w 0x87c0dc81f30766 0x37b431385df036a 0xda0dac4bb071a 0x25b40fd821f028a)) (q (w 0xb7c118832d036a 0x62c31384bb0bbe 0x6d60e580fa806f 0x12ec0c58147006e) (w 0x1d7c42d80ba806f 0x34ec09f8b97042a 0x8741e080990372 0x23403582330766))))))) (q (q (q (q (q (q (w 0x177c5dd85f100ea 0x1ae25d838d0c4e 0x11631384bb0089 0x1cbc022806d0289) (w 0x10b2022c62700d6 0x8ac0428745092a 0x51401880a7172e 0x7c439780930652)) (q (w 0xdcc13383a70372 0x11443680fb036a 0x19401b84f70b6a 0xf544f581650672) (w 0x2fc062805112fe 0x2c54004800b1592 0x92402385770092 0x12ec2ef8181003a))) (q (q (w 0x262200ec3970c4e 0x1d32018c06906d2 0x1cf401bc76d18ba 0x11e6f684bb008b) (w 0x1d62024c4bb03de 0x1e1c3b6874d036e 0xec41d3853680a3 0x37b440f40658bbe)) (q (w 0x177c0af8c370372 0x126024872f003a 0x1a60b281cf008d 0x1a457983670089) (w 0x1266f684bb0092 0x1ae0a28b971c2d 0x254c0e7864d02c9 0x9a44948af3001a)))) (q (q (q (w 0x1724091406d86ce 0x8ac31f8745105e 0x56411f80850136 0x22244458145172e) (w 0x30d40ed80650a82 0x189c2ef80a10426 0x34c00d872f1bda 0x740248c2500da)) (q (w 0x2660dc84bb072e 0x1d1442582750489 0x21404d822b0c7e 0x2e5c0ac83330032) (w 0x5143ba898906e6 0x7cc0fa86e90256 0x2640af81f103a2 0x1cbc31385df0372))) (q (q (w 0x309403680d30036 0x12ec1cb801d0092 0x53c4e587868133 0x5145cb808505ce) (w 0x14e4444804b0a82 0x1b404c8af30a7e 0x12ec2ef872f01a6 0x37b400e83970c4e)) (q (w 0x53a025c049184a 0x1f42036ccb3085a 0x72c12d40999bda 0x35403a888702ca) (w 0x177c04c86c900da 0x12ec02581ef0092 0x29e444812a8133 0x5040ad80310289))))) (q (q (q (q (w 0x189c06980990063 0x177c61280a7072e 0x6c02584bb03de 0x97457940498092) (w 0x1d8c036404b8bbe 0x221c47680750112 0x72c0eb8165001a 0x6c0188b970096)) (q (w 0x177c0f78d33014e 0x34c21286271bda 0xfbc1cb84bb0862 0x12e02485810aee) (w 0x12ec0ed82f900d5 0x26a035cded0c4e 0x385411f86b10c8e 0x6c0188b9702b2))) (q (q (w 0xd9c444888b1a66 0x6e4476806500d6 0x30dc05081650426 0x10942bc8ded0bbe) (w 0xfbc1cb84bb01a6 0x1604025872f0aee 0x1b2032c6270092 0x36dc335878d010a)) (q (w 0x6c0dd82b90062 0x22240c78d33056a 0x742ef800706ce 0x12ec21880d31bda) (w 0x1cbc2bb83ef072e 0x189c02485810096 0xba018c06502be 0xccc5cb81590032)))) (q (q (q (w 0x1dd44c4814506e6 0x7cc6de86e90036 0x73c03481f503e2 0x57c0188af3001a) (w 0x34c025872f00ca 0x15dc12483cf07de 0x177c02485810af2 0x661cb86270976)) (q (w 0xbe1f7826d0afd 0x142018c1a312b5 0x12e3978049810a 0x4aa032c1270281) (w 0x10c42bf4069809a 0x1a4c397406b855a 0x1a2036c1830372 0x2c04640699592))) (q (q (w 0x2fc60640998012 0x2fa43b9409b81a6 0x29e496873c8143 0x1cbc39e80dd0f2d) (w 0x2e41fc833081f7 0x19ec483846d06b2 0xddc4b7848d0d4a 0x1ff43be87870eda)) (q (w 0x37b437987cf1096 0x6425d84190abe 0x1d4c62e87408033 0x1752095c773024f) (w 0x2faa09fc0190c4e 0xc41be872f09b2 0x5060af801b0bbe 0x1b220a3c01b0799)))))) (q (q (q (q (q (w 0x8dc0ad8bfb0fa2 0x3540a3872f06fa 0x6431385df0282 0x57c00d80710976) (w 0x2520a0c3970136 0x63c04d8dbd028a 0xe5c2ef821f0e5e 0x7e40fd896d003a)) (q (w 0x50431381650bae 0x2ba04ac4bb0032 0x7ec1cb809b028a 0x50431381650bae) (w 0x12ec03480750032 0x1a404a8c2680d3 0x189c68d81650036 0x1cba034c0190282))) (q (q (w 0x3540358c21028e 0x5942eb81f900d2 0x6431385df0282 0x12ec433804480d3) (w 0x64699858f00d7 0x8b4398406980d2 0x26e2478678812b 0x1cbc03a80d5110d)) (q (w 0x1d346aa87c51276 0x15340b288670eda 0x29742ef84bb1312 0x64034862700d6) (w 0x1a600c86271a36 0x64057c6271a35 0x51e0428abe8283 0x1a401784bb1bf1)))) (q (q (q (w 0x3f42f680a68303 0x1e4c3d2418f85fe 0x1dba0dacd770f0a 0x6b611a81a3035a) (w 0x6b419482b90369 0x340c788d102aa 0x1a401781811076 0x160421784310282)) (q (w 0x12da0c0c13f0ae6 0x4fc2b981810f6a 0xce209fc0690862 0x33d20c0c35d0756) (w 0x764154418f8bbe 0x1c1a883330aa6 0x60405181b4835b 0x16040a083970c4e))) (q (q (w 0xec400c82b90aee 0x1f7c1a480250672 0x12ec00e8397035a 0x6d20c0c0690afe) (w 0x1c520dacc3f02aa 0x103c48587371bce 0xdc41e083cb013a 0xc040ee854b0672)) (q (w 0xe5c3138867036a 0xae403484bb0032 0x50417088d101aa 0x15fc12485df175e) (w 0x15dc03488fb0b02 0xbc07881810876 0x60421d806911f6 0x175c0c0843b1516))))) (q (q (q (q (w 0x6ac0d281b30362 0x57c01780190c4e 0x276034813f11f6 0xa0439781470e79) (w 0x9242ef83290442 0x9c04e81410afe 0x4fc47d80f10042 0x21720c0c069005e)) (q (w 0x29a20dac5ed0502 0x74639780d50282 0x8940e88bc30369 0x3c401380210302) (w 0x1a409f88fb005e 0x89442e40218282 0x6b43ef802502f2 0x17b42eb85df02be))) (q (q (w 0x643138bf10502 0x1a447d857f0976 0x10ec04e801d0282 0x1eb2012c13f0042) (w 0xa04370873f08ae 0x28544a240278bda 0x12ec1cb82a90a96 0x189c00c85d700d2)) (q (w 0x26441e48300805f 0xca443381ad010a 0x1cbc2eb802f004e 0x6431384bb004a) (w 0x16042bf824902be 0x50403488fb0aee 0x8421d809d003a 0xccc2a94021827e)))) (q (q (q (w 0x12ec2ef80f308be 0x57c0a08069072e 0x189c00c85d70042 0x219c3d68784804b) (w 0x1f3431b402f8502 0x1de406e8640813b 0x23c0aa809d0e7e 0xae40d2802d00ea)) (q (w 0x251401788d10652 0x12ec2a982a90372 0x10a4215844102be 0x23ec2bb85810492) (w 0x642eb801d00d2 0x10942bf872f0c4e 0x9422f836d0666 0x760108141072e))) (q (q (w 0x1e8433586d90eb1 0x1d40478209047a 0xaa40dc8945005a 0x1cbc0af88670aa6) (w 0xdb400e81a3044a 0x175c012845f0666 0x10ac214857f11f6 0xe5c3138021084a)) (q (w 0x50403484bb0032 0x8657e8164803b 0xca42ea8581004d 0x96124826905c6) (w 0x84012820b02c9 0x640348141003a 0x2f5405340198c4e 0x642b885d504d2)))))))) (q (q (q (q (q (w 0x7618080fd0c4e 0x1bbc418898f1b31 0x8cc6bb85ed0f9e 0x177c5ad8a1302ca) (w 0x15c42ea81650976 0xc0407e86270032 0xb7c67e85be8043 0x10ac214802c804b)) (q (w 0x2bd4463808f0066 0xe24631800d0666 0x9e18084bb00aa 0x16ec463836105ad) (w 0x37b4013854f1486 0x177c267818d004a 0x9a4136857502ca 0x84397801d0baa))) (q (q (w 0x7631380190ae2 0x1e1c3b6848d0a25 0x1cbc00e84bb010a 0x175418080fd0042) (w 0x7631380190ae2 0x863d8867b0dd5 0x59400e81c701f5 0x642b885d504d2)) (q (w 0x594539801d8c4e 0x377405287a8804b 0xbf404981b903e6 0x3f439781591076) (w 0x7417f84bb1b6a 0x59400e86af02ca 0x1afc61d876c804f 0x53450b86211b9e)))) (q (q (q (w 0x10ec1d980d50782 0x142c2b785910672 0x132c31389330b7e 0xbe25d85ed09a2) (w 0x1ac40b386471a69 0xf042d984c909fa 0x290c21283b30af6 0x1cbc16f802f0882)) (q (w 0x6e40e381f503e6 0x2b3c1c682fd0696 0x177c2f680271066 0x82c25d82ff01fa) (w 0x13443138165003a 0x15ea013c019004a 0x1efa017c5b7084a 0x4941f3850b15ea))) (q (q (w 0x189c07a857b0b76 0x20ec1c684d105fe 0xbf40f981f50976 0x296a019c837005e) (w 0x177c21d84fd1136 0x1a9c3428a7a80d3 0xecc5cb83c1098e 0xd1c1a58339159e)) (q (w 0x16442da80690676 0x37b401780330ade 0xbf41c681f503e6 0x284c41b872f1076) (w 0x12ec17f85df004e 0x189c0b2801d0416 0x9e00c802509a2 0x9c5ea86af17ed))))) (q (q (q (q (w 0x7410582ff01fa 0x1452013c62702ca 0x9c6b48acf027a 0x7410584bb05fe) (w 0x94268862702ca 0x1fbc398401d8032 0x963e787c51062 0x6c013c01d008d)) (q (w 0x346c0fc8302805f 0x189c00d802f0bae 0x1e4028402f82ca 0x8941198d770322) (w 0x11e16085e68067 0x1d62028cd770321 0x1cfa034c4570bd6 0x1a43a8877118ba))) (q (q (w 0x9c68d82810bda 0x12ec313801d005e 0x13444528d74804f 0x175c2f6854d03f2) (w 0x17542b882b301aa 0x1a63138d1b117e 0x23e11281a70f0d 0x1234119898700a1)) (q (w 0x23c0dd875d0e5e 0x177c1128d3f06e6 0x83c38340518bda 0x53c4c78085020e) (w 0x194412b8cd2811f 0x17bc2fd8adf0c76 0x894083815101b6 0x43428b81e10bbe)))) (q (q (q (w 0x277418588090212 0x1dcc3a38755011e 0x20c43d5866b0bbe 0x17b42ee86070f9e) (w 0x1f140288106811f 0x23c3a685ed0bbe 0x12ec03482970abe 0x2114397405189a2)) (q (w 0x6dc1128075010a 0x23e2ef876d034e 0x6140198d0f1c39 0x1d543ab872f0222) (w 0x23e2ef808f0376 0x6e408a82b90fed 0xcc027821d1176 0xce25d85df030a))) (q (w 0x1d5401980590e5d 0x12ec2af808f091a 0x133c3a684d7052e 0x9c03480510f0e) (w 0x640b2801d005e 0x3b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458333921665899053891631),(2,220453289410566),(8,6491079259500535909039779680010250),(12,1094498969232007348),(13,1581239),(14,1094497319427408040),(15,12885622864),(16,1117015311725338704),(17,133605495619799),(18,837769594839719950),(20,1094484123408851079),(21,41875611032558429487893728408874729486),(24,100617193595030),(27,119859250724919),(28,75264598429080764441837767),(30,316944991036607071517747134482),(34,119859251167360),(35,11806479223652350386231),(36,9298253507718718898223),(37,9298253507718718898350),(39,1071953480082833547),(45,2351296),(47,6494033124651959435403),(49,563016479982231612),(50,66498963696978244131782802),(53,1117015317564309686),(54,56524034377049644737814566),(56,14966775937),(59,6789226048229694988314),(69,1441290432109838384),(72,14362787991),(74,9150449853955188408377),(76,9866182799),(77,70374851567645),(79,69521425977625283500105928),(80,1135035763588563019),(84,62871226962404327608647816),(86,106114617417873),(87,1139547611231674583),(93,8634058116778422697998),(96,116562393989269),(99,12550856879),(103,8458220421365819853772541380501530),(123,139103993290957),(127,1842129481448529934),(128,224851671531530),(140,40686628233238),(145,1135026965348057115),(147,9297996782744454004827),(148,2629943),(149,9298140900135177027708),(155,4685689757393953524971057843757082),(156,576529477887778875),(161,6899906536868590977174),(163,30790016974895),(165,3800425643781877055505),(169,70370489188366),(174,222104838832168),(180,38690238179429178918953002),(182,213858702778378),(185,10847144907794660253719),(195,1035949974918717653),(199,601706263607026853846904520849),(201,12550856750),(204,108816532174561988473061446),(206,67103500542408130997485714),(211,8965680619808405020720),(219,8965680619808405020686),(221,1004408282301333551),(225,17531121683048928624328710),(226,9150621010532305518720),(228,128657491361818),(242,15975456864322124636174),(245,47189460052425859839010432891090083866),(251,9187455941986816770182),(257,1094498968963309715),(258,130845172359183),(261,1139531664554606765),(264,4722848400468722704410),(267,3408064),(277,105562780344367),(288,1067450430144184464),(289,12886327447),(291,864790646137094288),(296,17833685210871661313736710),(300,34456525915544701768908806),(316,34456489031063754745643026),(319,227076599054383),(320,136352328237113),(322,869295895300391056),(325,128657491706000),(349,35738087776304),(353,11437526317883373985814),(360,1121499123901980838),(361,9335174024060367970472),(362,842274846687944858),(368,136352328261814),(370,136351858475181),(371,14631256091),(374,91276150149420264703877134),(381,9335169527061232951468),(390,193522167414857),(391,136902151151776),(392,119858981978135),(407,869295894897623185),(408,34457559077345613054541842),(414,8043356945616863060055),(433,497712046973484638866670493838),(439,1094495120471548039),(442,104576326562183575138156550),(444,138550679928855),(446,589330187723301519778324537516),(462,1139547611231764657),(468,842269349062525062),(471,8670938089180433309847),(488,27506272503542194532073478),(489,34759827421229969580310534),(492,3473536),(493,15385679000908801253435),(494,1058470171944280203),(505,121510397894811),(506,67103463356140921245327382),(513,30790016950310),(515,58337496888945382551404692),(516,104581381609640745281486940),(518,1103514964244193426),(521,990911227583766667),(525,576511335945920571),(529,1932092074401251350),(561,8590680151),(562,1058442681200550027),(569,9335110969819709972653),(572,601709589481358502468903092380),(588,599232500440088165882096926854),(590,224306613780509),(592,37480131907821365445066780),(593,139103053766856),(595,76473487310172899324944534),(599,1135035763588825135),(600,1117019163639423023),(603,1094477526070509718),(608,1711436585662898236),(621,1139544862184284331),(622,13208386729564038815782),(624,131407344902371),(625,1094506113641406611),(627,12987642871351694459008),(631,139104932815061),(632,1071953479747092526),(641,1139544310817661106),(642,13208413748962376736809),(644,139104933011692),(648,1932092624492609558),(652,19194314778),(653,1116998269093503040),(656,1630433370859986986),(659,1058470169796796589),(660,562999986703753245),(663,15906463915),(664,9150584977888942637206),(665,34456525915544701768949770),(666,1094477526070386822),(675,4021867631414115401768),(676,4575283464424284061736),(689,940873120095320660024565923891),(702,8966135554849025515698),(705,138554706436213),(709,36272091640008663909163026),(710,7627107077052457967525339045756980),(718,1585337445699518551),(719,1035937327380496551),(720,139104597393585),(750,3539072),(755,1441220604597854264),(757,9335043359741414219832),(758,1572993),(759,213856219643910),(760,71939720181062681064751242),(761,216055242899462),(762,218254266155014),(763,213308745809960),(764,34456636623030742931537938),(765,222652312666118),(766,224851335921670),(767,224853617901608),(768,3449143),(769,216198623187353617),(771,3547451),(772,3121439),(775,3449113),(776,160950038792278780000107315206),(777,3547417),(778,27202970889757340920266758),(779,3318043),(780,3416349),(781,1139531116678127770),(782,3547421),(783,75263823593769874975285383),(787,133605629862103),(788,3547423),(790,10134487054),(791,3186983),(792,213310893555784),(793,3219821),(795,544999332760977464),(798,38688024574640084908064782),(801,48384350666766),(803,3547439),(805,1918682085339255078928),(809,3350835),(810,15385679000908801212475),(812,43985162911758),(814,3547447),(815,576496490458308634),(816,576493741612089370),(820,9335169514413695025309),(823,3088705),(824,38688024574640084908032014),(826,3547457),(827,222656742391880),(829,8389353552),(830,1139531660124684353),(831,224306009833544),(834,3383631),(835,43985431379982),(836,3514703),(838,106115221495953),(842,3514711),(844,3383643),(845,414381199000559638),(846,105563585749051),(847,3514715),(849,100957481266341228285886534),(850,193522435842136),(852,563013731203350588),(853,1094495670428688586),(854,1139547611231617208),(857,3449191),(858,3481959),(862,1121529912375287977),(863,3416427),(864,1540287703248683063),(867,224851335962634),(868,1288149352678916118),(869,307042076919304344603996602374),(870,9335174031210683580598),(871,869292046204280988),(872,3416435),(873,3449203),(876,11807033199945849511984),(877,10552672637127211581527),(879,1139547611231699154),(881,1558304301049856059),(882,11806492703664504242205),(885,136354407858265),(887,8590688336),(888,576519582350270546),(889,3408000),(890,3440768),(892,576509136654090262),(893,36573880323514957748928556),(900,1053964373293752467),(901,1094503917638443174),(903,576496490122706958),(904,193522435817501),(907,1035948325248360595),(908,1035949972367917177),(909,76473487184054515156770987),(914,175926223011888),(922,14362787863),(935,73148793777319922036564137),(941,69521130654015936266649614),(946,292766964349321230),(949,1121523315976364201),(965,1094495120471548102),(966,3383583),(967,2629919),(968,70373106745392),(969,2031705),(970,157236270161942),(972,4722659247634971279374),(973,12550815771),(974,3449209),(975,1094503917571219657),(978,544999332492476472),(981,3383424),(982,576527280542253112),(983,1135043461780275256),(984,8590655568),(985,4722884455657577693222),(987,100617260703894),(988,576527279736946744),(989,1059731987519132603201716969498),(992,1753177),(994,70374851567630),(998,14631010397),(999,3506304),(1000,2351232),(1001,216198623455789070),(1004,92919940562998),(1006,70376865062992),(1007,1094477525801844870),(1008,11437526296992653131814),(1010,1062978716488294539),(1013,157242713587726),(1015,19193585678),(1016,837771247731761298),(1017,139104596893867),(1018,8191327264458147324086),(1020,1044962122311065775),(1021,1139547611231568050),(1022,3514721),(1023,2892097),(1025,3481935),(1026,31133049948863736691679246),(1027,9335142493365686681770),(1028,1441222253865295925),(1029,3416379),(1030,3099395317540793450536),(1031,136351924846650),(1034,75264561364439886183399594),(1035,3449175),(1036,576509136183967766),(1037,396364600662482970),(1038,391843957598208026),(1040,1094503917571096746),(1042,106114617548960),(1043,1040432131183337622),(1044,9335052420824927125704),(1045,1116992769119412278),(1046,1117010367546597430),(1047,3416445),(1048,3514655),(1050,1121530459983323305),(1051,869297544769192109),(1052,128105185681580),(1055,75264561364439886183399599),(1056,1139547611231699122),(1059,576511335207616526),(1060,1396163716999209010),(1061,3416411),(1063,1139547611231748312),(1067,136351656714294),(1068,1040432130981970062),(1069,1134992872366907451),(1071,136354877939814),(1072,8781492448984833335435),(1073,1035930179346415643),(1074,8590114830),(1075,2031745),(1080,8634076146023963771018),(1081,8486484158686758821927),(1082,102816753819802),(1083,16624574905800796888285198),(1084,16040878255),(1086,113643749955256794804297784),(1087,1711436585663037469),(1088,11142315338119445266446),(1089,828762947891413043),(1090,1441222253865304119),(1092,1071985919098314891),(1094,16980344949),(1095,8191340775256492564627),(1097,139102986346675),(1098,100953497265085985509793806),(1099,3481963),(1101,12550594707),(1103,102816619380883),(1104,8006792252681929171110),(1105,562985691509047338),(1107,1139547609688015048),(1108,7416487435123968778406),(1111,8486502191235264069775),(1112,8486502191235264069766),(1113,1094495120404332698),(1114,999917328870465671),(1115,121510599164104),(1116,999919527894032538),(1118,15717659162145441464860687),(1120,1090000867967975594),(1121,13872528070710125060152),(1122,27381145676),(1123,1121530463070650568),(1124,1121515067424448672),(1127,8486326530506415587462),(1128,1116998822675251360),(1129,7261870236196289693586831184281622),(1130,1094477526070542490),(1132,68727262109756),(1133,1139547611231781084),(1134,9335174031210347634857),(1136,133603213631642),(1137,8966117539351138853014),(1138,9335110969269954388122),(1139,126456051392551),(1140,8966135555399117086874),(1141,1121530462063894697),(1142,136905573990569),(1143,999917328870744214),(1144,10552672637127211581454),(1145,118209782145162),(1146,1121523314097250473),(1147,23623311433),(1148,19193847834),(1150,481935743770910742),(1152,8590688344),(1153,576511335945879578),(1154,1053945129088696492),(1156,8634076146574324023435),(1157,252231819058135054),(1158,1441220604597829661),(1160,13356179593),(1163,8590147606),(1164,576509136183967758),(1165,70374649970705),(1166,157234122432534),(1167,5839044634),(1168,7933050323380293140618),(1169,1558314196654440474),(1170,4722780864069048614938),(1171,8590319642),(1173,252231819058167830),(1175,8929174493463661822102),(1176,66524816007216),(1179,576493741612023834),(1180,111834936590392112474538034),(1181,70374851567638),(1182,576517383058546710),(1183,69521204589670402100478086),(1184,576529479565672540),(1185,576509136654090295),(1187,576493191252230170),(1188,576491542320398358),(1189,576527278595825714),(1190,999917878962176135),(1191,1121515066753458342),(1192,1121523865061089449),(1195,157236001693722),(1196,37481017459623294560436276),(1198,968376736571383955),(1200,1072111387911986405949902807054),(1201,1121529913046130869),(1202,139104597221587),(1203,15772475614),(1204,599233709365912283561411625098),(1206,130304208887976),(1207,193522637168717),(1208,11585037213481465954351),(1212,1121529911972389045),(1213,1558296054712582203),(1214,131407546204387),(1215,9298276039463033012434),(1216,4908912643605091443856000754811030),(1218,8389353560),(1223,19193348113),(1224,1053939631262097546),(1227,193519952724033),(1228,14161502355),(1229,70373106745400),(1232,1135043460169924701),(1233,19193315345),(1235,40686628061198),(1236,19194626095),(1238,1842129483595890698),(1239,1842040971433844776),(1240,3210111812980367835146),(1241,70373106712624),(1243,186368428949510),(1245,29058318350),(1249,12953452601),(1252,8523395679382683443335),(1254,4243016880121228509206),(1255,9298230999068712870090),(1258,7707632599820903803464735663988808),(1259,3874275662226906292268),(1260,157240565358647),(1261,999917878961135639),(1262,68723839295536),(1264,139103053611165),(1265,576519582752784426),(1267,73148203422957272563351750),(1268,1639370194860736573),(1270,12619077197077225750535),(1271,8781690634857772146863),(1276,183624683593798),(1277,4243142982560129671197),(1278,38687876996188294187540502),(1279,224851671465990),(1280,157235599204378),(1281,15827824379233628250182),(1283,999917878961684551),(1284,14020966716625669070901),(1285,8966104026352293486731),(1286,1071983720075436198),(1287,120409074057373),(1289,1071962826737049773),(1291,576511335207223318),(1292,1396214294534086678),(1293,1950157048700657686),(1297,1558295504352788539),(1298,1540287703315832914),(1299,8633918497494803005611),(1300,129205167038618),(1301,999920078253408331),(1304,1094477526137757862),(1305,121510733349021),(1307,8191327264457543311495),(1309,71939646596776408078729384),(1310,8929061901822569136274),(1311,9187519002281500024982),(1312,1540294300318351379),(1313,136903762043084),(1314,8523395679932774801543),(1317,1139541013624946888),(1319,8966117539901095518355),(1320,1441220604597854256),(1321,5050894465311299362994449282572462),(1322,1139547610493149365),(1323,122114716190322909394829382),(1324,139104932823221),(1327,1089973926376145066),(1328,576524531696156754),(1330,968376736504135827),(1331,1121529912375042229),(1333,842273746907775115),(1334,10402922518),(1338,12765664862997775466522),(1339,121510666264714),(1342,19193585690),(1343,1067475172176052429),(1344,9335174031209609765079),(1345,73450730043780507719344328),(1347,1121529911972421813),(1349,100065692762251),(1350,9335174031210347692209),(1351,131407344877615),(1352,139104597401773),(1353,8191340768109532520602),(1354,9335169523761758757043),(1356,121510666248348),(1357,157236001693710),(1358,106115221397649),(1360,36272091640008665385730100),(1361,121510599155912),(1362,8966117537701804040339),(1364,1288079527045980215),(1365,1094477525197996179),(1367,1089990971155439762),(1369,9335169527061232910508),(1370,12618090910408166268950),(1371,12618090910408166268998),(1373,1139547609419415733),(1374,139104932954293),(1375,30790016974862),(1376,139104530170037),(1377,1950089428668301334),(1378,1094492919300546707),(1380,133605830647955),(1382,9150625516330956480680),(1383,102814874558598),(1384,224306345467980),(1385,102816082509963),(1386,13355960682153648021546),(1388,224854087524358),(1389,1441220608355999797),(1391,1747432393037717551),(1392,222657211752454),(1393,1819489987075645487),(1394,120409073991837),(1395,8929061902373466005673),(1396,1089973926577488042),(1397,129205167055002),(1398,1094503917571219669),(1400,133603213615274),(1403,133603213394067),(1404,3506241),(1405,8597119583838905966732),(1407,1121529913046163637),(1408,1040428282691272873),(1409,12550750355),(1412,16912711773),(1413,1103514961828012178),(1415,8523382168583801094294),(1416,1094495120403939478),(1417,98416425255046),(1419,102262299353139),(1420,1094498968963571890),(1422,73450582456316567458594962),(1423,1040432681274695830),(1427,1139544860774793372),(1428,111829918476942290041921591),(1429,576524531696025650),(1430,576487143736950822),(1431,11437499272096421175334),(1432,1049460773398061206),(1436,1089992620221554834),(1438,15503966254),(1439,139102986543277),(1441,1414190210337841178),(1443,8590385166),(1444,1504258906229702670),(1445,193528878596176),(1446,8590319638),(1447,12483526683),(1450,106114953126063),(1451,8818534579561804955823),(1452,1071959527463968938),(1454,133055739748507),(1456,1139547061408858292),(1457,28789915670),(1458,1441220608355999803),(1459,8781690634858845749382),(1460,8966189605742276296870),(1463,995415378779332754),(1464,9335151482422194176171),(1465,139104597393580),(1468,102816753819818),(1469,1099011915781652655),(1470,136349911556124),(1472,15503966383),(1475,1504261105521393678),(1476,73450730043779953600913542),(1477,968374537145409671),(1478,136902151184556),(1479,8670987648018593210506),(1480,1058473471284658342),(1481,8929066406522781909138),(1483,138553096110173),(1485,8486321992267675230262),(1487,9334921798841600958624),(1488,11677990967),(1491,9335146993666779160754),(1492,8191327264458147283090),(1493,8781442908838773792903),(1496,1004399485672153223),(1497,157240296693789),(1500,8670969634721742692491),(1503,8781708621217057087630),(1506,136902151110825),(1507,1121530463204679849),(1508,1558304301117038618),(1509,8191345281055680061597),(1511,981890282352779328),(1512,896345062188278992540824723503),(1516,4362526768),(1517,1116994968142667834),(1518,9335052420824926757018),(1519,8966104026351018393747),(1520,71937986182618902122774670),(1521,134704335896755),(1522,15772401839),(1523,16644751449),(1525,3506368),(1527,8597218688323234226386),(1529,106115221545133),(1534,1504330924509675534),(1535,9187478466036227449016),(1537,8634098642579275219111),(1539,106114953126033),(1540,576510785988304918),(1543,175926223011896),(1544,1116998822675218605),(1546,73146875099735434166681735),(1547,102265051635847),(1548,102266795671575),(1551,138548129792081),(1552,71939831077705953421156518),(1563,9298230999068712468650),(1564,1425423),(1565,1630361895557619754),(1566,981863892194385942),(1568,8781442908838572515472),(1569,121506840666256),(1570,102816619405459),(1572,102816283811987),(1573,1932094823784398907),(1576,26391433527318),(1582,70374851567671),(1583,94011465785366),(1584,136902151102633),(1586,129205167063215),(1587,1558374128561127483),(1589,8191345281055143190685),(1592,73448995856160250357997706),(1594,12765561280205943169039),(1596,76473708729656273563730091),(1598,70730720759141332610760839),(1599,23624351836),(1603,1089987120515678387),(1609,999919527893614667),(1610,968375087236792467),(1611,1040432681274720431),(1612,247724370938871822),(1614,11437499272096421175318),(1617,70373710807054),(1618,1094495120404078731),(1619,842274847291605014),(1620,70374851567633),(1624,119857236893723),(1626,1139547611231748280),(1627,1139547610560561337),(1628,1135043461982617653),(1629,991324),(1630,8120893520),(1631,76473745411448850015985837),(1632,117660226895895),(1635,16040943662),(1636,23689814038),(1637,183623408468015),(1638,102266997989527),(1639,157234122645533),(1640,1139544311555645621),(1643,1819518574713471015),(1645,19193520150),(1648,222654258888719),(1649,1139547061408858297),(1651,252231818252861462),(1652,1089973926376087722),(1653,9150657044280012767271),(1654,14315218372491477352488),(1655,222659493994568),(1656,2031708),(1657,8120705084),(1659,224308761436232),(1660,1139544310750339253),(1661,6863017558368784269427),(1663,11289920815357093109783),(1666,157236270129181),(1667,1914089222441812010),(1668,414381199000289302),(1669,213858971246598),(1670,8590688273),(1672,4827792911429812183138106617438374),(1673,1121529912375124149),(1674,8389263389),(1675,4362567736),(1676,1558295504352665629),(1677,139104933011676),(1678,4722884429816101527578),(1680,235849204031517),(1681,157233853874183),(1682,101716906614955),(1683,19193585711),(1684,767614100285683728870908674075),(1685,2176950012070290743302),(1686,4362567735),(1687,9335174031210683621558),(1692,1089998668676251814),(1693,106114953076896),(1694,68727597441083),(1696,6368958884011645846577117779017768),(1697,4362567728),(1699,139104060121269),(1702,139104932937909),(1704,4722884455657577725994),(1705,157236270161967),(1707,1094477525533565062),(1711,299615947176828843780154654738),(1714,157233317068817),(1716,8966158069546815512711),(1718,981890280272298048),(1721,3320675157441081655311),(1723,1179729),(1724,9335115473419337425074),(1729,1121530462466654392),(1734,12214525975),(1735,19193847855),(1736,1094477526070435974),(1737,8781474434036165386382),(1739,9664061455),(1741,138548934615101),(1744,58829979230222),(1748,4722848401019082498074),(1752,15384998938672699645978),(1753,70374851715098),(1754,119857237680263),(1755,11807051200050707832888),(1759,837769592356388891),(1760,8671014676765061988487),(1761,842274297670418578),(1763,1067482319538315442),(1766,139104060399773),(1772,190222692999197),(1774,98967926169768),(1775,157234122432526),(1776,136351924822074),(1782,2064513),(1783,128655343083563),(1788,981887535050621074),(1793,15435751495),(1799,1139547609419407541),(1802,193530690535516),(1803,16644046940),(1804,16912195675),(1805,138555109113945),(1807,14967038042),(1820,9298276039463033053394),(1828,66498041350774506225090708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539801 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x364c4798c71056d 0x9e00e85df02ee 0xbe11b85df1755 0x117a019c8a906a1) (w 0xb84019843b1142 0x16543168237005e 0x14b403a88db0ba2 0x189c2ef821d0442)) (q (w 0xfbc01384cf0bda 0x119400c802f001a 0x1aa019c01d046e 0xcc0d481a5196a) (w 0x7411b8465004e 0xce00e823718ca 0x1460ea8acf1555 0x366c63286550e99))) (q (q (w 0x11202cc7590f0e 0x1db410b805900a2 0x3401385ed0976 0x7411b8465005e) (w 0x116435e40278066 0xbc4758a4a805f 0x74313858f11b6 0x1c0c6548742805f)) (q (w 0x1db2019c5ed0eaa 0x1c342f6874d1952 0x175c2b8852d05fa 0x6431384bb0baa) (w 0x35b43ae4045804e 0x1db433d878680a3 0x9c6bb84bb008a 0x1ec40108e1a804f)))) (q (q (q (w 0x1bac0db8e1a8043 0x17b45a3873c808b 0x166013872f010a 0x189c3c287930cf9) (w 0x9c39780590376 0x9c1214069805e 0x23e02c801d0f6e 0x1a404782690091)) (q (w 0x12ec013872f00b2 0x1262ea8048804f 0x12dc2b8837d0e5e 0x12ec2ef8031056e) (w 0x13440bf815f0c4e 0xc600e8019004e 0x28c439785710091 0x6bc0d9804f0562))) (q (q (w 0xc421a88f309fa 0x189c25d85df02fe 0x6401384d1003a 0x1cec00187308063) (w 0x10a42e140038e6e 0xda024c50d11ea 0xc425d873d0bda 0x7e6bb801e806f)) (q (w 0x17b467889b3179d 0x6bc63e8d570502 0xdc01884bb044a 0x7401384d102f6) (w 0x175401040598032 0xd2c5d8843b0ade 0x1640278221011a 0x17b431385df1aee))))) (q (q (q (q (w 0x7401384d102f6 0x20c43f540598032 0x63c11080750f9e 0xdc2f685df046e) (w 0x7401384d102f6 0x110400f40698032 0xaa00fc06900b2 0xbfc05d80fd1b36)) (q (w 0x143442782b90976 0x5ec0248be100ea 0x23b42b880370bbe 0x9c26888f50852) (w 0x355c00c801f003a 0x7c2868c7d006e 0x9c268801d02f6 0x924482401f8032))) (q (q (w 0x180461d8201053a 0xafc31086230d7e 0x1cf44d480dd0e1e 0x12ec3ac876d0efa) (w 0x17b400e815f0996 0x1cbc01b8019004e 0x1cbc0428031003e 0x15c4482401f803e)) (q (w 0x300c68840278baa 0xae0af85df09a2 0x7c00d802f00d5 0x175c2b88dc6805f) (w 0x64313802f0baa 0x355c3e68cf0805f 0x2c041948c7918fa 0x9c2c782351806)))) (q (q (q (w 0x57c31384bb0baa 0x134400f801b003a 0xaa013c019005e 0x219c5d0402b846a) (w 0x14342c78bc68063 0xac39780030062 0xbc26884d7004e 0x7400c84bb0abe)) (q (w 0x35da001c01f0036 0xb7424686ef0d1a 0x37b400f848d1c2e 0x1cba00cc01d0006) (w 0x643c3401d98c2 0xe00184bb0eda 0x209c14884310af5 0x66001825f192e))) (q (q (w 0x2524432810f0a65 0x7e06e8c5d122e 0x9e2f280af0f0d 0x9c015c5d50f11) (w 0x9e2f485e50c4e 0xbe2c985970f11 0xc2f285e9004e 0x1c4c0aa8728804f)) (q (w 0x48c06e891b1812 0x11042128a870656 0x344c16d87730e82 0x9c00184bb015e) (w 0x157c162801e8063 0x17543a0877304ee 0x189c25d80310056 0x2e5a00fc0270006)))))) (q (q (q (q (q (w 0x1e9431b8c1f02aa 0x1d041958e1b058a 0x164c1488597005e 0xc25d801f0b02) (w 0x115c4c2876c803f 0x55461e402b8f0a 0x24041888747172e 0x1094543832b130a)) (q (w 0xac68982db0882 0x171401380030976 0x4a42f3401f803e 0x1dcc3a382bf053a) (w 0x12ec39b87550622 0x1d041ed8730804f 0x1f12017c7e10057 0x144246803198ea))) (q (q (w 0xde2f6875d0e86 0xbc3c483db0ea1 0x1bd44258601006e 0x4aa017c5ed042e) (w 0xbc2df8441130a 0x7c2f684bb004e 0xa3412486271582 0x9e001828904c6)) (q (w 0xbe10b884b006d 0x19ac01282050db1 0x69c3a840258f56 0x16fc01240379262) (w 0x17b42ef89850882 0xbc013828d0512 0x189c0018ac104c6 0xaea012c4bb003e)))) (q (q (q (w 0x943a988f1040a 0x98c01780270bbe 0x12ec31380031582 0x7c2f687cf1062) (w 0x98c01782170056 0x7c31380031582 0xc2c69640258976 0x1cdc3aa87730e8e)) (q (w 0x2b0400f84bb004a 0x9600182630c4e 0x53c1da89230621 0x9c2368772804f) (w 0x53c48b86ef076a 0xc42013c7cf1062 0x212c01389171c32 0x9417f80fd042e))) (q (q (w 0xc560801f0bda 0x49a013c4bb0c4e 0x7c2f68027091a 0xae31380031582) (w 0x1dcc3a3830b1109 0x2b042f687370eaa 0x12ec001801f0c4e 0xb9c481402f804e)) (q (w 0x275a024c57b079e 0x113c2d681ed0df6 0x1d444b785c9006e 0x1d0c3988753012a) (w 0x16042c980310bda 0x1eac36e86a704ee 0x17b448086ef06b2 0x19ac017802b0092))))) (q (q (q (q (w 0x85c3d5884b105e 0x189c56080250bda 0x9c25d8003003e 0x50c0368d90803f) (w 0xadc0b3816302c2 0xc00f825f0862 0x18a42f388f0804b 0x11426286b10cea)) (q (w 0xc943ff8e14804f 0x2e2c0068465044a 0x203c01380850e5e 0x15e426882b907de) (w 0x10c415982910baa 0x1094533862704be 0x12ec00f80710006 0x1eb42e38786804f))) (q (q (w 0x268468b8021097e 0xa442ea82b9004e 0x189c12f84310566 0x1c4001842514ce) (w 0x1d72010c4bb003e 0x12ec01087550a36 0x17542128a670036 0x97c21882b30522)) (q (w 0x863138003003e 0x12ec01080190095 0xa4431385d50036 0x7c12f84310566) (w 0x1940ad80250006 0xfbc00d84bb004a 0x97c21882b3051e 0x963138003003e)))) (q (q (q (w 0x15e400c84cf08f1 0xacc0128df90522 0xc00f825f0862 0x1eea00cc4bb07de) (w 0xcc42d8cb10ffa 0x64010880f09ce 0x17540128df9172e 0xfbc53382b30522)) (q (w 0x189c25d84250862 0x6c001825f00e2 0x18a43644019803e 0x56c27380650d62) (w 0x386c08280ce8043 0x13145be86eb1bc2 0x1b24310878d0d4e 0x29b40a24025972e))) (q (q (w 0x23cc010802500ba 0x2b141598dc301aa 0x25e414882930b2e 0x1c412f80190af6) (w 0x189c001801f0036 0x2ce424240038976 0x25b429f40198902 0xcec288401f8a6e)) (q (w 0x1ce2012c65b0043 0x9e512841f01c2 0x1dda015c3871415 0xf1467b402f900a) (w 0x17da018c4c50992 0x66c2e68a0903da 0x7aa019c3230642 0x864180403786b2))))))) (q (q (q (q (q (q (w 0x12644d8df8808b 0x23b2025c4871a11 0x21427840518b1e 0x1bfa02cc5df00ea) (w 0x1f3c0758831131e 0x270c64e4065922e 0x34e2034c6230c02 0x2234594406b82ce)) (q (w 0x36fc39b406d8da2 0x146028816480e3 0x1d642f6822b03c9 0x23e4188d64811b) (w 0xc8426380370989 0x186433586a70646 0xde18486210f1a 0x27600480031711))) (q (q (w 0x2961c8839b0a39 0x1cea053c5e51281 0x4d459340af9736 0x3343f8830108ee) (w 0x163c36f88410816 0xb9419687831a36 0x57c0b1897d05be 0x12ca05dc1f903ea)) (q (w 0x17542bb840b08ee 0x3ce2ab8b68819f 0x2bc40b288dd1789 0x2bb43cf833881eb) (w 0x4161eb8a2281f7 0x23c38284630e0d 0x2460a408f8f9e 0x4560b08246820f)))) (q (q (q (w 0x266c48085a911b1 0x4a671c894c824f 0x1782095c527186d 0x1164541413d8006) (w 0x1e5209fc003066a 0x156c4f7414181ba 0x56e4048d2a8287 0x4ae0ea85590255)) (q (w 0x180a0bbc30f1a75 0xcec035417981ba 0x5ee2558c6a80d7 0x19fa02ec05d0289) (w 0x24043d88489078a 0x1f3c3fe896f118a 0x8a416589b28303 0x245c05a846e831b))) (q (q (w 0x63e3e7869f0216 0x6461a184470841 0x11fc1b98487108d 0x2d2c23d41a7890a) (w 0x1a1c3c683730d4e 0x69e0d380fd029e 0xa820d4c52f0bad 0x197406e891705d6)) (q (w 0x121c2f541ad8bba 0x6de1448826836b 0x23120ddc1b90435 0xa1c40641d193fe) (w 0x16b40f48359089e 0x1bd43ce83210f72 0x1c620ebc7ab0cd6 0x2e420edc183030a))))) (q (q (q (q (w 0x266a0d1c1af0346 0xc7c2f6891713fa 0x7ae00d875883bf 0x179a010c0210f9d) (w 0xa044cd41ef8502 0x22544d141f98bda 0x3cc3c141fb80f2 0x1224245863081e7)) (q (w 0x5a60df81688403 0x54a102cb190f05 0x2e3407e807510ce 0x6c39a83291426) (w 0x6c39e4153827a 0xae41248abf041f 0x1d40a982ff0652 0xbe45d3816482a7))) (q (q (w 0x882109c2d5034a 0x2d6409e821302a6 0x1bfa0a9c3291426 0x22455f882b0296) (w 0x9243ef87350eb6 0x11417e80fd009a 0x156c3b080750432 0x154c199834c808b)) (q (w 0x15f400685d7005a 0x190a026c2f91592 0x2263b08abf1056 0x10820a5c0790dfd) (w 0x212432d869517ce 0x1cd43b080890296 0xcec1a683630036 0xbfc12487df005a)))) (q (q (q (w 0x6c15c8091009a 0x6c40d28b730b1e 0x74c1948cd102ca 0x163c0d280450436) (w 0xca415c8b7302ca 0x156c43c8cd118ca 0xfcc36f402d8036 0x71c18082e51a36)) (q (w 0xca400d8879005a 0x165c5b8402d82a6 0x8d4118816515e2 0x310c575402d805a) (w 0x2e7c11c85d516e6 0x192022c23502ca 0x8e400d876110ce 0xa3417f80fd0b36))) (q (q (w 0x11611a8165008a 0x20fc57481d505f5 0xb400d80450652 0x1140e38ce8808b) (w 0x100a016c01b005a 0x177c506873d11ce 0x1cbc15c87090946 0x1962022c02d0036)) (q (w 0xd740518d77010a 0x34e419d8911069e 0x11425e85e10aba 0x2419484d50126) (w 0xb400d872f0e6a 0x1cf44738876808b 0x112026c72f1b2e 0x175c0e781f3039a)))))) (q (q (q (q (q (w 0x7d45b087f30b6a 0x2e4c004818b02c6 0x6c67481f10652 0x12f2022c15f005a) (w 0x207439e40659af2 0x206c03584028113 0x1cbc00d873d0892 0x1d8403285e10aba)) (q (w 0x1fcc2da81cf005a 0xae40b181f516c2 0xbe407e81f10652 0x11600d8ce9008a) (w 0x1fcc0f8858f1821 0x32fc46840658036 0x58c00d832b065a 0x346c1208c1080d7))) (q (q (w 0x310c0af801b0bae 0x1ac01683290476 0x24602280650602 0xae418080fd0111) (w 0x19417e82490122 0x11600d8761008a 0x34bc366852d01e9 0x6c2c7850916e6)) (q (w 0x9240264089808a 0xd7c09a81a305fe 0x1cd42e1845d02ae 0x6bc0d58415005a) (w 0x5945e2823d0372 0x6c52f8d3b008a 0x9ca048c59b0112 0x24448281dd0016)))) (q (q (q (w 0xb400d859b14be 0x20d2048c089008a 0x2440b28bc50356 0xa246c14093808a) (w 0x342049c0910126 0xa52051c417017a 0x1b3c5e240bd85b6 0x4d405180bd02ca)) (q (w 0x24c17f82fd02ee 0x3142048c0450122 0x6e4112872f0e6a 0x29640b28a5f178a) (w 0xb400d80890122 0x2ba41424089808a 0x1cd2048c01b14be 0x217c5a640938036))) (q (q (w 0x18a469340a38e5e 0x28c1a184210d2e 0x1d840448be70e5e 0x24f2051c093005a) (w 0x215c049876117ce 0x6c05187390112 0x2acc1468b728127 0x9427d40a3920a)) (q (w 0xbec12485710542 0x9615c890516e6 0x338c296802109f1 0x942ab870b15d2) (w 0xca40d281b310ce 0x592010c01b047a 0x201a012c867194e 0x12f462f830108ea))))) (q (q (q (q (w 0x94194822512ce 0x1cbc0b28cf90146 0x83c5f387350042 0xb402280890126) (w 0x23a010c01b0ec2 0x224397873510ce 0x19a4010802d0036 0x224016802102ae)) (q (w 0x894596872e8043 0x24c4338ceb065a 0x264429681b90356 0x14c26d832d005a) (w 0xa446a38b7910ea 0xcac044801b11a2 0x1ec01740218042 0x297a012c73d0e1a))) (q (q (w 0x219c6a6832d073a 0x17b400d8def1bda 0x1384427402d8372 0xeb409a8a43019e) (w 0x4f42c785091a36 0x841808d4d14be 0x17b400d8ded10ce 0x37bc01681b9005f)) (q (w 0x6c2f28740805b 0x2c4c840458bda 0x16846a68a5f1616 0x14e1ce85ed0036) (w 0xe740298d4d04e1 0x7fc2f6801b10ce 0xc21c40539bda 0xa8407087611486)))) (q (q (q (w 0x132c28f86c30cba 0x33343f880cd0dbe 0xeb42a0896d005e 0xae41248d1b0a12) (w 0x6c39e877d0512 0x1ee2f6886705ba 0x2a640aa80dd0099 0x177c25d8a3b06a2)) (q (w 0x16dc2da843b0872 0x226c4b687f30bae 0x8440a81650012 0x13541388273190e) (w 0x219c39e82dd00f6 0x92401681ff0036 0x17b41948289065a 0x40c17b404d80a6))) (q (q (w 0xae40a3804480f7 0x14c12485ed0652 0x15fc3c14045809a 0x17b409e8020809b) (w 0x1e0c5e8884080a7 0x26ec3a686c304a6 0xae402280dd157e 0x219c00d873d0efa)) (q (w 0x1fd2044c5ed0652 0x1942eb85b716ba 0xbfc48281f50fe6 0x219c044802105fa) (w 0x7fc2f6801b0652 0xbf2032c5df008a 0x2f743914089944e 0x25c4081876d011f)))))))) (q (q (q (q (q (q (q (w 0xbdc2b580fd079e 0xe743c1874d04a6 0x6c3be88670e7a 0x202c2d085810bbe) (w 0x894104863f0da2 0x1140328089005a 0x2146f685ed03fe 0x22660385ec80cb)) (q (w 0x1f4a049c32d0bd9 0x166c0448d9701ba 0x28e2d08225005a 0x12454c8db5127d) (w 0x16d409a8b5d1476 0x13546bc820b0b6e 0xbfc2f081f50fe6 0x6c01082fd00a6))) (q (q (w 0x502024c5ed05ba 0x1db4029c0dd00d2 0x17b205ec5ed0976 0x2f42f0405380a6) (w 0x33e032813d0f06 0x327432b880b00f5 0x1db203dc0e104a6 0xf3c24384710d36)) (q (w 0x3463fd8d1b0bc2 0x242c39181551b2d 0x3443c1825300f6 0x1d34067876101c2) (w 0xb7416d81650092 0x28c19683290572 0x11401681ff0bda 0x83c2f6402d80ca)))) (q (q (q (w 0xb66f68867005a 0x17541b5854b116d 0xb6c2cd85bd0ba6 0xd7c5c840458bda) (w 0x1963fd87828093 0x1d3203dc0851931 0x2a6409a8a2900a6 0xca42eb85b7013e)) (q (w 0x259c3b68a910126 0x6c39e802d1bda 0x2e342f640938bda 0x24c051c329013f) (w 0x8c46d40938bda 0x33c0498782819f 0x153405140939bda 0x37b401685ed0126))) (q (q (w 0x2aec41c85c28127 0x152c04f8a430147 0x3466f6802d0a9a 0x28e04f80a31bd9) (w 0x81c32287fd0985 0x121c551853d0372 0x116c0448d770bae 0x37b40518441008a)) (q (w 0x6c39e816f005a 0x38606882250bda 0x10345ff80d3080d 0x2c02a84b30672) (w 0x16644608a770746 0x58c54881f10bae 0x34406784d301c2 0x17b44b387770126))))) (q (q (q (q (w 0x1d32049c02d1bda 0x244425837312f6 0x5440dc86211182 0x121c04480850fa6) (w 0x7fc2e985d70b36 0x1cf406e802d1bda 0x34411285ed0036 0x22604980030eda)) (q (w 0x1d34048c1cf1029 0x224194809f017a 0xb404980030f06 0x2262f6801b0e7a) (w 0x2a442c7801b0121 0x2cbc690865a8123 0x12ac39180910e9a 0x15342c785d70f06))) (q (q (w 0xca415c809f1522 0x259c3bb816f1bda 0x1cf404484bb005a 0x1ea048c5ed0036) (w 0x1ddc0b78091044a 0x1cf404484bb12ce 0x1ee01685ed0036 0x89411d8d770049)) (q (w 0x17b400d807b0ec2 0xca415c89fa804b 0x1d8439e80250113 0x1ec010874d0036) (w 0x1c8c548858f0f06 0xb42a685d70956 0x222012cded0bda 0x1c8c012896708e6)))) (q (q (q (w 0x6c3b0873d0956 0x175c03d80210e9a 0x2a442c787830a9a 0x966f685ed005a) (w 0xf5c5948c4b0da9 0x1e0c24380250eda 0x15342c0858f0bae 0x1d84016873d1522)) (q (w 0x1ec010874d0036 0x1b2012c5ed1bda 0x44407583d70096 0x2a32025caa90c42) (w 0x12c3b0406d9a5e 0x9404f806d0f06 0x1ec010874d005a 0x17b400d873d1bda))) (q (q (w 0x27c2f6876d0652 0x1b4194404b804a 0x17b46f6801b005a 0x1c8a036c025013e) (w 0x2a6c48e8d97153a 0x27c6f680210e9a 0x1d8439e80eb004a 0x20c42f6801b00f6)) (q (w 0x1d8407582a50cb6 0x1d34036878304a6 0x1cf46f6807b0042 0x5bc036c5ed0036) (w 0x17b400d873d0eee 0x117428580488113 0x17b419484ef0146 0x59c012809f00f6)))))) (q (q (q (q (q (w 0x37b4016808900da 0x592012c8670096 0x1cbc1188c611a9a 0xb62f68867004a) (w 0x157c029883f0e99 0x6c39e80250e5e 0x28643fd40498bda 0x1a6c31183cf0c02)) (q (w 0x121c017874d0282 0x1e0c2c78d1b0fe6 0x59439e80dd0092 0xb6c15c8c610036) (w 0xb419688670652 0xb62f680250e5e 0x14241248b7b1841 0x1e0c0b382a10b1e))) (q (q (w 0x188c0348ce70c02 0x8c43a68ccf0206 0x5945f980dd0572 0x943978c611a9a) (w 0x17b400d88670e7a 0x1cbc0e3802e8093 0xf3c5ab402f804a 0x1d4368821f0ad6)) (q (w 0x94c64e8abf0cae 0x1e0c2c0855103ea 0x12ac68d85d50bae 0xbc3a680490e46) (w 0x8c45f982b901ba 0x1db46a68165104a 0x318400d802d0e7a 0x17b443380250e5e)))) (q (q (q (w 0xbe04f8866805b 0x2aea024ca431575 0xbc0168867008a 0x17b44338c6102ca) (w 0x1ba017c0250e5e 0x175c09d80970746 0x87c0fe87e50a76 0x209411881cb0a9a)) (q (w 0x1cbc0168559005e 0x198a012c5ed004a 0x1e0a016c2f516c6 0x946f6402f8af2) (w 0x1772022c7d1004b 0x2743c1404b804a 0x1a6012886480a7 0x1d343ac869d0f21))) (q (q (w 0x1b9c2b1406d804a 0x943d586611206 0x1ee012892680df 0x1cbc044c0251699) (w 0x24e01287ce8123 0x943be833d0f0d 0x1cf42948722812f 0x250204ec7870eda)) (q (w 0x1a0c35189f9072a 0xef401f80830bfa 0x943e786890772 0x9406a8948813f) (w 0x842a580488147 0x8616d8d4d157a 0x1e0a024c3eb0f05 0x98c3c140bd84be))))) (q (q (q (q (w 0x3461328782819f 0x1e0a069c5930f05 0x15ec3c140e18aee 0x4d6267878281eb) (w 0x135209dc7df0f05 0x15c43c1413d8abe 0x51e01283248283 0xfda0a5c55f04e5)) (q (w 0x9426441538abe 0x5de01284c482af 0x1e0a0c5c58f0f05 0x942d741a38b2a) (w 0x6c601285b08357 0x16b20d9c0250b55 0xf9c3c141cb804a 0x7761f48782839b))) (q (q (w 0x1e0a0f8c3f10f05 0x15cc3c141f387de 0x81e01285cc83fb 0x172a104c025098d) (w 0x9a43c1420b804a 0x85613687828427 0x1e6210cc26b0f05 0x22cc3c1421b804a)) (q (w 0x87e2af84d2843b 0x2402116c02510f9 0x23a43c14235804a 0x8f64bf87828477) (w 0x252a11fc0251291 0x9440c4241804a 0x91601289248487 0x279a123c0251285)))) (q (q (q (w 0x943d5425b8abe 0x97e01287ac84bb 0x1bca131c0250de9 0x941ec4265804a) (w 0x9a601286f084cf 0x245a135c025128d 0x1e2c3c1426d804a 0x9c6540878284df)) (q (w 0x2022139caa50f05 0x293c3c14275804a 0xa26012863c850b 0x28f2146cb1d0f05) (w 0x943d8428f8abe 0xa5657f87828527 0x1e0a14ec0250f65 0x9453042a795ee))) (q (q (w 0xab642087828553 0x1bba158c36f0f05 0x9450b42bb804a 0xb5e2af858285ab) (w 0x230a16dc55f1565 0x32943c142dd804a 0xb86012866085bf 0x1e0a172c0251109)) (q (w 0x9465142f19622 0xbde68d878285eb 0x1e0a181c6ad0f05 0x942c6430f92c6) (w 0xc8641087828623 0x2cb2191c0251aa1 0x9420d4325804a 0xcd60128c088657))))))) (q (q (q (q (q (q (w 0x36ca19ec02513a9 0x9449b4349804a 0xd660128670869b 0x1eba1aec0251a39) (w 0x157c4c0435f8abe 0xd8e01284e686c3 0x1ee21b3c55f1271 0x157c5734369804a)) (q (w 0x71601281c486df 0x1e0a101c2030f05 0x943dd43718a06 0xe16012893a86fb) (w 0x12621c4c55f125d 0x2f7c3c1438d8abe 0xe6e2af874e872f 0x197a1cecac90f05))) (q (q (w 0x9409b43a1804a 0x8e0118782826f 0x1e0a1d1cd690f05 0x36443c143a78d56) (w 0xeb601289028757 0x7921d8c02512dd 0x23543c141e5804a 0xef62af89688767)) (q (w 0x25821e4c0251365 0x1b7c3c143cb804a 0xf566898782879b 0x1b921ecc55f1615) (w 0x9401e43db804a 0x460128010807b 0x278a1f3c0251279 0x23843c143e9804a)))) (q (q (q (w 0x26e012809a87d7 0x16721f7c55f0e35 0x941fa43f1804a 0xfd601286f887e7) (w 0x1da09cc0250271 0x14d43c14077804a 0x100e2af8aae87ef 0x2caa203c4e30f05)) (q (w 0x946db440b804a 0x10362af840c881f 0x1e0a20bc55f094d 0xe43c140298052) (w 0x106e2af8ce88073 0x246200cc55f0031 0x355c3c1441f804a 0x14602887828843))) (q (q (w 0x1f12108c0250421 0xc3c14425804a 0xc601280308007 0xda015c02b0f05) (w 0x940194037804a 0x636012818c8067 0x1e0a214c0251b51 0x9468640fb81f6)) (q (w 0x49e01281268857 0x41a0c0c0250301 0x238c3c141078abe 0x56e012815a885b) (w 0x1e0a094c1290f05 0x940d6413f827e 0x69e01281a6835b 0x75a0c7c025031d))))) (q (q (q (q (w 0x943ee41d7804a 0x960128168885f 0x1d320b4c55f05f5 0xea418042fb8d3a) (w 0x9743734431854e 0x21c221ac5810416 0x8cc0b2443b8092 0x94c11f4237846e)) (q (w 0x99c2668d0688af 0x117668c872688b3 0x8d20b0c16105a5 0xafc22b42d3890e) (w 0x84222bc7590e7a 0x1cd4136445f84a6 0x2ad440b826288c7 0x53c01f8a7488cb))) (q (q (w 0xd5410085ef021e 0x3940748cbd046a 0x24c34f883108ca 0x1e34353815688cb) (w 0x1cda0abcd8f0892 0xae410d4469884a 0x11ae35a82668437 0x303a22ec45d0ee1)) (q (w 0x11c616081cb0cde 0x5ce1508173053d 0xbc2234c4690e61 0xa34102839d018a) (w 0xe7606a826c851b 0x8240bb84510679 0x602239c6a70dce 0x3541e544758bfa)))) (q (q (q (w 0x11de1608c0e8797 0x1da211c4230125 0x3bc08340778572 0x5160608144820f) (w 0x174a22ec45d0ea1 0xc0c14a80510176 0x6c54540518316 0x54e0a980228177)) (q (w 0x1a214aca431751 0x26dc1f1430381ba 0xf9c21183f90172 0x9b401d80830686) (w 0x121c17b40b980d2 0xfde07783f687c7 0xfe61c0892108fd 0x11e603f810f029d))) (q (q (w 0x1b1a080c0d70201 0x4040a680690216 0x12c314818108f2 0x124e01182f688f7) (w 0x104620884ad0bb1 0x12560a6878f181d 0x6c40d5858713ad 0x129e1e182088933)) (q (w 0x12b611382290bfd 0x61e1f2818708fd 0x18da259c3e50671 0x12244ac44b58f26) (w 0x9ec2ff448b8916 0x8fc68b818d044e 0x12de15f8bd90302 0x123e11a848f0ed9)))))) (q (q (q (q (q (w 0x234a25ec00312cd 0x345a25fc0e702e2 0x1646ef407780ee 0xd3441882250372) (w 0xc2408180931a86 0x11e40b682008613 0x8d441883c50987 0x1cba262c0930526)) (q (w 0xc2f0855b1352 0x26a21d1c0450746 0x12da263c72f008a 0x1db4397873d01ba) (w 0x239c14f44b78eb2 0x2f9417e872f0492 0xc020e7c1cf0e7a 0x7660ec832100aa))) (q (q (w 0x366c0a78609040d 0xe7c2a342078f0e 0x366c10381331412 0x66c310882f0c32) (w 0x22c3918787121a 0xc7c0a7878d0cd6 0x47c090800c8267 0x81c0f681328643)) (q (w 0x53c3c6866b0116 0xbec68b4133863e 0x7fc46741ed8eb2 0x81e06480c30012) (w 0x377c03a8bbf0a31 0x5941ed866b0f1a 0xadc15c8291034a 0x6c3ac88790566)))) (q (q (q (w 0x694103872e834b 0x3f410184d101ea 0x1d3406580c90186 0x32608b8723023e) (w 0x78c0cd88bd1bbd 0x7b40368831049e 0x24c13682e1069a 0x32e17d87230e9a)) (q (w 0x3f4055801b0192 0x29f2064c117023e 0x3f40d2c0931062 0x32606482078e7a) (w 0x2cf2061c0c300a5 0x24c4188ddf010a 0x45c391811f0e9a 0xa6417040c98192))) (q (q (w 0xbec3a6826d03da 0x3ac0f5873c83db 0x12ec3b0826d0612 0x45c3a687230192) (w 0x3502064c0fd023e 0x181c3928c0f0336 0xb1431b41178cea 0x121c220845b0f0a)) (q (w 0x121c25a8784823f 0x1e1a0f5c785058a 0x7ac032825d08e6 0xce41a988710a2e) (w 0x31407a8581082a 0x121c45c800b05e2 0x7ae0f880c908fe 0x3246c687c107e5))))) (q (q (q (q (w 0x7ae39e81eb0ec2 0x1d6407a830b0869 0x1e1c0f8801b0432 0x2f9c11a42918e9a) (w 0x11fc243829100ca 0x7ac10c80c9072e 0x4ec17f41eb83e2 0x2c06481eb0012)) (q (w 0xa9e06482a683d7 0x1d84159c3f10f09 0x2a6a184c4870976 0xa4415d873d076a) (w 0x120c243830900ca 0x3240dc83e906e6 0x132c15384bb0ec2 0x24c418825d0d4e))) (q (q (w 0x1df40f581f1009a 0x12ec3e082348523 0x35dc1198058873f 0x23d41dc83bf02ca) (w 0x7041a7872f1362 0xe2c29183331bde 0x126c24b848306e6 0x1943c3839f090e)) (q (w 0x2ac005800901a6 0x1d3425d87610192 0x1a2407a84cb054e 0x1df413388970126) (w 0x7c40f5804d09a2 0x32e42fb40598522 0x6f436585ef0b8a 0x27b419b838f0382)))) (q (q (q (w 0xdcc1c585230a3a 0x1a5434480ab0016 0x34e13388970126 0x68406983090905) (w 0x1e145f381b304be 0x1d84064877d00b2 0x132c153874d0976 0x1b7435380f50b02)) (q (w 0x7ac0f8804d04ba 0xae4157873c80b3 0x64412f824701aa 0x1a543b0878517ce) (w 0x27a410540d38126 0x1ae43198cef014e 0xf0c1e281990d6e 0x16940328787013e))) (q (q (w 0x380c26f816701a6 0x16428b81350eee 0x97413386e70d6a 0x13407a84cb0b02) (w 0x1d840f884610156 0xf9a02cc1eb0976 0x59c5b387770f82 0x3ac1318601054a)) (q (w 0x12ec2ef81410ec2 0x1cf4004824903d6 0x1a204fc0590432 0x148c3ac81c10c22) (w 0xdcc3be81e11c92 0x120c09a850d02ca 0x91c5198777068a 0x65c220836b07ce))))))))) (q (q (q (q (q (q (q (q (w 0xa942df85bd0e46 0x225c30082b9123a 0x99c131823f1062 0x27c07084cb0126) (w 0xa9c3a681f10192 0x3ac05f80d10492 0x1d8402c82190e7a 0x1cf204fc1eb0976)) (q (w 0x1e1425d87610482 0x1641248219013e 0xedc149405983d6 0x1a43e0809f87ea) (w 0x12ec05fc76101be 0x34e3e0817681a3 0x1a9c070c47f090e 0x34406680c904ba))) (q (q (w 0x646140835e8283 0x3240048b0f1161 0x240058b130282 0x17ea066c0d1019a) (w 0x21241528cd702e2 0x2d3c065414181d6 0x5c65a781328197 0x65e06480cd05fd)) (q (w 0x3820ccc4cd0ef9 0x97420586a7079e 0x6862fd8a5681c3 0x1ad408680830aca) (w 0x1a4211844b089a 0x380c1f3826704da 0x6820d9c0df0eee 0x1ad408680830ac2)))) (q (q (q (w 0x108c070844b089a 0xf9c133826d00d2 0x2ac3bb8e030366 0x1640cb874d0192) (w 0x1cbc5c0876101be 0x3863b080df0112 0x32543c382b90bcd 0x6c3ac80cb17ba)) (q (w 0xfb406680c90156 0x16412e866b01c2 0x1cba064c1970e9a 0xae40aa89a9065e) (w 0x8fc22b87230e1a 0x20c406e8ccf1346 0x32439e82530126 0x34402c81970e9a))) (q (q (w 0x3265c3877c80b3 0x1782066c7cd02ed 0xeac3a640d1880e 0x6c3ac80090616) (w 0x1d3417389cc81c3 0x1e1c0708d9a8343 0xcd2070c01b0eb2 0x6ce3b087c101be)) (q (w 0xffc09880d105f5 0xfc080869107c2 0x187434c814f08da 0x91435886a70c52) (w 0x9cc22080cd066a 0x1f340d984190006 0x1643b680ab0e46 0x162c17940cd8036))))) (q (q (q (q (w 0x91435883fd0c0e 0x38424686a50d52 0x3443a680650f0e 0x1643b680ab0b4a) (w 0x11040f98219052e 0x18a068c00304e6 0x14c41b8878701c2 0x7cc07680d10f0a)) (q (w 0x86402c876d0006 0x122a031c01b0eb2 0xb7448f81b106ae 0x188c3ce8785059e) (w 0x1e3435386a502ee 0x9d417b876111f2 0x121c3c38c450e9a 0x19ac35381770d4a))) (q (q (w 0x1d843e088f90f1a 0x6c3ac80cd00c6 0x1e1a031c0590eda 0x121c24680cd85ee) (w 0x1e3435380d30eda 0x1cf402c876112ae 0x9f424540d180c6 0x1a9c0d581770d4a)) (q (w 0x188c3c683550f3a 0x255c40d8243103a 0x1e145f382c501d6 0x1643b6876101a2) (w 0x122a068c0630e7a 0x5dc352827d06b6 0x1e7435381ab0362 0x90c49586230f1a)))) (q (q (q (w 0x1e1406e80d3829a 0x18c39e80590eda 0x18c3c2873d058a 0x36c419840e18f26) (w 0x53468482d50c42 0x1e1c2288455091a 0x10e406a80c500ca 0x10643b680ab0882)) (q (w 0x16406881f30006 0x121c066406581c2 0x1e3435381770d4a 0x38403280dd029a) (w 0x1643b680630e7a 0x1e1c16982f680c7 0x6c2634065930a 0xa7c67f82a2818b))) (q (q (w 0x8fa066c80d02d6 0x194c066827b01ba 0x23640538543118a 0x1154228801b0e7a) (w 0x29e246804b0cba 0x16ec12480a31661 0x29c2c0802f118e 0x1df426880510f0e)) (q (w 0x1ddc025865d039e 0x78400d873d05d2 0x1f0400185e10572 0x312017c32900ca) (w 0xc2f0802f0ab6 0x592017c0650f82 0xbe1ea802f178a 0xbe017844100c9)))))) (q (q (q (q (q (w 0x2b3c1d188e702f1 0xf3c04e40518e7a 0xc39780511752 0x8c403583011606) (w 0x23240b28ddd0f82 0x301c38682250036 0x2ea2028c44107aa 0x2c0c0fe87c10006)) (q (w 0x6bc0b28ddd106e 0x14419385bf0b86 0xbc032844107aa 0x12a017c4610036) (w 0x1cf439788e71586 0x9ec0f4864a80a3 0x5ac4d182e50792 0x1ddc15182a102de))) (q (q (w 0x97433580931062 0x1cf415f804b0cba 0x1c32035c73d01ba 0x1444d18723015a) (w 0x1cf43b680dd1a0a 0x1ac3ac80931062 0x12402c8ba880a3 0x1db2028c00300a2)) (q (w 0x170c5f78049005e 0x14415c82c50f0a 0xc39e806b0eb2 0x233c0be859e80a3) (w 0x84c1fb82b7087a 0x1ae0018051018e 0x3419080bb05e1 0x218204ec2150696)))) (q (q (q (w 0x1cbc386855b16aa 0xddc1df8ccb00f2 0x24c344809d0eda 0xd2c006833b019e) (w 0x340ec877d042a 0x312203cc2150696 0x3c204ec00d0276 0x27604e801b0016)) (q (w 0xa92051c32105e1 0x10c4124872f11ce 0x197439e80dd05fe 0x1c8a053c01b0096) (w 0x20c40538acf1a0a 0x28c3b6873d0126 0x18a053c01b013a 0x18e006813b0f36))) (q (q (w 0x10fc20981cd02a5 0xc17f8079087a 0x28c03180a70016 0x1754257400b813a) (w 0x764218872f0046 0x1e421f81fd0016 0x2740518063014e 0x1cf2005c2ff0006)) (q (w 0x2c07e801b034a 0x17540d185308017 0x5dc3c3848704e2 0x110402480030e22) (w 0x1e34353800b0562 0xe7400d873d14fa 0x240038723024a 0x34a031c0fd0016))))) (q (q (q (q (w 0xbc3c28793058a 0x1db406e801b0e7a 0x6c39e8063023a 0x92411f406381fa) (w 0x1e1416280dd05fe 0x6c39e876d005e 0x286c07a402f80c6 0x47c0bb85810d62)) (q (w 0x2a8c14a8785058a 0x22e422080d5090e 0xac424282f108fe 0x24031802f0092) (w 0xc00d873d0016 0x1fbc01d814c8017 0x19d431486130022 0x1cf40bb82bf0d62))) (q (q (w 0x11fc06a80ef090e 0x1104024800305e2 0x4bc0bb40118562 0x1e3430786a701f2) (w 0x3741d08a7d0c46 0x3bc15b402f857e 0xbc39140638426 0x1d6400880fd023a)) (q (w 0x1cf415884410016 0xc02488b500c6 0xb7c1d980f08023 0x4419080a3001a) (w 0xc6437d401180b2 0xa60148050805f 0x1f345fe84211871 0x1df404982690d12)))) (q (q (q (w 0x443b68351097a 0x10e421e83cf0676 0xd1c03540518006 0x146001843d00a2) (w 0x10f402883a30051 0x28040c740038006 0x80423c85ef0216 0x24c11a83c51062)) (q (w 0x1943c2800f197a 0x443b680030882 0x10841f584b68053 0x442478723159e) (w 0xa400184410016 0x9243cd814c8007 0x20c400180d5047e 0x2c3ac82bf0126))) (q (q (w 0x31c048400b8e7a 0xe00180d50016 0x223a005c4bb0859 0x12ec21d40118976) (w 0x14625d81868053 0x1c92031c189051d 0x191c0a7806585da 0x2fac02588310cea)) (q (w 0x1d2c023877e80d7 0x1e63c0873b0eae 0x27e422284430941 0x99c40182bb132e) (w 0x275a048c25d0d4e 0xf241e2828703d2 0x10bc12f83691a2e 0x1d041608767013b))))))) (q (q (q (q (q (q (w 0x29e04283028147 0x12423f40bb8e5e 0x14740f381c2818b 0x1372063c3771876) (w 0x46c54940cd88d6 0x27e04f8068819f 0x1ea068c1e304f1 0x3642f740d38222)) (q (w 0x3663a683050bee 0x682070c4bb1771 0x17f2078c2bf01ba 0xd0c17a40f5821e) (w 0x47e58b873c81f3 0x32ea092c1b7163d 0xe4c15d412f836a 0x24c34483c30776))) (q (q (w 0x4ee23d8e1e8263 0x54e0a7808306e9 0x1db20bbc0d70bf5 0x130c0a9417997fa) (w 0x113c318415384da 0x20c423c816d098a 0xf140a9417d8126 0x54e049869f1062)) (q (w 0xc1418381950c95 0x61e23b89310fc2 0x6860c4834b09fd 0x2a4a0d1c1e50095) (w 0x134411e41ab8706 0x8846928222835f 0x4ec47783388363 0xf142008aa08367)))) (q (q (q (w 0x130403781271412 0xc2c246867b130a 0x19ac132882f0692 0x276c1d6406f84ba) (w 0xdfa093c13b04da 0x5f20dac5f50d02 0x97435383850762 0x10402183e8836f)) (q (w 0x70609d87608083 0x70e34f80d506f9 0x29aa0e3c1c70e5d 0x4ec3e041218242) (w 0x73605c87688277 0x1de20e7c0df013d 0x119450141d98172 0x73c0e041e195f2))) (q (q (w 0x10c07c413b8276 0x28941e9807f029e 0x205c40189f9078a 0x8d414980e90c52) (w 0xf9c025826304ce 0xe6c56641c18686 0x79e02c800c839f 0x7ae5f381c10eed)) (q (w 0x236025808d0e5d 0x1dcc3a08aa90ea5 0x7ce0d88b1e83e3 0x76604f844703b1) (w 0x7ca08bc227022d 0x1cda092c185024a 0x26e39887150136 0x53c06a80750249))))) (q (q (q (q (w 0x7ce049883104da 0x1d4439888f702f9 0x5f604987fd0762 0x5d20fdc44103f5) (w 0x141c2c2830508e2 0x1aec33f8adf0c72 0x542fe85ef0be6 0x4ec5f240158452)) (q (w 0xc346af826883fb 0x1a943a8874b07e2 0x42c09183b1091a 0x26414741238222) (w 0x80609d89668133 0x2cc12b8ce10ca1 0x156c0f9421384f6 0x4941d7885883e7))) (q (q (w 0x886069872e8433 0x7ce03d81f30e5d 0x6de0db84530989 0xe12078c0f10e79) (w 0x1d340f9873d036e 0x88e17387850eda 0x61404c855b0249 0xf0c24d82088133)) (q (w 0x8264628030824b 0x8c609282c70bfe 0xb1c0ba8ae306b1 0x74401842338596) (w 0x179c33987fd024a 0x17cc2fd86390466 0x74618580db0202 0x8ce4ee89310e81)))) (q (q (q (w 0xa4c314868903f5 0x7ee09d804b0126 0x4ec5dc83f91525 0x90e0fe872e8483) (w 0x33b2122c13b0bc1 0x8a4113809d1a16 0x27c03d806b01d2 0x2b42123c447010a)) (q (w 0x20c3538ad9024a 0x1a404f825d04da 0x3ac16081de84e3 0x1e24075827084e7) (w 0x97435383f10e7e 0x11fc0d584b284f3 0xe220d5c13b0236 0x8c42f3427b8866))) (q (q (w 0x17c213ec66b0d4e 0xc202bc85900ae 0xa464d6828795a2 0x73a0fdc3c703f5) (w 0x5444041cf8ab6 0x4c408681090efa 0x7cc04488f700d6 0x12c32384d7010a)) (q (w 0x1e143a6825d0d4e 0x80409e81cf0e5e 0x342c03d8172802b 0x39c0ca85f70c5e) (w 0x77c5978307060a 0xa0408f893108ee 0x180412e866b0e7a 0x1e143a684d704c6)))))) (q (q (q (q (q (w 0xdc5d94015802a 0xc2c081849f026e 0x19fc2278030826f 0x1d62018c12511ee) (w 0x4ec5c04015802a 0xa14484800c82e7 0xda0e7c13b032b 0x2d3c0ce8ddf090e)) (q (w 0x4ec04280590e46 0x1242558194850b 0x332463f41958276 0x121c51988ef01aa) (w 0x1244e48285039e 0x5cc39782470ec2 0x54111820109ae 0x73e09d874d0f0a))) (q (q (w 0xda2123c1730e5d 0x2c47b844113ae 0x7a406a83050ffa 0x8cc0ef8d1715f2) (w 0xf2119c73d0582 0x2b6c67b82cd15b2 0x394074830b0bce 0x1e404f80a3078a)) (q (w 0x9e4217825d0cd6 0x1d8422381cf09ae 0x7b201ec2010f0a 0x10fc07e834b032a) (w 0x1240ef80d505e2 0x1e639e813b0582 0x1e43b082730e79 0x1e1400a82230e9a)))) (q (q (q (w 0xf203cc201039e 0x135c03c874d0466 0x73c3c280150446 0x342c56f40158eb2) (w 0x45a01ec14f00ca 0x1e1c6f789dd0616 0x1c62032c04b0e9a 0x12742534079820e)) (q (w 0xc4c0ae85ff0cee 0x1e609d80788147 0xf208bc1eb0ec1 0x1e4397808504ea) (w 0x9743358719001e 0x12c32380931062 0x43406c40798276 0xc1c073816b131e))) (q (q (w 0x11dc0ef8b2f030e 0x12c439e8281023e 0x19ac3bb811700f2 0x1804049883104ba) (w 0x1d343c2801504c6 0x36611281ba80f3 0x261422784530679 0x974373848d0cf6)) (q (w 0x6f42a2851e822f 0x5de06d8176823f 0x1f8203cc0790eb1 0x124047416b82d6) (w 0x76c15a408f8276 0x1cbc14081878276 0x97c15c82c9007a 0x10741aa84a1080a))))) (q (q (q (q (w 0x524074847f079e 0xfcc243839901aa 0x1d84223842f07e2 0x19ac0818461011e) (w 0x1a54418825d0d4e 0x1e1402586470126 0x1e417380fd0e9a 0x52405c403d8276)) (q (w 0xf43c3408f81f2 0x4ec0778718807b 0x2f40d8419585e2 0x15640c18b8b056a) (w 0x21412140bd81de 0x9aa022c045029e 0xae412483c901b2 0x1c640c381db1716))) (q (q (w 0x20c40a780750276 0x1cbc13680d50126 0x1d343c2801500f6 0xae42f540d9807a) (w 0x111c1598187090e 0x1ec397825d0d4e 0x3643b0826d01aa 0x1cf206cc03d0f0a)) (q (w 0x364136876d036e 0x36601e874d0f0a 0xf820c1c6db0ec1 0x63c1fd8187936e) (w 0x1e0420480a10dc6 0x1ec397807f03fa 0x1a7c3b984250026 0x1d3420c826d0126)))) (q (q (q (w 0x60c06c8079007a 0x28606c80931062 0x53c03a80bd1871 0x12445880931062) (w 0x36609d826d01aa 0x3641c58a7f0bad 0x23bc41480550946 0x9b406a82f10092)) (q (w 0x37c3b040558276 0x543c3826d00aa 0x156050803d00f2 0xe0429584110365) (w 0x13442518829033a 0xbc400588ef0186 0x1cd409d8049051a 0x9b406a80790142))) (q (q (w 0xde401e801500aa 0x2e01e805504da 0x345c0cd80e501a1 0x2774136834d05c2) (w 0x3c2fe403d8ec2 0x1a9c09d87190062 0x1d1c12e810f0216 0x2c3c280451a7a)) (q (w 0x169c0eb4045802a 0x19ec08b81250586 0x1804353817d130a 0x1d1c160893104c6) (w 0x9743358071008e 0x1c402387490a2e 0x3062023c25d0cd6 0x19ac023826d16ca)))))))) (q (q (q (q (q (q (w 0x2c00a804504ba 0x1a9c09140458f0a 0x11e3a385c504ba 0x63c2378491030d) (w 0x1a7c03f83771792 0x24c418814f0026 0x1d1c3a5804704da 0x106403c80450016)) (q (w 0x4446798770808f 0x15618580770616 0xf9a023c00b008e 0xddc07c814917b6) (w 0x1d243a588f90e8e 0x15404988310ec2 0x1140058015008e 0xb0c2fc82a0808b))) (q (q (w 0x9640b585f6808f 0x42c02380e702da 0x11040934047821e 0x69202ac48d130a) (w 0x2b6c23b8319008e 0x1d243a38731012a 0x19ac13186010ea2 0x114005801504ba)) (q (w 0x97433581ef00f2 0x1d42022c0450016 0xc6c0194047832a 0x12042f78615090e) (w 0xdcc02180b101d2 0x19ac230808f0172 0x4ec07e825d0dce 0x2c07e80470ec2)))) (q (q (q (w 0x543a48079008a 0x1cbc05e84d08067 0x10fc1a880850252 0x4ec03a804911de) (w 0x9b40a780d51982 0x171404988310066 0x5402280790016 0xe4402181b48067)) (q (w 0x6ba021cb49077e 0x1c9c00684a5070e 0x87406280ef032a 0x3f4024839705e2) (w 0x3a402140478276 0x1a240ec83430292 0x118428b87790126 0x26b456840438212))) (q (q (w 0x7640928a250292 0x1a54418825d0d4e 0x8f41e787790126 0x118402184d10476) (w 0x11c3b0810d01fa 0x10e09d85c50206 0x95c45181e302b9 0x3a400285fb0c9e)) (q (w 0xb244ee819b03b2 0x118414b830b1a2e 0x10c3b08109021a 0x542e28103008e) (w 0x2c019804500f2 0x66c0f182308087 0x1e3433586a714a2 0xc2c0a68495005a))))) (q (q (q (q (w 0x1cbc04289a6805b 0x13441d380bd06e6 0x4a460b8a330676 0x22c447788af087e) (w 0x171401680d505e2 0x10c01e813b0092 0x5414b80330616 0xb6022800b00f2)) (q (w 0x8fc03480b71ae5 0x1cc42e284b9025a 0x31445c805101aa 0x2c00a804905e2) (w 0x25403c804508c2 0xce09d80fd005a 0xc6405b82c30bf1 0x98c68b823f0c02))) (q (q (w 0x2c019876101d6 0x543a4875100f2 0x9b401680950e62 0x56016873101ba) (w 0xb400a830b03f1 0xdc0a7400b8016 0x2e0058758802b 0x33ea016c2010515)) (q (w 0x89408a80750436 0x26406a8c410432 0x1fe2019c557030a 0x54a019c033027a) (w 0x7ca01bc76d05ce 0xdc39e803d85ce 0x10e44182f2806f 0x9ec04388f30871)))) (q (q (q (w 0x4f467d81b109fe 0x4ec2ad8be5030a 0x200c4b380c8808b 0x2143a68d530c4a) (w 0x114397876d0276 0x21420f40459c1e 0x5cc397844105ce 0x55c3b04045808a)) (q (w 0x3c409d8045167a 0xb6005802d006e 0x1d3439e830b06b9 0xb401e82e70f0e) (w 0x1d841f1832a805b 0xde3b6874d0926 0xf6088806f0f0d 0x348a022c76d0e9a))) (q (q (w 0xdc02240478106 0x14a016c00b005a 0x34c121403781da 0x2ac23a40458e9a) (w 0x354009807f071a 0x1d3409d8385084a 0xb43a68221020e 0x1ddc1a08ab680a3)) (q (w 0x3942fe867f15a2 0xd24244803f0026 0xcac0828385084a 0x1a5434f874d0222) (w 0xb402887610126 0x4e43c3402d8eda 0x319c0e188fc807f 0xc2c24681110efa)))))) (q (q (q (q (w 0x8c3a682f70f0e 0x121c17b803e80a3 0x1d3402887610656 0x1db4016800b008a) (w 0xf201fc0f1005b 0x7c2011c02305ee 0x24c243883105ee 0x8c3b081390656)) (q (w 0x2c01f876d0e9a 0x6246e04023805a 0x8940ac8afa805b 0x23cc3e981ab00c2) (w 0x914274828f01aa 0xf046bb80591bde 0x229c5c0872f010a 0x4ec005850b0946))) (q (q (w 0x253c65b8cfa807b 0x914274828f084e 0x128c01e81a707da 0x2e0439780850a16) (w 0x4ec00582010046 0xfe00a8722807b 0x121c2558045969e 0x14e59f88a680a3)) (q (w 0x18609d845b14a5 0x184251805302c9 0x4f43b5803d14aa 0x2c0118b810402) (w 0x28cc0b8403d8276 0x2c240994053890e 0x16e4021406f969e 0x29140a786211016)))) (q (q (q (w 0x9040f388f301fa 0x145c029806f0356 0x4ec3c3830b0a16 0x21410c872e8087) (w 0x155c272804300ea 0x22244e784808087 0x10c0d0800d070e 0x2c09d855700b2)) (q (w 0x3404382188087 0x11ca029c557020e 0x336c2e0878d0b02 0x28fc5c880d50556) (w 0x121c519845b068e 0xca03cc13b0a2e 0xd4c03c403380a6 0x21403780e1019e))) (w 0x341c380330e5e 0xb428b80590f0e 0x1d34021813b0016 0x16c023007a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14429937778),(2,220453289410566),(5,16644571322),(8,986406529451647123),(10,3394493675975875969038),(12,67103463626397585247453299),(13,1581239),(14,136902151053358),(15,8781708649256550039720),(16,1139547607875936437),(17,119859653853249),(18,4612167936026800963631),(19,12618608874393092939858),(20,8634062633022300176498),(21,8670956121169920614514),(22,581901641863176219127853244481),(23,2535600813684069037527286506037300),(24,224323995410553),(27,1035946124077326450),(28,75264155639667351533183090),(30,626467483277449909024221716545),(31,5755798517901185728526),(32,58830448975883),(34,6862891407543720435726),(35,19193585671),(36,120410953375858),(37,432),(38,124258908258418),(39,1071953480082833547),(40,76472712537896452260061198),(42,118205889339418),(43,4827792911430439417477007263711374),(44,1794195),(45,2351296),(46,8117274542246028517515),(47,6494033124651959435403),(48,75264192600716640523985070),(49,69822329095781459772366963),(50,76170960549680341292859439),(52,180238),(53,7083842490719061532686),(54,105565599793200),(56,981886985562406939),(59,824194469963718682),(61,385050),(68,385046),(69,1441290432109838384),(70,105564794388494),(72,37480021213843924879679516),(73,428),(75,1135035763588489303),(77,981886985563242550),(78,4464571481384053907512),(79,5906292758),(81,871535177755743534869664563229),(82,1630361895557537869),(83,450607),(84,62871226962404327608647816),(86,106114617417873),(87,8634112154473641828406),(92,513466988409577494),(93,1425463),(95,214),(96,116562393989269),(99,7342497225312351914061631659786246),(101,864793393506443282),(102,517972787999858726),(121,1058472919313989746),(122,1842022277185683462),(123,139103993290957),(124,56630687907854),(125,1058472920589369458),(127,1842129481448529934),(128,27447713802),(131,7932937721842857205875),(140,40686628233238),(143,13356005718149585920045),(144,986391135013634187),(146,23623344205),(149,1135036313881764015),(151,1139477232084328504),(152,630798),(154,129208120270962),(155,69822218379274471164305437),(157,223),(158,15705333875),(159,1121522765482598514),(160,6287836686234260446678971253407754),(161,1040455772025577647),(162,66498742448650345417752716),(163,175926222979120),(165,819754100241612915),(173,96716463911636486173450246),(176,1139547610358931637),(180,9335169522659897999475),(185,1892527),(187,27179278346),(188,1504330933032501262),(189,9335052420824390131869),(192,3342427),(197,139104933027954),(198,4362461225),(200,9298276011422532919384),(201,12550856750),(203,14698373267),(204,128650578813027),(209,35737349513230),(210,450586),(212,139102986526891),(213,8117553798961519894667),(214,33539064528951),(224,63228831531095),(226,1117019166324744326),(227,102815948431406),(228,128657491361818),(229,1693419988130267192),(230,8486484121303363805206),(232,20771256400868921739904021242434404362),(238,120410819158130),(240,4464630029828544454721),(242,1950094376000937998),(243,14697971846),(251,9187455941986816770182),(253,1761297),(254,1925295),(256,1925351),(257,1017933924591100018),(258,1017933926738837618),(259,1491099),(260,224323995410508),(261,1711436585662906428),(263,1581110),(264,481917599077490714),(265,34456636605016344623243279),(266,102816350888050),(267,3408064),(271,15436898419),(277,105562780344367),(278,13872496542212319518776),(280,12987070813582899118120),(282,753752),(283,98967926202513),(289,1925166),(290,238),(291,1892398),(296,17833685210871661313736710),(301,67103426741923787801411699),(302,413),(305,420),(306,416),(307,424),(308,58830046847058),(310,213014),(311,986407080079966322),(312,68725315690518),(317,64987548226604016281632883),(318,15200680102428179529768),(319,227076599054383),(320,136352328237113),(322,66196437094167202287280175),(323,1837662170402971724),(324,2398346971951317467150),(326,8338914727845095194738),(327,6863013045421294633075),(328,106396024226695316515176458),(334,517972787932479526),(340,63779392733266),(342,1139547610090455154),(349,753744),(360,1121499123901980838),(363,138546586230899),(365,9335169522659562455155),(370,175926223011895),(371,14631256091),(376,986406526230118514),(379,139104932823154),(391,1121520564311597170),(392,931043344219167655751412285492),(401,517972787932512298),(402,26391433527334),(432,4665503919203952728194609931534451),(433,1585405623944298640),(435,111834936590387714158649394),(439,6863017558368448749683),(450,6107389974),(467,990912328974811250),(468,842269349062525062),(472,23623065677),(478,579423041849184339849221587059),(485,130872971774374953070288910),(486,1139547610090717298),(488,27506272503542194532073478),(492,1103481976277581939),(494,1058470171944280203),(500,58830449360938),(501,102816619380850),(503,76471679376109295541510259),(505,8191340741713736687638),(513,981904029939548275),(517,63779392602162),(518,1103501769634365555),(519,1441290429693173816),(523,76472712537912401219207283),(525,842273197487636595),(529,47834259308566),(532,481918149437284378),(533,753681),(556,517973337956999210),(558,104581233963612967367802962),(559,4243233054552609906714),(561,14362787866),(564,981886985562406926),(571,1441218405574606903),(572,19193880587),(585,1139547609553887346),(588,7626485627222915987498670978637868),(590,224306613780509),(593,139103053766856),(598,1842007985212497967),(607,886458769066929894236673728519),(608,1711436585662898236),(631,139104932815061),(642,13208413748962376736809),(652,19194314778),(656,1630433370859986986),(663,15906463915),(676,4575283464424284061736),(755,1441220604597854264),(759,213856219643910),(763,213308745809960),(765,222652312666118),(766,224851335921670),(767,224853617901608),(768,3449143),(771,3547451),(778,27202970889757340920266758),(779,3318043),(781,1139531116678127770),(783,75263823593769874975285383),(788,3547423),(791,3186983),(792,213310893555784),(803,3547439),(805,1918682085339255078928),(826,3547457),(829,8389353552),(834,3383631),(836,3514703),(842,3514711),(847,3514715),(857,3449191),(858,3481959),(863,3416427),(864,1540287703248683063),(873,3449203),(900,1053964373293752467),(904,193522435817501),(907,1035948325248360595),(914,175926223011888),(946,292766964349321230),(949,1121523315976364201),(966,3383583),(1004,92919940562998),(1015,19193585678),(1020,1044962122311065775),(1022,3514721),(1025,3481935),(1030,3099395317540793450536),(1046,1117010367546597430),(1048,3514655),(1073,1035930179346415643),(1080,8634076146023963771018),(1081,8486484158686758821927),(1087,1711436585663037469),(1092,1071985919098314891),(1097,139102986346675),(1099,3481963),(1103,102816619380883),(1112,8486502191235264069766),(1116,999919527894032538),(1138,9335110969269954388122),(1139,126456051392551),(1145,118209782145162),(1147,23623311433),(1156,8634076146574324023435),(1158,1441220604597829661),(1192,1121523865061089449),(1195,157236001693722),(1198,968376736571383955),(1202,139104597221587),(1208,11585037213481465954351),(1228,14161502355),(1239,1842040971433844776),(1260,157240565358647),(1262,68723839295536),(1264,139103053611165),(1280,157235599204378),(1283,999917878961684551),(1284,14020966716625669070901),(1286,1071983720075436198),(1287,120409074057373),(1300,129205167038618),(1301,999920078253408331),(1305,121510733349021),(1307,8191327264457543311495),(1312,1540294300318351379),(1313,136903762043084),(1330,968376736504135827),(1351,131407344877615),(1354,9335169523761758757043),(1357,157236001693710),(1374,139104932954293),(1384,224306345467980),(1385,102816082509963),(1386,13355960682153648021546),(1388,224854087524358),(1389,1441220608355999797),(1391,1747432393037717551),(1392,222657211752454),(1393,1819489987075645487),(1394,120409073991837),(1409,12550750355),(1412,16912711773),(1432,1049460773398061206),(1438,15503966254),(1439,139102986543277),(1441,1414190210337841178),(1447,12483526683),(1463,995415378779332754),(1465,139104597393580),(1479,8670987648018593210506),(1509,8191345281055680061597),(1518,9335052420824926757018),(1521,134704335896755),(1523,16644751449),(1529,106115221545133),(1535,9187478466036227449016),(1543,175926223011896),(1589,8191345281055143190685),(1609,999919527893614667),(1635,16040943662),(1637,183623408468015),(1638,102266997989527),(1645,19193520150),(1648,222654258888719),(1669,213858971246598),(1674,8389263389),(1675,4362567736),(1684,767614100285683728870908674075),(1702,139104932937909),(1744,58829979230222),(1766,139104060399773),(1772,190222692999197),(1775,157234122432526),(1783,128655343083563),(1793,15435751495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539801 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1d9423e807500ad 0x1c8c112811b1466 0xc2c09b804f01aa 0x1643c3800d051e) (w 0x4ec0c2855b0a16 0x614083814304f6 0x112019c00b027a 0xfa021c4871466)) (q (w 0x18a01fcb4f1612 0x11602c81e711e6 0x112027c0d703a1 0x142c021803f0356) (w 0xcc39780850016 0x8c3a6803d005a 0x336c3c6827c8067 0xa240278229044e))) (q (q (w 0x1e1c022830b006a 0x21426b82971bde 0xcc09e87f90e5e 0x1d34011803d005a) (w 0x3a456c8286805b 0xce3c38271024a 0xe2016c02d017d 0x3cc506833903ba)) (q (w 0xe1c07d800d0312 0x80c187801f0702 0x7e2ab81350ed6 0x1cbc04280510ba9) (w 0xe6005818b02e6 0xa5c0b980650e5d 0xb40058039003e 0x5200fc0230e9a)))) (q (q (q (w 0x8d200ac71f10c6 0xe6243802d95a2 0x70201ec2870ef5 0x28ac07c403f95a2) (w 0xb401e84870087 0x121c2558014805b 0xf608d805c802b 0x562022c2d906dd)) (q (w 0x17c1f280c1007a 0x12ac390403d9212 0x15b42c084cd0baa 0xae468b82eb0816) (w 0x3544588361079e 0x20c4034814f1bbe 0x41c13186d30126 0x17a027c13b03fa))) (q (q (w 0x1c340f38165044a 0x146255806d02b2 0x79c0b282370079 0x1d4028813b0e1a) (w 0x7ec0b081fd009e 0x8c00f874d0eee 0xf60058045020e 0x1df42208a070539)) (q (w 0x2032022c13b046a 0x159c19f819f0506 0x27742f38497023e 0x1e1c266829d019a) (w 0x1b4c12e866b0efa 0xf3c0b3804504c6 0x34458828f07ba 0x87c098806901aa))))) (q (q (q (q (w 0x11609d81070e2e 0x66c1178d0b0c91 0x27742f3811f00ee 0x1df43c384cd0616) (w 0x13e0fd825d0cd6 0x20c02783dd0019 0x7fc083803d008a 0x85c35f8717043e)) (q (w 0x8c00f874d0eee 0x89c06d815a807b 0x1ec044806b0452 0x19ac01e872f010a) (w 0xfa01ec74d04ba 0x1a40a780e915b2 0x11604988310262 0xfc09683c30121))) (q (q (w 0x1a541a18a410196 0x49401f404f8126 0x20c03f85fd009e 0x1a9c1a18a41008a) (w 0x1ddc049869504ba 0x11843a6803d0ec2 0x134201ec01f0046 0x3201fc3cd03fa)) (q (w 0x33345ff402b8056 0x3bc01584d1040a 0xbc445c84b91466 0xfc09f803708fe) (w 0x1da015c13b0092 0x1e1c185802b01fa 0x7c024803f0e9a 0xae0058023007a)))) (q (q (q (w 0x1d843bb80df0171 0xf400f84610056 0xcec137402b8046 0x35407781f70232) (w 0x121417888b906e6 0x332a01fc13b0092 0x12a419d83a706e6 0x79c479861f087e)) (q (w 0x189440182850236 0x4fc01f80fd029e 0x1d340428049006e 0x542ea40378276) (w 0xe402140158316 0xb409d8131002a 0x1a9c07e80e915b2 0x97403d80890262))) (q (q (w 0x2143a680370ec2 0x2c015872f0276 0x2e011803d003e 0x24c4188cdb1679) (w 0x7e056872e802b 0xd1c66584a31455 0x52011c13b0676 0x56107813b01ba)) (q (w 0x34a40b780250ef5 0x6fc39e825308be 0x12c32382630c02 0x15046e68714804b) (w 0x1ce404284591bbe 0x34a2015c1bf0036 0xac129845f11ce 0x18040498831037e)))))) (q (q (q (q (q (w 0x94025864704c6 0xae00d80150efa 0x93c18e85fb0ccd 0x2d0c040807d0166) (w 0x4b41c289710852 0x1cdc038846908b2 0x6fc18f87390136 0x5400d804b0c0e)) (q (w 0x25c44398d28805b 0xac016825308be 0x191c30380250b8a 0x6c131804b0c02) (w 0x963be81bf002a 0xfca015c0fd08c5 0x255c07e80eb0892 0xb609d80931062))) (q (q (w 0x12ac6e685210901 0xb410740378276 0x1cbc012828d0ec2 0xb600a801b09a2) (w 0xe1410882130851 0x6c038873708d2 0xb439780250efa 0x1e1c02a876c8073)) (q (w 0x20c417389570ec2 0x67c128403d8126 0xc74096845d0622 0x199c36b83cf03d2) (w 0x3384156804d064a 0x92c14d829900fa 0x53c07180e70492 0xb9c13682110852)))) (q (q (q (w 0x20c434f803d0b8a 0xe412e80930dba 0x6fc00a84d1063e 0xb439780250efa) (w 0x1a3c25f8004804b 0x5042c083fd07be 0x133408f856d0ad2 0x94c3bb878706ce)) (q (w 0x98c36986b30c02 0x44400a82650d7e 0x1d82002c109021a 0x6c002828d0066) (w 0x974353877d09a2 0x6941738015041e 0xab41714005841e 0x58c0af8bf30816))) (q (q (w 0xe942a9858117c6 0xbbc1e785d50902 0xdc5ee84ab1b9a 0x1afc268801b169e) (w 0x4ec07e801504ca 0x83c00281a505ce 0xc8a002c0250efa 0x7f4002401586e6)) (q (w 0x163a6820f0176 0x15b41e78c9307d1 0x9609d82630da6 0x10fa016c13b0879) (w 0x4ec21b40338276 0xe609d88e4806f 0x2cc201ec13b04b5 0x4ec5e5403f8276))))) (q (q (q (q (w 0x11609d88708087 0x2f72024c13b0389 0x4ec51b404d8276 0x14609d8c6a809f) (w 0x1c22029c13b0779 0x4ec30f40578276 0x6609d801880b3 0x1cba02ec13b02f5)) (q (w 0x754397405f8472 0x1960e9872e80c7 0x1cba035cad30e5d 0xfbc397406d971e) (w 0x1c6095872e80df 0x23203ac3a90e5d 0x7fc030407783fe 0x1e6002875880c3))) (q (q (w 0x19ac15f81ad05c9 0x6643bb407d84ba 0x1d3403e807880ff 0x2065b782f680fb) (w 0x1cf2041c5451019 0x2c03c407d80fa 0x182002c00500fa 0x17fc24e400b8a16)) (q (w 0x1e6174800480c3 0xca407e805f0a31 0x71c037816905fe 0xf645b9406f800a) (w 0x106c17e8b0300fb 0xb6a037c00500de 0x1450784ab1126 0xe541898548810f)))) (q (q (q (w 0x116423b831707d2 0x1c8c3be807f0a0a 0x19ac39e87770f0a 0x21c13386b504ba) (w 0x21e3ac85c50372 0x12ac026852f1529 0x1408e805d141e 0x18a40378086809b)) (q (w 0x140e382430096 0xc5c22780a2810f 0x11dc28288f7025e 0x1e14391828100fe) (w 0x1a9c335873d0eee 0x1d6413386b504ba 0x1bc043800515ca 0x21e121804b0c52))) (q (q (w 0x34541f483b501fd 0x1cf43c3807f0062 0x12c314825d0d4e 0x1fc16b82a8811b) (w 0x1c8c08e8045079e 0x143be8785011a 0x23e00281b900ca 0x20a048cae50009)) (q (w 0x1414126887f089e 0xb5c09288f70e22 0x1ddc3c3807f06ce 0x97437386a70e7a) (w 0x98c36982670d6a 0x24439187850107 0x90c043808f0efa 0x1ddc2668024810f))))))) (q (q (q (q (q (q (w 0x1408e8a0f0492 0x8400e8164811f 0x23c3be401d800a 0xed43f740218372) (w 0x1fc39183e91a2a 0x74010873d0f0e 0x12c31481b9038e 0x1404382430efa)) (q (w 0x861808004803b 0x7600e808f840e 0x65c3bb80150031 0x9840024015800a) (w 0x18e03180048033 0x1204ac11d0009 0xbf4002409985f2 0x28617f80048137))) (q (q (w 0x12051c0790225 0x19400240ab838e 0x2b610a800480cb 0x1205bc9990009) (w 0x2c0c00240b99452 0x1ae03580048177 0x12036c06d0009 0x1e430a40438086)) (q (w 0x3064ae8004817b 0x12028c0510009 0x227c00240c394ca 0x3260c98004818b) (w 0x1202bc0570009 0xfac00240cb85a2 0x33e20d8004819b 0x12038c0710009)))) (q (q (q (w 0x44002407580ea 0x17602e80048023 0x31a001c0030009 0x484002407980f2) (w 0x31e121877c800b 0x17602e84ab0351 0x9b42eb80d5082d 0x440a580a101fa)) (q (w 0x276400a4011957a 0x15041b980110ec2 0x1ddc03f845907d2 0x6e402586290e7a) (w 0x4606380870486 0x95415d80bd1401 0x2540288025090e 0x18a40238461025a))) (q (q (w 0xfa41bd83730096 0x10ac15e864a802b 0x2c24045890d1412 0x11642a280150e46) (w 0x1d643bb878700fe 0x974373866b0e7a 0x7412180c70022 0x2bc2b640118372)) (q (w 0x5607180b3016a 0xa2008c011011d 0x108a00ec2050132 0x3f402283cf1c06) (w 0x12c31480eb12ae 0x19400e87610e7a 0x76008824309a2 0x82008c0110005))))) (q (q (q (q (w 0x32400e80110056 0x111c36087788023 0x763b08027105a 0x2ac03a801905b5) (w 0x1ac10f806d0142 0x2403e40198022 0x1b405080ab0032 0x84008806b043e)) (q (w 0x6623b873c8013 0x72c22780a5005d 0x1fc3c3867b049a 0xb5c14083670322) (w 0x1b743bb876d0e7a 0x1b4c133889704ba 0x19d43be801904c6 0x5541b140198096))) (q (q (w 0x1c8c00f8362804b 0x1c412e86a7011a 0x1c43be8785043e 0x643ac401f843e) (w 0x6e400f80198f0a 0x4410f800900e2 0xf4400e40098042 0xec402388f70ec2)) (q (w 0x1db439e800308f2 0x12c31480090022 0x24c34a825d0d4e 0x255c3b040098f0a) (w 0x1db200ec73d0006 0x18c3be877715aa 0x4413388970372 0x331c444806c803f)))) (q (q (q (w 0xcb402f81c8804f 0x1a9c0418723004a 0x1df4037878504ba 0x9c025862901fa) (w 0x960088009043e 0x33c05d807d0135 0x2410f8027003e 0x9c01280190022)) (q (w 0x660048011043e 0x6402586290039 0x1cf2004c00901fa 0x1fc3be8079008e) (w 0x90c3b6810b021e 0x99c44b804b0c52 0x1fc03c877c8033 0x54009876d08f2))) (q (q (w 0x90c00c814d029e 0x99c44b804b0c52 0x202009c2630da6 0xab41e680ad0926) (w 0x2412184d10026 0x11c03c40098022 0x42c087807f0efa 0x18a410f807100aa)) (q (w 0x4e13388970096 0xf5c54d83b508cd 0x19ec24680130ec2 0x18a434f87870eda) (w 0x4e02580930e7a 0xec424683d104d1 0x7343c3877d008e 0x2a6c04f803b088a)))))) (q (q (q (q (q (w 0xc3b0895701d6 0x12c12e86290d4e 0x2400982430e7a 0x111c0f040038022) (w 0xe06480028013 0xa008c05d0121 0x8c0bc4003848e 0xa009c0030676)) (q (w 0x24200ac73d014e 0x5fc0654019809a 0xf2c044401d85b2 0x1200fc0850096) (w 0x16401f81e712a2 0x3dc30d8a430672 0x9607a81808047 0x36c07e80230eda))) (q (q (w 0x1a403d80d501ae 0x8e0018015010a 0x8c468b89af0411 0x24c0c682270ffa) (w 0x2143c38131003e 0xc00d80230eb2 0xdb4054401f802a 0xce4039804f06ca)) (q (w 0x6c00c861b0072 0x2c40124007800e 0x1db405c80068033 0x89407e800f0032) (w 0x68c03d80770092 0x6c042875900d2 0x80400f8003002a 0x2b6c2568030800f)))) (q (q (q (w 0x1e1c3c281a30033 0x12c3fe8675010a 0x7c00387590126 0x2fc00a80030036) (w 0x7e59f8058800f 0xdc01e840d12c9 0x30c27980328047 0x79a012c0ed016e)) (q (w 0x1427784a3003e 0x290a00fcd4d02ca 0x1c8c01189e1167e 0x1a840bc8dd90676) (w 0x8e3b6877d0d16 0x3f42eb81f50041 0x18a4391814f13c2 0x7c3b680231b42))) (q (q (w 0x5943be80250016 0x914547876b1a9a 0x5405f813d0006 0x2e0018085000e) (w 0x4416480610e45 0x110420182350932 0x1a24009802d0066 0x8a4113825d0dba)) (q (w 0x3f403480d50346 0x24c3fe88f700f6 0x12008c4d70006 0xae402982b50fb2) (w 0x2f9c004809d0eda 0xa5c26b80110ec2 0x3543c2801b0eb2 0x1ec07e80c500d2))))) (q (q (q (q (w 0x113c11640058006 0x17bc2fb86310592 0x1fc0248041001e 0x8a405888f7000a) (w 0x1ec3fe86dd044e 0x9740d1813100d2 0x1df400587850126 0x5400d80850eb2)) (q (w 0x512002c0070006 0x2c24021806707ca 0x16240b2820b090e 0x3f410485ff04ee) (w 0x303c335878d029e 0x8a4113822b003a 0x1bb4001801b0eb2 0x263c386b1024a))) (q (q (w 0x1db2005c1250411 0x17fc00485890982 0x1ac4376800b135e 0x1d6411482270f0e) (w 0x832004c0030036 0x28c0dc800102ea 0x614b84610122 0x1db40bc801715c1)) (q (w 0x18bc35386850002 0x2b8c56f800b0c2e 0x53c18a89af0162 0x2434607840f02a2) (w 0x2433a86470c52 0x1d6411484d70f0e 0x542000c0030036 0x2b8c358862902ee)))) (q (q (q (w 0x3401a82c70462 0xae406580c10312 0xc11382290002 0x600d87590f0e) (w 0x1c940a382cb135d 0x1ac4005827f0cd6 0x1e1c001800103ca 0xa42000c01b0eb2)) (q (w 0x20c407e8053006a 0x4c403d86a700ae 0x1d8412e80970126 0x822004c787010a) (w 0x1ec3fe80410202 0x1fc049813100d2 0x1df43c380030002 0x19d43fe80188003))) (q (q (w 0x1e1402580930346 0x1e1c3ac80090002 0x5400d8005010a 0x332000c0070006) (w 0x214000814f01fa 0x600a805b0006 0x801b0029 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h76 h79 h94 h95 h97 h112 h120 h123 h125 h128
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2539801 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1130,(R u34 Z2131 34),Z3333⟩,⟨(R u15 Z317 15),(R u18 Z1302 18),(R Z2326 u125 125),Z3665⟩,⟨(R u15 Z620 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2647,Z3902⟩,⟨Z953,Z1886,Z2965,Z4161⟩⟩,⟨⟨(R u65 Z125 65),(R Z1180 u95 95),(R (R Z2195 u47 47) u59 59),Z3462⟩,⟨Z401,(R (R Z1364 u31 31) u59 59),Z2354,Z3741⟩,⟨Z664,(R (R Z1629 u16 16) u31 31),(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R Z3016 u114 114),(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1231 u120 120),Z2223,Z3539⟩,⟨(R u65 Z441 65),Z1401,(R u48 (R Z2456 u47 47) 48),Z3806⟩,⟨(R Z720 u94 94),Z1754,Z2753,Z4049⟩,⟨Z1043,Z2011,(R Z3121 u123 123),Z1043⟩⟩,⟨⟨Z277,Z1267,Z2276,Z3591⟩,⟨(R u12 Z522 12),(R Z1443 u76 76),Z2621,Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2920,(R (R Z4120 u56 56) u120 120)⟩,⟨Z1076,(R Z2088 u33 33),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3341⟩,⟨Z332,(R u82 Z1316 82),(R u48 Z2330 48),Z3686⟩,⟨(R u15 Z630 15),Z1503,(R (R Z2673 u50 50) u56 56),Z3912⟩,⟨Z963,(R (R Z1900 u97 97) u103 103),Z2972,Z4167⟩⟩,⟨⟨(R u65 Z129 65),Z1187,Z2201,Z3467⟩,⟨Z405,Z1370,Z2364,Z3759⟩,⟨(R Z668 u79 79),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2730,Z3960⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3087,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1235,(R u48 (R u12 Z2230 12) 48),Z3545⟩,⟨(R u65 Z449 65),Z1407,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3816⟩,⟨(R u15 Z735 15),Z1781,(R (R Z2779 u50 50) u56 56),Z4059⟩,⟨Z1052,(R (R (R Z2058 u103 103) u112 112) u120 120),(R Z3198 u61 61),Z1052⟩⟩,⟨⟨Z288,Z1274,(R Z2298 u47 47),Z3613⟩,⟨(R u15 Z530 15),Z1447,Z2627,Z3874⟩,⟨Z922,(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z4127⟩,⟨(R u18 Z1087 18),Z2096,(R u63 (R u48 Z3270 48) 63),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1159,(R u98 Z2157 98),Z3437⟩,⟨(R (R Z351 u79 79) u103 103),(R u82 Z1329 82),Z2335,Z3706⟩,⟨(R u15 Z634 15),Z1510,(R (R Z2695 u114 114) u120 120),Z3916⟩,⟨(R Z967 u81 81),(R u34 Z1906 34),Z2994,(R Z967 u81 81)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1210,Z2209,Z3493⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),(R Z2376 u112 112),Z3764⟩,⟨(R Z694 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2738,Z4034⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R Z3096 u59 59),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u48 (R u12 Z2236 12) 48),Z3560⟩,⟨(R (R Z507 u66 66) u76 76),Z1421,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3835⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1795 u97 97) u103 103),Z2799,Z4063⟩,⟨Z1059,Z2065,(R (R Z3224 u125 125) u128 128),Z1059⟩⟩,⟨⟨(R Z296 u66 66),(R Z1283 u81 81),Z2303,Z3617⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1469 u31 31) u61 61),Z2636,Z3881⟩,⟨Z937,Z1850,Z2947,Z4131⟩,⟨(R u82 Z1103 82),Z2109,Z3318,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1171,Z2170,Z3452⟩,⟨Z388,Z1344,(R u48 Z2342 48),Z3733⟩,⟨Z652,Z1515,Z2710,Z3946⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),Z3003,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z201 1),Z1216,(R Z2219 u123 123),Z3500⟩,⟨(R u1 Z424 1),Z1394,(R Z2381 u112 112),Z3799⟩,⟨Z710,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2748 u125 125),Z4044⟩,⟨Z1023,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3117,Z1023⟩⟩,⟨⟨Z244,(R Z1260 u17 17),Z2252,Z3575⟩,⟨(R u12 Z515 12),Z1429,Z2610,Z3849⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u34 Z1810 34),(R u127 Z2847 127),(R (R Z4075 u56 56) u120 120)⟩,⟨Z1069,Z2077,(R (R Z3228 u94 94) u125 125),Z1069⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u18 Z1290 18),Z2311,Z3632⟩,⟨(R (R u12 Z588 12) u16 16),Z1490,Z2643,Z3885⟩,⟨Z949,(R u39 Z1867 39),(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3324,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1132,(R u34 Z2132 34),Z3335⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1303 18),(R Z2327 u125 125),Z3670⟩,⟨(R u15 Z621 15),(R (R Z1499 u95 95) u125 125),Z2655,Z3903⟩,⟨Z960,Z1887,Z2966,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1181 u95 95),(R (R Z2196 u47 47) u59 59),Z3463⟩,⟨Z402,(R (R Z1366 u31 31) u59 59),Z2361,Z3745⟩,⟨(R Z665 u79 79),(R (R Z1630 u16 16) u31 31),(R (R Z2726 u55 55) u61 61),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R Z3017 u114 114),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1232 u120 120),(R u48 Z2224 48),Z3540⟩,⟨(R u65 Z443 65),Z1403,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3809⟩,⟨(R Z721 u94 94),(R u39 Z1763 39),Z2761,Z4050⟩,⟨(R Z1044 u17 17),(R u48 (R u39 Z2013 39) 48),(R (R Z3122 u123 123) u128 128),(R Z1044 u17 17)⟩⟩,⟨⟨Z281,Z1268,Z2283,Z3595⟩,⟨(R u15 Z524 15),(R Z1444 u76 76),Z2623,Z3866⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2922,Z4121⟩,⟨(R u18 Z1077 18),(R Z2089 u33 33),(R u63 Z3265 63),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3375⟩,⟨(R Z347 u79 79),(R u82 Z1322 82),(R u48 Z2331 48),Z3688⟩,⟨(R u15 Z631 15),Z1504,Z2681,Z3913⟩,⟨(R Z964 u81 81),(R (R Z1901 u97 97) u103 103),(R Z2989 u50 50),(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1190,Z2203,Z3488⟩,⟨Z406,Z1375,Z2365,Z3760⟩,⟨(R Z670 u79 79),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2732,Z4024⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R Z3092 u59 59),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1236,(R u12 Z2232 12),Z3546⟩,⟨(R u65 Z450 65),(R u12 Z1411 12),Z2488,Z3817⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1792,Z2787,Z4060⟩,⟨Z1053,(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z3200 u61 61),Z1053⟩⟩,⟨⟨Z289,Z1277,(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨(R u15 Z531 15),Z1453,Z2630,Z3875⟩,⟨Z926,(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z4128⟩,⟨(R u18 Z1088 18),Z2102,(R u63 Z3271 63),(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1162,(R u98 Z2158 98),Z3439⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1334 82),Z2337,Z3719⟩,⟨Z643,Z1512,(R (R Z2696 u114 114) u120 120),Z3917⟩,⟨Z970,(R u34 Z1910 34),Z2995,Z970⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1211,Z2211,Z3495⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),(R Z2377 u112 112),Z3787⟩,⟨(R Z695 u16 16),(R u98 Z1735 98),Z2739,Z4035⟩,⟨(R u82 Z1011 82),Z1955,Z3111,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u48 Z2240 48),Z3561⟩,⟨(R (R Z509 u66 66) u76 76),Z1424,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3837⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1799,(R (R Z2802 u114 114) u120 120),Z4064⟩,⟨Z1063,Z2067,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1063⟩⟩,⟨⟨(R Z298 u66 66),(R Z1285 u81 81),Z2304,Z3618⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1470 u31 31) u61 61),Z2639,Z3882⟩,⟨(R Z940 u17 17),Z1852,Z2948,Z4132⟩,⟨(R u82 Z1108 82),(R Z2112 u97 97),Z3319,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1176 u95 95),Z2174,Z3456⟩,⟨Z393,Z1355,(R u48 Z2343 48),Z3735⟩,⟨Z653,Z1516,Z2719,Z3950⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z3004,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1222,(R Z2220 u123 123),Z3524⟩,⟨(R u65 Z434 65),Z1395,(R u127 Z2420 127),Z3800⟩,⟨Z712,Z1746,(R Z2750 u125 125),Z4045⟩,⟨Z1025,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z1025⟩⟩,⟨⟨(R Z272 u2 2),Z1262,Z2257,Z3578⟩,⟨(R u15 (R u12 Z517 12) 15),Z1433,(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u34 Z1811 34),(R u127 Z2850 127),Z4077⟩,⟨(R Z1070 u81 81),Z2080,(R (R Z3229 u94 94) u128 128),(R Z1070 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1293 18),(R Z2323 u125 125),Z3635⟩,⟨(R (R u12 Z590 12) u16 16),(R (R Z1494 u94 94) u95 95),(R Z2644 u123 123),Z3886⟩,⟨Z950,(R u39 Z1868 39),(R (R Z2961 u123 123) u125 125),Z4157⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),Z3325,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1135,(R u34 Z2134 34),Z3337⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1305 18),(R Z2328 u125 125),Z3680⟩,⟨(R u15 Z622 15),Z1501,Z2656,Z3907⟩,⟨Z961,Z1888,Z2968,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2197,Z3464⟩,⟨Z403,(R (R Z1367 u31 31) u59 59),Z2362,Z3756⟩,⟨(R Z666 u79 79),(R (R Z1631 u16 16) u31 31),Z2727,Z3958⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3071,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1233 u120 120),(R u48 Z2228 48),Z3542⟩,⟨(R u65 Z446 65),(R u12 Z1404 12),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3811⟩,⟨(R Z722 u94 94),(R u39 Z1764 39),Z2762,Z4054⟩,⟨(R Z1046 u17 17),(R u48 (R u39 Z2016 39) 48),Z3177,(R Z1046 u17 17)⟩⟩,⟨⟨Z283,Z1271,Z2285,Z3596⟩,⟨(R u15 Z525 15),(R Z1445 u76 76),Z2624,Z3868⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),Z2932,Z4122⟩,⟨(R u18 Z1081 18),Z2091,(R u63 (R u48 Z3267 48) 63),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3397⟩,⟨(R (R Z348 u79 79) u103 103),(R u82 Z1323 82),(R u48 Z2332 48),Z3697⟩,⟨(R u15 Z632 15),Z1507,Z2682,(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z965 u81 81),(R (R Z1904 u97 97) u103 103),(R Z2990 u50 50),(R Z965 u81 81)⟩⟩,⟨⟨Z139,Z1196,Z2205,Z3489⟩,⟨(R u1 Z408 1),Z1381,Z2374,Z3762⟩,⟨Z671,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2733,Z4029⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R Z3093 u59 59),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1239,(R u12 Z2233 12),Z3553⟩,⟨(R u65 Z452 65),Z1412,Z2499,Z3823⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1793 u97 97) u103 103),Z2788,(R (R Z4061 u56 56) u120 120)⟩,⟨Z1057,(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z3201 u61 61),Z1057⟩⟩,⟨⟨Z293,Z1280,(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨Z554,Z1455,Z2632,Z3879⟩,⟨Z934,(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u18 Z1089 18),Z2103,(R u63 (R u48 Z3274 48) 63),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1167,(R u98 Z2160 98),Z3445⟩,⟨(R Z377 u16 16),(R Z1337 u94 94),Z2339,Z3722⟩,⟨Z650,Z1513,(R (R Z2699 u114 114) u120 120),Z3944⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z2997,(R u18 Z971 18)⟩⟩,⟨⟨Z194,Z1213,Z2214,Z3496⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R Z2378 u112 112),Z3789⟩,⟨Z701,(R u98 Z1736 98),Z2742,Z4039⟩,⟨(R u82 Z1012 82),(R u39 Z1962 39),Z3112,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R u48 (R u12 Z2241 12) 48),Z3572⟩,⟨Z512,Z1425,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3840⟩,⟨Z817,(R u34 Z1800 34),(R (R Z2805 u114 114) u120 120),Z4069⟩,⟨Z1064,Z2070,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1064⟩⟩,⟨⟨Z300,(R Z1286 u81 81),Z2306,Z3619⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1471 u31 31) u61 61),(R Z2641 u123 123),Z3883⟩,⟨(R Z941 u17 17),(R u39 Z1854 39),Z2958,Z4153⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3321,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1177 u95 95),(R (R Z2191 u47 47) u59 59),Z3458⟩,⟨Z395,(R Z1362 u31 31),(R u48 Z2344 48),Z3738⟩,⟨Z654,Z1526,(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨(R u18 Z982 18),(R u34 Z1918 34),(R Z3013 u114 114),(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1225,(R Z2221 u123 123),Z3536⟩,⟨(R u65 Z437 65),Z1399,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3801⟩,⟨(R Z718 u94 94),(R u39 Z1751 39),(R Z2751 u125 125),(R (R Z4046 u56 56) u120 120)⟩,⟨Z1032,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z1032⟩⟩,⟨⟨Z275,Z1264,(R (R Z2271 u76 76) u112 112),Z3579⟩,⟨(R u15 (R u12 Z518 12) 15),Z1438,(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),(R (R Z2855 u103 103) u120 120),Z4078⟩,⟨(R Z1072 u81 81),Z2083,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1297 18),Z2324,Z3639⟩,⟨Z618,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2645 u123 123),Z3900⟩,⟨Z951,Z1872,(R Z2962 u123 123),(R (R Z4158 u56 56) u120 120)⟩,⟨(R Z1126 u94 94),(R u34 Z2125 34),Z3327,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3339⟩,⟨Z329,(R u18 Z1306 18),Z2329,Z3684⟩,⟨Z628,Z1502,(R (R Z2670 u50 50) u56 56),Z3908⟩,⟨Z962,Z1898,Z2969,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1184,Z2200,Z3465⟩,⟨Z404,Z1369,Z2363,Z3758⟩,⟨(R Z667 u79 79),Z1649,Z2729,Z3959⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3085,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1234 u120 120),(R u48 Z2229 48),Z3543⟩,⟨(R u65 Z447 65),(R u12 Z1406 12),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3813⟩,⟨(R Z723 u94 94),Z1780,(R (R Z2776 u50 50) u56 56),Z4055⟩,⟨Z1051,(R u48 (R u39 Z2020 39) 48),Z3196,Z1051⟩⟩,⟨⟨Z287,Z1273,(R (R Z2297 u47 47) u61 61),Z3603⟩,⟨(R u15 Z529 15),(R Z1446 u76 76),Z2626,Z3873⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z4123⟩,⟨(R u18 Z1083 18),Z2093,(R u63 Z3268 63),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,Z1156,(R u98 Z2154 98),Z3434⟩,⟨(R (R Z350 u79 79) u103 103),(R u82 Z1328 82),(R u48 Z2333 48),Z3703⟩,⟨(R u15 Z633 15),Z1509,Z2693,Z3915⟩,⟨(R Z966 u81 81),Z1905,Z2992,(R Z966 u81 81)⟩⟩,⟨⟨Z141,(R Z1205 u56 56),Z2207,Z3491⟩,⟨(R u1 Z411 1),(R Z1388 u95 95),Z2375,Z3763⟩,⟨Z690,(R (R Z1657 u95 95) u128 128),Z2736,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R Z3094 u59 59),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1242,(R u48 Z2235 48),Z3559⟩,⟨Z459,(R u12 Z1413 12),Z2525,Z3830⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),Z2789,Z4062⟩,⟨Z1058,Z2064,Z3220,Z1058⟩⟩,⟨⟨(R Z295 u66 66),(R Z1282 u81 81),(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨Z558,Z1464,Z2633,Z3880⟩,⟨Z935,(R u98 Z1841 98),Z2946,Z4130⟩,⟨(R u18 Z1094 18),Z2106,Z3317,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1168,(R u98 Z2161 98),Z3447⟩,⟨Z381,Z1341,(R u48 Z2341 48),Z3724⟩,⟨Z651,Z1514,Z2700,Z3945⟩,⟨(R u18 Z972 18),(R u34 Z1912 34),Z2998,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1214,(R Z2217 u123 123),Z3498⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R Z2379 u112 112),Z3794⟩,⟨Z706,(R u98 Z1739 98),(R Z2747 u125 125),Z4040⟩,⟨Z1021,(R u39 Z1965 39),Z3113,Z1021⟩⟩,⟨⟨(R u65 Z239 65),(R Z1259 u17 17),(R u48 (R u12 Z2242 12) 48),Z3574⟩,⟨(R u15 (R u12 Z513 12) 15),Z1427,Z2594,Z3848⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u34 Z1802 34),(R u127 Z2843 127),Z4074⟩,⟨Z1065,Z2076,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1065⟩⟩,⟨⟨(R u15 Z308 15),Z1288,Z2309,Z3620⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1473 u31 31) u61 61),(R Z2642 u123 123),Z3884⟩,⟨Z948,(R u39 Z1866 39),(R (R Z2959 u123 123) u125 125),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u82 Z1114 82),(R Z2115 u97 97),Z3323,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1179 u95 95),(R (R Z2193 u47 47) u59 59),Z3460⟩,⟨Z400,(R (R Z1363 u31 31) u59 59),(R u48 Z2345 48),Z3739⟩,⟨Z663,Z1606,(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),(R Z3015 u114 114),(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1230 u120 120),(R Z2222 u123 123),Z3538⟩,⟨(R u65 Z440 65),(R u12 Z1400 12),(R u48 Z2446 48),Z3803⟩,⟨Z719,(R u39 Z1752 39),(R Z2752 u125 125),Z4048⟩,⟨Z1038,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z1038⟩⟩,⟨⟨Z276,Z1265,(R (R Z2275 u76 76) u112 112),Z3589⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z1441 u76 76),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2912,Z4118⟩,⟨(R Z1074 u81 81),(R Z2086 u33 33),(R u127 Z3260 127),(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1299 18),(R Z2325 u125 125),Z3641⟩,⟨(R u15 Z619 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2646 u123 123),Z3901⟩,⟨Z952,(R Z1877 u33 33),(R (R Z2964 u123 123) u125 125),Z4160⟩,⟨Z1129,(R u34 Z2126 34),Z3328,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
