import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906250925) (lf 5973286937) (lf 3424567)) (node (lf 81605370723237347941498886) (lf 170427993702438) (lf 1859683) (lf 3482023)) (node (lf 100065759912070) (lf 127007486173319) (lf 139104127639725) (lf 1523770)) (node (lf 1482921) (lf 999913480378728590) (lf 70926889492573) (lf 1482921))) (node (node (lf 11208351879) (lf 96218744414351) (lf 190221686226970) (lf 3342663)) (node (lf 97317584773263) (lf 136351522816152) (lf 127558852591782) (lf 3416479)) (node (lf 3959644179) (lf 15638143177) (lf 13577380161132188991536) (lf 126457662455886)) (node (lf 127005875298439) (lf 132505178595533) (lf 139104127525053) (lf 127005875298439))) (node (node (lf 2885804043) (lf 797232803100295312) (lf 139103322218653) (lf 3391835)) (node (lf 10403111059) (lf 1126003273486450842) (lf 1117024664621465768) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 128656552321162) (lf 24831230002) (lf 138554169589866)) (node (lf 15637749897) (lf 8855378520966094717072) (lf 3187075) (lf 15637749897))) (node (node (lf 95117487743115) (lf 100067639189650) (lf 12987084341976047943712) (lf 3408231)) (node (lf 954862087519248530) (lf 1135011022027194524) (lf 130307900137643) (lf 113260167282716)) (node (lf 6509830173) (lf 8707854109071898132620) (lf 2039929) (lf 6509830173)) (node (lf 129204361715851) (lf 14832803989) (lf 3473695) (lf 129204361715851)))) (node (node (node (lf 9799024774) (lf 8707709976289488486540) (lf 66526963769417) (lf 3440955)) (node (lf 113809185431687) (lf 12282388647) (lf 1917155) (lf 3473779)) (node (lf 48930482233367) (lf 1646665) (lf 132507057627309) (lf 128655343566906)) (node (lf 56628003282983) (lf 53331750412365) (lf 14020102025498824900700) (lf 56628003282983))) (node (node (lf 13356032135) (lf 96768768655502) (lf 6510321741) (lf 3408207)) (node (lf 7674566190327676371080) (lf 32439015923739) (lf 66527500754985) (lf 3441023)) (node (lf 85772310036618) (lf 1663051) (lf 132507057856721) (lf 138552290541646)) (node (lf 3288670247) (lf 114912858284177) (lf 1139548160517701820) (lf 3288670247))) (node (node (lf 9597722763) (lf 1080961228892078224) (lf 1135030266232471708) (lf 3539291)) (node (lf 14161240211) (lf 1548349) (lf 1925227) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 8121131093) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 1744981) (lf 3326211) (lf 58827831894059))) (node (node (lf 774704907479523466) (lf 7852171315) (lf 123710025179345) (lf 3342697)) (node (lf 1677910023) (lf 1745101) (lf 1062978719843958954) (lf 136349911810076)) (node (lf 53328528777233) (lf 1504246261309063238) (lf 1693423836756607064) (lf 53328528777233)) (node (lf 1053937981860438154) (lf 22951952454) (lf 3178789) (lf 1053937981860438154)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 136903762026649) (lf 3547567)) (node (lf 927820697673220230) (lf 16711606453) (lf 1612345848116068390) (lf 3252619)) (node (lf 7969714099905612644488) (lf 5973352521) (lf 1080994218401956012) (lf 1687630)) (node (lf 10847144912192706764806) (lf 53331750412305) (lf 139105067245805) (lf 10847144912192706764806))) (node (node (lf 92919001391241) (lf 62125695688721) (lf 8389369933) (lf 3539279)) (node (lf 7674638256168252833928) (lf 1414162721943142426) (lf 132506789404841) (lf 83572547584016)) (node (lf 1286173) (lf 5302214667) (lf 132506990739664) (lf 136354475212896)) (node (lf 1384615) (lf 132506252353741) (lf 2048222) (lf 1384615))) (node (node (lf 10403045515) (lf 3691405331) (lf 15034212558) (lf 3375457)) (node (lf 117108257235091) (lf 139100906021045) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 1812127759) (lf 15906480331) (lf 139104933028053) (lf 1812127759)) (node (lf 10994736874783114616842) (lf 14564368595) (lf 3514795) (lf 10994736874783114616842))) (node (node (lf 3154255887) (lf 16443154611) (lf 123709890896033) (lf 3506539)) (node (lf 188435) (lf 6912811079) (lf 68727060930667) (lf 1490998)) (node (lf 123705863938193) (lf 122609573945547) (lf 16712114393) (lf 123705863938193)) (node (lf 7315234859) (lf 1777753) (lf 3326251) (lf 7315234859)))) (node (node (node (lf 10134560903) (lf 1360112928808026126) (lf 136903761928345) (lf 3293509)) (node (lf 97316511015053) (lf 16711590041) (lf 127008828350631) (lf 3187075)) (node (lf 3959660571) (lf 13490512009) (lf 70926084186217) (lf 1966192)) (node (lf 127005875314855) (lf 62128917192777) (lf 139105067180221) (lf 127005875314855))) (node (node (lf 900812294115631238) (lf 132503030849705) (lf 139103322218709) (lf 3473751)) (node (lf 3422773267) (lf 138001260109995) (lf 136905372803273) (lf 1179664)) (node (lf 121508719763613) (lf 129206509478091) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 11879653513) (lf 123709085524113) (lf 8658034801) (lf 11879653513))) (node (node (lf 13624369291) (lf 100617462112403) (lf 70925010280481) (lf 3514795)) (node (lf 117108525703317) (lf 139100905971869) (lf 138004616012003) (lf 138548666662936)) (node (lf 157231907782670) (lf 14027432077) (lf 138555110105300) (lf 157231907782670)) (node (lf 102815948431499) (lf 14832836821) (lf 3522845) (lf 102815948431499))) (node (node (lf 5301723147) (lf 12685058197) (lf 1013431976714764448) (lf 3309933)) (node (lf 100615582834835) (lf 6912794631) (lf 139104396091627) (lf 128655075131446)) (node (lf 123156108116112) (lf 113813078204559) (lf 16980598971) (lf 123156108116112)) (node (lf 11611234445) (lf 6510288969) (lf 3522863) (lf 11611234445))))) (node (node (node (node (lf 1138823) (lf 12684992653) (lf 8120901657) (lf 3506487)) (node (lf 96216999387275) (lf 170427993702422) (lf 7181492323) (lf 3506545)) (node (lf 100065692762246) (lf 126457663258823) (lf 130307900154029) (lf 113262180548666)) (node (lf 1482925) (lf 999913480378695822) (lf 70926889361469) (lf 1482925))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 23220273178) (lf 3162443)) (node (lf 114910844559501) (lf 1531963) (lf 127008761233574) (lf 3359103)) (node (lf 3959644171) (lf 14564270217) (lf 13577312604388730732592) (lf 128656685744206)) (node (lf 819750800968704134) (lf 114912858316945) (lf 1139548161054703836) (lf 819750800968704134))) (node (node (lf 5033287691) (lf 1080961229026328744) (lf 139103053717661) (lf 3440987)) (node (lf 12013723795) (lf 1126003273486385306) (lf 1080992019110232232) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 24831082546) (lf 136355548954736)) (node (lf 1400875) (lf 8855446076609772716176) (lf 3227907) (lf 1400875))) (node (node (lf 112709673787531) (lf 102266662445202) (lf 123710025212121) (lf 3424615)) (node (lf 954862087519273109) (lf 178126521466952) (lf 129207851638955) (lf 123155772080156)) (node (lf 2214797329) (lf 1695823) (lf 70926621024345) (lf 2214797329)) (node (lf 129205167022219) (lf 16443416725) (lf 3490079) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 1433647) (lf 53332287234073) (lf 3522875)) (node (lf 113811198713999) (lf 12282290327) (lf 1892455) (lf 3506547)) (node (lf 10805780629) (lf 5436416071) (lf 139104127393965) (lf 131953878499386)) (node (lf 30239724199943) (lf 53331750412361) (lf 14020102025498824900668) (lf 30239724199943))) (node (node (lf 7305658333200028598407) (lf 96218677297294) (lf 8389402717) (lf 3440975)) (node (lf 7674638247921714299016) (lf 1414163272303001642) (lf 13282196226605859799080) (lf 3473791)) (node (lf 102265051635858) (lf 5302231115) (lf 132507057856689) (lf 126458870415456)) (node (lf 7046766631) (lf 132506252353743) (lf 1139544861982818492) (lf 7046766631))) (node (node (lf 10403029131) (lf 1466419) (lf 1135030266232406172) (lf 3178845)) (node (lf 14161436819) (lf 68723570860061) (lf 59930565173323) (lf 102264782405656)) (node (lf 2214813719) (lf 7315628109) (lf 8389566549) (lf 2214813719)) (node (lf 58827026554891) (lf 6241853525) (lf 3416479) (lf 58827026554891))) (node (node (lf 918828891648401546) (lf 7852236853) (lf 123710025179297) (lf 3391851)) (node (lf 3691192343) (lf 14228750536) (lf 1126029664986939562) (lf 138548935098396)) (node (lf 10625756950164750401552) (lf 1504246261309063182) (lf 1693423836756508760) (lf 10625756950164750401552)) (node (lf 1053944578930204810) (lf 22951952406) (lf 3309861) (lf 1053944578930204810)))) (node (node (node (lf 2617434119) (lf 1360113478899417126) (lf 136904298930377) (lf 3178821)) (node (lf 927837190414786698) (lf 12282306713) (lf 1612345298024710182) (lf 3375481)) (node (lf 1269787) (lf 14027399367) (lf 1135037413930401964) (lf 1835104)) (node (lf 100617059377319) (lf 62127843434513) (lf 139105067245789) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 8389369885) (lf 3359063)) (node (lf 1204243) (lf 103916399648939) (lf 136904835915977) (lf 85771570872336)) (node (lf 85837127663781805736280084) (lf 58829174300683) (lf 132506990739632) (lf 138553498501216)) (node (lf 11342766217) (lf 123709085556881) (lf 8658067577) (lf 11342766217))) (node (node (lf 11476787339) (lf 3959840787) (lf 1843297) (lf 3408225)) (node (lf 99516339626131) (lf 103916399599773) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 157232310468630) (lf 13758980237) (lf 139104933028021) (lf 157232310468630)) (node (lf 102816082665643) (lf 14832804051) (lf 3547567) (lf 102816082665643))) (node (node (lf 5301739535) (lf 1548469) (lf 123709622460577) (lf 3539307)) (node (lf 3691175943) (lf 6912860231) (lf 62129722712109) (lf 113261912113206)) (node (lf 123705863905425) (lf 114912858300559) (lf 16712016089) (lf 123705863905425)) (node (lf 7315365933) (lf 6510288981) (lf 3440943) (lf 7315365933)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 1117012018828214424) (lf 3342661)) (node (lf 114908697059469) (lf 16711491737) (lf 127558852821190) (lf 3219847)) (node (lf 221203) (lf 14564335817) (lf 70926084186193) (lf 2031736)) (node (lf 100617059360903) (lf 53331750363153) (lf 139104664527069) (lf 100617059360903))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 123709890928797) (lf 3490135)) (node (lf 10134659219) (lf 138001260044443) (lf 136905372803241) (lf 113259361976336)) (node (lf 121506572181645) (lf 113813212455051) (lf 7852548147) (lf 138553901154406)) (node (lf 15637815465) (lf 132505178546321) (lf 8658034785) (lf 15637815465))) (node (node (lf 13624500363) (lf 102816485367955) (lf 12986944727638820388896) (lf 3228003)) (node (lf 117110136348821) (lf 139100905906333) (lf 130307900334283) (lf 100066027552796)) (node (lf 1318945) (lf 15906611405) (lf 138555110105268) (lf 1318945)) (node (lf 129205167038635) (lf 16443449557) (lf 3359007) (lf 129205167038635))) (node (node (lf 3154239495) (lf 16443220149) (lf 1013431976714698912) (lf 3285391)) (node (lf 100615582834823) (lf 12027736546106405347334) (lf 132507057873101) (lf 131953610063926)) (node (lf 123156108083344) (lf 122609439694991) (lf 16846250171) (lf 123156108083344)) (node (lf 15906218155) (lf 8120967257) (lf 3277107) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 15906349229) (lf 66526963769429) (lf 3522871)) (node (lf 113809185431691) (lf 170427993604118) (lf 194620672491619) (lf 3391859)) (node (lf 1253401) (lf 113263121064070) (lf 139104396091597) (lf 123157785346106)) (node (lf 12081004712) (lf 999912930287337614) (lf 68727329366109) (lf 12081004712))) (node (node (lf 11208417415) (lf 96768768688294) (lf 1810525) (lf 3342667)) (node (lf 114910844690577) (lf 33539064487979) (lf 1908841) (lf 3383707)) (node (lf 102814874558611) (lf 15638012041) (lf 13577380161132188794928) (lf 131955220676686)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 1139548161054703804) (lf 1035923583082487942))) (node (node (lf 5033385995) (lf 1080961229026328720) (lf 139103053652125) (lf 3473755)) (node (lf 14161207443) (lf 9224218816401005428890) (lf 1117020816129196200) (lf 138548129792016)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 2007157) (lf 138554572243056)) (node (lf 58827026571307) (lf 1736915) (lf 3260675) (lf 58827026571307))) (node (node (lf 95118293082253) (lf 1482805) (lf 123710025212113) (lf 3457383)) (node (lf 1237015) (lf 1679561) (lf 1126029664987136202) (lf 126454307012636)) (node (lf 6509830169) (lf 44535523139599) (lf 13872528070710125199448) (lf 6509830169)) (node (lf 837765199746654346) (lf 9003002018649834406036) (lf 3522847) (lf 837765199746654346)))) (node (node (node (lf 1543626759) (lf 26941189349391) (lf 136904298930389) (lf 3309885)) (node (lf 113811198697611) (lf 100617260679318) (lf 1612345848116297798) (lf 3539315)) (node (lf 10268876937) (lf 5973286983) (lf 1135039063399416012) (lf 136351925076026)) (node (lf 56628540203047) (lf 62127843434569) (lf 14020102025498824769596) (lf 56628540203047))) (node (node (lf 84122371432583) (lf 1450033) (lf 6510321693) (lf 3457359)) (node (lf 7674638256168252850316) (lf 1414163272303001626) (lf 136905372803303) (lf 3506559)) (node (lf 102265051635850) (lf 7181279307) (lf 132507057660081) (lf 128657893703776)) (node (lf 7046832169) (lf 123709085573265) (lf 3129472) (lf 7046832169))) (node (node (lf 11476770955) (lf 3959857203) (lf 1135028616360984732) (lf 3244381)) (node (lf 7748434236364146507923) (lf 11658900734476825231388) (lf 59930565173291) (lf 1245208)) (node (lf 2214813711) (lf 14027432139) (lf 8389566517) (lf 2214813711)) (node (lf 58827831861259) (lf 7852466261) (lf 3449251) (lf 58827831861259))) (node (node (lf 918828892453707914) (lf 1482931) (lf 123710025113761) (lf 3441003)) (node (lf 204823) (lf 1630279) (lf 1126029114627145898) (lf 1425454)) (node (lf 88521223381137) (lf 1504246261309030414) (lf 136905641238745) (lf 88521223381137)) (node (lf 1417261) (lf 188022394503190) (lf 3309863) (lf 1417261)))) (node (node (node (lf 4764917767) (lf 1360113478899417102) (lf 123709622395033) (lf 3195205)) (node (lf 927837190414786694) (lf 16711606441) (lf 128108608643239) (lf 3424633)) (node (lf 3959660571) (lf 14564270279) (lf 1135039063399170220) (lf 1884262)) (node (lf 127005338443943) (lf 62128917192781) (lf 139105067245757) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 132503030849709) (lf 68725987057693) (lf 3408215)) (node (lf 1812127763) (lf 138001394393259) (lf 136904835915945) (lf 100065222246416)) (node (lf 121506840682651) (lf 7181262859) (lf 132506990543024) (lf 128658296356966)) (node (lf 15637749927) (lf 132505178579089) (lf 8658067569) (lf 15637749927))) (node (node (lf 13624270987) (lf 11289668611578937106450) (lf 70925010313305) (lf 3440993)) (node (lf 117108525670547) (lf 139100906021037) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 157232310468622) (lf 14832771277) (lf 136905641074869) (lf 157232310468622)) (node (lf 96218878664843) (lf 16443416787) (lf 3383707) (lf 96218878664843))) (node (node (lf 43433863553039) (lf 1482901) (lf 1013431976714764496) (lf 3178861)) (node (lf 188423) (lf 5302181895) (lf 13429734148749316948012) (lf 123157516910646)) (node (lf 88521156264080) (lf 114912858267791) (lf 136905574121688) (lf 88521156264080)) (node (lf 11879686315) (lf 8120901717) (lf 3457327) (lf 11879686315)))) (node (node (node (lf 13355786375) (lf 97318524510351) (lf 23220420682) (lf 3162439)) (node (lf 88520417992841) (lf 100067639099544) (lf 127558852821158) (lf 3375485)) (node (lf 221195) (lf 15638077641) (lf 70926083956785) (lf 2064508)) (node (lf 127005875364007) (lf 62128917192721) (lf 139104664527037) (lf 127005875364007))) (node (node (lf 1138699) (lf 132503030833297) (lf 139103322218701) (lf 3539287)) (node (lf 10403094675) (lf 846779546229620890) (lf 132506789159081) (lf 123154966773776)) (node (lf 121508719730837) (lf 129206509461643) (lf 24831230050) (lf 131957099724906)) (node (lf 1384585) (lf 132506252353681) (lf 8657969249) (lf 1384585))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 12987084341976316444704) (lf 3309923)) (node (lf 810733705035423890) (lf 851282596235411612) (lf 130307900334251) (lf 102265050841116)) (node (lf 2214830105) (lf 14832738445) (lf 136355885252788) (lf 2214830105)) (node (lf 102816082649227) (lf 14564368533) (lf 3408159) (lf 102816082649227))) (node (node (lf 5301723143) (lf 1499191) (lf 1013431976446263456) (lf 3375473)) (node (lf 83573018345606) (lf 127007486189767) (lf 132507057873069) (lf 136351656640566)) (node (lf 160532187676712) (lf 999913480378728646) (lf 138555311341754) (lf 160532187676712)) (node (lf 12685025453) (lf 6510288921) (lf 3326259) (lf 12685025453))))) (node (node (node (node (lf 1204363) (lf 15906218125) (lf 53332287332377) (lf 3391803)) (node (lf 96216999387271) (lf 1396146124410372118) (lf 1884387) (lf 3424627)) (node (lf 48929945346069) (lf 126457260597382) (lf 139104396091565) (lf 126456320278586)) (node (lf 1368103) (lf 1712209) (lf 68727329235005) (lf 1368103))) (node (node (lf 13355901063) (lf 96768768688270) (lf 6510321749) (lf 3359055)) (node (lf 6493974569610265067656) (lf 33539064422427) (lf 66528037642343) (lf 3408255)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 136353267253326)) (node (lf 1035927981128999046) (lf 132505178595529) (lf 1139548161054572732) (lf 1035927981128999046))) (node (node (lf 5033517067) (lf 1080961229026295952) (lf 1008927826794610844) (lf 3490139)) (node (lf 12013756563) (lf 1126002723126591642) (lf 1117024664621220008) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 8389599349) (lf 138555109113976)) (node (lf 58827831877675) (lf 1728658) (lf 3293443) (lf 58827831877675))) (node (node (lf 112710479126669) (lf 4094074931) (lf 123710025212065) (lf 3506535)) (node (lf 1677910035) (lf 1745097) (lf 1126029664987136170) (lf 128653330300956)) (node (lf 6509830161) (lf 43435743043599) (lf 1693423836756607080) (lf 6509830161)) (node (lf 1053944579064430763) (lf 5973270551) (lf 3277089) (lf 1053944579064430763)))) (node (node (node (lf 2617368583) (lf 26941189316623) (lf 123709622493337) (lf 3350935)) (node (lf 113811198697607) (lf 12282405017) (lf 1612345848116297766) (lf 3309941)) (node (lf 10805780617) (lf 7047028807) (lf 1135039063399415980) (lf 138550948364346)) (node (lf 56628003266567) (lf 62128917192783) (lf 14020102025498287898684) (lf 56628003266567))) (node (node (lf 110510650499207) (lf 62125695688745) (lf 8389369941) (lf 3490127)) (node (lf 7674638256168252850312) (lf 1414163272302936090) (lf 132506789404873) (lf 3539327)) (node (lf 102264984453258) (lf 7181295691) (lf 132506789224625) (lf 131956428636256)) (node (lf 11879653543) (lf 132505178595473) (lf 2056415) (lf 11879653543))) (node (node (lf 13624254603) (lf 3959873587) (lf 15101321423) (lf 3318163)) (node (lf 86321931657363) (lf 103916399665309) (lf 59930564976683) (lf 113259898847256)) (node (lf 2214780943) (lf 14832738507) (lf 13724936103172250435636) (lf 2214780943)) (node (lf 10994520702001000833034) (lf 7852499029) (lf 3482023) (lf 10994520702001000833034))) (node (node (lf 1171471) (lf 12685058227) (lf 123709890961617) (lf 3457387)) (node (lf 3691192343) (lf 5302198343) (lf 1941613) (lf 102266795671606)) (node (lf 123705863938201) (lf 1504245711217672206) (lf 16712114409) (lf 123705863938201)) (node (lf 4094009387) (lf 22951804950) (lf 3309867) (lf 4094009387)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 136904298930329) (lf 3227973)) (node (lf 927837190347636870) (lf 16711606425) (lf 128108608413863) (lf 3449251)) (node (lf 237595) (lf 15638012103) (lf 1974385) (lf 1917034)) (node (lf 100616656707719) (lf 53331750395921) (lf 139105067180253) (lf 100616656707719))) (node (node (lf 756688309946753158) (lf 97318524493969) (lf 105181121531399715324264476) (lf 3424599)) (node (lf 3422740499) (lf 102816351084699) (lf 128108608430249) (lf 102264245534736)) (node (lf 121506572230797) (lf 12175328513094859710474) (lf 132506722107568) (lf 131956831289446)) (node (lf 1450153) (lf 132506252353737) (lf 8658067553) (lf 1450153))) (node (node (lf 11476885643) (lf 102816619602099) (lf 53332555800609) (lf 3490145)) (node (lf 99516339658901) (lf 139100906021021) (lf 1630361895557480490) (lf 136349643374616)) (node (lf 157232310435854) (lf 15906513101) (lf 139104664330421) (lf 157232310435854)) (node (lf 129204361732267) (lf 14295916693) (lf 3244303) (lf 129204361732267))) (node (node (lf 3154239499) (lf 2007221) (lf 8302034753247350751392) (lf 3244397)) (node (lf 450583) (lf 56630151012359) (lf 13429788193594314162220) (lf 126456051843126)) (node (lf 123156108116120) (lf 122609573945487) (lf 16980599019) (lf 123156108116120)) (node (lf 12684992683) (lf 5973385241) (lf 3506479) (lf 12684992683)))) (node (node (node (lf 10134610055) (lf 97318524477583) (lf 23220420634) (lf 3211591)) (node (lf 114908697059465) (lf 136351657132200) (lf 1044962122311188646) (lf 3391869)) (node (lf 483355) (lf 14027399305) (lf 13577380161132188991568) (lf 123159127523406)) (node (lf 127005338427527) (lf 123709085573325) (lf 139104664395965) (lf 127005338427527))) (node (node (lf 1812062219) (lf 132503030800529) (lf 123709890863261) (lf 3359067)) (node (lf 12013707411) (lf 1126003273486450858) (lf 1117024664621465800) (lf 126453501706256)) (node (lf 6936696433977169445004) (lf 113263389532298) (lf 203417436569650) (lf 136355146301546)) (node (lf 1908905) (lf 8265082710607389065360) (lf 3162371) (lf 1908905))) (node (node (lf 86321394720907) (lf 102266796671155) (lf 12987084341976316379168) (lf 3342691)) (node (lf 954862087250813074) (lf 1135011022429913260) (lf 138004616011947) (lf 1277980)) (node (lf 2214830097) (lf 15906480269) (lf 138554908508340) (lf 2214830097)) (node (lf 129205167055019) (lf 16443482325) (lf 3440927) (lf 129205167055019))) (node (node (lf 5301985295) (lf 30239992635415) (lf 1013430876934635680) (lf 3457393)) (node (lf 100065759912082) (lf 113812943986823) (lf 139104127639757) (lf 138550679928886)) (node (lf 1417385) (lf 936862535504150670) (lf 2072701) (lf 1417385)) (node (lf 11879686285) (lf 8120901705) (lf 3408183) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2635c82310dd9 0xe023a5c31b05d5 0x176a3a6c3850626 0x1a5c2f945db8d4a) (w 0x1cac25387308e9f 0x1d4e08f81528ea3 0x1a523aac3a30701 0x47c38247578d2e)) (q (w 0x195634b86548eb3 0x129c2b246958d2a 0x1d6e2ed86508acb 0x17562ea86a30b59) (w 0x19443aec6a50d45 0x11843b0c5ad0ebf 0x19962e786648ec7 0x6c414647658926))) (q (q (w 0x1d763ae86928ecf 0x1d2a3b4c1b5098d 0x1db61c1876b869a 0x1a8c3b7c6a50cf9) (w 0x1dc62d685270d47 0xea61d183a905d5 0x8aa3b9c5d30bc9 0x1ab42d6477583be)) (q (w 0x16b42e986ae8eef 0x17822f2c5e50ef3 0x1d4a3bdc5f50d02 0x47c0aa477d81ee) (w 0x1db63b683848eff 0xe0a3c0c1c90429 0x125c2624783875a 0xd5c2994785862e)))) (q (q (q (w 0x6c01d47878a6e 0x1e2e3bd81548f13 0x1e360b280eb02ad 0x1e3e0fb81fb0b49) (w 0x14c23c8c16f0e25 0x67424e479389f2 0x1bc438a84ad0f2b 0x1e5e38d87190dda)) (q (w 0x1c023ccc4f909c9 0x11f23cdc71d05ae 0x12e42ba479d8756 0xb5c2bc82c08f3f) (w 0x1e8e32c86568f43 0x1aac316c6810c59 0x1e9e1db847c8f4b 0x17dc317c6590c5d))) (q (q (w 0x17362e686008bef 0x194431fc6a50c7d 0x181e35086068f53 0x18fc34e47ab8bba) (w 0x10e41d282ea8f5b 0x1ebe23c847d087a 0x11ea354c6a90b59 0x103c175843d073e)) (q (w 0x1ec622787af082a 0xbaa3bcc7790c09 0x17d23d9c43d0872 0x1c09545f58b9e) (w 0xe7c175412b825a 0x180a3dac711025b 0x1a5c31b47b78ba2 0xfb43ddc5df0f73))))) (q (q (q (q (w 0x18ce35286328f7b 0x17342ef47bf8d26 0x15741ab85a28f83 0x174c2fc47c385d6) (w 0x18aa3e2c2170bf3 0x67414647c78f72 0x1bd41fd86fc8f93 0x1f3631986508f97)) (q (w 0x178a3e7c6a10d3d 0x184c17145d18ba2 0x172c34285408fa3 0x1f56028822a8fa7) (w 0xafc06382890012 0x16c23ebc1d30586 0x15c15f47d98af2 0x15e416147db8582))) (q (q (w 0x1f7e12782ac8fbb 0x189a3f0c44f0b61 0x1a8432046a58d4a 0x107c3f2c6350fc7) (w 0x1fa62d9871a8fcf 0x17823f5c5b90e35 0x1fbe1b687ed8c5a 0x1fc62db85b30e61)) (q (w 0x1fce2dc85bd0e61 0x1fd638985bb0e35 0x16c2300c74f0c01 0x4f4070474f8b32) (w 0x55a09ec27907c2 0x1a5c31542798f7a 0x1fe60ce822a8fef 0xe0c1c0830700b6)))) (q (q (q (w 0x129c24847fb811a 0x7743ea82c28ffb 0x120c39647d58b5e 0x2340ee82268fff) (w 0x14cc18e84c49003 0x196435648038a6a 0x55a2f1c5e30d5b 0x16ec3a148058bca)) (q (w 0x14da3f9c7f30e5e 0x19fa403c31b0642 0x13ac24445cf8b9e 0x10cc399467f80b2) (w 0x12bc19348098dc6 0x814275480b874e 0xd5c28a480d83ee 0x20462a38568901f))) (q (q (w 0x2042409c3010705 0x1a5c34348118d26 0xd02304c6090d0f 0x14c0534815869a) (w 0xd5c2894817809a 0xa7a40cc5370a66 0x163240dc17f0306 0x172c34f881d8a8e)) (q (w 0x207e0db82408b97 0x1a14410c6a10bfd 0x209612582be9047 0xb02413c6930ad5) (w 0x862414c26d04e6 0x1a642df482b8c02 0x5f400085e9105b 0x7160e281cb0bd3)))))) (q (q (q (q (q (w 0x14d20e5c6a10d09 0x72410c482f845a 0x1a1435086609063 0x17042df80008cc3) (w 0x170618983068b7f 0xe02342c5470a81 0x135a2e0c3850b82 0x7d40f548338906)) (q (w 0x20de1278282906b 0x182a41cc3a705d5 0x16427645d38ba6 0x154276460b80ae) (w 0x13e4273483b80a6 0x189e3b78626907b 0xb242d3476f8a4e 0x13e42d1483f8a8a))) (q (q (w 0x210e12785429083 0x169a422c3db0ab9 0x1a0433748478a8a 0x16a413d85a29093) (w 0x7dc0fe82269097 0x213e0d78226909b 0x19aa428c1c909a9 0x14b4288466b8d42)) (q (w 0x2156257853090a7 0x188a42bc3df0b51 0x151c39446238d32 0x216e1d5847490b3) (w 0x1c7242ec4f10b1d 0x13c4292485f8b52 0x1a5e34b866290c3 0x1ed638883a50f69)))) (q (q (q (w 0xbaa431c2cb0dbd 0x15d438d486587b2 0x922433c5450a8e 0x6ec26248698306) (w 0xbaa435c5310a6a 0x2084320486d8826 0x20be277882e9043 0x1c02437c17f0541)) (q (w 0x13ac38b48718392 0x15d413b855e90e7 0x21de160870090eb 0x91243cc4030ad1) (w 0x1c5a122c24702fe 0x21ee38a82478906 0x21f62ba81bf0985 0xdf2096c3a50259))) (q (q (w 0x15ec272487f8756 0x220e0d881a49103 0x20b43094885851a 0xbaa309c2e30002) (w 0xd5423c482d876e 0xb94174841b08fa 0x11ec18d8478910f 0x222e1ed85a29113)) (q (w 0xc12446c5b70e39 0xba4225488f862a 0xe7423044498892 0x224632c86828897) (w 0x1172449c1bf0ae9 0x3b40a948958eb6 0x226635085dc912f 0x1d762d6875d0ad1))))) (q (q (q (q (w 0x1d8422e489b8a8e 0x22763f186a68ec3 0x10ac44fc5ad083a 0x208414148a18b6e) (w 0x184a410c24f083e 0x1282451c32b0662 0xaba452c31d0626 0x1eae08a88970f56)) (q (w 0x229e14187c102ad 0x150a454c35b0a25 0x1342154c4d70552 0x113c43f48ab89e2) (w 0x22b6256853690ff 0x1f361f687cd08c1 0x1d4c320c8990c81 0xbaa44cc11f0842))) (q (q (w 0x14da457c415081e 0x103443648b1894a 0x20b61d8882c90db 0x22ce19781170841) (w 0x14dc29882011151 0x19bc3408644916b 0xcbc337c4d7083a 0x240ea81848d03)) (q (w 0xafa45bc19f032a 0x1b1a45cc27104f6 0xea358c6b102be 0x22ee05880ad002e) (w 0xe02427c84f0455 0x117245ec05900a2 0x55245fc41f0f52 0x1fc2f1c5ad0bc6)))) (q (q (q (w 0x14f432c868a9183 0x6f401c48c38c8e 0x17243078624918b 0x1392463c001066e) (w 0x195a464c33909fe 0x1edc31d46579122 0xa0a448c2830f6f 0x1172465c1530f82)) (q (w 0x55a31bc6370caa 0x1d8232ac3eb0f76 0x1ef40a948cd885a 0x664258849c8f7b) (w 0x23461c58460919f 0x1ab62d686ad0c75 0x1a9c2d643ed87da 0x2356215876091a7))) (q (q (w 0x1a7e34f86a10d4d 0x1a9e2c486a18b5a 0x15d230dc61b05c5 0x7ec27648d78a52) (w 0x18ee32c863a91b3 0xda21f6c0f707d9 0x174c35748db870e 0x237e2d682b111bb)) (q (w 0x1abc302c6110c09 0x147a470c5ad0506 0x8c1be48e3870e 0x1a7c2c548e58702) (w 0x1814143458b8b5a 0xdf447283068d3f 0x23a607b815291cf 0x1232351c6a30b59))))))) (q (q (q (q (q (q (w 0x9c14648eb894e 0x6c424e48ed8946 0x1272478c4b511df 0x185c17148f38332) (w 0x127401483048c2f 0xc0425148f58936 0x126c3b484a291ef 0x23e625685748ed3)) (q (w 0x4b447dc33911cd 0x47c21048fd85d6 0x186630c82e291ff 0x123424981ab0955) (w 0x191e32c86468357 0xf9232cc8dd0b59 0x16c19f48dd81b2 0xab2480c4e709ca))) (q (q (w 0x1fdc33146598cb2 0x16b43af845e8cc7 0x107a3fbc42b0ebf 0x11f244ec5ad113a) (w 0xda2481c47b07b2 0x7dc0f2490585e6 0x113c42d49078566 0x2426256853090b7)) (q (w 0x5523d2c7a50b59 0x1fbc0aa490b80e6 0x6cc3c4490d80e6 0x15962dc85648f13) (w 0x1eba405c2fd1015 0x16f422547af889e 0x243e0b187528897 0x22e3c5c70001)))) (q (q (q (w 0x170c00045c98b92 0x62e280008b87 0xb8a0bec5eb02f9 0x1abc2d642e38c2a) (w 0x16b635585ac8b8b 0x18722ecc6110bb1 0x1a6c17145eb8d32 0x1846348865a85c7)) (q (w 0x185a2e1c6910b85 0x19ec00046158d22 0x171e32785c68003 0x17c230bc64f0c31) (w 0x183c2fe45f18c1e 0x172630785c88bfb 0x214a307c1b50f09 0xc3fd461986ae))) (q (q (w 0x193e02b867e8c3b 0x235232dc15d0f55 0x16dc3fb467b8b6e 0x1a46176837c8cff) (w 0x108c1f7815106dd 0x16b43f187b90c5a 0x241234cc8d30d52 0x1f8c314469b865e)) (q (w 0x5fc26285368d57 0x159a357c5130402 0x6923c2c5d50d26 0x47c44b47ab8036) (w 0x1fee1ad85348fef 0x552429c05703d1 0x1f1c1b748d58c82 0x244608b88e8920b))))) (q (q (q (q (w 0x552489c50510d5 0x24561b787ed8fda 0xe0c1be80550681 0x14dc1008512922f) (w 0x81428849198a62 0x3c42e4491b8b4e 0x247e0ab891d81ea 0x4642c787ad0841)) (q (w 0x184a2c7c2cb0866 0x11fa3d6c2f505de 0x5c423d492182e2 0x249621f83b31247) (w 0xdaa493c05303d1 0x1fb603983930fda 0x902494c117112d 0x14d42d484b103fa))) (q (q (w 0x54a495c5050a62 0x2432496c7770ba2 0x1a1c315490d82be 0x1aac20e492f8a7a) (w 0x24c63f283ea8d57 0x24ce20180ed083e 0x199a49ac1171139 0x123420e89378c8e)) (q (w 0x107a49cc32f05e6 0x132c2c4493b8c82 0x132e3e7841d0a7a 0x15400183070705) (w 0x239c49ec3410f9f 0x250616b85a6927f 0xfaa4a1c0210011 0xbbc451494581da)))) (q (q (q (w 0x19a24a4c2f5128f 0x13e4480494b8b92 0x178e08b85e2929b 0x13d430bc6170cf1) (w 0x212431c467983e6 0xbcc24183e909a2 0x58c44b494f865e 0x254e139818492a3)) (q (w 0x18862e4862105f5 0x154448dc91b0b45 0x255e25688f492ab 0x107a4acc4fd0a65) (w 0x2576219895b8232 0x107a4afc2f30919 0x16a24b0c1170866 0x9ec2ae496384f6))) (q (q (w 0x259e343864292cb 0x37a461c8c30839 0x25a60a48145017a 0x227a4b5c4a50a61) (w 0x25942d4489f865e 0x120c26849658b46 0x110c22282ea92db 0x222e1ec888a92df)) (q (w 0x47c211497192ca 0x1a9e2a386a692e7 0x126a2c4c4f10b11 0x1f42e44975895e) (w 0x25e613882c092ef 0x126a4bdc57b0b61 0xc4c298497d8912 0xc74299497f862e)))))) (q (q (q (q (q (w 0xd141b449818a6a 0xd142684983868e 0x151c2c449858696 0x261e194836a8b13) (w 0x262625183170939 0x9824b5c96b0919 0xb1c161898b84de 0xc6c1908792931b)) (q (w 0x78c09382c2931f 0x264e416847a9323 0x14e24cac32f12e5 0xbcc1f4499789de) (w 0x266e0ed82c29333 0x121a4cbc4a5132d 0x13e43c98901095e 0xa40d1499d8aee))) (q (q (w 0x98a4cfc49d0936 0x6844d0c28d04da 0x269607883ee9347 0x126a4d3c4b905d5) (w 0xc5447a49a98966 0x104417549ab8936 0xf7c43a44198832 0x26be25688f9135b)) (q (w 0x1d2e1ec83550e95 0x26c617384b910e9 0x21d24d9c4fb0a61 0x20342d449b58966) (w 0xa6c0c249b78a02 0x140416a85a89373 0x26f616885a69377 0x31c13049bf8aa6)))) (q (q (q (w 0x270e15f82c31383 0x1f360b280ed0f99 0x2716173831d10e9 0x271e35486870a79) (w 0x97414649c98906 0x9ee13d855e9397 0x15dc28082db0b51 0x273e2bb85b0939b)) (q (w 0xa444e8c2950309 0x12ec0db853293a7 0x6124ebc4f913ab 0x7d412049d98aa6) (w 0xe361c688a293b7 0x277626181810abd 0xb644efc2db0309 0x26ce41689b293c3))) (q (q (w 0x1aa24f1c6ad1331 0xe1c29a49e58d0e 0x27a610285a693cf 0x27ae0fe81ff0291) (w 0x16924f6c065014d 0xca434849ef8a0e 0x18cc31f83e9083a 0xfac0a5841e8d23)) (q (w 0xdf418a88e693e3 0x27d60fd81e493e7 0x1dfa4fbc4830919 0x47c20f49f980de) (w 0xb9c2a8887c93f7 0x27fe042800893fb 0x188e3e88623066d 0x692500c48709c9))))) (q (q (q (q (w 0x153a0d2c4bb095a 0x153e29e854304d2 0xbaa501c55105d5 0x30c160495592aa) (w 0x195e32b8524940b 0xfac1f4801505f5 0x282608f8158940f 0x15dc17584ff12c9)) (q (w 0x28362bb88409417 0x1172507c0530701 0xb8c30f46958d2a 0x187e07b815685c7) (w 0x2192508c2ed0919 0xce43aa4865869e 0x284e1a885308eab 0x23ea41cc3a11071))) (q (q (w 0x222c17548fb85ca 0x14da50ac4f9131e 0xd443574a17836e 0x284e50989188d5f) (w 0x952357c6af10d5 0x92c2a145fb8bf6 0x286e0d088f69433 0x281a4fcc9f90705)) (q (w 0x1a2a50ec7d10bd6 0x14144b24a1f8c76 0x141c0c24a2185d2 0x26a617e89a89447) (w 0xbaa512c1af0345 0xba42884a2786ae 0x28ae25385269453 0xfba516c0ed0ca9)))) (q (q (q (w 0xfa2517c41d0fca 0x1ecc5054a318d5a 0x28ce18a89169417 0xb9418a898f122d) (w 0x17f62fe861a931f 0xbaa51ac5730a61 0x15bc2d24a3787be 0x168c3a585749473)) (q (w 0x11ec20987b29477 0x13fc2d14a3d88fa 0x290607588a6947f 0x1aae19786ab0d35) (w 0x19c2521c59b0ae9 0x23544594a458c5e 0x291e03988d5822e 0x14c2524c5d3055d))) (q (q (w 0x126a525c2eb06b6 0xe7c4364a4d895a 0x1a3e2e3868e949f 0x14142d1856d0a61) (w 0x294e13b85a694a3 0x172e22e85cb0ca5 0x194e1ce86570895 0xb0a32bc1c309a5)) (q (w 0x77c1634a5583ba 0xe141d1834094af 0x46c08e85c68747 0x10fc21d82ea94b3) (w 0x13da52ec47514b7 0x9bc1634a5f8692 0x87c512426f8586 0x21c1144a258042)))))))) (q (q (q (q (q (q (q (w 0x298e11d822694c3 0x15ec532c1df0585 0x29a611a822694cf 0x8aa4bec4ad12f9) (w 0xfa2535c84f034e 0x10c46347e78fce 0x8a441a822a94db 0x29be2bc85a8906b)) (q (w 0x21b213cc0ed04f1 0x8a2538c40d1366 0x65424e4a738476 0x11743d4841c94eb) (w 0xbcc48289988f53 0x108c3f283e8920b 0x139c1a8833e94ef 0xeb423d4a7989da))) (q (q (w 0x1ddc31d83ea94f7 0x34c092814294fb 0x51405e814894ff 0x70419288ba9503) (w 0x6d40d34a838162 0x2a1e0ca8224950b 0x2a2616180c7057d 0xfaa545c1fd0a69)) (q (w 0x552546c6510c66 0x61c1154a8f822e 0x2a4e24484a29523 0x128a4b5c66512d5) (w 0x1a5c2474a95830e 0x7fc0344a978cda 0x26b64d6857480d3 0x277643a89dd10f9)))) (q (q (q (w 0x982330c6610a79 0x208c1424a9984e2 0x208e2ba85450a7a 0x2a6e0bf82351005) (w 0xefa54bc187152d 0x30c0044a9d869a 0x205640a8382953f 0x14ca550c1dd1319)) (q (w 0x6d40d14aa383f6 0xa02552c49b0946 0xebc35e4aa7849e 0x13b44fa84e49553) (w 0x2aae18c811093eb 0x17a2441c8831341 0x15020c4c18f0312 0x121c2744aad849e))) (q (q (w 0xf0e1aa83c2955f 0xa72558c5f90425 0x9ea559c89304e6 0x81428a427b8b3e) (w 0x8401184a28b3f 0x2ade0df8536956b 0xe9c48c83170705 0x2aee256849c9573)) (q (w 0x4b2458c3871161 0x15e42d14abd8876 0x2b0628585a8957f 0x1eca561c48309a5) (w 0xd3c1a04ac585fa 0x2b2618b8306958f 0xc1a565c2090309 0x15dc3f04acd862a))))) (q (q (q (q (w 0x2b4625c8530959f 0x2b4e273835109d9 0x2b5603f80710d75 0x149a56bc2f306d9) (w 0x1fc4024ad98726 0x2b7607b83ea95b7 0x1ae256fc1490251 0x1b82570c71302ce)) (q (w 0x1172571c703022a 0x13f42734ae5886a 0xc1828aa495cf 0x2c45704ae9867e) (w 0x3dc4534aeb82b6 0x2bb61c7836a914f 0x1c9439b82f306dd 0x2bc61c7871095df))) (q (q (w 0x2b4c273859f0585 0x2bce03f87108b3f 0x73e0e785c70bdd 0x89c11280511285) (w 0x250e13082c08bdf 0x2257ac2610579 0x2a242f74af783ba 0x2bee0e98af98586)) (q (w 0x2bf62d283df0ab9 0x74c0c24aff8b52 0x2c0e01c81109603 0xb0234ac6950ad1) (w 0xa7a582c2c703ee 0x2c1e0d8826d0512 0x1c52584c9890609 0x9cc15f4b0b85e6)))) (q (q (q (w 0x6dc0d88224961b 0x15dc57e89ba961f 0x128a57ec2d50a02 0xb544e14b1185da) (w 0x215e42b855c9627 0x2c5611581d71069 0x139a58bc5071535 0x15dc0eb8b198a02)) (q (w 0x74c42682c29637 0x2c361368b0c963b 0x1c9242bc8570ab5 0x1baa392c391073a) (w 0x14da375c42b085a 0x66c4d04b1f905a 0x2c8e244849c9643 0x2c96382842d0db9))) (q (q (w 0xda2593c4f90a65 0xcbc1b54b29865e 0x2cb621586fe9657 0x250a597c57b14f1) (w 0x98416349439052 0x18de31b83ea9663 0x1b2599c4830ded 0x2cd605380af06b2)) (q (w 0x1aa59bc35b0a21 0x77c597435d86ba 0x2ce60ef84ec965f 0x113617282e70899) (w 0x2222375c6eb1011 0x18cc408444d889a 0x204659b85a69013 0x222611281df1031)))))) (q (q (q (q (q (w 0x2cde55a819f0451 0xbaa59dc57b1645 0x8a259ec3b30772 0x111a59fc01f004a) (w 0xf7c4b783550f66 0x2d060eb8ae6888f 0x2d0e0fd82010449 0x2d16114805303d5)) (q (w 0x6dc0d8817f161e 0x2d262538520968f 0x2d2e1f487c706d1 0x210627c89631081) (w 0x111e2d284470b51 0x20324b1c4ad0a65 0xb442d24b4d8652 0x11d25a7c5790aa6))) (q (q (w 0x2d4e2a88b51905a 0x2d562a982730b55 0xbaa5abc32f0841 0x198c2464b598776) (w 0x1986330848c96b7 0x12725aec1c909a5 0x10942d44b5f896a 0x2d8e25982ea96c3)) (q (w 0x113c1d6808b0701 0xc1c1a7891696cb 0x1d1a5b3c5af11ce 0x1fc63f887330b76) (w 0x116a446c88d0e25 0xff421689290eb6 0x25bc16d85aa8eb7 0x120c3b285ac96d3)))) (q (q (q (w 0x1c3420186ca8ecb 0x2db618e84c696d7 0x2dbe1fd84030da1 0x2dbc36b83fd0e61) (w 0x130c29782268daf 0xba41e04b6f863a 0xcbc3a04b7185ce 0x1cb41fe86d496e7)) (q (w 0x2dde029822496eb 0xba421c85110b55 0x2dee1fd871a96f3 0x1aa5bbcb770451) (w 0x16a40258b7d86be 0x1e9a5bfc1430292 0x2b525c0c2e5115e 0x150a5c1c3ab077a))) (q (q (w 0x8a250fc3eb143e 0x2ae25c2c1bb036a 0xd043a64ab985ca 0x12ec40c4b8785ca) (w 0xb0c0ee8a9e9713 0x17c43124a9f8582 0x1bec1c786f28be3 0x2e2e07686c88c4b)) (q (w 0x9ea30cc2010c31 0x15e44df427b87be 0x26462bd8990937f 0x21824ddc5771375) (w 0xb3c53f48618b6a 0x2e361d38ad094ff 0x217240ec5b31039 0x75c534485d8b6a))))) (q (q (q (q (w 0x21062bb8840971f 0x24a24dbc577136d 0xc6c4c74b9182ba 0x2bf60c18afc931f) (w 0x1f3250ac5771429 0x5743ad47cd87fa 0x2e260bf8b888eb7 0x23f244dc5b31135)) (q (w 0x16f432948fd889e 0x1e162d987848ca7 0x24e04980030129 0x25607f80050201) (w 0x2a8207fc5b90b11 0xb944ce4101800e 0x26760fd85108b13 0x2a862e185d70101))) (q (q (w 0xfa2404c80907d1 0x120c2474b938c66 0xa424b8a84972b 0x1acc1c886e0972f) (w 0x2e6e0fd81ea9733 0x2e6a270c4e100b6 0x163a5cdc22516ee 0xbcc248458f865e)) (q (w 0x2e7e0c38228973b 0xd3419f4ba180de 0x2e960eb84889747 0x2e9e39482f30e75) (w 0x2ea60ce81931005 0x2eae38e84f109a5 0x27da5d6c05b0b81 0xca453b4baf8cca)))) (q (q (q (w 0xfa25d8c38105da 0x26242634bb38f72 0x129c3a34bb5893a 0x61c5ca4bb78e76) (w 0x139402d81e49773 0x15f42d841e589ce 0x2ef637587e69777 0x2efe2738ad30a29)) (q (w 0x2f0639a84a70e7d 0x128a5e1c42512b5 0xcbc4394b099612 0xcf42e048738652) (w 0x2e4c3284bc58006 0x2f1e19784229727 0x4a25e4c32f09ad 0x75c1124bcb800a))) (q (q (w 0x2f3e192803a979b 0x1b25e8c5790b4d 0xdcc2724bd386be 0x193c0944bd58a6a) (w 0x2bfe2bc8afe97af 0x27ba5ecc5070b51 0xafa5edc50710ae 0x95c0c24bdd83f6)) (q (w 0xf561ea855e97bf 0x2a2416180590251 0x2f8e24188ea97c3 0x159a4afc48312bd) (w 0x77c57c4be5894e 0x3a42e44be78af6 0x2fa61ce845e81d3 0xb1c16182d317bd))))))) (q (q (q (q (q (q (w 0x2fb6043822a97d7 0x139a5f7c5790b49 0x215c5f74bf18af6 0x2fce20183ea90af) (w 0x20462bc881117dd 0x15e442b8a290ab9 0x2132408c2771022 0x28a615f82c700a2)) (q (w 0x139a5fac1fd16ed 0x20725fbcbbf0402 0x612350c5b30d42 0xb0240ecb0d161e) (w 0xdba5fcc57905a2 0x1dfa5fdc7770c5e 0x2ffe0398bfd8bca 0x20f25c5c0f71715))) (q (q (w 0x12b44cf483d8aee 0x226619788989803 0x72c601c4830a85 0x63412782810bfe) (w 0x50c025806a980b 0x16ec3b14c078292 0x1de63bc8aa69813 0x47c605c1170db9)) (q (w 0x303e07686ca981b 0x1dee10a877b0efd 0x6341098601154d 0x1c14396872b0392) (w 0x17dc1b546018dea 0x1c43bd4c11842a 0x2ac655885c48ef7 0x14da5d9cbb30bbd)))) (q (q (q (w 0x16d42d64c13875e 0x305e03f836e982b 0x3dc1424c1985e6 0x2c660ed8b189837) (w 0x1fd260ec35f0a29 0x14f260fc88d0aa6 0x1fc5044c218902 0x308e30288369413)) (q (w 0xe2612c0770b8d 0x2b2a01cc31f013e 0x1cd2024c0530092 0xdb41b582f3065e) (w 0x309e3a487189597 0x90a614c1b70485 0x6e605680a90372 0x21ba615c2991371))) (q (q (w 0x1c40aa486f8306 0x7243bd4c2d823e 0x102620488d08ef7 0xb02468c19f11ed) (w 0x2e145da48f784b6 0x7745144c2f893a 0x30c609280089453 0x204a619c2930309)) (q (w 0x78411348138112 0x30de42484d2986b 0x2c2261cc42b08bd 0x6545af4c3b956a) (w 0x258c0fd881896bf 0x13c461b8c14987b 0x292652485c4982b 0x8e461fc2350309))))) (q (q (q (q (w 0x310e3028aa69883 0x311622783ad08f9 0x88a623c1870449 0xe7461c4223830e) (w 0xe7c4574c398b6a 0x312e2588b269893 0x256a542c0211509 0x103423c4c4d885a)) (q (w 0x15145064c4f9326 0x11ec2078b3c98a3 0x93c32c4c5388f2 0x1d341e1838098ab) (w 0x6fc5938b468787 0x315e2dc8be4968f 0x1f7a62cc7730ea5 0x3cc0ab4c5b8c0e))) (q (q (w 0x201c1ad82ea81e7 0x113c3ce435b8a6a 0x1636215858c8f3b 0x11f234fc69f0b89) (w 0x10ec21f812d10da 0x11f421f886c8877 0x154441c443f88f6 0x31761168216900f)) (q (w 0x14d2612c07b1849 0x279429f4c5f89f2 0x248e1de892293cb 0x5621adc3d906b5) (w 0xeac29b4c618bca 0x31963d9847898c7 0x319e0fa820109d5 0x14d429b8509134d)))) (q (q (q (w 0x269e1da8b588a13 0x7241554b598a12 0x31a603280ac8557 0x169260ac4831829) (w 0x8e45a34c6b84e6 0x31ae13b8c6a968f 0x1712636c981088d 0x6fc4794c5998b2)) (q (w 0xeee1dd885491e7 0x135a637c32906fd 0x120c638c8d30cd6 0x31d621285a298e7) (w 0x214263bc42511fd 0x15419f4851865e 0x31ee2b7853098f3 0x314a63ec86d08f1))) (q (q (w 0x19ec38e4c5382e6 0x18cc56e86f098ff 0x1cc30f4c818ca2 0x321630f86f09907) (w 0x321e16782d30309 0x176c328842b08b9 0x2df65be81469913 0x1c742158c8108b9)) (q (w 0x1f063e08c1a9903 0x56c38d83fb1901 0x23c2284c81911a 0x74c3eb819b0456) (w 0x51a645c2d30b5e 0xb4c2d78beb03f2 0x44c644815497d7 0x322c376807117d6)))))) (q (q (q (q (q (w 0x1c7438d818507f6 0x2fae446815b02f2 0x2faa644c3fb0cf5 0x320414782930216) (w 0x1b1464486c28217 0x304a085c15b0216 0x7dc1704beb8962 0xb862d782c1058e)) (q (w 0x1142640c06f1009 0x7ec1614c8b8116 0x1d82647c205191b 0x1c6c1fd86eb111a) (w 0x42e0ad810b02da 0x1c4a375c08f0451 0x8a4376410b8216 0x61c107c20f1923))) (q (q (w 0xdfa649c22d00de 0x3dc4654c9585da 0xb8e17182fa9197 0x24ea17dc3f107d5) (w 0x140c2754c978856 0x2a660638a988a07 0x2fb264ccb1d0dd9 0x24ec4884bed83be)) (q (w 0x7f44b14c9b822e 0x76c2814c9d840a 0x44c64b8152993f 0x1bc0388c98992f) (w 0xa6414d88a7030a 0x325c1258ca18de2 0x1ae438e86f101ee 0x1cc4024ca38b5e)))) (q (q (q (w 0xb3c16989b8994b 0x325c2d78ca30582 0x5b438e86f101ee 0x45c4654c9782b6) (w 0x1bb457988049947 0x56c1258ca2994f 0xa641704ca38dbe 0x56c651892d0226)) (q (w 0x22343788c9701ee 0x42a64bc10b05c3 0x8aa085cc97052e 0x1c44024c97811e) (w 0x2382654c0f71947 0x42c3894cab81ee 0x32b608b86b28217 0x1172657c3fb0ec1))) (q (q (w 0xfec3614cb187f6 0x32ce1f3836c8d87 0x12823edc5af0fb5 0x4d41604cb5896a) (w 0x112409cc5af0272 0x117403886c2996f 0x180c11487a30dda 0x3dc453828300de)) (q (w 0x10940ad816d0de2 0x2c1c125810b111a 0xb84136829f036e 0x42c65b810b0892) (w 0x32bc38d4283852e 0x42c446842502b6 0x1cba085c7130506 0xff436642838b6a))))) (q (q (q (q (w 0x12ec11f8536853f 0x8cc11342e1875e 0x55a361c1d30893 0x32de0768caf80fe) (w 0x32e611b81930451 0x49409a89bf04c1 0x1f4e3e988d29977 0x6142d7878f0a8a)) (q (w 0x32f612585af0586 0x5b465d8ca10d71 0x3286125815b0b5e 0x61416a89c11979) (w 0x270608582990536 0x177c65dc7b907d5 0x24442168894997b 0x16a40fd89b8912b))) (q (q (w 0xb5c09c82bf137e 0x191c20f4cbf8b5e 0x10b408b893a9983 0x1bc4661c6df1222) (w 0x1b8c2f28910998b 0x270465f8cc50dea 0x14d24e0c10b02b6 0x231a662c23d0a0e)) (q (w 0xa5c4e04cc7868a 0xa5c650810a9383 0x1bc46628bde9943 0x10b41d782e11936) (w 0x1c4c2de86df0e32 0x42c0ad8ca102f2 0x328614b86f082f3 0x107c32487731222)))) (q (q (q (w 0x331636f842d022e 0x332616a82d10309 0x5e465f8cc50e25 0x5e60ad810b1382) (w 0x45c4e0c42d1139 0x3dc65e861e997f 0x1ae437883fb00e2 0x5b4376815b0e36)) (q (w 0x92c6554cc582f2 0x1f2c46686da9957 0x2252655c7f51956 0x1c6c36f86f107f6) (w 0x56c6628caa912b 0x211c2a04cab82f2 0x1aa43b08687084a 0xb5c2d7871b07f6))) (q (q (w 0x32fc374484782b6 0x32fe65f86e68dd3 0x2872662c2ed07d1 0xfa42a1830b0906) (w 0x18ec3438429084e 0x1ddc35487610ec6 0x2bf46194a1d997e 0x56c37483fb143a)) (q (w 0x95c125810b06c6 0x42c1258cab108e 0x2332374c1790fea 0xfec329484787f6) (w 0x309c38d86b90e32 0x13bc0fd81e909f2 0xb5c2d482bf0fb6 0x56c2d7816d0272))))))))) (q (q (q (q (q (q (q (q (w 0x5e43fa815b112a 0x61209cc6e90216 0x22561498653851e 0x23362d782d517b9) (w 0x16a42a284250d29 0xb5446685af17de 0x4e438d83fb112a 0x5e43fa815b0dd2)) (q (w 0x7a2085c7130216 0x4e62d782bf0fb6 0x5e62d782d51335 0x114234ac38f0ec5) (w 0xb54646410b8216 0xa6413046e98b5e 0x16bc16181e9000e 0x31b4284499b8dd2))) (q (q (w 0xb0c4f781f50aa2 0x14262d782d50dd2 0x27be2d782d517b1 0x16bc0c286e910ad) (w 0x1c5c34d87148dd3 0x16bc4e148578e22 0x2f762d78c8e943b 0x51a636c77302a9)) (q (w 0x16fc33a4c8d884a 0x16bc16789788ceb 0x323e0ed818492f3 0x2702655c11f1139) (w 0x32a437849c1823e 0x107a654c6ed02b6 0x1f8c3dc83eb08aa 0x1df407b85dd0bbe)))) (q (q (q (w 0x1bc4389815b023e 0x42c35c8ca90e02 0x32a40b68cc29953 0x32a60ad87130de2) (w 0x2f6265fc1c911bd 0x7245244bd985b6 0x332e14b87f49987 0x56c35c85e51859)) (q (w 0x5b44e086de999b 0x1c0438986ed199a 0x42e6548ccb0216 0x306a4e0c11b0c25) (w 0x76c4e14ca98c0a 0x31a2666c5af030a 0xa640c24c69847a 0x1f8c1a18420999f))) (q (q (w 0x334621488d30ebe 0x30c20ecc1d90585 0x1940a24c31824e 0x2f2e0018bca99a7) (w 0x7662d782d303b1 0x4ba66ac2d50309 0x31a266bc003000a 0x19ec37f4cd9875e)) (q (w 0x256611e895899b7 0x334a66ec11f0ddd 0x10ac6554cd385b6 0x3386258853699bf) (w 0x338e160824b11c1 0x304a5f5c23f17d5 0x1cca672c23f097a 0x20ac1434ce78a8e))))) (q (q (q (q (w 0x76c27e82089057 0xcfc2754ce980ca 0x23be0df88ee99d7 0xb0253cc5af14f1) (w 0x1d8a4cdc5a91336 0x186a676c3f90716 0x1eaa677c429084e 0x81440c47ab8366)) (q (w 0x10ac3a04cf18a66 0xb7c101814099e7 0x139c0fb81e499eb 0xd3c2d44cf78b5e) (w 0x16bc67b890109ca 0x13e451d879299ef 0x1b7a67cc5af095a 0x151c4e34cfb8f36))) (q (q (w 0x319c4528a9c99fb 0x2a9c0c2818712b2 0x258c25685af0536 0x3332452c4f91212) (w 0xfaa4acc18505aa 0x333638d8a9d87f6 0x1714302818d1835 0x2c6267fc7150dda)) (q (w 0x33fc3784b198b5e 0x14d411e86b899ff 0x111a680c3870722 0x14d44c0870105aa) (w 0x85c10c822d0392 0x34041b586310bf2 0xa6414d81850a0e 0x1c4438985af065e)))) (q (q (q (w 0x223438a818d15e6 0x1c4c2de87190fea 0x31bc20e4d018e2e 0xfac1f7845505da) (w 0x306a22ac6470c76 0xebc22a86038c06 0x63403780710d72 0x1bc407b85bd0e32)) (q (w 0x187c22c83ea88ab 0x3dc38985d10c76 0x340422a86030de2 0x1c4c3788715031a) (w 0x121c58c8cf688ab 0x13e414c89d7030a 0x16f438c87f5111a 0x1bb467f84550e26))) (q (q (w 0x180e0fa818488b3 0xdc462f829913ae 0x13e42d7883d09ca 0x1c6422a8459090e) (w 0x33fc44687f50b7a 0x2ba22ac6ed0e26 0x2ad400d818718ba 0x1ae42448aa50946)) (q (w 0xdbc1c3839105da 0x171431785f906d6 0x1bb438b832f0eee 0x1c4422a87130216) (w 0x1882085c6ed15e6 0x23841f783f904a2 0x11663bb863b07d6 0x116262ec2e11801)))))) (q (q (q (q (q (w 0x1bb4245807b00ee 0x116637880f706c6 0x16bc16b896f1335 0x21741648ce29337) (w 0x1c644cd871d0856 0x47c36f8c5d0e02 0x5640b08ae10226 0x16bc4d48459100a)) (q (w 0x1bc407b84550e26 0x175434e87770ba2 0x1c4c66687170216 0x1ddc31d86f101ee) (w 0x2c640c2410b8912 0x256614d895890bb 0x323a4cdc1871621 0x44c16382990536))) (q (q (w 0x92c12781590e02 0x16bc3bb88e10ba2 0x114422c86f101ee 0x42e38984550216) (w 0xfec37880f714f9 0x42e389810b0e36 0x229222cc29b1801 0x93c29f868d0c0a)) (q (w 0x20e42a284590902 0x12b43c98cf90aa2 0x22944ac8700914b 0x11642448cf9183e) (w 0x22343fa85bd0e32 0x1c4c37884550216 0x186a22ac2970217 0x53c0a885c919a2)))) (q (q (q (w 0x71222cc07700f6 0xbe42b582190952 0x3c4146818708b2 0xfa41f582f101ca) (w 0xa5c38d83fb0a92 0x271c2a1824b04d2 0x17d42ea86930906 0x1aa434387b90b5a)) (q (w 0x1c4c38b87150dda 0xfec4f141c58216 0x115438d87110e2a 0xbc44d244598e26) (w 0x109c2148623118e 0x2dea2a4c41f0846 0x5441f58623852e 0x132403b807b0a92))) (q (q (w 0x234c3f186a90f72 0x152401e89f4914b 0x56421180f50652 0x13242d782a3023e) (w 0x61457e871c8a93 0x1c6c1fd82931136 0x1524380828f052e 0x1ee43f185d1114a)) (q (w 0x121c35488d30eee 0x152638a83630dda 0x1162452c1610dbd 0x42c38981c50a92) (w 0xac20e2c10b1996 0x1b7a22cc5430c12 0x14144844549885a 0x1294662849a8c13))))) (q (q (q (q (w 0x1aa434987b90ad6 0x1c4c1fd84890baa 0x115438d87f5038a 0x231e19a8422838b) (w 0x31d420f4959823a 0x234c3ae87e30a8a 0x1404380811f0b5e 0xa4c147818515fa)) (q (w 0x1c723aec71b07f6 0x1fd43ae8afd9136 0x1c6c08581c507f6 0x1cd2085c71308aa) (w 0x2f220e2c7231332 0x45c3f644558906 0x30b435d475d865e 0x5840b386b28d77))) (q (q (w 0x9601281109623 0x1d12616c0f70de5 0x1c3a62ec5bd0b6e 0x1fc3814c6f8efe) (w 0x1d760af875c98eb 0x1b8a647c4a1090d 0x3dc41b4ccb82be 0x208607b8820999b)) (q (w 0x1f6e16087db0251 0x29f20b2c1650d99 0x1b34671c3fd01da 0x114c105810b19ef) (w 0x33fe0388a2c99f3 0x2fca680c0bf01bd 0xff436c4d0381da 0x341e03f8a8e9a0b)))) (q (q (q (w 0x34260aa864116ad 0x4fc0a283e101bd 0x79627c81e49a17 0x34361f587bb0ea5) (w 0x1c3a687c83b1789 0x1aec3814d11823e 0x344e0f184ec8d77 0x31d2413c5d5104d)) (q (w 0x31d60ab8153023e 0x2d8268ac4a7104d 0x12c440c4b618a02 0x8c43518ad89a2f) (w 0x1a8e0e488328463 0x20ce0cc81bb0939 0x13b23c5c78b0429 0xff43654be197c2))) (q (q (w 0x2b418f803a9a33 0x7045e7431f814e 0x2f4e1038bd2979f 0x307201cc0170071) (w 0x82c6134c1d840e 0x346e13e8b8a984f 0x327a0ecc12703b1 0x16e45a44c9f8af6)) (q (w 0x33a611e8ce89693 0x2f6a0f2c57703c9 0x15ec2cf4bdb8306 0x10ee227843a8b3f) (w 0x1632204c5bb0811 0xb4c674458d8b6e 0x271618d89c499d3 0x2d62404c5b31011))))))) (q (q (q (q (q (q (w 0x7ec0c24b59847a 0x347e0fa81e89a3b 0x132a690c4f10e59 0x1ada265c7e30396) (w 0xb2c32d4ca39946 0x11f4481841a9a47 0x1a8621986a09207 0x314a359c1630d65)) (q (w 0x5743594d25884a 0x103c4c946b18d62 0x28cc48146b388f2 0xe4c56b4a3388fa) (w 0x221e4438a329a4f 0x1b52519c205177d 0x9740044bbf8806 0x34ae1fd87049a53))) (q (q (w 0x2ed22fdc0010bf5 0x332c35e4d2d837e 0xfec3994b119622 0x311e623848e9997) (w 0x2a3a697c1d7044d 0x34c636e86b700e2 0x892699c7b30b51 0xf9c2464b45968a)) (q (w 0x1c36695870c87cf 0x30d20b3c1670895 0x2e94112444b8106 0x2ac02f8176986b) (w 0x2bcc10c4d2b815e 0x34de1c38c949a6b 0x34e614680cb1341 0x1b7a5e2c0851789)))) (q (q (q (w 0xb020b0c1611862 0x31643804d3b9a52 0xfec4134d3d81ca 0x2269fc715094e) (w 0x34fc38c4d418182 0x77c12e82c69a7f 0x15e416b8d3a9a87 0x1c5c5e387109a8b)) (q (w 0x33b41cd80809a8f 0x17242e1861b0bae 0x108a040c00d01e2 0xca4211439b8086) (w 0x175e69f871a8b87 0x33ba423c8470dbd 0xfa422e85c905e2 0xfec1f580f501e2))) (q (q (w 0x33b63d1863b0e2a 0x3d407882f10c25 0x18ec677c3eb07d2 0xf467687769a7f) (w 0x283e02d8a0e99db 0x35146a4cc890e39 0x22423cced108e 0x1c5a676c57b1a86)) (q (w 0x220a6a1c7150eca 0x220e42380071a7a 0x1dda040c0810efd 0x1d8421484271a7e) (w 0x2043834d3d807a 0x109c21483eb1a7a 0x1d8460485d10c76 0xfec105803d0eee))))) (q (q (q (q (w 0xbaa01ec883108e 0x256467740819226 0xbb44fc4883838a 0x1744441838707d2) (w 0x10a421384610c8e 0x18ec2ea865108ba 0x331448b48838eee 0x211c44187009227)) (q (w 0x48c19984229107 0x1f442f585bf140e 0xfac1f480150616 0x220c00487350166) (w 0x1c043bb86470c76 0x10a42138461007a 0x211c2ea865108ba 0xfec57e433387f6))) (q (q (w 0x20f40fb8bda88bb 0x1174441c57703ca 0x175c1998847090e 0xb941a8886a8667) (w 0x16fa423c91706fa 0x211c0e289f992b2 0xbb400a830b0fa2 0x2cc1c383eb07d2)) (q (w 0x191c21384290012 0x1ddc3b087630c76 0x2f6e01e83fb0bae 0x8e40c98bd50451) (w 0x21045108185067e 0x2f562bb84f909ca 0xca45ea84250f51 0x2c5c2bb84f909ca)))) (q (q (q (w 0xf41fd8bdb1a92 0xf624385d70666 0xcce17483a10101 0x64e11c81930449) (w 0x1ea641e81f703c9 0x1c4252aca551a75 0x20e41be4bd59616 0x108c197872097b7)) (q (w 0x16aa604c1c519de 0xb944894cc585b2 0x1c42489c847060e 0x3022677c71513c6) (w 0x109c48981c5118e 0xe1c3bb86470c76 0x44c3b08763068e 0x273c2eb803d07f6))) (q (q (w 0x1442e0403d88ba 0xdcc19f41c580b2 0x2a418c8306868f 0x33bc1d78085108e) (w 0x114c57088a500be 0xfec01e85d702b6 0x10ac4f8445d8012 0xc5455548c78e3a)) (q (w 0x33bc1d78847060e 0x229407c80cf07f6 0x114c22e816515c2 0x117601e815b0bae) (w 0x33a469d82cf1865 0x1f8c46349138af6 0x231e35488d30f72 0x33bc5e289131106)))))) (q (q (q (q (q (w 0x121c2eb845d07f6 0x22942298ae102ca 0x2f4088445d807a 0x2418383150632) (w 0xebc44181c5108e 0xfec67780e5118e 0x594243815b153a 0x1aa43dc845315c2)) (q (w 0xf42eb845d02c2 0xc6622a871082c3 0xcc18344558e2e 0x22c1d78383015e) (w 0x8ec0b2815b19de 0xf41fd845315c2 0x1c6c01ec5d702c2 0x11760db824882c3))) (q (q (w 0x220e010801f1341 0x2c02463c08f1069 0x244e114822b036e 0x198254ec2430155) (w 0x12b44d54aab8906 0x30260d78b88978b 0x23e447885550539 0x34f60ee8a6a99df)) (q (w 0x38269fc98b058d 0x1d12070c11104ea 0x14d26a4c5b90b66 0x16d42c74d4b9736) (w 0x1c5c388871d09e2 0x27ea2c7c7190dbe 0x1ae26a6c7530c82 0x5743664d4f8476)))) (q (q (q (w 0x1d4608415d8dbe 0x319c1aa87fa9aa3 0x16d438c47fb869e 0x3486690872e9aa7) (w 0x11f26aac32f1155 0x1c626abc3b902e6 0x229438947eb8fd6 0x356627c8980914b)) (q (w 0x1a026adc5bd0e31 0x1fa438e4d5d8392 0x1b7452386b69abf 0x1b82523c7030e12) (w 0xe4c6a84d6192c2 0x1c5c38c86b9065e 0x1d7435c4d51984e 0x345e0bf8d169ac7))) (q (q (w 0x7a2530c19f14c1 0x1cf26b2c05f00ca 0x65465a4d67871e 0xdb41978d66996b) (w 0x34843994d6786de 0x35a66a9871c9a43 0x1cca6b5cad50429 0x21f2141cc5d0506)) (q (w 0x235438b473387be 0x341c37248d58dbe 0x1846308867698bb 0x1c9a33bc4bb0a61) (w 0x2c340c24d0790b2 0x2c3c6b7c5af1adb 0x1f565fa87d49ae3 0x14d447383511279))))) (q (q (q (q (w 0x29444364bf58756 0x35d607687bc9ae7 0x1bb2489c9130dd9 0x22441f54d77844e) (w 0x35e617987229123 0xdba6bdc16304f1 0x14d25adc2f316b6 0x1b326bec4fd18ce)) (q (w 0x36063788d7f852e 0x1ae26c1c0f701da 0x61c6484d8582c6 0x2b5c248806f1706) (w 0xbcc1c3862d0cca 0x239c0018ac69b0f 0x1eec1f74d8996ce 0x229e45386f68f77))) (q (q (w 0x362e37282cb0e0d 0xfba448c0ef1121 0x361e6c382f30c72 0x8a26c6c021034d) (w 0x363e0d38b770122 0x1bdc383824f114d 0x1b3c6918702914f 0x1b92370c7290dc2)) (q (w 0x1b4c6c587070cb6 0x2e2c3708d870e76 0xec429489008da7 0x89454282268dc3) (w 0x35866b087289a47 0x302a6c3c0ed1a99 0x1b92605c1530ea6 0x35845d382f312c2)))) (q (q (q (w 0x349e0398d269b17 0x55a6c8c2f307dd 0x77c5f04d9380e6 0x2c4e2bc8b1297c3) (w 0x186a6cac05f0281 0xa72203c4070816 0x724608440b84ee 0x302459d4c11865e)) (q (w 0x2c7a604c4ad0af6 0x9dc2a8829d036e 0x18261d88608963f 0x29841128ba51611) (w 0xd6c23e4ba58466 0x365e03f836c86b7 0xe261c4842908bd 0x3f222fc0e70b91))) (q (q (w 0x2a2a07ec003000e 0x154447c4a8b8a0e 0x242410088ac9b33 0x4de09b80a89b37) (w 0x5626cec0a30291 0x8140a44d9f8226 0xea6d0c515183a 0x22bc23f43238646)) (q (w 0xd341a34da382e6 0x24241d08a14868f 0x5b40884da589f2 0x36a60cd87749b4f) (w 0x36ae64b808d0011 0x36b612e80c1058d 0x108a6d7c1630d99 0xa245144db18fc6)))))))) (q (q (q (q (q (q (q (w 0x1f562d787d51453 0x1ae240ac8150709 0x1efc43c4db380e6 0x21e62a3871c8f7f) (w 0x1efe5f985470f7d 0x266252bc57b14ad 0x128a3e3cad70f8e 0xeac6cd4db5833a)) (q (w 0xf1407180cc9b6f 0x33e667c871281c7 0x11941dd806d0371 0x11043d9843d08ce) (w 0x240421e85a88777 0x250a6dcc44f0b5e 0x2f526ddc5af056e 0xfbc10c82ed152a))) (q (q (w 0x177c2f087b90bea 0x36ec160811302b2 0x2bcc2d786f101ee 0x17d60e1844f0dda) (w 0x562476c1a111d9 0x200c6a44a958f76 0x7d438d8d4315fe 0xa5c14781db03f6)) (q (w 0x1b340c381b1112a 0x2a5407280ed051a 0xb0447681131616 0x200e22787110b5e) (w 0x51424184250d01 0x6140ed81f90e2e 0x113c388816f0526 0x2adc5ef46818386)))) (q (q (q (w 0xe1c28e81db0e32 0x8546cb8455045a 0x17e431688490eee 0xfbc31e86390c76) (w 0x2c2c34086cd01da 0xadc0e187110e2a 0x1bb4579880304ae 0x1a0600285f5089e)) (q (w 0x5c415088ad1aa1 0x7d40a2879108da 0x6fc0c281db03f2 0x6844c4849d14b6) (w 0x200c15b82570d02 0x1c4422980050bea 0x70c22786ed15e6 0x1c5c1978bfa8beb))) (q (q (w 0xa5c0ed86e91abe 0x3b40df86cd030a 0x128c24e82ed152a 0xb0c16082570342) (w 0x266c41546818b5e 0x1a0437880f7152a 0x92c2fa86df022e 0x16bc16181c30582)) (q (w 0x1a061b186ed15e6 0x562374c5af1285 0x17b43668a5901da 0x9f45ef81910526) (w 0x86410a81a90dd2 0x76c34685f90ee6 0x1a0424084890a86 0xd8c24586ed15e6))))) (q (q (q (q (w 0xb0c0e182c10496 0x64600580050b5e 0x169c26a85810e39 0x28bc31c84251092) (w 0x9c437880f707de 0xbb434c818517be 0x128c61d832f170a 0x74c38b8489093a)) (q (w 0xd8c0c881df033e 0x16bc16181c30582 0x13e46ac8d328323 0x13741dd85a88353) (w 0xbb40c884a3012e 0x147456b836d0e2a 0x1c440d48719184e 0x2bcc16181e303b6))) (q (q (w 0x113c2d78a650dda 0x121c3704191845a 0x16bc4b185330a6a 0x63438a41a9889e) (w 0x17d469d8b090de2 0x258436f81a909ba 0x64438e8d691abe 0x85410c822d030e)) (q (w 0x29940f186ed15e6 0x70c321862b0be6 0x64622785af0586 0x13bc212858110bd) (w 0x1c5c19784d5083a 0x19b422787110322 0x16bc16181c30c86 0x1bb456a87808323)))) (q (q (q (w 0xa541168185046a 0x31ec4d384471302 0x15442a987131ab6 0x1fd444685af0b4a) (w 0x8d408542158e02 0x26040db8185053a 0x16bc2d28553088e 0x1c5c60286ec84e3)) (q (w 0xbac0c287fb046a 0x14c456887150976 0x1bc413885351212 0x154c2d487131ab6) (w 0x22342d785a50aa2 0x1c521ddc7010fea 0x126c0e4845588aa 0xc4c38084890e2e))) (q (q (w 0x1bb42a88839063a 0x154c14a8185046a 0xeec63d84471302 0x16bc44687f50b4a) (w 0x230a28ec7131ab6 0x20f463384810652 0xa540c281f50a3a 0xeec63d84471302)) (q (w 0x154c2a287131ab6 0x16a421287f50b4a 0xdaa1ddc5af111a 0x319c376832915aa) (w 0x8540c28717046a 0x18bc4c08711052a 0x269c22388390bf2 0x31ec3398671070e)))))) (q (q (q (q (q (w 0x154c3898d5b0776 0x22342d785a50aa2 0x193c19f42158fea 0x6140bc8b1918ce) (w 0xd5441c8981052a 0x15442a985a9088e 0x21720bcc5af0b4a 0x5e44848677090e)) (q (w 0x5e62d785a50aa6 0x14fc1ddccc10d15 0x142415f81130496 0x12ec241818503ea) (w 0x14d448485310e2a 0x10942d285530a8a 0x5e438b85af0b52 0x22343898d5b042a))) (q (q (w 0x20e422841798fea 0x15443898d5b02f2 0x1fd444685af0b4a 0x1c5c602870082f3) (w 0x8d43fd89c30dda 0x12ec175818503ea 0x24242988ad10e2a 0x5e437882710a6a)) (q (w 0x16942d485530aa2 0x356c44687f50b5e 0x27543fa41798e26 0x89210ac7131ab6) (w 0xa740858a69150a 0x7dc0bf827304fa 0x356c64e81fd0a66 0x9c60bc87f50e26)))) (q (q (q (w 0xa5c284c75b0d99 0x1b7c3fa8713070e 0x1bc4446817905b6 0x18bc595427184e2) (w 0x9c410a81848a3b 0x254a10ac17904e6 0x8542988a8b0976 0x1fd43898d5b02f2)) (q (w 0x1dcc5c84179911a 0x1bc03f8912842b 0x160625d8a1684e3 0x21da2f6c93b112d) (w 0x16bc2f68113023e 0x17d612788ca8be7 0x22342d384250be5 0x1b3413681650b5e))) (q (q (w 0x9cc38987f50532 0x126c58545f3983e 0x1e6c603467785da 0x224c36f842507ba) (w 0x3b45c8875308b6 0x20e40b2817b0aa2 0xe1c594871105c2 0x1c5c282857f0fea)) (q (w 0x141c2f9818509f2 0x4140bc888d1ab6 0x18e4316863d0ee6 0xff41f486330ca2) (w 0x17cc0c285810e26 0x5e46ad87f50a0e 0x213a319c713111a 0x18e437688490cae))))) (q (q (q (q (w 0x28b41f5806f00e2 0x120c0b286b901da 0x126c388871505c2 0x122431982ed0cee) (w 0x1c5c277810507fa 0x17cc0c284bb09f2 0x356c0bc888d0a0e 0xa6c36687130fea)) (q (w 0x356c28385f3030a 0x1fd444681790e26 0xa5458f857482f3 0x11a46b945f38976) (w 0x17ce2d785f308c6 0x19da319c4690b01 0x14f432bc3ef0902 0x17742ef81cb0f72))) (q (q (w 0x1ae4039816302ae 0x219c0db8537077a 0x12ec2f9871d0c66 0x3b4082844f0e22) (w 0x23c45ea45f382f2 0x1ee429e83ef0902 0x113c2ee85df0396 0x18ce0bc88930a8a)) (q (w 0x58c23f8b3d0d71 0x2cf4490468182b6 0x1a046c986b90dd3 0x18cc5c886df0882) (w 0x113c38888930aa2 0x17cc6b4817901da 0x1e6c08f8d468c67 0x16bc2d185a709fe)))) (q (q (q (w 0xaba340c179089e 0x70c164879b023e 0x1c5c27f8ad31b72 0x12044d587150906) (w 0x1a042a2856d0a7a 0x18d42e987e30396 0x2e4436f83eb0c7a 0xfc4231886d197a)) (q (w 0x17cc6b48d530c66 0x5e422785af01da 0x17cc14d86cc8be7 0x26cc25880808be7) (w 0x20617282e90762 0x18b4319c2ed1b2d 0x1a2425086ed070e 0x14f40d782390f26))) (q (q (w 0x12042438c4b0962 0x16bc27c80811202 0x357c0bc844f0e22 0xfa2040c5f30fd6) (w 0x198434585630c76 0x19dc38a84830a7a 0x5e4227871111ea 0x1c545ea8aaa8d03)) (q (w 0x1a0425284b10ff7 0x5e422782e70912 0x1c5c2f987eb0e36 0x1572040c5450102) (w 0x2062f980810302 0x1a0617684a117a9 0x1e6c36f8117122a 0x1bb435c80750ef6))))))) (q (q (q (q (q (q (w 0x8b40d78239047e 0x1fa423f853702b6 0x1c5c19785af0b4e 0x357c3f58081141a) (w 0x5e422787110be6 0x47c08b8cfa8f37 0x1e6c33b88da9007 0x212426884810c5a)) (q (w 0xcbc2d785a309de 0x1fac0408a0d0e2e 0x113c38885f31abe 0x3064376479b82f2) (w 0x6ec0da8715044a 0x13540e1879b0962 0x168c277862d1092 0x283438b832f0b5e))) (q (q (w 0x17cc6af87eb0102 0x1e6e0bc844f0e22 0x200c3cd86450845 0x28342d38717065e) (w 0x113c38885af0102 0x1fac3f48d5f02f2 0x12f450b40818be6 0x5e404087b308ca)) (q (w 0x2062f987eb1abe 0x1d40b1868104f1 0x22bc37686b90d9a 0x14140d78239047e) (w 0x113c38885310a6e 0xfc42f987eb1abe 0x1a060bc808108d2 0x317c277894f0e2d)))) (q (q (q (w 0x12f40dd871510d6 0xfc423486810962 0x17cc6af87eb0102 0x2060bc844f0e22) (w 0x169c40189310845 0xbac36683db01da 0x1c5c282832f115e 0x1c442d78c5f0a6a)) (q (w 0x11a423183f1089e 0x6122f9c57f02f2 0x14ac2d4884b1516 0x118c04085af0be6) (w 0x17ce190817908d2 0x30640398d4f0dd9 0x6a42728329120a 0x1234241871709f6))) (q (q (w 0xfa431c862d0cca 0x21b438a8bd5090e 0x16bc2f98d5f095a 0xfc4252844f0e22) (w 0x2e4436f45f382f2 0x3b40c28cbd05b2 0x168c2d386cd0a16 0x35a42b6841710da)) (q (w 0xfc423185f30fd6 0x17ce04081790b5e 0x154c340c2730b4d 0x12cc3fd479b8b5e) (w 0x169c38b89550a8a 0x61410285010a16 0x5e422785af0f36 0x35a43f584a50102))))) (q (q (q (q (w 0x1c5c0588d628fd3 0x1fee1008501040e 0xa64366893b1721 0xc9408b87fb030a) (w 0x1ecc23384650dbe 0x1c443f484250882 0x1c640408179089e 0x31aa3f4cd690fd6)) (q (w 0xe4c48647fb8b5e 0x7f410180b09057 0x2404123866090bb 0x21742d28545090e) (w 0x1c545ea882b0d72 0x1b7c2598325022e 0x1ecc21e846708ca 0x113c38885af0882))) (q (q (w 0x61438c84a502f2 0x1fac6b487e90ff6 0x2d3421142478102 0x15bc2d144679a8e) (w 0x1fac6b487e9048e 0x1f8c23342478b5e 0x1ae40af890b0bba 0x2a2c16d83bd0dbe)) (q (w 0x16a44258803030a 0x5e422787110b5e 0x35f23f4c57f0102 0x57c48a88d50652) (w 0x8f437686b900ea 0x45c38885af162e 0x5e42278bd50dbe 0x20ae635818480eb)))) (q (q (q (w 0x12e4257898100ea 0x109422087b308ca 0x2040bc85af0fd2 0x2ebc3224075848e) (w 0x12bc459871517aa 0x109422087b30dbe 0x12940bc844f0e22 0x91c03a84f90e2e)) (q (w 0x1b342018d7490bf 0x245403986b91b46 0xbac2ab868090ef 0x16bc43b8bd5095e) (w 0x13e438b832f0a0a 0x11fc0ad844f0e22 0x1e6c38d852902f2 0x1d4283818510be))) (q (q (w 0x12be2f98081048e 0x1c0436f89790b4d 0x44c08f81171006 0x141c0c2885f095e) (w 0x2042d7857f00ea 0xb4c0c84075848e 0x20a41f781850f72 0x44c08f87011b06)) (q (w 0x12b45ea80810b5e 0x113c12380751abe 0x8ec5cf419182f2 0x199435c86ed0922) (w 0x18e4037807315e6 0x129438883ef152a 0x357c2568bd50e2a 0x5e4227824700ea)))))) (q (q (q (q (q (w 0x357c0c882479b06 0x45c123419180ea 0x1d46af81910dbe 0x14f46c1865680eb) (w 0x2e44366841710ce 0x190c3b987b90d0e 0x357c219841f0c92 0x5e422787110e3a)) (q (w 0x854366419180ea 0x1bc429e82970d1a 0x8562ba88230a8a 0x118c4368571147d) (w 0x12042d78489042a 0x12840c387110cee 0x113c5ea807505da 0x1ef210ac19102f2))) (q (q (w 0x5e41f8841702ba 0x107c2338b60848f 0xfbc31a87e31a8e 0x91c2ba8553030a) (w 0x5e422785af042a 0x1b7c0c880750102 0x11943f442159b06 0x91e03a81790a62)) (q (w 0x2c3437888210e01 0x135436681c3051e 0x19143b988491722 0x169c21284210c92) (w 0x614197827304ee 0x13bc27c85070e2e 0x16bc10a87eb048e 0x2040bc844f0e22)))) (q (q (q (w 0x351a0c8c6df0322 0x122433b83ef0fca 0x1d40bc844f0e22 0x6144e68d83042b) (w 0x5e422080810f36 0xb6452944638322 0x91c2838467830a 0x16bc22084630fd6)) (q (w 0x91e0c8808102f2 0x14c4299846d13d5 0x9dc1f1818509fa 0x29c42ba8875135a) (w 0x35a46af8d83042a 0x2040bc8191048e 0x7d4299419180ea 0x6141698bdd0586))) (q (q (w 0x2042d78d691052 0x47c380811300ea 0x1d60c881170dbe 0x169c16189791a39) (w 0x1d422089e10b52 0x47c08b87010dbe 0x16bc04081910226 0x8e4376407582f2)) (q (w 0x5e632084228103 0x23e20c8c4831271 0xfba10ac4ad14e2 0x32f444b42479b06) (w 0x12be24489aa88c7 0xe04176806f04f1 0x13de33a84f68be7 0x11ec36f81711b65))))) (q (q (q (q (w 0x241420e84250866 0x18d43f183b100ea 0x103447e87111332 0x12b438a83f10826) (w 0x21b46b4871d14e2 0xaba320c88d1abe 0x70c08f89fb0b06 0xca44408aaf0e02)) (q (w 0x18d42e987e30c82 0x23f438889990c7a 0x13ec2568715090e 0x103420983f114e2) (w 0x22346b48d5f10da 0x27dc38a44fb8e3a 0x284c17684a5095a 0x1bc38883810706))) (q (q (w 0x56c35c8a2d1b26 0x2e4436f843f124a 0x18f431c87730cca 0xfc403a80ed07d6) (w 0x21b41d884170d9a 0x1c5c4468d691abe 0x249435c44fb89f6 0x13ec4d6885a8b07)) (q (w 0x19064468d5f1ad2 0x10941768d83145d 0x190425c88e70652 0x216c4d780750756) (w 0x35a46af84fb111a 0x2a3c4bd86dc8caf 0x195c1c1806f0efe 0xd0452e879d02b6)))) (q (q (q (w 0x19243b9834f0f9e 0xeac4738329083a 0x12e421289af00ea 0x223442d8d5f0c82) (w 0x3602320c4fb1ad2 0x4cc3ef83ef020e 0x190c2ec85d30f72 0x256c16587e70c92)) (q (w 0x357c38e86df0232 0x41c4bd8700820f 0xbcc212847d02b6 0x190438889af0e2a) (w 0x35a427d807508ea 0x344a099c88d1abe 0x26c452d42cb8af6 0x223403a84750266))) (q (q (w 0x4ce6af8d6909f6 0x64625281910e2d 0x10943208711116a 0x1d423a89af0e2a) (w 0x357c6b484fb111a 0x26b46af41338266 0x1ee412345d989f6 0x1c541798ad70c56)) (q (w 0xe1c32087111abe 0x85c376424780de 0x13f4299822d046a 0x12840c381b1030a) (w 0x17e4316836d05da 0x120429e868d0d12 0x23e42a2855511ea 0x1c4427d8d5f048e)))))))))) (q (q (q (q (w 0x20b41db83870c82 0x1bc4468d690266 0x15bc05f83e4848f 0x1bc469c89a1051a) (w 0x13ec6af847101ee 0x3944468d69105a 0x44408486cc8caf 0x109452d83e1020e)) (q (w 0x1c04072865708f2 0x1b843e3857b07de 0x1ee434b8491030e 0xe41798ad70c56) (w 0x12b425d8715090e 0x1d40378247094a 0x190438884fb1abe 0x4cc41683b7070e))) (q (q (w 0x27ea083c88d1ad2 0x1b4a123c6290fc6 0x70c0c282910532 0xca43768aaf171e) (w 0x91c56b836915aa 0x235c38084a50a5e 0xe1c2bd89ad1126 0x296c2128107077a)) (q (w 0x1c54179882d07be 0x190438884fb135e 0x357c6b48133076e 0x1b842ec4247911a) (w 0x357c4d78487048e 0x35a4099864109f6 0x1d42d84247911a 0xfbc611863c87bf)))) (q (q (q (w 0x2e3c0c245d981ee 0x18c43b9877e8caf 0x195c3768ad506da 0x176437882950522) (w 0xef41c386410e22 0x11e40ad81070266 0x1c0403a84fb048e 0x357c6b483df0af6)) (q (w 0x2b543e24247911a 0x14cc376868d045a 0x61c0d886570a7a 0x15142aa848109b2) (w 0x12b447c88f50942 0x91c17682f30e2a 0x13ec6af810707be 0xedc1de86410e22))) (q (q (w 0x22346b48133105a 0xbcc5268714820f 0x357c6b4824785da 0x29a226cc6410e22) (w 0x2ca22aac2351546 0x13ec2ba8545125e 0x120c26c83870e22 0xedc24489570e2a)) (q (w 0x41c38b86410266 0x13ee4468d5f1ad2 0x1234333862f1651 0xe1c38884fb094a) (w 0x255c38a848309b2 0x190409983b70912 0x357c6b481070e2e 0x107911a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(18,65288156192370657376403591),(28,114910240563337),(30,614087780911355058662230925409),(36,71333560143779537324466315),(52,797222905616375946),(58,1826945),(64,132503030800430),(73,113261375783055),(74,12215058583),(112,534854175943384603354314457224),(113,524940984886627431325157736595),(116,1841985993033531402),(121,1288059732145324039),(126,10201784459),(127,14020088512500718198876),(128,9224214310052397531275),(131,2064513),(133,123160269013145),(149,12483526811),(150,123709286916303),(155,547232367410423296172934414472),(156,70730388542092227409985708),(158,121508719665298),(174,10470228001),(176,74961887318280646809354337),(178,10201341985),(179,1585329197751664657),(188,19260850202),(190,222104838832168),(196,31131758528153741401669642),(200,1053970412822298703),(201,1085468127255675049),(210,9187564044322335940742),(212,75264524664632913906360496),(213,891425031574052344718489616454),(220,594274089419844137426158207116),(226,8486502186833526481030),(229,3416435),(231,17531121683048928624328710),(236,1004405532851937419),(242,76473450479738993033724076),(263,6494001589552519897103),(266,9187577559523358728417),(273,792729753094307879),(280,4722875446807444709393),(290,131953275027600),(291,1121528813533651015),(311,1126002723327918234),(312,842272097505501199),(316,396355252263264270),(317,16443482301),(321,138554573062273),(335,10201342041),(340,111838994239001605540634651),(341,11585037196439035723823),(357,1058470170803527819),(368,1121528812259319953),(369,30830707804499984368852998),(381,22953009174),(396,1630416321987272746),(399,435805674616520401644369838214),(401,977373488317800582),(409,76473708761179823164465352),(419,114912589373578),(429,72846082666535204345479328),(430,995390085313699978),(452,12987084341975443939360),(454,34155253821952662949740550),(461,190217256558603),(465,579423041480217957366827696266),(468,116562259992721),(477,24898142234),(481,594278926894230729243063615630),(490,138554908500148),(495,2048129),(499,13208337187768711716887),(502,70374650331191),(515,1837521980254421017),(516,12987052816778052313120),(517,134702389592216),(524,136903761952921),(541,9187491980133442781341),(543,9187491980683265704093),(547,9335178530960275210428),(548,788225053955334286),(549,1058442681200550027),(550,9298172445125053251740),(554,1630431723405295658),(556,441385202431115290),(558,131953275011216),(559,1841985993033465862),(561,396334361139683350),(563,9335178522161698898077),(599,1053969871657443534),(613,15385161086953331712092),(624,130305752514731),(635,307042983687456023622700843014),(641,9224430495480707129514),(644,83569393926173),(654,1932103069383385102),(676,10469777501),(679,13726043990879808274516),(682,1085495065290580110),(690,13872496542763753201752),(704,136905372598441),(705,1013431975707648016),(708,9335137998013806002377),(709,576529479565672508),(710,1711436585662947388),(711,9298240005716869087291),(719,76171182131347188388020378),(726,3473536),(735,213856219643910),(736,8486502186836680622214),(737,23221329946),(738,3539072),(739,222652312666118),(740,224851335921670),(741,316950433453469273120892747808),(742,3449143),(743,3481969),(744,3514655),(745,3547451),(746,3383424),(747,1117024664419303521),(749,3383583),(753,70370891898894),(754,2351232),(756,1918659564040838266886),(757,3187015),(758,50579682574361),(759,792729753094414482),(760,2711851),(761,549708249223190685820091891737),(762,32439284269082),(763,2744623),(764,3547439),(765,17531416866987303042629638),(766,168780672630856),(768,579425459885164924444906749999),(769,98967926169768),(770,3547447),(771,3416379),(772,9335174030110903509197),(773,1126029114626760843),(775,136355079839911),(776,2990435),(777,3099395317538511470598),(778,218258695880776),(779,200666509836360),(780,130307833077937),(781,224306009833544),(782,67103057766501668680491147),(783,157233854021646),(784,30830486416546749686562822),(785,100615582392409),(786,8855364996965891448886),(787,3023183),(790,3481935),(791,3514703),(793,1504311682318065711),(795,4722803382616940871702),(797,3514711),(799,3383643),(803,3514715),(807,1126029664449683595),(809,100616858042521),(810,48380659286030),(812,576493741612089370),(813,270248416054059033),(816,522474738292637766),(817,2941263),(818,3481959),(821,3416427),(823,481939042373025834),(827,127558516072519),(828,33853944816845430664527933),(829,68725987016736),(831,68725986951200),(834,203418040737842),(835,3449203),(839,205060126621702),(840,15238010518364467462232),(842,4722875442959758254112),(843,3449191),(844,70374046384198),(845,1504261106326700111),(847,576490992228941846),(848,68727597400093),(849,13355924651155659382831),(850,3383631),(851,576529479901216860),(852,3440768),(853,481941791152144463),(854,2809984),(855,623996742093032377856596467912),(856,85772108693537),(857,8892344075504718184601),(861,86445796998753055089745952),(865,842269349196734606),(875,136354475475033),(884,8302025743848803901585),(885,932341891634348167),(902,1117015865373171770),(914,1080977166776803345),(921,75264487744115471537578184),(932,95667176218673),(933,14832836817),(934,999912930287362190),(935,139104127533245),(936,9150621011627119288416),(937,157234122457110),(938,8670969627573977489550),(939,3449209),(940,123157785346075),(941,53331682893849),(942,508965587066789905),(943,576514084792041504),(944,576514084792107040),(945,576514084523606048),(946,576519583088295974),(947,100617260703894),(948,9150666051479267770566),(949,119311240405195),(950,8191331766408306016398),(951,12359895052267089952816),(952,576522881690370096),(953,3547423),(954,1058448728514674830),(955,3506304),(956,70372704051238),(957,3947868970543292350481),(958,157234122645536),(959,157234122457102),(960,11142315338119512449038),(961,8302034746099316695182),(962,68727597858920),(963,132506722082992),(964,109962371203209),(965,1771099123350495248398),(966,1288082823433101326),(967,1139548161054187691),(968,88521223381088),(969,1139543212648366288),(970,1044962122311065775),(971,8338468814851498491950),(972,9335178533710799323338),(973,1139547609889472693),(974,1085491219751624864),(975,1121530463808848073),(976,1139513522008596634),(977,3514721),(978,2744448),(979,8892344075504450085024),(980,76473450479738993235148974),(981,126455515504777),(982,3099408830539973672970),(983,1139534415280070816),(984,1139534414675706009),(985,139103322218696),(986,123709286916174),(987,2810167),(988,3449175),(989,19260817430),(990,396355252263272470),(991,576529479900536854),(992,19260694566),(993,626473226892704302462595039412),(995,463919145500139534),(996,1040432131183337622),(997,1117015865104736310),(998,576514083986653209),(999,69521425919072440157798539),(1000,213310893555784),(1001,8590884914),(1002,8228090130621837713547),(1003,75564800543959785588236422),(1004,16980361403),(1005,75566091820550744108662930),(1006,1139514072368496794),(1007,1414163272303042586),(1008,16779059407),(1009,3416411),(1013,16644964481),(1014,4169319985712998858769),(1015,1292577078822617102),(1016,138555109933185),(1017,136355549806721),(1018,16644833409),(1019,157234122457113),(1020,1040432130981970062),(1021,139104060432565),(1022,13208413754460270542886),(1023,1053965465020031072),(1024,932347939015483531),(1025,12684591131),(1026,70370891841550),(1027,9335174032310597722319),(1028,68727597629510),(1029,8892371093803075444872),(1030,1126029113016426669),(1031,1135039063399211180),(1032,626472622319204114791516299436),(1033,8523395675534191108231),(1034,8634076139426088599690),(1035,6494024117452704669832),(1036,9298244509318241452204),(1037,16644489389),(1038,1126002722925281450),(1039,97318457409680),(1042,1126003273486385203),(1043,70376865202264),(1044,137451504312474),(1045,1139548160517308584),(1046,132506252378321),(1047,132505110683697),(1048,11142315338119445266446),(1049,1040455771018895529),(1050,8633913992245169733770),(1051,170428262178838),(1052,132505379938511),(1053,1126029114626662539),(1054,1139543212648317098),(1055,1139548159443116093),(1056,1139543212648267957),(1057,203416228290615),(1058,136355885293748),(1059,614091105900292574227858055366),(1060,3481963),(1061,1139548160517701813),(1062,103915594293390),(1063,96218677321870),(1064,13355929156954645553199),(1065,1053937981860438171),(1066,1085497268072218825),(1067,1504330933838921808),(1068,1135020363916157006),(1069,1085491220020134095),(1070,7674696810111240904840),(1072,13577366650333239574576),(1073,85770296074299),(1074,121510599155912),(1076,1080963428250878096),(1077,9150670557827942711496),(1078,136904298930380),(1079,16644415640),(1080,102261762416683),(1081,1126029660623855691),(1082,1135044010866049236),(1084,16912425077),(1085,15705358435),(1086,9187577558973267247304),(1087,1085491219147604166),(1089,837770145803919495),(1090,8486326530506415587462),(1091,614088989948030818806362538136),(1092,623994626140594960057253593254),(1093,1139548160517677269),(1095,119310837670022),(1096,48382203019289),(1097,136905573990569),(1098,12282331289),(1099,157232310468633),(1100,3948017606374231113750),(1101,8389599320),(1102,8590688282),(1103,70375925579855),(1104,8389402698),(1105,3099408829990284967942),(1106,15033663521),(1107,8486340043499488149518),(1108,1135037413930541228),(1109,13356005721448725102666),(1110,1121528813870252208),(1111,123709622419609),(1112,132502963167313),(1114,9298244509318241820880),(1115,8523206506205483950226),(1116,1126034609567867050),(1117,515043509127709532471063355532),(1118,999913480378343563),(1119,4722803382616940871706),(1120,576504186167099418),(1122,109960827576454),(1123,70729798237268071574225031),(1124,9335178530411660304589),(1125,30239925469210),(1126,9335119977016817238189),(1127,1085494518957400233),(1128,1040455772629491847),(1129,3408000),(1130,8633778838620776693774),(1131,9187577559523492823249),(1132,9224439519174247137453),(1134,73752592536779443454320793),(1135,576493191252230170),(1136,70372435574806),(1137,13577744960948678787176),(1138,999913480378728583),(1139,8486502187386772472008),(1140,157233854021658),(1141,13208413754460270772294),(1142,1040455771018903687),(1143,15503999145),(1144,136904701657257),(1145,127008761110697),(1146,1044962122311254216),(1147,9224218816401206624403),(1148,1121530463808970968),(1149,8671005664617535496397),(1151,190221686227003),(1152,9224435015574619799756),(1153,74961702850853658038632600),(1155,851278747542053002),(1156,1121528814205984976),(1157,1288072926284955665),(1159,1288061930698883089),(1160,157233854021661),(1163,8634076139976448901318),(1164,9298244509318241714380),(1165,76473782561672416254984396),(1166,27447713802),(1167,1842129479904903178),(1169,8892344075504718160017),(1170,1013431975707648145),(1171,1053937981860438159),(1172,157232310493209),(1173,5132068672589819325845846715908240),(1174,70370891874326),(1177,66526627708953),(1178,8590688285),(1179,2941275),(1181,19260997658),(1182,579425459811477041093015068872),(1183,70730646949643193492799688),(1184,9335178535359059812509),(1185,9224218816401273733266),(1186,22951952409),(1187,3099408829990217859078),(1188,378345804442165266),(1189,198463056855046),(1190,76473782548158868056817868),(1191,486447590541033551),(1192,157231907807249),(1193,12684984488),(1194,626473226929687874697927688392),(1195,9187564043226314293448),(1196,23220543499),(1197,190221686104093),(1198,190223900696605),(1199,1612347497450889295),(1200,23220690973),(1201,1121528814205984944),(1202,9335178537559157080276),(1203,3039579),(1204,544757697290793403921059741836),(1205,128457260727661745998151750),(1206,1630362445917511754),(1207,139103053611165),(1208,9335178537559157080281),(1209,23220273211),(1210,1085494518957547718),(1211,1842015679511912458),(1213,15772401851),(1214,1121528814071767238),(1215,132506990485703),(1216,132506990485680),(1217,1504253408134668358),(1218,1630361895557636173),(1219,1504313881341321230),(1220,127008761258150),(1221,103916064104594),(1222,9224214310052061986962),(1223,9335137990867584409801),(1224,1058449279075721355),(1225,8892344075504718610592),(1226,190222692900923),(1227,1085481871217631337),(1228,188023401283663),(1229,127008760193063),(1230,1080994218401956011),(1231,8560329705972183711912),(1232,837770147146154130),(1233,8523233532199885226119),(1234,22951804947),(1235,132505379938449),(1236,1121523315976560841),(1237,1044962122311344334),(1238,1135044010866090200),(1239,9298280541963484373208),(1240,1135044011470029001),(1241,8892389116998885998797),(1242,9298280536464919527625),(1243,1139539913106604205),(1244,136901278662809),(1245,1139539913106481325),(1246,9335178535359059812533),(1247,1139547609687875765),(1248,3099395317539115450374),(1249,9224218816401273946282),(1250,138555176919241),(1251,8590884962),(1252,70376529682535),(1253,842273746773524627),(1254,1139539913106366621),(1255,16980467934),(1256,136901480054956),(1257,16711606444),(1258,136905372827817),(1259,1139547611097555113),(1260,1139547611365474472),(1261,797232803033186448),(1262,76171514195260714266558664),(1263,1139514621654532253),(1264,139100905865373),(1265,70375657111631),(1266,70376529608754),(1267,132506990280785),(1268,9335178535360200933549),(1270,53199119357155448965939336),(1271,9335137991417541386413),(1272,1558433493733277729),(1273,8486502192334641946826),(1274,75566534713553545852207242),(1275,1612347497450889286),(1276,1752090477739524102),(1277,23220420667),(1278,9335174029561080512725),(1279,932325396946477190),(1280,1126029664987168970),(1281,1139547611365736648),(1282,9224218816399394660499),(1283,12619041175976855322696),(1284,1288072928097067030),(1285,9335169523212338495688),(1286,1139544862318485724),(1287,999913480378474635),(1288,1612398074985767010),(1289,9298244509318241714379),(1290,1139543212648243404),(1292,24831746146),(1293,1040455772629557383),(1294,8228094636420958159018),(1295,53881975750678),(1296,9335178537559492624589),(1297,1139543212782157992),(1298,100067437764751),(1299,130306356682952),(1300,75564763632452841478873227),(1301,111225898316026437949849648),(1302,48380659310606),(1304,8590655558),(1305,623997346519062210572633743530),(1306,1121528814205870288),(1307,134705007132872),(1308,9335178538108913000636),(1309,76473782584192613549408465),(1310,9335174021314206367904),(1312,247725469443760142),(1313,9335174027911947329752),(1314,2974031),(1315,579418204928159558188122193952),(1316,576493741612023834),(1317,8892375600151817486536),(1318,1121528813870399686),(1319,1121520016837714127),(1320,626473226929692370600772370637),(1321,1139548159443697845),(1322,75564800543959785588080774),(1323,1058448728716075162),(1325,123709890822301),(1326,8302034751047790559389),(1327,13429788193594314203180),(1328,1040428282691068039),(1329,1085463728873414798),(1331,1058449279075868826),(1332,1085463729074946190),(1333,8486322025257252274310),(1334,32039412254177976394047494),(1335,1139540462862303419),(1336,9187564045425740357849),(1337,1085463728604979342),(1338,1044962122311000233),(1339,48383478251546),(1340,8670987650768647307402),(1341,8302034753246746378385),(1342,8590655510),(1343,8117409665079062012051),(1344,8117414157133615882380),(1345,70427603630808318149271692),(1347,1040428282691272873),(1348,1126003273486385299),(1349,1139543210836074669),(1350,23690149910),(1351,157232310493198),(1352,96218677100583),(1353,128658364219558),(1354,38484651982862),(1355,1634898480936575074),(1356,134702389682331),(1357,9150670557827942441133),(1358,4868293340527363209823885051658376),(1359,75564800543955386132258950),(1360,23575750664013640577925126),(1362,8523413684433464967302),(1363,170428262178854),(1364,8892339564757392293904),(1366,203417436250167),(1368,576487143736950822),(1369,9187577545776375971992),(1370,127008760782983),(1372,76171219020329538498928782),(1373,1121528813870399654),(1374,1013431426220679325),(1375,1139544861982818491),(1376,9335178522163913654445),(1377,1630362445917511722),(1378,9335092956520846581959),(1379,128657693171850),(1380,128108541304966),(1381,12323479009999991726094),(1382,126458401448070),(1383,139103993340111),(1384,1121528814205796553),(1385,1126029114627170474),(1386,113259361722383),(1387,1504258905759932430),(1388,111225898279992691517685777),(1389,576504186167099414),(1390,22951952439),(1391,544750442702745451429784289418),(1392,15033565217),(1393,927843788289327131),(1394,106390195055573522660458525),(1395,9224457533572756381866),(1396,571996610059631317857938620590),(1397,8265078190510791786529),(1398,12322934001327489499150),(1399,100954161410918088182415374),(1400,113257281757265),(1401,13824811023),(1402,56826413423925238221193362),(1403,842269349062525062),(1404,9224218816400871252138),(1405,9224218816400871252141),(1406,16912425048),(1408,842272098110234792),(1409,4381495701185263034733794614706310),(1410,1126002723126616218),(1411,16644464807),(1412,1040455772562309254),(1413,15435685959),(1414,137451504312490),(1415,11745444009),(1416,123155772473377),(1417,9334894774494990540970),(1418,6862977020473640075402),(1419,9335169526511208620205),(1421,1139539913509036205),(1422,9224214306203972616334),(1424,6863013050369096958087),(1425,128658431598758),(1426,1008908581582118970),(1427,1139543212648366256),(1429,1504261104783187982),(1430,1135007168165814326),(1431,8670987641421523443850),(1432,75564763627951990429139090),(1433,1035927977034801206),(1434,435806883542358030672054009992),(1435,1040455770549117063),(1436,9224430507025579335855),(1437,1130531065322496166),(1438,123709286916241),(1439,96768768532615),(1440,9224457533572756398253),(1441,130303873360038),(1442,8633913992795529773222),(1443,1139543209359564969),(1444,13577348635934797389872),(1445,396360752975921222),(1447,1139547610761617589),(1448,8892344075504718643412),(1449,626472924550663517102916993240),(1450,1139547610761887925),(1451,1558304301116940314),(1452,1121528812594897041),(1453,3837386691974577864718),(1454,13355929156955920621615),(1455,1121523315976298665),(1457,1121524415823773900),(1458,1013423729169260689),(1459,621516630368206037593225756806),(1460,9335151509361906786461),(1461,1116994972370542650),(1462,1117024664621293736),(1463,70428415436174596618125454),(1464,1080981022584717456),(1465,1135035757279961163),(1466,1053965468308422745),(1467,96768768655499),(1468,626471413208890032881357258924),(1469,16643792985),(1470,4807475826508591366795195292188810),(1471,5132068666241372136679530912972944),(1472,8892344075503443116185),(1473,1085491219280551951),(1474,128104850071694),(1475,8634076139426289926282),(1476,9298280541963685331113),(1477,12215058455),(1478,1121528814205788361),(1480,19193372697),(1481,23690149958),(1482,1612347497450889254),(1483,128106460790951),(1484,7600761199081552486428),(1485,8744810635517526139046),(1486,1612345848116142118),(1488,96768767614991),(1489,114912791191690),(1490,8523323599795929792657),(1491,1135033563760001095),(1492,74962293209700666021634215),(1493,13356577678601401155626),(1494,69521425914549045226987654),(1496,67103057766501116172501018),(1497,19260964934),(1498,9150666051479267508390),(1499,9298276032309361516649),(1500,1612380483001057383),(1501,138554170392762),(1502,9298167905233958125594),(1503,1053925883809448025),(1504,9150639029324163661929),(1505,190230343147549),(1506,9187564043226314383566),(1507,190222692900890),(1508,1630361895557521450),(1509,10470252679),(1510,1058442681200779430),(1511,128103306305670),(1512,1139544860908814523),(1513,130302598029450),(1514,15436726343),(1515,9224435011171875250322),(1516,9335178533709792256157),(1517,8892330559207405863110),(1518,1067475719784079514),(1519,842273747646120104),(1520,75566534713545849337929884),(1521,13208413754460539248710),(1522,13872528070710125273191),(1523,1058449279075877039),(1524,106390195001530327400448017),(1525,1085494517682217105),(1526,8670811983992216232071),(1527,1139544861982556347),(1528,1062978719843836074),(1529,188024608727062),(1530,596757829582516454190334148784),(1531,76171551088751611135533226),(1532,1139513522210095258),(1533,576504187979350030),(1534,70372703862798),(1535,576504186972405777),(1536,75264524642109965081100456),(1537,203416832630834),(1538,481941788937347119),(1539,544755279439118145865691332752),(1540,76171588022775454071480489),(1541,1288131758478589974),(1542,12483526683),(1543,102264782405655),(1544,32341717509559933328547854),(1545,1085495067438088337),(1546,563012083009773610),(1547,1504245711217672239),(1548,1504258905692782639),(1549,20804198438),(1550,138554573168781),(1551,134705208270977),(1552,24832139380),(1554,222654258888719),(1555,131951059410991),(1556,131953275027628),(1557,16711516313),(1558,113261912113175),(1559,74962256293718159898493070),(1560,102814874558598),(1561,100617394946201),(1562,1022413884181815462),(1563,1914089222441812010),(1564,12987070839973862440977),(1565,1040455772562309263),(1566,623997044324487282614945054891),(1567,1085466478122492072),(1568,132503232192687),(1569,238048227287078),(1570,1013428677307007121),(1571,108205354897646657156735074),(1572,1013429227197423769),(1573,9335137998015349260457),(1574,190222021648413),(1575,9187564039927511089312),(1576,1139543212648267893),(1577,1013431976714248337),(1578,576493741612130330),(1579,1693419988130340967),(1580,70372703862806),(1581,1878034033922203674),(1582,86446682307337514650034208),(1583,1139543212648169648),(1584,70370489188366),(1585,1085495068646301872),(1586,9335065933273479315616),(1587,1126029113016328365),(1588,72845455256526777952116878),(1589,139105000063157),(1590,238046415110158),(1591,10552672619530864033806),(1592,576519582752784426),(1593,576519583088328746),(1594,10552465453942837608470),(1595,190230343270459),(1596,113263389532303),(1598,9187491980684071370912),(1599,138544975380512),(1600,78623671582742),(1601,1288072927828508689),(1602,157242376847374),(1603,103916399558813),(1604,68727597703200),(1605,1008928923822727311),(1606,6936682921528617173085),(1607,127558584156326),(1608,96768164479022),(1609,3288653839),(1610,936862535503691847),(1611,932341341542989959),(1612,9224214305103185821742),(1613,50581226127389),(1614,1121528813870096557),(1615,1058458625931436205),(1616,16711360566),(1617,56220363850866126269710358),(1618,576504185160384529),(1619,927837189340135446),(1620,29058588710),(1621,8590688315),(1622,85771570864144),(1623,1288072927291637782),(1624,12987084355170791555104),(1625,12322825905590583353358),(1626,1121523314097250473),(1627,1288072927291637785),(1628,824254950418817166),(1629,28253552662),(1631,4722848400468722704410),(1633,4722848401019082498074),(1634,9335151509363249029277),(1635,32039965665507386935296006),(1636,139100906021032),(1637,1135030259722166361),(1638,20804231223),(1639,136900741759129),(1640,576514083785015322),(1641,76472675437228434505547921),(1642,1139514622124392616),(1643,12483518599),(1644,72845418363038630533013646),(1645,9297978721614015414304),(1646,102266795638811),(1647,70377133580347),(1648,1085494517749383337),(1649,8590729241),(1650,1085481323140030609),(1651,1135030259520807008),(1652,8892389092256384262289),(1653,75566571647576290148827274),(1654,71031291808897980798419078),(1655,616566985868164852638689968280),(1656,9298244509318241558704),(1657,1135035756072149085),(1658,5111711970866114490478215791067284),(1659,10201596001),(1660,123160268636207),(1662,70377133776994),(1663,396342607879544849),(1664,954862089062776981),(1665,22952222745),(1666,1134990677303369817),(1667,1135043459364593742),(1668,3948017606372419125262),(1669,465519862336850895076083253388),(1670,48382471307286),(1671,75566534731581140917411979),(1672,138550948364315),(1674,576527280341049432),(1675,9298244509318174343337),(1676,837753100084912186),(1677,10200997911),(1678,130304208887976),(1679,1053939631262097546),(1680,9298240005718076661856),(1681,8597218666330316988586),(1682,1013431972217888861),(1683,1504264404861575185),(1684,842273747645841542),(1685,554660008236408864685138469000),(1686,9150666052579115155622),(1687,1058442681200779406),(1688,86445058993882116544389152),(1690,1360200340318011430),(1691,932356183070220359),(1693,75564800543959784178663558),(1694,69520134529876093897367686),(1695,75564837437447382915825810),(1696,85222285721734),(1697,1053968765232398374),(1698,76471457997153916479946886),(1699,190231216767002),(1701,72846414644858892733243558),(1702,50581494562838),(1706,13356005721448725102671),(1707,8302034751047320412305),(1708,1139543212648112304),(1709,16107184225),(1710,3948044635120163315759),(1712,1558384023360995406),(1714,8633859946850014077069),(1715,100954161428872561093558286),(1717,11142761241211866308650),(1718,1126002722723938472),(1719,1004405532784935080),(1720,1004405532986278058),(1722,396355252263272473),(1723,96768432914478),(1724,1053955569616740423),(1725,396355251793436686),(1727,16711606296),(1729,2039831),(1730,9663946777),(1731,50581494562841),(1732,621516630368210548339745874120),(1733,12766281932570769981511),(1734,1035927981128999055),(1735,569514684466392652439331405958),(1736,188023401209878),(1737,1288072926284922897),(1738,66496823744058005491163275),(1739,1504246261309030447),(1740,9335174030110903435477),(1741,1121528813870252205),(1742,544756790596415182150296567953),(1743,157240564826126),(1744,623994324093756131316914692244),(1745,8302025739450220486801),(1746,76473745654670720973349071),(1747,65287787225962336526409864),(1748,8670811988390866698375),(1749,7637740269920173834383),(1750,9224214310601817776275),(1751,10200817681),(1752,27985002522),(1754,1040455772025577647),(1755,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ce03987ef1b25 0x61226cc29702e9 0x13ee2838575183e 0x2b8435c877b0e2d) (w 0x19066ad87128bb3 0xa74559818316f1 0x1c5c60286f08caf 0x301437a46678e2a)) (q (w 0x90233ac72b0e5a 0x33545f746819516 0x16aa369c107169e 0x9040c18a8b108a) (w 0x1f16243883c8dc3 0x1f123f2c10713b6 0x12f44c087e5043a 0x25fc42383830a62))) (q (q (w 0x1d442d87b310aa 0x41c3f587f50756 0xfa42b189f68fcb 0x191432186650f72) (w 0x1c6c38a86df12b6 0xbb422084250e2e 0x1ecc21e891705fa 0xeac03a810710b6)) (q (w 0x4a22b1c7eb0fea 0x1d41618a89117a 0x1c043f587f50756 0x165c2d084410ac6) (w 0x41c42d87e509f2 0x2e1a2b1c7eb0fea 0x158c50781e9043a 0x13e448b831718c6)))) (q (q (q (w 0x10f43d987e50a0e 0x1fd43f583ab10b6 0x15d22b1c10700ea 0x14bc41c87e58aa2) (w 0x283c3ec81ea8fcf 0x1fa60fa810700ea 0x1fa422e87e7020d 0x190222ec56303ea)) (q (w 0x7dc0c247b58f6a 0x16ac3f3c2731126 0x1ed42a88439133a 0xd8c0838641073e) (w 0x116c14b829e8fd3 0x18fc12786510de2 0x4640b4895b08b2 0x1c5c38a86df0906))) (q (q (w 0x1b4c38087130d72 0x15440e1817f0a0e 0x2eb222cc425020e 0x79c0f58003011a) (w 0x14cc25d86d28fdf 0x249c0018bac9043 0x235c410482383d2 0x1d44b784590fde)) (q (w 0x36642a883a7070e 0x41c22e83ab1072 0x16aa22cc5630fd2 0x1fba42fc50703ee) (w 0x366422c885f0fb2 0x1d43f488390aa2 0x239a22cc563020e 0x283c28284b90682))))) (q (q (q (q (w 0x1fa645685350a6e 0x252a433c5750ac5 0x124c0d583ef0026 0x1a2c19a86650c76) (w 0x120c29e866f0d12 0x30da009c73d0e6e 0x14f433086890a32 0x4c38b87150906)) (q (w 0xc2405988670a8a 0x23944738ac90012 0x283c48b834105da 0x10f421281c30ac2) (w 0x11643f4864108ea 0x41c03a856308ba 0x2ce56289168027 0x190423a843d0026))) (q (q (w 0x1d422e84590fd2 0x41a009c563020e 0x6ae3208013159e 0x1694184c89312a5) (w 0x242447d44598f1e 0x11765c6883905d6 0x1d422e855108b1 0x15dc0d584f90ac6)) (q (w 0x15d2009c013020e 0x17d437841ab8a5e 0x1a5c62386ec88b3 0x2e4432d85df0392) (w 0x117637186d10906 0xa5c22e85090dbd 0x1176570811f08b2 0x61c284c2250dd9)))) (q (q (q (w 0x1994157848f0392 0x313432486450ba6 0x1c4c36f84830232 0x6145b4845c8beb) (w 0x129425d870104e6 0xe1c00985331042 0x15440d58d990e2a 0xe9c08383a105d6)) (q (w 0xb241d587170ac6 0xe84175855111ae 0x11760838563074e 0x23409580cd0011) (w 0x348c010828b0512 0x116a145c225044e 0x1b3431f83fd0ca2 0x1b7c14b816912b6))) (q (q (w 0x1bb433386b90e26 0x25bc1e983e10516 0x20842d58701084a 0x6ac22e88d70aea) (w 0x36642a883870026 0xeac1d383a105d6 0x36643e281070ac6 0x41c1d383a105d6)) (q (w 0x24fa009c0130ac6 0x22b429b85050972 0x254a0b4cc5f0a6a 0x36220d5c1071516) (w 0x15bc2d285ab0aee 0x5a425c84ad0a56 0xf8660f85748517 0x6ac14584fb0a61)))))) (q (q (q (q (q (w 0x4c2c08075020e 0x12e452140138ac6 0x4c42d87b3171a 0x1c52009c1070ac6) (w 0x1c0438b81c91586 0x110426c847c88b7 0x41c009864108ea 0x1bc222ec0750ac6)) (q (w 0x109436f845d1936 0x56c08384750882 0x4c320807508fa 0x273c449865688bb) (w 0x41c2a8864100ea 0x18fe127870a89f7 0x13ee320816f09f5 0x148c1768db50e91))) (q (q (w 0x17843dc85cf07de 0x15e4380890f0bbe 0x2da44aa848909de 0x12941488185139a) (w 0x27f4449857509f6 0x10e42b18551070e 0x1b3407687190d72 0x1ed408387af02de)) (q (w 0xd8c22e83a5073e 0x244227dc0130c82 0x56c378811702f2 0x13ec36f87af09b2) (w 0x158c08380130c82 0x254c2d345238652 0x195e0838577136e 0x1c0426c815b08b1)))) (q (q (q (w 0x148c32b89550af2 0x224c27d87af0872 0x1ed42b181070aa2 0x11741cf8363074a) (w 0x1f8222cc0130c82 0x116408c87010af2 0x4c32084fb0dbe 0x104c3204013820e)) (q (w 0x16040d544598fd6 0x263c22c41ab8fea 0x1176009810700ea 0x25b226ccae102a9) (w 0x1bb227dc5dd0cd6 0x9e436645238456 0x23449588af04f3 0x56c037801307e2))) (q (q (w 0x117408387b308f6 0x158e3fa83ab00ea 0xd840b780690a69 0x1ecc175841b0a0a) (w 0x1a4207827880d3 0x239c00983f10ac6 0xe04037887f05da 0x41c3d9847b02b6)) (q (w 0x1fd41d5807508ba 0x1c045d9877e80d3 0x11ec0ad80690af2 0xe0417687b300de) (w 0x1d43fa83ab10fe 0x117400983f1020e 0x239c30482ea80d3 0x2c8a13cc3ab081a))))) (q (q (q (q (w 0x36946cd881f043e 0x239c1c08169095a 0x41c009845d00d2 0x82c3cb436180ea) (w 0xa443808c01154e 0x158428b8107137e 0x32742d545638916 0x18142b181850a0e)) (q (w 0x12741f481870c7a 0x25f4176848911e2 0x28543a583f1095a 0x20e41ed81070742) (w 0x12942fa45638026 0xb240fe87010a66 0x217c2d58b690da6 0x1174083817f0a0e))) (q (q (w 0x1c5438b801307b6 0x48c00a868e8beb 0xfac1f4854f0242 0x174c3dc8687055e) (w 0x116c0e486730cda 0x120c083857f0e02 0x1b42090c7150e2e 0x1d3c299412399fe)) (q (w 0x1d41398185036e 0xa440d34609820e 0x2e6c11381850042 0x61232dc107168e) (w 0x274c33346618522 0x1c043f7865b0dda 0x16ac2d3852d0af2 0x1d2c2fa85730c12)))) (q (q (q (w 0x20e41ed83a1142a 0x117413c83610ac6 0x1a403a81070026 0x9e61b187b480d3) (w 0xd86345863b1289 0xfc436685f306f9 0x9e451e815b082e 0x4c2068075020e)) (q (w 0x1a603486410fd6 0x1c0213cc06f1459 0x15142d185790ef6 0x56c24183610a7a) (w 0x21b423d86cd06a2 0x19046138417149e 0x1ae41f8810700ea 0x1174009806910ca))) (q (q (w 0x12ec34085aa86c3 0x14140b485310ada 0x4c08380750742 0x14cc27781208be7) (w 0xb6c0c284bb103e 0x51c16482d705b2 0x13c2b083f1020e 0xd040018075038a)) (q (w 0x17cc17583dd0792 0x1a422e88650416 0x1d6c36f41218026 0x1f3c38983870242) (w 0x10641a0886d0d9a 0x1c5403a83610be6 0x1174009806910ca 0x24f2090c4c90416))))))) (q (q (q (q (q (q (w 0x1fd43f583330756 0x1d426481210667 0x486034845d020e 0xbac3f5840d0c81) (w 0x4c0838339142a 0x13421b0c06908ba 0x2124176848d0a32 0x1bc31c88150cca)) (q (w 0x120c0768a2d07d6 0x11ec36687cf02b6 0x190438c8417149e 0x1c5419483f100ea) (w 0x1174009806910ca 0x331228cc3610e2e 0x14c40c281750ada 0x2fd428282350472))) (q (q (w 0xeac20b886d08f6 0x1a4432810700ea 0x484376845d0026 0x17ce28c83610e2e) (w 0xd040c2850516a9 0x5a43e782350472 0x1a4432810700ea 0x484376845d0026)) (q (w 0x48628c83610e2e 0x5ec3ad81410dbd 0x13c0e286cd0e26 0xf7420883410006) (w 0x4841c3876b0742 0x219403a85190be6 0xd8422e801300d2 0x41c03a83610666)))) (q (q (q (w 0x5d2090c06908ba 0xeac3da417b85b2 0xf7608f8a768667 0x169c2bc85198e02) (w 0x245c1ed82ed0356 0x2424432850505d6 0x1fd432085631b4a 0x4c1f8810700ea)) (q (w 0x484034832908ba 0x6144678d3e8ac7 0x168c2d3850705a2 0x17ce3f581070af2) (w 0xe0c17684890a32 0x16c02a80590756 0xd841a087eb000e 0xba41ed83d9081a))) (q (q (w 0xca400983f100ea 0x14662b1812100d2 0x12c408386e10a69 0x128a2fac7eb0a62) (w 0x29dc1768815043e 0x15e43808489023e 0x17d411a81851096 0xcec29a85310962)) (q (w 0x22bc432836106a2 0x1d43f5841b0756 0x117400983f1020e 0x158c09080690652) (w 0xb6c0ba43618a32 0x12d42d5817b030a 0x105c1bc849b0ada 0x21b41a885770912))))) (q (q (q (q (w 0x4842b180690026 0xf72090c10706c2 0x1c04090876d05da 0x1a4194801307e2) (w 0x11ec08385790a32 0xcca090c56300ea 0x5ee28c856306c6 0x5ec43281210fc1)) (q (w 0x4c22e80690ac6 0xbb413c876c8027 0x1b7c36681171aea 0x56c23a83f1081a) (w 0x4c23d817302e2 0xba420d406980ea 0x35d4366412185ca 0x1c0408f891705da))) (q (q (w 0x45c0ad846282f7 0x1b3407681710dbe 0x9e61f8801302e6 0x4c1d783ad0c81) (w 0x25fc05083828667 0x10942f643618a6a 0x9e451e43798d9a 0x1fac03a8333020e)) (q (w 0xc5c48b42798c82 0x164c21e87b30aea 0x1fac320827908ea 0xccc1ef81070aee) (w 0xd843d9427980ea 0xa443334361988a 0x1fd438081851212 0x8f411d86ed06c2)))) (q (q (q (w 0x165c29a85310376 0x41c2bb85790026 0x9e403a833307be 0x307c0d585aa86c3) (w 0x41c29a823d030a 0xd8423a87f505c2 0x9e400980750666 0x164414585748357)) (q (w 0x11d43fa81ab0b32 0xccc1ef810706c2 0x116a0d5c27900ea 0x1bb4148899f1092) (w 0xfa411d852b0c72 0x61448b82ed02d2 0x15e427785070a0a 0x15dc24480750666))) (q (q (w 0x41c1ef81ab07e2 0x9e400987f505c2 0x9e419987f5146a 0x4840bd42e18356) (w 0x314c23d815b00d2 0x15dc2bc801305c2 0x1d419983df020e 0x2b22009c1ab07e2)) (q (w 0x2f6c47287f5095a 0xf6443287b30a62 0x6ac4c780130b2e 0x1d419983df04f2) (w 0x191c5ab4013820e 0x486009871080d3 0x2664277896b0c71 0x5ee24182f3129e)))))) (q (q (q (q (q (w 0x6ae0e681c709ed 0x48432083f102f5 0x28020e6c7150e2e 0x285427c8a51069e) (w 0x1fd408381cd0aee 0xfc44a741cd8c82 0x1e4c25742798242 0x4c08381cd095a)) (q (w 0x2b520e6c6410fea 0x304438b42e18026 0xcce09081070aee 0xd8608380750fb1) (w 0xd8438083330b61 0x734116838700ea 0x258c3e387148667 0xe1c09086410fea))) (q (q (w 0x9e45e2871486c3 0x18a433584d10902 0x484009832f06d6 0xed450a8717070e) (w 0x1fd41b084ef020e 0x73432083f10666 0x16ac2b6878684f3 0xdac52284d686c3)) (q (w 0x1c5c241832f0392 0x190408387010f52 0x13621eec20b0242 0x70c12582c70226) (w 0x19ac0e584d70a7e 0xdac31886290ee6 0x2c9c38b8483065e 0x15e42d185450ada)))) (q (q (q (w 0x1c54243836107ba 0x9e41df835712c6 0x1fd400981070666 0x1d2c1c381210c82) (w 0x2d2a13cc1cd0636 0x1fd41c383f1048e 0xed450a8717065e 0x4843208107039a)) (q (w 0x91e1da8a150912 0x1904083827905c2 0x91c0834279839a 0x1222123c641039a) (w 0x2d5461f42e1939e 0x1fd4083896316be 0x2d540c243338c82 0x1fd408382350472))) (q (q (w 0x198c24743b58c82 0x894037818706d6 0x116e42f884d07bb 0x2dda1eec3dd044d) (w 0x70c0f58bc9152e 0x120c197845b07ba 0x15b450688210e2e 0xed41b08533094a)) (q (w 0xd5c17083330e2a 0x9e43768247077e 0x7341c3874b0636 0x1d43fa86410242) (w 0xdaa0e6c013020e 0x1a5c317848f1742 0x120c5e4866d0ce2 0x70c1ee4247865e))))) (q (q (q (q (w 0x1c5c1978483048e 0x4841c381070aee 0x1d44458992848f 0x734239846f020e) (w 0x1b34127889084f3 0xbb42518ba90de2 0x1c0419788af1696 0x122438b8715095a)) (q (w 0x9e42bc8577048e 0x41c29984a50242 0x7341d8838707e2 0x26ac5858b4a848f) (w 0x210438b8489065e 0x4c0838711030a 0x734237838707e2 0x91c29782350472))) (q (q (w 0x14a400984ae848f 0x9e6123810709f2 0x9e4170c94f0e29 0x13bc27c81210e2e) (w 0x91e1f88107048e 0x14a44a789ab0e29 0x1c5c090801309de 0x7341d88107142a)) (q (w 0x17dc10c427987e2 0x61c0e48ad506d6 0x1c542bc84a30e02 0xbb413c82f312e2) (w 0x1c5c244832f1696 0x41c2068121142a 0x11bc1c383f10026 0x91c37683bd0762)))) (q (q (q (w 0x20b40e64247839a 0x141824247848e 0x14dc0d785f3093e 0x61438a81c30962) (w 0x141c168894f09aa 0x15e44b885a709de 0x108c089811f0e02 0x18e431a88490fc6)) (q (w 0x91c1ed82e707e2 0x122438b8121065e 0x4c1ec82e9142a 0x9e60e6840d020e) (w 0x2124109882f10a1 0x108c32486450bf2 0x15e4380811f0392 0x61c0ce86ed07be))) (q (q (w 0x1c545c582ed0946 0x9e44cc83eb07d2 0x285438b832f0912 0x41c174840f0242) (w 0x9e612381cd07e2 0x1c440e4807f0f15 0x1c5c2bc87010026 0x1d423d815b0aee)) (q (w 0x41c29a822d039a 0x5e4485431b848e 0xaba199c15b065e 0x1c421b0c1f303e2) (w 0x1ae438b80130666 0x1d423d85350476 0xc6c37681cd048e 0x26aa18dc1070aee)))))))) (q (q (q (q (q (q (q (w 0xc6a190c2eb0642 0xc8421e8505023e 0x1c0413c81cd0026 0x1c5218dc1070af2) (w 0x1c5c244831b02f6 0x91c1f881070aee 0x10720bdc0130e22 0x13bc3f18971084a)) (q (w 0xcbc4cc894f0c6a 0x1c441f881070e2a 0x288218dc7170026 0x12241904333887a) (w 0x5ec1998a150636 0x73413c8013020e 0x9e60e6886d02f7 0x5ec13c85051469))) (q (q (w 0x2f420bdc247020e 0x1d4c36f870113c2 0x10f420b86cd1722 0x11643f5840d05d6) (w 0x56c08381cd02f6 0x9e608f8700848f 0x11ec1ab85a30af2 0x2d7c4d5856d048e)) (q (w 0xbac21e801300ea 0x5ec22c87eb081a 0x2d2a123c107039a 0xcbc1f8801317aa) (w 0x3c05c81ce8637 0x287c26b82a903e2 0xbcc4a78493007e 0x18b439b8aef0906)))) (q (q (q (w 0x72c31c88490cca 0xfac31a87e30846 0x146c170400f865e 0x108c123831b001e) (w 0x18f431a87730fc6 0x82c1f8801307d6 0x5ec19784c90912 0x1fac20b86cd01da)) (q (w 0x1b32007c17b039a 0x1fac20b824781da 0xb0a170c17b039a 0x72438085791006) (w 0x1bb4083857f0386 0x1f8c2118113001e 0xfc417083eb0c6a 0x2bcc1b5431b865e))) (q (q (w 0x135438c80130a36 0x18e431688490636 0x5ec1f882e107d6 0x3e00786ed065e) (w 0x2e444a885830dbd 0x200c1f5863d0ee6 0x15dc27f85a901da 0x10f4090800f0e2e)) (q (w 0x105c20686cd05d6 0x7340bd87eb08b2 0x41c2bf807507e2 0x11040b88478801f) (w 0x1b34692841e82f7 0x18d43b987e31722 0x45c03a83eb0c7a 0x41c03a817b0dbe))))) (q (q (q (q (w 0x19520e6c641001e 0x110436f42e180e6 0xb840ad815f08f2 0x41c03a81cd0d72) (w 0x35fa0e6c641001e 0x360c0e642e181da 0x5741bc41cd8fd6 0x1b7c08b87b31aae)) (q (w 0x41c007864102f6 0xca432b431b80ea 0x4c4498d470846 0x1fac0838551001e) (w 0x1b345c885dd0fc6 0xc6c23a8c53167a 0x1d40bd86df022e 0xc6e320800f020e))) (q (q (w 0xca414d89b7199d 0x1d740ba87ed0e2e 0x1fac0838131022e 0x56c18d86b90e32) (w 0x190403a800f08f2 0x193421b841e8643 0xcac45186150236 0xbd43f1862d06d6)) (q (w 0x55c09985dd0bc2 0x1b34076840107ee 0x56c19086df02de 0x41c2bf807508f2) (w 0x7343208d5b001e 0x1ae403987190726 0x24ec54741338636 0x110436f815f022e)))) (q (q (q (w 0x1ae40398133084a 0x4ce32081070636 0x7365e189671559 0x2cc218dc7a718c9) (w 0x1502190c00700b6 0xde612581130776 0xeee24689370845 0xefe3d984710b11)) (q (w 0x3b4366816f0dbd 0x56c3fa8157151e 0x25342a28c2087bb 0xcbc38b8577141a) (w 0x17840e5862d06d6 0xec423883dd0bba 0x1fd418d8013070e 0x1d4083800f0266))) (q (q (w 0x11d400983be87bb 0x4cc3fa831b07ba 0x235403a8107001e 0xf7423a84250882) (w 0x4cc3fa831b02b6 0xefe03a8107001e 0x1c045e9804d15f1 0x165c38b88990156)) (q (w 0x1ecc07683250b42 0x14dc29a8c5f084a 0x5cc11d84750d9a 0x1bb435c83bd02f6) (w 0xefc037807f00e6 0x1d43fa831b02b6 0x5ee099800f020e 0x1ee4211815107dd)))))) (q (q (q (q (q (w 0x1a6c314862b0fc6 0x25321dfc32f05e6 0xf766cc8577090e 0x1c541ee86ab0e2d) (w 0xe1c1aa89a71b32 0x5ec0078013020e 0x1c521eec4250266 0x22b429b8c5f0322)) (q (w 0x5ec083842507ba 0xeea0c8c1330476 0x26fc380811f0906 0x1c5c1798185065e) (w 0x1c5425284bb0a0e 0x22b429b853518be 0xeee0bd8133020e 0x283438a83bf0e2d))) (q (q (w 0xe1c4d385511b32 0x1ae411d81910776 0x41c03f80730dda 0x6460bd8133001e) (w 0x1c4a1ddca430a71 0x644642416582ca 0x1c5a1dfc17b052a 0xdbc1c38793065e)) (q (w 0xefc2f0862d15ae 0x12ec0c8810705e6 0x12221dfc17b0266 0x1c521eec8f113ae) (w 0x4cc0bd83dd077e 0xa6c0b243bf820e 0x56c18d83bf02f6 0x3c0838075077e)))) (q (q (q (w 0x1d418d43bf8266 0x56c099800f020e 0x141c11e8532881f 0x41c14c8459830a) (w 0x2b841df817b0266 0x2d6222dc40f02ca 0x11762838b690aa2 0x59422d84b9199e)) (q (w 0x41c2078ae1114a 0x103e1df817b0266 0xcbc3bf84ef09f5 0xb6438b87010b56) (w 0x61460f8841137e 0x12b422e871508b7 0x5ec09981070972 0x117620783bf0322))) (q (q (w 0x11641f0c00f07c1 0x5ec099810708ba 0x17643764459877e 0x14cc380822d076a) (w 0x141c4e68bd90af2 0x4cc08383e1030a 0xed622c83bf02f6 0x1c5c197848316b5)) (q (w 0x12940c88107139a 0x4cc1da84ad0e2a 0x12b438a845b02f6 0x5ec0998107076a) (w 0xed620783bf0322 0x5521f0c1170dbd 0x6441da83e102f2 0x26dc38b43b5881e))))) (q (q (q (q (w 0x41c1da8329065e 0x1c041278a40876b 0xa444df86cd0de2 0x41c1da81850532) (w 0x103c1df819102f6 0x5ec0078574876b 0xca4406830888b3 0x15dc27c84210b4a)) (q (w 0x34242ee87170fc6 0x12e44b783e102aa 0x4cc007810708b2 0x1094207819102f6) (w 0x164c1ef4309876a 0xc261da81070612 0x229c52384831ab9 0x5d437682971626))) (q (q (w 0x110411e81f5046a 0x2d441dd8d9b084a 0xb9c25c83b70f4e 0x644007801300ea) (w 0x60c0bd8309081e 0xed62648133020e 0xb54684811f148d 0x11d42d48bd9077a)) (q (w 0x3c00980750f66 0x141c184840f0322 0xed42648133020e 0x10945a985a28027) (w 0xc2400780750026 0x4cc083850702f6 0x31743518d308027 0x5d414b8d230dda)))) (q (q (q (w 0x32740fe81f70aea 0x5ec207859505b6 0x11e408380130af2 0x18c43b98133077a) (w 0xe1c1b586290cd6 0x3c03a830908ea 0x16aa009c191065e 0x3c03a801316a6)) (q (w 0x4cc283830902f6 0x41c1da87b3020e 0x20b456840138612 0x5ec1dac4390f66) (w 0x41c09983090a0e 0x177462d86f88777 0x45c5478709052e 0x5d437385790592))) (q (q (w 0x28345b485a30b56 0x11d41738551077a 0x4c18d83bb16a2 0x3c08380750a0e) (w 0x5ec184840f0322 0x254c2d540138266 0x15d20c8cb510aa2 0x64429481850aa6)) (q (w 0xc6e1da819188ea 0xc6c2cd879f05d5 0x4c0c88439087a 0x4cc0bd83bf0612) (w 0x3e03a8107001e 0x4e08f81790efd 0x48203ac8d70b55 0x366c0c2400f801e))))))) (q (q (q (q (q (q (w 0xf742a987111072 0x2762083c8f91b32 0x14c42ba85070b02 0x48425d8a228243) (w 0x48425d81848267 0x28e42d7828a82f3 0x4cc0bc8a8b0242 0x145e589428267)) (q (w 0x57464041798af2 0x3c09c82291716 0x14ac0bc81a70b62 0x26fc5a7896f09f2) (w 0x48425d84b90af2 0x9cc13682990306 0x5a209cc1330522 0x1ada0b4c1210a56))) (q (q (w 0x1c408f80091a56 0x201449680cd00de 0xf4c376815d0256 0x352c5c5809512de) (w 0x2f3c0b4844f0f36 0xa6425d800f034e 0x4cc148827504da 0x12e428282eb0a56)) (q (w 0x5a609c84f90242 0x24b4541811f1945 0x1bb40bb815d00da 0x1e6c6918b8b12de) (w 0x48425c800f089e 0x4e40f582910532 0xa2a09cc1330306 0x5de090813304e6)))) (q (q (q (w 0x14ac0b480030271 0x5dc3fd850509f2 0x2012090c1210266 0x41c0904133801e) (w 0x3c3af87128243 0xebc1d5838715c2 0x179460541398242 0x1bb42a4867482d3)) (q (w 0x7f42ba8b251a46 0x28340c282d503ee 0x9cc44989df084a 0x109440380750756) (w 0xb6c2a4871282ef 0xeac0bb8295030a 0x1094403807504e6 0x1d609081070272))) (q (q (w 0x1d8a083c4f9088d 0xd34480412187fa 0x8d457d413989ca 0x5e603a871082ef) (w 0x5ee47a83130935 0xc4c18280230ee9 0x113c38841918932 0xc260eb81848517)) (q (w 0x85a18dc403104d 0x12721dac18715aa 0xeee5da8c3b170a 0xd1419b85f103a1) (w 0x27ec21181ef008e 0x174c32382b1055a 0x47c2a1868d0d16 0x74600788e0808f))))) (q (q (q (q (w 0xab607b81ef849e 0x1122158c1631009 0x1ab41f7433783ae 0xf7631d83ee877f) (w 0x1dda1efc2d51581 0x16bc58243e1801e 0x111e1448988881f 0x56c23f83871595)) (q (w 0x11262e8862f02aa 0x21b4223807f0eee 0xb9c57c855d0dda 0x12240c1800f0b5e) (w 0x1ddc47a8448888f 0xf6c37684c700fe 0xa2c175895515f2 0x142c2d38489089e))) (q (q (w 0x60c0bf8d1d0402 0x16bc2d48bdd0226 0x27021edc00f05aa 0x10c4217842312b2) (w 0x227c17a82ef0fc6 0x1126197869911a6 0xfba22cc07f02b1 0x116e211815906ce)) (q (w 0x2cba22ec2ed0941 0xebc29a4463890e 0x21c01680ae88e3 0x2e0452d86b288e7) (w 0x12662e883e08927 0x9c19344af82a6 0x12e60118304896b 0x162a205c40b0ae9)))) (q (q (q (w 0x89226bc4f10b6a 0x98226cc2271b1a 0x10546ab40cb8196 0x314c27dc7b309ef) (w 0x146600785d48a17 0x31b228dc19f192d 0xdd424f453980de 0x2fba29fc2290a6e)) (q (w 0x154e2bc82d11172 0x16b4424832f09a9 0x127c18984b88ac7 0x12c40ca8ce10452) (w 0x124e0b78492893f 0x12e61608853057d 0x1bd43e584350b95 0x1fc436d86ff0dfa))) (q (q (w 0x1bcc5e386f8886b 0x19243028ccc8adb 0x1ddc323895a8b03 0x162647587148b07) (w 0x10400681c70bd1 0x17444968155055e 0x10646986070eee 0x71e1f983f90c35)) (q (w 0x1182157c7a50d35 0x2192230c3fd151a 0x162e1c08383062a 0x27400b810f006d) (w 0xc9c25083830362 0x104c25982fd08fa 0x2ad43fc4037889e 0x8ac0418248813b)))))) (q (q (q (q (q (w 0x3c469410f96ee 0x1d0421986e68827 0x1c7444d871a8967 0x311420b83f10f62) (w 0x8142d088a88b23 0x166e07b82868b2b 0x237a2d2c2350dd9 0x8e454345b5849e)) (q (w 0x176650a81788b97 0x1c1436580ef08c1 0x11862bb834081df 0x179619e81e109d9) (w 0x28120d9c1b3014d 0x6ec3c945e98182 0x121c4fa45ed98be 0x17ce09482c28be3))) (q (q (w 0x77c11381af0ee9 0x169c45c8a1c8beb 0x20c54384628bef 0x17d40ef82370116) (w 0xd1e02a83468c13 0x4da30ac125027d 0x2946ce4135826a 0x3dc3dd861e826f)) (q (w 0x18ae24189e48c53 0xf6e4dd89ef07b5 0x4e2318cc271ad5 0x1caa31ac5af101e) (w 0x5c463e46398ffe 0x7a2320ca5b124a 0xf7a322c0ab03f2 0x2b9a1efc43d0af2)))) (q (q (q (w 0x182c2cf46498af6 0xc030831e8b3f 0x193667c86ec80c3 0x77404682890455) (w 0x113c007864c8cab 0x3c67c464d8caa 0x7743ea8d708cab 0x196e12b89d08caf)) (q (w 0x1dcc3888cb70d99 0x198e0ae800f0b8a 0x196c14b86ed03b2 0x30e20ecc64d0cae) (w 0x2fc2326c6830f46 0x10ac6a6465783be 0x1c7427887168ccf 0x1b7a336c00f0a3e))) (q (q (w 0x1ddc2e886cd1252 0xdb2337c00f02ba 0x5c405746718726 0x6c441481848ce7) (w 0xa2c1d6843e8ceb 0x2c52340c36302e2 0x6745848003156a 0x1a262bc88588d07)) (q (w 0x712345c0030389 0xe0a0e2c0570ff2 0x1dc2346c385069a 0x44c0a0469b870e) (w 0x11ec4c787b28283 0x17a2351c3ab0f5e 0x1ae22f4cdad03ee 0x300c38a46ab875a))))) (q (q (q (q (w 0x300c39b46ad8e2e 0x1a1c35646b38e7a 0x18ac38a46d18d52 0x2c4a315c00f0e2e) (w 0xfec2b246d38306 0x267436985108acb 0x12ee25d85368dc3 0x1bf631e877302b1)) (q (w 0x57e36f815f0d71 0xda39bc2e91365 0x15ec59c4037874a 0x19260ed86488e93) (w 0x2fa22dbc5b715c9 0x16ec01e474f8b7a 0x16ee20687e4807b 0x16423adc5791811))) (q (q (w 0x5fc030459182e6 0x1a8e22786a280c3 0x5823b5c5771299 0x16cc3df4161801e) (w 0xc8602c83208edb 0x14320e2c0510389 0x8e424f46e18dc2 0x1dee0ef8226893f)) (q (w 0xf23bfc0271599 0x16e468a403d8ac2 0x1e1e0078d428b73 0x7122d9c5b30d4d) (w 0x16f434a41c58006 0x41e2bb81068b7b 0x17da34ac57b17c1 0x3c65345f78af2)))) (q (q (q (w 0x1d3451383808d4f 0x1fc69786ec8e9b 0x29a4376478b80de 0x1e6e20185b88f1f) (w 0x234c21287e312b5 0x1e9e0ed8a788f3f 0x1c423d7c05100c1 0x2b2c35d47b59596)) (q (w 0x1aee2e8862f15aa 0x1eee597883b0be9 0x24023dfc8930309 0x2fdc11345158a2a) (w 0x50c0ae47c59076 0x12c0a447c782b6 0x50a3e7c12f0256 0x6bc68b47d599ea))) (q (q (w 0x6ec54341af8346 0x1b0c37647e594ea 0xb544668a6e8fd3 0x1fb608f87028fd7) (w 0x13622d1c9e90b45 0x1fc60c287ef83ae 0x16bc1af835309c9 0x16bc3e28a788feb)) (q (w 0x1fee028812e8f8b 0x1ffe41a81d50455 0x203e00280070121 0x1c7c3968d210ac5) (w 0x51445242838506 0x1d442b3481f82b6 0x1d463f9872f0e62 0x1c023edc5af0fb5))))))))) (q (q (q (q (q (q (q (q (w 0x3c38886b917fe 0x1bb403785f48fe7 0x5c114482182ae 0x1f3c0a140178036) (w 0x20be6d5822a8f9f 0x13962728d1d09d9 0x11d241cc3ab141d 0x8545388037146e)) (q (w 0x12b422783ab0e6e 0x150c12587c8806f 0x1bda10ac481090e 0x1d2c525473781ee) (w 0x2bc438c474b87b2 0x1cce1ec873290a3 0x43a25dc2390975 0xb5c0ae410f83c2))) (q (q (w 0xb041f18d0090a7 0x70c2b148598286 0x135e2a384d690bf 0x10fe21f83b90c81) (w 0x311462984f710c9 0x185227bc44f16ca 0x165c45a4615819e 0x105c62246418a62)) (q (w 0xc7429784c290cb 0x1ad43ae86f88987 0x1fca3aec6fb0db6 0xe7e052815b073e) (w 0x215e2d6862d10ad 0x11d423c8a6f073d 0x7f410085a90b5e 0xc745018b6c873f)))) (q (q (q (w 0x16ec40d486782fe 0x11d42d5839f10ce 0x7f410085a90b5e 0x21dc09687f290ef) (w 0x11e4052815b14de 0x8042d485af08ea 0x4b442b487783fa 0x1c6a42bc00f070e)) (q (w 0x1a4c38c871517ca 0x1c6a440c00f0baa 0x3c38c87151456 0x215c2dd88809117) (w 0x219c43b82450f2a 0x12242d58545073e 0x11d423c80a50aee 0x7f410085a90b5e))) (q (q (w 0x56c35d83e0873f 0xedc1d588f50dda 0x29bc1cf852f046a 0x2941c385770912) (w 0x16a42d7847508f2 0x2d8a1cfc1fd0402 0xede1cf843d0872 0x15145f7891715c5)) (q (w 0x804007889d138e 0x1c8221cc28b03fa 0xa2c21c8483122e 0xe7c21e8441084a) (w 0x10743f184128873 0x10e435dc32f0b77 0xedc3d983170986 0xede1cf817f084a))))) (q (q (q (q (w 0x44c08c87dd0e11 0x130e007889c8873 0x7d41db86e70872 0xe7c21281fd0882) (w 0xedc2bb8a38876f 0x1bc21dbc1fd0402 0xedc2ba8545039a 0x93c3e941cd873e)) (q (w 0xe7c22081cd0db6 0x3c1db85750a8a 0x1b1c0ae8d86839b 0xa5c1cf8441084a) (w 0xe7c007879f039a 0x15044128700839b 0x45c20f86430d0e 0x164c2a2842503ea))) (q (q (w 0xedc0fe839f0aea 0xb0c1bc82be8873 0x10940fa84390dba 0x15d42c985450882) (w 0x7340fe839f076e 0x1c441c9888a839b 0x2f8a1bcc7190d72 0x9d4088439f85e6)) (q (w 0x3c49a86de876f 0x54a21cc441084a 0x32dc36345419276 0x24b22c9c07f151e) (w 0x91e0ae800f048e 0x91a321ccb71041 0xa4c3784247981a 0x1a1c0c28aad0f3f)))) (q (q (q (w 0x1514380800f0d52 0x16bc21c82470b4e 0x16bc21c85a704ee 0x1ddc3238d468fbb) (w 0x16a43ee85011043 0x3c21c844f0b5e 0xa3c16e47dd981a 0x208216ec329101a)) (q (w 0xb742114821801e 0x1ddc62a86470de2 0x1f7416487011042 0x303400785af089e) (w 0x1fc6bb4247848e 0x2cf46d142dd80de 0x20961c3847e8fbb 0x181c3ef883f1559))) (q (q (w 0x273441047df8396 0x1ae465c86ec907f 0x119c03786f115e6 0x47c0ac8951107e) (w 0x10e422785af0932 0x271a233c6cd048e 0xf2c4f1883f890a 0x192c32e8437079e)) (q (w 0xcac19885bf0b8e 0x191c4ca842313f6 0x1b3c007811f07c2 0x119c07a80ed01e2) (w 0x4c422784530afe 0x346c0f743cb848e 0x6120f7c7010796 0x81c03581110062)))))) (q (q (q (q (q (w 0x50c0a480070182 0x211417480d90f9e 0x19c3ee42078aba 0x16bc21c814916fe) (w 0xf2e12381ef02de 0x169a21bc7a51595 0x16bc21c85a9040e 0x81e12381ef02de)) (q (w 0x16bc3cf811f0fbd 0x104c0f784390e02 0x81c16d8467830a 0x6fc2504207848e) (w 0x3dc3b3856c8c97 0x155c1e5479f81ca 0x60c16c80d70b4e 0x91c0f784390b5e))) (q (q (w 0x2b2a1e5c46705b3 0x18bc43382dd02f6 0x7ec14584890eee 0xf2c5ec89cd039a) (w 0x16bc2d485a706ae 0x11fc1c3800f089e 0x10e416c8207082e 0x73612381ef02de)) (q (w 0x91c0e682db0795 0x7be14a8a1c839b 0x98400380bf16f9 0xadc42c8171052a) (w 0x56c49642079126 0xb5c21c85af16fe 0x2e2c374800f039a 0x49406f8113052a)))) (q (q (q (w 0x16a40f782070582 0x15442d7829b05ae 0x7344df81851126 0x9c440240df8872) (w 0xa2c0d8800f03df 0xa6c0ae82951716 0x10e40e689bf030a 0x7bc14540df81be)) (q (w 0x6c42d38b8b10a6 0x26fc2d78571052a 0x105c0e6800f0872 0x81e2c986ec83df) (w 0x26fc0c281ef01bd 0x312a06fc1cd0872 0x19c435c41ef8472 0x128431782ed0e32))) (q (q (w 0x2a1c00781bb0eee 0x17d4243806f032a 0x16bc0ef86090f76 0x1b3407686a6848f) (w 0xb6602882c310a6 0xb6404b80230c95 0x13fc2438da30332 0xe1c19484eb09da)) (q (w 0x16bc21c836d06de 0x24c03783e10c5e 0x113c0e6828b048e 0x29e40df8c8e8797) (w 0x368a233c003032e 0x128416c84a511c6 0x121c27784ff0332 0x25c02a883b09d6))))) (q (q (q (q (w 0x24c1e582ed08ce 0xa2c12385af0872 0x175433e844f039a 0x2bcc2f14055801e) (w 0x25040ad82d98dbe 0xb9c189855d08fe 0x113c2d78305111e 0xc4e00781cd0872)) (q (w 0x309a0ccc1990c95 0x12fc290831d0156 0x3c25281bb0382 0x2a423583268797) (w 0x309c1bc4035806a 0xc9e00785d50cfa 0xf9201ac3b90069 0x368c0dc80dd08d6))) (q (q (w 0xe1c5ea836881bb 0xc9c01a8a0b01ba 0xb0c16b859d0796 0x182c194804f078e) (w 0x29e427684ef000e 0x66424384e715a6 0xf8431785af0626 0x113c14582470dda)) (q (w 0x37c00785d50cfa 0x10e40e6818500aa 0x129431984a0809f 0x1b20ccc00f0a3e) (w 0xc9e05580af02e2 0xde60138a190ecd 0x7042908327184d 0xde425084a50376)))) (q (q (q (w 0x13ac2778199070e 0x3c14585af067e 0xf8431784130396 0x29e42438481032e) (w 0x282a1bcc44f0006 0x13c1bc82e505d2 0x61412386ed00aa 0x19f422781cd0516)) (q (w 0x13e06f800f0baa 0x1560028bcb1319 0xd42508c270769 0x5521bcc44f096e) (w 0x6ca1dacad502be 0x11b42928199045a 0x282c1da80dd070e 0x13bc27f859d06f2))) (q (q (w 0x144305864f090e 0x263408981290096 0xf8431785d1078e 0x17142fc85d50cfa) (w 0xb5c02a8313001e 0x1bb42d7804f0bee 0xa2c21c8185048e 0x12e06f844f039a)) (q (w 0xf94234846b0371 0xcfc03684eb0b3a 0x10e422785af05d2 0xd2036c1cd05ae) (w 0x25945058bd3096e 0x2f406483b500da 0x17442d784390226 0xa2c12386ed07c2))))))) (q (q (q (q (q (q (w 0x121c0e682d701be 0xd6227800714f2 0x120401a8a19058d 0x12c0038a79012e) (w 0x17dc16b80550626 0x104c0e585af009e 0x10e40c282470dda 0x37c22781cd0516)) (q (w 0xe1c19340358e32 0x2c240cc801d0376 0x113c3b488f51876 0x18bc2ea867d0516) (w 0xe32025c00f0eee 0x269460b836d031e 0x12fc57986770e2a 0xa2c69a81870096))) (q (q (w 0x18c43bb863b0c5e 0x113c00785c50bf2 0x157417383c90e32 0x169c27784ff09ba) (w 0x1bb40f185af0b52 0xa2c21c8185048e 0x37c01a81c3039a 0x22543784035889e)) (q (w 0x5640aa80f702ba 0xd416b8af31006 0x3c3bb86ed0ba2 0xa2c0c282470afe) (w 0x294a01ac44f039a 0x16bc21c803505a2 0x20442d34035839a 0x1e7c496404b8b5e)))) (q (q (q (w 0x3c2b18716809f 0x2cac0d8827080db 0x3760ad847f070e 0x374027c803009d) (w 0x3c3bb862f0516 0x113c20987e30e2e 0x1f8c007804e81bb 0x10e406e404f8826)) (q (w 0x3760e6857f05a2 0x1541638051012d 0x2c444a81c3046e 0x13bc1af806d0152) (w 0x3742348971115e 0x56c0ae815f0062 0x6142d7857f009e 0x73402582d705a2))) (q (q (w 0x37c14580350872 0x6dc058404f889e 0x3c53e40558062 0x3dc149875c80db) (w 0x106c02a806d012f 0x144417282e906be 0xfc4234846b12e2 0xb5c16881850b5e)) (q (w 0xd421c81cd0096 0x246a02ac0df0516 0x2dc43e1855d05ca 0x54c6c98cac81bb) (w 0x37423f8175012e 0x174421c85af02be 0x113c145800f0eee 0x1bb411b82dc812f))))) (q (q (q (q (w 0x1ddc2e88593100a 0x35c410340dd801e 0xa2c0ad8173031f 0x66600787770ba2) (w 0x1ddc2e88853031d 0x4420c7c2d7001e 0x63e072818f0062 0x44406182931315)) (q (w 0x214c06e40318062 0x246c1f1818f0062 0x66423f8b3d0766 0x13c1598055012e) (w 0x12c16882d7030a 0x37c01a828b039a 0x3182018c5af0872 0x15b411480f700de))) (q (q (w 0x61411c82930362 0xb0425c811304ee 0x10e42d381cd089e 0x3c20987e30b5e) (w 0x3c3e940358062 0xd412587d28097 0x16bc21c85a70a8a 0x56c4124035801e)) (q (w 0x1bb403f8155086e 0x21140c988cf0226 0x22e44e182c3030a 0x10e42d38489039a) (w 0x3c3bb85d10b5e 0x1b52027c0df0062 0x15639f8bbf128a 0x16a4277885f009d)))) (q (q (q (w 0xd42d7843900aa 0x37c00787770c76 0x1c9c68186ce809f 0x1ddc31d8035009e) (w 0xd606f844f001e 0xd422788031041 0x6dc62540358afe 0x1dac4208185090e)) (q (w 0x113c0188a21006a 0xc606f85af0872 0xcbc2d6884909a1 0x1b6a01ac00f0e2e) (w 0x104a027ca8f0c3e 0x25e19780559b62 0x10e40e683db0061 0x27bc1ef86e08187))) (q (q (w 0x10e416a85a91376 0x3760e680310b5e 0x44c06e84470185 0x16a45ee820103f6) (w 0x1fac1ef82d50516 0x73401885a31376 0x16c4018c5af0872 0x2a412240c38af2)) (q (w 0x3c2c140dd83fe 0x10b45cc40df885a 0x13420c7c7610ec6 0x6120ccc3430692) (w 0x1c1a0d9c273040a 0x1be20dcc7090906 0xfec3b141cd9666 0x91e26c810a840f)))))) (q (q (q (q (q (w 0x12aa138c00f0b89 0x2f541df42d58cd2 0x822189c00f011e 0x4ec48b84db09c6) (w 0xdf423b84a3027a 0x4440158093089e 0x1440d80fb0342 0x4fc0898c60827b)) (q (w 0x9cc1db80d701ca 0xc5c09e818500d6 0x131c5b682e5064a 0xc122800f0982) (w 0x1a6c23f413d837e 0x8c43884327801e 0x3c09e83270876 0x1c6435c80710416))) (q (q (w 0x105c09ec4a5184e 0x8c6570815f02b6 0xc9e35c84931b5d 0x33da012c02d0049) (w 0x8a465c8603051e 0x1c4c376819b192e 0x224007844f0caa 0x1b340b281208687)) (q (w 0x486389800f01f6 0x5b46698bdf0581 0x10942a481970e02 0xac089811f1006) (w 0x11840168423083a 0x1ddc38e86cd0c8e 0xca400788a119c6 0xeb404481210e26)))) (q (q (q (w 0x1a341c28383070e 0x48600483430112 0x1b3436f80d91b4d 0x108c1f880ed022e) (w 0x18ec32383e907de 0x3c47283290eee 0x1b343118a3086f3 0xe1c1d687130f9a)) (q (w 0x3c3aa82eb06f2 0xbfc00e80270112 0x92c35642ff85da 0x72c1c6c28d06f3) (w 0xa401382ff11a6 0xd0c00781210602 0x151429e41218012 0xd0e2528a1085ff))) (q (q (w 0x19521dac32912e5 0xa3c30143bf889e 0x254436682930797 0x1ae400785c50ee6) (w 0x66c64b808f0452 0xf6e380811f0012 0xe1401480271341 0x1ddc32384230652)) (q (w 0x1c0408f83bf001e 0x241ed88830dda 0x1bb41df897a87b7 0x36a21dfc12107b6) (w 0xf6c00483bf011e 0x3c40ac43bf8242 0x1c44ac85fb0172 0x120c35689c704d2))))) (q (q (q (q (w 0x191c0e58a1b0e2a 0x12241f088d30ba2 0x2c007827d0dda 0xf6c15186b90012) (w 0xf7e1df87170242 0x10942c28abf0e39 0x134c05c84ef113a 0x16b419a88490bf6)) (q (w 0x14ec50d871518e6 0x2c007827d0912 0x9a42a287170546 0x2e60cd8c970386) (w 0x2e42448a1b0da1 0x272438a40b9801e 0x1c5c00784891436 0xf6c1df83df0172))) (q (q (w 0x1cea05cc0090242 0x48626a8c7309e2 0x19121dfc3d10221 0x151c2b243db9a3e) (w 0xc9e193815e87bf 0x106e14681bf17bd 0x16ca091c1230d79 0x1405c44398856)) (q (w 0x28c09f40b98006 0xd3c47240a5814a 0x14590434f86aa 0x1b64688889686ab) (w 0x4441ec8136888f 0x7f405483a901b2 0xa3c61989ed00ca 0x2b84044802d114a)))) (q (q (q (w 0xefa09bc0fb02b6 0x4dc0b243bf87ae 0xc0468d3c826f 0xf6656a87b487af) (w 0x118600785ad0c5a 0x66c0e982350449 0x76c3278cea88cf 0xb62235c4fd0af6)) (q (w 0x258436f42d9801e 0x5742c888a488ef 0x283c02e44ab82be 0x21445e833b00c6) (w 0x18e018850a80bb 0x30ba042c18110d1 0x127219dcab5033e 0x70426344b79a5a))) (q (q (w 0x3ec1aa41c1864a 0x12e651984e6864b 0x12fe23d8c4908f1 0x228c32e854b107d) (w 0x1306198832f0b8e 0x1bc10f845d06d9 0x134e3138ad888bb 0x77c25c8bf717cd)) (q (w 0xfec2db44b98af6 0x109c1c5861a89b7 0xe2420387610ec6 0x11ea1c4c7770f46) (w 0x46c211435b86b6 0x14fa1c5c7770c8e 0x65625881950472 0x2c32258c21b1031)))))))) (q (q (q (q (q (w 0x270a271c5af03be 0x162c23e44ff8af6 0x3564083450b889e 0x5fc0da8b44820f) (w 0x116e078845a836b 0x14462de838f1965 0x16bc113837b09d9 0x14ee13687c88a43)) (q (w 0x14fe1c2805b1029 0x30f2203c45f080d 0x67401e445f895a 0x2e5c1c1454b8336) (w 0x41c62f45578452 0x155e2ab8536820f 0x22b425683750935 0x15760cf8bec8937))) (q (q (w 0x13a22b2c1fd1039 0x12541d883ab18f2 0x35b2274c5330a6a 0x67411285cb046a) (w 0x8942b282be8ae3 0x12943b74565833a 0x8c1c984a106d6 0x8cc3eb83290d72)) (q (w 0x6dc5ef81fd18ce 0x8b43ba806f001e 0x9744178711044a 0x15ec2b88719033a) (w 0x77c2bd856503be 0x1460288d408ae3 0x160e3e4828f01f9 0x2b6422ec4a508b9)))) (q (q (q (w 0x61411a87190726 0x17842e7862d0b06 0x1c4435c811f02b2 0x3c004808d0106) (w 0x2c3c07285710e02 0x674112822d00de 0x32322c1c7c90ff2 0x11dc4fd81fd03fe)) (q (w 0x177414887e3030a 0x47c3b681590e36 0x4a23bc5770e3a 0x8cc19486b902c6) (w 0x1bf2009c06f18ce 0x100c2c5c3eb023e 0x4c0c282910e36 0x3e405d86cd08ee))) (q (q (w 0x2c3c03780510b06 0x1c040ce87f9044a 0x4e3e480e50ae2 0x162c20189d30e35) (w 0x75c07285710e02 0x78400480f90d9a 0x14603787c90026 0x1dcc21287c70ea5)) (q (w 0xfac08f863d1266 0x9cc38d86cd0806 0x8a40db81850522 0x30407c80bb00a2) (w 0x4c0eb81e10012 0x3942b88701033a 0x58c0ab40138f92 0x274c18d871a80a3))))) (q (q (q (q (w 0x2c5425086cd094a 0xc013801f01f6 0x67400787c90026 0x3c41340138ae2) (w 0x9c25084a50177 0x15c40ce89a10012 0x23cc2408a1e83c3 0x4c12582590542)) (q (w 0x782150c0ed020a 0x67415089a101fa 0x4162b081050ae2 0x19f4316845d0a4d) (w 0x8b41c985d50b5a 0x1bc076858a83c3 0x96414a8185162a 0x4c380819d000e))) (q (q (w 0xa86082871b0ae2 0x1c6c150829104c5 0x4162b88013020a 0x1c443f080ed08ed) (w 0x8cc38c86b903c2 0x2c54112806f1882 0x1c06380bf03ae 0xa4414a8263030a)) (q (w 0xff420187130e36 0x1c040ce800f020a 0x11a063c5710026 0x8cc24086b903c2) (w 0xa5c38c84b70ff2 0x9646208603030a 0x1c04264819d001e 0x15c40db80130496)))) (q (q (q (w 0xa3c13140478dda 0x31c3668013008e 0xc22023c6ed0ae2 0x11c112826d0526) (w 0x4c0ce80c70d9a 0xdd429a40138dda 0x11e0ce84b71b6a 0x16b431689e706d9)) (q (w 0x3c25b80470e22 0x1bc6da82ed033a 0x11e37680130912 0x1c5c388832f06dd) (w 0x1bb46da82ed0026 0x1ae40768050818f 0x1dcc31680c70116 0xa5c36685c50b5a))) (q (q (w 0x1224037800f008e 0x8745cd86ed0026 0x11e3768013033a 0x2b8408f83fb0f79) (w 0x1461c0844f0e26 0x2c22063c1631b25 0x2ed411d852f00a2 0x268407282910e36)) (q (w 0x180c001800700b6 0x23cc0238229106a 0xbb43ca819d0e02 0x1bb400984891b6a) (w 0x8f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,129),(9,129208119910446),(11,96768768417927),(18,65288156192370657376477319),(24,16980386015),(26,128650109009999),(27,9187564045425673248975),(28,114910240563337),(30,8486502173637977514081),(32,2596413366571885129873384928395282),(35,1040433780786290734),(36,71333560143779537324466315),(37,950322),(39,1288129559455334414),(40,4219253765791878788024510416642070),(42,606234),(46,8191291231262745960587),(48,53199119357152700186869899),(49,139103321661585),(52,1932103070188691482),(54,720918),(58,9335174030109896728654),(64,132503030800430),(66,131953543487632),(73,113261375783055),(74,12215058583),(75,7181295642),(78,8523413676186657964167),(82,63173310847859545213141137),(89,5132029055486026292725938774466764),(92,13893034119),(93,8121024600),(97,16980385979),(99,1288072925815160849),(101,116010692018355),(110,594274089530533616215502471304),(111,6510043165),(112,534854175943384603354314457224),(113,524940984886627431325157736595),(116,1841985993033531402),(119,554653358258849146555796480032),(121,1288059732145324039),(126,10201784459),(127,14020088512500718198876),(128,9224214310052397531275),(131,1139543212648005808),(133,123160269013145),(135,72544219934816898037104779),(144,896344759255329837453257818154),(145,67705454357188770292686880),(149,12483526811),(150,123709286916303),(153,2147663886),(154,66800826086393288456257672),(155,1008920128266493985),(156,9224435015574619824334),(158,39881566232123432602668558048858005551),(160,8117288054694178029595),(174,10470228001),(175,10470162465),(176,9150621010532305518689),(178,15033630753),(179,1585329197751664657),(180,837755301188075542),(187,9224457507731615899821),(188,1139547611097399374),(189,1044962122311278798),(190,222104838832168),(196,31131758528153741401669642),(199,62265435742893121473282080),(200,581901642305974649086738391215),(201,1085468127255675049),(202,8892371099300633370793),(204,1630361895557537869),(210,9187564044322335940742),(212,75264524664632913906360496),(213,2515296122368783587787465577086982),(215,623994626214580098034163835014),(217,15906349224),(218,8634125667475641458857),(220,1053968769124950074),(224,136355549880457),(226,8191286714466965872779),(227,224306882355276),(229,3416435),(230,1053968768856514614),(231,17531121683048928624328710),(232,3691397142),(236,9187482954240879911051),(242,76473450479738993033724076),(247,9335137998015349252265),(259,576527279267119136),(263,6494001589552519897103),(266,1666456668979191958),(273,792729753094307879),(280,616566683710168122915782254625),(290,131953275027600),(291,569520126145240954462455267481),(311,1126002723327918234),(312,432),(316,1523739),(317,16443482301),(321,76171182126842490523484202),(325,15101321294),(335,10201342041),(340,111838994239001605540634651),(341,11585037196439035723823),(342,483383),(343,576519583088377935),(344,576474497675304974),(357,1058470170803527819),(362,15053083657681976754216),(364,113260167028768),(366,96768432398351),(368,16711606295),(369,30830707804499984368852998),(381,22953009174),(383,24832286818),(393,1035924131160317974),(396,1630416321987272746),(399,435805674616520401644369838214),(400,9224286370395684503691),(401,977373488317800582),(402,837770147750158471),(403,1085491220153761825),(409,9335178537559492665549),(411,1058442131310518414),(413,9150666051479267565703),(417,1612416773058781282),(419,14027415695),(423,999920627204333703),(426,837770147750133895),(429,8892344075503913009312),(430,995390085313699978),(432,1414190210337841178),(444,203425356497075),(452,15053119678230913351705),(453,8590540819),(454,13651644583313992368278),(461,190217256558603),(463,13208413754460539248719),(465,579423041480217957366827696266),(468,116562259992721),(474,23221329979),(475,7969808679346279465096),(477,74962256293718161978941606),(479,7859263322892843270280),(481,594278926894230729243063615630),(485,824256050064851097),(490,138554908500148),(491,8486434621845811880075),(492,100953940049989205815328815),(493,579418808948415062281202778248),(494,28790276118),(495,13872514559911041753185),(496,428),(499,13208337187768711716887),(502,70374650331191),(515,29319734988387194905903110),(516,12987052816778052313120),(517,9187523502580377649304),(519,1004405533187612826),(521,416),(524,136903761952921),(525,8597025012095827361942),(538,623996741465608851477984886816),(539,8634112124784478904334),(540,68727597793377),(541,9187491980133442781341),(543,9187491980680044454033),(547,10552672619532743835680),(548,70377133662287),(549,1058442681200550027),(550,9298172445125053251740),(554,1630431723405295658),(556,1288072927291588630),(557,12766687287315035013139),(559,76171514199766513923522731),(560,8634112167669727363119),(561,8671005655820032925834),(563,8892172917275381571719),(565,596758131703205315115503427739),(568,1085497266461343889),(569,62870636662092568835793031),(585,1085491220153868441),(588,287),(589,75264524642109966758838415),(591,8892371099300566261929),(597,13892812833),(599,2147696662),(600,623994626214584597785366323367),(601,1135035759427666013),(602,70125667467947568205463687),(603,1117024664487215270),(604,9298240006267967332527),(605,1121528812326477993),(607,8302034753246746378393),(608,316950432752411924179714195462),(609,753690),(613,15385161086953331712092),(617,101252260268172000826359825),(619,563016481458970684),(620,8486322025807343861928),(621,12987070844371908952093),(624,130305752514731),(625,1058468520529404079),(626,9224430507025579278504),(628,4888645093211510583189242364878991),(635,8301967174510170022033),(637,9335065933273814474897),(639,8670816494189987397802),(641,9224430495480707129514),(644,96768433111086),(645,8302030243050049241230),(648,100949475338874791158538254),(650,623997346519053198424234623148),(652,413),(653,1040445325121503367),(654,1932103069383385102),(656,71032730835097308901007530),(657,93469629595694),(668,238053864243226),(669,1040432131384664214),(671,8634076139426088837262),(672,50579682574358),(676,10469777501),(677,8191178623677325320289),(679,13726043990879808274516),(681,1139540460647653546),(682,1085495065290580110),(683,596754201993319784273983955086),(686,8671010148973494280327),(689,576520133112619050),(690,75566386963950124811018410),(694,12766200854581726330906),(704,23287259191),(708,13208904651218371756102),(710,1711436585662947388),(711,9298240005716869087291),(712,123708950913169),(714,130307833176253),(717,170427993702438),(719,623997346519053198422959276171),(722,132503030833198),(726,3473536),(729,68727597793372),(730,576493191587774490),(732,66528037625944),(733,753738),(735,213856219643910),(736,8486502186836680622214),(737,23221329946),(738,3539072),(739,222652312666118),(740,224851335921670),(741,1085494515534741673),(742,3449143),(744,3514655),(745,3547451),(746,3383424),(747,1117024664419303521),(748,9335174030111171772494),(749,3383583),(753,70370891898894),(754,9224430507025914781835),(756,9224214310602019102867),(757,3187015),(758,1139543212648169641),(759,792729753094414482),(760,75566534731567944361689226),(761,75564800543952637487366282),(762,1058448728514699406),(764,3547439),(765,17531416866987303042629638),(766,168780672630856),(768,579425459885164924444906749999),(769,98967926169768),(770,3547447),(771,3416379),(772,1058448728514699409),(773,1126029114626760843),(775,136355079839911),(776,2990435),(777,3099395317538511470598),(778,56826413324833400894414988),(779,200666509836360),(780,130307833077937),(782,67103057766501668680491147),(783,157233854021646),(784,30830486416546749686562822),(785,100615582392409),(786,8855364996965891448886),(788,38486598221838),(789,128658296438834),(791,3514703),(792,11142914397690499817514),(794,623994324019996187068489908396),(795,4722803382616940871702),(796,1053968771675086944),(797,3514711),(799,1080966172666945587),(800,9261351021170822717648),(801,708172733762983312043567947798),(803,3514715),(804,1085496717980688557),(806,13614260138479987195921),(809,100616858042521),(810,15034212399),(811,1062978719843836079),(812,576493741612089370),(813,1121499123834839212),(816,136901479989416),(817,113260167888943),(818,3481959),(819,563003283694944278),(821,3416427),(822,13577938674006771957840),(823,1278104),(824,12322933991431280402446),(825,68009751991577410062631048),(826,1126002722723913882),(827,127558516072519),(828,33853944816845430664527933),(829,68725987016736),(831,68725986951200),(832,1121520016166199441),(833,69823804938909941658673325),(834,203418040737842),(835,3449203),(836,9261193369337891561550),(837,1035949973978701963),(839,205060126621702),(840,15238010518364467462232),(842,8670987631525918793884),(843,3449191),(844,70374046384198),(847,576490992228941846),(848,68727597400093),(849,1139543211977072800),(850,3383631),(851,113261374865430),(852,3440768),(853,123709085573136),(855,623996742093032377856596467912),(856,85772108693537),(857,13651671607113933520946),(861,7181402191),(865,842269349196734606),(873,1139513522277163178),(875,136354475475033),(885,932341891634348167),(902,1117015865373171770),(914,1080977166776803345),(921,9187559539076595622088),(923,126456051843095),(932,1058470170803527855),(933,1085495068377948360),(934,8744756606617729450126),(935,12987016787981905428497),(936,113648177709826071799431264),(939,3449209),(940,123157785346075),(941,9261387053816064991401),(943,576514084792041504),(944,576514084792107040),(945,576514084523606048),(946,576519583088295974),(947,100617260703894),(948,9150666051479267770566),(952,576522881690370096),(953,3547423),(954,1058448728514674830),(955,3506304),(956,70372704051238),(957,1058448728581857422),(958,157234122645536),(959,126458401448087),(960,11142315338119512449038),(961,8302034746099316695182),(962,68727597858920),(963,128658296061990),(964,109962371203209),(965,1058442681065791503),(966,1288082823433101326),(967,1085462629361762350),(968,88521223381088),(969,1139543212648366288),(970,1044962122311065775),(971,8338468814851498491950),(972,9335178533710799323338),(973,66528037625881),(974,1085491219751624864),(976,1139513522008596634),(978,2744448),(979,71032730835096759883374730),(980,76473450479738993235148974),(981,126455515504777),(982,3099408830539973672970),(983,53199119357154349924098187),(984,1139534414675706009),(985,139103322218696),(987,2810167),(988,3449175),(991,1121530462130831532),(992,19260694566),(994,623994324019996187068288327850),(995,8117414153834745462817),(996,1040432131183337622),(997,1117015865104736310),(999,66497856892333821558685842),(1000,213310893555784),(1002,623988277582909994478114914452),(1004,16980361403),(1005,8228094636420689526930),(1008,16779059407),(1009,3416411),(1010,1040455770481967273),(1011,1121530462130905259),(1012,842268247806033966),(1014,113262180548635),(1015,71032878224385271357874344),(1016,71032878224387470448255144),(1017,113262181089312),(1018,1058470172212961421),(1019,157234122457113),(1020,1040432130981970062),(1021,102264984453263),(1022,13208413754460270542886),(1023,8633913992245639692430),(1024,932347939015483531),(1026,70370891841550),(1027,9335174032310597722319),(1028,68727597629510),(1029,8892371093803075444872),(1030,1126029113016426669),(1031,113259563843727),(1033,8523395675534191108231),(1034,8634076139426088599690),(1035,6494024117452704669832),(1036,9298244509318241452204),(1038,1126002722925281450),(1039,8265132240304329556001),(1040,15705161754),(1041,70730646949642641522131115),(1044,137451504312474),(1045,1139548160517308584),(1046,132506252378321),(1047,932341341542989970),(1048,11142315338119445266446),(1049,1040455771018895529),(1050,8633913992245169733770),(1051,170428262178838),(1052,8892344075503845859467),(1053,1126029114626662539),(1054,1139543212648317098),(1057,203416228290615),(1059,614091105900292574227858055366),(1060,3481963),(1061,1139548160517701813),(1062,103915594293390),(1063,96218677321870),(1064,131955220553809),(1066,1085497268072218825),(1069,1085491220020134095),(1070,7674696810111240904840),(1072,13577366650333239574576),(1073,85770296074299),(1074,9187491972433707212945),(1077,9150670557827942711496),(1078,136904298930380),(1079,16644415640),(1080,102261762416683),(1081,1126029660623855691),(1082,1135044010866049236),(1084,16912425077),(1085,15705358435),(1086,9187577558973267247304),(1087,1085491219147604166),(1089,837770145803919495),(1090,8486326530506415587462),(1091,614088989948030818806362538136),(1092,623994626140594960057253593254),(1093,13577920662914648899632),(1097,136905573990569),(1098,12282331289),(1099,157232310468633),(1103,70375925579855),(1105,3099408829990284967942),(1106,15033663521),(1108,1135037413930541228),(1109,13356005721448725102666),(1110,1121528813870252208),(1112,132502963167313),(1114,9298244509318241820880),(1115,8523206506205483950226),(1116,1126034609567867050),(1117,515043509127709532471063355532),(1118,999913480378343563),(1119,4722803382616940871706),(1120,576504186167099418),(1122,109960827576454),(1123,70729798237268071574225031),(1124,9335178530411660304589),(1125,30239925469210),(1127,1085494518957400233),(1128,1040455772629491847),(1131,9187577559523492823249),(1132,9224439519174247137453),(1134,73752592536779443454320793),(1138,999913480378728583),(1139,8486502187386772472008),(1140,157233854021658),(1142,1040455771018903687),(1143,15503999145),(1144,136904701657257),(1145,127008761110697),(1146,1044962122311254216),(1147,9224218816401206624403),(1148,1121530463808970968),(1151,190221686227003),(1152,9224435015574619799756),(1153,74961702850853658038632600),(1155,851278747542053002),(1160,157233854021661),(1163,8634076139976448901318),(1164,9298244509318241714380),(1166,27447713802),(1167,1842129479904903178),(1169,8892344075504718160017),(1170,1013431975707648145),(1177,66526627708953),(1184,9335178535359059812509),(1187,3099408829990217859078),(1188,378345804442165266),(1195,9187564043226314293448),(1196,23220543499),(1198,190223900696605),(1199,1612347497450889295),(1200,23220690973),(1201,1121528814205984944),(1204,544757697290793403921059741836),(1207,139103053611165),(1210,1085494518957547718),(1211,1842015679511912458),(1213,15772401851),(1215,132506990485703),(1216,132506990485680),(1217,1504253408134668358),(1218,1630361895557636173),(1219,1504313881341321230),(1220,127008761258150),(1222,9224214310052061986962),(1223,9335137990867584409801),(1224,1058449279075721355),(1225,8892344075504718610592),(1226,190222692900923),(1227,1085481871217631337),(1229,127008760193063),(1230,1080994218401956011),(1232,837770147146154130),(1233,8523233532199885226119),(1234,22951804947),(1235,132505379938449),(1236,1121523315976560841),(1238,1135044010866090200),(1239,9298280541963484373208),(1240,1135044011470029001),(1242,9298280536464919527625),(1244,136901278662809),(1246,9335178535359059812533),(1249,9224218816401273946282),(1250,138555176919241),(1251,8590884962),(1253,842273746773524627),(1255,16980467934),(1257,16711606444),(1258,136905372827817),(1262,76171514195260714266558664),(1265,70375657111631),(1270,53199119357155448965939336),(1272,1558433493733277729),(1273,8486502192334641946826),(1274,75566534713553545852207242),(1276,1752090477739524102),(1277,23220420667),(1279,932325396946477190),(1283,12619041175976855322696),(1284,1288072928097067030),(1287,999913480378474635),(1289,9298244509318241714379),(1290,1139543212648243404),(1292,24831746146),(1294,8228094636420958159018),(1298,100067437764751),(1300,75564763632452841478873227),(1309,76473782584192613549408465),(1316,576493741612023834),(1318,1121528813870399686),(1322,75564800543959785588080774),(1323,1058448728716075162),(1325,123709890822301),(1326,8302034751047790559389),(1327,13429788193594314203180),(1328,1040428282691068039),(1329,1085463728873414798),(1331,1058449279075868826),(1332,1085463729074946190),(1333,8486322025257252274310),(1334,32039412254177976394047494),(1336,9187564045425740357849),(1337,1085463728604979342),(1340,8670987650768647307402),(1341,8302034753246746378385),(1343,8117409665079062012051),(1344,8117414157133615882380),(1348,1126003273486385299),(1351,157232310493198),(1352,96218677100583),(1353,128658364219558),(1354,38484651982862),(1356,134702389682331),(1357,9150670557827942441133),(1358,4868293340527363209823885051658376),(1359,75564800543955386132258950),(1360,23575750664013640577925126),(1362,8523413684433464967302),(1364,8892339564757392293904),(1366,203417436250167),(1368,576487143736950822),(1370,127008760782983),(1372,76171219020329538498928782),(1373,1121528813870399654),(1374,1013431426220679325),(1379,128657693171850),(1380,128108541304966),(1381,12323479009999991726094),(1382,126458401448070),(1383,139103993340111),(1384,1121528814205796553),(1385,1126029114627170474),(1386,113259361722383),(1387,1504258905759932430),(1389,576504186167099414),(1390,22951952439),(1391,544750442702745451429784289418),(1392,15033565217),(1396,571996610059631317857938620590),(1397,8265078190510791786529),(1398,12322934001327489499150),(1401,13824811023),(1402,56826413423925238221193362),(1403,842269349062525062),(1404,9224218816400871252138),(1405,9224218816400871252141),(1406,16912425048),(1408,842272098110234792),(1409,4381495701185263034733794614706310),(1411,16644464807),(1412,1040455772562309254),(1414,137451504312490),(1415,11745444009),(1416,123155772473377),(1419,9335169526511208620205),(1421,1139539913509036205),(1422,9224214306203972616334),(1429,1504261104783187982),(1430,1135007168165814326),(1431,8670987641421523443850),(1434,435806883542358030672054009992),(1435,1040455770549117063),(1437,1130531065322496166),(1438,123709286916241),(1439,96768768532615),(1440,9224457533572756398253),(1441,130303873360038),(1444,13577348635934797389872),(1454,13355929156955920621615),(1455,1121523315976298665),(1458,1013423729169260689),(1459,621516630368206037593225756806),(1461,1116994972370542650),(1462,1117024664621293736),(1463,70428415436174596618125454),(1464,1080981022584717456),(1465,1135035757279961163),(1466,1053965468308422745),(1467,96768768655499),(1469,16643792985),(1473,1085491219280551951),(1475,8634076139426289926282),(1476,9298280541963685331113),(1477,12215058455),(1478,1121528814205788361),(1481,23690149958),(1482,1612347497450889254),(1483,128106460790951),(1486,1612345848116142118),(1489,114912791191690),(1490,8523323599795929792657),(1491,1135033563760001095),(1493,13356577678601401155626),(1496,67103057766501116172501018),(1498,9150666051479267508390),(1499,9298276032309361516649),(1500,1612380483001057383),(1501,138554170392762),(1502,9298167905233958125594),(1504,9150639029324163661929),(1506,9187564043226314383566),(1508,1630361895557521450),(1509,10470252679),(1510,1058442681200779430),(1514,15436726343),(1515,9224435011171875250322),(1516,9335178533709792256157),(1517,8892330559207405863110),(1519,842273747646120104),(1525,1085494517682217105),(1529,188024608727062),(1531,76171551088751611135533226),(1532,1139513522210095258),(1533,576504187979350030),(1534,70372703862798),(1536,75264524642109965081100456),(1537,203416832630834),(1539,544755279439118145865691332752),(1542,12483526683),(1543,102264782405655),(1545,1085495067438088337),(1546,563012083009773610),(1547,1504245711217672239),(1548,1504258905692782639),(1549,20804198438),(1550,138554573168781),(1554,222654258888719),(1555,131951059410991),(1556,131953275027628),(1557,16711516313),(1558,113261912113175),(1560,102814874558598),(1561,100617394946201),(1562,1022413884181815462),(1563,1914089222441812010),(1564,12987070839973862440977),(1565,1040455772562309263),(1568,132503232192687),(1569,238048227287078),(1575,9187564039927511089312),(1576,1139543212648267893),(1577,1013431976714248337),(1578,576493741612130330),(1579,1693419988130340967),(1580,70372703862806),(1584,70370489188366),(1585,1085495068646301872),(1587,1126029113016328365),(1588,72845455256526777952116878),(1589,139105000063157),(1591,10552672619530864033806),(1592,576519582752784426),(1593,576519583088328746),(1594,10552465453942837608470),(1595,190230343270459),(1599,138544975380512),(1600,78623671582742),(1601,1288072927828508689),(1602,157242376847374),(1603,103916399558813),(1604,68727597703200),(1605,1008928923822727311),(1608,96768164479022),(1609,3288653839),(1610,936862535503691847),(1611,932341341542989959),(1612,9224214305103185821742),(1614,1121528813870096557),(1615,1058458625931436205),(1616,16711360566),(1618,576504185160384529),(1620,29058588710),(1621,8590688315),(1623,1288072927291637782),(1624,12987084355170791555104),(1626,1121523314097250473),(1627,1288072927291637785),(1628,824254950418817166),(1629,28253552662),(1631,4722848400468722704410),(1633,4722848401019082498074),(1635,32039965665507386935296006),(1636,139100906021032),(1637,1135030259722166361),(1640,576514083785015322),(1643,12483518599),(1644,72845418363038630533013646),(1645,9297978721614015414304),(1646,102266795638811),(1647,70377133580347),(1648,1085494517749383337),(1650,1085481323140030609),(1651,1135030259520807008),(1652,8892389092256384262289),(1654,71031291808897980798419078),(1655,616566985868164852638689968280),(1656,9298244509318241558704),(1657,1135035756072149085),(1662,70377133776994),(1665,22952222745),(1666,1134990677303369817),(1667,1135043459364593742),(1669,465519862336850895076083253388),(1670,48382471307286),(1671,75566534731581140917411979),(1672,138550948364315),(1675,9298244509318174343337),(1676,837753100084912186),(1677,10200997911),(1678,130304208887976),(1679,1053939631262097546),(1681,8597218666330316988586),(1683,1504264404861575185),(1684,842273747645841542),(1691,932356183070220359),(1693,75564800543959784178663558),(1698,76471457997153916479946886),(1706,13356005721448725102671),(1712,1558384023360995406),(1714,8633859946850014077069),(1715,100954161428872561093558286),(1719,1004405532784935080),(1723,96768432914478),(1724,1053955569616740423),(1725,396355251793436686),(1727,16711606296),(1730,9663946777),(1733,12766281932570769981511),(1735,569514684466392652439331405958),(1736,188023401209878),(1737,1288072926284922897),(1738,66496823744058005491163275),(1739,1504246261309030447),(1741,1121528813870252205),(1743,157240564826126),(1744,623994324093756131316914692244),(1754,1040455772025577647),(1755,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106c54f8833167d 0xae415982b717be 0x1e540ce804703a6 0x11e37680130912) (w 0x2fe420188090e39 0xa3c060871b0d9a 0x77458080090522 0x2407c886e820b)) (q (w 0x1dcc063416383d6 0x14436687110b8a 0x14bc029828f0d72 0x2ddc02d86030476) (w 0x3c38d84b702c6 0x41438080e50f2a 0x11c3e4802711e6 0x4c2448db505da))) (q (q (w 0x3612028c6ed033a 0x2c24063c8050116 0x1b34301822900de 0x67400782970522) (w 0x36d43e4802701ca 0x4c244804711e6 0x2c22023c0510dda 0x122404e87f9011a)) (q (w 0x1bb40ce80470026 0x1b342018d7a80a3 0x1ae4028800901f2 0xbb438d8bb50476) (w 0x1f940ce82251b6a 0x1bc0098489013a 0x14637680470ff2 0x3e458480c70d99)))) (q (q (q (w 0x394037819d001e 0x1ae42698670818f 0x2404680830e22 0x1442b08797018e) (w 0x1294245800f04fa 0x2746da82ed0f2a 0x1fe403780130912 0x6740238225045a)) (q (w 0x3b415840518dda 0x12dc35c82970d9a 0x9b40c28c410466 0x1f9403780510f92) (w 0x122402387f9044a 0x4c376819d001e 0x11e21985b28027 0x11e2028c1b50a6d))) (q (q (w 0x120c6aa409d8882 0x11e2788046818f 0x4163bb863b1b21 0x58e21384290fa1) (w 0x6d635a80730de5 0xe02059c0310165 0xe9c42341e18756 0x6a212cc4c5062e)) (q (w 0x1264474426389fa 0xac60078c808543 0x134444f8585138d 0x3c19785ad1092) (w 0xc2610580128567 0x34c09f835d14fd 0x57c0c18125059e 0x135c38c431782b6))))) (q (q (q (q (w 0x2ca18dc71d0e2e 0x10cc26140b3887a 0x57c031871d022a 0x45636f88a502ba) (w 0x23021aec6c31129 0x75c3e24375801e 0x8cc11b8184874f 0x10a6645810a87fb)) (q (w 0x2b2a21ecc0d1041 0x19b4252817b00fe 0x1ddc38c867d0c5e 0x122401883870baa) (w 0x1176007844f0516 0x1bb411381d51855 0x117223bc3bd08ba 0xa641fe86ed077a))) (q (q (w 0x117404186ec896f 0x20e1de84b708ee 0x1bb44268afb0fe5 0x2b2c0378b83030a) (w 0xe1c2d7815f1ac2 0x1ddc31784130fc6 0x11de0078031089e 0x89c42681f90291)) (q (w 0x7c14b8102898b 0xe640780390222 0x1bb2262c4c50309 0x36401c84c507b2) (w 0x255c3bb862f08ee 0xb9c23283870912 0x113c5b8829b0532 0xf66007846d08d2)))) (q (q (q (w 0xa641ec82630309 0x98e2278b710536 0x16bc243813908c1 0x12821ecc387089e) (w 0xcfc00183050346 0xf644ab848918ce 0x113c2d786ed0482 0x6120d1c52f0a5a)) (q (w 0xf8c01c81a314d2 0x14bc30182970aea 0xa645b8829b04c6 0x11b422782e705d2) (w 0x306c378403988d2 0x3c0d1c6a90b9a 0x11a4018887484c7 0x61c3ff433f8072))) (q (q (w 0x98e50e82630ff6 0x1406080bd1605 0x13ac236846904c6 0xf041ab834d0b5e) (w 0x1fca05ec44f063a 0x2f40a282c302be 0x180c122824903fa 0x11b423285af0532)) (q (w 0xc741e083590376 0x113c01c882d067e 0x1f3c16c40bd852e 0x12241188c9f101a) (w 0x5c08684a30dda 0x11942d7801b003a 0xf041a6846d017a 0x271401c8875105a)))))) (q (q (q (q (q (w 0x614002844f0062 0x5e14c829b08d2 0x2cfc37682310d4d 0x1bb200dc44f01ca) (w 0x67c61a401d827a 0x6c070801d166e 0x2f40028185002e 0x20b414d829908da)) (q (w 0xe4018846910ea 0x6e0c381a2802f 0x8a200ec00f16ee 0x113c00e80910036) (w 0x1dc438c401b801e 0x6c3768c27003b 0x21d4252882d002e 0xe423483870062))) (q (q (w 0x5e0078297017a 0x5c4e2882d13b9 0x5e23480310072 0x2b2a00dc025034d) (w 0xe63f8822900de 0x1bc1a384e51595 0xda205ec3870b5e 0x13946d083291b16)) (q (w 0xe1c01885af0272 0xa2c1d9846d08ca 0x1bb2070c44f077a 0x2b2c03f84b70072) (w 0xe1c14d801b01c2 0xa64243828b08da 0xee44ee887d07c6 0x1ddc323862f08d2)))) (q (q (q (w 0x3c0188017077a 0x3c4e34039852e 0x5ec086c48101c3 0x113c2a2856f027b) (w 0x45438041a38072 0x8c637682d9022b 0x8c419b858f0e01 0x103c08887d5013e)) (q (w 0x32c06480c5030a 0x113c0d183e5078e 0xef423684650062 0xa64234829b002e) (w 0x2cdc004409f852e 0x20c25b845d0dda 0xbac04f80d10912 0xee41d983bd0072))) (q (q (w 0x8042254083802e 0x139409c8ba315d2 0x6141d983b90b5e 0x8145eb40c5889e) (w 0x2e9411887db081e 0x20c0c280c5092a 0xf8c068857504c2 0xa64175809f01b2)) (q (w 0xee422785af052e 0xe414d80170766 0x21cc1b5401788d2 0x16bc336867d0d4a) (w 0x51201cc28b0062 0x319c0ff8ba300b2 0x11b4232844f0b5e 0x1ddc56a851c80b3))))) (q (q (q (q (w 0x4e434187170dda 0xa2c1c3844f0b5e 0x25a41184083801e 0x1224281880d03ae) (w 0xd341ac81850106 0x21f414e83c106ae 0x21d42af81bf105a 0x11b4232844f0b5e)) (q (w 0xc44e2801708d2 0x51406a812e8107 0x213426281d503f2 0x2b2c5c186ed16de) (w 0x11b42328387017a 0x18bc388852f02fe 0x121c0d4877708ee 0x15d447c88d70a5e))) (q (q (w 0x113c0418b7108d2 0x1bb204fc00f02fe 0x2f456585551706 0x113c3bb862f0e22) (w 0x3c243817f070e 0x31427e8138818b 0x4f422785af090e 0x2dc404f85450ade)) (q (w 0x1a9a04fc44f0106 0x316227800916ee 0xc0c4fa83130055 0xc22785af090e) (w 0x32c08688ee8197 0x33406280031746 0x97c60386b10256 0xf541f180951716)))) (q (q (q (w 0x224c14a8b890a8a 0x6140d881b7037a 0xba45b8809f05be 0x11b4232844f0106) (w 0xc44e2801708d2 0x13746cf82c68107 0x3c3bb85d10b5e 0x2419082ca813f)) (q (w 0x27c67783030056 0x25422785af04c2 0x572015c9d51716 0x1ac0ab81590282) (w 0x1ddc2e8802b000e 0x2e2404986ed15aa 0x2e2c1748b711112 0x224c14a887507c6))) (q (q (w 0x6fc0d881b7037a 0x11a4232844f02fe 0xc44e2801708da 0x1222015c00f0106) (w 0x22140d2817b08d6 0x9742f4840f1396 0xec422785af000a 0x258c27e848880d7)) (q (w 0x1924230409392ae 0x25a2049c093090e 0xf041ac866f05a6 0x11b4232844f16e2) (w 0x27e01889c5002e 0x15d40ec83e315bd 0x7f429782c3057e 0x24c416860303fe))))))) (q (q (q (q (q (q (w 0x16bc376809f00d6 0x11b42328387089e 0x1ae01889c508d2 0x29a41128a290121) (w 0x113c2d78467046a 0x122461d409383a6 0xd3464f819d0ff2 0x24c5b883c113ba)) (q (w 0x2714234844f03a6 0xa740c2806b0062 0xae00b80830056 0x182035c00f15b5) (w 0x1c62030cba3068e 0x2f40bd84a50072 0x5fc14583870c5e 0xecc018850d089e))) (q (q (w 0xe603781f7077a 0x644d082d30cdd 0xc7c05380050f12 0x80c0fe83e10072) (w 0x12240bf829d08da 0x7e415f843c8073 0x1e2414480a713da 0x20e236844f0b5e)) (q (w 0x6414682b719ad 0x27b40a28209063e 0x5fc236846500ca 0xc428680830cde) (w 0x21f200cc3bd0766 0xadc1f1800911da 0x2a040a281490ff6 0x124104866f12d2)))) (q (q (q (w 0x11b423280190136 0x12240bf829d08d2 0xe41de83b30a1a 0x5c01889c50056) (w 0x1294007801c8033 0x25a40a483e30aea 0x11b42348465070e 0x8b4051866f002e)) (q (w 0xc44e280390032 0x6600b802b077a 0x7f402c86630dd9 0x7600b844f0466) (w 0x92c20981cb0a85 0x1ebc09781db057e 0x19bc0328a81028a 0x1394240880d08ca))) (q (q (w 0x11b400b801d00c2 0x5fc2d78019089e 0x18bc6cb40198056 0xc1453086ed0eee) (w 0x113c24384a105da 0x1fc648401d801e 0x1ddc3178acb00de 0x6dc00e851511e2)) (q (w 0x640c281bf0362 0xac1de83b30516 0xc422785af138a 0x1c6200cc00f070e) (w 0xc42ea867d0cda 0x11243a2401d801e 0x1dc2015c00f0e7a 0xb040b44039801e))))) (q (q (q (q (w 0xf1c06481430f8e 0x11942d78b3d07ca 0x9cc13a826d08da 0x9dc00b82911716) (w 0x12600784690032 0x1bb424a82b10451 0x1ac400e82d90c6a 0xf0443e83590292)) (q (w 0xe1c018844f010a 0x9d40c1846d08ca 0x5c1488b8b04e6 0x9dc2ba831d094a) (w 0x5e02484690032 0xf640028d8f0dd9 0x20b429783e5078e 0x12400b88f911ae))) (q (q (w 0x9dc13a82910aea 0x119422780190302 0x23a42b6401788d2 0x760ed84fe8033) (w 0xd5c18e85290781 0x12041b681390cee 0x16bc3bb89c70c5e 0x151c1458387089e)) (q (w 0xc438e80170e36 0x1cc2248717001e 0xa2c01886b90e3a 0x236431a4049801e) (w 0xdac21b83290272 0xe1c018844f0b5e 0x3c02483bd0516 0x1865e0873c80b3)))) (q (q (q (w 0x80427282dd130d 0x18d40c1817f03f6 0xc422785af0272 0x1241de828b070e) (w 0x6e408f88208107 0x2f403f86ed0d86 0x5fc5b6817b00b2 0x20c00b844f0306)) (q (w 0xef414587770c5e 0x1cd2049c00f0092 0x48204dc061173a 0xe204fc00f065e) (w 0x27c030809b1926 0x1a5c00b838700b2 0xac2d688490d52 0xa2c3bb862f0106))) (q (q (w 0x3c0188049077a 0x2cd41dd8d648137 0x8c0dd80a7102e 0x131c0e0860f060a) (w 0x70c04d817b0ed2 0xef400b846d089e 0x18bc04180490772 0xdb2011c00f0eee)) (q (w 0x131c17681bb05ba 0xe1c227817b0ed2 0xef414583b9002e 0x13345e0409f8092) (w 0xb7411685250072 0x8c04f80590136 0x18bc041802b0126 0xc42ea87770cfa)))))) (q (q (q (q (q (w 0xef41458017070e 0x33f2011c00f0092 0x1cfc3a0802b801e 0xe60188023002e) (w 0x5ec39c802b0e75 0x1bb416e823716da 0x2cac5e4807f0386 0x5c1c3844f055e)) (q (w 0x8c02483bd0516 0xe401885ad1092 0x3c3d2800f0106 0x47419884228047) (w 0x16608d845a8073 0x1c6a041c4810055 0x162438c4093802e 0x120401580928137))) (q (q (w 0x43c00440938046 0x67407c8293174a 0x1241de8215064a 0x365a04fc023089e) (w 0x1bfc04f86ed1292 0x1c3c68888430846 0xa2c59e83c90902 0x8c01883870092)) (q (w 0x28e4a4836a813f 0x306a053c07f1b2e 0x159425086ff030e 0x18240c881df16da) (w 0x150c36c824b013e 0x173424085af1a06 0x29c37687470d0e 0x174432380590126)))) (q (q (q (w 0x1ddc31786a90f72 0x2cf41e4844f002e 0x1241de828b0046 0x27e0078031070e) (w 0x2edc39d8ba70919 0x12040498745013e 0xef401186a90d2e 0xc422780170092)) (q (w 0x5e0118489001e 0x1a7a011c2351799 0x3c2da824f0422 0x24e00785688093) (w 0x159a04fc00f0ad5 0x3c28f40a7801e 0x3160078760817b 0xfb2064c00f117d))) (q (q (w 0x3c34c40cb801e 0x35600786a881a3 0x278a07cc00f0b59 0x3c3b1410d801e) (w 0x4860078764821f 0x1962095c00f0ebd 0x3c5fd412f801e 0x4f60078c728273)) (q (w 0x32aa0a0c00f1561 0x3c6684145801e 0x6460078a4882d3 0x32920d1c00f0c6d) (w 0x3c62a41a5801e 0x6c60078bfc8353 0x175a0dcc00f0995 0x3c62c41bb801e))))) (q (q (q (q (w 0x75600785b48383 0x3ba020c00f0081 0x3c22440ef801e 0x82600785e283f3) (w 0x158a10ac00f18e1 0x3c6584225801e 0x8de0078c608463 0x63a122c00f19bd)) (q (w 0x3c65f418f801e 0x9860078cc284bf 0xe22131c00f0ef1 0x3c260429d801e) (w 0xac6007838a855f 0x412103c00f040d 0x173406a400f801e 0xb2e18c8714820b))) (q (q (w 0x1a6219806907c1 0xa1a16cc547014d 0x10b437a4105820a 0x89437984c303c2) (w 0x1bbc36d86f90232 0x120c61b411989de 0x1c8439182dd81f2 0x70c277822485bf)) (q (w 0x13bc0e184df05be 0x51a16fc4df0e2e 0x137c38b430381a6 0x2aec10d845e860b) (w 0xc4e258849c8437 0x51a18cc2250e05 0x98c37940db81b6 0x61c0ce8319044a)))) (q (q (q (w 0xc1416f81c309de 0x2c2426f81fb03ce 0x137c00182df0912 0x12240d78b0884c7) (w 0x143c0ee800305be 0x7ec26f82630af2 0x2cec0c38140835f 0x1bb4055822d0a56)) (q (w 0x14c02681c302ea 0x11d4191899303ba 0x233c45485af06ae 0x143c16f8489035e) (w 0x15e428982e90006 0xa3c26f81fb04c6 0x12240d788cf1a3a 0x98c2bc850f05be))) (q (q (w 0x34720a0c1fb09be 0x12240d788cf051e 0x98c2bc850f05be 0x48a18cc1fb09be) (w 0x2ac40f86ed031e 0xec47a86d70a56 0x50418c8489119e 0xad4029804d00ae)) (q (w 0x347414883571152 0x144c17281af119e 0x7740fd85790a1e 0x122416f800304c6) (w 0x9d40a3403b89be 0x6bc4678d1d0076 0x15e415a88a90a1e 0x7ec02b804d04c6)))))))) (q (q (q (q (q (q (q (w 0xee16f84df0912 0x29c344854716e5 0x89439341238af2 0x1d5c42484d50246) (w 0x70c27780d501f2 0xc4c252821b060a 0x143c16f848903d2 0x137c01d81eb0af2)) (q (w 0x2a3c372403b83f6 0x120c10486e68247 0x1dcc3328123091a 0xc0c18b827101f2) (w 0xd7c45484bb1a3a 0x24045806f05da 0x129447282b50576 0x7a41c0821d1032))) (q (q (w 0x2f6c1d08a0f03d6 0x144c2d782e906a2 0x48e26f803b03f6 0x206409181bf04b1) (w 0x7a41a88381043a 0x16bc28983a1141e 0x48e0fd84df0076 0x55c07287c9009d)) (q (w 0x1f2423a86f4809f 0x18a407283f107f6 0x1ee42d783ef07d2 0xc0c18b804f0bbe) (w 0x86c68b871b1a3a 0xad415c84890246 0x22c10e80090576 0x7ac0f482ed00de)))) (q (q (q (w 0x283c5ed838111ca 0xba41d0835106be 0x137c2d788a90a26 0x8c2027c03b03f6) (w 0x1c4c21683fb1726 0xa043db83e88247 0x1b6c371824f07f6 0x48e38d81230dba)) (q (w 0x46431e8c4301dd 0x5e41f8841907d2 0x22dc06d8b110246 0x16641b181c3033a) (w 0x15c00385050b2e 0xe1c3a68839009a 0x14c1c282ed075e 0x18645bb818709c2))) (q (q (w 0x7ac01d85af141e 0x7ec027857903ce 0x2ddc0c3878709be 0x283c1c2861905da) (w 0x7ac0f384e100a6 0x137c2d7804f0af2 0x7aa026c03b03f6 0x143c1ab8579141e)) (q (w 0x7ec01d804d133a 0x12a01dc5af09be 0x934155804d84d6 0x2e52027c2710ba6) (w 0x18ec17d4053894e 0xd441bf40db87c2 0x304c2388b970a26 0x3be0458229075e))))) (q (q (q (q (w 0x25d208cc3fb00d9 0x47c465412392fe 0x74c26c4141849e 0x6c4377417982fe) (w 0x18041fd80ba831f 0x129438d828f0dda 0x14c4568822d0476 0x25bc4d381231302)) (q (w 0x15dc24485970af2 0x2b8445281650886 0x1c4435d87168177 0x2ec2128c6b09f2) (w 0xc54214837e835f 0x10a453941bf931e 0x26429b41e78216 0x4fc0f385c104b2))) (q (q (w 0x202c147801b0182 0x61414c81bf076e 0x13e428385a10682 0x110c4d38007000a) (w 0x33942228033019e 0x2ec635401b92de 0x6c238823d030a 0x2b844b7815b19ca)) (q (w 0x2c200dc1af02ca 0x14da04cc23d00ca 0x2640c2823f097a 0x25bc4d380330036) (w 0x110c0ad8ae102ca 0x14ac25a401b914a 0xa3c1db8c6b0206 0x6c11f81850176)))) (q (q (q (w 0x56c45280330132 0x44400f80088133 0x2bac057813b00be 0x594019815b0132) (w 0x6c1758ae1134e 0x6e4528443088a 0xf8431d864713e1 0x6e212801b07e2)) (q (w 0x8da00fc3fb0b71 0x11040b240338092 0x57c01884fb02ba 0xf3c0704049914a) (w 0x2b402f80088133 0xa02056c23b08e6 0x17340ea81c31522 0xf1205dc24f01aa))) (q (q (w 0x336c37a40c187a2 0x4461e983c48207 0x4a09dc1df0911 0x9dc0c241af8caa) (w 0x6fe11c823511f2 0xf820eac55d0011 0x4ec46841e787ba 0x1a8436f413b8a36)) (q (w 0xc6c38d42318e3a 0x121430884f4847b 0x255c5e289b084c7 0x9de17389b484d7) (w 0x12a140c8630e39 0x93c0d484c30b0e 0xb7e076806c8557 0x2b82173c3f10195)))))) (q (q (q (q (q (w 0x361436642e993fe 0x5b60b68d9485f7 0x1c02181cccb0e8d 0x10ac68842818502) (w 0xe12182c12b095e 0x193443043138652 0x151c1814317873a 0x4fa04fc0a7013e)) (q (w 0x28c1b640a781ae 0x4fe07b81e68147 0x11d218cc66501f1 0x34ea059c44f0166) (w 0x4740aa431b9322 0x39c074431d80f2 0x4cc08d897681cf 0xa7418e80e702a6))) (q (q (w 0x1dcc38986cd02ca 0xb3c47b40e784e2 0xa762bd848881d3 0xc7e264887b0429) (w 0x90e45d81fd0485 0x69a190c1fd0491 0x612191c7750bea 0x77c2fa8b1d04de)) (q (w 0xcc60bf87ee864b 0x13219fc2ed0195 0x15ec18d404d84ce 0xc6e008862084cf) (w 0x79c1fc803f0236 0xd1e0368133095e 0x108c01f89830c25 0xfd44518139083a)))) (q (q (q (w 0x7e439d413987fe 0x1c842288031069b 0x32e40c243578e6a 0x1bc089832486b3) (w 0x721afc61f11d2 0x1824407401d85a6 0x15ec2cf43698bea 0x9fc1f741e383c6)) (q (w 0x105452d427f8242 0x2af423c436b897e 0xdae1b5836d88fa 0x10c423f87ad05cd) (w 0xdaa173c425085e 0x4946a2436b82de 0x130a1c4c007000a 0x113c53d438b884a))) (q (q (w 0xd7e2bd835e873b 0xdfe014802106fd 0x2072192c57b0649 0x15e44a043a1853a) (w 0xece2bb87988763 0x721dcc44f097d 0x3b4321401d8306 0xc9e1938ae08777)) (q (w 0x6a638081a90de1 0x22940af84f702b9 0x23141df43c182b6 0xf1607b8132877f) (w 0x2f2426881f1039d 0xc645ca41cf865e 0x1c5c08f809683e3 0x217468540978e02))))) (q (q (q (q (w 0x220a18cc06502e2 0x8cc06e43c7800a 0xa3c0b980af030a 0x2be00b802d0526) (w 0x1c54366879b0e35 0x349c35c40dd8e32 0x37405787150e32 0xf84317828b078e)) (q (w 0x268c0728a08815f 0x1c0400983e10ba2 0x2bc06ec28b000a 0x305c19485f0815f) (w 0x18bc5ea8711012e 0x374001820b07c2 0x1fca04bc5af089e 0x8e4301828f05f6))) (q (q (w 0x66c115822914e6 0xf1c22780970dda 0x342a04bc297015e 0xc64032802f0486) (w 0xbe0c1800502e2 0x113c057cbd503cd 0x126422c40dd81da 0x47c07680dd0026)) (q (w 0x25c38087110d9a 0x10c420e4097889e 0xfdc4a380dd8f5a 0x116408e83eb03ce) (w 0x191c02c800b01da 0x1c741f085d10c76 0x113c38880130062 0x151c125804a82e7)))) (q (q (q (w 0xa5c07d871b051a 0xc438e81730d9a 0x39405740fb8342 0x2a72057c44f01f6) (w 0x5ce3d581970042 0xa4c05881710cdd 0xa346148bdf037a 0x1fd4435863102e6)) (q (w 0x5c2d7890105ca 0x17e4057820b012e 0x121c53c81c304e2 0x2c6227800301f6) (w 0x18c460e81711a15 0x6dc14985370cde 0x95c5ef8907056e 0x14001828d0836))) (q (q (w 0x82c04b80170062 0x113c13885f9015e 0x19cc56a41738386 0x84c10c8129045a) (w 0x61c3d580210cea 0x29e40e180b102e6 0x5c2d780050006 0x17e4243820b012e)) (q (w 0x2c622780fb04e2 0x7a46b783790ecd 0x82c04b80030162 0x3ec06a8687015e) (w 0x1a1c057838c8163 0x65e07d817381aa 0x2b5409481710151 0x7f40ff82170586))))))) (q (q (q (q (q (q (w 0x14001822d1a3e 0x82c04b80170b5e 0x2a622782710bf2 0x2ac33982030be5) (w 0x85c0e18ad50157 0x16bc00280030426 0x9c42fc8097002e 0x113c57941a1889e)) (q (w 0x1400180aa837b 0x1604b80170b5e 0x14d41028b07057d 0x8640e18005184e) (w 0x8405481a1037a 0x16bc0cb81870f56 0x17e41058097002e 0x1e9c05880fb04e2))) (q (q (w 0x25c22780030162 0xf6a055c0fb090e 0x2c600187ab0042 0xa5c15b802f0cdd) (w 0x14d431880b1051a 0x5c0e18d1f03f6 0x9c42fc80af0416 0x2ac4e987a7052a)) (q (w 0x113c04b80fb090e 0x1e9c0b9402f8006 0x3ec24380ab13a6 0x2be001844f012e) (w 0x12940f88d790921 0x6840028c270a6e 0x61c3d580210152 0x1e9c1ab802f015e)))) (q (q (q (w 0x3e433280ab13a6 0x5c001820b090e 0x1607d8097089e 0xa341258c030e2d) (w 0xa2c0cd8d9101ca 0x18ec1ab80050dda 0x113c06a868707c2 0x21c539402181f6)) (q (w 0x1bb42318020805f 0x113c04b80fb000a 0x21c438b40058006 0x21e11d87188043) (w 0x52204bc0c10199 0x110c032c06505b6 0x2ae21581a28153 0x892057c75701a9))) (q (q (w 0x115c26140b189e2 0x3060a7814d07d6 0xe9a07dc63f0df5 0x44c20741499636) (w 0x53e11f8ce0829b 0x5ce03e82f706dd 0x612075c0eb00d5 0x180a032c0cf00ca)) (q (w 0x65e114822b036e 0x1bb206cc0d902d9 0x10e4389416d8116 0x68662b87188337) (w 0x1bb20d1c3fd0dd9 0xc041d141b78476 0x26f20dec0031026 0x46c25741e98af2))))) (q (q (q (q (w 0x7660ec8d2883fb 0x1bb2101c5af1051 0x1fdc366421983a6 0x1c4a112c3e10ba2) (w 0x1bc64c422b853e 0x12bc099806b0226 0x17d4376406b8b5e 0x1b34201871a847f)) (q (w 0x95e173841c8487 0x61214fc2910485 0x1c2465c83fd0f16 0x1bc0e081f90d6e) (w 0x31d4376813300e6 0x1fb422783e10ba2 0x1744227889701da 0x1744018844707c2))) (q (q (w 0x1ce14f822b07c2 0x103a035c06b0309 0x225c089818503b2 0xa541f085d1000a) (w 0x8ac121829f00e6 0x228c06e40738d9a 0x191c31d805903ce 0xf842e88897007e)) (q (w 0x225c3f6813300fa 0x111c1f085d1089e 0xf842e88b8b0062 0x1cc1fb84010456) (w 0xf842e8889681bb 0x1ac65a86ec853f 0x1ca437f8ba701d6 0x3ae176844f0062)))) (q (q (q (w 0x1bb41dd8cb50e69 0x32dc0358d9103f2 0xbb41f0863b0ba2 0x79c075828b03ce) (w 0x37414f81130406 0x8ac0398b8b0486 0x1bb419286d480d7 0x7e4365806f0226)) (q (w 0x1df409984af195e 0x1ac36c86cf0d92 0x1cc5c583e10ba2 0x1ae115844f0062) (w 0x1094039c2790985 0x7640a6841e81bb 0x1414a8291030a 0x5c0ad847f084a))) (q (q (w 0x1ac1f0864707e2 0x130a075c2430456 0x9ec3f3414d8226 0x5342d782c70582) (w 0x3ac37881d10496 0x56c23f842501ba 0x90c1f8822b002e 0x1c5206ec06b0212)) (q (w 0x1b1c6c88a5b04ee 0x1b3c20f89610296 0x191c12180dd0db2 0x113c01883e10c76) (w 0x1ac0ad847f084a 0x1ae1f8822b002e 0x1bb206ec33b0dd9 0x7e439340eb864a)))))) (q (q (q (q (q (w 0xb7a084c73f0e8e 0x2ac387406b80d6 0xdec2fa81848157 0x44550414d8e92) (w 0x281c2f5816283b3 0x43c31d83e90616 0x1bb2115c3e1018a 0x27e40b142438976)) (q (w 0x1ae03586cc84ef 0x7f401f830d0635 0x3dc30f88e903ce 0xd8c24581af0f96) (w 0xfe22883e10ba2 0x11441b1822b0e25 0x1aa01fc03f0916 0x9ee01f81af852e))) (q (q (w 0x16bc1018b1d0309 0xa7e1a387588407 0x4cc089806f0406 0xa6c245810b095e) (w 0x11441b1806b007e 0x108c5368154807f 0xf8432385d102d2 0xb6e196841c856f)) (q (w 0xfc16fc0f70de1 0xf2c114403f84f6 0x1ac0ce87f91972 0x1dd4549427b8116) (w 0x79c386818705da 0x3dc56e8c1b106e 0xf8431d827b0de2 0x42c04582710c0a)))) (q (q (q (w 0xfc2288ae100d6 0x80c09d8c3084f7 0x744127829b0e02 0x9ec0d786f101ee) (w 0x1ac085808b114a 0xfe01f845115c2 0x4ee22b82db038d 0x3432127c1170a81)) (q (w 0x2fdc290427b81ee 0x49407442db9636 0xb9e44a806a81d3 0x1afa17bcc2b00d5) (w 0xb9a180c6f71906 0xfc243830b9682 0xc662d7806b0216 0xecc1b885ed1055))) (q (q (w 0x121c2288b4109f2 0x1ac08585af007e 0xc0c07b86668637 0x2cb406443038f96) (w 0x1c04181811f04f6 0x2d0417b831b0632 0x1ac085803f090e 0x50437a40c98b5e)) (q (w 0xc64064827b8e0a 0x77c586814c8193 0x42c2288b410192 0xfc24385af00d6) (w 0xbde149806a8193 0x75e2d781d705b5 0xb6e14782f70309 0xada17bc1410f95))))) (q (q (q (q (w 0x47c68680f101ea 0xd8c264870105ee 0x114406481d705ce 0x1ac085803f090e) (w 0x2a840b1874e85ef 0xc3417c811d0b7e 0x1b425781fd0266 0x3dc328863b07de)) (q (w 0x1c1c377851907c2 0x1ac085820b0e16 0xa644dc806a83fb 0x121c22880c903ae) (w 0xbdc035810b007e 0x3240eb82e704f6 0x42c01f848708a2 0xb409a427b80d6))) (q (q (w 0x92419181e90d2a 0x60413788b905a2 0x12e4290837b06e2 0x9ec0ef8749029a) (w 0x114406481d705ce 0x121c035810b0b5e 0x22c424840c9807e 0x155209ac2f315ae)) (q (w 0x4d4248806f094a 0x71a09ac23505e6 0x8ac1a38169123a 0x12945ca8cf28303) (w 0x604323895883d3 0x1c1c08f827b87c2 0xd8c064803f0e6a 0x322439f42f788a2)))) (q (q (q (w 0x31bc29b84a503e2 0x61c534806f06ee 0x2c5c54d8b4303f6 0x1744035810b046a) (w 0x6bc064803f07c2 0x1c4c17b845105ce 0x8141bb8534835f 0x8d40e98177044e)) (q (w 0x74e14b871a82ef 0x16bc228817705cd 0x5de0d7806b0216 0x2dea028c23900a1) (w 0xfa20d7c06b1856 0x16c0d7810f1a6e 0x42c001808d14d6 0xf8431d817700d6))) (q (q (w 0x63a02dc451007e 0x1c0438b84831086 0x72c535806f0192 0x6bc03687370826) (w 0x16c0f5803f02ee 0x63e035810b0192 0xd4442581e90a61 0x6140c3837f0682)) (q (w 0xe1c028818f118e 0x3140878737084a 0x114402d81af00da 0x42c2d780d50d2e) (w 0x5dc064803f00d6 0x4d40f8872280a3 0x35434b83e10c5e 0x2b5c616813280b7))))))))) (q (q (q (q (q (q (q (q (w 0x16c0c3822900de 0x12941f0862f0e2a 0x7ec29a83870a66 0x1440bf8235048e) (w 0xfc064806b0216 0x2ee439b405b82ee 0xddc67983050ffe 0x4ac21285a900b6)) (q (w 0x14cc29a84a5070e 0x8d412381fb03ee 0x354028869702fe 0xfc035810b0b5e) (w 0x210a028c1770192 0x1bd431c84130396 0x32401f80510e0a 0x1bc101405182ee))) (q (q (w 0x17440a981330226 0x8d40bc405b87c2 0x5e639b8346826b 0x300c4ac82650bf5) (w 0x3c407a86f9030a 0x1c6c14d805b01ee 0x191c151806b0216 0xfec20981cb07c2)) (q (w 0x3c413b86f882ff 0xbe4323863b15ba 0x1b406283e905e2 0xd8c0bc817f031f) (w 0x1ac085813508a2 0xf8431d805102ee 0x14638980c9007e 0x58c07880f513f1)))) (q (q (q (w 0x5fe00f871882ef 0x74a0d7c62300d5 0xd8c0d7822b02fe 0x1c4c028806b08a2) (w 0x72c07d86b282ff 0x5dc0e040fb8826 0x191c38b81fd028a 0x5fc228836307c2)) (q (w 0x5de01f80c900a2 0x5dc1fc8399021d 0x32401f805101f6 0x210c382405182fe) (w 0x72c02886f50c72 0x5fc064803f0826 0x3dc14d805a80a3 0xf9c02d40fb80d6))) (q (q (w 0x1a5c2ba8893094a 0x73417f83f101aa 0x1ac085871b01f6 0x1441fd84130396) (w 0x1144064836302f2 0x5e40c7803f02fe 0xf8431d845106c6 0x1c4c0bf80c9007e)) (q (w 0xb9c5a081d680a3 0x1ac08585af08a2 0x7aa02dc03f090e 0xebc66c80ad000e) (w 0xd7438c806b14c6 0x10a414b871b003e 0x114438a88a515c2 0xfc035810b00b6))))) (q (q (q (q (w 0x14a00fc05102b6 0xa5c0cb871b030e 0x1ac085872f051e 0x16c396803f0e56) (w 0x3364173401f803e 0x2b84228808b003e 0x56c035810b114a 0x7e06a869700a2)) (q (w 0x1bc438d83fb15b9 0x1ac14c87be80b7 0xea419c8c94815b 0xfc4208841907d2) (w 0x2ab42a280ac8193 0x1c04271814c815b 0xcdc02d80c9015a 0x42c57084510116))) (q (q (w 0x7c378848700d6 0x72c1f0863b00a2 0x4ea02dc03f0826 0xbe456e89590b92) (w 0x1c54601825104fe 0x16c38b801f0de2 0xf84323863b00a2 0x16e01f84130396)) (q (w 0x1bc438087590175 0x1144045805b003e 0x144570806b0216 0x53406b8024815b) (w 0x1ac19b87750646 0x261420e40258116 0x16fc1e687d1065a 0x300c4ac80e104a2)))) (q (q (q (w 0x2b4012872d0c72 0xfc40f382f105f2 0x2b8407b845107d6 0x121c035810b114a) (w 0x14400f86f102b6 0x191c31d805b0e56 0x104c0e5866b07c2 0xb4c133401f807e)) (q (w 0x9e410488950dbe 0x1ac1ba807f0226 0xa2c18486ed000a 0x16bc1854025803e) (w 0x228a01fc025090e 0x4340258311079a 0x92c60c80f515ae 0x1fc07280b5110a))) (q (q (w 0x1438a8375195e 0x7c1f0862f0ba2 0x1c4401f86ed004a 0xb6a01fc01f089e) (w 0x12e227806b0292 0x221413c81e31a51 0x17441ba8caf01ca 0xa2c02586ed07c2)) (q (w 0xc40128487007e 0x1c5a002c01f000a 0x14018871d03f2 0x3212002c01f0516) (w 0x1df4387402580fe 0x7e437c403f8dfe 0x23a41af82788097 0xa2c01286ed0de2)))))) (q (q (q (q (q (w 0x7c00283e10ba2 0x7c018871c804b 0xd9c0b7825680a3 0x7e402c81e70dce) (w 0x18ec00b806b1222 0x187c03c80f70c8e 0x9402583e10ba2 0x144002801f0516)) (q (w 0x52c1c5847e800b 0x56c1f481e707e2 0x1eb2012c3e10c76 0xabc20e8431085e) (w 0x9401c82f505de 0x18ec2e8801700b2 0x1c7424583e10c8e 0xc600f8031000a))) (q (q (w 0xc438a82f30049 0x1c4400f8017000a 0x6c2002c01f089e 0x1bbc66e81810736) (w 0x5e1f086470dea 0x5c07b829f11d1 0x1ad200bc3e10ba2 0x8cc198401f862e)) (q (w 0x1463e0861e8063 0x16e0ce853b032d 0x152409583650841 0x1f8c2e881550e26) (w 0x3034452841307c2 0x394037805a80d7 0xf842e884af02aa 0x2f644258184815b)))) (q (q (q (w 0x15dc27c81ef0716 0xac1b082628177 0xcac05d871d0336 0x47c4ca84230e2e) (w 0x145c24587010e36 0x104c3f1860700d6 0x384628871c80d7 0x172432f84850056)) (q (w 0xe407a84250e2e 0x16450489fb132a 0x1f8c24587010e36 0xf8431d85d10826) (w 0x273a035c06b0dda 0x18c68d40bb800a 0x1bb402d86f10fe6 0x6c41ba80e500de))) (q (q (w 0x47c03583630382 0x1e441ad40c98e02 0x21c68d83bd0502 0x16c37887f30352) (w 0xdd4072806f0dda 0x47c06481c10362 0x114c1b185170e02 0x27c2043c00500d6)) (q (w 0x1f8c31d842507e2 0x104c1f0847b08fa 0x21c0ad8327077a 0x108a035c00500d6) (w 0x1ec26180f1198e 0x7040d8864700ee 0x11d2043c11f07c2 0xeac50a88550f66))))) (q (q (q (q (w 0x1ac38840c98666 0xfc442d870c81af 0x303408f83e912de 0xbb41f080ad0c76) (w 0x3ee0ce8db51312 0xca40c08aa90701 0x1bc03b80710846 0x122c20981b10fc6)) (q (w 0x1c04085c005023e 0x3ec376806b0277 0x3ee05d848901ae 0x1bc211832903c1) (w 0x47c20981b10fc6 0x1406b80fb0e02 0x1c44064801681f7 0x1ac24584f90aee))) (q (q (w 0x5a064c00501f6 0x289425141498916 0x245c1c185050a6a 0x2cc1f886f1067e) (w 0x122438881490756 0x1403580fb0192 0xd2420286788167 0x19ec21c858d0622)) (q (w 0x21c38040c98cfe 0x1ac26483090dda 0x1d64386867a810f 0x3ee056811f1a22) (w 0x1ac07d813b0dd9 0x15f43f080b301ae 0x21e05980d7010e 0x1df436e836b16d5)))) (q (q (q (w 0xfc378896115ba 0x174431d8711002e 0x21c20983e10fc6 0x14035848b0166) (w 0x145d88382802f 0xba41478064807f 0x6c38983fb007e 0x56c3518beb02ca)) (q (w 0x1438d83af1026 0x1a4434980928037 0x151c389842b07f6 0x1094499403f800a) (w 0xfc249847b0d9a 0x9e438d801b0e3a 0x12ac19383af02b6 0x1400b806b0e22))) (q (q (w 0x1bc1768a948037 0x108c194838106fa 0xebc13c87010b02 0x3dc193806b0e22) (w 0x1400b801b0de2 0x8ec63480ee802f 0x1bb200dc3af0116 0x60201fc375015a)) (q (w 0x6c405686ed00ee 0x19608f83630916 0x1ae22081710739 0xe0203bc06f0361) (w 0x6c4323806f0b86 0x21e002811f07c2 0xb8a049c2ad0de1 0x564186801107ea))))))) (q (q (q (q (q (q (w 0x1dcc22c81e700da 0x191c211834504e2 0xb7a008c4c307c2 0x9e438881c1007e) (w 0xd8c0a4403f8e02 0x196380871300ca 0x1c435540ad807e 0x1c0400981b1010e)) (q (w 0x21c0a086f0810f 0xfe380803f015a 0xe3c06084270145 0xe4c04c80a2815b) (w 0x179c32e816b090a 0x282407a80010b8e 0x164056803900fe 0x18ec32382710ee6))) (q (q (w 0x24a000c3e10c5e 0x18ec68180010026 0x208426483e100e6 0x1c0413c848b0e22) (w 0x601f81150262 0xea406780a91129 0xbb41c2837d05d2 0xfec21583e90e3a)) (q (w 0x1c6c5708713026e 0xca41dc800502b6 0x3b421284230d9a 0x44039863b0c8e) (w 0x9e4245801307c2 0x401f811502b6 0x4638d80170e32 0x1c7201cc1190e25)))) (q (q (q (w 0x2d9417d87b10556 0x108c37683290072 0x1bc407b85810066 0xfc0ad80010022) (w 0x9e4380871b0e32 0x9cc0534001802e 0xff402b805f01fa 0x8a441a87f900b6)) (q (w 0x16c2008c08b033a 0xe7417d4017800a 0xce002815b06d6 0x85426882b10355) (w 0xd2c0e081b1001a 0x1bb201cc4d111fe 0x3c415b403f8446 0x16e2bb88c880af))) (q (q (w 0x17e28c869d0191 0x124a049c0051245 0x31dc2d44099800a 0xecc194857709f2) (w 0xb2413c81908147 0x121c41e81c30146 0x41f086470e02 0x1c0413c83608147)) (q (w 0x2dc1268040814f 0x150a020c4af025e 0x1c5438082dd054a 0x1c5c43d80d50d0e) (w 0x297c20286168153 0x4ac06281990622 0x16ac2a280e0815b 0x13bc0f980ad084a))))) (q (q (q (q (w 0x1c7428b82c90152 0x1c5c43d84130cd6 0xf407283548153 0x1bb413c81a9095e) (w 0x104c335870116ba 0x2ce002871710f6 0x55400682530355 0x9e42578191025e)) (q (w 0x2cc05380ad130a 0x145c38d87010152 0x9c42e983e10ba2 0x443d84130cd6) (w 0x29e38e80a30e2e 0x1bc0f080350e21 0xb7419482a702aa 0xf842e8871509a2))) (q (q (w 0x1c5c43d84130cd6 0x7841654035800a 0x1bc01c8329099e 0x1c0401a827902aa) (w 0xf8432385d10a2e 0x443d84130cd6 0x1c4c38e80a30e2e 0x7c201ac005014e)) (q (w 0x70c03784a91522 0x6440aa80410dda 0x1c5c01a827904c2 0x1c041f085d10146) (w 0x1c7400087150e36 0x1403b8382806b 0x438082ed17aa 0x1bc1074039870e)))) (q (q (q (w 0x8b41f085d102aa 0xe43fe8279030e 0x1c642538b49017a 0x146433e87150e36) (w 0x401a80d50d2e 0x1c741c585a88073 0x70c273404189de 0x9e402082c90322)) (q (w 0x121c2bb803909de 0xe6000871d0e02 0x140378313063d 0x70c0e485228083) (w 0x1bc1768bd50082 0xf842e8827902aa 0x1a5c253848f030e 0x1c0438a887b01aa))) (q (q (w 0xe443d809b0e2e 0xd438c80d50d2e 0x17a01ac0010e36 0x132438d80350a8e) (w 0x225c36640398a2e 0x1c044ae86df0926 0x141f085d10c8e 0xd401c871304f2)) (q (w 0xd42a387150342 0x428c86930e36 0x142bf8bba8073 0x1b7a01ac0350072) (w 0x78201cc6cd0132 0xeac55c80050d5e 0x8ec2384041800a 0x364407a813880bf)))))) (q (q (q (q (q (w 0x174408682f300b2 0xf84323863b0c5e 0x142c8832680b3 0x1c4c09b816080ef) (w 0x3dc65d40a3800a 0x1c4405186f1014f 0x438a80d500b2 0xd438d871307f6)) (q (w 0x1c5402c871a8153 0x26a000c0010e22 0x1094019409b90f6 0x4054811500e6) (w 0x15444d34001806a 0x13e42bb87931476 0x8ec1488c00806b 0x366c456814f030a))) (q (q (w 0x3ca054c4ad02f6 0xcdc1ac407d80fa 0x2ce01d8534815b 0x41a05bc4a503e1) (w 0x1ea441e81e503ea 0x18bc2888132817b 0x122405440c187c2 0x51a01ac4ad006a)) (q (w 0x1e0438b40a986a6 0x33e17681e68193 0x130a06bc00506d5 0x1832070c425181a) (w 0x22c2ab40ef8b8e 0x2bb2045c005075e 0x11603c8155008a 0x11d203cc67f0dfd)))) (q (q (q (w 0x141c140f3800a 0x3f6002847881f7 0xe12083c00508f5 0x141c0410d800a) (w 0x47e002861c8233 0x239a097c0051179 0x144924131800a 0x4ee00287d88273)) (q (w 0x263a0a0c00513e5 0x1448b4149800a 0x5360028a5c8297 0x11320a7c00512f5) (w 0x1455c4159800a 0x5de0028b8682d7 0x204a0bdc0050b81 0x141e1417f800a))) (q (q (w 0x63e0028c528303 0x240a0c8c0051a1d 0x144434197800a 0xf6002803c8333) (w 0x5820cdc005108d 0x144114161800a 0x6860028814833b 0x1a2a0d4c0050389)) (q (w 0x1421f41ab800a 0x716002834e835f 0x313a02ec00500b9 0x1412c41c9800a) (w 0x75e002853e83a7 0x7820f1c00506b5 0x142a541e1800a 0x7a6002836c83cb))))) (q (q (q (q (w 0x6f20f5c005064d 0x143c141bd800a 0x16002809c83df 0x1bb204ec0d70dbd) (w 0x23c37641df83be 0x67e0cf86ec811f 0x1bb20f9c20b0481 0x88437641dd83ba)) (q (w 0x7de10f86ec83eb 0x1bb2046c08d0dd9 0x200437641fb843a 0x47e08f86ec83fb) (w 0x1bb2101c84d0dd9 0x29ac3764205909e 0x87610589f4841f 0x1bb210fc20b1109))) (q (q (w 0x82c55241018202 0x88e57c86ec8443 0x1bb2113c8890dd9 0x2c3c37642298bde) (w 0x8d659786ec8467 0x1bb211cca630dd9 0x325c376423b8742 0x64e0c986ec8483)) (q (w 0x2f2123ca550dd9 0x33b437640bd8416 0x9465af86ec849b 0x1bb212bca610dd9) (w 0x82c0ce42599a46 0x82e53386ec833b 0x1bb2131ca570dd9 0x127c37642658cae)))) (q (q (q (w 0x9fe2f286ec84ef 0x1bb2140c4d90dd9 0x146c376428b8b96 0x6a60d486ec8537) (w 0x1bb214fc77b0dd9 0x310437642a5905e 0xaae3f286ec854f 0x1bb20cac1950dd9)) (q (w 0x12e437642af87ae 0xb2e37586ec856f 0x1bb2011c0230dd9 0x2bdc37641e583ca) (w 0x6fe0df86ec85b7 0x1bb216fc8d10dd9 0x7543764135826a 0x86e10d86ec83ab))) (q (q (w 0x1bb2171c3230dd9 0xf0437642e786d2 0xbe01786ec85df 0x1bb2045c08b0dd9) (w 0xc437640ad815a 0x6e00d86ec8063 0x1bb202fc05f0dd9 0x15f400b40118022)) (q (w 0xbd61ff861285e3 0x56c002804901f9 0x1262858106800b 0x21b417d813902b9) (w 0x1c02002c005082e 0x5c40d74139855a 0x56c21d803282e3 0x3e07b800e855b)))))))) (q (q (q (q (q (q (w 0x16e1b1805b0bb1 0x22a086c3290219 0xfec115408b836e 0x102a115c71b0e26) (w 0x45217bc1850532 0xab41774115855a 0x1c44063871685f3 0x31e38a871d0e32)) (q (w 0x3f217fc2f90001 0xbf417540fd8e66 0x1c6c43c862a85d7 0x90c05982808607) (w 0xef40db81e28167 0x284c51281188487 0x9aa140c4ad115a 0x4e437843058912))) (q (q (w 0x1c04122871c8613 0x2ee38980bb048b 0x109c4ac868f0a9d 0x354343814501e2) (w 0x7040d8800d0382 0x1c0438b871310f6 0xf84323857f0ac2 0x108a0a2c0bb0002)) (q (w 0x1a1c1f086470552 0x706209866b01aa 0x51605d814505e1 0x1c5c38e887b1155) (w 0x91438942a98e32 0x5140098308848b 0x5b414780ac828b 0x1bc4056cae102ca)))) (q (q (q (w 0x702147c139028a 0x5b4241817b0652 0x1c5c09b8ae10e2a 0x5143788701051e) (w 0x44452417b8272 0x1bc4056815b15c2 0x460a2817b0272 0x438082970449)) (q (w 0x4417f80ad8612 0x6840bb83068023 0x5de3c78660828b 0x572024c3ab0091) (w 0x56c3d882fb00d6 0x6c4006805682f7 0xd8c13c8713095e 0xed202bc7010992))) (q (q (w 0x644209821d0fc6 0x1c0400884870aee 0x1ae434086de8323 0x104c03887e312ba) (w 0x44000871d0362 0x64602b81910e02 0x15c043c0870611 0xa5c0b240578322)) (q (w 0x70618480010323 0x402b811500ae 0xb3403d80ee843b 0x6c419a84f304a6) (w 0x98412f804f01be 0x21ec13c821505ba 0x1c5438b80210e26 0x4410e87010e32))))) (q (q (q (q (w 0x5f203dc2450afe 0x20c41098c25045e 0x5441a340df8312 0x196032807a81df) (w 0xea407d805d05d5 0x13cc07880de80bb 0xb74257804f0bf2 0x1c5413c833504e2)) (q (w 0x8438b8701063e 0x1940438011043a 0xab40e0804f8e32 0x13e02780010956) (w 0x4027805b0489 0x1bc08c405b890e 0x43c1948155070e 0x84389831f04f2))) (q (q (w 0x441f085d10e2e 0x13c03a83f100b6 0x16e12283630002 0x366c64e88070b55) (w 0x1d2c14a81850a0e 0xd8c03a82910292 0x34640554065895a 0x42a03ac705181e)) (q (w 0x19414b807506c6 0x13c02d83090022 0x284c08c405b8002 0x1ee05081f280eb) (w 0xca40aa806f03c1 0x1c5c010831f04f2 0x16c1f085d10022 0x722010c057009e)))) (q (q (q (w 0x122441981e100f6 0x22b40328a13116a 0x842568db7006e 0xeac00080110612) (w 0x4c2008c04f00b6 0x4f42778329171a 0x704008402185ba 0x460008011022a)) (q (w 0x4457980c10e21 0x342038d7e806f 0x413c84af02aa 0x18bc3358985008a) (w 0x43c209812b0ba2 0x1c64009887b07c2 0x4442887170e22 0xc2438c8713006e))) (q (q (w 0x1e14394400d8176 0x1994253839f1a0e 0x364c360403781f2 0x10940c786cc809f) (w 0x3413c8073112e 0x443f982710ee6 0x6bc14b815c801b 0x414b82fa80af)) (q (w 0x16e09c800d0de2 0x4e400681910de1 0x56c02d80570002 0x4e400686f10002) (w 0xf40f2802e801b 0x59412182fa805f 0x328202bc15b001a 0x1c4407380010272)))))) (q (q (q (q (w 0xa5c02b405b8022 0x2b400081390de2 0x8b44cb848c80af 0x1c5c064848316ba) (w 0x912032c701001a 0x2b5c1c38065017a 0x18bc243871505e6 0x1994209866b07c2)) (q (w 0x1fc13885f901f2 0x4402b800d0e22 0x7240b880e080af 0x400681eb00ae) (w 0x26ba02bc0ad02b6 0x122402d81c914e2 0x56c008803504d6 0x15c00084ad015a))) (q (q (w 0x7ac0064001801a 0x81a000c0ad0002 0x1cfc39186c10722 0x465f986cc801b) (w 0x1d1a01ac2a30001 0xb6202bc739182a 0x1a4c39f874100c2 0x15c3a1405b8a32)) (q (w 0x18612d800080af 0x2032c2d10001 0x15ec0004073859e 0x1fe0ed800080f7) (w 0x2043c1df0001 0xaec00040a1824e 0x2b609280008157 0x205dc2bf0001)))) (q (q (w 0xb1400040bd8586 0x32616080008183 0x206fc5790001 0xb1c00040e185ae) (w 0x42e15e800081cf 0x208ac03504a9 0x8640004125856a 0x4ae0ee8000824f)) (q (w 0x209cc2b90001 0xb4c000413d84ba 0x5f60fe80008293 0x209dc13b0001) (w 0x2a24000414f829e 0x4060808000831f 0x20c8c2230001 0x1af844e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(2,139104932864033),(6,74962034820154200091795488),(7,6912860215),(8,188026689888278),(9,15503646766),(11,250),(12,104582635988231160192040986),(13,5111763977948954719372634825564206),(14,1058448728984494237),(15,3691755112379019515733880816926752),(16,616566985831190294743061684266),(17,1085496714423746606),(18,123709017341985),(21,8389599330),(23,72846266958293768692572206),(24,8671005642624953622574),(25,1013430876330237985),(26,59),(27,76171477148590249220071527),(28,132506250870808),(29,16846266539),(30,1035928528602734689),(31,792727002435403815),(32,623996742093032377857737351310),(34,100955857984391787460165643),(35,563016481458970653),(36,1085491219147260046),(37,1053942376752078902),(38,499765),(39,86446829827249107821133846),(40,30239120162830),(41,13208413754460539248678),(42,606234),(43,76171477301772560404144170),(44,8121016399),(45,9298276037814302589034),(46,8523350638984000815243),(47,1085497266461089838),(48,12148170899),(49,139103321661585),(50,16980091061),(52,563008782595235866),(53,1139534414675681425),(54,720918),(57,12685058205),(58,76171219020335036124225678),(59,1085491219147202593),(60,9297978721613478543392),(61,2056427),(62,1288072927828508679),(63,15772000427),(64,132503030800430),(65,15234736249),(66,131953543487632),(67,15771983918),(69,1085481321864765486),(70,113809051181102),(71,113809051148334),(73,1085491220019650705),(74,12215058583),(75,8006688653396080230547),(76,132506251927705),(77,13208949749344904355910),(78,123708950913052),(79,13873086586890155401320),(80,10537361547),(81,9150621011633428160545),(82,63173310847859545213141137),(83,28253552695),(84,66498484158208914511577236),(85,16845725851),(86,10537361555),(87,377),(88,563012083009577002),(89,621521164245898494469209456686),(91,128100286128166),(92,13893034119),(93,137451571396778),(94,137451571331226),(96,1126003272882405530),(97,16980385979),(98,53332488683552),(99,13356577748428913426638),(100,137451571396762),(101,5906153527),(103,1630230),(104,5302206534),(106,420),(107,123708950945945),(108,66498779098929819039178891),(109,1777686),(110,9150666051479267237934),(111,2072827),(112,16980091037),(113,524940984886627431325157736595),(115,137450900242586),(116,1126002723327811731),(117,1058448727105191982),(119,3763572683083704655887),(121,123709823844560),(124,424),(125,114363102445710),(126,616566683599811957234349965472),(127,14020088512500718198876),(128,1125999972736655406),(129,9298167919527609155616),(130,30239925518358),(131,123709823778976),(132,1135043461244371064),(133,103366039781530),(134,113812742193227),(135,53332220182560),(136,1810643),(138,1378131176279400466),(140,114363102478478),(143,7674777889749484003374),(144,58830784872486),(145,1085497268072366281),(146,16845873323),(147,11611234350),(149,11476754478),(150,123709286916303),(151,114363102093451),(152,1035942277397692616),(153,2147663886),(154,8892366574258851520558),(155,1008920128266493985),(156,16845791403),(157,253),(158,12282388627),(159,573495),(160,1035947225267167434),(162,8634112168219349434502),(164,12684992669),(165,1053956675907190982),(166,1013428677374443677),(167,235),(172,1135030814645682332),(174,10470228001),(175,10470162465),(176,1117019163707097185),(177,213311766110280),(178,15033630753),(179,1585329197751664657),(180,53331481591834),(181,9298244509316563935374),(182,113809185431598),(184,136904298438801),(185,1504258905692782599),(187,75264524425906395701952558),(188,8486321985120178389024),(189,139103322103841),(190,113811265773614),(191,1040445877024596103),(192,72543814313632103021019278),(196,31131758528153741401669642),(199,137451571331219),(200,1126003272748187694),(201,1085468126920122414),(202,8892371099300633321518),(203,9150598484838728335512),(204,74962034905757784162435224),(205,74962293200719307437891782),(206,8634112168221362970671),(207,127004801294382),(208,1053956125546889354),(209,98967925956654),(210,43432856961041),(212,932345738582646830),(213,126457729998987),(215,76171219011297048127651886),(217,15906349224),(218,927841588460568591),(219,132503030603822),(220,1878069771875737692),(221,136355549855841),(222,8634116671819178164359),(223,9187564043225642967086),(226,121509928083591),(227,224306882355276),(229,3416435),(230,1053968768856514614),(231,7342497225311909192203862630547462),(232,3691397142),(233,74962293200720958181728424),(234,71032915140374922225860654),(235,1053956125547126926),(236,23576673127319215200657418),(241,1085491219214500000),(243,573462),(244,1013428677307007133),(245,16174415905),(247,1013423728900579470),(248,58830852251686),(250,94019452526638),(251,97317987409966),(252,8389484623),(253,97318255845422),(257,103915459821614),(258,93469830922286),(260,2147721230),(261,1058449279075696686),(263,8486322022506594091054),(269,623997044324487282064853655598),(271,8486326530504804843567),(272,8523413684433464639535),(276,792727003308638254),(277,1117015859735937056),(280,138548935073852),(281,11409891374),(282,8670987641421523140654),(283,1745010702),(284,1085460978416599086),(285,1022419931294416942),(286,1135043461647253564),(287,1058448728111824942),(288,932338592495231022),(289,1085491215993020462),(291,75564800543959784178630702),(294,71031291808886434852552750),(295,50579682598934),(296,1121523315976249390),(299,1040428280677720110),(300,8597218666330316947502),(305,1058448728715903022),(306,1062978719843835950),(307,71031328720404924974973062),(311,1126002723327918234),(312,432),(315,8892371099300566212654),(317,3948062652267384537114),(319,9224430507025914486830),(320,5111783787106199814665387959042215),(321,76171182126842490523484202),(325,1085494515199189038),(333,1040445324785672238),(334,16846184635),(335,1058448728581586990),(336,3691249690),(338,932338592495321134),(339,132503232192558),(340,13356577748428913426506),(341,1040455770146414638),(342,1121520016166199329),(343,8486434621845811585070),(344,606227),(345,68726658187343),(347,9298240006267967332398),(357,932341891030114350),(362,15053083657681976754216),(365,842267148361449518),(367,1040455772629164078),(368,16711606295),(369,71032878246906565814698030),(371,8670897558982407381038),(372,8265073670418691309601),(375,113809922834465),(378,36573289942131804184068102),(379,9187523502580377682088),(380,1121520016165290017),(381,10201727009),(384,86446682424454196249616416),(385,1135043461244567602),(386,9298280541963685781710),(398,157235464634379),(400,1080967826297389200),(417,1612416773058781282),(419,459420493540491286),(422,1135033557116043343),(452,1139513522344140947),(462,1013430876330262673),(472,1139544860908806301),(475,7969808679346279465096),(479,527426234951974958342899630214),(482,3691249678),(495,13872514559911041753185),(496,428),(516,12987052816778052313120),(517,9187523502580377649304),(521,416),(538,623996741465608851477984886816),(554,1630431723405295658),(589,75264524642109966758838415),(597,13892812833),(599,2147696662),(601,1135035759427666013),(609,753690),(621,12987070844371908952093),(628,4888645093211510583189242364878991),(644,96768433111086),(652,413),(657,93469629595694),(668,238053864243226),(681,1139540460647653546),(712,123708950913169),(714,130307833176253),(717,170427993702438),(722,132503030833198),(733,753738),(735,213856219643910),(740,224851335921670),(742,3449143),(744,3514655),(749,3383583),(764,3547439),(765,17531416866987303042629638),(766,168780672630856),(770,3547447),(773,1126029114626760843),(778,56826413324833400894414988),(783,157233854021646),(784,30830486416546749686562822),(786,8855364996965891448886),(789,128658296438834),(791,3514703),(796,1053968771675086944),(797,3514711),(800,9261351021170822717648),(803,3514715),(809,100616858042521),(813,1121499123834839212),(816,136901479989416),(818,3481959),(821,3416427),(829,68725987016736),(831,68725986951200),(834,203418040737842),(835,3449203),(843,3449191),(861,7181402191),(873,1139513522277163178),(914,1080977166776803345),(936,113648177709826071799431264),(941,9261387053816064991401),(948,9150666051479267770566),(953,3547423),(959,126458401448087),(963,128658296061990),(966,1288082823433101326),(967,1085462629361762350),(974,1085491219751624864),(976,1139513522008596634),(984,1139534414675706009),(997,1117015865104736310),(1008,16779059407),(1009,3416411),(1012,842268247806033966),(1036,9298244509318241452204),(1040,15705161754),(1053,1126029114626662539),(1060,3481963),(1069,1085491220020134095),(1072,13577366650333239574576),(1074,9187491972433707212945),(1078,136904298930380),(1085,15705358435),(1087,1085491219147604166),(1093,13577920662914648899632),(1106,15033663521),(1109,13356005721448725102666),(1114,9298244509318241820880),(1134,73752592536779443454320793),(1140,157233854021658),(1146,1044962122311254216),(1160,157233854021661),(1164,9298244509318241714380),(1167,1842129479904903178),(1195,9187564043226314293448),(1196,23220543499),(1199,1612347497450889295),(1200,23220690973),(1222,9224214310052061986962),(1229,127008760193063),(1234,22951804947),(1236,1121523315976560841),(1238,1135044010866090200),(1240,1135044011470029001),(1249,9224218816401273946282),(1250,138555176919241),(1253,842273746773524627),(1272,1558433493733277729),(1289,9298244509318241714379),(1292,24831746146),(1318,1121528813870399686),(1325,123709890822301),(1356,134702389682331),(1360,23575750664013640577925126),(1370,127008760782983),(1379,128657693171850),(1380,128108541304966),(1382,126458401448070),(1383,139103993340111),(1385,1126029114627170474),(1392,15033565217),(1401,13824811023),(1402,56826413423925238221193362),(1406,16912425048),(1411,16644464807),(1412,1040455772562309254),(1437,1130531065322496166),(1459,621516630368206037593225756806),(1465,1135035757279961163),(1466,1053965468308422745),(1477,12215058455),(1493,13356577678601401155626),(1498,9150666051479267508390),(1502,9298167905233958125594),(1509,10470252679),(1519,842273747646120104),(1532,1139513522210095258),(1537,203416832630834),(1546,563012083009773610),(1549,20804198438),(1557,16711516313),(1560,102814874558598),(1561,100617394946201),(1564,12987070839973862440977),(1585,1085495068646301872),(1599,138544975380512),(1602,157242376847374),(1603,103916399558813),(1608,96768164479022),(1620,29058588710),(1636,139100906021032),(1651,1135030259520807008),(1652,8892389092256384262289),(1656,9298244509318241558704),(1657,1135035756072149085),(1665,22952222745),(1666,1134990677303369817),(1677,10200997911),(1684,842273747645841542),(1691,932356183070220359),(1712,1558384023360995406),(1715,100954161428872561093558286),(1723,96768432914478),(1741,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20d8caf50001 0x272c00041c1846a 0x76e59d80008393 0x20eecbdf0001) (w 0x8ec00041df97f2 0x796664800083c3 0x20f9c7e90001 0x30c400041fd99d2)) (q (w 0x84e1238000840f 0x210ac24d0001 0x82c00042199386 0x87613180008417) (w 0x2111c75b0001 0x321c00042258aa6 0x8be1328000844f 0x211ac23f0001))) (q (q (w 0xa7c000423b8cb6 0x9164c68000847f 0x2123c6d30001 0xec400040c38186) (w 0x94e1578000849b 0x212ac0350bf5 0x9bc000425b856e 0x97e16d800084bb)) (q (w 0x209ac1350001 0x34a400041d583aa 0x3a6074800084c3 0x2131c29d0001) (w 0x3ac000426585c6 0x99e133800081d7 0x200ec01d0001 0xe24000426b85ce)))) (q (q (q (w 0xd601a81ce84df 0x20e7c7a10001 0x8140c240018c2a 0xa1c037803e84f3) (w 0x18143b980f70c3e 0xa3e29c8270807f 0x68214ec0810309 0x23c16580298052)) (q (w 0x1bdc60a86fe853f 0x3e442480c68547 0x1c741ef8714855f 0x146438d86930e32) (w 0xad46738750856b 0x4ec38d85190d26 0x1e63128078856b 0xa0e0e180870505))) (q (q (w 0x702055c0ab002d 0xeda15bc07b0c16 0x33c0d042b987e2 0x1dcc07b861f00de) (w 0x71c0b340cf84e2 0x1bec55085c902d2 0x55402180f101ea 0x1dcc02a815311d2)) (q (w 0x10e28c865104e2 0x15615b81010381 0x9a408a832d0bf9 0x22ac29e83f907e6) (w 0x73437f81031806 0x33c08d86fb0df2 0x94c1b1804302f2 0x35434380f91092))))) (q (q (q (q (w 0x10e09d848704b6 0x11403e82b10069 0x1d043948b730906 0x121c12d87450e76) (w 0xf8431782710ee6 0x762022c0f91092 0x47420e83ef06ca 0x6407b861f0236)) (q (w 0x11433f842b0e4a 0x1e43b9863b0c8e 0x121c12d827107c2 0x9e2021c13b0086) (w 0xc4043816d0532 0x11600787108063 0x1c540b28ae10062 0xc602186f1056a))) (q (q (w 0x9c0d182b90195 0x68414f802d05da 0x1c44129816d028a 0x1c540b28ae1001e) (w 0x10c0ad86f10062 0x121c02a400f8e26 0x96440c402780f6 0xd0c03a402d826a)) (q (w 0xe1c099806f0342 0x21ec38e867f01ee 0xc607c86650e2a 0x10e176806f0341) (w 0x53c09d82530061 0x2b8438986f1001e 0x1c5a007c00f0116 0x1c74388887b0566)))) (q (q (q (w 0x1bc402287148063 0x2e40b0400f801e 0x7040018160808b 0x1bc11a4003808a) (w 0x121c12d81e50412 0x1540c981b280ab 0x81c05d88a50dc6 0x2e413f821504c2)) (q (w 0x8bc043807b001e 0x20ec0754055890e 0xc02a81c1056e 0xe03d800f090e) (w 0x3c022c0450e25 0x16fc0b186ba80ab 0xcbc18e84090562 0x9c43b9800d0e22))) (q (q (w 0xbc00585190ca2 0x2b4004400b807a 0xbc570800a801b 0xc00781bb0e36) (w 0x16438f400380aa 0x154001872b0e62 0x5b40f986608007 0x30e435c400b852a)) (q (w 0x2c28c86510e3a 0x9cc085400b8276 0x77409581a9005f 0x5b40f98185028a) (w 0x1c6202ac0b9052a 0x5b40f9400b8016 0x1f602a8ae080b3 0x5b402f803b1aed)))))) (q (q (q (q (q (w 0xa5c5ba405f836e 0x49c33040c5818a 0x33cc06240cf852a 0xc0a7807d0276) (w 0xd0c07d40c5801e 0x341203ac48300ea 0x3c6087867f052e 0x61c0fb80b719e1)) (q (w 0x394089828d0216 0x9c43b9813302aa 0x70c046826100de 0x3c41c3802100ea) (w 0x2c09d80b9029e 0x247a010c0f90cca 0x130c0e3895902a2 0x19ec33f8397068e))) (q (q (w 0x8439d86bf0856 0x9c41f087730c8e 0x5c02f813b06c6 0x53c03e80c50016) (w 0xe389800f0006 0xcbc24181730069 0xbcc19780d08017 0xc38b87150e22)) (q (w 0x9646314003829e 0x974567825b054e 0x121c03d8087004e 0xc06f87e0801f) (w 0x75c176809a8043 0x16c02b80f90cca 0x27468d40358386 0xd403781570412)))) (q (q (q (w 0xf842e8805b0546 0x4ec0e180030e32 0xfba01ac003001e 0x2b240d740579716) (w 0x66c04781f503f6 0x3c01a83ab0082 0xd609d81270006 0x115202fcd1b0db5)) (q (w 0x3e4424807d8386 0xd6001800f006a 0x17440ab820900bd 0xa4120405f87c2) (w 0x23e12583028053 0x8f4164809b8216 0xc00780350186 0x216c1f88afc813b))) (q (q (w 0xc41d581d3116a 0x27409d802d0102 0xc00780350e36 0xf842e88c84801f) (w 0x1be415186fa8063 0x276055800e806b 0x8fc5e5806b0491 0x83a035c265040a)) (q (w 0xa3c014c2530052 0x2740078113029e 0x3160618002816f 0x31405b8027055d) (w 0x69c04c8bca81a3 0x35dc0da80811a36 0x55403782390a46 0x17440898003095e))))) (q (q (q (q (w 0x27405b80d107c2 0x1104126400f801e 0x63c05d81291532 0x174447486f0813b) (w 0x5240f040b787c2 0xfbc17681a08177 0x36e06d81e881a3 0x1c6438a8c150e39)) (q (w 0x122078c1c300b6 0x3c41d581e303f6 0x3c0a7817b02b6 0x35c17d40498006) (w 0xa40b6815f01e3 0x53c001800f0092 0x35c23781988093 0xce0ad803303d2))) (q (q (w 0x4060ad824303d5 0x1c6401b834d0e41 0x1240a7813b00b6 0xc00781010e36) (w 0xdcc2d080f2801f 0x126075820b006f 0x12403580370139 0x96c19e886d0a02)) (q (w 0x13b4569822f004e 0xc007807b010e 0x1bc0684037890e 0x18ec01a803101ee) (w 0x840e1825307c2 0x1bc0184021806e 0x8601b80210052 0x8409d866b018d)))) (q (q (q (w 0x2da010c0370826 0x7141a040298226 0x26c442d8b670262 0x10c06540358756) (w 0x1bc41f882530062 0x94c09d87e1006a 0x53c0108003001e 0x20429782f6806f)) (q (w 0xfc403e8135005a 0x13a016c02700da 0x3584252830112be 0x2cc0a689ad036e) (w 0x19ac4d8802d01e6 0x3e433283e10ba2 0x1b41f884130fc6 0x9c01880b702a2))) (q (q (w 0xc00780210276 0xbe4010c017006e 0x31a016c003001e 0x40407c8849000a) (w 0x3c010802d004e 0xcbc25940058006 0x1c72007c4c30846 0x1c5c38886df00d2)) (q (w 0x37c07082128043 0xb6164823c804f 0x7d40ab80e50391 0x4ac12f814500de) (w 0x2e40a783e10ba2 0x9c016809b000a 0x9e0a780050172 0x512018c7e10005))))))) (q (q (q (q (q (q (w 0x4ac104803780de 0x9c36f814f0172 0xb40854027800a 0x9c047802d81be) (w 0x9e0a7803101be 0x3f2018c0cf0009 0xa440ac80e3081a 0x39414b81750012)) (q (w 0x2e40a2806f02ae 0x89c1f085d10276 0xc02a80310216 0x140138295029e) (w 0x10c190817c8087 0x15401882950216 0x10e0028027029e 0x10c09e82890549))) (q (q (w 0x9e00280270062 0x9c17c80330955 0x14da013c14f0006 0x4ac0a28ac903f6) (w 0xeac0cd80050172 0x1dfc14640438006 0x1904020885b03ee 0x16940ee80e701be)) (q (w 0x10c0c981d30a6e 0xc1d580050336 0x5042b98a128087 0x4ec00b83ab006a) (w 0x5ac08f40358006 0x10c09d8035011a 0x1400180270756 0x3141574027829e)))) (q (q (q (w 0x2a01ac14f004e 0x1c44197831d0562 0x18bc2e887150e2e 0x2e07c884907c2) (w 0xd4080814f004e 0xd605580278006 0x2409783871115 0x1405c8229045a)) (q (w 0xde01b81548087 0x9c0898043000e 0x146433e83e10ba2 0xd400280b9029e) (w 0x6a400684aa806b 0x1401380b9006a 0x3e442480c5018e 0x104005400d829e))) (q (q (w 0x1744061815500de 0x404013811307c2 0x2e001814f001a 0x44c05c81a9006d) (w 0x53c1f085d1004e 0x3e442480c7000a 0x36001814f0186 0xc00682f91041)) (q (w 0x2c0138113029e 0x5540378176801b 0xa5408983e10ba2 0x2c00681010062) (w 0xe0028003004e 0x18ec1f4813f0f95 0x7d4251400587c2 0x122400282ed03ae))))) (q (q (q (q (w 0x1bc2005c003043a 0x9e36f800d9222 0x2e2c02b899b0509 0x181401386f101ae) (w 0xf8413885d10c76 0x2c10e84890006 0x9c01982ee804f 0x1c5a005c21d0016)) (q (w 0x4ec11e40279756 0x1c72018c21d0592 0xce38b87110162 0x1c6401880c901be) (w 0xc610e800b0386 0x874018802d01cd 0xb409c8016805b 0x91c12e81848063))) (q (q (w 0x2c1c5da403581be 0x53c01684890006 0x136a016c0310466 0x1c7436f87130ca2) (w 0x75a018c61f0bb6 0xde0438c91092e 0xb7c12f80610015 0xb40018195030a)) (q (w 0x2e0438489024e 0x10637f804b0de5 0x8636f81170041 0x1c5c021c1f90e21) (w 0x12e057809e8093 0x12439481a50d89 0x26452d8b8b0126 0x129408480210096)))) (q (q (q (w 0x5c01d812311ea 0x122401680030276 0x1c72005c00b010e 0x61407480df03f2) (w 0x95c13b871104be 0x229457081b70116 0x122400581010e2e 0xb40018087024e)) (q (w 0x229401884348017 0x7401184fd09d2 0x1bc1648185054e 0x1c6c075820b04ba) (w 0xb4145803500f6 0x8c2011c00b0006 0xa2c38d82c9044e 0x10cc12740318006))) (q (q (w 0x1bc407b871d0dbe 0xd4018810a8077 0x2c001802d0516 0x61c02886f08063) (w 0xa9c3c7850900de 0x12e001828b030a 0x17fc0e586850e39 0x61c37880f7050e)) (q (w 0x92c0258061054a 0x12438e404b8e36 0xd4018804b0093 0x2c001802d0516) (w 0x6c02140318046 0x1c5c4528ae10e3a 0x8c018815b0202 0xc005828b006a)))))) (q (q (q (q (q (w 0x6e055800b805a 0x2b4050829b0011 0x1be402386fe8047 0x4ec36f82a10df6) (w 0x44c001871b0046 0x8e0a7801b0016 0x174400581130031 0x53c01183e10c8e)) (q (w 0x64403281848033 0x4bc004402381be 0x194112818f0a5a 0x37c1238023053a) (w 0x8e001829b0516 0xa6c01182070075 0xc00d80190016 0x2c089814f1042))) (q (q (w 0x5742c8815e8033 0xa6c10384aa8047 0x6400d800b0006 0x21405d8218805b) (w 0x28415b822903aa 0xc603d8003015a 0x96c38e80830e35 0x22940ae815f00c6)) (q (w 0x6400d800b0062 0x3741034031805a 0x3c6b040358006 0xf843238113001f) (w 0xb409d8489006a 0x2b82016c00b0062 0x2b411440318202 0x40401888a5036e)))) (q (q (q (w 0x6c0058019005a 0x6613180168017 0x2e00180130015 0x9d404a80970815) (w 0x61403080371856 0xc005812704a2 0x2e2a00dc0870912 0x6c03781331856)) (q (w 0x10200dc00b024e 0x77c0c382711952 0x1224128818500c2 0x2c0938003010e) (w 0x359c367402d8036 0x174431780790f1a 0x5c404383e10506 0x1bc0488c2b00be))) (q (q (w 0xb42518c9105da 0x1840ef812b0036 0x1224128818504be 0x49c001800b010e) (w 0x44405483408037 0x25405280cd0232 0x1840698c2b010a 0x4ac00b803b024a)) (q (w 0x61412f806103be 0x21c244812704a2 0xc00d81fb0016 0x6c01987188037) (w 0x70c12f806103be 0x21c2448251030a 0x6e09380030016 0x128c176813f0081))))) (q (q (q (q (w 0xc09d819f05be 0x592016c0870912 0xc600582f90532 0xb400d87190066) (w 0x9440c281c30276 0xc00580870912 0x2200dc0ab024e 0x6c40c28203011a)) (q (w 0x6c12282630556 0x9b4085402d8006 0x98c15582270067 0x4ec016803b048a) (w 0x1bc2016c01b0006 0x1bd201ac271007e 0x1bec37c86ff003e 0x604037813301ee))) (q (q (w 0x8b40ff8147158e 0x92c02c813b006a 0x122415582270216 0x61c082401f829e) (w 0x2e2c0a381ff0a12 0x7c06b86f114b6 0x89c085824b017e 0x122415589a9030a)) (q (w 0x6c001800b029e 0xea003c02d000e 0xba003c0070276 0x6c016800700c2) (w 0x9141358184800f 0x10200ec07b003a 0x9c4302801f8b36 0x42c1258b09030e)))) (q (q (q (w 0x122415581850292 0x6c001813b003a 0x4ec010401d800e 0x1e0a7801d000e) (w 0xca00ec24b003d 0xa400d800704e6 0x148c00c8ab4800f 0x5b413c4019833e)) (q (w 0xbe4570401f80b2 0x42a00fc00b003e 0x18140c38227003a 0x7c584802104e2) (w 0x4ec0a784890556 0xc00d8019000e 0x191c103800e803b 0x44c0a7801f07c2))) (q (q (w 0x64003813b003a 0x122007c0030036 0x1c007813b0062 0x53c001801b0032) (w 0x271424d8956800f 0x6146cd85a50f1e 0x4ec244821b0446 0x3e001814f002e)) (q (w 0xc1414083ab1779 0x9b40858113040e 0x9cc40c81bf07e2 0xbb40cf800f0306) (w 0x122452681db0436 0x1c256814f002e 0x4c001800b0276 0xfec05340038006)))))))) (q (q (q (q (q (q (w 0x1ae2003c71b0de2 0x306a005c0110b22 0x1c540c680d50b9a 0xb52007c0030de2) (w 0x5418781ad0b92 0x4609081f1042e 0x1c5c35c83af00e9 0x4e038806f15e6)) (q (w 0x560018af30789 0xd1c36f81710e25 0x174403886b9001a 0x8aa006c00307c2) (w 0x18ec1b1871b0016 0x1c41b1800d07c2 0x122c15081510006 0x1bc40078015078a))) (q (q (w 0x4ec0a780488017 0x19fc1ca81c6801b 0x247c06b871318fe 0x1c74104811d0dbe) (w 0x1b341f085d102aa 0x9ea00ac13301da 0x1b7c0b8871301de 0xf84323836312c2)) (q (w 0xc03886b90916 0x1c5c38e8015002f 0x39450c821e802b 0x6606a86870266) (w 0x8343c38d3710c1 0x305400c806f0422 0xaa438a887b0652 0x2e40018719002a)))) (q (q (q (w 0x104c33585190cfa 0x4ca00ac7170e3a 0x5e38e801705c2 0x18ac0f6854d0311) (w 0x87c008824b0476 0x55407280b5023a 0xf842e885610266 0x1c5c38e82710bf2)) (q (w 0x5c38a80130e2a 0xc38b80150a2e 0x35434b814f0172 0x4609d800b001a) (w 0x8f4342804d04a9 0x1b7c0b787b10e3a 0x3b4104811d0d9a 0xd8c38d822b01ea))) (q (q (w 0xf842e88155016a 0x9f406a86870266 0x79c0a884228027 0x7bc08c82ed0652) (w 0xd8c11586b9075a 0x1c403783e10c8e 0xc245814f0026 0x4e008800b001a)) (q (w 0x30c01382110031 0x1c6443d871300a6 0x1a5c38d87170e2a 0x6ec209866b01aa) (w 0x44009814f0006 0x2c00680b90016 0x258468180388027 0xd8c38d871d0456))))) (q (q (q (q (w 0x191c31d813b0916 0x34009801107c2 0x2f40d58128802b 0x1654220819d031e) (w 0x216c10089190c82 0x2b34631853105ca 0xeac0cd8ac9060e 0x540a780b9008a)) (q (w 0x3400580030026 0x1c389400b8022 0x1fc0a480c0800f 0x7441258c2b00f6) (w 0x1bc08640118de2 0xf8432382370846 0x88404481bc8027 0x4c08980110912))) (q (q (w 0x1bc407b81e705da 0x5944528ae1001a 0x59414b800b0006 0x1c06a40118016) (w 0x28422180d8800f 0x9bc174800900ba 0x4dc0b288a515c2 0x3fc21587128013)) (q (w 0x53c38b80090e3a 0x1c6428c869d000e 0x3400580110e36 0x574432815e800f) (w 0x32008c15b055a 0x36a00ac00b0046 0x3437880f702b6 0x5e00380150016)))) (q (q (q (w 0x4b417d83bf11b9 0x296c07283f1075a 0xbf40f383e9004a 0x18ec006815b05da) (w 0x1f8200cc00b07c2 0x6e006800700f6 0x156c1f180730285 0xbf400c8a5b0ab2)) (q (w 0x34008817b02b6 0xe940a540198016 0x6200ec76905ca 0x6c244801d040e) (w 0x2e400380150022 0x1e00b800b001a 0x59414b8017801e 0x28c00b40198016))) (q (q (w 0x2c00c8007001a 0x27c4212839c800f 0x18ec0ad81e907e2 0x5407883e10c8e) (w 0x1e005800d000e 0x561d78d9b1855 0x47408d818b0c41 0xbb418680131836)) (q (w 0x9c4002806d0c0a 0xc37880f706c6 0x7ac0b280150916 0xe0058007001a) (w 0x59445281fd0ca5 0xfa407a82f4800b 0xf8431d81e7134a 0xba403380008027)))))) (q (q (q (w 0xbb407d814b044e 0x6e421784310026 0xf84209864712b2 0x5fc0b288a502b6) (w 0x1c5c004871d0a8e 0x1c6c0018293000a 0x340f583af002a 0x60058165000e)) (q (w 0x1cc6194003801e 0x1610381fd04ce 0xac12581cf0e39 0x1438b86391806) (w 0xa5c38d803d040e 0xc09b80d50d0e 0x22940b280010e2a 0x2c00381eb001a))) (q (w 0x21fc19485ba8003 0x41c0cb8425062a 0x403b879d0022 0x2c0ad81eb075e) (w 0xd000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h107 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1115 82),(R u43 Z2232 43),Z3575⟩,⟨Z323,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2488,Z3830⟩,⟨(R (R Z563 u79 79) u107 107),Z1791,Z2788,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u82 Z907 82),(R Z2008 u119 119),Z3191,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1167,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3651⟩,⟨Z387,(R (R u92 Z1446 92) u96 96),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u45 Z637 45),(R u98 Z1839 98),(R Z2881 u55 55),Z4108⟩,⟨Z963,Z2040,Z3223,Z963⟩⟩,⟨⟨(R u1 Z206 1),(R Z1229 u96 96),Z2371,Z3735⟩,⟨(R u65 Z443 65),(R Z1496 u95 95),(R Z2695 u114 114),Z3913⟩,⟨Z719,(R (R Z1903 u97 97) u109 109),(R (R (R u57 (R Z2935 u41 41) 57) u59 59) u61 61),Z4161⟩,⟨(R u82 Z1012 82),Z2060,Z3318,(R u82 Z1012 82)⟩⟩,⟨⟨Z276,(R (R Z1285 u81 81) u121 121),(R Z2460 u47 47),Z3786⟩,⟨(R Z510 u66 66),(R Z1552 u96 96),Z2736,Z3949⟩,⟨(R u15 Z781 15),Z1955,Z3071,(R u15 Z781 15)⟩,⟨Z1065,(R u98 Z2161 98),Z3464,Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1126,Z2240,Z3593⟩,⟨Z333,(R u92 Z1369 92),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3839⟩,⟨Z572,Z1799,Z2795,Z4060⟩,⟨Z924,Z2013,(R Z3198 u61 61),Z924⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1180 u95 95) u119 119),(R u45 Z2331 45),Z3682⟩,⟨Z401,Z1464,Z2656,Z3883⟩,⟨(R (R Z666 u79 79) u109 109),Z1852,Z2897,Z4113⟩,⟨(R u18 Z971 18),Z2044,(R Z3227 u128 128),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1234 u96 96),(R Z2378 u109 109),Z3741⟩,⟨(R u65 Z450 65),Z1500,Z2700,Z3923⟩,⟨Z723,(R u34 Z1917 34),(R u57 Z2968 57),Z723⟩,⟨Z1038,Z2117,Z3327,Z1038⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1297 18),Z2466,Z3800⟩,⟨(R u15 Z517 15),(R u98 Z1739 98),(R Z2749 u119 119),Z3959⟩,⟨Z792,(R (R Z1979 u47 47) u55 55),(R (R Z3094 u28 28) u59 59),Z792⟩,⟨(R Z1072 u81 81),(R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59),Z3488,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,Z2265,Z3620⟩,⟨(R Z348 u79 79),(R u92 Z1424 92),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨Z613,(R u34 Z1810 34),(R Z2802 u114 114),(R (R Z4067 u32 32) u96 96)⟩,⟨(R Z941 u17 17),Z2020,Z3208,(R Z941 u17 17)⟩⟩,⟨⟨Z184,Z1192,(R u45 Z2337 45),Z3688⟩,⟨Z405,(R (R Z1473 u31 31) u61 61),Z2680,Z3895⟩,⟨Z671,(R u45 Z1867 45),(R (R Z2906 u119 119) u128 128),Z4139⟩,⟨(R u92 (R u82 Z998 82) 92),Z2051,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z231 65),(R u57 Z1251 57),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3758⟩,⟨Z489,Z1533,(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨(R u15 Z735 15),(R u98 Z1937 98),Z3003,(R u15 Z735 15)⟩,⟨(R Z1046 u17 17),(R u98 Z2145 98),Z3337,(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1323 82),Z2476,Z3808⟩,⟨(R u43 (R u15 Z525 15) 43),(R u43 Z1754 43),Z2755,(R (R Z4035 u32 32) u96 96)⟩,⟨Z818,Z1986,(R u92 Z3113 92),Z818⟩,⟨(R u18 Z1083 18),Z2223,Z3525,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),Z2269,Z3639⟩,⟨Z382,(R u92 Z1436 92),Z2636,Z3866⟩,⟨(R u45 Z628 45),(R u98 Z1829 98),Z2870,(R (R Z4075 u32 32) u96 96)⟩,⟨Z952,Z2028,Z3212,Z952⟩⟩,⟨⟨(R Z190 u66 66),Z1215,Z2367,Z3721⟩,⟨(R u1 Z423 1),Z1491,Z2690,(R (R Z3903 u32 32) u96 96)⟩,⟨Z713,Z1881,(R Z2911 u128 128),Z4156⟩,⟨(R u82 Z1008 82),Z2055,(R u63 Z3269 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1264,Z2454,Z3763⟩,⟨Z498,Z1545,Z2731,Z3939⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1944 98),(R (R Z3012 u114 114) u121 121),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1057,(R u98 Z2154 98),Z3458,Z1057⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1331 82),(R Z2484 u128 128),Z3816⟩,⟨Z541,(R u43 Z1766 43),Z2781,Z4045⟩,⟨(R (R Z827 u79 79) u96 96),Z1997,(R u127 Z3154 127),(R (R Z827 u79 79) u96 96)⟩,⟨(R u82 Z1108 82),(R u43 Z2228 43),Z3543,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1119 82),(R u43 Z2233 43),Z3578⟩,⟨Z329,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u57 Z2499 57),Z3831⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1793 u97 97) u107 107),Z2789,Z4053⟩,⟨(R u82 Z910 82),(R Z2009 u119 119),Z3193,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1176 u95 95),(R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61),Z3661⟩,⟨Z395,Z1447,(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R u45 Z638 45),(R u98 Z1840 98),(R Z2882 u55 55),Z4109⟩,⟨(R Z964 u81 81),Z2041,(R Z3224 u128 128),(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1230 u96 96),Z2374,Z3737⟩,⟨(R u65 Z446 65),(R Z1497 u95 95),(R Z2696 u114 114),Z3916⟩,⟨Z720,(R u34 Z1906 34),(R (R (R u57 (R Z2938 u41 41) 57) u59 59) u61 61),Z4163⟩,⟨Z1023,Z2063,Z3321,Z1023⟩⟩,⟨⟨Z277,(R (R Z1286 u81 81) u121 121),Z2462,Z3787⟩,⟨(R Z511 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2745,Z3952⟩,⟨(R u15 Z782 15),Z1958,Z3088,(R u15 Z782 15)⟩,⟨Z1069,(R u98 Z2163 98),Z3465,Z1069⟩⟩⟩,⟨⟨⟨Z88,Z1129,Z2241,Z3596⟩,⟨Z336,(R u92 Z1375 92),Z2594,Z3840⟩,⟨(R u92 Z603 92),(R u34 Z1800 34),Z2799,Z4061⟩,⟨Z934,Z2016,(R Z3199 u61 61),Z934⟩⟩,⟨⟨Z139,(R (R Z1181 u95 95) u119 119),(R u45 Z2332 45),Z3683⟩,⟨Z402,(R (R Z1469 u31 31) u61 61),(R Z2673 u50 50),Z3884⟩,⟨(R (R Z667 u79 79) u109 109),(R u45 Z1854 45),Z2898,Z4135⟩,⟨(R u18 Z974 18),Z2045,(R Z3229 u128 128),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R Z2379 u109 109),Z3742⟩,⟨(R u65 Z452 65),Z1510,Z2706,Z3924⟩,⟨(R u15 Z725 15),(R u34 Z1922 34),(R u57 Z2971 57),(R u15 Z725 15)⟩,⟨Z1039,(R u34 Z2128 34),Z3331,Z1039⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1306 18),Z2468,Z3803⟩,⟨(R u15 Z518 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2750 u119 119),Z3960⟩,⟨(R Z803 u32 32),(R (R Z1982 u47 47) u55 55),(R (R Z3096 u28 28) u59 59),(R Z803 u32 32)⟩,⟨(R Z1074 u81 81),(R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59),Z3495,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u55 55),Z2266,Z3632⟩,⟨(R Z350 u79 79),(R u92 Z1428 92),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z618,(R u98 Z1826 98),(R Z2804 u114 114),(R (R Z4070 u32 32) u96 96)⟩,⟨Z948,Z2021,Z3209,Z948⟩⟩,⟨⟨Z185,Z1211,(R u45 Z2339 45),Z3716⟩,⟨Z406,Z1478,Z2681,Z3896⟩,⟨Z694,Z1868,(R (R Z2907 u119 119) u128 128),Z4140⟩,⟨(R u82 Z999 82),Z2052,(R u63 Z3265 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u57 Z1254 57),Z2435,Z3759⟩,⟨Z491,Z1534,(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1938 98),Z3004,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1051,(R u98 Z2148 98),Z3339,Z1051⟩⟩,⟨⟨(R u15 Z309 15),(R u92 (R u82 Z1325 82) 92),Z2479,Z3809⟩,⟨(R u15 Z529 15),(R u43 Z1763 43),Z2757,Z4038⟩,⟨Z821,Z1988,(R u92 Z3117 92),Z821⟩,⟨(R u18 Z1094 18),(R u43 Z2224 43),Z3539,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,(R Z2273 u107 107),Z3641⟩,⟨Z383,(R u92 Z1440 92),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1836 98),Z2873,(R (R Z4077 u32 32) u96 96)⟩,⟨Z960,Z2029,Z3220,Z960⟩⟩,⟨⟨(R Z191 u66 66),Z1218,Z2368,Z3722⟩,⟨(R u65 Z434 65),Z1493,Z2691,Z3906⟩,⟨Z715,Z1882,(R u57 Z2921 57),Z4157⟩,⟨(R u82 Z1009 82),Z2056,(R u63 Z3270 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1267,(R Z2457 u47 47),Z3769⟩,⟨Z504,Z1546,Z2732,Z3944⟩,⟨Z777,(R u98 Z1948 98),(R (R Z3013 u114 114) u121 121),Z777⟩,⟨Z1058,(R u98 Z2157 98),Z3460,Z1058⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1332 82),(R Z2485 u128 128),Z3823⟩,⟨Z546,(R Z1769 u33 33),Z2782,Z4046⟩,⟨(R (R Z828 u79 79) u96 96),Z1999,(R u127 Z3165 127),(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1109 82),(R u43 Z2229 43),Z3559,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1120 82),Z2235,Z3579⟩,⟨Z330,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3835⟩,⟨Z565,(R (R Z1794 u97 97) u107 107),Z2793,Z4056⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2010 u119 119),Z3194,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1177 u95 95) u119 119),Z2329,Z3670⟩,⟨Z399,Z1452,Z2647,Z3881⟩,⟨Z650,(R u98 Z1841 98),(R Z2883 u55 55),Z4110⟩,⟨(R Z966 u81 81),Z2042,(R Z3225 u128 128),(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1232 u96 96),Z2375,Z3738⟩,⟨(R u65 Z447 65),Z1498,(R Z2697 u114 114),Z3917⟩,⟨Z721,(R u34 Z1910 34),Z2965,Z4164⟩,⟨Z1027,(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3323,Z1027⟩⟩,⟨⟨Z287,Z1288,Z2463,Z3789⟩,⟨Z512,(R u98 Z1735 98),(R Z2747 u119 119),Z3955⟩,⟨(R u15 Z784 15),Z1962,(R Z3092 u59 59),(R u15 Z784 15)⟩,⟨(R Z1070 u81 81),Z2166,Z3467,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1132,Z2261,Z3603⟩,⟨Z342,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨(R u92 Z605 92),(R u34 Z1801 34),(R Z2800 u114 114),Z4063⟩,⟨Z935,Z2017,(R Z3200 u61 61),Z935⟩⟩,⟨⟨Z172,Z1182,(R u45 Z2333 45),Z3684⟩,⟨Z403,(R (R Z1470 u31 31) u61 61),Z2678,Z3885⟩,⟨(R (R Z668 u79 79) u109 109),(R u45 Z1860 45),Z2901,Z4136⟩,⟨(R u18 Z983 18),Z2046,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u57 Z1242 57),(R Z2380 u109 109),Z3745⟩,⟨Z455,(R Z1526 u32 32),Z2707,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u15 Z726 15),(R u98 Z1932 98),(R u57 Z2972 57),(R u15 Z726 15)⟩,⟨Z1043,(R u34 Z2131 34),Z3333,Z1043⟩⟩,⟨⟨(R Z298 u66 66),(R u92 (R u82 Z1316 82) 92),Z2470,Z3805⟩,⟨(R u43 (R u15 Z519 15) 43),Z1746,(R Z2752 u119 119),(R (R Z4019 u32 32) u96 96)⟩,⟨Z814,(R (R Z1983 u47 47) u55 55),Z3111,Z814⟩,⟨Z1076,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3505,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1153 u31 31) u55 55),Z2267,Z3633⟩,⟨(R Z351 u79 79),(R u92 Z1429 92),Z2624,Z3860⟩,⟨(R u15 Z621 15),(R u98 Z1827 98),(R Z2805 u114 114),(R (R Z4073 u32 32) u96 96)⟩,⟨Z950,Z2025,Z3210,Z950⟩⟩,⟨⟨Z186,Z1212,Z2345,Z3718⟩,⟨(R u1 Z417 1),Z1482,Z2682,Z3901⟩,⟨Z701,(R u45 Z1872 45),(R (R Z2909 u119 119) u128 128),Z4153⟩,⟨(R u82 Z1000 82),Z2053,(R u63 Z3266 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1256 u17 17),Z2447,Z3760⟩,⟨Z492,Z1535,(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1942 98),Z3007,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1052,(R u98 Z2151 98),Z3341,Z1052⟩⟩,⟨⟨Z310,(R u92 (R u82 Z1328 82) 92),(R Z2482 u128 128),Z3810⟩,⟨(R u43 (R u15 Z530 15) 43),(R u43 Z1764 43),(R Z2776 u50 50),Z4041⟩,⟨(R (R Z824 u79 79) u96 96),Z1991,(R (R Z3118 u123 123) u128 128),(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1103 82),(R u43 Z2226 43),Z3540,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1158,(R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61),Z3642⟩,⟨Z384,(R (R u92 Z1441 92) u96 96),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1837 98),Z2879,(R (R Z4078 u32 32) u96 96)⟩,⟨Z961,Z2031,Z3221,Z961⟩⟩,⟨⟨Z194,Z1224,Z2369,Z3724⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),Z2692,Z3909⟩,⟨Z716,Z1894,(R (R (R u57 (R Z2933 u41 41) 57) u59 59) u61 61),Z4158⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2057,(R u63 Z3272 63),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z244,Z1273,(R Z2458 u47 47),Z3773⟩,⟨(R Z506 u66 66),(R Z1547 u96 96),Z2733,Z3945⟩,⟨(R u15 Z778 15),(R u98 Z1949 98),(R (R Z3015 u114 114) u121 121),(R u15 Z778 15)⟩,⟨Z1063,(R u98 Z2158 98),Z3462,Z1063⟩⟩,⟨⟨(R u15 Z318 15),Z1341,(R Z2486 u128 128),Z3826⟩,⟨(R (R Z560 u79 79) u107 107),Z1778,Z2783,Z4048⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2005 u119 119),(R (R Z3175 u109 109) u121 121),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1113 82),(R u43 Z2230 43),Z3561,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1121 82),Z2236,Z3591⟩,⟨Z332,(R (R Z1367 u31 31) u59 59),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3837⟩,⟨Z569,(R (R Z1796 u97 97) u107 107),Z2794,Z4059⟩,⟨Z917,Z2011,Z3196,Z917⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1179 u95 95) u119 119),(R u45 Z2330 45),Z3680⟩,⟨Z400,Z1455,Z2652,Z3882⟩,⟨Z652,Z1850,(R Z2884 u55 55),Z4112⟩,⟨(R Z967 u81 81),Z2043,(R Z3226 u128 128),(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1233 u96 96),(R Z2377 u109 109),Z3739⟩,⟨(R u65 Z449 65),(R Z1499 u95 95),(R Z2699 u114 114),Z3918⟩,⟨Z722,(R u34 Z1916 34),(R u57 Z2966 57),Z4167⟩,⟨Z1032,(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3325,Z1032⟩⟩,⟨⟨Z288,(R u18 Z1293 18),Z2465,Z3791⟩,⟨(R u15 Z513 15),(R u98 Z1736 98),(R Z2748 u119 119),Z3956⟩,⟨(R u15 Z786 15),Z1971,(R (R Z3093 u28 28) u59 59),(R u15 Z786 15)⟩,⟨(R Z1071 u81 81),(R u43 Z2179 43),Z3472,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1135,Z2262,Z3613⟩,⟨Z345,(R u92 Z1423 92),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u92 Z608 92),(R u34 Z1802 34),(R Z2801 u114 114),Z4064⟩,⟨Z936,Z2019,(R Z3201 u61 61),Z936⟩⟩,⟨⟨Z174,Z1189,(R u45 Z2335 45),Z3686⟩,⟨Z404,(R (R Z1471 u31 31) u61 61),Z2679,Z3886⟩,⟨(R (R Z670 u79 79) u109 109),(R u45 Z1866 45),Z2904,Z4137⟩,⟨(R u82 Z997 82),Z2047,(R u127 Z3255 127),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u57 Z1248 57),(R u127 Z2416 127),Z3756⟩,⟨Z486,Z1532,Z2710,Z3928⟩,⟨(R u15 Z729 15),(R u98 Z1936 98),(R Z2991 u50 50),(R u15 Z729 15)⟩,⟨(R Z1044 u17 17),(R u34 Z2134 34),Z3335,(R Z1044 u17 17)⟩⟩,⟨⟨Z300,(R u82 Z1319 82),Z2472,Z3806⟩,⟨(R u43 Z522 43),(R u43 Z1751 43),Z2753,Z4034⟩,⟨Z816,(R (R Z1984 u47 47) u55 55),(R u92 Z3112 92),Z816⟩,⟨(R u18 Z1081 18),(R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59),Z3524,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),Z2268,Z3635⟩,⟨(R Z352 u79 79),(R u92 Z1430 92),Z2630,Z3861⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1828 98),Z2859,(R (R Z4074 u32 32) u96 96)⟩,⟨Z951,Z2026,Z3211,Z951⟩⟩,⟨⟨(R Z188 u66 66),Z1214,Z2355,Z3719⟩,⟨(R u1 Z420 1),Z1490,Z2683,Z3902⟩,⟨Z706,(R Z1875 u33 33),(R (R Z2910 u119 119) u128 128),Z4154⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2054,(R u63 Z3267 63),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),Z1262,Z2448,Z3762⟩,⟨Z497,Z1536,(R (R Z2726 u55 55) u61 61),Z3938⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1943 98),Z3010,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1053,(R u98 Z2152 98),Z3385,Z1053⟩⟩,⟨⟨(R u15 Z314 15),(R u92 (R u82 Z1329 82) 92),Z2483,Z3813⟩,⟨(R u43 (R u15 Z531 15) 43),Z1765,(R Z2779 u50 50),Z4044⟩,⟨(R (R Z826 u79 79) u96 96),Z1993,(R u127 Z3152 127),(R (R Z826 u79 79) u96 96)⟩,⟨(R u82 Z1107 82),(R u43 Z2227 43),Z3542,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1161,(R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61),Z3644⟩,⟨Z386,(R (R u92 Z1442 92) u96 96),(R Z2643 u119 119),Z3874⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1838 98),(R Z2880 u55 55),Z4105⟩,⟨Z962,Z2039,Z3222,Z962⟩⟩,⟨⟨(R u1 Z205 1),Z1227,Z2370,Z3733⟩,⟨(R u65 Z440 65),(R Z1495 u95 95),(R Z2694 u114 114),Z3912⟩,⟨Z718,(R (R Z1900 u97 97) u109 109),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4160⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2059,Z3317,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z275,(R (R Z1283 u81 81) u121 121),(R Z2459 u47 47),Z3774⟩,⟨(R Z509 u66 66),(R Z1548 u96 96),Z2735,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u15 Z779 15),(R u98 Z1950 98),(R (R Z3016 u114 114) u121 121),(R u15 Z779 15)⟩,⟨Z1064,(R u98 Z2160 98),Z3463,Z1064⟩⟩,⟨⟨(R u15 Z320 15),Z1355,(R Z2487 u128 128),Z3829⟩,⟨(R (R Z561 u79 79) u107 107),Z1779,Z2787,Z4049⟩,⟨(R u82 Z906 82),(R Z2007 u119 119),Z3177,(R u82 Z906 82)⟩,⟨(R u82 Z1114 82),(R u43 Z2231 43),Z3574,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
