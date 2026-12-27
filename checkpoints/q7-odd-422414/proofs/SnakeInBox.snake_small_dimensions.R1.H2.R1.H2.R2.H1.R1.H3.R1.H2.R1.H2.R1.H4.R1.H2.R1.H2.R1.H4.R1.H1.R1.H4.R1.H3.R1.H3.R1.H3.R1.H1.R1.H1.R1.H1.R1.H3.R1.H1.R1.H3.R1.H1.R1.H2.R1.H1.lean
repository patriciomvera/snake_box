import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469810204) (lf 90119) (lf 90119)) (lf 12416589993) (lf 13893197963) (lf 7852548147)) (node (node (lf 3154239495) (lf 131953878499386) (lf 3154239495) (lf 3154239495)) (lf 96218677297294) (lf 5839151123) (lf 8657969249)) (node (lf 5838921751) (lf 12282388647) (lf 123709622395033) (lf 3375425)) (node (lf 2214797329) (lf 1135011022027194524) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 1695823) (lf 1135043461982748852)) (node (node (lf 114908697059469) (lf 131955220676686) (lf 114908697059469) (lf 114908697059469)) (lf 132503030849709) (lf 14295916693) (lf 3178765)) (node (lf 101715631349911) (lf 101717107974297) (lf 53332555702301) (lf 3342663)) (node (lf 123156108116120) (lf 1679561) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 1712209) (lf 13872528070710125199416)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 14430134423) (lf 3309861)) (node (lf 102814874558611) (lf 103916399648939) (lf 123709622460577) (lf 3211609)) (node (lf 1482915) (lf 118210990497927) (lf 139104396091627) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 26941189349415) (lf 132506252353743) (lf 139104664527037)) (node (node (lf 99516071190675) (lf 131957099724906) (lf 99516071190675) (lf 99516071190675)) (lf 16443154611) (lf 66526426767385) (lf 3277107)) (node (lf 846763051944411276) (lf 68723570860061) (lf 1908965) (lf 3178857)) (node (lf 100616656707719) (lf 15638012103) (lf 62129454063665) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 1679437) (lf 203417436438578)) (node (node (lf 113809185431691) (lf 14362001475) (lf 113809185431691) (lf 113809185431691)) (lf 3288719401) (lf 14430134419) (lf 3187075)) (node (lf 118207768879239) (lf 3825655861) (lf 9150593986187843240088) (lf 3506497)) (node (lf 794657) (lf 1441184869865881632) (lf 136905372803241) (lf 3391859))) (node (node (node (lf 10134610055) (lf 1335397) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 100948774286038799349235726) (lf 2039991)) (node (node (lf 114910844559501) (lf 14362124374) (lf 114910844559501) (lf 114910844559501)) (lf 132503030833297) (lf 1098997070630109332) (lf 3293467)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 6510338135) (lf 3359055)) (node (lf 319523) (lf 1876173) (lf 129207784521898) (lf 3359103))) (node (node (node (lf 900812294652559497) (lf 117659421818926) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315365933) (lf 53331750412305) (lf 16712114361)) (node (node (lf 10134659219) (lf 15704342629) (lf 10134659219) (lf 10134659219)) (lf 819754100241744018) (lf 66526426882133) (lf 3309863)) (node (lf 12550643867) (lf 846779546229620890) (lf 15101198496) (lf 3342685)) (node (lf 1482925) (lf 1035945575865450695) (lf 139104127639725) (lf 15369109520))) (node (node (node (lf 95118293082253) (lf 15436529718) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 123709085556881) (lf 16980476092)) (node (node (lf 954862087250813074) (lf 138554572243056) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058197) (lf 136903762043093) (lf 3473719)) (node (lf 1812127759) (lf 8389107757) (lf 128108608643239) (lf 3342697)) (node (lf 6715398561535624495238) (lf 14027399305) (lf 13577380161131920359472) (lf 131951596797976)))) (node (node (node (node (lf 89070240874630) (lf 11678277678) (lf 89070240874630) (lf 89070240874630)) (lf 58827026571307) (lf 5436448781) (lf 8121131093)) (node (node (lf 113811198697611) (lf 16643981379) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 6241820755) (lf 3326211)) (node (lf 963870386017198226) (lf 66524279136297) (lf 1720522) (lf 3195205)) (node (lf 53328528744465) (lf 1441222253261226016) (lf 9150666052578913616040) (lf 3342709))) (node (node (node (lf 13355901063) (lf 15704342563) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 114912858300615) (lf 136354878636214)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 12617996333166656897094) (lf 3440927)) (node (lf 7969822190145161560200) (lf 33539064487979) (lf 778327) (lf 3162451)) (node (lf 1368227) (lf 47834058006599) (lf 62129722712109) (lf 3473791))) (node (node (node (lf 5033287691) (lf 15436464174) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 53331750363153) (lf 1121530463204868280)) (node (node (lf 10403111059) (lf 16643981413) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 66526426882121) (lf 3359023)) (node (lf 1286173) (lf 102816283967642) (lf 13060772240729089523746) (lf 3440993)) (node (lf 1368103) (lf 5436416071) (lf 9298240007368016167116) (lf 136349106503696))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 132505178546321) (lf 25636634718)) (node (lf 1677910023) (lf 1499191) (lf 123709622509721) (lf 3359035)) (node (lf 1288081172622163990) (lf 139100906021045) (lf 15504007367) (lf 3457387)) (node (lf 3288670247) (lf 8560262142083443769480) (lf 132507057660081) (lf 10940022812)))) (node (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 13758980237) (lf 139104933028021)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 5973385237) (lf 3482023)) (node (lf 84628054252200188107210772) (lf 3825541145) (lf 14094516378) (lf 3342661)) (node (lf 123705863938201) (lf 811075) (lf 1630362445917470762) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 16643981347) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 936862535504150670) (lf 66528305946681)) (node (node (lf 1204243) (lf 15369764960) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 119311441748167) (lf 3178789)) (node (lf 3959660571) (lf 1414163272303001642) (lf 106390194929471084095537232) (lf 3359063)) (node (lf 368681) (lf 12027664485213765386246) (lf 68727060930605) (lf 85771570872336))) (node (node (node (lf 10403045515) (lf 138550143057966) (lf 10403045515) (lf 10403045515)) (lf 12684992653) (lf 114912858316945) (lf 14020102025498824900700)) (node (node (lf 14161240211) (lf 15705358442) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 66526426865689) (lf 3506479)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 860261) (lf 3162467)) (node (lf 10846928731713944436742) (lf 7047094345) (lf 1974385) (lf 95667712540696))) (node (node (node (lf 5301739535) (lf 12483076154) (lf 5301739535) (lf 5301739535)) (lf 96768768688294) (lf 8855378520966094717072) (lf 1056893)) (node (lf 3691175955) (lf 1396146674501828646) (lf 136904298930389) (lf 3506491)) (node (lf 1318945) (lf 139100905971869) (lf 66528037642313) (lf 3285391)) (node (lf 7046897705) (lf 12175328511995280900106) (lf 132506990543024) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369207836) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 129206509461643) (lf 7852417075)) (node (node (lf 5301723143) (lf 136351925076026) (lf 5301723143) (lf 5301723143)) (lf 1450033) (lf 12470386349580669698066) (lf 1056881)) (node (lf 100615582834835) (lf 12282290327) (lf 136904298930329) (lf 3408193)) (node (lf 270361) (lf 4094107697) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 129204361732267) (lf 44535523106831) (lf 1117027413064843444)) (node (node (lf 97317584773263) (lf 136353267253326) (lf 97317584773263) (lf 97317584773263)) (lf 97318524493969) (lf 16443449557) (lf 3457297)) (node (lf 119307280490633) (lf 136901614297269) (lf 68725987057693) (lf 3244363)) (node (lf 123156108116112) (lf 1745097) (lf 129758144512202) (lf 3375485))) (node (node (node (lf 110512261243017) (lf 102266258800686) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 53331750412365) (lf 13872528070710125068344)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 972895731106496662) (lf 3326245)) (node (lf 10537361555) (lf 103916399648923) (lf 15101264080) (lf 3178845)) (node (lf 1417385) (lf 127008023109831) (lf 132507057873101) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 123157516910646) (lf 13624500363) (lf 13624500363)) (lf 26941189349391) (lf 123709085573265) (lf 16980541676)) (node (node (lf 117110136283283) (lf 136355146301546) (lf 117110136283283) (lf 117110136283283)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 846764701413179532) (lf 4094074909) (lf 1941733) (lf 3211625)) (node (lf 100617059360903) (lf 13490512009) (lf 13577380161132188991568) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 6241755211) (lf 203416228479026)) (node (node (lf 96216999387271) (lf 1884227) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 117661972979858) (lf 3195139)) (node (lf 118209782161559) (lf 3825655849) (lf 9150562459341049888920) (lf 3522881)) (node (lf 2214830105) (lf 1441222253529727024) (lf 132506789159081) (lf 3424627))) (node (node (node (lf 11208351879) (lf 1876131) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 12322848423588720623630) (lf 1892567)) (node (node (lf 114910844690577) (lf 15369683030) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 1761367) (lf 3490077)) (node (lf 7969822190145161576596) (lf 1116994424628740264) (lf 6510338127) (lf 3457359)) (node (lf 352291) (lf 1876181) (lf 1941613) (lf 3383707))) (node (node (node (lf 1138699) (lf 123156980039726) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 62127843434513) (lf 16712016089)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 837768498751226002) (lf 53332287348809) (lf 3162411)) (node (lf 12550627475) (lf 103366643826858) (lf 123709555343520) (lf 3318163)) (node (lf 1876141) (lf 963883583378350214) (lf 139104396091597) (lf 15436218384))) (node (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417102) (lf 132505178579089) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 138555109113976) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443220149) (lf 119311441764505) (lf 3506487)) (node (lf 6375563287) (lf 8389107741) (lf 15638257863) (lf 3359083)) (node (lf 8486285992611741450374) (lf 15638143177) (lf 111225898279994892218925104) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 7315628109) (lf 8121131061)) (node (node (lf 113811198697607) (lf 16912449603) (lf 113811198697607) (lf 113811198697607)) (lf 3288702993) (lf 7852433491) (lf 3350935)) (node (lf 963870386017198214) (lf 66524279136281) (lf 14094516378) (lf 3227973)) (node (lf 6509830169) (lf 581699) (lf 1925227) (lf 3252619))) (node (node (node (lf 13356032135) (lf 15704809578) (lf 13356032135) (lf 13356032135)) (lf 8633913991695816810658) (lf 114912858300559) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 136353804124246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284441139) (lf 12617996333166656897046) (lf 3473695)) (node (lf 1269787) (lf 33539064487963) (lf 778319) (lf 3277139)) (node (lf 1400995) (lf 43435608825863) (lf 68726792478797) (lf 3506559))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 62128917192721) (lf 2072701)) (node (node (lf 12013723795) (lf 16644874360) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 66526426882073) (lf 3408175)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 126459139874978) (lf 3490145)) (node (lf 30239724216359) (lf 5973286983) (lf 8855504637150434525356) (lf 138548129792016))) (node (node (node (lf 1140973579) (lf 113262180548666) (lf 1140973579) (lf 1140973579)) (lf 97318524510351) (lf 132506252353681) (lf 8658067577)) (node (lf 3691192343) (lf 31339772796951) (lf 136903762043081) (lf 3391803)) (node (lf 1288081172622163982) (lf 103916399599773) (lf 15503777959) (lf 3244397)) (node (lf 3825541159) (lf 1663051) (lf 132506789224625) (lf 95667980976156)))) (node (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 15906513101) (lf 136905641074869)) (node (node (lf 82209907429036952849072140) (lf 15369617486) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7583703057) (lf 7852499029) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 8120639529) (lf 68725987057749) (lf 3162439)) (node (lf 123705863938193) (lf 630857) (lf 1630362445917274154) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 16644333688) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 114363102478478) (lf 70926620893241)) (node (node (lf 1812111379) (lf 15436873824) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 14564384979) (lf 3195173)) (node (lf 3959644179) (lf 1414163272303001626) (lf 106390194929471084095537184) (lf 3424599)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 110016382146554406048989228) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (lf 15906349229) (lf 123709085573321) (lf 14020102025498824900668)) (node (node (lf 14161436819) (lf 16108011632) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 66526963769417) (lf 3522863)) (node (lf 720662262378037388) (lf 8389107771) (lf 893029) (lf 3260771)) (node (lf 100617059377319) (lf 7047159881) (lf 62129722695761) (lf 100065759117336))) (node (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 8658034801)) (node (lf 5838659603) (lf 1396146674501828630) (lf 123709622493337) (lf 3522875)) (node (lf 2214830105) (lf 139100905906333) (lf 66528037642281) (lf 3375473)) (node (lf 11879653543) (lf 13893214411) (lf 132506722107568) (lf 113260167282716))))) (node (node (node (node (node (lf 1138823) (lf 15436316700) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 15772246155) (lf 203417436569682)) (node (node (lf 5301985295) (lf 138550948364346) (lf 5301985295) (lf 5301985295)) (lf 3288719405) (lf 14430150867) (lf 1056865)) (node (lf 118207768879251) (lf 828762948696850582) (lf 136903761928345) (lf 3440961)) (node (lf 270353) (lf 4094107681) (lf 132506789404841) (lf 3539313))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 43435743043599) (lf 2040039)) (node (node (lf 114910844559503) (lf 138552290541646) (lf 114910844559503) (lf 114910844559503)) (lf 132503030849705) (lf 14564368533) (lf 3522841)) (node (lf 119309428007061) (lf 101717107875993) (lf 12839366271999003951132) (lf 3293515)) (node (lf 123156108083344) (lf 1876169) (lf 129758144512170) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 11677491246) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702989) (lf 53331750412361) (lf 13872528070709319761976)) (node (node (lf 5570256915) (lf 1884261) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 1777753) (lf 3162407)) (node (lf 102814874558603) (lf 103916399583387) (lf 123709555343520) (lf 3244381)) (node (lf 1482921) (lf 118211393151111) (lf 132507057873069) (lf 117657408552976))) (node (node (node (lf 9887797121271134789642) (lf 12214640694) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189316623) (lf 132505178595473) (lf 139104597409980)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 103972048137830297449857048) (lf 3408183)) (node (lf 2214813719) (lf 8389107765) (lf 2007269) (lf 3260777)) (node (lf 127005875364007) (lf 14564335817) (lf 13577380161132188991536) (lf 15436283928)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 7315497035) (lf 2007157)) (node (node (lf 113809185431687) (lf 15704342595) (lf 113809185431687) (lf 113809185431687)) (lf 3288719377) (lf 1744981) (lf 3227907)) (node (lf 819738705199775878) (lf 3825655833) (lf 9150593986187843141784) (lf 3547567)) (node (lf 2214830097) (lf 1441222253529727008) (lf 8855486620552901755048) (lf 3473779))) (node (node (node (lf 13355835527) (lf 1884195) (lf 13355835527) (lf 13355835527)) (lf 129204361715851) (lf 12322848423588720590862) (lf 1892535)) (node (node (lf 6493974569610265067656) (lf 15436791894) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 797232803100295312) (lf 48934106587207) (lf 3359007)) (node (lf 7969822186296669536392) (lf 1116994424494424216) (lf 794719) (lf 3490127)) (node (lf 417827) (lf 125358554317000) (lf 68727060930667) (lf 3408255))) (node (node (node (lf 1812062219) (lf 11677769774) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 62128917192781) (lf 16712016057)) (node (node (lf 12013707411) (lf 16107044965) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 66526963769431) (lf 3244331)) (node (lf 12550627467) (lf 103366643826842) (lf 123709555343520) (lf 3375457)) (node (lf 1876149) (lf 1035945575462789254) (lf 139104396091565) (lf 128652524994576))) (node (node (node (lf 918828891648401546) (lf 131953610063926) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899384334) (lf 132506252353737) (lf 139104597409980)) (node (lf 1237015) (lf 16443154581) (lf 123709622509769) (lf 3522871)) (node (lf 6375530511) (lf 95509714816837451367415836) (lf 15638257831) (lf 3391851)) (node (lf 8486322021408760414342) (lf 14564270217) (lf 132507057856721) (lf 138548666662936)))) (node (node (node (node (lf 1006706695) (lf 12215148598) (lf 1006706695) (lf 1006706695)) (lf 32438747488267) (lf 14027432139) (lf 112434676557187076642734132)) (node (node (lf 783705509597364358) (lf 117661569302606) (lf 783705509597364358) (lf 783705509597364358)) (lf 7583703085) (lf 6241853525) (lf 3416479)) (node (lf 963870385950048390) (lf 3825639449) (lf 1720474) (lf 3260741)) (node (lf 6509830161) (lf 614467) (lf 58830516477995) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 16107044899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 114912858267791) (lf 66528306077785)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 12617996333166656798742) (lf 3490079)) (node (lf 1946378259) (lf 33539064422427) (lf 1843297) (lf 3293523)) (node (lf 1466531) (lf 47834057990151) (lf 68726792478765) (lf 3539327))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 123709085573325) (lf 68727329366077)) (node (node (lf 14161207443) (lf 16912449637) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 66526963769429) (lf 3440943)) (node (lf 85837127663781805736280076) (lf 4094124085) (lf 128658163130530) (lf 3514795)) (node (lf 30239724199943) (lf 7047028807) (lf 9298226494919463764140) (lf 85772107743256))) (node (node (node (lf 1140973575) (lf 117660227125306) (lf 1140973575) (lf 1140973575)) (lf 97318524477583) (lf 8855446076609906966728) (lf 8658067569)) (node (lf 5838675991) (lf 31339772698647) (lf 119311441666201) (lf 3440955)) (node (lf 1288081172622131214) (lf 139100906021037) (lf 1044962122311188646) (lf 3309933)) (node (lf 3825606697) (lf 58829174300683) (lf 132506990739664) (lf 100066027552796)))) (node (node (node (node (lf 2617434119) (lf 13825064995) (lf 2617434119) (lf 2617434119)) (lf 90068884478223274941366282) (lf 14027432077) (lf 139104664330421)) (node (node (lf 79724190736521) (lf 15436726350) (lf 79724190736521) (lf 79724190736521)) (lf 91882494582086001678942224) (lf 14564368595) (lf 3547567)) (node (lf 88520954929301) (lf 8120639513) (lf 53332555767837) (lf 3211591)) (node (lf 123705863905425) (lf 696393) (lf 1630361895557480490) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 114363102445710) (lf 66527500640313)) (node (node (lf 1812127763) (lf 128657893703776) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 14430134471) (lf 3227941)) (node (lf 3959644171) (lf 1414163272302936090) (lf 106390194929471084095471648) (lf 3490135)) (node (lf 1384611) (lf 127007486189767) (lf 110016824868412175078228012) (lf 95667175669776))) (node (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (lf 15906218125) (lf 132505178595529) (lf 14020102025498824769596)) (node (node (lf 7748434236364146507923) (lf 16644882552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 53332287234073) (lf 3211569)) (node (lf 846764701413228692) (lf 33539064504349) (lf 958565) (lf 3309923)) (node (lf 96218610196615) (lf 14027399367) (lf 62129722695729) (lf 102264782405656))) (node (node (node (lf 3154239499) (lf 15436562490) (lf 3154239499) (lf 3154239499)) (lf 96768768688270) (lf 1728595) (lf 8658034785)) (node (lf 3691175943) (lf 1396146674501730326) (lf 136903762026649) (lf 3277117)) (node (lf 2214830097) (lf 851282596235411612) (lf 13282160193960214593576) (lf 3408241)) (node (lf 12416524455) (lf 15772262603) (lf 1085497268139327664) (lf 117658213859356))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 1053955576194228362) (lf 203417436569650)) (node (node (lf 96216999387275) (lf 13825065027) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688749) (lf 14295916691) (lf 3162371)) (node (lf 100615582834823) (lf 1515577) (lf 9150593986187843240136) (lf 3473729)) (node (lf 6509830161) (lf 3825606689) (lf 136905372803273) (lf 3359091))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 12322848423588720623686) (lf 2040023)) (node (node (lf 114908697043081) (lf 123159664394326) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849681) (lf 16443416725) (lf 3244315)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 12839492372788570325020) (lf 3342667)) (node (lf 1335331) (lf 1745101) (lf 129758144315562) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 113261375242286) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 62128917192783) (lf 16712114393)) (node (node (lf 5570453523) (lf 1884389) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 53332287348821) (lf 3211559)) (node (lf 10537361547) (lf 102816351084699) (lf 15101264032) (lf 3277149)) (node (lf 1876137) (lf 127007486173319) (lf 139104127639757) (lf 123154966773776))) (node (node (node (lf 86321394720907) (lf 15369420854) (lf 86321394720907) (lf 86321394720907)) (lf 25841409253391) (lf 132506252353741) (lf 16980541628)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 123709622509781) (lf 3424567)) (node (lf 2214780943) (lf 4094009373) (lf 15638257891) (lf 3309929)) (node (lf 127005338427527) (lf 15638077641) (lf 13577380161132188794928) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 6241787981) (lf 8389599349)) (node (node (lf 113811198713999) (lf 16107044931) (lf 113811198713999) (lf 113811198713999)) (lf 7583703087) (lf 5973385299) (lf 3293443)) (node (lf 963853893275631750) (lf 8120639543) (lf 14161633435) (lf 3178821)) (node (lf 6509830173) (lf 1441222253529661472) (lf 9150634525732254580904) (lf 3539315))) (node (node (node (lf 11208417415) (lf 1884323) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 12322848423038629232654) (lf 1761463)) (node (node (lf 7674566190327676371080) (lf 128657222615126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961228892078224) (lf 47834326425623) (lf 3408159)) (node (lf 7969822190145161576584) (lf 1531963) (lf 6376054863) (lf 3539279)) (node (lf 811043) (lf 1630279) (lf 62129722712141) (lf 3441023))) (node (node (node (lf 2885804043) (lf 15369355310) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 62128917192777) (lf 136905641238745)) (node (node (lf 14161191059) (lf 16108003440) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 53332287348761) (lf 3309867)) (node (lf 837755303000948874) (lf 103366643761306) (lf 1859683) (lf 3408225)) (node (lf 1026919682631073954) (lf 1646665) (lf 139104127393965) (lf 131951059927056))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360112928808026126) (lf 123709085524113) (lf 1056863)) (node (lf 1677910035) (lf 9002857885867424759956) (lf 136904298930391) (lf 3211577)) (node (lf 1288047087359016974) (lf 103916399665309) (lf 128108608413863) (lf 3441003)) (node (lf 1384489) (lf 15638012041) (lf 132507057856689) (lf 10469269532)))) (node (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 15906480331) (lf 139104933028053)) (node (node (lf 927820697673220230) (lf 123159127523406) (lf 927820697673220230) (lf 927820697673220230)) (lf 3288670225) (lf 7852466261) (lf 3449251)) (node (lf 1253401) (lf 8120639541) (lf 1654938) (lf 3293509)) (node (lf 88521223381137) (lf 680003) (lf 1630362445917470794) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 16107462768) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 114363102478534) (lf 66528306077753)) (node (node (lf 7674638256168252833928) (lf 15033213024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 12617996332616565440534) (lf 3522847)) (node (lf 1946378251) (lf 32439015923739) (lf 53332555735073) (lf 3342675)) (node (lf 1859747) (lf 12027628456416746422278) (lf 68727060930637) (lf 83572547584016))) (node (node (node (lf 13624254603) (lf 136351119769646) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 132505178595533) (lf 68726792364093)) (node (node (lf 12013756563) (lf 16913309820) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 53332287332377) (lf 3457327)) (node (lf 103914654638235) (lf 4094124077) (lf 827491) (lf 3539297)) (node (lf 10846892702916925472774) (lf 5973352521) (lf 9298240007367613317292) (lf 10939990040))) (node (node (node (lf 3154255887) (lf 123157785346106) (lf 3154255887) (lf 3154255887)) (lf 96218744414351) (lf 8265082710607389065360) (lf 8658067553)) (node (lf 47832447000599) (lf 30239992635415) (lf 136903762043033) (lf 3473723)) (node (lf 1288081172219478030) (lf 139100906021021) (lf 1908841) (lf 3342701)) (node (lf 7046832169) (lf 12175202411205714526218) (lf 132506990739632) (lf 102265050841116)))) (node (node (node (node (lf 4764917767) (lf 13825761358) (lf 4764917767) (lf 4764917767)) (lf 90068884532266470469812234) (lf 15906480269) (lf 1135043461982748884)) (node (node (lf 97316511015053) (lf 128656685744206) (lf 97316511015053) (lf 97316511015053)) (lf 97318524526737) (lf 16443416787) (lf 3383707)) (node (lf 101715094462613) (lf 94300641405253634983526424) (lf 68725987057741) (lf 3293511)) (node (lf 88521156264080) (lf 11953940565911115726914) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 113813011087502) (lf 13872528070710125199448)) (node (node (lf 3422740499) (lf 131956428636256) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 118211661586583) (lf 3260709)) (node (lf 10404224881745549475850) (lf 1414162721943142426) (lf 106390194929471083827036192) (lf 3539287)) (node (lf 1417379) (lf 113812943986823) (lf 110016824881924623227781164) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 113261912113206) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 114912858284177) (lf 14020102025498287898684)) (node (node (lf 86321931657363) (lf 16913318012) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 66526963769369) (lf 3162419)) (node (lf 846764701413228684) (lf 68723570860077) (lf 1876195) (lf 3342691)) (node (lf 127005338443943) (lf 14564270279) (lf 62129722499121) (lf 113259898847256))) (node (node (node (lf 5301723147) (lf 128655343566906) (lf 5301723147) (lf 5301723147)) (lf 96768768655502) (lf 5839167571) (lf 1056889)) (node (lf 5838659591) (lf 1396146124410372118) (lf 136904298930377) (lf 3350935)) (node (lf 270365) (lf 1135011022429913260) (lf 13282196222757233557544) (lf 3441009)) (node (lf 15637749927) (lf 15772278987) (lf 7852548179) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23b614d828f0f79 0x23be223852b084d 0x10ea478c3e50759 0x9aa479c43f07ba) (w 0x1eac35648f580ee 0x1b5247cc70111ef 0x137c3f246d58f36 0x23f63d5870091f7)) (q (w 0x1c2a47fc8f9071d 0x23ec45d470b8d3a 0x1a6c38448fb91ba 0x1e62480c6b50722) (w 0x241638289038f36 0xe42483c3910c82 0x13d41d649098536 0x24363d586d09217))) (q (q (w 0x1d463cc879b0ea1 0x624487c52d0a7d 0x244e47b874c9223 0x245634f87a90ce1) (w 0x1e6634b87990c85 0x1d3448bc7ab0f51 0x246e29f89198ce2 0x1f2a378c7ab0de1)) (q (w 0x1e5248ec8db08a6 0x1e543204917922e 0x1b4647e86d0923f 0x23c2490c3ff0a21) (w 0x248e21e88f1882a 0x1ea4492c7ab0ef5 0x116422f83ac924f 0x24a634e86b688bf)))) (q (q (q (w 0x16f438987930ee5 0x8ac14045bd873e 0x24b6106834e9257 0x19c2497c28f0721) (w 0x1a743da49318f66 0x1ade35b89338ce2 0x10f249ac3591011 0x248c21f4937875e)) (q (w 0x24e610b826a9247 0x24ee0c481850f8d 0x14fc49ec63d0bd1 0x1c043a6877b0722) (w 0x1b7e3cf86de927f 0xe2a4a0c30f05f1 0x1bc4380494386b6 0xd6c1c68339128b))) (q (q (w 0x17d24a3c6770312 0x127447849498b82 0x145c28a85470a92 0x1d143c987129297) (w 0x168a4a6c525073e 0xddc1a6494f8b82 0x254e411801092a3 0x1d4a4aac325024d)) (q (w 0x255e38487538eaa 0x1cb2395c7830e55 0x1b6636c872d8eaa 0x1c0a34bc6970dcd) (w 0x424acc7a50f4e 0x1bca4adc143028e 0x257635786f38f4e 0x256e0a4881912b5))))) (q (q (q (q (w 0x424afc83f0021 0x20640084827904e 0xe7c34987189033 0x1ebc33849618d86) (w 0xeb422a85488f5f 0x258e2a3850109f6 0x145a499c9330dd9 0x13ac485496587f6)) (q (w 0x242e4ab838e89d7 0x9b436bc6990dad 0x11541d649678e0e 0x25ae29888b492d3) (w 0x25b629985311129 0x20ae1d6882b0021 0x190a4b7c7ab0dc5 0x25bc3804971920a))) (q (q (w 0x25d634d86ea92e7 0x25de2b185650cc5 0x1ac439dc79b0e75 0x1ce24bdc4b512f3) (w 0x25fe3ca897d8f56 0x1ac2356c9250d59 0x25d417f49818d2e 0x34408a49838d6a)) (q (w 0x205640a8010930b 0x22ca36dc69d0db5 0xbfa4c3c861061e 0x133443749898576) (w 0x1d324c5c86310c2 0x1e9c3d2498d92fa 0x1a6e34d86b4931f 0x230235ac8fd0e71)))) (q (q (q (w 0x1aea39cc863061e 0x1bbe0dd86ef0f42 0x208e4558823039d 0x73a4c8c70f073d) (w 0x1b0a41fc8d7107e 0x1c64349c1bb0d26 0x182216ac39f05aa 0x145a361c6950f12)) (q (w 0x8ac13c49938802 0x265e37986e4932b 0x1ca24ccc2bb0675 0x266e3a687298f56) (w 0x1aca4cec67f1165 0x2686216899f8e56 0x268e33b86731181 0x2696342867f1181))) (q (q (w 0x212236ac6d50dcd 0x14c445546e78a62 0x21244bd8174934f 0x26ae29988469353) (w 0xa024d6c4010a21 0xd6440649af83ca 0x23f43d449b186b6 0xdac3d4c671071e)) (q (w 0x21f41ac880491fb 0x1fcc1b588589367 0x201c1b588e4936b 0x26e629888b2936f) (w 0xc7a480c90102e9 0x4218fc8d10dde 0x207c00846ef9022 0x14c429688a69023)))))) (q (q (q (q (q (w 0x26ee29688ba903f 0x26f6048822904f9 0x163a0f5c1b103d5 0x26fe2fc85f707ce) (w 0x20124e0c2e10595 0x1eca4e1c87d0272 0x1adc0ba47b38eaa 0xf941f585fa938b)) (q (w 0x272634c8780938f 0x272e42484cd10ad 0x10f24e6c7ab0ed5 0xa341c849cf878e) (w 0xa344b3839093a3 0x10c42fa49678cde 0x1e2e3cd878a93a7 0x24943b546f58dea))) (q (q (w 0x1e1e3d587868ed7 0x17ec2fb841b0ba9 0xcaa3cdc1c7040e 0x19723d5c1c30392) (w 0x1a543d289258c1e 0x19744ac838c8d2b 0x1e243d386e493ab 0x27663ca864493af)) (q (w 0x10f23b5c76b0b35 0x158c2ea49db8882 0xb6c171834c8bab 0x1e5e4c7879693bb) (w 0x9ba4efc7010719 0x93411a49e18daa 0x1a1a4f1c34d06a2 0xc35c89e58f3e)))) (q (q (q (w 0x84410c89e78376 0x27ae308864293d3 0x12244f6c14b0a29 0x1e263d3878893df) (w 0xbea4f8c4890a29 0x27424f9c60713ae 0xfb402249d18e02 0x237431588b293eb)) (q (w 0x189431388ac93ef 0x238a4fdc9f713f3 0x1b441c749fd861e 0x1a1c00146d184d6) (w 0xf741e646878d12 0x27fe018843c8d13 0xbfa500c60f0c11 0x10ea501c339132e))) (q (q (w 0x8da344c43f0d12 0x1e9c3694a058496 0x274e4e985748da7 0x28161408a0504fd) (w 0x1b8c503c2bb05f5 0xe3234fc7010d3e 0x6cc14046e386a6 0x1faa502ca050362)) (q (w 0x215a504c30d061e 0x2102505c883042e 0xfec21f4a0d861e 0x207c31589ba941f) (w 0x26ee22e83ac903f 0x1bea508c2bb067d 0xc3c451469d8d3a 0x6dc2af85528df7))))) (q (q (q (q (w 0x17c03085a89427 0x285e2428510942b 0x11da50cc3ff0a2d 0x286e2fb85f907ce) (w 0x287602d805d0b51 0x169250fc30f0721 0x1a643834a218b82 0x288e019827e8d33)) (q (w 0x1e02512c22b04f9 0xd4c33346998d32 0x198a513c60d0f03 0x18942a94a298b82) (w 0x154e31685529457 0x188a516c7010721 0x25cc17d4a2f8946 0x130a519c38d1463))) (q (q (w 0x26b251ac4eb020a 0x12f6200843f097a 0x1dc24cbc9970671 0x1bde37b87718f06) (w 0x28de126825304f9 0x188a51cc1fb04f9 0x17c1404a3b85c2 0x166c37b833c947b)) (q (w 0x28fe3d3876c8def 0x10f2520c49f0915 0xa8c13f4a4388ba 0x291e2d58668948b) (w 0x17d2524c69d0671 0x1b4c3b64a4b8b06 0x1db614185fa8da7 0x2292398c79f0e61)))) (q (q (q (w 0x11842a14a4d8c1e 0x29461ff8518949f 0x278e1a881b313c5 0x199a484c66f1211) (w 0x52c2454a538c2e 0x1f3a52ac5170a22 0xa3c52bc855051a 0x23b452b4a5984be)) (q (w 0x296e2d6865e94af 0x139c27683fb0759 0x297e2d685e694bb 0x10da530c3c3087d) (w 0x72415743bb8776 0x17e4102858e94c7 0x128c1d64a658bea 0x139c27683ac94cf))) (q (q (w 0x29ae129837c94d3 0xeb236ac6d504d1 0x29a42614a6d89fe 0x29c6269864294df) (w 0x10da539c60d0c81 0x116c4b44a7587fe 0x29de36b826a92d3 0x1c3a3ebc7d70021)) (q (w 0x1c3e1cf800313ca 0xae615982b913cd 0xeb20dec1bd0021 0xf9c1d649e588da) (w 0xe9c285854694f3 0x25840dd4a7b8742 0x15241f2854692c3 0x29fe251866294fb))))))) (q (q (q (q (q (q (w 0xe42540c49d0915 0x14ea34fc66f0d3e 0x25cc1c8490b9216 0x1dc3df4a8385f6) (w 0x14c407a8170950b 0xcec4ae8172950f 0x190a544c35b030a 0x183c48bc671122e)) (q (w 0x2a3648c853a9517 0x101a547c25b0cc5 0x2a4628a851100c2 0x2a4e17d898102e9) (w 0x2a5633c836b0719 0x2a5e33f89710719 0x150c2a3819b08f1 0x182a54cc3a70746))) (q (q (w 0x18fa54dc59d066e 0x165a54ec5770c1a 0x13ec1d64a9f8b5a 0x15dc2fd4aa18a02) (w 0xc741c886450506 0x29b627c8a6c9547 0xd2a4f2c46713c9 0x14fa552c2e105d6)) (q (w 0x1e422481731226 0x2a9e09c81709227 0x10ea51cca390501 0xe32554c06100b2) (w 0x25d439e4aab82f2 0x2ab61a9834e92eb 0x5c4557c98105f5 0x2ace22385e29563)))) (q (q (q (w 0x4044bdc97b02e1 0x2ade222853e956b 0x1cf255cc1fb03d5 0x1ece25a86710f66) (w 0x2a3255dc7ad0ce1 0x1e9c3d64abd8a46 0x19643d2c6710f4a 0x1c6638c839e8f4f)) (q (w 0x196a3d6c25d02c5 0x256432f4abf8f46 0x1cf63aa873c92b3 0x1ed23d9c1010f65) (w 0x19c419f8ac18d3a 0x1bb638686ec9587 0x2b1633882fb0f6a 0x2a32563c0f70626))) (q (q (w 0xb421b4ac98326 0x2b362308acb8876 0x1104567c1790a91 0x2b4e37682fe95a3) (w 0x2b5621b8acb0799 0x150a56bc10102e1 0x249c3384ad98836 0x2b6e0ce87d8924f)) (q (w 0x179432288ed063a 0x1ef256ec77b0f2a 0x1c4c1cf4adf833a 0x2b864da838c8e27) (w 0xe7a571c3fd0a21 0x62c1c647178e2e 0x1d4431f4ae5863a 0x2b0656086708ea3))))) (q (q (q (q (w 0xcea573c10105f5 0x24141c64ac19582 0x2b7c2a24ae98c8a 0x17d256fc4410896) (w 0x1e40b94aeb8b02 0x2bbe186839095db 0x268603c89a102e5 0xb2a578c0790f79)) (q (w 0x6c40f442cb836a 0x187e2b2861e83d3 0x1552311c5650c45 0x6d41644555836e) (w 0x8c60d982308593 0x8da119c1b30465 0x6cc11a42378366 0x7b60d881ec846b))) (q (q (w 0x174a310c5650c41 0x15842c645d38ac6 0x16462b085908b1b 0x17422ebc5630bad) (w 0x15842c745d18ac6 0x27060da89c08b1f 0x28aa517c565145d 0x6dc2a94a2b836e)) (q (w 0x28ee2b28a3a8aa7 0x15f210ec1ab0439 0x1a14488457d8ab2 0xee61c983b89223) (w 0xfda1fcc39507f1 0x6ac10f43f7872a 0x15fe2ac857e843f 0xb0230ac55d0c29)))) (q (q (q (w 0x156c2df42c1835a 0x16ee2ad85ba8b7f 0x762241c3970905 0x6a40eb41d98352) (w 0xede1c983b683af 0xc7a2a8c1af0aa1 0x6ac4f4431f9072 0x242e342890a93d3)) (q (w 0x2682489c5331225 0x19e447e49a18a66 0x24fe33f893e91fb 0xa4d4c6e71351) (w 0x1a44001468f8d1e 0x1a2e34580028d23 0x6ea001c68d0005 0x1aec0dd468d8d72))) (q (q (w 0x1aee35e81ba8d73 0x6ea35ec6bf0375 0x1c441cf41bb8d82 0xe7e38a839e8d7f) (w 0x19c2360c7b50ce1 0x1e0c35146718f62 0x1aae3aa86aa8d47 0x1d62352c70d0d49)) (q (w 0x1e7c38d470d8f3e 0x1b163cf86c48e23 0x1a2a365c79f0d95 0x1e8435c468b8f42) (w 0x1afe3d086be8d73 0x1aea001c7930005 0x1e4c38946bb8f26 0x1c563bc875a8e27)))))) (q (q (q (q (q (w 0x1af238dc7790ec9 0x1de41cf46bd8ef2 0x1aa63a586a8873f 0x1c9238fc74b0e3d) (w 0x1d2c39a47258e96 0x1a3e3a5868e8e6b 0x1a4238bc74b0e2d 0x6c400846918dfe)) (q (w 0x7060e080108363 0x420dbc1b70021 0x6cc00841a7834e 0x6d60da80108367) (w 0x420dfc1bf0021 0x20a400846ff9036 0x1d5641780108e97 0x423acc8370021))) (q (q (w 0x20ec008475b8fe2 0x1de641980108ecb 0x73a008c7bb0021 0x340e740098012) (w 0x3e00781ce801b 0x73e2ab83990aa1 0x28ea2a8c55f0aa9 0x19e44a14555893e)) (q (w 0x1e4e2988ad68f07 0x1eca3cfc1871225 0x132438b47a18a62 0x163c2fd47b189a2) (w 0x1ece2ea82570386 0x240da47b594ca 0xd641c647bb801a 0x206e1eb89608fe3)))) (q (q (q (w 0x278a414c31d0721 0x1c02417c00b01b2 0x249c2f34833922a 0x20ee34c85e6906f) (w 0x244e321897f0965 0x29924a1c3fb15a9 0x267c0b9497f8b96 0x95c2ea4a3b885e)) (q (w 0x174a56bc5f50bf6 0x2bd63338af384b6 0x118c57bc8ed0bcd 0x3ec3484af98882) (w 0x1a4a57dc17501fe 0x26d41c74afd86d2 0x2bc42154aff91da 0xe42578c44108e6))) (q (q (w 0x1a443af4b019066 0x2c160cd85489607 0x16c11a4b0788d2 0x2c2e0fb86929613) (w 0x1bba586c701071d 0x2c3e006800f0012 0xd8c1b3831b13cd 0xe4400b807301f6)) (q (w 0x1c040b98171071e 0x295c49889150d36 0x2c4e03881729623 0x20da58ac21312c1) (w 0x295c3d44b178b5a 0xd6c0a488429633 0x60c54a838d0fe6 0x11f428a4b1b863a))))) (q (q (q (q (w 0x12cc58fc133163b 0x1a6c39e80f5150e 0x2a1a590c1791262 0x1a6c0b84b238d6e) (w 0x1c2c5704b259262 0x2c9e0798b2495c3 0xe3207bc0f71225 0xf3421e49139066)) (q (w 0xe42594c05d000a 0xc7407a84b30d6a 0x66447687d909a6 0x199a35ac1790336) (w 0xaec5584b2b893e 0x16a412885d69563 0x2c9c4204b2d8b46 0x2cbe01581b0964f))) (q (q (w 0x3da598c31d1515 0x1c5c3b340f78626 0x2cd634887689667 0x1e541c68a270c85) (w 0x2cde39f897d0e16 0x1dd62dd87170ee9 0x2ce635c87630af9 0x24da581cb03039d)) (q (w 0x4cc588493780e2 0x203c422884d0a2a 0xdac58c4b3b8f7a 0x1cc5814b1982f2) (w 0x5cc30280ff01f6 0x17ac099863502e2 0x23dc3c389c90a2e 0x1c04383859307fe)))) (q (q (q (w 0x96c2d5838f0ba6 0x2164333866306a6 0x2cec23e849f1632 0x23b43de84790fe6) (w 0x134c3ec819d0332 0x213c1d6880f108a 0x17ae220817910aa 0x2c9a581c8331635)) (q (w 0x11e40ce87d90c5e 0x2c9e2a381790a86 0x10c453780ed1649 0x144428a8133164e) (w 0x150c42783ad090a 0x2b82593c54702f2 0x11f4259873f166e 0xc7459181330a2a))) (q (q (w 0x2a640ce87d901ea 0x5e442783ad08f2 0x150c59388490bd6 0x2c443f94ae18a8e) (w 0x203c422884d0332 0x1f62588c7bd02f2 0x14540998b111642 0x1c421f4b1188c6)) (q (w 0x12c409983af02e6 0xffc47b897d0a2e 0x96c1c785d30e02 0x2164333866306a6) (w 0x118c0bc88ed1632 0x2c4423e86b50fe6 0xffc21f46b590aa 0x2c4424f86b49633)))))))) (q (q (q (q (q (q (q (w 0x2c9c42485eb15c2 0x213c1d685470a86 0x2aa456586ee8bd7 0x17ac42b46b58a1e) (w 0x5e435b8aec8bd7 0x1cb45784ae18266 0x145c1f988471262 0x151c527884715c2)) (q (w 0x17ac2a184730f7a 0xd4c0c189128bd7 0xc7458188590cce 0x6045434ae18a2a) (w 0xc744b88b1a95e3 0x2a4451488590c1e 0x2b843ec49718a2a 0x17ac24e84fb0946))) (q (q (w 0x17ae42b884f075a 0x29bc51a81090ddd 0xbe2377c84f0dce 0x1a4c0e88841056a) (w 0x15ec38c85750c5a 0x16c42d785770af2 0x272457c85e910a2 0x2424380870712de)) (q (w 0x23b437787d9063a 0x21543de88530aa2 0x293c23189210862 0x144428a80611356) (w 0x12344078845109a 0x150c220854702f2 0x1bbc24286e68ddf 0x1bbc27386e68ddf)))) (q (q (q (w 0x215c42783ad0bd6 0x149409c8aec8bd7 0x1a4c36e8749053a 0xc5c2d685b30d72) (w 0x197432d81f5048e 0x24a41ad838f071a 0x245436087010f46 0x5e429a880f109a)) (q (w 0x16dc4b045b38c1e 0x249c2f146ef8b72 0x26ae57a8662924f 0x4cc28a4a358c2e) (w 0x2bd6099851694df 0x185c3314af987e6 0x2c4631288509607 0x17aa58dc3ff1659))) (q (q (w 0x17142fb4b219622 0x2c9e1ad87a89647 0x1a661c886990bd1 0x66447688290fb1) (w 0xbac334482982f2 0x2cde1758622965b 0xd3259dc19b1051 0x19a259ec1330562)) (q (w 0x2c3a59bc663166e 0x6c1dc4b0f909e 0x2d060fc857c967f 0x2d1648b8b438c7e) (w 0x2d1e3d789030bfe 0x2c3a5a4c6930eed 0x2cda5a5c2ab0552 0x64c1c64b4d94fe))))) (q (q (q (q (w 0x17a40fa8640969f 0x16b432c4b518af6 0x16ee3b985ba96a7 0x1dce2fc83e70bed) (w 0x2cfe2158b3f084d 0xed425a8017085d 0x17042cd885296ab 0x172c5484b578b56)) (q (w 0x102c2134b598b82 0x2d2c23b4b5b881e 0xe8c1d385f50bee 0xbac31f8577166e) (w 0x215c33486630c1a 0x14400b869085d7 0x6ea028c42d084e 0xe4416683670636))) (q (q (w 0xa0c1558b0f071e 0x16625a5c80f109a 0xa7411d83390c02 0xdc4421838f0636) (w 0x2c3c306866706a6 0x15dc2c2863f0c8a 0x1d142938b4b0bf6 0x1afc38987170dba)) (q (w 0x1ef42ec8845109a 0x18b44204b0f8ca6 0x12cc5aec2f31697 0x12444f58b5f8c12) (w 0x214c5878b618c22 0x1c2c42885cd0b82 0x1e2c39d86c10d3a 0x2aec51f87af1206)))) (q (q (q (w 0x2a2a587c4410b56 0x1afc3b1860f1686 0x14dc58788590a36 0x213422284430892) (w 0x272c4248857108a 0x14de3d789030bb2 0x12c425a848100a1 0x1d143a487130762)) (q (w 0x21345b080518a4e 0x1cec428880f108a 0x1cb43d789030f16 0x1d4c29f818f0ca6) (w 0x2cd45a34b0f9262 0x59c2594b358902 0x2d5c2cb804f166a 0xe6c205842b16aa))) (q (q (w 0x21142e08853161e 0x1ebc39d85d9101e 0x16ac3968abb147e 0x2c3e49887530a7e) (w 0x183c54583850cb5 0x14dc29f8b0f10b2 0x263c4e5884910ae 0x16ac49887531576)) (q (w 0x2c3e20b84068a6f 0x1d8c3d789031689 0x59c2164b358d7e 0x11141d8853f096a) (w 0x216428f860f166a 0x1084422884d05d6 0x272c424853510ae 0x1ebc481873b0bb2)))))) (q (q (q (q (q (w 0x14dc49887530e5a 0x146c1758858966b 0x1ebc4818537166a 0xbae4e585350842) (w 0x14de31f8b410c85 0x196a59ac5c1166d 0x6ec2dc85e70486 0x1d740e78607059e)) (q (w 0x2d4431f85790e2e 0x240c3c5860f1516 0x272455d898f0f5e 0x211442685930ce2) (w 0xe1c5454b41901e 0x2d0442985ad0bce 0x146c42a86711392 0x24c43a9853f0a3e))) (q (q (w 0x179a5a1c855088e 0x63c0288413070e 0x111c4078845109a 0x21340c78050870f) (w 0x2d2a028c80f108a 0x59c259860305f6 0x245c028840b0856 0x1cec36086ed070e)) (q (w 0x19c44e4872d0f5e 0x111c49887530a7e 0x272c1758b4310aa 0x149a028c8571092) (w 0x2142175c7130e8a 0x2d74304405180a2 0xe1e2598851122e 0x1e2c02884910936)))) (q (q (q (w 0x21244e587af0e76 0x31c241405190ae 0x168a063c6070c0a 0x2142389c5c307fa) (w 0x14602887458c56 0x2a325a1c6930ed1 0x272a028c0510312 0x2d4a028c0510e8a)) (q (w 0x101428b47458c1e 0x8d25a3c14d168b 0xd325a5c35106ea 0xb741644b538292) (w 0x2d5e1a8834f16ab 0x2d761f283eb1291 0x122a5b0c0df01b9 0x2b8c5b1c51701b2))) (q (q (w 0x1f62571c3a707fa 0x150c262850112e2 0x25c61d1884f13ca 0x2d0423785b715ed) (w 0x1f645508adf0a86 0x19c44e4884f15c2 0x212c2f5897110aa 0x11fc210885700a2)) (q (w 0x183c428891716be 0x21243d7878b0e76 0xd7c32d4b4190ae 0x1d7c3d886930b6e) (w 0x18240e782b70eba 0x109c5a884ad0c0a 0x131426987d915be 0x183c4078845109a))))) (q (q (q (q (w 0x1cb44e48b41095b 0x19c43c58903131e 0x21543d78abb1262 0x108428883f312e2) (w 0x17ac2c988571092 0x1f624b8c0511096 0x13142808adf9662 0x215c42789e50a86)) (q (w 0x2cc61d180511096 0x1cb44e484ad070d 0x1cec3c58903131e 0x1ebc55d89310ce2) (w 0x145c1f98b3110aa 0x25c423e848b01b2 0x2b8c2f583a30c3e 0x183c42480511096))) (q (q (w 0xe1e2c9885710b2 0x2142256c9e50a91 0x131423f89eb16be 0x119c25685430b66) (w 0x183c424884f074e 0x240c3c5873b10ae 0x16ce028884b0f5e 0x214c2d98b310bd5)) (q (w 0x196a2d9c0511096 0x16cc42a85ad06b6 0x2aec4c788570c1e 0xe1e42c838710a6) (w 0x210a2d9c3eb15ad 0x16ac2fe4387870e 0xe0c141865b0bd7 0x6642bb87f311fa)))) (q (q (q (w 0x1314285863f122e 0x213c256854302f2 0x119c1d388570c1e 0x263c3d789031642) (w 0x2cc4028884b1576 0x18e432e484390b2 0x142c0cc89b492e3 0x2952598c5490a86)) (q (w 0x16b432d8b31082a 0x21643078ae310a6 0x212c59083a710ae 0x2aec4c7838700a2) (w 0x2b821c3c84310aa 0x2a2c3ec8b5f08fa 0x150c262850110a2 0x183c3d7878b0e76))) (q (q (w 0x2a5252ac85910a7 0x36c4174ae182f2 0x2b843168a0c905f 0x29f442888290fe6) (w 0x212452a846f10aa 0x187c42c86c10e16 0x14442583870746 0x23f21c3c8571086)) (q (w 0x6640ce87f311da 0x26d4572482982f2 0x63457f48438fe6 0x2b6a3dec7bd0fe6) (w 0x6ea3dec7bd1086 0x2cec3de4843852a 0x13142788ade8f7b 0x11b42338b2091db))))))) (q (q (q (q (q (q (w 0x1ef42a349b58a86 0x1c2c47689b510aa 0x14442583870d82 0x17aa1c3c85710b2) (w 0x160c56b45eb8aee 0x11f430447bd8742 0x145a506c51511db 0xe9c59b4a5587e6)) (q (w 0x29f42a48b210836 0x2b6e028884b070e 0xe4438b86131085 0x15ec2bc89eb122e) (w 0x21144268add063a 0x240c48a8179101e 0x1f64360870b0f5e 0x364262848b09e2))) (q (q (w 0x144428b88550a86 0x16ac20b85cb0836 0x1444258387166e 0x10241d38adb10ae) (w 0x203e028884b1642 0x11bc33889c915ed 0x26d42a188550882 0x212c1c38b370b56)) (q (w 0x210e40783a300a2 0x364422c4070a2d 0x2136548848b0016 0x26d648b8a270719) (w 0x289e360870b063a 0x1f640bc838710ae 0x212c42184c50a02 0x1464078adb00a2)))) (q (q (q (w 0x4bc09880c901d5 0x3ae183838c8193 0xe1e35d86cd0439 0x142366c9190a79) (w 0xafc30440518c4a 0x210e599857e901f 0x246624080fb096d 0x13a627984e90759)) (q (w 0x13ce28284fd0759 0x141623e8a6f0f25 0x1442028c05110a1 0xd6c1c64adb96c6) (w 0x2b7e0a1851495bb 0x19a2570c35b071d 0x199a572c5c906ea 0x2bfe30c8af786e2))) (q (q (w 0xd2c1a780d70591 0x2cce1f98ada9663 0x2cee3d7878b0c09 0x4ba5a0c0791201) (w 0xe9c5904b51807e 0x1e2c3d74b5f8746 0x2d96079817096c7 0x2b25b3c4170a21)) (q (w 0x17343324b6980d2 0x2c6c1d38ada96d7 0x2dbe24e8ada96db 0xf7c56a4b719242) (w 0x12744904b73886e 0x2dde1fd8ada96eb 0x1b725bcc2510461 0x24825bdc29d0d72))))) (q (q (q (q (w 0x28d41d64b7d893e 0x2e061d38b7696ff 0xe42581cb030759 0x4dc57d4b838bc2) (w 0xffc5b64afb82e6 0xc4013812c96db 0x4cc5894b85879a 0x12c400f83b6970f)) (q (w 0x171c59b4b898966 0x29fc2834b8b875a 0x19aa5c6c5c116ba 0x36435a466b8aaa) (w 0xffc49085170d6b 0xa5414c8692971f 0x2e4e08081749723 0x17d25cac3f30875))) (q (q (w 0x115c4dd4b97882e 0x11742c38ad688af 0x11741dd49bb875a 0x2e6653f83ac8777) (w 0x141a5cdc5c116ba 0x141a5cec3a1074e 0x105c3d94b9f87d6 0x2e5e5cb8ad68f67)) (q (w 0x14fa3d9c7b314c9 0xf1c21f4ba1899a 0x2b7e23e8ade9747 0x18fa5d2c6210951) (w 0x1d4429f4ba78f2a 0xe9c2e58b368ea3 0x210435b87929753 0x4cc31588490c5a)))) (q (q (q (w 0x12ca5d5c47d0a2a 0x24c439e8bad8202 0x7a60fd81e8975f 0x21243168baf1081) (w 0x272a420cbab0c56 0x212c31588410c4a 0x106c1d6484190a2 0x198c20d8af290a3)) (q (w 0xc5c34949cb8cce 0x2eae1d385d295e7 0x1c0429f8b830c89 0x1ebc48a87531206) (w 0x1ad42884b839262 0x10f235ac3fb12ca 0x6244204baf877e 0x183c54b48419096))) (q (q (w 0x3d41d789a89097 0x13bc1fd8849086e 0x26a6262884f14da 0x144c35bc6b7170d) (w 0x10dc21d81790972 0x25a453483fb0a92 0x144423884116be 0x1c44d44a97909e)) (q (w 0x140c1fd87d90876 0x21045af896914da 0x5e44278051108e 0xe84414850a9353) (w 0x20a642a884116be 0x187c41488531641 0x25a42a489a910ae 0x144423884116be)))))) (q (q (q (q (q (w 0x216454b8849109e 0xf7c53a8ad68c3f 0x2d7c4b48b2107d6 0x2a5c30f8b77109e) (w 0x144423884116be 0x21045af89690a86 0x187e4278051108e 0x193c33683530f51)) (q (w 0x17e42fa81790506 0x25a453685cb0a92 0x210430f884f16be 0x199a414c051108e) (w 0x174c0e4825b0c46 0x10e2429ca6d166e 0x2b6c28884b90d6e 0x150c42983fb12ca))) (q (q (w 0x187c5c7854902f2 0x21044278b5f12d2 0x1f6235bc051108e 0x1ad442b8aa1144e) (w 0x150c26286b71052 0x25a430f854902f2 0x211c420884f16be 0x1864333405180a2)) (q (w 0x191e32386628c3f 0x122a35ac69d0679 0x19fc42b46b781b6 0x29b2028c0511622) (w 0x193c2fa47d988aa 0x1d3a414c5cb0cc6 0x1b234ac53b0d2a 0x148c438474f8832)))) (q (q (q (w 0x8a41a748418fea 0x104424c82d4908f 0x5540a981f5048a 0x55618e886e82a7) (w 0x9f2122c22b06a1 0x15ec37742d5841a 0x256457044118af2 0x213e307886e8933)) (q (w 0x214e09d813d0d21 0x215618b83650719 0x215e14282890d19 0xc561aa83150719) (w 0x216614282890375 0x25661a782dd06a1 0x26a648a83591619 0x219c007800d1029))) (q (q (w 0x2a5e0a4834e944f 0x7a6015827503d1 0x9e2513c009144d 0x22c13f4b0d8ada) (w 0x2d7e153827c9623 0x163a5bbc22b069d 0x17cc13f4b8783fe 0x24421f4b8f8ada)) (q (w 0x28e40f682809763 0x2ed616e86669767 0x14425dbc3ff16e1 0x9fa5dcc51701b2) (w 0x127428a4bbb854e 0x266e4cd842a977b 0x142628483a30a19 0x1522286c867144d))))) (q (q (q (q (w 0x2c1c5504a2788c6 0xddc0a0815c977f 0x2f0e047827e9783 0x9e25e2c1ff03d9) (w 0x35c1a54bc783be 0x94c2fc4bc9869e 0x57412c806c9797 0xef41d64bcd82b6)) (q (w 0xf140468438979f 0xf14046843c97a3 0x16ce2d987b297a7 0x26fa5eac2e10591) (w 0x28ca5ebc1c30542 0xe02519c66f061a 0x2a0a5ecc25305ba 0x16d432d4a83861a))) (q (q (w 0x8f611e89e697b7 0x2a0a5eec22916ad 0x6c41404a838cde 0xaec17c4bdf8366) (w 0x2f8e10b826897c3 0x2f961ac818d071d 0x2de62d48b790b45 0x16a2369c6d30b35)) (q (w 0x1bd43044be787fe 0x2fae1478aee97d3 0x2fb61cc855713cd 0x2fbe380896f05f1) (w 0x179a5a5cb4b0699 0x1e5c32d4bf18882 0x290e1df8a428f2f 0x117456b83e10879)))) (q (q (q (w 0x2cae595851497e7 0x19a25fac1d104d1 0x1f642a445cf8b9e 0xf323ecc81f0a8e) (w 0xb7416543e187c2 0x2fe61ef83cc97ef 0x16a25fdc5870be9 0x1f0a5fec5a5082e)) (q (w 0x27125ffc08500ee 0x266c29f4c01810a 0x1ffa4cdc681088e 0x1fea601c8c306d6) (w 0x2022602c8730272 0x1692603c8810272 0x40454945c58b8a 0x302e223842a9813))) (q (q (w 0x1b02559c6811565 0x30361ad8a499492 0x21ec00680091031 0x6cc0d88278981f) (w 0x2cba608c00d0012 0x2cbe13e827900b2 0xd32607c00f181d 0xb241a44c138592)) (q (w 0x305e11481b2982b 0x304260ccbc9165d 0x30641a74c11801e 0x1e5e3cb86409833) (w 0x17dc2fd841b0ba9 0x146606d85189837 0x9e260ec2e30695 0x2cc260fc20103fa))))))))) (q (q (q (q (q (q (q (q (w 0x88c5024c2186ea 0x17345eb4c238502 0x88c2e485a4984b 0x88451b834e984f) (w 0xb6e16d8c1c9853 0x2282310c6690c41 0x1f5260ec44908a6 0x17ea615c80b09be)) (q (w 0x17042fb4c2d93ca 0x30c61718666985f 0x232c3e6829f0f75 0x30d606d85149867) (w 0x2b405a841d00dd 0x30e61b8834a986f 0x9fa61dc1b506a1 0x8ac2d44c3d83fa))) (q (q (w 0x31062a88574987f 0x151a20ec41d0a91 0x31163218c43898a 0x151a5f7cbef0715) (w 0x11bc1d64c478a06 0xbc13f446988d2 0x88c2e2446f8052 0xb4c207881a9893)) (q (w 0x19642f1824303ea 0x196633a85e50cb6 0x101440dc1470a2d 0x3136223853c9897) (w 0x1ef254bc377152d 0x28a2627c3a313ca 0x17da596c5c1165a 0x1840a74c518b02)))) (q (q (q (w 0x18641b8866498a7 0x207c3428ac898ab 0x27942a14ac98a6a 0x31662f6866298af) (w 0xeb262dc6190cc5 0x52428a4c5d88e2 0x19d42d6892698bf 0x31861f58590924f)) (q (w 0x10ea07bc4d301ed 0x19f44754c6387fe 0x2c024d1c9a31186 0x64e0c98685061a) (w 0x319644184d30fb9 0x1f8a633c3e70b21 0x2302634c4cd09a6 0x31ae63487eb099e))) (q (q (w 0x31b645384df0fc1 0x31be1d183a708f1 0x31c66358c6d1165 0x1f9a639c62f12a5) (w 0x9e263ac8bd099e 0x174c336405b80b6 0x16c13f4c77874e 0x11842398bfe80b7)) (q (w 0x8140ff827e98f3 0x2fce1d08bf298f7 0x20da63ec5891835 0x2d9241bc6830536) (w 0x9dc1a8417b82f6 0xe4c1d8884296cb 0x291c2f348438ab2 0x3206534854a98ff))))) (q (q (q (q (w 0xeb2641c08510bd 0x157c5154c858c3a 0x154e2af85529457 0x31b23a7c0570e9d) (w 0x19e45704c6998d2 0x297e33a8a5e95c3 0x2fea3ddc00f0f75 0x19cc492445d88ba)) (q (w 0x296e33a8a5a924b 0x30925d6c5311759 0x14cc5764bfb8396 0x2466298891895db) (w 0x2e4a42ac67310a9 0x6bc5f64b938a62 0x30963408c4c97db 0x31f25a7c685169d))) (q (q (w 0x19cc5454c4d8386 0x250e1d089429517 0x1bba4eac67913a9 0x156420846ef8ab6) (w 0x1d4633e87508823 0x44a551c67f1545 0x302a088c111000e 0x14ac61241138a56)) (q (w 0x1d1633d87449817 0x2f5a4cdc52b1335 0x2c5ee4bd78396 0x2fae3418bea97bb) (w 0x3032593c679164d 0x9442e94c0d8cf2 0x303e43d8c0e984b 0x31b60028007029d)))) (q (q (q (w 0x15be019856f1789 0x31f645284490fa5 0x321e3dc84490ff5 0x18c644c251046d) (w 0x11f42894c8b8b3e 0x9e402d8c88991b 0x323e1d085d49913 0x32462b085630bed)) (q (w 0x324e0e2862d03d5 0x32560f281db137d 0x1c0148bf70609 0x163e647858e97ef) (w 0x150a647c0630d11 0x325e1d183a708f2 0x16942d180630461 0x2d0e5a1857e9933))) (q (q (w 0x326e3e3844b112d 0x27fa165c2cb0609 0xf7c2a14c9d8126 0x16945fe85d6993f) (w 0x32860078bde97fb 0x24006800f0ec9 0x100c3444ca391a6 0x183c45a4403800a)) (q (w 0x329e20a87b2994b 0x2c2654c41f00dd 0x76c1824cab811e 0x32be068834c995b) (w 0x1c06881eb0609 0x32ce2e686689963 0x18862e6862116d5 0x235a5b5c4670bf9)))))) (q (q (q (q (q (w 0x257a46bc8d30c1e 0x3400787650c1e 0x6da46bc8d70012 0x157c004800d001e) (w 0x32de16187ba996b 0x1bf265cc60f11d1 0x288c21f46fd8d7a 0x15045b94a238126)) (q (w 0x52c28c834c8a83 0x2e8e0498ba28a33 0x1a4265dc22b1831 0x166a65ec137026a) (w 0x52428b4a5594aa 0x32dc1b9834e997f 0x22c1404cc186a2 0x33165c887189987))) (q (q (w 0x188a663c2db1661 0x2eae33386691756 0xd2a664c66705ce 0x95c3344ccb858e) (w 0x95c2d24ccd9756 0x163c60d4ccf97fa 0x33461618baa8b1f 0x1e9633987a51249)) (q (w 0xd32669c14b165d 0x28243214cd586e2 0x2a3e547866699af 0x4cc23e8be9067d) (w 0x1de25f4c5170a22 0x232c007800d0012 0x33661108bc88ef3 0x336e00780090365)))) (q (q (q (w 0x3c00680091021 0x1b4c49c4cdd9136 0x13cc32846d3842e 0x1bde10b86f699bf) (w 0x338608080f30fc1 0x338e42d821710d5 0x209a672c67d0d99 0x339e006800f0012)) (q (w 0x2f82674c67d1235 0x3d443a49339266 0x3d44304ceb8fba 0x339a676cce10fb6) (w 0x243aa4ce79172 0x33be463800d001e 0x1b6613586d90855 0x28ea678c4650bf5))) (q (q (w 0x19d43384a3b8a66 0x33d608082fc99e7 0x9b4134804f0479 0x260e080898299ef) (w 0xe3267cc28f071d 0x175a67dc30d0306 0xb5c0dd441f883e 0x6ca2ebc55d03e6)) (q (w 0x15f267ec1050212 0x33fe321864107b6 0x2b02680c6671169 0x2362681c96d0272) (w 0x19fc4734d059272 0x60c3f24d078d06 0x2c061878b009a13 0x2ac2685c4a30a15))))) (q (q (q (q (w 0x15d2558c86119da 0x77413f4d0d83ce 0x344633c865e9a1f 0x1c5a689c2470cb5) (w 0xd9457e4d158a36 0x345e12d8c1895fb 0x346628f851b0e31 0x2ada202c4050b51)) (q (w 0x147c68a4ab789b6 0x9ac00c81d89a2b 0xb141a64d1b84d2 0x347e00e81d69a3b) (w 0x2862690c14112a5 0x1b1468d4d238292 0xdc44114d1b8d1a 0x2344e74d2586ea))) (q (q (w 0x2e560388b949a4f 0x34a634686c503ad 0x9f22dec4130b79 0xffc5dc4d2b8122) (w 0x135426d86ee9a5b 0x34c61068bf49a5f 0x24c699c1e304fd 0x34de1ff8aca9a6b)) (q (w 0x10ea69cc85302e5 0x1a1a69dc0890802 0xffc5664d3d827a 0x261c6528c44959b) (w 0x311633c86531166 0x31122ddc6bb0b75 0x1aee33c89871556 0x208a35ac6b50d81)))) (q (q (q (w 0x244a555c2a50542 0x169a296c52d0312 0xcea2e1c5c307fa 0x25b20b5ca0702d6) (w 0x118c2a5491387fe 0x34fe14d87c4988b 0x151a5dfcbbf1889 0x1f126a0cb071542)) (q (w 0x35043fe4c45988a 0x5941c64d438f8a 0x24545608ac50e02 0x25bc378816a9a8b) (w 0x140c622416b8576 0x1aec3f08179030a 0x1c043ca8cfb071a 0x229c6a2896d02d6))) (q (q (w 0xaec1ad86790a5a 0x18944c3416b90c2 0x5ae43a88ad02d6 0x6140bf8d43114d) (w 0x1f8445581790312 0x1c416a46bb8306 0x3116038827e85ab 0x280a6a1c4551285)) (q (w 0x9f413f820d03a2 0x351607e86869407 0x208a6a3c4551541 0x30ba6a4c37906f6) (w 0xfa42fd4d4b8b0a 0x37c08a43e987de 0x33162268cc49a9b 0x32225e2c02b1789))))))) (q (q (q (q (q (q (w 0x1704616882303fe 0x353e33488ab1966 0x354610681d104f1 0x150a6a9c41b1541) (w 0x1a143d44d5592d2 0x355e141881f114e 0x19fc623cc471165 0x258c4b687a91ab3)) (q (w 0xa0c4558d570332 0x185624986149aaf 0x20da6adc6c50d19 0xa8c45887c508a6) (w 0x16ac12b8823054a 0x22cc68086190cd2 0x207c45386851602 0xd4c1418861116a))) (q (q (w 0x35645808c46906f 0x20dc0cc896312da 0x20de14188611156 0x207c4b6819912c5) (w 0x20dc6ab4c479156 0x19842c485f6906f 0x7c46944d579a92 0xaec4a08a07003a)) (q (w 0x22b26acc35506ae 0x1bcc19c820d178e 0x19426aec2bb1576 0x22c428183290b12) (w 0x19fc34188a71166 0x199a6aecd5d0d0a 0x28326a4cd5d1a92 0x2aec56087890266)))) (q (q (q (w 0x283630688610576 0x186430b8d571a9d 0x1a0c45388b31162 0x352450686850cfe) (w 0x5ac45a8837188e 0x2c02506c87510c2 0x22a445989871ab2 0x218436086ed1042)) (q (w 0x353a6a4c25f13f2 0x22cc45886190c2e 0x1a1433f8683114e 0x5ac45a86671a92) (w 0x20dc506835310ea 0x22c241bc16b188e 0x258c527819d1a7e 0xe3c40f89870a06))) (q (q (w 0x22ac55d8d03071a 0xcec37887010de6 0xd6443082bb0272 0x674239854c941b) (w 0x293c44a8aed0f8a 0x229c45988b10a06 0x2834342867f0d06 0x4e419d86f90d36)) (q (w 0xaec41b87fd06b2 0x21d241bc87510c2 0xe22506c8610576 0xc3467682831462) (w 0x280a1c4c8610fc2 0xc341c48a9300e2 0x1f844308ced1466 0x145430688ec8713))))) (q (q (q (q (w 0x1b9409987890cce 0xa0c5418a071562 0x1f841868ced116a 0x23b61c4835310c2) (w 0x83445681e704f5 0x5bc19f895300e2 0x144420081330286 0x2ac213dc96d0a2a)) (q (w 0x182423e827b14de 0x1bcc3c486670c1a 0x281c37586e50d36 0xd4c1ac87fd11da) (w 0x1f84676830d0712 0x22d44308875106e 0x153213dca0d02d6 0x1aec13d433f88d2))) (q (q (w 0x12b427c854684f7 0x20de25281628713 0x151c2a484fb08d1 0x280e15d8ac091db) (w 0x28c638086f11331 0x22d2519c28f164d 0x265c17c416b82d6 0xc440e982f8932f)) (q (w 0x9bc0b482fe8623 0x2a4e10b88ae9507 0x1a34558c13b1a79 0x340e07c8d44988f) (w 0x120a524c2171491 0x24cc43a4d3d8e6a 0x229c342881f10c2 0x34fe130838a9267)))) (q (q (q (w 0x1b04379870b0672 0x21d449982bb1576 0x207c13d884910c2 0x24ce4c388a70d0a) (w 0x182a6a2c61708ad 0x73c30ac6070c2a 0x1a34349870d0f22 0x353e18583091a93)) (q (w 0x83c6a78d3f05f1 0x1e2438586ed0672 0x292455d86c10de6 0x21d441088a90576) (w 0x194c13d884910c2 0x229c342881f02d6 0x120a499c9330c66 0x181c30586110182))) (q (q (w 0x34fe39a8abb0f12 0x73c10b8ab11585 0x6ec346870d1a7e 0x1bb45f0831103aa) (w 0x222415d86c1158a 0x212443088211152 0x229c342881f04f6 0x21d4499835506ae)) (q (w 0x250269fc9871166 0x183468046d58daa 0x2f8c6a74d018c12 0xaec1ab82f90706) (w 0x154523859a97c7 0x1a3c0628d009a9f 0x73c10b8ac31a9e 0x1a4c38687910c2a)))))) (q (q (q (q (q (w 0x7540e981bb0d1a 0x1e2436d86ed17c6 0xaec55d86c1147e 0x194c41088a91112) (w 0xd4c4538685103e 0x34fc319835506ae 0x212443088751266 0x181a499c16b04f6)) (q (w 0x1d740dd81cf0c26 0x20403e868e97c7 0x34fe10782689a03 0x179c2f283d90afd) (w 0x17e22bfc2430492 0x1f142398d4f8b82 0xa0c147828d1162 0x2fbc4cb8a931aaf))) (q (q (w 0x2a4e2398548932f 0x854107868f17c5 0xbec19d8339017a 0x1c044b786f10f0e) (w 0x22244578d570716 0x74c0ea88211152 0x1f124cbc67f132e 0xa340bc88b11526)) (q (w 0x1c041c5838d051e 0x265c10b83390de2 0x22cc4c3867f141a 0x9ec424816b1266) (w 0x151a4cbc87510c2 0x35662628bef82f2 0x1b6c4f9816d04d5 0x73c303878f16c6)))) (q (q (q (w 0x1b540e9868d0e1a 0x183433f88211152 0x179c568839082db 0x1ba44b789c90e02) (w 0xbec681868c8dd3 0x5b410a86e90622 0x199c2d585c11162 0x22244578d570cd2)) (q (w 0x5b633f88211152 0x1f1410ac4731609 0x1b54147828d1162 0x1dbc4818cfe8dab) (w 0x16ac5f483f30b36 0x1dbe33386690c1a 0x174a4f9c19919d9 0x2a8428584a50f5a))) (q (q (w 0x152453e85470836 0x16ac37482fb13e6 0x22ac3b785d90cd2 0x1b540e985930cfe) (w 0x129643088b3042e 0x1da4252828f0edd 0x85c36a81d30d26 0xd543fe8a0d02da)) (q (w 0x265c1a9835706b2 0x208445489870cfe 0x9ec424886110ea 0x5ae459893302d6) (w 0x15242a38d531699 0x9ee23085fa82db 0x5aa252c1990a8d 0x23c456d416b93f2))))) (q (q (q (q (w 0x14b6342852c8dab 0x1ba62d4805f0a2d 0x138e35f874109c5 0xce235fc46b18b9) (w 0xaa4411476f842e 0x8dc13c47ad8556 0x24ce0ed88f180b6 0x265e0b5862d1159)) (q (w 0x24ba4f9c10312a5 0x11c45254a0d9066 0x2d265a485be95a3 0x17ea2dfc40d0b7d) (w 0x150a238c58308e2 0x29cc3334b639542 0x3176680885894e7 0x166a67fc58b0759))) (q (q (w 0x29b42a34b95972a 0x23b60ce88ec9aa7 0x1fd26abc60f1019 0x88460d4d5d861e) (w 0x35861468a1e9abf 0x228a660c1491981 0x14ec29e84cd0892 0x35962c28cf09ac7)) (q (w 0xe0259ecb3d05f5 0x359e1a68351049a 0x1a9e00186a7027d 0x24c13f4d698186) (w 0xe4c1cb84b69ad7 0x35be14b83909adb 0x2abc3c94d718616 0x1bf41b64aaf8202)))) (q (q (q (w 0x1bf60488a3886db 0x1a9a6b9c3090d19 0x330a6bac07f0106 0x94c6284d778456) (w 0x24c1404c5184b6 0x35ee03b87b89af3 0x358c29d84cd0fa1 0x202c6438ba09ac7)) (q (w 0x23ac63e8ba09afb 0x2e866b18d7d0a46 0x1f3a6b1c3ef0089 0x307660e87c3088e) (w 0x27426bec2830f51 0x33416449d1922a 0x162415585fa819b 0xa7c13e4d7f88ca))) (q (q (w 0x1ac1d6429f8442 0x28240aa87da9b03 0x360e042817482ab 0x76c13f4d8581ea) (w 0xa3c3d44d878546 0x336e0068cda9b13 0x1f3a6c5c49105d5 0xaac3dd4d8d80ee)) (q (w 0xd9c3494d8f8552 0x364e223891a9b23 0x1efa6cac3751965 0x2c3a6cbc7d1061e) (w 0xb22587c0630b3e 0xdac4744d998392 0x147438c4d9b9012 0xd8c3494d9d8a42)))))))) (q (q (q (q (q (q (q (w 0x14ec2228d9c9b3f 0x1a6c3a98afb1222 0x32ce1bd8cb295f7 0x36862ae85590c7d) (w 0x368e6ce8af30719 0x13cc22c806b015d 0x36961e983b688b3 0x57a690c1451a41)) (q (w 0x24bc6cd4da780d2 0x2bf468c4da9871a 0x36b6035815a9b57 0x49a6d7c37b1b4d) (w 0x282c4714db181ca 0x2d461928b509417 0x28ea6d9c0e50255 0x2c021cac393072a))) (q (q (w 0x359251dc67f051e 0x162c6784d658556 0xb3442c4cf18556 0x5140a088269b6b) (w 0x27864f082fe9b6f 0x2ba16bc2d70cb5 0x1a0c6c44db980ce 0x63c0ca87b89b13)) (q (w 0x24b6496859a832b 0x208a6ddc04f0d1d 0x35744054dbd86de 0x1bee37d885e9abb) (w 0x36fe286830f1945 0x370627e80e70255 0x1d626e1c18f1351 0x37160068009001e)))) (q (q (q (w 0x306a6e1c6851b85 0x56a6e3c5f704b6 0x28721bfc37f04b2 0x172c5754dc99426) (w 0x372e1258cda95d7 0x23826e6c13902e5 0x1ffa6e7c881042e 0x3d43f54dd182fa)) (q (w 0x37164678dc49ba7 0x37563ef84df1145 0x11243e884df0f6d 0x375629d853d1baa) (w 0x23aa6ebc0770f81 0x22926ecc7ed09be 0x20226edc7fb0a46 0x22d26eec8e90a46))) (q (q (w 0x2de26efc7ed099e 0x170464c4de187fe 0x100e50e84029933 0x317c1a68b2b0d6d) (w 0x162410546b78292 0x37961fd84369bc7 0x14ec29f84471bb5 0x266e042899a9bb7)) (q (w 0x379e442821711c9 0x113422784d70e31 0x37ae1a9815c9bd3 0x27626f6c8c7196d) (w 0xf0c49149d9922a 0x37c62c28c1a9bdf 0x169a6f9c1430ec9 0x114c52f45a78b56))))) (q (q (q (q (w 0x376c6ee8a8c9beb 0x1e9a6edc9150e9a 0x148c3a24ddd8b5a 0x37e60d985a89bef) (w 0x31f663e8523190d 0x22ba643ca8d1236 0x133c3fe4c7598ea 0x97465444cf8faa)) (q (w 0x97612e841e9953 0x313a20fc1a90bad 0xac5fb45d7874a 0x34e0698cae97ef) (w 0x2ada497c683125d 0x32444df452b8a56 0x2ade2ac8b42937f 0x325a310c1c90c41))) (q (q (w 0x35c6584b43893a 0x1dd62ad8774989f 0x16ea604c5311811 0x65c5df45bb8ab6) (w 0x16f62ad85bc977f 0x361264bc1971a81 0x14c455a452f8a5e 0x2d262ad8b48956b)) (q (w 0x15fa3cbc6730f2d 0x6b415c41b98372 0x15fe2998c008573 0x2e8235bc3770d6d) (w 0x19f429545298a52 0x2e8633f8d608a57 0x2c5a580c67f1601 0xe9c4224b178cea)))) (q (q (q (w 0x29c2600c5150916 0x1fa447388b11972 0x32be1288cda94e3 0x32124b0c61112c1) (w 0x32c60e686671752 0x8d26a0c1d10609 0x15dc2fe424b8496 0x1f4426987b69ac3)) (q (w 0x150c5be8c6e9b0b 0x188e3338a2f0c46 0x11e653d84790a91 0x29ee16e8c930609) (w 0x151a637ca8b11bd 0x1b542a44837906e 0x151c27d84ac8dab 0x35b66b688889927))) (q (q (w 0x6d25fec25b17f9 0x133443b4dfb858e 0x1dac52f4dfd90ea 0x163e2c789be8ed7) (w 0x197c32d85231aad 0x1161f48044937f 0x6560ca8dd10f8d 0x221443b8abd0fed)) (q (w 0x230c26688b487d3 0x236c14887ca9aaf 0x30ae61587fe9ba3 0xcea32cc6ef0cb1) (w 0x37fe1b086ef8272 0x37364428dcd1019 0x208c65184cd19cd 0x22c426688be9c03)))))) (q (q (q (q (q (w 0x37f44414e0391ce 0x38160e88a049bfb 0x336a703caa71009 0x247448d4e098442) (w 0x23ee47d8c6e9c17 0x36223ebc31d0fad 0x2aa46ed4e0d86a6 0xa3c1344145828a)) (q (w 0x383e18e87e49bb7 0x10ea47dc53511f6 0x5141a7808900c6 0x364c2208353113a) (w 0x5166748d891c16 0xd4c1828d311995 0x31bc6c486db060e 0xb1c028828f0d82))) (q (q (w 0x23ec0a287550206 0x51646d818900a2 0x37b43d483530691 0x2aa437e829f0506) (w 0x1104043889d137a 0x8a46748e0b1b26 0x33bc070812c8693 0x10f41e683df07c6)) (q (w 0xc1404781db053e 0x364c1838441113a 0xb1c6378ce91c16 0xd243aa862f0206) (w 0x236c0c488fb028a 0x133431788ac81c3 0x265a070c0e10207 0xa7e26681458c5e)))) (q (q (q (w 0x2c9c30785df0cb5 0x33a43d188df06b6 0x38443e8189122a 0x386070829f11b6) (w 0x28321a4c4011139 0x62402887e5063a 0x8bc1128cd087c7 0x3834070834f069a)) (q (w 0xb1c0d9422580a2 0x2272117c34f069a 0x1d54223882f07fe 0x1d4c28a85170a7e) (w 0x8bc1a9838f0e12 0x14fe028828f044a 0x52c3aa48fb829a 0x14fe29f88fb141b))) (q (q (w 0x2fd2085c10b13e5 0xc943808305121a 0xdd41068cdb071e 0xd4466a88ab06a6) (w 0x31cc163862f045e 0xa3c07082250216 0x14fc26683e300a2 0x5340a58c72844b)) (q (w 0x62429f84cd044a 0x26cc6c4422591b6 0x10044cd889c87c7 0x14414f851707e6) (w 0x49a29fc189044a 0x1f9247dc0df032e 0x24bc0ae831d032e 0x1c041a989b3123a))))) (q (q (q (q (w 0x33c48a8d8919d2 0x8943aa829f0a2a 0x14fe0c480510a7e 0x89429f814707c5) (w 0x50c1f1499b80a2 0x144112853f0eaa 0x89646d81891336 0x113c1f1cb911b39)) (q (w 0x368440e88870ff6 0x1e546c98ce9151a 0xf8c605453f922a 0x1ff441088891152) (w 0x133426d862f112a 0x26f41c683170a7e 0x245414187010e9a 0xd3c1a983770f52))) (q (q (w 0xd2428b43e38452 0xd261f1829f1b26 0x3821f1c22d0809 0x22721a4c2250692) (w 0x101622084471552 0x26cc6ce8af30a59 0x51c14c8295100a 0x20b448a8ce5127e)) (q (w 0x33a426d88c51116 0xd261a4814d080a 0xe3400783071959 0x42c66a835306ea) (w 0x1f8445582c7045e 0x113c6d1440592a6 0x33a45468701052a 0x40c29fc9150f52)))) (q (q (q (w 0xdd466d880503de 0xd4466a835306ee 0x231c3aa82c7045e 0x221e416888b118a) (w 0xcf41588b611365 0x1a440b9804f1586 0x3d407f87e51562 0x11f424889910e32)) (q (w 0xebc25a84b101da 0x247444e808f087a 0x1a74220844d089e 0x2a346c9869b0e7a) (w 0x265c49886c119d2 0x21f4462888b105a 0x1d5414f89f10172 0xd2411280e1110e))) (q (q (w 0x8ac163835081c3 0x221e06a89ec844b 0x221c182830715d1 0x283248ec4cd058e) (w 0x14fa4cdc0e10692 0x20144d98dc30532 0x3843aa829f0286 0x21f4462888b105a)) (q (w 0x3860c4899b0692 0xd2609589f5024d 0x3aa070c0e111b5 0x5c6dd40eb86a6) (w 0x38446e453f8376 0xb5e16b838c81c3 0x1d924cdc3570d25 0x6bc30549f18296))))))) (q (q (q (q (q (q (w 0x21c5af49f3835a 0x28364ee8a7a93eb 0x896112822b1875 0x133426f88330809) (w 0x29ee18d8d6e9067 0x6ac0d68ac3102d 0x25fe4bf83ac95d3 0x11045148a9d1291)) (q (w 0x2a763d78ce91206 0x3264510824d0c41 0x2d7e10d833c95e7 0x2d8615281db04f1) (w 0x26d648a87011369 0x8ba5fac0630a2d 0x2d141124847908e 0x31be1d48ca69877))) (q (q (w 0x237c3d7878b1401 0x1d5403183510562 0x145428b847d105e 0x18c6be827c9933) (w 0x196a653c51700ba 0x17ae307863f0bd6 0x11043ca87a30506 0x38448d89150f52)) (q (w 0x326446f884706a6 0x8bc5fa834e9933 0x7fc55c85f6845f 0x3542cf830503d6) (w 0x212c18385150a2e 0x237c3aa82c706a2 0x30ec1178353168a 0x7ae08180e11932)))) (q (q (q (w 0x2274402808515f5 0x1004416888b115a 0x2bee0da8b4a845f 0x8be0318a97045d) (w 0x18240d7839912c1 0x12141d683cf0c16 0xac43d48285045e 0x18c1a7835106a6)) (q (w 0x20bc18b831b15f6 0x25dc4da8da108fa 0x1e2c28a85171752 0x24c43d7840f0f2a) (w 0x144546891b122a 0x38454e80e103d6 0x6f2081c10303d6 0x10142bb81ff123a))) (q (q (w 0xa0c18e85fb1822 0x1ea44da84410e02 0x329c1b8891b122a 0x211c4bb862f06a6) (w 0x3840f5810317f6 0xd4c3178ca71066 0x40e0f58103108e 0x2bf43498d130f51)) (q (w 0x2cec0d783991a32 0x368428a83d908fa 0x1e8c18b831b0c7e 0x2a3448d8a8b0f2a) (w 0xa7c46f860f122a 0xb845da41eb8206 0x1a1c2468990845f 0xb86005804b0916))))) (q (q (q (q (w 0x2e240388d390e41 0xb842038421087a 0xe4c416887d01f6 0x12cc258801f075e) (w 0x11f425883d108fa 0x368428a85171752 0x1a6c39e8441081e 0x2a74546891b0f2a)) (q (w 0x265c26689151262 0x40c07081eb0c5e 0x7ae22b84368207 0x257c1b585230f49) (w 0x5240a5814d0eb6 0x379c55e880685c3 0xfa44d886b5042e 0x110455444058a6a))) (q (q (w 0x1444fa891b190e 0x4cc02f8147080a 0x1c42f58dcc9067 0x1ad4141820d04fa) (w 0x1a6c22089b10f52 0xfa448d87950f46 0x14429a89151262 0x20cc3aa8143080a)) (q (w 0x14b2202c2e10266 0xa7c20245eb860e 0xb8608180e105c2 0xdac29184cd0d29) (w 0x1d6c317895f12a6 0x40c50a81490296 0x3732202c2e11426 0x26fc14e88931a02)))) (q (q (q (w 0x1ae40dd85bb0dba 0x26411d82cf0636 0x1ad43d48ac1071a 0x368449089b118fa) (w 0x1e543d1869b081e 0x2a3448d83e90e02 0x14d457489151262 0x2e406c81430b26)) (q (w 0x284c50a81330eaa 0x17641708405053e 0xc1214ec10301c2 0x26d40da81b1060e) (w 0x31cc2668b2501da 0x40c099814b029a 0x36d43d442e1853a 0x17341a9837d0e2e))) (q (q (w 0x198c333839307a2 0x11f4520848d0962 0x1840a3851115b6 0x4cc57489970eaa) (w 0x246c20789310e7a 0x24543ca8da1151a 0x2aa45898bde8727 0x2e1c64443e98266)) (q (w 0xd4c3d482830bf6 0xe8c24f8a650cce 0x1441f4884d1522 0x11045d489770726) (w 0x40c498891b0d36 0xe4e170829d01c2 0xc140ff8ab90bf5 0xc1c06880d7189e)))))) (q (q (q (q (q (w 0xe5c6c541ff936a 0xa0c25883cf1352 0x10f413e83af079a 0x2fec11b887d1626) (w 0x2ea45488da103fe 0x1a6c39e8441081e 0x2454498891b0f2a 0xe4c00580d9151a)) (q (w 0x38432981030266 0x7fe1708997053a 0x18603080590d11 0xb8414f862f03fd) (w 0x19a40a1837c83ff 0x28545eb81b3165a 0x7fc2e08a2115e6 0x384509829d05c2))) (q (q (w 0x144a081c1890206 0xc1c6a041ff87f6 0xa7e2328d3a853b 0x29b2170c531115d) (w 0x2d0c245439387f6 0x1016171830487d3 0x2c645bc83c71425 0x145236ec00507fe)) (q (w 0x14c44cb48339502 0x247629888ac9127 0xdc465849618c5a 0x2c6c1a286669353) (w 0x28124dfc3ff0b52 0x22724fac1e30126 0x60c3ef45338a66 0xa041008e088fbf)))) (q (q (q (w 0x5240b04a8184fe 0x25863178960953b 0x22c255cc53112a5 0xb1c5a54ae98a62) (w 0x26b452089aa95f7 0x2c4e005896d1702 0x199a5a2c14d0a2d 0x2d340e4825b145e)) (q (w 0x2d2c5db85d29697 0x2b6a5bccb81169a 0x145a5c3c3a7082e 0x16ca554c4011552) (w 0x269c53685411226 0x16ce40f84611286 0x25fa5dac4610a91 0x2e5a273c4e709da))) (q (q (w 0x1ed2276c7b30ac2 0x139a3d9cad70ac2 0x17d2273c46109de 0x21323dac5610ac6) (w 0x2d3256bca91093a 0x2e5e2778a690836 0xa445dbc5310f89 0x14c443a4bf595d2)) (q (w 0x25b4315853290eb 0x207c4638a5c8a67 0x12e421b496d8c56 0x150c299896d0a22) (w 0x14c443044b9903e 0x3040b7496d92c2 0x280418882cd13d2 0x155c1a582b10592))))) (q (q (q (q (w 0x165c1a9820d0732 0x2584337865b0b36 0x349c0cf43118c1e 0xc421cccab90b66) (w 0x1bb44e68787131e 0x1e143bd877d1252 0x15d45fa85770bca 0x1c4049802b0dce)) (q (w 0x19bc4e78d27078e 0x16b4009855112da 0xe6448e82e115d2 0x2a8455c889318be) (w 0x269c5c08a6d1372 0x15240bc84b912d6 0x4cc29989ad103e 0xc4628883f30a2a))) (q (q (w 0xc421ccc53102d5 0xc4625c889313da 0x15d421e8b65105d 0xf7c1f580d901b6) (w 0x1274245850b123a 0x29b455088930622 0x269c40f85331702 0x2dc2188c4b90aa2)) (q (w 0x31b2298c5331226 0x24658837906e2 0xac2ba85830b0a 0x258431889cf078e) (w 0xc445bc8b4b0aa2 0x207c5c08a6d0a62 0x145429984b9134e 0x2ae44f683988b67)))) (q (q (q (w 0x12e455489610b66 0x15d431843998a66 0xf7c4e3843d03d2 0xe6424e850b07d6) (w 0x14c42a8831116f2 0x269c4b08aa114da 0x207c29984b91702 0x231a188c81f0a86)) (q (w 0x207c53483998c56 0x14c64b088688973 0x14c4504869f10f9 0x4340178a0514ae) (w 0x258440f814f0332 0x14c606880ed02f2 0x1dc52f86ad02dd 0x1daa0b7c7cb1ba2))) (q (q (w 0xa0413f820d0506 0x23642d6816f1642 0x110446d881f0cde 0x115422d846308c2) (w 0x43401788df103e 0x20aa086c0ed12c2 0x42408e81c1174a 0x10c426180d1021a)) (q (w 0x144409983f30866 0x12e422d89ad0a2a 0xc44315817908aa 0x25a2086c533103e) (w 0x18ac0868485118e 0x436299881f0622 0x2c6c242855f12d1 0x47622a84611242)))))))))) (q (q (q (q (q (w 0x12e42a386270219 0x14cc188811d08aa 0x4243aa410d903e 0x118c2988c5f033e) (w 0x2dfc4d6862b0a8e 0x1154230845b1242 0x10c426180d10866 0x121428a8b970a22)) (q (w 0xc44086897712d2 0x335a084c533103e 0x436337877f1206 0x2fd42bb8d0d0dcd) (w 0x16b43378a5f0bc6 0x183c4b5411d95d2 0x25b4086811c82df 0x2ae448e84c51372))) (q (q (w 0x1444218889313da 0x1104550849d135a 0x25a4230845508c6 0x14cc40f8311134e) (w 0x15444dc816f12d6 0x12a2086c10905c2 0xd2c1648aa505be 0x166c32d820d06a6)) (q (w 0x1dec3be89cd131e 0xfcc2188ab9023a 0x19bc4d6851113da 0x25a4231844112c2) (w 0xb842d68551134e 0xc44230810915d2 0x2ae225cc533103e 0x14c61e38431168a)))) (q (q (q (w 0xb222d9c4011689 0x834633834b038a 0xac5fa826b0aea 0x2e8c21f86e700e2) (w 0x207c230846312c2 0xfcc287892c8bc7 0x263c32d83530bc6 0x1dec3be86db139a)) (q (w 0x14c455c811d0f0a 0x110433784b9090e 0x15444d3896908c6 0x118457482e10b5a) (w 0x4242d9881f0622 0x247408688930a66 0x4244dc816f12d6 0x179c10685a6821b))) (q (q (w 0x1e3436d89c904d6 0x2fd4302866f0f1e 0x2c6403880930dce 0x224c5a38531036e) (w 0x118457484630882 0x244c5dc881f0622 0x14cc490847d0212 0x4345b68a130a9e)) (q (w 0xc4423089b902de 0x18940848533103e 0x2fd451186e6821b 0x43448e411d8506) (w 0x424449410d8212 0x1b9c03b896682df 0x15dc2ba81d103ce 0x2ae4187829b0d32))))) (q (q (w 0x1444218816f13da 0x2ba44b684410cde 0x5e44dc8463176e 0x2c4c2a88b790a8e) (w 0xc44230810d0212 0x127c3188533103e 0x25a422a89611356 0x269c086831108c2)) (w 0x5be299881f0212 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(34,8892123369431062618246),(40,11677712430),(45,96768768655499),(48,8486466158036507517062),(99,13652112894997371207764),(100,534854176828936409132123234440),(102,100067639189653),(105,103366643605651),(112,614090803521052000414520320094),(117,1441255797023572000),(123,316949224343168704206558650393),(129,614087779472288341232139903070),(132,1761375),(133,6752197464743073595478),(134,2064479),(136,117659959230615),(137,12322934001327489499150),(142,594275904026193767426807291953),(162,12483747926),(169,212523165492200682788326650029407069528578917757329434),(170,136351656902713),(181,117660227911766),(182,9335169519364047372441),(183,16644915295),(189,10551960978765352484889),(201,436900844592824345),(202,123155772473377),(211,80273610948643),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,111234457636805685535023149),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,23757406307),(235,1324083581899038726),(236,1324087979945549830),(244,100067437764751),(245,8892357580805170086086),(246,1035927981128999046),(255,115462614130842),(266,132506251927697),(270,10994736874783114616842),(271,10994736881380184383498),(274,71031291808897980798419078),(279,16980025523),(280,837765199746654346),(281,1053944579064430763),(282,1053937981860438154),(283,1053944578930204810),(286,16616688737389691836617105506075492358),(290,1058448728716075162),(293,1053939631262097546),(302,138554573168781),(317,1085495068646301872),(334,824256598410469415),(335,132505043869835),(348,2028404386284037923462673126735878),(352,11289668611578937106450),(356,100067639189650),(357,56221839838157080735432850),(362,96768767647759),(363,940931148645387671458032295968),(365,102816753819818),(373,307039356319737415769300418588),(392,1704031),(394,11806492700365566509081),(399,614054529363309102598229131288),(415,8412728726289198088337),(420,455612715245090992391564951686),(438,2515266397298923014271456770277404),(447,623978908407807981102010941588),(451,2150183021712667094620374800023562),(452,1121528813669064864),(457,9187505493132019622091),(458,355821206349496334),(460,1876183),(463,14794739153262386675778),(475,1468216364308684806),(476,1468220762355195910),(477,1085485721589465289),(496,1049465171377447046),(497,129207784300683),(500,72543851175597252340236432),(507,1486230763086635018),(508,1486246156249423882),(513,8671005666816961405067),(514,6973693518111768363158),(520,2535600816102142132265419658395682),(526,123708816752781),(527,1819518574713471015),(555,1085492868750647503),(556,41376846295523683989673003941455052936),(558,1121528814205788361),(559,1026937277300465809),(564,1026944424327389329),(567,96768768532615),(568,1085494517279621265),(572,5030631860934444735308793803636880),(577,1522263958689046546),(588,316950432973831391612175253536),(594,123709554925721),(598,1085492869623087264),(606,118211392684171),(615,7895909108658951888924),(625,2434136767347830231678982132613144),(627,626470506145563418837789630671),(628,1121521666105204940),(629,1026940026482163865),(630,623996742093032377856596467912),(633,1121521666105114777),(642,1288077327754256416),(644,1117015867454570648),(646,819754099772031030),(652,111063292403859),(660,58491143595836943550005854831098126368),(661,12987052816778052313120),(662,6510051384),(663,10551929466763308433433),(665,1687647),(667,931039717589282765553613340744),(671,16616688715104353277841031299877453839),(672,69521536640073127620591777),(680,1917155),(681,1859767),(682,136355885244595),(695,128106460790951),(702,1621357445551554600),(703,576504186167099414),(710,1080992019110232232),(711,623996742093032377854448730280),(712,1117024664621220008),(729,13893066891),(733,277331515939561726010775109666),(734,307042076882487431396084695084),(735,13429788193594314154028),(737,132506923409578),(738,1085496717980573866),(743,139101979771053),(744,1135039063399416012),(745,1080994218401956012),(746,1135037413930401964),(747,9298244509318174744777),(757,12415934524),(778,112443752373287389384572978),(783,139104932561077),(784,1139547061341356205),(785,626472622134714151108481548432),(803,139104932954329),(812,2329668603827925542803029412029136331589442111276283396130),(821,9335169523761154588851),(824,28455207006),(835,14351864145614343323654),(836,8486466158039661658246),(837,14499438098204019736582),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,2596457950850820294415753547317280),(843,3449143),(845,3514655),(846,3547451),(849,3481873),(850,3547417),(851,163425615864559321056148537350),(852,3318043),(853,3514653),(858,4722789854223926640666),(859,139102583742621),(860,14499591230488700059682),(861,14362001441),(862,14794739135668052885538),(863,1085492868750647441),(864,28992077918),(865,229255959691314),(866,3186983),(869,3186987),(870,4722803383716721328160),(872,38687840053155602192662542),(873,32644945066125572801159182),(874,8412728726839088545952),(875,3481903),(876,232756908816962640674497576974),(877,3547439),(878,8670902062032614441095),(879,3186995),(881,1441255793197776928),(884,129207784521867),(886,3547447),(887,1414163272303001629),(888,3383611),(889,3416379),(890,3039547),(891,32644945066126123295170586),(893,1117005969499996217),(894,932341341543014539),(895,80273610948675),(901,3547457),(902,3187043),(903,2028448957264014187361744988487686),(904,3187015),(905,132506923581645),(906,3285347),(907,14942313105852063088706),(908,15052993570294320398402),(909,3285353),(911,3318087),(914,3318091),(916,3383631),(917,3481935),(918,3514703),(920,3187027),(922,3318099),(924,1117015865104793657),(925,3449175),(926,3514711),(930,14020088512500718198876),(933,80273610948709),(935,111611974123661),(936,299616552193190518950048956448),(937,3514721),(938,126453636219014),(940,1080944184179867760),(941,702641815480746012),(946,1116972981198831736),(950,132506722107441),(951,11585037196439035723823),(952,3481963),(953,132506990485680),(954,277331515939597768003812868140),(956,1053941280395296874),(960,16980541501),(961,1441220604195176496),(963,3383667),(964,3416435),(965,3449203),(969,1288077325875019802),(971,37783396497499936803749944),(972,15532735037343984713784),(973,76171219020309195453202601),(975,4722803380417313587217),(976,576509136654090295),(978,563016480183779388),(979,4722929496601989464156),(980,576512433376854048),(981,136351858475181),(982,8892294512816187121750),(983,28186771550),(984,122408203798455938494070850),(985,623996742093032377856596476104),(986,16175112400),(989,1026919683100868776),(990,9298244509318174605513),(1003,5608467799828595679289),(1004,1121521665433665631),(1007,113259898847265),(1016,11806492700365767835677),(1031,1666395639304904723),(1032,927821796849270862),(1034,819735405792378934),(1036,837749804301860922),(1037,13557276811),(1039,1835103),(1041,963869287847886934),(1043,1008886590141939808),(1044,9335174030109963845837),(1045,7822338331537795268742),(1047,1053958323832209555),(1049,119311374172306),(1051,8301994203254759858316),(1053,11843386218203490943024),(1055,1135006073687965820),(1056,9297978754050212732982),(1057,297137346941367964621597106216),(1058,1053955576193826954),(1059,6936818045462168944774),(1061,4612231002364838346784),(1062,1053959974777635020),(1063,1116992771535577142),(1064,1067478470241165512),(1065,15089733922307694616582),(1066,1441220608355901472),(1067,14315123789751940145186),(1068,14905419600110645796898),(1082,117660227199034),(1091,12550594707),(1131,9298276004824792498293),(1142,125359426314385),(1143,12322934001327489499206),(1144,8633913992795529773222),(1145,113813011112078),(1146,1360113478899417105),(1147,3383583),(1148,2629919),(1149,55616380669045303061651592),(1150,563001633689305117),(1151,1292603465826435104),(1152,38689094467781960545779726),(1153,3449209),(1154,3088705),(1155,38690090862208706440200224),(1156,11806425166162566578193),(1157,29319919527920163138961440),(1158,3383599),(1159,12987084341976047943712),(1160,193520556769360),(1161,129206979223647),(1162,27717009502),(1163,4722911482202540408888),(1164,188022327394323),(1165,4722803383716452892704),(1167,15200693644017212915768),(1168,15772303567),(1169,8412692695292820635790),(1170,1711436585998450748),(1171,4612194984016132948048),(1172,3547423),(1173,1058448728514674830),(1175,1441214006924009504),(1176,28723642462),(1177,70729023460506727251017897),(1178,1080949679992578107),(1179,114363101405199),(1180,11142315338119512449038),(1181,15033565217),(1182,911162559004888571988586995760),(1183,1020099166546597750554042433568),(1184,1396182408629731366),(1185,1035945575999725773),(1186,2629947),(1187,4612122900030594367530),(1188,1139543212648366288),(1189,125359426371738),(1190,247617025508219547944967749660),(1191,1139543212648317130),(1192,1139513522008596634),(1193,963850593868234838),(1194,55314591967526261657600136),(1195,2892097),(1196,102816485294234),(1197,86322065752122),(1198,2580767),(1199,1134987379708313724),(1201,1026944423991443609),(1202,13893214362),(1204,1026944424327389391),(1206,14362075190),(1207,3383607),(1208,940873120095347681622732800057),(1209,2629943),(1210,2810167),(1211,2072805),(1212,2810143),(1213,28413003779752411122581526),(1214,3383639),(1215,626472622171585122908642083016),(1216,2547999),(1217,1292580925502537766),(1218,963870386218524806),(1219,1117010367546572857),(1220,1396148323769171990),(1221,9150593984536427307062),(1222,2892119),(1223,3416445),(1224,14315123807345938333762),(1225,13892796555),(1226,1058448728581857446),(1227,14362820694),(1228,1414163272303042586),(1229,123616354679162591376637986),(1230,136353804197974),(1231,2744607),(1232,2951834874649145196561),(1233,138555109933185),(1234,16644833409),(1235,15369683039),(1236,9335169526509195452597),(1237,1139544862251368652),(1239,1040432130981970062),(1240,138548934582331),(1241,126456320720957),(1242,76469281002095402809753632),(1243,1135035759427665981),(1244,136353804124255),(1245,623997044324487280414646984908),(1246,932347939015483531),(1247,604187283391430093873675198619),(1248,134702658117778),(1249,126456320720923),(1250,576512431497592846),(1251,132505715417264),(1252,3481969),(1253,1139544862251368657),(1255,1040445877024571527),(1256,4722789852024097996817),(1257,596758434119240261596547211430),(1258,4612208486565724749856),(1259,3039543),(1260,4722911475605470642232),(1261,113812742193233),(1262,102816753819802),(1263,1855553419247812640),(1264,16624574905800796888285198),(1265,8633918497494601515146),(1266,1085492869623087313),(1267,2028404384168011861222355525255174),(1268,2170465435547780508135207559380998),(1269,13872528070708245995576),(1270,14094393491),(1271,14429937811),(1272,9150427318911669158008),(1273,24830951459),(1274,70729798237272470224715911),(1275,16643981398),(1276,2039894),(1277,983126),(1278,1117021357562339383),(1279,936862532081139847),(1280,1666400589724663858),(1281,4722789854223926747162),(1282,8633913992245169733770),(1283,1396148323836420118),(1284,136349642858551),(1285,9150639005139001606187),(1286,467997858884264306003884032134),(1287,113813212414094),(1288,1414162722278686746),(1289,1884387),(1290,129207784136843),(1291,14430150858),(1292,15772278938),(1293,72846488503903778604712080),(1294,129207784038539),(1295,11806492734450561318944),(1296,1139543212648317098),(1297,932356185352691847),(1298,1058448728581857422),(1299,123708950970513),(1300,139104597450987),(1301,2040035),(1302,1855553418979311648),(1303,136355885293748),(1304,1445688469694636058),(1305,4612194976866287083552),(1306,9335174029561348923596),(1307,103915594293390),(1308,96218677321870),(1309,4464621024276342235168),(1310,788221204657979531),(1311,3416427),(1312,134704537428114),(1313,1085481323139809415),(1314,788222854663643278),(1315,16980082797),(1316,38689574254271261716135983),(1317,1085497268072218825),(1318,1135020363916157006),(1319,132506252411087),(1320,129206710821018),(1321,139104932765884),(1322,1630387734752092202),(1323,131953073455153),(1324,131951059410991),(1325,14020088508102268911676),(1326,8412728726839155613899),(1327,13577366650333239574576),(1328,1040449725315760270),(1329,1080963428250878096),(1330,74962293209726508034818248),(1331,1103507267595632840),(1332,1026944424662982860),(1333,851282596235452572),(1334,1121521666642092236),(1335,1720347),(1336,7626810007715084128178996790558776),(1337,113648361943023546266353720),(1338,129206576603334),(1339,1914056233065988110),(1340,1049464071731683532),(1341,11806492734449621663761),(1342,15101141152),(1343,139104060383445),(1344,68915671633582329186009230),(1345,767614100285683728870908674075),(1346,819734300642893839),(1347,1288077324331466777),(1348,37782400116582886655795214),(1349,563016480183746616),(1350,4722803383716721393696),(1351,16980541613),(1352,128656954998988),(1353,132506251952273),(1354,1441220603993653277),(1355,139100771664029),(1356,8855450584058294812829),(1357,916185040805901156987932467227),(1358,846779544820154508),(1359,13356005721448725102666),(1360,1026944424662892697),(1361,931027632500442595834974175257),(1362,134702725243050),(1363,10551960980964577091606),(1364,13960339595),(1365,8892294512816187367510),(1366,102815746965565),(1367,3209985700644520198170),(1368,14351864159359312551942),(1369,13577312604388730871887),(1370,3247018808627060539418),(1371,36271648728982117673140258),(1372,963850593868234847),(1373,27918336094),(1374,38690238350587407785787421),(1375,15200693646216236204092),(1376,4722789854223926706202),(1377,4722789853673566847002),(1378,4722789852024635015190),(1379,38690090763120168722120729),(1380,53332488683545),(1381,114363102478471),(1382,1085496717913743495),(1383,15101198369),(1384,1085497268072161425),(1385,1950088878576943126),(1386,8486466158589753508040),(1387,1053961624179294412),(1388,130307229155533),(1389,14363033802),(1390,11806492736649853075488),(1391,10537295955),(1392,1441220604195110944),(1393,15772336333),(1394,139103993028781),(1395,1396163716999209010),(1396,131955757547615),(1397,9335174030110903369933),(1398,1288072926284955665),(1399,11806492698166207709209),(1400,1288077323928805393),(1401,76473708761182573218447534),(1402,1654811),(1403,139104597008565),(1404,614427),(1405,626468388938756412872705859722),(1406,15089999657227509891106),(1407,139104932552885),(1408,544987235649716256),(1409,9335174027361922941128),(1410,123709018054801),(1411,123708816728209),(1412,1053937981860438159),(1413,123616539322239865447612450),(1414,1049465718582927530),(1415,130305953980587),(1416,792729752825897095),(1418,145657470096019569166547312004427082432546),(1419,4612194984015461744688),(1420,129206509420686),(1421,9298240006267967496396),(1422,1261651),(1423,679963),(1425,1085496718383251629),(1426,576512431497625622),(1427,563001634427633696),(1428,69521130771167260804972683),(1429,139102516641946),(1430,139104396075189),(1431,792729753094414482),(1432,846779546498138282),(1433,14363033675),(1434,1139547061341741268),(1435,139104865845460),(1436,277330306792363168098576302114),(1437,576524530555273298),(1438,93698687838109396166205462),(1439,827042477165307855321470419016),(1440,316941062728656085775450030097),(1441,8855450582408893153424),(1442,13557522571),(1443,15772115083),(1444,307042983687456028022492430370),(1446,139104865845465),(1447,1441205211099496473),(1448,65288746528717261354746001),(1449,103366643826845),(1450,103916064104594),(1451,842273197286178962),(1452,1139543212782403790),(1453,12322848430735546228806),(1454,1139543212648243401),(1455,11585037196439035527179),(1456,1085468127255675049),(1457,1026944424058912921),(1459,15906521293),(1460,53199119357155448965939336),(1461,8892393620598513311920),(1462,9298240006267967553743),(1463,119311374639306),(1465,8486479672687237652682),(1466,129207180632271),(1467,1058449279075868826),(1468,9335169525960580710607),(1469,2271877479334687806636249575604240),(1470,134705946730703),(1471,76473745650166571388731592),(1472,14362992845),(1473,316949224232501754411876810784),(1474,569517707961641409315949715604),(1475,15906554061),(1476,846849517793882950767603204168),(1477,9335169523212539822280),(1478,76473708761182573084483798),(1479,8892380109248801398926),(1480,15089945614031377539106),(1481,1288077325875019790),(1482,109415461452963107158966287),(1483,9335079445721696100561),(1484,9335115476167982416072),(1485,9335137998015148269772),(1486,1117015867454570701),(1487,9150634522432981614804),(1488,11806461172968749006865),(1489,1040445326933483655),(1491,15200693644017212915800),(1492,139104865886413),(1493,76473708756678421285077164),(1494,1540279456911474743),(1495,936862535436583047),(1496,932356186829086859),(1497,8486322025257252274310),(1498,132506252337312),(1499,117657408626704),(1500,1654931),(1501,1085463728604979342),(1502,14564368538),(1503,8412728721337704718481),(1504,9334894762398818926739),(1505,932341891634348177),(1506,1049465169229701263),(1507,1040428282691272873),(1508,103366643761299),(1509,1085497266528559277),(1510,61661120465599488792330378),(1511,8523422699330979070151),(1512,7933036814230610911367),(1513,968388282986668167),(1514,134702389682322),(1515,9150670557827942441133),(1516,1135011021960126620),(1517,114852675792886373519163437),(1518,842273197621723275),(1519,788210208669253766),(1520,1396148323836420134),(1521,8195009592078263236151727312142370),(1522,11806492700365230940177),(1523,129207784562858),(1524,909790900363083818),(1525,11806425144171730042905),(1526,29922832695026112912244742),(1527,15101263905),(1528,13577744960948678787120),(1529,9298244509316563935374),(1531,6973707030560253272199),(1532,1035947225669755014),(1533,9335169526511208620205),(1534,76171182140359338062487722),(1535,113259361722383),(1536,8634040110076361064586),(1537,1135030261869445181),(1538,927843788289327131),(1539,1080966175620202523),(1540,3209985700644520198158),(1541,12987016787981905813536),(1542,563001634427650090),(1543,837768498281513018),(1544,8412526042313250930856),(1545,6936818044912748675218),(1546,56826413423925238221193362),(1547,842269349062525062),(1548,846779546095444138),(1549,9298244509318241452204),(1550,1080977169931051089),(1551,101716571013289),(1552,9334894774494990540970),(1553,6862977020473640075402),(1554,1080994218401956011),(1555,1139539913509036205),(1556,842269349196808334),(1557,9150593952648576835612),(1558,8892375604000980631728),(1559,1139543212648366256),(1560,139104596992181),(1561,4746529559774594979481672800354320),(1562,12013748371),(1563,435806883542358030672054009992),(1564,1139513522210095274),(1566,833262699832221838),(1567,1058470170803527855),(1568,1053969871657287846),(1569,15100805209),(1570,96768768655375),(1571,2028404386283927211470834052063238),(1572,1085496717980590253),(1573,15771869323),(1574,9298280541963685331113),(1576,1121528813870096557),(1577,914332989407846546),(1578,1139547610761617589),(1579,1085492869623120084),(1580,1139544862318469329),(1581,139104932954293),(1582,247607957051781782249547120655),(1583,14094393501),(1584,1117024664621359272),(1585,129206576603278),(1586,9150422813659485626426),(1587,1117024664621293736),(1588,1008923974476701785),(1589,1117015863091470423),(1590,102265051635847),(1591,623996742093032377856395141320),(1592,1117015867252736089),(1594,8634085150470546735193),(1595,76473561182725833286451372),(1596,1085491219280551951),(1597,128104850071694),(1598,76169927396920719559073873),(1599,111230510303794287379873840),(1600,8412728725739174199456),(1601,927841582420713487),(1602,9335156008563756302517),(1605,130305752514731),(1606,13557252179),(1607,69521130766643865874161798),(1608,16175112368),(1609,1085492869622661273),(1610,614091105974070521880817033383),(1611,1026944420635943057),(1613,8265069165717538734161),(1614,936862533691826311),(1615,123709018415303),(1616,564555066033151200969620537478),(1617,1116991675178483832),(1618,1135024761962668118),(1620,130302598029450),(1621,62871780364736984255660168),(1623,1067478468093370536),(1624,9335169526509195460789),(1625,139104395567261),(1626,124806650757288),(1627,8412557571359201657000),(1628,1135039055613829232),(1629,1058449279075877039),(1630,15089733908563463725062),(1631,13557522589),(1632,8412557571358597644445),(1633,788223404419457159),(1634,18777373921608059924081185396179214370),(1635,846779546699481258),(1636,76473708756678421285118124),(1637,846779546565165203),(1638,76473708756678421285077169),(1639,9298240006267967250602),(1641,842269899086971035),(1642,1139513522210095258),(1644,846779546028318867),(1645,1026919682631098536),(1646,927840490828922958),(1647,75264635327079107953885337),(1648,117657945169943),(1649,8633913996085943459883),(1650,4464548966684787605536),(1651,1008905284121591904),(1652,4464548966684519170080),(1653,963872585039691799),(1654,117659959230487),(1655,126455918198952),(1656,1085481323140030609),(1657,233104854622302),(1658,1396163716999208998),(1659,3367548648892260790728930442054176270729756678),(1660,11806492730052850343968),(1661,1441222253529718809),(1662,968367938397724810),(1663,8892380107599735521449),(1664,14942159963120948363279),(1665,14351864157160289263626),(1666,91282533492991351870316558),(1667,16644964481),(1668,15436283937),(1669,9150688561780017922200),(1671,792729753027199111),(1672,1711436585126035516),(1674,122408351372412926619615298),(1675,8744598960837414461610),(1676,123315045737123898500644930),(1677,50180385215554181418736295569766285346),(1678,846779546430816403),(1679,1324083581899038743),(1680,7896048723000072126550),(1681,129206509330589),(1682,9335016375533689962582),(1683,1040445877024596103),(1684,247603725590029680316829155334),(1685,932341891634380939),(1686,15772278931),(1687,20771641885508748052392930660361502754),(1689,824255500577259655),(1690,932345739992227975),(1691,129206576603271),(1694,1824005133722869778),(1695,11142099159290017587238),(1697,1035951623716331725),(1698,76473745672688417816322255),(1699,8412728726838752960665),(1700,61479310120980861581227729059322331170),(1701,9335137998015349260457),(1702,64684246671374755394920582),(1703,1139543212648169648),(1704,96768767647783),(1705,1121521666641985696),(1706,1026944424595849423),(1707,9298167937122211668057),(1708,15100223521),(1709,10884029392041627942946),(1710,1116992773615460380),(1711,623994626214584604382704558251),(1712,1085497266528452713),(1713,1049431081818857606),(1714,1085494517682217105),(1715,9298001285247925452954),(1716,163425616491775641710397308934),(1717,932341891634348167),(1718,1540348726613663766),(1720,11806492698165737947153),(1721,117269494108169190139822114),(1722,195614475623089175148057739279),(1723,8670811983992216232071),(1724,932341341542989959),(1725,702640709861343247),(1727,1121528812259319953),(1728,8412670170694258139277),(1729,10551960991960700026902),(1730,9150269686874108518416),(1731,824254950418817166),(1732,508958438966288416),(1734,1080943082922696719),(1735,8892357563211104788625),(1736,123616354679158742280585245),(1737,38689795628729638756933664),(1738,139104395681965),(1739,1116992772810154000),(1740,100067572031634),(1741,1135039057962598461),(1742,123314123386407213708361757),(1743,123616354679154344234074141),(1744,1693423836756484184),(1746,1468222412025290758),(1747,6936754982421794078865),(1748,792357796324418884868403224608),(1749,2535548817784198423396314847182882),(1750,7563885732483294199953),(1751,9334831712004035788945),(1752,55617266144289887205113992),(1753,65288783476248604570755222),(1755,8264983604474263158880),(1756,62870046285209169762017416),(1758,64684505060910222651138134),(1759,9150404814659709632569),(1760,75263491412736369298186390),(1761,436900844861259805),(1762,1080962878159519856),(1763,9298244509318241558704),(1764,129208052473995),(1765,1026919682966642856),(1767,8855491099955487432747),(1769,1116976278525370391),(1770,58491062362195244701993486051009331232),(1771,837748699420811279),(1772,9298275989428407902297),(1773,1360149213027319846),(1774,38690238436166247341867100),(1775,9298122867041077305433),(1776,8670987641971212140682),(1777,75264524430413293931511944),(1778,114363102503110),(1780,1010193227901060130431339872281),(1781,720662262378037309),(1783,69823878775441777262977166),(1784,76171219020334484220641449),(1785,9150292210922848043128),(1786,111225787599529899735777297),(1787,114852565094405883485233181),(1788,8670987639219748421766),(1789,842273747645841542),(1790,9150593984536695742522),(1791,1414199006430904349),(1792,74961665921321318558793817),(1793,9150666047630171045977),(1794,8633913992243559088167),(1795,86446682307333115261222934),(1799,126454038732857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec4cc86f50c15 0x21d40a78a150a9e 0x2422170c13312da 0x2ae408e830f1076) (w 0xd4c0ab82e1168e 0x11f433186670b56 0x24845be8bb90a2e 0x151c0bc816f1226)) (q (w 0x110433789b916f2 0x25a42308ae912da 0x118c0848bb7134e 0x207c08685330622) (w 0xb8451589be823b 0x145c23e835302ae 0x244c49086671772 0x4743ec8b7f0c2e))) (q (q (w 0x4244d38969021a 0xc44230845b08aa 0x296a084c81f0a66 0x73c063410d86d6) (w 0x2d412a806e823b 0x16b42cd416f815e 0x22c408688b484ab 0x21b2170c7fd115e)) (q (w 0x1054203410d821a 0x10c646783ac8623 0x2c6225cc0cf01d1 0x106c2d14531878e) (w 0x14ce08489148837 0x169e33d867311d1 0x178e339867511cd 0x19be0c2817f0f71)))) (q (q (q (w 0x2d0234cc0790fa5 0x1f0414d80f3061a 0x5e40cc819b0fba 0x62444b469f8212) (w 0x1b9e0c488bc8d5b 0x1f5237ac1830fc5 0x263c4b8476b8306 0x42455d8a8d0a5a)) (q (w 0x169e2d388ea8efb 0x228a3b5c17f0ed5 0x5fc3ff477f8cfe 0x17043b947858312) (w 0x1e3618b868c8ee7 0xe423c7c28f0715 0x19fc47547d982aa 0x178c2d347e38cf2))) (q (q (w 0x207e0e18df08b4f 0x303a41dc1e71621 0x306243ac2a90556 0x224e1c6828306a6) (w 0x42403c829b1201 0x224e44983909203 0x218a484c1891181 0x170433449138312)) (q (w 0x247652688a2922b 0x5d20b8c10902e1 0x42425841758212 0x14ee084853a8963) (w 0x5da0b9c10902e5 0x42429e41778212 0x14e608485388a7b 0x12da25ac1090969))))) (q (q (q (q (w 0x42425944b78212 0x2486084893e8967 0x10b2215c1090855 0x424214442d8212) (w 0x109e08484268853 0x2712217c109085d 0x42447e492d8212 0x24fe0848a8c91fb)) (q (w 0x2a22485c1091215 0x42454549618212 0x25ae0848aa692cf 0x2b1a4b6c1091589) (w 0x42448b49718212 0x1b0608486c0922f 0x2aea3d7c1090f5d 0x42449849a78212))) (q (q (w 0x19c608486709263 0x3da4d6c109167d 0x42456140f78212 0x27160848b249373) (w 0x1424e6c10916b5 0x4245c440518212 0x29360848b26942b 0x303248dc1091235)) (q (w 0x4244934a5b8212 0x2a260848b3a924f 0x64a3a8c1090ea1 0x42436641938212) (w 0x5ee084817a8d9b 0x1e9a36cc1090db1 0x4243d247a78212 0x2a2e0848ac08f4b)))) (q (q (q (w 0x33a2546c1091601 0x4246724aa78212 0x2aee0848cf29573 0x2c5a524c1091491) (w 0x4245194ac18212 0x1ea608487a89467 0x375235ac1090d69 0x4246e14ac38212)) (q (w 0x28ee0848a3a958b 0x280a563c1091b11 0x4246ee4a038212 0x276608489d895d3) (w 0x35b255ec1091579 0x42434a4b018212 0x40e08481028d2b 0x3824e8c10913a1))) (q (q (w 0x4246c940e18212 0x2c4e0848b829623 0x360a4bdc10912f5 0x4247034b178212) (w 0x42608489b49643 0x25ea4dac82914d9 0x1cf425a497b81ea 0x2dcc3da8392964b)) (q (w 0x237a593c4ef08c2 0x25e425b4b3b8cf2 0xb401083f0967f 0x22b460488688043) (w 0x2d1e49481749683 0x9fa5a5c02b03d9 0x16e0f6805b012e 0x21a443e82bb1681)))))) (q (q (q (q (q (w 0x9e45e2827c9683 0x2d9603b87c496b7 0x5d25b8c07902e9 0x137438c4b7380ee) (w 0x255c48744d789ae 0x119c57549578722 0x2f9447c817295d7 0x104c2f34b798272)) (q (w 0x11343a6877b0a7a 0x2e2606781609707 0x243a5d2c13902e5 0x1c3a5dbc8f70e9a) (w 0x9a2387c491018a 0x7cc11e4bc583e6 0x9ac05e8053003a 0x1b6c0ba817304da))) (q (q (w 0xb5a11ec2d31252 0xb5e68c869315fa 0x2f400e80530d21 0x2c5c0b9826d04d6) (w 0x243604288f7121a 0x2ada5e5c5cd1795 0x2f1468d4be583f2 0xe4411e838e978b)) (q (w 0x2ec0b8423d8e16 0x58a05dc0ef0232 0x24a436040a98152 0x36e20bbc1770233) (w 0x263c4d340898112 0x56c09180b697eb 0xfb4023412380d6 0x303614187a8808f)))) (q (q (q (w 0x153261dc2171371 0xdac67c454d9542 0xf941ef8a74989f 0xa4614888f498e7) (w 0x2bf247ac2430d25 0x321e1c8838d03e2 0xcb2644c1e31255 0x52c0d84c9993ba)) (q (w 0x32b602e8b44994f 0x33464cb8aff1045 0x335e37c869b0f25 0x1f8e3f186251675) (w 0x10ac397892902e5 0x144428a83f30266 0x340048ca09677 0x2c402b8ca8801b))) (q (q (w 0xa9c65540578876 0x32ae3428ce69943 0x33963428683117d 0x7340e381cb1955) (w 0x1ed42738a4e9957 0x189c4d28d0708c2 0x220a674c7e30c56 0x293c6834cf38cfe)) (q (w 0x1a0c2184d0d934a 0x2c240028c8e8863 0x1a1445d4b09846a 0xca41938cda991f) (w 0x7141578a229a27 0x1ed42308caa9447 0x162410085fa9957 0x34c615d88809a37))))) (q (q (q (q (w 0x6cc1188a2306f9 0x2ee42d489bf02ae 0xffc2e486670a2e 0x2dfc58186170806) (w 0x350c4bb845b0862 0x1f8c67285430a8e 0x34346748a2b0c4a 0x100e3128c8e8463)) (q (w 0x8c61188a4f1a1a 0x17262c48d1b0ca1 0x19424dfcced096d 0x845214a23864e) (w 0x341c27f8ce48043 0xf940cf8548991f 0x238a686c2310a02 0xddc54e4d1b8cfe))) (q (q (w 0x1c07486d319e6 0x1441568095038a 0xab603882830fc6 0x1452369c67f1945) (w 0x70454ec1431712 0xa9404986d306f2 0x14046868d1b055a 0xe8c49189c709fe)) (q (w 0xf7c53a85ab074a 0x17343a7840107e6 0x1f8c1f283eb0bea 0x2692156c231191e) (w 0x7ac1568a758806 0xe8c1d283df191e 0x13e420141eb8462 0x7ac1fd8cab075a)))) (q (q (q (w 0x55c0cf42ad8462 0x269423085491542 0x14542518667055a 0x8c41fd83ad093a) (w 0x7ae3f181eb1956 0x341c672897714d9 0x1f8c11883fb03d6 0xab65b7851083d7)) (q (w 0x7ae0f5823119d2 0x6fc0de81c10da5 0x2dbe34187e88463 0x22c25c4c13312c9) (w 0xebc6f24cab8d06 0x2dbc5c48cab12f6 0x1f8c2778a6d15d6 0x6740bc8543098a))) (q (q (w 0x37ba4bdc1eb0a92 0x172c2fc850b0146 0x2e62575c3a1074e 0x28c4914a4b9496) (w 0xeb423883df0147 0x1bdc65080509247 0xa7c2888ca907e6 0x33cc53786f78b56)) (q (w 0x1274333835306e2 0x173436989230946 0x2bac5cd8d1b1496 0x25ec6838d65008e) (w 0x150c3f189771a4e 0x7ac2a4819d0336 0x1bdc0e280469247 0x66c679837d18da))))))) (q (q (q (q (q (q (w 0x29fc2e681eb033a 0x128c33383531a36 0x2e6c2a485150266 0x150c24e8977074e) (w 0x15a023cd070fc6 0x1b4c04680390556 0x11c4f683710462 0x29fc59486670b9a)) (q (w 0x66c1d184a3093a 0x25dc273854103d6 0x15242a18d070fc6 0x28c4e340399246) (w 0x139c01c850b07be 0x150c3f189771a0e 0x248c0f58549033a 0x11f41c985108073))) (q (q (w 0x2a1c358873b0966 0x2dbc6558b8901ea 0x13fc27c89b50862 0x5e40ce803909de) (w 0x7ac2a18549098a 0xe653a87e312ee 0x7ac232846319c9 0x18c5a240398072)) (q (w 0xe44264047846a 0x7ae5cd8a908147 0xeac0f54231893a 0x29d423380390fc6) (w 0xe4e4f28a7483d7 0x7aa273c9770fc5 0x7ae2738393093a 0x1f8c1d583a70461)))) (q (q (q (w 0x90419e43938072 0x29a442644e78492 0x1b4a27fc03914ea 0x15060e681c70396) (w 0x13fa369c67f10dd 0x1f8c2a08ba91736 0xe4c05144ff8726 0x20a453a84ff09de)) (q (w 0x28e27f81eb0fc6 0x28c4a4864f1451 0x28e27f81eb0fc6 0x236a0f5c67f11b9) (w 0x60c29743938d06 0x12cc4bc817089ff 0x2d9c28b847d0266 0x3d40c18647082e))) (q (q (w 0x2dbc2778cab098a 0x341c27c84310a06 0x1f8c0518a75191e 0x10c60cd85468147) (w 0xe4a27cc6191861 0x150a1c9cd070c4a 0x267c576452f88e6 0x14541f981330856)) (q (w 0x315c22084850a22 0x1f4403c81790a86 0x15042a3819d0cfe 0x193e4d280a30726) (w 0x19a237bc67f0fa1 0x121428a8b5902ae 0x150c62b8473033e 0x15042a380390c9e))))) (q (q (q (q (w 0x1f8c0518393134a 0xaf434587408c9f 0xbfc31d84e5035a 0x1b4c67a8101175a) (w 0x15d41fa862d03a2 0x1cec39581eb0856 0xed41d881170d2e 0x67c35886b3075e)) (q (w 0x55c0b983951342 0x193c4ce85350266 0x11f424684730dee 0x28a468d85510cce) (w 0x2cec24f86630bda 0x151c4f281790882 0x1f8c05189a50a82 0x18b40f543958726))) (q (q (w 0x1cbc4948b930da6 0xe5428b83f30856 0x1104327899d02f2 0x150c4d280a30a8e) (w 0x1bda0f5c0a3134a 0x26940f580790a5e 0x30420f5c3930146 0x199c32882e3187a)) (q (w 0x185c2e685ed0be2 0x31e44f28b0300a2 0x150c4bb846708da 0x28c0f5840300e2) (w 0x17ea1cac3930fc6 0x11c11943b18b0e 0x8ce20181ea808f 0x2a3c1dac62519dd)))) (q (q (q (w 0x2c0c2f6865109f2 0x185c2a1846708da 0x25dc1c980a318ae 0x100e3f181eb0466) (w 0xca40cf83771681 0x121431483070806 0x199c2f68b590ca2 0x5e430b86251606)) (q (w 0x315c233846d08e6 0x25dc11985430a8e 0xe4c05180390fc6 0x10aa051c39503d6) (w 0x316432841eb8882 0x1dfc312889c8467 0x28b201cc0a30072 0x1dc0b940a38a66))) (q (q (w 0xe56682887c8727 0x2c0a201c0391259 0x2e144df445d88ba 0x2e4c3df44e5875e) (w 0x139421e8071011a 0x1cec34d87a9051a 0x2d6c02887af1262 0x1e1425485ef08fa)) (q (w 0xde417482370ca2 0xe40048aff05c6 0xd4c2e08a4f0f6a 0x185c2e48cd10cce) (w 0x121c25444e58b9a 0x24b2254c2e90382 0x143467381010312 0xf3421e80710952)))))) (q (q (q (q (q (w 0x199c2e48cd109ca 0x2b541d684010c2e 0x17343148a4f0072 0x1ed4313894308ba) (w 0x19442f58ce6879b 0x17341a986610b92 0x145409989c48953 0x209c24581010312)) (q (w 0x139601c8953102a 0x32467689c31389 0x2c2454e8b310346 0xa94101806d1276) (w 0x1924272800f1afe 0xe455484a90cce 0x189c4a18a4f0f6a 0x17ec2e686290b82))) (q (q (w 0x80e03884028193 0x32430c8c310ca1 0xf341d185870042 0x1894313894308ba) (w 0x1fc43ff40218f6a 0x277a064c03910ee 0x117601c83cd8a66 0x1172254c5651a89)) (q (w 0xd4c23284611276 0x12a43338233060e 0x189444e80218042 0x13961588ae68953) (w 0x13e626980f50965 0x24f2297c29b0bcd 0x150633880a31392 0x12da2b2c183150d)))) (q (q (q (w 0xdd42e745c98e7a 0x17ae01c89308b9f 0x28a31dc17f0ff5 0x1b0c4d34649851e) (w 0x6ac0d7859c8c9f 0x198601c87a8835f 0x1ea2359c4650bf1 0x2d940b946c3851a)) (q (w 0x15a459188228da7 0x8ac5558279178e 0x254c6908d1c8ad3 0xec08389548def) (w 0x1cbe0a489968077 0x36f23a0ca3b1161 0x22ac64b477f86e6 0x248e0a4816a8fc7))) (q (q (w 0xe32050c0a102b5 0x23dc380893d9bd6 0x4a418380ed02ea 0x1c401c86bb0262) (w 0x1d0635f874092ab 0x80405b88491166 0x4bc03380870652 0x1aec4558115037a)) (q (w 0x255406f80e710c2 0x25e60cb803f1246 0x2dc4bdc3f11b01 0x80410388b30e82) (w 0xb4424812f0652 0x39c4bc808b0052 0x218435d88ab12aa 0x1d06491803f032e))))) (q (q (q (q (w 0x1c0424d890d0e31 0x22cc4c383910c86 0x22c43d6812309e6 0x110422284470886) (w 0x1d5c3ce890f0a76 0x222441088a9047a 0x229c0cb86bb1156 0x248c01c81c50fc6)) (q (w 0x16142fd4123898a 0x49c0738506921b 0x17ea4aac20707d6 0x255410581250142) (w 0x378a092c03f032e 0xa3c45881250652 0x212444a81230506 0x22c04680290056))) (q (q (w 0x1c4491803f0fc6 0x1ac23580b6824b 0x28407386be88d7 0x2d1c3ce4979832e) (w 0x15dc4aa864501da 0x22cc4c389790bf6 0x1aec455846b09e6 0xe401f87e3032e)) (q (w 0x1d0426280711246 0x261c35d8b1292ab 0x22ac03584f31166 0x131401c87e3114e) (w 0x25e64aa88b10e82 0x1c2c0438cf91091 0x37c3ab8353037a 0x1104050891102be)))) (q (q (q (w 0x25544588979016e 0x1f8c45381970d76 0x13144918039007e 0x56a050c741024a) (w 0x2240de80b781be 0x2944248123112a 0x28414182a3013e 0x65c0388741024a)) (q (w 0x2c4a044c923007e 0x1ac27988b3130e 0x22ac4878441015e 0x1f8c45381970d76) (w 0x27e0448039007e 0x2144c384591129 0x1d5c385823d125e 0x222441088a9013e))) (q (q (w 0xfc0cb86bb1156 0x212414180890072 0xd4c609409f8546 0xe40b586bb19f2) (w 0x11044bd80ae8143 0x2843848753121e 0x39c06f81150062 0x212404f8131025e)) (q (w 0x22ac1518201040a 0x1f8c45381970d76 0x248c01c803f038a 0x37c050409f8112) (w 0x1aec49783070262 0xd408f820a814b 0x6f41f383dd03ba 0x48e07380df075a)))))))) (q (q (q (q (q (q (q (w 0xc1c1948b131165 0x29402881230262 0xe40e286bb1156 0x110448887570e16) (w 0x261c073893c814b 0x2941f284f3075a 0x1ac48887570e16 0x2d4056844100ce)) (q (w 0x65c35d88ab013e 0xe401f87e3114e 0x1b8a04fc0891246 0x22ac279815d130e) (w 0x142052c0390d76 0x7f40768b171502 0x24a405281310252 0x39c44a87570e16))) (q (q (w 0x110435f84651222 0x22c43d6846b016a 0x65c35d88ab013e 0xfc0e287e3114e) (w 0x27e044892302d6 0xbf400c804d1ad1 0x25bc0ba817105f6 0x3b449e870111ee)) (q (w 0x20840988129060e 0xcbc43086bb1112 0xe401f819702a2 0x27c262892302d6) (w 0xeb41ee8034814b 0x2b4033806b037a 0x65c08f820103fa 0x47e06f80e7007e)))) (q (q (q (w 0x2b4105806b14f1 0x1c0447b8b16815b 0x212422f80a1112a 0x45401780ad0546) (w 0x22c408f812f01da 0x65c35d88ab0d7e 0x224491803f038a 0x37c073809f098a)) (q (w 0xc41f840a1814a 0x1ac09781bd075a 0x2bc100820500ce 0x39c06f80a1016a) (w 0x22404f84c5014a 0x19e01f81971156 0x5ac033877f02b9 0x208a044c1970e5e))) (q (q (w 0x1dfc04480e51b4e 0x65c397816b00ce 0xf2a044c7e100cf 0x1dc4338409f805a) (w 0x19d42998abe8143 0x2d2c13c40a58b5a 0x14cc3a640ad84fa 0x47e6f4853c81cb)) (q (w 0x222091c1990a91 0x23f405187fd061a 0x2f3a044c8610d76 0x117c21d843d07f6) (w 0x77606d82c8824b 0x218435d8a3b13f5 0x114c29e41fd9092 0xf2e34186488417))))) (q (q (q (q (w 0x243a1f2c22b1125 0xe429943f1888e 0x218418789fa88b3 0x192631288ac88d7) (w 0x150c333861712d1 0x254c41d88ac8dc7 0xd341a5805f0296 0x1ebc34b82f90562)) (q (w 0xd4c141829b0f8a 0x1aec380838d0722 0x21840fe803908d6 0x1cbe01c853302d6) (w 0x23b23a0c1e71af1 0x148c170477f9156 0xe32170c7fd116a 0x1c0435d835308d6))) (q (q (w 0x113455c446b8072 0x6ec34987171b3a 0xa5426a84db06c6 0x2a34589838d0532) (w 0x208445488b3130e 0xe443086bb1112 0x47e08f8ac88f5b 0x137622784dd121d)) (q (w 0x1eb638089f90f59 0xdb41688ced12d9 0xe3414c82950fc7 0x19c3f0830d0326) (w 0x208445487ad0ffa 0x5ac19788610d76 0x1eb632987010072 0x1f1414d845318fd)))) (q (q (q (w 0x11ac3bd80390f5a 0x248e14d8df48f5b 0xa5408f84dd05ad 0xc340c98c870532) (w 0x248c3e280670fc2 0x1eb445a82e10b5a 0x1aec44488211152 0xe439785d910c2)) (q (w 0x1dec3a687010b26 0x13409f411f8f46 0x5d417d89c50186 0xd940dd86a919da) (w 0x1f84186838d152a 0x218435d88211152 0x24c434d816b065e 0xa6401c86c10dda))) (q (q (w 0x1dfc3f08aef052a 0x1c0401c88610d76 0x4fe45a811f114e 0x11043f081230ff9) (w 0xe3c52f830d06d6 0x4fc3e2829b0722 0xe443086bb116a 0x47c453877b0e02)) (q (w 0xa6c54689fa8247 0x1f8209fc8610d76 0x64e430830d0efe 0x21846768b3d02f5) (w 0x1f8c3bf87e102d6 0xe3414c82950efe 0x4fc3e281930146 0x47c45381230ca6)))))) (q (q (q (q (q (w 0x1b0434d86ed08d6 0x1aec41088a91262 0xe40b5832f10c2 0x47e01c85330e02) (w 0x1aec091c3530cc1 0x5ac11582790506 0x47c457872f03a2 0x35dc157413f83fa)) (q (w 0x1644a981c50392 0x17645bb8bc91662 0x5ac11582791256 0x47c457872f03a2) (w 0x4cc0b9411f83fa 0x47a0c9c6bb02f7 0x10d42ba411f827e 0x77c09fc27f0bf6))) (q (q (w 0x7f64118aab0b0a 0xb5e43086bb1519 0x199a170c22b1441 0x1eac0fe837105ce) (w 0x10d60b5811f1162 0xb1430e80e305dd 0x115c2e681fd06e2 0x15b44a985fb0bee)) (q (w 0x38e4de88ab03ce 0x1ac43068c690f31 0x32c0c982ef024e 0x1140d1834d130a) (w 0x7141b886f7058a 0x1c404981fd12a6 0x9e413f8bc30442 0x26f44c3843501c6)))) (q (q (q (w 0x5ac08f88b10c66 0xeb42518af6808b 0x160c5868a4f195e 0x118413d85f9121a) (w 0x22c445580451752 0xa0c319816b023e 0x315a022c03905ae 0x42433384c50c3a)) (q (w 0x14cc380838d06a6 0x38e0fb8b388197 0x32c453852b14e6 0x22ac41088a9059a) (w 0xd4c3ca874d1162 0x14cc380838d0486 0xf7404f40cb8d76 0x77c486827f0aea))) (q (q (w 0x32c411409f8b0a 0x1c044498221013e 0x1aec02288950a66 0xa0c0b5811f1162) (w 0x18cc4c3803905ae 0x19244594045915a 0x261c3cb4045808a 0x15dc2f78c1906a6)) (q (w 0x18cc08f88b102d6 0x3644f640cb8b56 0x287416e8953048a 0x28944ca8c190056) (w 0xae11585a50be2 0xdac5bb81490ff9 0x1c0c4c7865b06a6 0x1aec14189870722))))) (q (q (q (q (w 0x16942d586730c66 0x17ea06cc16b0456 0x2f1c41180cb0056 0x312411585a501b2) (w 0xae08f88b102d6 0x32e2fb8d171835 0x218435d82831519 0x1904482889281b3)) (q (w 0x3640658577130e 0x47c458816b0d76 0xac45a86730c66 0x6646494193916a) (w 0x261c299891e83fb 0x306c2bb827b8c66 0xac0c9822101b2 0x5ac4fd8673194a))) (q (q (w 0x11445a811f1162 0x364459402b915a 0xb746698244808b 0x15a431280451832) (w 0x8ac08f88b11426 0xae0b5802b0aa2 0x17d41418577120d 0x2df451440458bf2)) (q (w 0x4cc36940d988ae 0xb5e598816a8327 0xc3426b8afd169d 0x148c3fe80670fc2) (w 0x222441088a90a3e 0x3ac11942ef90c2 0x3672075c6170cce 0xe3403387fd1b3e)))) (q (q (q (w 0x22cc4c38c710a56 0xa1417788b501d6 0x222441088a90512 0x22ac35f88490d76) (w 0x47c4588473114e 0x3ac4594067898a 0x19c0448a8d116a 0x14cc3a6870110c2)) (q (w 0x131436688ab0d7e 0x22c423988a71236 0xac22086bb023e 0x1aec0c9851680cf) (w 0x1ec21583f30113 0x24a439680670f8a 0x212444a86c11262 0x64a033c4410056))) (q (q (w 0x261c4e840eb8d76 0x47c45886bb0042 0x1aec1a986c28327 0x72412782d68467) (w 0x1ff411981610e9e 0x145445a84a10a46 0x131404480eb0326 0x1b04366891b1252)) (q (w 0x110401588490d76 0x11943e288ab08ae 0x22c40338461114e 0x329413d402b823e) (w 0x2264d4882280cf 0x3ae2ba81e90879 0x1aec3248a8d1165 0x22c42fd828310c2))))))) (q (q (q (q (q (q (w 0x19920b0c02b023e 0x1143068ca51a4a 0x173404440458d76 0x5ac4c3804500ce) (w 0x160c2c285770056 0x22c40b085811166 0x14cc3ca402b823e 0xe401588ac808b)) (q (w 0x19e6af80ca8057 0x218c4c585230d29 0x268c3fa887110de 0x32e5fa865e8113) (w 0x13c00b821313cd 0x1a6c4e28173067a 0x47e4d386f31262 0x58626384cb0e31))) (q (q (w 0x5ae38087951545 0x5ca0c9ca69149d 0x31ec63341198232 0x7a631285750be6) (w 0x8ce33b85230d99 0x9ee01c829b0f51 0x24c216bc2a51a1d 0x1cf42f542ef964a)) (q (w 0xf7601c891a867b 0x1e9a065c35b0195 0xa5c3c644358c1e 0x11ae1c7838d0526) (w 0x131e2888c530a29 0x371226bc17f0fe1 0x202226ec37106ea 0xc041a8456982fe)))) (q (q (q (w 0x160631688da8603 0x269a2c1c2830145 0x19263c485f18072 0x23f232fc1851259) (w 0x2842ce466582fe 0x167618788828143 0x202a34ac0390145 0x104c2dd46a982fe)) (q (w 0x1b4e56986c08d87 0x26e237bc35b0149 0xc4c3e8472f8576 0x25746ff43138f6e) (w 0x1e5e33a89308eff 0x1e6625a8975140d 0x2b72254cb9b0951 0x5ca3d3ca0712e6))) (q (q (w 0xc241858357188e 0x28c3d4892901fa 0x1eb601c86c1125a 0x340c19d83550d19) (w 0x2ac46b947c582d2 0xae43e289c512da 0xae601c86c10d3a 0xae23e2c2470d85)) (q (w 0xd5c185807f0106 0x1c041c783910f5a 0x1ba23d6c0390a66 0x2a6423a46e987fe) (w 0x353c102894888eb 0x354067812c8fc3 0x13cc19486270916 0x10e1d183a10086))))) (q (q (q (q (w 0x19a23f1c29b17e1 0x7ec49547f186ee 0x42a0fdc22b04fa 0x28ac2d2410b820e) (w 0x13ec2808b8a9043 0x2a605580a889f7 0x337a055c085085d 0xc9c62a86190b8e)) (q (w 0x14060c28b72885f 0x2d8413c82a10f75 0x62437a45c78586 0x1cec58e84b28c33) (w 0xa3c52f46f58f5e 0x2c1c0cd8d529047 0x2c412782349093 0x22566cd838e90c3))) (q (q (w 0x22fa453c1891171 0x1692454cc1d1936 0x128424548b58456 0xe414785e89173) (w 0x247e4948170920f 0x289a491c3d917c9 0x1894437493d8336 0x18600280609293)) (q (w 0x25aa499c9331821 0x36145b2477f8efe 0x342c333495580ee 0x11843da49758c5e) (w 0x29b4371884c92f3 0x25ee1a28cd28dc7 0x30824c2c22f0591 0x33fc61649878392)))) (q (q (q (w 0xeb44e38c56932b 0x267e5348c56933b 0x261e61289870ba5 0x283a4d0cd990469) (w 0x14ea4d1c093078a 0x121428a49a5899a 0x128c5cb86d49353 0x2a4236ac5470a92)) (q (w 0x26d62348463090a 0x2cc05880370341 0x26e60468a428167 0x32ba4dec4cd11c5) (w 0xddc5a949bf8ac6 0x171611385c493a3 0x33e24efc67915b9 0x1a0410549e78d06))) (q (q (w 0x28760cd8dac8417 0x40a1f8c68107e1 0x1a0c62741038cfa 0x28b63408b82944b) (w 0x29ea525c00b15f5 0x18a45984a5f8cfe 0x29963da8a6494e7 0xe1a341c6831201)) (q (w 0x5fc5bc43878356 0x38e2ac80e29203 0x10a3d3c6790f4d 0x7342174043838e) (w 0x13ee28184fa885f 0x29c22e8c9870ba1 0x19d457445a78b4e 0x19de33b8abc8ceb)))))) (q (q (q (q (q (w 0x27a1cbc3970e1d 0xe8c23a409f854a 0x1c3e01c889488eb 0x1df244ac6851625) (w 0x19fc08446858d0a 0xe3e01c838e8213 0x19fe0ba88f70e02 0x1a0a081c6330205)) (q (w 0x19cc21a4683830a 0x32e33c80ca886b 0x11d2339c6811621 0x23fc0b94475874e) (w 0x1a0604280508cf3 0x343a3bec25b0ba9 0xdc465a48ff8126 0xa14071498786ea))) (q (q (w 0x29d61418c4494e3 0x214647988510875 0x267a1afc35f17b5 0x119c118499f890a) (w 0x8c62a48977095a 0x246c6ef8233099d 0x145c4ad87f688cf 0x31f449f44ad8a46)) (q (w 0x8bc3dd495b9236 0xdfe1bf815c8f77 0x29e63ee831d1105 0x29ee003800b012d) (w 0x29fe0c384490d99 0x2a1e0bc815f0f09 0x216a54cc29b0a81 0xc3c473459d8b3a)))) (q (q (q (w 0xc3c4ef4a9d90da 0x2aae5db81729547 0x39255ec0851141 0x41406e40e58072) (w 0x1fdc1b58884820b 0xd6c24c49b19362 0x285438887608933 0x2afe200881a8e23)) (q (w 0x7a62d0827103d1 0x12cc2d0c10110d1 0x243c2228d189593 0x8ec1c3453b8a76) (w 0x2b4e19d833900a6 0x252a0a9c3d702a5 0x32a43344add8292 0x2bae30780a495d3))) (q (q (w 0x11d2577c4131299 0x299a23ac46908e6 0x11d2533c43114fa 0x2c1c6408a6908c6) (w 0x29a6593854288eb 0x287e4358a1f11c5 0xb9609782e50251 0x1efa57bc3590ff5)) (q (w 0x40434d885f15da 0x5aa57dc9c51262 0x85c35a4b0989a6 0x2c4e0c287be9623) (w 0x8f258bc2a51a95 0xe452c87cf030a 0x2c7641a88cd111e 0x1b8a225c44b0a5d))))) (q (q (q (q (w 0x173c0e586170c5e 0x14be1ba8ae5151e 0x27240b985e71b19 0x295c49886710d36) (w 0x2a442318cd300a2 0x16ac57285cf0072 0xd3c09985cd04ae 0x19a4128834b0aaa)) (q (w 0x5e42a1844106ea 0x2a3c2978a2f0a8e 0x319c2a542578392 0xb9c618452f98c2) (w 0x173e18e87d48a97 0xc2c42b8d3f0d19 0x115c1d846178612 0x133448d43b1875a))) (q (q (w 0x28be5d48b9a8dc7 0x2c8e5ba8c730759 0x358a592c0390d81 0x6143e74b278412) (w 0x1edc3e481fc9653 0x2cf60c181851673 0x9fa5a0c30712cd 0x64448d4b45992a)) (q (w 0x24c64441918892 0x52433780a29237 0xe41838a8113ba 0x255a5a3c27f0506) (w 0x1f9446e88bb063a 0x1104230893b18d6 0xabc1828107193a 0x88401c81c50586)))) (q (q (q (w 0x24c13f82831af2 0xabe0f186290c5a 0x10fc1a380310609 0x78c6bc80930a2e) (w 0x166c2d688de92af 0xd0466688d91697 0x18b4314820d060a 0x342418e80a2969f)) (q (w 0x2d3c08388dd0fca 0xa942c086710ee2 0x88401c82af001a 0x24c13f82831af2) (w 0x78c314891b0c5a 0x78c5a3895707e6 0x18b446342af8126 0x246c15788ac9237))) (q (q (w 0x1dc11e42af8c5a 0x255e1c987ca9237 0x2d1e09981490cde 0x166c11c855b1789) (w 0xd4c1a7820d046a 0xbc405187a905a6 0x6bc36086db00a2 0x8d601c86710ee2)) (q (w 0x19bc28a88b91799 0xfcc1fd823502f2 0x17ac34d8b470a2e 0x8d615780510c5a) (w 0x18b411a828d0f95 0x246a11ac2af00a2 0x1f340c28239851a 0x8d444688c91062))))))))) (q (q (q (q (q (q (q (q (w 0xabc02880390d82 0x2c641e387ca846b 0x1a6c0b9807100ee 0x19bc09980510bd6) (w 0x8d41ff85170292 0x2df43334235855e 0x2db42b18851068a 0x284c23285a30b52)) (q (w 0xffc3168c630a2e 0x18a446e42af811a 0x1d4c48788ad099a 0xe431684411262) (w 0x223631688ba90a3 0x39c456c49d0251 0x1e14083803718be 0x117c42881790c32))) (q (q (w 0x118c316888d118e 0x22ec419854490a3 0x15160bc862d0292 0x1dac5c0803702dd) (w 0x2340bc81890a8a 0x21822a2c23510a2 0xa8c67748338496 0xc141a782c30496)) (q (w 0x28c3d4830706a6 0x2d4057828300d2 0xe401980270062 0x2d6316808d087a) (w 0x1444198aad158d 0x8345a58c328497 0x92c6bc827f0546 0x23404c82c311b6)))) (q (q (q (w 0xe431686710ee2 0x9fc1518c9890c3 0xc443089e3060a 0x18a421e8033004e) (w 0x2d604680b5032e 0x2d44dc862909d9 0x18b40a4851707e6 0x151411a8851055e)) (q (w 0x18a4276843a816b 0x2236316808d1372 0x2b1c46f836b1009 0xd1c6bc805111b6) (w 0x151405a87b310c2 0xefc1fd89cf055e 0x2344288acb004e 0x18a40028007046a))) (q (q (w 0xc41838033060a 0x19a466680568f67 0x92e2ec824b0686 0x1ed45328d8f00ad) (w 0x97c12588da80af 0x9fc1a08ccc8497 0x15c12580511af2 0x1ecc35b816f02f2)) (q (w 0xc431483050586 0xabc1df8033004e 0xc1c56583fb139e 0x1c11a808d10a2) (w 0x25dc3dd4033800a 0xfcc019843c80af 0x8d404688511596 0x142019c005000e))))) (q (q (q (q (w 0xa0c6d4824b9a66 0x223436080a30e16 0x23401c8545016a 0x1415788510066) (w 0xd8c62e40b5800e 0x22c440480fb02e6 0x247c44788cd106a 0xd3c0288133125e)) (q (w 0x2cc037824f1af2 0x28c1e6828306a6 0x2144019808d0f0a 0x24c434d8b81000a) (w 0x28e01c86c10e16 0x28c54b8c250fe1 0x28e05a8b81055e 0x32a43c285830165))) (q (q (w 0x26e43148a650d6e 0xcc04680390146 0x2d4002862d10a2 0x25d41a983cc8147) (w 0x29b45a685d31372 0x6742a1897702f2 0xe4051854904ae 0x2e0415788510066)) (q (w 0x2ba405840a3816a 0xe441c6828306a6 0x1b040b7870b02f2 0x78c0128833152e) (w 0x214405a8b810146 0xe404682af0066 0x1c0028235000a 0x28e0c187ea8067)))) (q (q (q (w 0xc12058c1891175 0x2d66e58cb70642 0x27fa0b7c2390d81 0xc846d842358052) (w 0x117c07380a8849f 0x2da40348253015e 0x39c1df85068153 0x78401d8b51006a)) (q (w 0x229c12780a90012 0x23401b862f0f0a 0x41c31481791276 0x2be25088ac8153) (w 0x18620f0c00513e9 0xa8413c40a98152 0x200a127c1e30442 0x5fc3ad42af82fe))) (q (q (w 0x1dac47687848587 0x2b3a157c2af0cde 0x1e1433787fb08c6 0x160e0e28a628a8b) (w 0x174e1478541154d 0xfbe1f782090b21 0xc5c18d863d0cb1 0x14e42ed84348cb3)) (q (w 0x196a29cc5330e9a 0x1fbc40085db15fa 0xb4c47a45db83f2 0x2f8a3adc65b0bce) (w 0x16b42dc8411059e 0x346468a85db0eb6 0x200431f81f90af2 0x146c30787f90fde)))))) (q (q (q (q (q (w 0x14cc3d187950ef6 0x176e33d87af0f16 0x1e8c2ed84db0cb1 0x1fbc40085330ef6) (w 0x146c307867b0ff2 0x1d6e4b3880a8bb7 0x31c0e78afd0149 0x19042bd87af0f16)) (q (w 0x1d7439885330f2a 0x136c68c8d151322 0x147c2ed875b099a 0x1fe43f788010a36) (w 0x1ffc405860f0cf6 0x10441688be2818f 0x183c33d86410af6 0x16dc38b86590b72))) (q (q (w 0x10d43bd87a30f16 0x200429987af0f4a 0x19d433d87f90fde 0x14cc3ca85b78c1e) (w 0x202c33d84d509b6 0x2e9a2edc0c70ffe 0x31c2ed85330a72 0x202c307867b0ffe)) (q (w 0x11fc31587fc818f 0x1a4c3af81cf1512 0x10d416985b90822 0x1fe43f788010f4a) (w 0x7e430786750cf6 0x183c33d86430c7e 0x202c33d8805008a 0x19041c185e8808b)))) (q (q (q (w 0xf5e33d857907ae 0x8e44d888b50fe5 0x151c0bc819d0f72 0x123c3ea8a890a9e) (w 0x16ac1eb85b709b2 0x1e9421a877b0f2a 0x11426285330d82 0x1fbc4008675100e)) (q (w 0x183c329867b0ff2 0x2012022c0c71016 0xa6c54687f50c5a 0xf5e0bc819d0f72) (w 0x23b42a487e30f71 0x14cc3bd86571006 0x2b8a208c3d70cf6 0x201c2a38aa109e2))) (q (q (w 0xf5c4018411014a 0x202c30780c7008a 0x102c4d687fa87af 0x1ee4390871908c6) (w 0x1f6454c88551722 0x1fe43f7880105e2 0x1364498872d0e02 0x5e433d853309c2)) (q (w 0x134c2a184410a8e 0x259c26280450faa 0x31c40583d70b9e 0x11431687f4808b) (w 0x2ff42d24045900a 0xf5e14d87cc818f 0x16b42cc860114b5 0xd6c0528abb0ee2))))) (q (q (q (q (w 0x2a2c0b282fa8823 0x1c2c18482b313be 0x5961ad86c10dda 0xaec2278dff0a49) (w 0x1a745c887490e32 0x594065840f0d82 0x10441ec8b148567 0x2b042f2830b081e)) (q (w 0x1c2c55d89c90f06 0xd6c052849b0d82 0x265a21ac5ad0196 0x17fc258848f8c56) (w 0x5c25a44d98e7a 0xfdc241868f085a 0x13643058a9f018a 0x1c641ea83db11ba))) (q (q (w 0x1cb446888911072 0x2aec3b889310e7a 0x17642f189a70f12 0x32c1ad80a50936) (w 0x1c9c441821b0b5a 0xe6c55b442d8e6e 0x6ec5c885e1085a 0x234414c8839052a)) (q (w 0xe6c15989268737 0x10d420882bb1332 0x1a7446888911072 0x126c2ec85e30d82) (w 0x16b4065835b014a 0x178c0b2888311c6 0x2ac2052c8830bb2 0x1d60ba817100ea)))) (q (q (q (w 0x11d2065c0910ec9 0x34bc3a841658336 0x31da159c5dd0bbe 0x11a4533883700d2) (w 0x311a034c549160e 0x333c65d439b862a 0x3782208c22b018e 0x1dc45ca442d8dd2)) (q (w 0x56a21ac671125a 0x65c06f8129013a 0xf343558152813b 0x148c49886770466) (w 0x11a6587866882a7 0x3cc4e2833305f5 0x4fa23ac6c10dda 0x4fe2c281df054a))) (q (q (w 0x12d601780291255 0x13666ff895d1749 0x38a270c4470465 0x794081452587b2) (w 0x15bc21e453983c6 0x24c21f454f84fe 0x17ea2b7c3ff078a 0x79c6bb454f8a9e)) (q (w 0xf34199896c8af3 0x315a2c2c039138a 0x2d6a2dbc3a316ba 0x18a453245cf8bde) (w 0x4222dbc5c10b6e 0x2992269c31d09a6 0xf322edc3a10b96 0x27621e6c0390c6e))))))) (q (q (q (q (q (q (w 0x6045b845e38072 0x145c1f98a9a8bd3 0x17be099851508fa 0xce233ac62b0fc9) (w 0x1bb434e8be11aa2 0x98419c467b8576 0x193a355c2bb17c2 0x1b0615d872f163e)) (q (w 0x1c9e3df807910bd 0x1cc63e880791145 0x61e3e881871181 0x375a33ec67d121d) (w 0x35ec4e2892d0272 0x8c42a34737925a 0x3cc33a4231976a 0x10ee230843a8ceb))) (q (q (w 0xcee1ae82b70675 0x33821aec1010055 0x5343b246758cea 0x1d4646e87498e82) (w 0xd4c1018c0d04f9 0x26bc46e427d8072 0x24c66587648eb7 0x1d6e13e875b0122)) (q (w 0x237213ec27d069d 0x9d43a48bb30e82 0x9f40a58b2f0eb6 0x35e4065828084eb) (w 0x32e13e814b04ea 0x1d940a58c3506a1 0x9d637e8a390126 0x18ac06581011165)))) (q (q (q (w 0x94c1b980ad0d52 0x25641638ca310de 0x9d40a58bc906a2 0x34ac04981be8197) (w 0xd3c6518253146e 0x9d6065827512b2 0x32e13a80cb0ea1 0x25640fd8c291945)) (q (w 0x260c5c942758456 0x21bc31586a91166 0xdcc13c81d103ca 0xd3c46e8ca304a6) (w 0x8ac1a882b112b2 0x2d520f2c27500e2 0xd3c1a88a7b0c5a 0x23745e382a304ea))) (q (q (w 0x79611580cb03ca 0x4cc01c81850231 0x1d9404587d103ca 0x79402c807101ae) (w 0xa0c0c2867881af 0x32c0388a7b165e 0xd2c1a981e50266 0xe43e8822b01ae)) (q (w 0x35c04589f081af 0x21ba06bc1e500b2 0xe345c98307060a 0x2a8404e41e58072) (w 0x1aa40518909143a 0x9dc380869b03ca 0xd44299893106a6 0x36c06788b3069a))))) (q (q (q (q (w 0x29ec28a88870912 0xe446980710296 0x22c0438764813b 0x5f456e880a810f) (w 0x1f444698179030e 0x61e31588dc82fb 0x2bb40998cad1801 0x35c45189310d36)) (q (w 0x274043817d0fa2 0x336a043c039030e 0xb1c18283250642 0x40407a886f0fd6) (w 0x8844fb80ed11a6 0x24c3b280cb04ee 0x1f4432f80870122 0xe40388087011e))) (q (q (w 0x24d42b487a8810f 0x4c204ec0391102 0x35e1f78591040e 0x46601c80850231) (w 0x1e3a0bec1850f95 0x3d434141878072 0x81e12385ba83cb 0x9d60c281830f6d)) (q (w 0x6ac0d681a913c1 0xaec1848ad284fb 0x99c36943ef83ea 0x14ce01c872f0576) (w 0xe2a1c8c0390721 0xe4487438b8072 0x190e01c86428cbf 0x18fa322c0390c89)))) (q (q (q (w 0xe4320463f8072 0x179e01c85e68c83 0x196a2f2c0390bc9 0xe429e465b8072) (w 0x197601c865c8a7b 0x27aa1c6c0390719 0xe449f46798072 0x1b4e01c879e8d53)) (q (w 0x25c237ec03912d9 0xe43d047498072 0x1d6e01c89168ea3 0x1eba29bc0390a6d) (w 0xe433847838072 0x3de01c80f68ce3 0xc523c7c0391389 0xe436843158072))) (q (q (w 0x1e7e01c8a888da3 0x2a2a366c0390d99 0xe467d47a18072 0x1ebe01c8a488f53) (w 0x36820dcc0390371 0xe42bf47b38072 0x1ad601c86b48aff 0x14a23dac0391ae1)) (q (w 0xe456145298072 0x1f8e01c8a028f77 0x1f62070c03901c1 0xe444947d98072) (w 0x1a7e01c869e8fe3 0x135a11ec0390479 0xe448044d78072 0x1cbe01c872e8fe7)))))) (q (q (q (q (q (w 0x150208fc039023d 0xe423545418072 0x28601c80a088d7 0x26921f2c03907c9) (w 0xe437a47f98072 0x5de01c81768deb 0x119a177c03905dd 0xe44ad44678072)) (q (w 0x193e01c864e8ffb 0xd7a41bc0391b51 0xe4555435f8072 0x218601c8afa90a3) (w 0x112a24cc0390931 0xe461d444b8072 0x14ee01c853a911b 0x5ba447c039143d))) (q (q (w 0xe4588416f8072 0x224e01c8a7e9123 0x8e22e9c0390ba5 0xe41cd42398072) (w 0x64601c81908737 0x10d20a9c03902a5 0xe423a44358072 0x1b8e01c86e288eb)) (q (w 0x1cda360c0390d81 0x24d444040398072 0x1e6e0e1879a8e6f 0x1a52453c30d08b9) (w 0xaec37e48ad82aa 0x199c2e58c849167 0x196a45cc1cd0cd2 0x1b6c59248f586b6)))) (q (q (q (w 0x1dbc16c864e9203 0x1dbe592869d056e 0x243e2f389230bc9 0x331248bc07113b5) (w 0x19cc439491b889e 0x217a48fc88110ee 0xc3445949238ce6 0x2232493c7e910da)) (q (w 0xf94028492d8576 0x24c60aa810887cb 0x19da49ac62b10d1 0x1fd4262893f831e) (w 0x2576339886c92b7 0x18fc1e885ff0961 0x17ec34985771b3a 0x166c2cb82830476))) (q (q (w 0x14441a983f3071e 0x1104251849d0cce 0x17ac39e84590f2a 0xc5c18d86710ee2) (w 0x21a2251c4c50212 0x2e7c1ef89c701d6 0x1c2c56b84a3075a 0x16ac4358551164a)) (q (w 0x21bc5ce8b4d171a 0x219c42e881310ca 0x1fd429a89350056 0x3ae262865f0882) (w 0x3ac1efc62510d1 0xd9c33040eb90da 0xc6c18b891b0d26 0x36741ef886f112a))))) (q (q (q (q (w 0x219432f80eb089e 0x1474262885d1026 0x1fd40c780e50fea 0x13140c786a881cb) (w 0x1f6a072c0e50fea 0x2d342698b871542 0x24d4015886710de 0x33b2075c0e510c6)) (q (w 0x62c07543678a06 0x2e1c55087db0fea 0x3944318935169a 0x2e1c32340eb90ce) (w 0x39443180eb14da 0x1e3a072c93510ce 0x12cc23e85150266 0x1cf428187db0316))) (q (q (w 0x24d401584c50bd6 0x24fc43140eb8fea 0x1fd426280eb0947 0x128a075c0e510e2) (w 0xd9c43887f5098a 0x3ae49a80e501d6 0x17742d58b6b10d9 0xdac332865b0506)) (q (w 0x21c21b3caa10aee 0x259a251c0e512b6 0x3ac2ffc86f02aa 0xd9c26280e510e2) (w 0x213c31f84a310c6 0x1e543d180eb10de 0x1fd4072887108b2 0x73a072c4c510ce)))) (q (q (q (w 0x1c343438ab116be 0x1a342dc853681d7 0xd6c32d80eb0ec2 0x14dc1b48aea81d7) (w 0x1c5438d86bd039e 0x1e7c07582c10dc2 0x219425783d51402 0x1e2c3d1885d1026)) (q (w 0x7e4592869d0f06 0x183c22c87950c7e 0x3fc2628967062e 0x1bdc42d40eb81f6) (w 0x7f462f886b10da 0x219c2588ae308fa 0x2bf43d243678056 0x12cc23f8719129a))) (q (q (w 0x10241b383d501d6 0x21942788aa10056 0x544433885d1026 0x17ac39e853501ca) (w 0x11643ca863f03f2 0x3ae26289670c1e 0x183c4928aef0cb5 0x259c075815486cf)) (q (w 0x217a075c4c50c66 0x2bc42f4813303fe 0x12cc23e88490f7e 0x1f6c2f5869b0e7a) (w 0x29b4281802b19da 0x219c075886f09de 0x1c9a075c0e5098a 0x212453684031702)))))))) (q (q (q (q (q (q (q (w 0x60427780e510ce 0x13bc4248ced0f7e 0x7fe3ed80e510ce 0x11f428a81330ac9) (w 0x17ac34d873d09f2 0x102643787db0056 0x131449844a383fe 0x1efc0c081ff10de)) (q (w 0x21c443384a302ca 0x6063ed80e501d6 0x604281819902d9 0x39443380eb10e2) (w 0x3a416f834c81d7 0x3940a4815d019e 0x13142ff40e9893a 0xac67686f48303))) (q (q (w 0x60420c84e883ff 0xdbc43884b902b6 0x317c24e80e906ee 0x3940a48867197e) (w 0x3940a484c503fe 0x21b41418d6081d3 0x2bac0c486610c7e 0xd4c1bb8871109e)) (q (w 0x1164435815f0f2a 0x10541fe84170832 0x13ac27b851710de 0x3ac43184c510ce) (w 0x57e07480e50292 0x2f040938b4110e1 0x122c28380df07da 0x1bd40768c5f093a)))) (q (q (q (w 0x3940a480eb098a 0x3a4093c86f0056 0x106405b41ff82be 0x13f428a85170916) (w 0x3a40af81ff09e6 0x2de07288670292 0x1c642488a15091d 0xd5c35c86930e3a)) (q (w 0xfc42f08869071e 0x2174409886510da 0x11643a6870110b6 0x1aa420785eb0e7a) (w 0xf6426280eb10c6 0x3a6437831b062e 0x246c38c899b071d 0x18042f7415f889e))) (q (q (w 0x84c1ab86b50672 0x1af43a3852683ff 0x21b4514886b03fe 0x1844307887102be) (w 0x18fc18b831b0c1a 0x217440988650c8a 0x21bc42d80e502a2 0x1e0c3c587950e02)) (q (w 0x19c43b88b250d3a 0x131448886a9081e 0x218c0c484590e9a 0x2c2c34a415f81d6) (w 0xf3431b871906ae 0x14da0ffc6110c26 0x204c43286b90ec6 0x176422c8795098a))))) (q (q (q (q (w 0xd5c3b6838e879b 0xc5c18d80e9079a 0x15dc1ec81ff0eb6 0x1aa4220840f02be) (w 0x1c043a681891222 0x204c432886f08b2 0x3ac43184c510ba 0x197a05bc0b710b6)) (q (w 0x1164380415f8e9a 0x1f6a1e6c38b03ff 0x6343df818b11da 0x219c3fa818f10c6) (w 0x219c64b89128317 0x2874550418b8316 0xcfe073833e831b 0x1532195c2e30655))) (q (q (w 0x2c4a053c06b014e 0xcfc094418b8316 0x1f6a035c06b1542 0x10c20c5c18b0306) (w 0x29746aa433f81d6 0xfb662f8cbf090a 0x62c438835b08b9 0x293c43643f190b6)) (q (w 0x42434a84c50536 0x21bc0aa83f10316 0xcfc3df886707da 0x3ac2a143ed8812) (w 0x2bb457c842a87fb 0x217c0c587bf0e4e 0x17ac19f872d0d36 0xfb219fc3fd0882)))) (q (q (q (w 0x3ac2a381990c4a 0x323219fc33f10d2 0xaec3f186090266 0x18345e5841510fa) (w 0x161c58187830f16 0x1734334835318a2 0x17dc54781cb1b2a 0xfb62e6866904a6)) (q (w 0x5e40c7823110ed 0x63e3fb859d08ba 0x63c15d87af11b1 0x284c5fd8af300a2) (w 0xdec1ba835305e2 0xe2a1fec3ed0c42 0x144505830f0d56 0x1a7419c86ed0e16))) (q (q (w 0x94c33d438b8576 0x2c941f6862106a6 0x105609c8d5c8813 0x2c943f1838b0812) (w 0xdec1ba835305e2 0xbc40c783ed0c42 0x18841bd837506a6 0x159c2d2418f87da)) (q (w 0xff42e685f7049a 0xfb43108253031e 0x9361bd8620831f 0x2b2129cb270259) (w 0x322056c1c30442 0x24141c640c98e72 0xbe21bdc30f0c82 0x5da1c5c2fb1a3e)))))) (q (q (q (q (q (w 0xa2c13643ed8a66 0x59c681868d03a6 0x2afc5dc88148517 0xfec0728acb07fb) (w 0x10663b385368813 0x240c31f83d90e2e 0x1e0c1ee840f0a36 0x1894437884f0d52)) (q (w 0x13140c5885d10ca 0x21a4251c0eb10c6 0x14dc6d58aea895f 0xf640fc87170ece) (w 0x146c42789670c7e 0x131442e881310ca 0x21bc20780eb10c6 0x12e64148ba883f3))) (q (q (w 0x110425c84a310e1 0x62c339886d07ba 0x128e26280eb10c6 0x219468a884f0831) (w 0x14da20cc86f10ba 0xbac24d84910e22 0x1cec207862b0056 0x1aa43c183dd1206)) (q (w 0x217443284c50ca6 0x218c07281510316 0x1062248c5d901d6 0x21c435487831206) (w 0x62c26285d90922 0x124643780eb10c6 0x219c59181f910d5 0x62c1ee86a910be)))) (q (q (q (w 0x240c0758863098a 0x18fa0fcc3df0f06 0xbac093849b01d2 0x240c0a8885d10ca) (w 0x2254227840f0f06 0x114c3df8509032e 0x21bc35480e507ba 0x62c075886310da)) (q (w 0xf7c0fc862b098a 0x14341bc8cb081d3 0x114412687bf1aca 0x3a44388491079e) (w 0x217c1ee83df03f2 0x218c072818b098a 0xf6417540e981d6 0x6040aa86790bc6))) (q (q (w 0x3940a8885d10ca 0xf7420787831206 0x131407588630d52 0x219c275886f0316) (w 0xf7c05b412787be 0x11240748868816f 0x142405b81970f7e 0x62c1ee80e5024e)) (q (w 0xf7c0758863098a 0x217c2518868816f 0x189c074c0b71702 0xfec5e883fc824f) (w 0x114c220885f0f7e 0x2ea443683dd0ce6 0x218c0c584c5024e 0x2dc072887101d6))))) (q (q (q (q (w 0x102449140e581d2 0x62c1ee8441016e 0x3a60758863098a 0x39607484af01c9) (w 0xd340ae82df0199 0x3a630780f6819b 0x62c42f895d10c5 0x49e4c6867c81ef)) (q (w 0x17aa0c0c30f0719 0x77428a41f98b92 0xf7e4c785f0849b 0x72c0e381cd0769) (w 0x193c56f8802876b 0x20ac43d82bb06c2 0xd4c10687411662 0x100457585ad0b36))) (q (q (w 0xe942af8b6d1196 0xbc42ec883f0752 0x71c0e685f1147e 0xeac56d83f30396) (w 0x834360887a874b 0xe9442685a5116a 0x158c1d583a90abe 0x71c0e688d711a6)) (q (w 0xed425586310396 0x35644b343a585e2 0x71c0e68dbf0796 0x1441da88d30396) (w 0x734178883f074a 0x33ba1d2c1cb038e 0xe941fec8ab0c56 0xe960e581c7039a)))) (q (q (q (w 0xe94433862d19dd 0xe960e681cb038e 0x1ec1d781e900a1 0x1694215842700e2) (w 0x157c56d884d07e6 0x11042b183ab0752 0x19c439588c71136 0x17d423987c91922)) (q (w 0x233c4bc85630ac2 0x7341fe84ab074a 0x1ee4bb81cb038e 0x72c0e381cd19dd) (w 0x259c3168dbe83d3 0x234c4bb883f03d2 0x71c0e581cd1c02 0x1ee1da839900f6))) (q (q (w 0x22520e3c4c50c7d 0x179a0e5c30f099a 0x23b20e6c4530536 0x62441341e980f6) (w 0xe9622085e68733 0x31c21d4c3cb1101 0x1cec259895508c6 0x78402884030f06)) (q (w 0xa411a89971632 0x3b408786290066 0x43e26080d508fa 0x12cc23186291c01) (w 0x1c439d8011087a 0x11f4201878302de 0x1bfc0d3874b037a 0x2f7a0d3c1c1037e))))))) (q (q (q (w 0x69c02842038406 0x43c083810b0406 0x43e26080d501da 0x18643b5893d04e9) (w 0x209c5df8010834f 0x6140d381070586 0x1ec06a810f0312 0x69e03d8962821f)) (q (w 0x80e200881b055d 0x80c0768af50f1d 0x265a087c10f0802 0x11f407685b303f2) (w 0xeae08784bf075e 0xebc23e81f912a5 0x43c25f80310756 0x18c4087c0ed01aa))) (w 0x3f3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(16,1139547611097399503),(21,14362787926),(25,963884132261617799),(28,6862891436129814577174),(29,6752269527285920596103),(33,1121512319182250137),(34,1116978477884383260),(35,128654538801323),(40,1425454),(43,139100234809512),(45,569514684466392652439331405958),(48,1035945575932190859),(51,76171219020335034714685615),(52,5132043911673302775957305420914833),(53,4624946511013085029141205778276488),(58,963203791195364248659031146513),(61,229),(67,1116995523670302840),(68,5111781306087448420074736876699680),(78,1080966175620202544),(79,72846304045474638944657577),(80,58830449360938),(81,136349643374625),(82,74962034730071763123576887),(83,564568665895151981096003018889),(84,1008920128266493985),(85,1504245711217672239),(86,8486344547104082747565),(87,7859263322892843270280),(88,15436873761),(89,554660008236426879083647959175),(90,37886791143605540932545076570524688534),(91,119310703312950),(93,86448526675474819022266387),(99,9298240006267967348906),(100,792356586808438597562869219360),(101,9150517408498885935224),(102,6936818044911406522522),(105,103366643605651),(107,614090803631881119930512515220),(108,9335137998015148204239),(112,9150666050926625734753),(113,33853797089752859659304994),(114,14564114486),(116,4612231001816558919705),(117,123709622239286),(123,8855446074959027961910),(129,1035928528602734689),(130,64987511238522682488291475),(132,1139477232084254752),(133,824242854582894678),(134,940906972121243738287561424925),(135,116012369764503),(136,117659959230615),(137,12322934001327489499150),(140,43433863675930),(142,111838700131437837862748244),(143,145657469730896578290034604044681839067154),(145,12683968544),(146,8523422699330978586766),(147,12655011423451884421152),(159,8892371099300633370793),(162,12483747926),(169,20771215915279992792381778674554478618),(170,136351656902713),(175,1855536378696826912),(176,123314123386405015691821122),(178,1026944424528289937),(181,124528251687765581851000857),(182,9335169519364047372441),(183,3689646078158121992209),(184,157232310468630),(185,157232310468622),(186,157232310435854),(187,1745010702),(189,157240564908046),(190,15436218401),(192,1441218405239021600),(195,1441214007192518703),(197,12214255649),(198,564568667998080806049184645265),(199,139104395567159),(200,436897547668365329),(201,8892357587952532578508),(202,123155772473377),(211,123708950970521),(215,199018785882147),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,13578425000094364835885),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(227,1693472765024043112),(229,4464621025927757226016),(230,1657386792527863825),(231,23757406307),(235,1324083581899038726),(236,1324087979945549830),(238,116010692018355),(240,8634008573885799587975),(242,4169356017260407496721),(244,15100747921),(245,1504317179809054734),(246,1035927981128999046),(252,9150621006136138653847),(253,1058448728514699406),(254,1085492869622636697),(255,321),(257,13892673569),(259,277331515939561726011110653986),(261,12987016787981905428497),(266,132506251927697),(270,10994736874783114616842),(271,10994736881380184383498),(274,71031291808897980798419078),(279,16980025523),(280,139104395993248),(281,563003285104230429),(282,114363102060679),(283,1053944578930204810),(284,130869909619361766283935761),(286,1072086299601816100144589045774),(290,1058448728716075162),(293,824255498362609710),(294,100067639189658),(295,8892172917275381571719),(297,576945347090337350419834077318),(298,13356005721448724906026),(299,1139534413333717165),(302,138554573168781),(314,10201727009),(317,62126433763345),(318,247723820377620494),(325,3367566349224661081091790417276970943113256970),(328,1360149213027319825),(334,824256598410469415),(335,132505043869835),(342,14564376778),(343,1277985),(345,1393961290849851801629038911756614519897735200),(348,136123914096138964260731154650879536218118),(352,11289668611578937106450),(353,702641815480746017),(356,100067639189650),(357,56221839838157080735432850),(362,96768767647759),(363,1085463728806281351),(365,102816753819818),(368,9335137998015013806255),(370,7969808679346279465096),(373,307039356319737415769300418588),(375,48384350666774),(384,842273747042099354),(392,1053957225595887754),(393,9150269686871960772624),(394,1441184319908610073),(399,614054529363309102598229131288),(405,1116996623853338792),(413,1414162722144362522),(414,343),(415,123707273224246),(420,455612715245090992391564951686),(430,117659958435863),(431,14020088509751536082989),(435,63140865400595676616439425132464144412),(438,2515266397298923014271456770277404),(445,4464634540573118095392),(447,76169189635252962353954964),(451,262473513392659557448776220682),(452,1121528813669064864),(453,93702597957880921314410536),(454,175925887434784),(455,175925887369248),(456,175925618933792),(457,1288055334098911249),(458,91282533493061170858680334),(459,2028471242300489109506482273075206),(460,1008886590141939745),(461,435578046347533668746836626380672511188998),(463,14794739153262386675778),(466,1657439569421631536),(468,8855274856800871374880),(472,75264524628591471295561904),(475,1468216364308684806),(476,1468220762355195910),(477,1085485721589465289),(485,62126165450784),(486,4026990640),(491,1053921485226065969),(494,53332220182560),(495,381),(496,1049465171377447046),(497,129207784300683),(498,11806974655894640771104),(500,72543851175597252340236432),(502,265742617738952726),(503,6368939089060312379136007819632686),(504,1135009372893020214),(507,1486230763086635018),(508,1486246156249423882),(513,2147663886),(514,6973693518111768363158),(520,9298240006267967332527),(522,9150404801457985888283),(524,62478746290120709004993020784477274166),(525,1058470171273437386),(526,123708816752781),(527,1819518574713471015),(532,12322785372643846045710),(533,1504246261309063182),(534,1058470171139063982),(535,76473745627647470988599449),(536,123709554925713),(538,62871780058454819286024214),(541,1085491219147604110),(549,1657386792527716369),(555,1085492868750647503),(556,413),(558,4026990624),(559,1026937277300465809),(563,76170222544830296958304288),(564,1139523969047036075),(565,960738189015586722443776229393),(567,96768768532615),(568,1085494517279621265),(570,2250768520160596983833),(572,5030631860934444735308793803636880),(577,1522263958689046546),(583,15503671382),(588,4612172457768638611488),(594,123709554925721),(596,76473745654670720771915854),(598,61057616682885269330567226),(600,1540279456911474758),(601,1540279456911474710),(602,1058448728514551943),(603,1540278906820018198),(606,118211392684171),(611,115461204443282),(615,7895909108658951888924),(617,1139477232016949273),(619,175925820325917),(620,4611951758295341178894),(622,9335133469124001595504),(624,4612194978516896579613),(625,2434136767347830231678982132613144),(626,1396214296614469687),(627,1414190210337841178),(630,623996742093032377856596467912),(633,1121521666105114777),(637,9335110972568892022937),(639,1288077327485755417),(640,157233317068817),(642,1288077327754256416),(646,819754099772031030),(652,111063292403859),(658,33853797130285256305639458),(660,7140032177226189398194071995605024),(661,12987052816778052313120),(662,6510051384),(663,9150666052578712027296),(664,1058472919917772935),(667,113652309244507547402698824),(668,824254950284402785),(669,8276094665860160089353458796740640),(670,1585320401323032608),(671,16616688715104353277841031299877453839),(672,4464621021529240895520),(674,85767141728284),(677,16980058293),(679,72845455409661261185933454),(680,1917155),(681,1859767),(682,136355885244595),(692,131951865233441),(695,1058464123825021063),(700,8671010148973494280327),(702,1621357445551554600),(703,43433863675926),(704,16107626608),(705,131953543487632),(706,265743168031686678),(710,1080992019110232232),(711,623996742093032377854448730280),(712,1117024664621220008),(718,1116994974383554617),(720,126456051720215),(723,931007081019907730490600063032),(729,13893066891),(731,626470506330039868423944143031),(733,277331515939561726010775109666),(734,307042076882487431396084695084),(735,13429788193594314154028),(737,132506923409578),(738,1085496717980688557),(739,596756014607177867081553363110),(743,72846525437937515333279914),(744,8855504637148823773366),(745,4464621025927287398432),(746,1135037413930401964),(747,9298244509318174744777),(749,9335169526511208890573),(753,66527433523256),(754,1657386792527921200),(755,1657386792527724592),(756,1288072925815160849),(757,428),(760,416),(778,112443752373287389384572978),(779,7870322672225898957079418149060642),(780,15033630753),(783,139104932561077),(784,1139547061341356205),(785,626472622134714151108481548432),(797,113260167282721),(799,1693419988130267224),(800,1693419988130267192),(801,1693419988130136120),(802,1693419987324829752),(804,371),(807,7785300018),(812,34714767393886764328940354632340517085829910700066),(813,1711436585663037500),(814,1711436585662906428),(815,1585320401054597152),(816,4026925088),(818,8389001245),(821,9335169523761154588851),(823,10470162465),(824,424),(825,508960090113040416),(826,10200997911),(827,563003285641101341),(830,12987052816778656350240),(831,270242368068960270),(832,11677589519),(833,508950192360439825),(834,4612231007314788188192),(835,14351864145614343323654),(836,8486466158039661658246),(837,14499438098204019736582),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,3758489632),(843,3449143),(844,1134986279256711183),(845,3514655),(846,3547451),(847,557129238669591922964911570999),(849,3481873),(850,3547417),(851,163425615864559321056148537350),(852,53332488683552),(854,123159127375905),(857,1085497266461343889),(858,32989308600346),(859,139102583742621),(860,14499591230488700059682),(861,14362001441),(863,1085492868750647441),(864,63775634284586),(865,277331515939638287204440408098),(866,3186983),(869,3186987),(870,53332488618016),(872,2213825487468602064910),(873,436897547668373521),(874,1139545411201802400),(875,3481903),(876,24181431311148993462222862),(877,3547439),(878,8670902062032614441095),(879,3186995),(881,544988887064903712),(883,128657893703713),(884,129207784562827),(886,3547447),(887,1414163272303001629),(888,3383611),(889,3416379),(890,84668301631510),(893,1117005969499996217),(894,30790016974870),(901,3547457),(902,3187043),(903,96723363809133163582980128),(905,132506923581645),(907,14942313105852063088706),(908,15052993570294320398402),(911,3318087),(914,3318091),(915,927841588460568591),(916,3383631),(917,3481935),(918,3514703),(919,32439284351002),(920,1117005966950203407),(922,3318099),(923,1080966175620202557),(924,1117015865104793657),(925,3449175),(926,3514711),(928,1040445325121503367),(930,14020088512500718198876),(932,544983387359035417),(935,111611974123661),(936,48384350666807),(937,3514721),(938,126453636219014),(940,1080944184179867760),(941,66528238829624),(946,1116972981198831736),(949,10470228001),(951,481930244065239087),(952,3481963),(953,1139543212648112304),(954,277331515939597768003812868140),(956,1053941280395296874),(958,1135037413930401981),(959,4611951758295341178902),(960,16980541501),(961,420),(962,15033663521),(963,3383667),(964,3416435),(965,3449203),(966,117270269065076169429549090),(967,2147696662),(969,1288077325875019802),(971,28723617905),(972,26599578080275080573018134),(973,9298244509315087335593),(976,32989308665882),(978,68727597662268),(979,4611951761595419590678),(980,175925887426585),(981,136351858475181),(982,247611886577249404253492232224),(983,481918149437308975),(984,122408203798455938494070850),(985,206716307021912),(986,1441182120080048145),(989,871584748658467005220858331168),(990,9298244509318174605513),(994,277331515939638287204775952418),(1003,5608467799828595679289),(1004,11807033199947459985440),(1007,113259898847265),(1008,1139543212648169641),(1009,32989308706842),(1016,11806758476523107713056),(1017,265738768240222222),(1020,12987052816778924843040),(1022,76169927396920719559032864),(1031,1666395639304904723),(1032,927821796849270862),(1034,819735405792378934),(1036,837749804301860922),(1039,9298244509318174343337),(1040,136905037275306),(1041,13577366650333239574575),(1043,1008886590141939808),(1047,1053958323832209555),(1049,579418808948415062281202778248),(1051,96723363809133159824875552),(1053,1040428282691068039),(1056,9297978754050212732982),(1057,297137346941367964621597106216),(1058,1053955576193826954),(1059,6936818045462168944774),(1060,1121521666641600657),(1061,4612231002364838346784),(1062,1053959974777635020),(1063,1116992771535577142),(1064,3579064711049474424846),(1065,15089733922307694616582),(1066,1441220608355901472),(1067,14315123789751940145186),(1068,14905419600110645796898),(1072,7600878292671192629274),(1082,8892168412026620747834),(1091,12550594707),(1094,481917599077490714),(1095,96723216208173269390852128),(1096,481918149437284378),(1097,53332488609809),(1098,4464621025927824343072),(1107,32989040082969),(1108,1080987069696835665),(1110,1116992773346951200),(1113,32439351566358),(1114,1062978719843836079),(1116,1139543210299195573),(1142,125359426314385),(1143,12322934001327489499206),(1144,8633913992795529773222),(1145,113813011112078),(1146,1711436585663037499),(1147,3383583),(1148,2629919),(1149,55616380669045303061651592),(1150,68722698223645),(1151,932341891634372743),(1152,303),(1153,3449209),(1155,1657386792259289135),(1156,136354475212833),(1157,3579082729847909646368),(1158,1085494517749383337),(1159,7464223873909382364845528995692578),(1162,139104396075196),(1163,113812741693455),(1164,188022327394323),(1165,2292159902540046377448017102250018),(1166,1135043459364593742),(1167,72543814246066556087255072),(1168,124523824041332732282142752),(1170,1711436585998450748),(1171,8855256894083166593046),(1172,3547423),(1173,1058448728514674830),(1174,481917599413035034),(1175,1441214006924009504),(1177,579424854020289055635369484460),(1179,114363101405199),(1180,11142315338119512449038),(1181,15033565217),(1184,1396182408629731366),(1185,1035945575999725773),(1186,2629947),(1187,4612122900030594367530),(1188,127005807804470),(1189,125359426371738),(1191,1139543212648317130),(1192,1139513522008596634),(1195,10552573517244150317082),(1196,102816485294234),(1199,1134987379708313724),(1200,4611951758294938427406),(1202,13893214362),(1203,68727597629496),(1204,1026944424327389391),(1205,1288061931168702486),(1207,3383607),(1209,2629943),(1210,76473708653076938157908120),(1213,851283145722814619),(1214,3383639),(1215,626472622171585122908642083016),(1216,2547999),(1218,139100436193426),(1219,1139535512979595432),(1220,1396148323769171990),(1221,9150593984536427307062),(1223,3416445),(1225,13892796555),(1226,72846193360505497414140073),(1227,14362820694),(1228,1414163272303042586),(1230,8892357587952331227312),(1231,8892357587952532611276),(1232,70728875868538639284846730),(1233,968387733096882311),(1236,14430150810),(1237,1139544862251368652),(1240,138550948626493),(1241,126456320720957),(1242,70730573176181545961619601),(1243,1135035759427665981),(1244,1085481323139833991),(1245,623997044324487280414646984908),(1246,9150638961153368858711),(1247,130304208887976),(1248,134702658117778),(1249,126456320720923),(1251,132505715417264),(1253,1139544862251368657),(1254,1504253408134668358),(1255,1040445877024571527),(1256,139100771729565),(1257,596758434119240261596547211430),(1258,4612208486565724749856),(1259,3039543),(1262,102816753819802),(1263,1441220604195176480),(1265,8633918497494601515146),(1266,1085492869623087313),(1267,1441214007192444960),(1268,2170465435547780508135207559380998),(1270,14094393491),(1271,14429937811),(1273,24830951459),(1276,2039894),(1277,983126),(1278,1117021357562339383),(1280,1666400589724663858),(1282,8633913992245169733770),(1283,1396148323836420118),(1284,136349642858551),(1286,467997858884264306003884032134),(1287,113813212414094),(1288,1414162722278686746),(1289,1884387),(1291,14430150858),(1292,15772278938),(1293,72846488503903778604712080),(1296,1139543212648317098),(1297,9187577554574280925337),(1298,11806479219253095694365),(1299,123708950970513),(1300,139104597450987),(1301,2040035),(1302,15200626076826045120544),(1303,9335169526511544598745),(1304,1445688469694636058),(1305,563012079788089376),(1306,9335174029561348923596),(1308,96218677321870),(1309,544997681010171936),(1310,788221204657979531),(1311,3416427),(1312,134704537428114),(1313,1085481323139809415),(1314,788222854663643278),(1315,16980082797),(1317,76473192009125538680750227),(1318,68723436552224),(1319,132506252411087),(1320,129206710821018),(1321,139104932765884),(1322,1630387734752092202),(1323,131953073455153),(1324,131951059410991),(1325,68723436568618),(1326,8412728726839155613899),(1327,1441218403963764753),(1328,1040449725315760270),(1330,9150670557827942711496),(1332,9187564042676491387087),(1333,851282596235452572),(1334,1121521666642092236),(1335,1720347),(1336,33853797089752859659329570),(1337,1121499673859096746),(1338,96218407903247),(1339,1914056233065988110),(1340,1116994972370288697),(1342,15101141152),(1344,68915671633582329186009230),(1345,767614100285683728870908674075),(1346,819734300642893839),(1347,1008909680959914017),(1350,66524144861216),(1352,128656954998988),(1353,132506251952273),(1354,1441220603993653277),(1355,139100771664029),(1358,1117024661197946937),(1360,1026944424662892697),(1361,11806479223651947700256),(1362,134702725243050),(1364,13960339595),(1367,3209985700644520198170),(1368,14351864159359312551942),(1369,13577312604388730871887),(1370,3247018808627060539418),(1372,544988887400448032),(1374,1080977167783157775),(1378,53330273763357),(1379,62126433886240),(1380,12618608874393092939858),(1381,114363102478471),(1382,1085496717913743495),(1384,1085497268072161425),(1386,8486466158589753508040),(1388,130307229155533),(1390,1026944422649266333),(1392,1441220604195110944),(1393,15772336333),(1394,139103993028781),(1395,1396163716999209010),(1397,563016481458970684),(1398,1288072926284955665),(1401,76473708761182573218447534),(1403,927827290380279867),(1406,15089999657227509891106),(1407,139104932552885),(1408,188030850195478),(1410,123709018054801),(1411,123708816728209),(1412,124528251687765581783891993),(1414,1049465718582927530),(1415,130305953980587),(1419,9335137998015349252265),(1420,129206509420686),(1421,9298240006267967496396),(1422,15975961310915394396174),(1424,10552573523842025390102),(1426,432),(1428,131951059927073),(1429,139102516641946),(1430,139104396075189),(1431,792729753094414482),(1433,14363033675),(1434,1139547061341741268),(1435,139104865845460),(1436,8892344039765488893968),(1437,945799907514777614),(1438,1085491215791685665),(1439,1292580927314640918),(1441,8855450582408893153424),(1442,614091105974070521880817033358),(1444,307042983687456028022492430370),(1446,139104865845465),(1451,842273197286178962),(1456,1085468127255675049),(1457,1026944424058912921),(1464,1288072926284922897),(1469,2271877479334687806636249575604240),(1471,76473745650166571388731592),(1472,14362992845),(1475,15906554061),(1479,8892380109248801398926),(1480,15089945614031377539106),(1481,1288077325875019790),(1488,11806461172968749006865),(1489,1040445326933483655),(1490,1288061931168702478),(1492,139104865886413),(1493,76473708756678421285077164),(1494,1540279456911474743),(1495,936862535436583047),(1496,932356186829086859),(1497,8486322025257252274310),(1500,1654931),(1501,1085463728604979342),(1502,14564368538),(1506,50180385222982426264936842372453842978),(1510,61661120465599488792330378),(1513,968388282986668167),(1514,134702389682322),(1515,9150670557827942441133),(1516,1135011021960126620),(1518,842273197621723275),(1519,788210208669253766),(1520,1396148323836420134),(1521,8195009592078263236151727312142370),(1523,129207784562858),(1524,909790900363083818),(1525,11806425144171730042905),(1526,29922832695026112912244742),(1527,15101263905),(1529,9298244509316563935374),(1531,6973707030560253272199),(1532,1035947225669755014),(1533,9335169526511208620205),(1535,113259361722383),(1536,8634040110076361064586),(1537,1135030261869445181),(1538,927843788289327131),(1539,1080966175620202523),(1540,3209985700644520198158),(1541,12987016787981905813536),(1543,837768498281513018),(1546,56826413423925238221193362),(1547,842269349062525062),(1551,101716571013289),(1553,6862977020473640075402),(1554,1080994218401956011),(1555,1139539913509036205),(1556,842269349196808334),(1557,9150593952648576835612),(1559,1139543212648366256),(1562,12013748371),(1563,435806883542358030672054009992),(1564,1139513522210095274),(1567,1058470170803527855),(1568,1053969871657287846),(1569,15100805209),(1573,15771869323),(1574,9298280541963685331113),(1578,1139547610761617589),(1579,1085492869623120084),(1581,139104932954293),(1583,14094393501),(1586,9150422813659485626426),(1587,1117024664621293736),(1590,102265051635847),(1591,623996742093032377856395141320),(1592,1117015867252736089),(1594,8634085150470546735193),(1596,1085491219280551951),(1597,128104850071694),(1601,927841582420713487),(1605,130305752514731),(1609,1085492869622661273),(1610,614091105974070521880817033383),(1611,1026944420635943057),(1615,123709018415303),(1617,1116991675178483832),(1619,842264949942206598),(1624,9335169526509195460789),(1625,139104395567261),(1627,8412557571359201657000),(1628,1135039055613829232),(1630,15089733908563463725062),(1631,13557522589),(1632,8412557571358597644445),(1633,788223404419457159),(1635,846779546699481258),(1636,76473708756678421285118124),(1639,9298240006267967250602),(1641,842269899086971035),(1642,1139513522210095258),(1643,1418681715068764186),(1644,846779546028318867),(1645,1026919682631098536),(1646,927840490828922958),(1648,117657945169943),(1649,8633913996085943459883),(1653,963872585039691799),(1654,117659959230487),(1655,126455918198952),(1656,1085481323140030609),(1658,1396163716999208998),(1659,3367548648892260790728930442054176270729756678),(1662,968367938397724810),(1664,14942159963120948363279),(1665,14351864157160289263626),(1668,15436283937),(1672,1711436585126035516),(1673,9187505471138766872729),(1674,122408351372412926619615298),(1676,123315045737123898500644930),(1678,846779546430816403),(1681,129206509330589),(1683,1040445877024596103),(1684,247603725590029680316829155334),(1686,15772278931),(1688,1080966172666945587),(1690,932345739992227975),(1691,129206576603271),(1694,1824005133722869778),(1697,1035951623716331725),(1699,8412728726838752960665),(1700,61479310120980861581227729059322331170),(1701,9335137998015349260457),(1702,64684246671374755394920582),(1706,1026944424595849423),(1707,9298167937122211668057),(1709,10884029392041627942946),(1710,1116992773615460380),(1714,1085494517682217105),(1715,9298001285247925452954),(1717,932341891634348167),(1722,195614475623089175148057739279),(1727,1121528812259319953),(1731,824254950418817166),(1734,1080943082922696719),(1736,123616354679158742280585245),(1739,1116992772810154000),(1742,123314123386407213708361757),(1746,1468222412025290758),(1749,2535548817784198423396314847182882),(1751,9334831712004035788945),(1753,65288783476248604570755222),(1755,8264983604474263158880),(1759,9150404814659709632569),(1760,75263491412736369298186390),(1762,1080962878159519856),(1763,9298244509318241558704),(1764,129208052473995),(1765,1026919682966642856),(1767,8855491099955487432747),(1769,1116976278525370391),(1772,9298275989428407902297),(1773,1360149213027319846),(1775,9298122867041077305433),(1781,720662262378037309),(1785,9150292210922848043128),(1787,114852565094405883485233181),(1788,8670987639219748421766),(1789,842273747645841542),(1790,9150593984536695742522),(1793,9150666047630171045977),(1794,8633913992243559088167),(1799,126454038732857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec21c83fb16c5 0x1446b380388757 0x71463d89ab0592 0x164452081790332) (w 0x118c230850f0a8e 0x283c620845b1a8e 0x3b40fc89cf087e 0xc458c802f0222)) (q (w 0x43c06a81150052 0x296404e403980f6 0xb2402889071ace 0x11640e28c7b0ef6) (w 0x2dfc21f858d0a1e 0x48432885770c4a 0x11542a3849f0332 0x110422d896908c2))) (q (q (w 0xe428188ed0756 0xa40188b190222 0x1ec08780d5022a 0x3b428087ca8073) (w 0x28121d5c5eb0d36 0x1ec3288a231502 0xed42f98d6a876b 0x1408883ab00a2)) (q (w 0x13cc08a8029005e 0x11ec58c8a410222 0xe411a848b0746 0x4540188029141e) (w 0xeae03d810f01aa 0x141da8c7b0b19 0x2d5c4d089e2876b 0xdfc3c2883687fb)))) (q (q (q (w 0x194451183070242 0x5e40cb8b208243 0x163443e83290262 0xed402883fd0242) (w 0x17ac592869b0e16 0x12841d5846516fe 0x3b42458a410746 0x2c64011802f000a)) (q (w 0x10fc28782350072 0xa4507811109e6 0x43c06a81150062 0x355c475402380f6) (w 0x8e01181f88243 0x22f426681270965 0x2b1c603412791c6 0x1441fe878f1362))) (q (q (w 0x26ac06b8c7b032e 0x7e61f3846518ce 0x166c36086550671 0x4846fe82170576) (w 0x1a7451f84b31316 0x17ac59285f10e7a 0x17b402883fd0cc6 0x49c0fc847b171e)) (q (w 0xf9c31284410056 0x7e65e68194824f 0x49c0bc80d708ca 0x122c520849d0942) (w 0x8c620862507ce 0x10fc50783f30a1e 0x44423e80ed046a 0xc458c802f000a))))) (q (q (q (q (w 0x43c06a81150052 0x5e40fc40238072 0x8e26080228073 0x35e03d84851aa9) (w 0x482087c07b02c9 0x44632086450c1e 0x252a093c07b0759 0x1ec4b4416580f6)) (q (w 0x8d603d89e483f3 0x2a821bfc07b14d9 0x1ec00743ab80f6 0x2603d8008801f) (w 0x2dfa1d6c07b1375 0x1ec27943b580f6 0x102603d8c5687fb 0x32da213c07b08ad))) (q (q (w 0x1ec64a443980f6 0x5b603d816c88a3 0x336a22ac07b192d 0x1ec4bf445780f6) (w 0x11ee03d8a5c88b7 0x1afa248c07b1a25 0x1ec006449b80f6 0x128e03d8cc0801b)) (q (w 0x372a0fec07b03f9 0x1ec22f44af80f6 0x36603d80d888bf 0x2652254c07b0951) (w 0x1ec4da44b980f6 0x130603d8932897f 0x1b52274c07b0b8d 0x1ec27d44eb80f6)))) (q (q (q (w 0x13e603d899e89e7 0x2b721d8c07b0761 0x1ec42444fb80f6 0x49603d812489fb) (w 0x2d12280c07b1aa9 0x1ec649450780f6 0x1a603d80688a13 0xe2205ac07b0169)) (q (w 0x1ec517438980f6 0x14ce03d85b68a1f 0x63229ac07b1339 0x1ec053418d80f6) (w 0x1ae03d806a814f 0x163a03dc07b0325 0x13941a641938f36 0x2b9a272c353070a))) (q (q (w 0xbd434a454d8e72 0x22240808b008abf 0xfbc57045618c56 0x24522b1c35b13be) (w 0x1a522b2c18106a6 0x192430545b7830a 0x1cf42b0888a8b73 0x18b442e45618bd6)) (q (w 0xd6437745618ac2 0x5c40998a508b8f 0x5d22e4c0ed0046 0x1c2c494839114ea) (w 0x15862b0888a8bc3 0x78c1f18ca70449 0x2d0c6458cc2844b 0x18bc520848b0cc6)))))) (q (q (q (q (q (w 0xf8e00385150a2e 0x17e22f6c36f1a39 0x9d40b945ef8936 0x16da2ffc0710116) (w 0x23e41c845b78536 0x10141a5460182e6 0xffc20d8d36880b 0x110c29e441b9636)) (q (w 0x10ac394815e8c6f 0x145c5dc814e82bf 0x20445ef8680829f 0x21444e464580e2) (w 0x192650b81268c8f 0x7ec61489590019 0x43c13a41fb8456 0x11945e946638ed6))) (q (q (w 0xf0c3a8802a8cf3 0xa245a443c3875e 0x220233dc247051e 0x23a443688e71546) (w 0x279c54e845c8d03 0xf2a355c4590e02 0x8f235ec8a10df6 0x9b40d4855f10ca)) (q (w 0x1b5c592857f010a 0x340a2afc5610ce2 0x1afe2b0811900a6 0x2e4c36ac62b0055) (w 0x1b862f5869b10da 0xbe468182d10d19 0x1b84132807d05fa 0x2a3434b82850512)))) (q (q (q (w 0x20d446687830d56 0x236c54e88e710da 0x60c3f446e18ac2 0x1bde5878b368ddf) (w 0x228a37fc4cd0cf9 0x4cc0fd47118dc6 0x1c565c9879300e2 0x1c6e17d898102e1)) (q (w 0x1d1e00484391871 0x2ca40c48455117d 0x1db639b845c8e97 0x2e923cdc2631749) (w 0xadc11d81f50a7e 0x1ad43b6809d0d36 0x20d42f5878f0f42 0x1cdc4048881119a))) (q (q (w 0x2e404ec5610ad2 0xade0a1814b0266 0xf7229fc7690af9 0x14523b6c2ef0846) (w 0x1f2606d879f856e 0x100a04ecc070139 0x200e55e87db8202 0x131431285011c05)) (q (w 0x22c423e8487175a 0x206e31480e09023 0x16ac32a866d11d1 0x145c30683f30b36) (w 0x1dc43cf847d0c9e 0x373c3d7867106a6 0x220415d82b711c2 0x21b232acd2d00a2))))) (q (q (q (q (w 0x380c32f48298b02 0x7e43a688bf0072 0x204421e897d0882 0x236c0928625077a) (w 0xfec093858110da 0x33c24384890016 0xadc28b82b700e2 0x24a401c8b928cbf)) (q (w 0x204421e873f03f2 0x49c46d8125077a 0x33c243800b1702 0xadc32f84891162) (w 0x2ca420140399052 0x40401c808f0cbe 0x1224458858110da 0xadc50c882e8073))) (q (q (w 0x363402843bd8072 0x240449c465f8072 0x296450c805111c2 0x220401c8051056e) (w 0x22fa32fc65f077a 0x18a43168b0501c2 0x117c05c8007013a 0x197e1de84870cbe)) (q (w 0xe432f865510d9 0x1e9a01cc79f077a 0xef618680f30306 0x239c7018cb90c85) (w 0x197e3a586ee8cab 0xd32377c0db13d9 0x20a23a5c2b70f92 0x22c41bb85691006)))) (q (q (q (w 0x2e4a408c24500a2 0x1952414c86d0ad2 0x4a41838329031a 0xadc1c0819711f6) (w 0xfe01f81c3038a 0x1e5406780d51022 0x1fa45928b1d08b2 0x1443a58abd09fe)) (q (w 0x1e7c24488b1048a 0xe445085eb0d36 0xdbc4144129856e 0x3543a58007141a) (w 0x1a6c3cf84891162 0x14455e82b70bd6 0x89c1a8418d8072 0x914094818d1b8a))) (q (q (w 0xdcc6b34129856e 0x8ec2cd41c38392 0x7d45bd84250b6a 0x97c54a840316e2) (w 0x63440485690e1e 0x70c6e282cd06de 0x233441a84dd11d2 0x1a6c22c87010e96)) (q (w 0x12dc47086710ee2 0x4a42c0886d0202 0x1e7c24488b108fa 0xe445085eb0e7a) (w 0x77c5224129856e 0x2dc402880710f9e 0x1a6c45088030806 0x1fa20c6c1010bd6))))))) (q (q (q (q (q (q (w 0x2ca41bb803f0f52 0x236c094818d0ad2 0x1d2c1a9858110da 0x122445880cf01aa) (w 0x11643ca87010f3e 0x1aa01fc7c90072 0x10745e6406b814e 0x37c0cc815b00d6)) (q (w 0x1bcc2e3406b8016 0x20242b4896b0d5e 0x144c22a874e814f 0x5740ad80d504b2) (w 0x29c06f819900d6 0x1ae01f8881056e 0x239c2f484fd0f9d 0x4042f587490d36))) (q (q (w 0x29e43682bb1142 0x29c2b48c070f1d 0xaec080806b0fd2 0x220401c858110da) (w 0x75a035c8b1007e 0x4f4041868f0d92 0x15842bf878f0806 0xbfc0f98189014f)) (q (w 0x2e43c186fd0d2e 0x1ac45f88a1106a 0xfc44082bb0072 0x206a01cc8b10202) (w 0x22fc01c886d0c5a 0x18bc01cc00700d6 0x1fa4079892680d7 0x37c04e412990da)))) (q (q (q (w 0x2e40358129020a 0x1f2401f8881056e 0x2e4a01cc0390912 0x69a01fc18111f2) (w 0x15844f4406b8332 0x4162b087b0813b 0x1a3a001c5610005 0x158434841298ac2)) (q (w 0x6362b082ea82b7 0x1c5a0d3c561073d 0x158438c41c38ac2 0x89e2b0868683bf) (w 0x214a12cc5610d15 0x158465e42b78ac2 0xca62b0877485d7 0x33da1cfc5611a29))) (q (q (w 0x158468c441d8ac2 0x13762b08d00884b 0x2ac227fc5611a05 0x15842de45138ac2) (w 0x16f62b08d9c8b6b 0x35d22f4c5610d4d 0x158411e46558ac2 0x47e2b0811e847b)) (q (w 0x1eb215cc5610571 0x158427146878ac2 0x5862b0816089c7 0x14ea345c5611235) (w 0x15840b7453b8ac2 0x19662b0865882df 0xe6a11cc5610471 0x1584159439b8ac2))))) (q (q (q (q (w 0x54e2b081528567 0x36aa03ac56100e9 0x15841b3468f8ac2 0xa2e2b0828a86cf) (w 0x9aa2b0c62912e9 0x5cc19ac38f066a 0x2c9434d870b0db6 0x18428b46918bd6)) (q (w 0x19ba030c4010956 0x512255c93b167a 0x1862d9862d00c2 0x1ad22d9c2830cc1) (w 0x7a43b546a78272 0x17c5d9470f8cde 0x142008a6100c2 0xa6c6cb405f8122))) (q (q (w 0x1c2c38bc661071a 0x17c28b4719964a 0x28f428b405f8802 0x17c3448bb10ae6) (w 0x17e20080050122 0x2460808b3f0f25 0x21ac43f8aa311c5 0x284c374457391ca)) (q (w 0x17ac34d89568e93 0x100414f843b032a 0x264c02c81470266 0x12f20cac05f00a2) (w 0x21f214fc99300b2 0xa7c01544bd925a 0x264c099878f0b42 0xaf417f429f80c2)))) (q (q (q (w 0x1d3e1f6887c8e97 0x201c143833b0515 0xe5441888c910fe 0x1a743a78167097a) (w 0x62c2b48b250db6 0x12c3a48195053e 0x4cc02f805100c2 0x12e4c9814d028e)) (q (w 0x338c42d87810d69 0x144423e8a410122 0x4cc02f80510016 0xac101843f075e) (w 0x164200804b14c2 0x2e4c9814d00c2 0x216c43883610d69 0x2460288ce30fea))) (q (q (w 0x2440b3c1010f1d 0x51c099805f0016 0x29840158203029a 0x264c02c84010096) (w 0x15c4374400b80c2 0x164025843f0016 0x37e2005c4011326 0x2c0db800b1a5a)) (q (w 0x90c071404b9772 0x14b434a844505b2 0x624371875b0bc6 0x17e0c488c280b3) (w 0xe5a030c4f10a8d 0xbea048c3d1081e 0x51e18786430c06 0x1f020cac76d0805)))))) (q (q (q (q (q (w 0x34241c841b78b6e 0x92a101c4590e02 0x80e1018283051e 0x1a541b4831b0d19) (w 0x116438088550cc2 0xa1e0458bba8497 0x1f042c08ceb0d05 0x7943f6428b90e6)) (q (w 0x296c45287d311d2 0xcb460f820d0516 0x9e20f2c307132e 0xccc22e429f999e) (w 0x9d40f285ff0516 0x24a40498009064a 0x7960458307164a 0x9d414589df0fa5))) (q (q (w 0x79446d83210b6e 0x22c0f1829f0446 0xc1c04984590e02 0xc9453e847883cb) (w 0x152c311800902ae 0x7941f18c2718da 0x284c31480930116 0x79631681e30c5e)) (q (w 0x4cc0b181990bfd 0x1b40038515098e 0xc1416581c905be 0x2b8c00281e517ee) (w 0x18bc1f48b251252 0x22c049802903c6 0x3d43f24163800e 0x3d60fe82750806)))) (q (q (q (w 0x3d433789c302e5 0x58c4cb8b251252 0x1c4045862d0c5e 0x13a4202800881eb) (w 0x58e0f1824f16c2 0x2412b85530821 0xa40b18583183e 0x3d411582790116)) (q (w 0xd0c28a41c983c6 0x18bc20883e90c46 0x18b418286291426 0x9e40b185830392) (w 0x22c04980f50456 0xa60f180070052 0x9fc16582010019 0x1e5410185a681eb))) (q (q (w 0x18bc316816388b2 0xc8c17182e70cce 0x308c07a83070642 0x7260f18007000a) (w 0x29e418e8a5b0fd9 0x220c0518a4c83cb 0x199c0b181e511d6 0xac44e082dd03d2)) (q (w 0x18b418286290c5e 0xa0c140820d0392 0x1461180f50b06 0xa413f80071256) (w 0xfac2fa40a383c6 0x150c156859f14ca 0x19bc4d8866082c7 0xf2401a804903fa))))) (q (q (q (q (w 0xa0c140816308da 0x18b414381c504fe 0x2cb4566862f0c52 0x1c0028c2301ea) (w 0x28c0f180291256 0x5c418c839a806b 0xd5c3f688d5107a 0x18a453c4049949a)) (q (w 0x24a433086950092 0x4c22c8b250e02 0x41c076827f0506 0x78c014892b006a) (w 0x28e09981648093 0x1f743f6835b0d6a 0x83402481790306 0x24ac01a81070502))) (q (q (w 0x1582024c1e30052 0x361c53e800d06f2 0x5e413a876b17de 0x322c1998be881eb) (w 0x199c334878f0c1a 0x198434a835314f2 0x1461180f5041a 0x3b408380490c52)) (q (w 0xd4140827f0506 0xa60f180291256 0x15a201ac4ff0d19 0xbcc3c740498cbe) (w 0x28c41c740f58f42 0x2ec00a85e8820f 0x1a3200ac04d0236 0xffc02540bb844e)))) (q (q (q (w 0xce20b1cd370237 0x1a5c34e8a07070a 0x72615d8783164a 0x19820f2c0ed0985) (w 0x2c920a9c36b02a6 0x34c443642018dda 0x26644a281808407 0x38e07186408447)) (q (w 0x1b32127c3791171 0x1cb4221842b0816 0x7c45bd428b8bd6 0x2a344a0835506ae) (w 0x8f4592429f8302 0xc4c26f85e2855b 0x50c52842cb8fa2 0x8045f041438912))) (q (q (w 0xb6645987c08403 0x11640680451011 0x198a16ec18910ed 0x2c2171c17900c2) (w 0x23aa171c2e30c56 0xe43ac40a5814a 0xbce153805085cf 0x365a189c3df0cb5)) (q (w 0x11d41d44319830a 0xab2190c30d114e 0x40450342ad851e 0x18944de88ae8647) (w 0x381417f43258c56 0x2c9420186ed00e2 0x1cd43af811c8667 0x236219dc1bb0d26)))))))) (q (q (q (q (q (q (q (w 0xa840284325864a 0x88611080508687 0x1421b0c30708b9 0x545c943959852) (w 0x1c5402840158f26 0xf263f880508753 0x12ca0fdc1fb00a1 0x240c34b873b028e)) (q (w 0xf46538863e828f 0x2421efc21b044d 0x1aa41ee8899103a 0x100c026801b032a) (w 0x17ac39e84b30f1e 0x22740ca88ba8037 0x24661f8050809b 0x75e0eb81290d91))) (q (q (w 0x281c1c1c38307dd 0xc9e1938db287c7 0x11aa1f4c13310a1 0x4a411381bb06ae) (w 0x24a452f817501fe 0x4ec09e87570e16 0x1efc22486d30cfa 0x217c40988650e4e)) (q (w 0xfbe0a085ec87d7 0x2372200c1011311 0x236c3398405899a 0x2b615080ac8817) (w 0xf7220fc1c3083d 0x5bc3e1442b889e 0x1164380856288d7 0x28cc236c5f10de6)))) (q (q (q (w 0x6ac0d4826e88eb 0x3de4c580f688f3 0xd2225ec2a70bdd 0xfac43743498346) (w 0xfae4cb885b1316 0x1cc4266801b0ea1 0x1a6c1f581011726 0x1f4200dc9970bd6)) (q (w 0x2e4a26fc88312c2 0x6c42a886f0e62 0x2c9438585eb0d36 0x356c1c5401b932e) (w 0x154e42a88568a23 0xa7a2b0c7b311a1 0xda4071429f8576 0x218c55188c281c7))) (q (q (w 0xd541bd81d88ac7 0x215c363857d0c22 0x89c12c876903be 0x966144801d02b6) (w 0x4a41fc801f0155 0x9bc19b8be30e4a 0x43e0878996866f 0x26621fcc1e90ce9)) (q (w 0x15a643788eb06b6 0x2dc22b8c35b0445 0x160e38087c111ee 0x4ac01b80d50229) (w 0x2a8c45241158262 0x167e43988a310be 0x220c2ce89671109 0x17b60358c648b4f))))) (q (q (q (q (w 0x18ea2f7c2a51219 0x17d63ef86ad03fa 0x2482030c19900c1 0x37f2229c29b08a6) (w 0x133424745ff8c56 0x167444a88768c07 0x18ee2ff86239106 0x197e2ac855b0bc9)) (q (w 0x2252331c2171789 0xcda33ec8631316 0x1cb409e813b04b2 0x1b6c23c84030bd6) (w 0x4641428289164a 0x14f212cc52b0516 0x145219bc4430a3e 0x1dcc0938a29093e))) (q (q (w 0x148c3d244439752 0x1aa644287f71362 0x1d3445288d504b1 0x147c2dd425988b2) (w 0x183c42a87a50cb6 0xa24142825906b6 0x1b6c3858479066a 0x96622c87a3164a)) (q (w 0x229428985531499 0x2140408899103a 0x1e94361865a8aa7 0xd6c30786ad90aa) (w 0x96414482851186 0x1c2c2a98479066a 0x11643d18b250db6 0x263c38086ac84b3)))) (q (q (q (w 0x303a2a9c6af11ee 0x1ab658b818f165a 0x224c26d82970d1d 0x21e42d38a8d0a5a) (w 0x167442d8883102e 0xe7c3b346af910a 0x1abc43946c38afa 0xa0c2af46af90ee)) (q (w 0x1ab450d80510d8f 0x1f043578ba90b82 0x1ab6316887310b6 0xa8434a8b2d1b7d) (w 0x286c141862d162e 0x1a42150cba90b82 0xa0c150805117fe 0x1ab45d485c11436))) (q (q (w 0x1a8411f80648543 0x13fc19c809b066e 0x4f437886a30ea6 0x19fc38087070e12) (w 0x1fcc1ad8ae109be 0x1cc447582bb0892 0x19641c886f0fa2 0x26e5268a8d10e1)) (q (w 0x26c451406580ca 0x13fc03a406580ca 0xc2437c868d0d36 0x8fe14b82930706) (w 0x87610e81290d9d 0x8fc3d3894701fa 0xa4c26f813d0276 0x1f4439888eb0576)))))) (q (q (q (q (q (w 0x8fe468883910de 0x1b245f189d70715 0xc3c604848e89bf 0x6a33fc8710576) (w 0xc5c425401b8c56 0x18b431583eb1316 0x137a1f5c6ad06b6 0xf6c0d5823b073e)) (q (w 0x212c4ea855903ee 0xaec187837b128e 0x19fc1ad860f07d6 0x1ab41508065047e) (w 0x1e9a1f5c5930c5a 0x1a64187857102d2 0x19411f83eb0e4e 0x164c31686ad0542))) (q (q (w 0x217c23688a480cb 0x18b42c980651132 0xd9a032c2a10d5a 0x1c0c24a83db131e) (w 0x212c4ea837b047f 0x183c15d8aa309b2 0x218c39c807906b6 0x230444b87c71186)) (q (w 0x5bc3e843eb916e 0x96224ac8d11072 0x96608c85f10f12 0x96444c881d08d5) (w 0xa841f58065092a 0x18b42ec85930d5a 0x21d46a58c0e80cb 0x220a150c18f165a)))) (q (q (q (w 0xd9407143eb951a 0x169c22e879509b6 0x183c2ce881708b2 0x1b0a071c883110a) (w 0x27541bd84db03ee 0xfaa1b2c60f1096 0x216c43b82a101c6 0x38e032862d0bb2)) (q (w 0x1441f5cb171945 0x228c4378119031e 0x14342b38c2688d7 0x1441538b17185e) (w 0x11ac111885f0232 0x127c1a985150266 0x49c5148b2d0cd2 0xa9e5d485c115a2))) (q (q (w 0x20c22283b30851 0x73c3ae8129073e 0x145c23e83f30c16 0xca21d9c5930a2a) (w 0x14f424b8241088a 0xecc485865d0932 0x263c3a98339066e 0x4ec37887290f0e)) (q (w 0x1c0c3848133027a 0x164c57081070e02 0x11b2083c35b0576 0x21bc47588d10b26) (w 0x1b6c35f86168483 0x2c9422e8a5b05ea 0xaec1ad82410afe 0x20e4451886f11d6))))) (q (q (q (q (w 0x1ccc08e424191a2 0xe7c0d384cd0eba 0xcdc295851b0832 0x263c4818753124a) (w 0x1c0c38287090f0e 0x47630788650e02 0x7d45bd82470625 0x47442a8ae113be)) (q (w 0x204c438835b0c1e 0x123a08ec59310ca 0xe44380896f15ce 0x8020d3c30f0576) (w 0xd5c1aa8b7b03e2 0x20f418780990bb2 0x4a426f420191aa 0xce400e81f10476))) (q (q (w 0x25bc3788941140e 0x4ec10081810e02 0xc3c15d8593027a 0x872100c8d5107a) (w 0x1bcc0b98a1100fe 0x2f8437586e50d36 0x3e407e8b7b03e2 0x88c38d835706aa)) (q (w 0x20f446a81a70402 0xaec04c85d90b26 0x56c21241a7861e 0x6ac07e84db0ab2) (w 0xdec4ea813d0276 0x15c44a387a71096 0xc3c0d3835b0c1e 0x164c12c811d0576)))) (q (q (q (w 0x26407182a70482 0x4762ec862d00ca 0x280426d851f072d 0x212c4ea813d01fa) (w 0xd6c2b887a70f0e 0x247445287010576 0x20742cf885f0df6 0xa9c120811d1132)) (q (w 0x476316806501c6 0xdec4ea8139047d 0x183c2b88aa31096 0x230c431873906b6) (w 0xa9c08e88b71182 0x196316806501c6 0xbec26f80c11a79 0x18d419d82d10c12))) (q (q (w 0xa5414c85b51566 0x13543bd86ed0f12 0x1b8c546845d09b6 0x116459285f11572) (w 0x205c43c8a3b0c46 0x216c43b84471106 0x164c329862d0b3a 0x38e032888110e6)) (q (w 0x1c0421288551721 0x116455c84db0a82 0x111c07188850ce6 0x21cc441888110ee) (w 0x38e0328879102e 0xe0c6a4835508b9 0xa5414c869d0f12 0x1a1c59285f1051e))))))) (q (q (q (q (q (q (w 0x20e443788e70576 0x73c2dc411d91a2 0x1d6400982b70ebe 0x301c28a8c4b08fa) (w 0xe441a85930266 0x56c557848e82b7 0x56e101886d153a 0x1c7436088130d71)) (q (w 0x1fc04183b9070e 0xd540c6828b139a 0x18f431a845d09ae 0xa642da8ab30ab2) (w 0x1c043bd872d052a 0x1b8c26d84d50a82 0x174c36684590bd6 0x4740ad84470ce6))) (q (q (w 0x38c03285930c5a 0x1844407415b8ca6 0x89c0ef878f0182 0x1e2434686930a26) (w 0x113c040807d06ae 0x17c418b831b089a 0xf2c2e982ad158e 0x217c0e5848e8183)) (q (w 0x56c45088a30c5a 0x11d4475415b80ca 0x69e468886f11ce 0x23a4083835b06c9) (w 0x20d4466886d153a 0x21c2083c593034e 0x18e443288130cb2 0xd5428841cb861e)))) (q (q (q (w 0x117415d883d11aa 0xa640e583f113be 0x1dec3d186ed052a 0x26c26d84d50e02) (w 0x19cc2e98459164a 0x18b40d38107088e 0x56c07180650b26 0x18b4236885e820f)) (q (w 0x207445188a50182 0x56c08388a11132 0x41e07180650b26 0xd5c1aa82990a21) (w 0x28ec0c0868702b7 0x18b443187390576 0x116459287010dda 0x209445b88c1112e))) (q (q (w 0x1940718107117e 0x764029826e80cb 0x164289878c80a7 0x1e5436d856108f2) (w 0x2c9407f8289050a 0x65408c869108b2 0x133433984cd010a 0x1fc04182b880b3)) (q (w 0x1a1c20182950532 0x1c422083e881c7 0x145c36e8df2820f 0xab456280711016) (w 0x2c1ff8051051e 0x656441883911a2 0x15a2083c1070db9 0x58c09980d919ae))))) (q (q (q (q (w 0x21bc31589970a2e 0x1941ff862d1106 0x36606c81628397 0xffc100cba30095) (w 0x12c0838516847f 0x18ac4cb84cd02c6 0x72c03283ff047e 0x72e08087a6820f)) (q (w 0x18ac06c89971186 0x41c43b88630e72 0x652083c62d00ca 0xffc46088e70402) (w 0x51e0808146832b 0x2e8c02885d30dc1 0xffc0b1804b0882 0x28ec1008050847f))) (q (q (w 0x65411f88bf10c6 0x1941ff862d020e 0x15fc0f48dd280cb 0x41e4cb88a3092a) (w 0x6560c78b2d07d5 0x1dfc3f581fd1015 0x1440ca88eb077a 0x21bc08381010576)) (q (w 0x1172083c9971106 0x1ac428241959362 0x31943ee814701d2 0x3a6442819503fa) (w 0x3a42b282a10b05 0x21cc42d859d0202 0x18b43158107132e 0x34412940e980ca)))) (q (q (q (w 0x131c63685f70f56 0x55c535819f06fa 0x127c25384730a2a 0x28a459686690a86) (w 0x8c42e0850f166a 0x35740e5880c81a3 0xa5c2a941578fea 0x1efc0b987f30526)) (q (w 0x150c30784730e4e 0x88c40980e510e2 0x17644d881570272 0x55467085848397) (w 0x3440e581fd067e 0x18ac4cb810701d2 0x34631680650b26 0x220c08e8653034d))) (q (q (w 0x7a40aa40e99146 0x21b41ac871908ba 0x7a43dc41078fea 0x7a46328108823b) (w 0x72e15e8654834f 0x1e3c20186fd02a2 0x1a0c3e081a7032a 0x220442d859d0202)) (q (w 0x41a0cac81710e6 0xc3c2c24201867e 0x265c0ca82010202 0x18b406880e90c56) (w 0xfb2068c0650b26 0x180419f859d0202 0x10fc02880710c5a 0x4cc2308ba314ae)))))) (q (q (q (q (q (w 0x145c0a78463078e 0x18ac4cb81630096 0x19406883ff0016 0x1ce408088b280cb) (w 0x1aec316818b01a3 0x3a60c482e305ba 0xdc057414f80ca 0x5e454984aa806f)) (q (w 0x8060f487dc815f 0x88e0c5831905b1 0x40411181830401 0x18b417186bb0316) (w 0x8fe0328185029e 0x8fc22a81551165 0x18b40c581010446 0xb8c38781850d76))) (q (q (w 0x21c2032c14f00ca 0x4e44cc85690f4a 0x2c9422e869d1aba 0x8fe6fe85a6829f) (w 0x21bc40582bb0b8d 0x60442042419106 0x1c044d886a9029e 0x2c9434e824108b2)) (q (w 0x35742118ba4829f 0x42425886fb0b3a 0x18ac4cb86e3099a 0x53c5d48a9108fa) (w 0x116438080c90482 0x1a742f5873d0d36 0x326032862d164a 0x84c5bd80990035)))) (q (q (q (w 0x1ebc52d81f50612 0xaec343835b13be 0x220c43788c111d6 0x167c2ec88d11072) (w 0x19422c87010ae6 0x235414f401b8c5a 0x2dea04cc871107a 0xd7c43288130636)) (q (w 0x183c55189df10aa 0x65c08a414f8132 0x36fc141890d08ee 0x1174330830702aa) (w 0x127c127866706a6 0x21341d184a1093a 0x4565d48cb31522 0x1643718449029d))) (q (q (w 0x1a5c22c87a30e02 0x8fc2b1809b0f06 0x4542cf85730036 0x1c04064862b132e) (w 0x1942ec862d08b2 0x38c08089fa8037 0x228c441886f11ce 0x2e4202cc8d11072)) (q (w 0x247a064c5bd06c6 0x4641c541158bfe 0x7c434686c50a26 0x2f841ab835501fa) (w 0x80c54681810b0a 0x20d4466886d153a 0x1a5c22c87011142 0x156c559414f8f06))))) (q (q (q (q (w 0x180c33942038ab2 0xaec0ad423f829e 0x217c35e852d0722 0x8fc44c881d0df6) (w 0x1e0c34b84590e02 0x56c0c0423f829e 0x28ec54682bb02b7 0x209445b88630e72)) (q (w 0x16408a814f047e 0x11643c187010d2e 0x6e074801b0c5a 0x14ac0ef84d50a75) (w 0x84c19c4059866e 0x6418582b906ae 0x1e4c5c98ae7027a 0x1a7431589970802))) (q (q (w 0x2c9415d869b0d2e 0x18b443785eb0f06 0x234441c888311c6 0x184c292411580ca) (w 0x6043ad85e30486 0x216c2ce83dd151a 0x53e40b88770bfe 0x1d8c12783cf0a6d)) (q (w 0x1ae43fa8dbf0c1a 0xd5c1ac86210cce 0x204c2b085d906a6 0x2c320efc3170636) (w 0x17e42fd85cd046e 0x17bc0ef86610506 0x42422c87950016 0xfcc33d859a8427)))) (q (q (q (w 0x20540ef8bb90cc2 0x8e43df8d271aca 0xc5c109805119c6 0x2c9400586530212) (w 0x15843a687f9081e 0x1b8c22084590f2a 0x13340a3886b1026 0x77e3c1862b132e)) (q (w 0x84e20c83d90c7d 0x51c0ef88710c1e 0x176437187f9099a 0x11643ca874d0f06) (w 0x218a0efc62b132e 0x18ac4cb81df01a2 0x1c2c51f862d029e 0x176408a8b250be2))) (q (q (w 0x12c2068c01b00ca 0x10f40c683af08fe 0x28b4220844f0ac2 0x1d3437187f9099a) (w 0x17ac39e84590f2a 0x53e31d8880822b 0x11f426583b7096d 0xadc28a86f50e42)) (q (w 0x1e4c5c980190266 0x230443781010802 0x17ac39e869b1072 0x4520c6c7830d2e) (w 0x12343458ae1158a 0x13342b08701024a 0x77e37184590f2a 0x1c404782ad00a1))))))))) (q (q (q (q (q (q (q (q (w 0x114c18b87bf03be 0x51c409886d0cfa 0x1e543c184cd0ac2 0x1ce419141df88b2) (w 0x53c0c681df10c6 0x265c3c186970c5a 0x6c21080d10c56 0x3d426b401b81d2)) (q (w 0x1164380813906b2 0x3a607e817481a3 0x3d63c781330de9 0x53e0d48ddb1069) (w 0x1c463c850700a1 0x77e04282ac831b 0xcd423c851310ad 0x272c2a4423782e6))) (q (q (w 0x167211fc23109d6 0x11cc22e8861082a 0x1274333854306a6 0x2a444268997093e) (w 0x18b40328ba90c56 0x34439342538036 0x5546ae8ba503d2 0x17ac22e869b0b3a)) (q (w 0x26c412cc62d0036 0x72c439425384a6 0x1bf4201878f102e 0x19d40a8c1511166) (w 0xcfc0fe81cb82aa 0x94e316801b04a6 0x13142a18ad9097d 0x112c08489970f82)))) (q (q (q (w 0x1dec439859d032a 0x2c9434e824108b2 0x19a42d587370c5a 0x194129825906a6) (w 0xfe43dc41958036 0x112c3f7880101c6 0x65457b8359020e 0xd4c39b86690b56)) (q (w 0x94c22c877b04b2 0x72a083c01b0c5a 0x8fc083833f0332 0x41e032862d0036) (w 0x6560c08aeb10e1 0x265a0e5c9b10482 0x544080867500c2 0x72c19f80a5061e))) (q (q (w 0x1a7408386810ae6 0x94c22c8b250e02 0x186316801b00ca 0x204c16780bf023d) (w 0x3442e3896b10ca 0x19846ae81f50272 0x17ac34d89b108ba 0x220a05fcb250d3a)) (q (w 0x24dc60441078212 0x19d408382bb0f32 0x13141d5899702aa 0x2ea4527807b016e) (w 0x18b400d806108c2 0x22040d381b680f7 0x18b400d88830b3a 0x2de03d862b132e))))) (q (q (q (q (w 0xd6438084630e2d 0x1fd443684590a86 0x3572083c33f01d6 0x3442c2815500d6) (w 0x265c05b81070202 0x18b4030807b0c56 0x23c092407b8036 0x1f743528014816f)) (q (w 0x4040fe879d0d62 0x26c41b58643028e 0x18ac425860f132e 0x205c441859d110a) (w 0x1ec52780eb098a 0x56316801b00c2 0x19d417d89730719 0x4e455a410782aa))) (q (q (w 0x265c21b8157075e 0x41c1d584f107f6 0xaec26284611362 0x1ec52780eb002a) (w 0x41e316801b00c2 0x25bc475816b0fd9 0x55433a82fb0f4e 0x5415d810703fa)) (q (w 0x118452784c501d6 0x18b403d80610036 0xcfc05f886a802b 0x19403d801b10b6) (w 0x2bac44240eb8c5a 0x344441887f1102 0x169a083c0451362 0x18ac4cb801b0bda)))) (q (q (q (w 0x54075810700c2 0x186032807b0c5a 0x29654e830f0149 0x3ac08080610b0a) (w 0x18b400a862b132e 0x80200ac06500f6 0x62c05282231166 0x6140c18179047e)) (q (w 0x62c17186bb0202 0x6c00a80af0c5a 0x289c13a401580ca 0x224200dc17900d6) (w 0x57a030c11915ee 0x1f046fe80790892 0x40c29c82870c5e 0x21cc441887710b6))) (q (q (w 0x2961ac86a680f7 0xd4c28a81330d69 0x2cd45148669093e 0x168c10683f300f6) (w 0x284c2e08af31442 0x270c08c407b802a 0x301403040eb802a 0x2812030c0eb113e)) (q (w 0x23740818539000a 0x1a6c4e1817300e2 0x14445d80150bd6 0x5403d887d00c2) (w 0x238c3b7885680c3 0x7c081822711a2 0xfcc20380ab000a 0x4f409d86910a2e)))))) (q (q (q (q (q (w 0x15fc08c80850266 0x1e2c4f985eb0e5a 0x2a4423e889d0f06 0x41e1a985b281d7) (w 0x127c12786670982 0x32cc317884d0746 0x3ac45d41259522 0x21f4030812500a2)) (q (w 0x21a400a8ba900f6 0x7fc2b24061802a 0x1b0203dc0611106 0x83403d8a290c1a) (w 0x18400a8a131442 0x70c2de863680f7 0x3ae1b181bb0d26 0x199c1a9818111b9))) (q (q (w 0x2a4423e86090c1a 0x1e0c3c584590e02 0x1ec5d4887d0576 0x253a030c01500c2) (w 0x18400a8a1307fe 0x4961dd864880f7 0x23720a8c01510f9 0xec3bc4157802a)) (q (w 0x131c127819701ce 0x173425887e708fa 0x29941d784cd1612 0x26e421e845b132e) (w 0x1f342328679011a 0x1c0f0805102de 0x21ac46488310206 0xee2f5873d08b2)))) (q (q (q (w 0xeda046c62f10d1 0x11f429384b1073a 0xadc28a87430e42 0x39e09981390a26) (w 0x2d2434683df0b35 0x3ec073811f06ae 0x3d418b831b01fe 0x1fe420785610212)) (q (w 0x2344cb86e3099a 0x10842ec8653035e 0x1cf422c87950e9a 0x205201dc03b0bd6) (w 0x11045658bb90206 0xfcc09289970dc6 0xee0058ba90076 0x165c2cd821b17d9))) (q (q (w 0x265c2d5812507e6 0x7c4334832501f2 0x4242c28ae7003a 0x25041a9835506ae) (w 0xaec5468181061e 0x1c0434b8a3f0076 0x5422c87830be2 0x1ec0a881571752)) (q (w 0xee00a88bb00c2 0x236a030c40b132d 0x18444e407b802a 0x2074060408d8c5e) (w 0x3062e984471132 0xa6407e83551a51 0x38c0c08941052a 0x20b443482bb151a))))) (q (q (q (q (w 0x1164380889d118a 0x30404687830d2e 0x54401d88dd00f6 0x1104371408d802a) (w 0x40c3178d37132e 0x39e0998a188183 0x58a07dc8690e5e 0x30407d41258882)) (q (w 0x2341ff85a9041a 0x5446e8a1302a2 0x198a07dc0151176 0xd5c46c88c5105a) (w 0x2b1c14783cb06aa 0x784028815111b6 0x2c9436d82f101c2 0x28ec0ad415f802a))) (q (q (w 0x21a415d8a8d061e 0x1c0446d88c5105a 0x56e3c1869708b2 0x2340af887d11ba) (w 0x22ec00a803b01f6 0x81c32d403b802a 0xc6c2738692811b 0x277c42a865b056e)) (q (w 0x237c307805906b6 0x40c00988c5105a 0x1d343d18b250d3a 0x81a02cc4590e02) (w 0x197432d831b0a3e 0xd6c4ef8a4d10aa 0x16440e88a5123a 0x1c042ec859311ba)))) (q (q (q (w 0x215a02cc4590f46 0xc2452d857f0d7e 0x277c52682bb08da 0x234441c88eb10de) (w 0x81a07dc4590e02 0x215432d88130636 0x2a8c19b835b13be 0x3ec04d88df0c1e)) (q (w 0x17640a880590b3e 0x11643d1874d0e02 0x16600a85930076 0x197432d831b0f89) (w 0xd6c4ef8a4d10aa 0x209446088c30c1e 0x1e8c02c80fb90ee 0x164c01d84590e02))) (q (q (w 0x34d402540598bb2 0xffc12f846d10de 0x23ac5268283085a 0x57e2c988d11106) (w 0x3f40b1c5130d19 0x284452f829306aa 0x21c404c818107c6 0x23d204cc8d5107a)) (q (w 0x16ac10680990c1e 0x97c2d185a90136 0x21f421683ff0182 0x1c042c98a1302be) (w 0x1e0c34b84590f46 0x3ec00a8b250d3a 0xec22c87010f46 0x16602c85d90b26))))))) (q (q (q (q (q (q (w 0x2c0a1856f1031 0x265c03087108133 0x1e8c32d862f0bbe 0x106c03d8459149a) (w 0x183c1ad8a130206 0x5443e88df11ba 0x23740ad803b00b2 0x22ec02c801510fa)) (q (w 0xec46f4059802a 0xc6c0464061802a 0x11743d1851f062e 0xd6c22c8a4d0d0a) (w 0x2f5c478407b9062 0x6b405d408d8a72 0x22443d7813d0276 0x91c03d808d00a2))) (q (q (w 0xc6c32d85ab0ab6 0x11743d18283062e 0x40c0098459149a 0x21a2009c35b0bb2) (w 0xd6c22e807b861e 0x1840ab860f0026 0x4e00a805910fa 0x18647088310565)) (q (w 0x196c0308aeb11b5 0x7d446e860f10aa 0x237c1ad8a4d13be 0x4c22c87010f46) (w 0x16401d801510fa 0x282009c0151176 0x185419885990b7e 0xd5c34987770f22)))) (q (q (q (w 0xee3c1878b06aa 0x1f0424380791675 0x11cc11a881910e6 0x14cc014844108c2) (w 0x1164380856510b6 0x1665098a21045a 0x18640281fd0fc9 0x1ad414181330885)) (q (w 0xd4c510820d0cc2 0x284c5798059122a 0x5ca02cc013002a 0x3bc1cd812900e6) (w 0x1a345bd807501e2 0x19d450340738376 0x5402c88de80eb 0xeac204405982ae))) (q (q (w 0x2bb40998ba91656 0x176c1d58a4e811b 0x13e4548409b88c2 0x26c3fd40c19752) (w 0x7f40f487b9011a 0xc7400a8060811b 0x32c204dc3590026 0x11442e585350746)) (q (w 0xcfc26088f101df 0x1e0c34b8075100a 0x2345fd86950506 0x1f2a03ac5eb0d36) (w 0x1441468805042a 0xd6404d869500ea 0x1640ab801306a6 0x2e9203ac151002a))))) (q (q (q (q (w 0x1a6c03080a505aa 0x292046c2830bd6 0x23402888050f36 0xc7433085eb0d36) (w 0xde4077408d88ba 0x545fd84c111e2 0x26e009833f0506 0x26c028828d1671)) (q (w 0x60418e808d042a 0x54403a845d0cc2 0x4c00a84590e02 0x5446f805902ae) (w 0x1d627984a480b3 0x43a046ce0f100a 0x1f942db87cb09a6 0x26e1ac88db100a))) (q (q (w 0x3be39b85b70239 0x3bc0cc8c430211 0x2361ac808d0136 0x26e404829b0239) (w 0x13c00b82bf0439 0x171c0d582630476 0x1a6c052896b174a 0x13e592869d0bd6)) (q (w 0x383c02780750135 0x164c046845d0cc2 0x4c00a805902ae 0x66411f407582a2) (w 0xc743f289b3011b 0x1a60cd806881e3 0x29643e7829700e5 0x20d446687e900d2)))) (q (q (q (w 0x16dc03487ca81f7 0x116438089b301f6 0xd541a985eb0d36 0x1a6078869506ae) (w 0x3c4034808d01dd 0x231408f406986b2 0x171c02781ab057e 0x1a7404d8139014a)) (q (w 0x117418d8317164a 0xc743f2808d0cc2 0x54403a806908ba 0x5402c81570026) (w 0x1ca02cc01511be 0x8543e8816f0526 0x202c0fe87eb062a 0x29344ef81f5009e))) (q (q (w 0x176446888391106 0x17ac34d84590e02 0x13c18e806080d3 0x1a40a88a4d13be) (w 0x16400a84590e02 0x16ea034c5930026 0x15dc0e340739062 0x18203ac5fd0a86)) (q (w 0x5405f818d174a 0x265a046c5eb0d36 0x7f4046409b89e2 0x91c3f2807300ea) (w 0xc7432d85ab0826 0x1e8c14181f5062e 0x293422e87a50f2a 0x183c2ec865308b2)))))) (q (q (q (q (q (w 0x1a40ab887d06b6 0x1a602c80150026 0x6ec31f81050289 0x156c46d882d0bba) (w 0x13c022833f048e 0xc3c0fa87950ca6 0x1e94209845d062e 0xd6c22c87a30cb6)) (q (w 0x13e52688dd0c1e 0x196c02785ad11b5 0xd6c30784590f46 0x1a400988dd10fa) (w 0x22ea009c059002a 0x4042c2404f80c2 0x1860f487ca80b3 0x3da034c8bb0fca))) (q (q (w 0x12f402840738f26 0x23609286fe80eb 0x10ea045c08b00a1 0x2962308bf309da) (w 0x137411388590495 0x1164380885500fa 0x3be0738792817f 0x1f02078c4551a11)) (q (w 0xdc1cc40f78402 0x60c0c28068806f 0x5400980fb8312 0x1c3c078817c8027) (w 0x1b6c23c823c81e3 0xc2c14c8390820b 0x20e04180e8821f 0x4a074c6250025)))) (q (q (q (w 0x7cc053411d8c52 0x1e4c2008ae70276 0x17ac34d82bb0202 0x20b443487830d2e) (w 0x189c4cb887d113a 0x29e009811d01d2 0x4a08fca5b11bd 0xa3c46d41258c4e)) (q (w 0x6a40eb41398abe 0x133407a414583e6 0x4ec0a282fe82a3 0xf720a2c2bb140e) (w 0x55e1e18403122e 0x182c30384930905 0x5ae20683f682bf 0x153a0bec4db0855))) (q (q (w 0x57a047c465011e 0x154089415f85ee 0x26a03fc07f02e6 0x344204dc6750202) (w 0x6443fd41138bbe 0x6363ea87b91856 0x6346ec85230f75 0x118453441918ffa)) (q (w 0x66e0ed80508333 0x1420d3c22b00a1 0x24c02841b783c6 0x70e0f380508127) (w 0x14204ac25f0129 0x9fc02841c784f2 0x75e15280508397 0x1420edc28100a1))))) (q (q (q (q (w 0x9dc02841e18452 0x79e139805083c7 0x1420f9c2a300a1 0x28e402841fd84e2) (w 0x8065c7805083ff 0x142103cbb300a1 0x2f74028421597be 0x87659780508437)) (q (w 0x142111c92b00a1 0x31ec028422788de 0x8ae66c80508453 0x10b2116ccd300a1) (w 0x2d84028423584be 0x90642380508477 0x278a123c25f1419 0x20ec028424b84be))) (q (q (w 0x16e02d8050849f 0x142023c25f008d 0x914028400d801a 0x94e12f8a4a848b) (w 0x14212cc8b500a1 0xb840284263984e 0x27e04f805084e3 0x142033c06700a1)) (q (w 0x1d04028427385ae 0x9e64bd805084ef 0x14213fc4e900a1 0x23fc02842819346) (w 0x4fe09f8050851b 0x14212fc25f1065 0x35ac02842938822 0xa6625a8050852f)))) (q (q (q (w 0x14214fc5cf00a1 0x21c02842a18af2 0x32e0658050810f 0x142151c56f00a1) (w 0x305c02842a58a72 0x2b60568050854f 0x142159c5e100a1 0xccc0284225844a)) (q (w 0xa1e1438050856f 0x142014c02900a1 0x2dc028408f811e 0x14604c8050816f) (w 0x8d204cc2e30d75 0xb8c31842b99426 0x2c9449480ee857f 0xaa168c2f10056))) (q (q (w 0x189c16842d581de 0x2c4168c0a70026 0xd5c4168d4885af 0xf2c169887d0576) (w 0x11643808ac7021e 0x181a16cc7830f16 0x3522170c55d0aae 0xd5c5f0835503a6)) (q (w 0x61c43e882d0576 0xce41078d48830f 0x61c1c2830b0612 0x61e41688c50576) (w 0x1e4c00c81a902c5 0x19841ab8b930802 0x24a402c83090706 0xb84592869d0dda)))))))) (q (q (q (q (q (q (w 0xc2c3c1878b0576 0x494015887d00b2 0x1daa02cc59305e2 0x140c1bf8275160e) (w 0x4c02c812597de 0x5bc07b405985ae 0x3de40b88790642 0xb620b1c6270055)) (q (w 0xb8432986330b26 0x236c00987830f16 0x16416b80f70576 0x21f40c388da81ef) (w 0x194c319859301ee 0x1a7437684590e02 0x1643c1878b164a 0x106c02540598026))) (q (q (w 0x28cc16c404b87fe 0x1e0c3c582e10c66 0x97454340f78576 0x83409985a5018e) (w 0x17c1ad8a5b0fc6 0x284c02c82dd0576 0x284c02540c785a2 0x6743e0418780b2)) (q (w 0x229c33087dd0536 0x1e4a107c69f1362 0x83c313802b0146 0x1e5c34d818710e6) (w 0x16417888851102 0x1f4a051c013018e 0x203404d829b0862 0x229406880e30d0e)))) (q (q (q (w 0xb84236883d11d2 0xaec0c387830f16 0x31c02c85930146 0x26e1bf854680b3) (w 0x31c171817915c6 0x16602c80a38026 0xae407b81391141 0x4c02c887d05e2)) (q (w 0x257a02cc0a30b26 0xb5400581430546 0x24a417880d1101a 0x350c04d40a3964a) (w 0x26c42568d108137 0x3bc01580510546 0xffc44285a30b56 0x1e8c02c82f101b2))) (q (q (w 0x21dc592892908b2 0x12a405140519426 0x142051c4210e26 0x28a028ca13046a) (w 0x164509859308da 0x1e0c3c582bb05c2 0x284c02882350026 0x23e179808e80a3)) (q (w 0x16402882b91276 0x664009405185e2 0x146053805900a2 0xb5c02881790711) (w 0x194028c01300b2 0x7c40d4851080b3 0x1a545f0835706aa 0xb8459286ed08ba))))) (q (q (q (q (w 0x19615d87830f16 0x162051c28f0bc9 0x29a028c0510c4a 0x6c157405985ba) (w 0x14408082b68037 0x2c43e82bb018f 0xbc400986270056 0x145c03181da81a3)) (q (w 0x31c038813303a2 0x40420187930802 0xac06880590576 0x1bb449482f10c4e) (w 0x51202cc013164a 0x24a40808793027a 0x162031cb250dda 0x189c1ae40598162))) (q (q (w 0x100400c8062818f 0x189c01580639726 0x2c94376892905e2 0x162068c87d0026) (w 0x238202cc0d101e2 0x1e2c15d82e105b2 0x28ec3c1805910fa 0x346028805911c2)) (q (w 0xa3c1e58a47121d 0xd541ab88db02b6 0x85c3d7814f06a6 0xbc443e82bb01a2) (w 0x2c9436d84590ef6 0x2362068c65300b2 0x16840e440e380a2 0x26443e80e3042e)))) (q (q (q (w 0x34602c82f101a2 0x236415d8217023d 0x16406880e390fa 0x5600a80d180a2) (w 0xed2068c62501a1 0x34400a40ef9702 0x3460d5814e802b 0x3c62d68369121d)) (q (w 0x223a07bc9650769 0x122a08fc8e1051e 0x14540ae84a101be 0x50e26681088273) (w 0x516009862510f9 0xac05384f70041 0x24a417887e500c6 0x1941868b250dda))) (q (q (w 0x189400a8013028a 0x99411b40638026 0x117434a81d506aa 0x1b6c22c870117c2) (w 0xb8459286ed1252 0x18c3c1878b0576 0x2fb401d4065828a 0x2a0c1ab81d5105a)) (q (w 0x22343d7813b027a 0x1b6c31988d9042e 0x17c451f8b250dda 0x1e0c3c582bb05c2) (w 0x14403283090616 0x540a286530bb2 0x4c31280630026 0x5411880b10077)))))) (q (q (q (q (w 0x38c074803b02f2 0xeb200ac05900a2 0x14fa01dc4271286 0x189400a405195fa) (w 0x3a408e88690026 0x561d38a348027 0x1661e5829d1bb5 0xb9a031c2d301e1)) (q (w 0xd4c36840658016 0x38e0818826814f 0x225c3fd86771149 0x3c6197801281d3) (w 0x7dc31e884309c5 0x148428e85e707aa 0x19cc60581170406 0x35742238ab311de))) (q (q (w 0x2a7437d81550e72 0x1d343bd872b07ca 0x4c22c86710e02 0x2a5c1f983ff0f0a) (w 0x96414985a90b56 0x47600981a71426 0x52414187850cc1 0xd2c1a8835304f2)) (q (w 0x22a209dc013034e 0x1dec21c85e703e6 0xa0c2c084590276 0x16ac0e383ff0026) (w 0x89414985a904c6 0x4740d38a1304b2 0x284c048411d8026 0x2612048c01307fe)))) (q (w 0x5c209dc0130dde 0xe3c38088f70b42 0xd4c13c81330506 0xac09d834b06a2) (w 0xa4c54b87850c4e 0x4c08e81a71426 0x8ec11d0c52 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1787947744971800582),(4,98967590600839),(5,1695883),(6,810742502202130478),(7,98967590600851),(8,657604719695413264),(9,186),(10,1139547611030438101),(13,15101190177),(16,1139547611097399503),(17,14161666199),(20,1058469619772219438),(21,14362787926),(25,963884132261617799),(26,247604632505755320172889169930),(27,37222704557682281503701266400101351457),(28,16107331696),(29,623997044324487281514292871375),(31,4464503911994332807182),(33,1121512319182250137),(34,1135043461646614556),(35,128654404575279),(36,16107044897),(37,1135039063265132751),(38,69521499696976107013406742),(39,1085493960476164120),(40,309518863618560933369928286242),(41,6126015625368137010532962571214854),(43,139100234809512),(44,747771098652333547634081218592),(45,569514684466392648589430013998),(47,138553498501153),(48,126458937942032),(49,7464236255425580095599545913049122),(50,131955287965808),(51,76171219020335034714685486),(52,126450279841808),(53,123708950945945),(57,47524931481171374669591497641027698714),(58,1085497266796634158),(61,126456051998777),(63,100955857984391787460165643),(65,1288072927828508679),(67,1116995521522630702),(68,5111781306087448420074736876699680),(69,79724190687278),(70,106394143028113660692848672),(71,1085481321864765486),(72,129208052998190),(73,113809051148334),(74,648596970684858415),(76,704545),(77,9187514500331073036448),(78,264949393471234821048244518918),(79,72846304045474638944608302),(80,58830449360938),(81,1657386792527921199),(82,623996742093032377857737351310),(83,6973085458485666381838),(84,1008920128266493985),(85,1504245711217672239),(86,8892366574258851520558),(87,16175079457),(88,15436873761),(89,554660008236426879083647959175),(90,3793263735438554786575352534868118),(91,1040448076047851566),(93,247603725516224686323537100806),(95,2535600812170845502468570789044230),(96,76473708761182023395762382),(99,136901411921943),(100,2292159902540378378306198247325725),(101,9150517408498549981230),(102,6936818044911406522522),(104,166042362306595),(105,103366643605651),(107,1013428677844295887),(108,139104396075215),(112,9150666050926625734753),(113,69521499593425204844478585),(114,14564114486),(115,15772278811),(116,76170591704893950937120800),(117,3925067284006751415210772587647460635234795549),(119,76473745650166570449232072),(120,59),(122,48384350355478),(123,76473745650166569979412634),(125,1884193),(129,1035928528602734689),(130,15975330754186642194446),(131,12685025312),(132,1139477232084254752),(133,824242854582894678),(134,940906972121243738287561424925),(135,1441214006856851488),(136,931007081019835672894481694776),(137,114852565058365539849044017),(138,337594504640371099876334415488870210863132),(140,43433863675930),(141,15772278918),(142,1080993118622056494),(143,792356587398950580700332810272),(144,9298276029016866521177),(145,12683968544),(146,16711950369),(147,14228750536),(148,1823976541990764550),(156,7896053228249101320345),(157,16980033715),(159,8892371099300633321518),(161,9334597490184097824800),(163,1896081969482752055),(168,544988887064510486),(169,37782621648639761320222746),(170,136351656902713),(171,571990866776062484439521034262),(175,916177786918888017844827774994),(176,15052993577442018517068),(177,16711598166),(178,15100805274),(179,47832447057946),(181,1486247805651083274),(182,1139547060267384985),(183,450385803542265873),(185,157232310468622),(186,157232310435854),(187,1745010702),(189,157240564908046),(190,544997683828957216),(192,1441218405239021600),(197,12214255649),(198,614085966932208239066502406172),(199,139104395567159),(200,58491143595842385560922584426161643552),(201,623996742093032377855052742828),(202,792357794184438938088222720032),(204,1121528813803282639),(205,100616656707630),(211,129205167022126),(215,199018785882147),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,100616522227758),(220,13578425000094364835885),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(225,127004801294382),(227,96768433111086),(229,96768164479022),(230,1657386792527863825),(231,23757406307),(235,132503030800430),(236,1324087979945549830),(237,93469629595694),(238,116010692018355),(239,4169414564054959407136),(240,102815813951534),(241,94019452526638),(242,972895731106496535),(243,97318255845422),(244,15100747921),(245,1504317179809054734),(246,1035927981128999046),(252,123709286916303),(253,1058448727105191982),(254,97318256042030),(255,93469830922286),(256,8892380109248801128494),(259,8486322022506594091054),(261,12987016787981905428497),(265,4192877687674215226488315758571491884624650294),(266,657603620183785518),(269,842273196212314158),(270,792727003308638254),(271,10994736881380184383498),(272,102815948431406),(273,1058448727910498350),(274,8670987630975894478894),(275,96767157788718),(276,128104447197230),(277,846779545893888046),(278,842269898751303726),(279,16980025523),(281,563003285104230429),(284,15975330753636013965329),(285,1085468126920122414),(286,130869909538296972991266830),(287,139103926231200),(288,6936818045460759494702),(290,1058448728715903022),(291,467997858884264295008499187759),(293,8633918497493259206703),(294,100067639189658),(295,1040428280677720110),(297,76473192009125537338515503),(298,13356005721448724906026),(299,1139534413333717165),(303,579418808837617502599097942063),(312,9335137998015013806126),(313,1085460428459401262),(315,1040445324785672238),(317,62126433763345),(318,247723820377620494),(319,72844680538322124657705006),(320,968387733096554542),(323,1085458779393286190),(325,436892599731879950),(326,932341891231440942),(328,1360149213027319825),(329,9298240006267967332398),(331,932341891030114350),(332,1058448726903808046),(335,72846525437937515333238830),(336,8671010148971480932398),(338,824250549150687278),(339,842267148361449518),(342,4169414546461900931086),(343,1277985),(345,15975627996160028049430),(351,136354878373921),(352,11289668611578937106450),(353,702641815480746017),(356,100067639189650),(357,614064203979824693178206986256),(365,102816753819818),(369,1761313),(370,7969808679346279465096),(373,1841990941238583302),(375,48384350666774),(377,132503030603822),(384,842273747042099354),(392,1053957225595887754),(399,614054529363309102598229131288),(403,75263602079690012673384598),(405,1116996623853338792),(414,343),(415,123707273224246),(417,132503030833198),(420,4543715363933071692003986176606342),(432,12415631392),(435,7707625170971151930717703263191068),(438,2515266397298923014271456770277404),(447,136904298930380),(454,175925887434784),(455,175925887369248),(456,175925618933792),(457,1288055334098911249),(458,842268248410013742),(466,1657439569421631536),(468,86446866914381592246206496),(472,9187564032779678744752),(484,11806758473766678151200),(485,62126165450784),(486,4026990640),(488,62476170260689030162708907580713197602),(491,1053921485226065969),(494,53332220182560),(496,1049465171377447046),(503,102816485187731),(510,136903761952921),(513,2147663886),(514,1117019157935366231),(516,132506252411092),(526,411077715827796721407849408258558233034758),(527,289708195437664667596891717671),(531,132505379938511),(535,76473745627647470988599449),(538,62871780058454819286024214),(540,842273747646120104),(545,9335169526511544172698),(555,98967590625448),(556,413),(558,4026990624),(559,116562259992721),(563,76170222544830296958304288),(564,1139523969047036075),(568,1085494517279621265),(572,166029410197518),(573,1013429227600077003),(584,1121498023584948377),(589,132505379938449),(593,842273747042107549),(597,16174415905),(599,98967926169768),(600,1540279456911474758),(601,1540279456911474710),(604,8892344070006086434985),(615,7895909108658951888924),(622,1823983689890152463),(624,4612194978516896579613),(626,93698650796019503876988961),(637,123707608793245),(638,136904298438801),(639,1751930493898776586),(640,123709555376335),(644,132506251952281),(646,819754099772031030),(652,111063292403859),(660,7140032177226189398194071995605024),(661,12987052816778052313120),(663,9150666052578712027296),(664,1058472919917772935),(674,85767141728284),(677,16980058293),(678,767597786022712930382746411058),(680,1917155),(682,136355885244595),(687,819698566112337952),(702,1621357445551554600),(703,43433863675926),(704,16107626608),(710,1080992019110232232),(711,623996742093032377854448730280),(712,1117024664621220008),(720,126456051720215),(729,11878760480),(734,15052993577442286829597),(737,132506923409578),(738,1085496717980688557),(740,1288158699936997408),(744,8855504637148823773366),(745,4464621025927287398432),(746,1135037413930401964),(747,9298244509318174744777),(756,17530678889124769464139782),(757,428),(760,416),(762,132504976212001),(768,252227969559511054),(780,15033630753),(783,139104932561077),(800,1693419988130267192),(802,927821796849270799),(803,126457662005263),(807,7785300018),(815,202317723639856),(816,4026925088),(818,8389001245),(821,9335169523761154588851),(823,10470162465),(824,424),(825,508960090113040416),(826,10200997911),(828,1085485721588998279),(829,37480722140563735369343010),(836,8486466158039661658246),(839,309515236545922659105659748386),(841,15089887040847405711394),(842,3758489632),(843,3449143),(845,3514655),(853,9150666024530091565088),(857,1085497266461343889),(859,139102583742621),(862,74962256181103973447884832),(866,3186983),(867,819752444262473760),(869,3186987),(872,2213825487468602064910),(874,15503638614),(875,3481903),(876,24181431311148993462222862),(877,3547439),(879,3186995),(880,9150666024533581226016),(881,544988887064903712),(883,128657893703713),(884,129207784562827),(886,3547447),(891,9335169510566679634091),(893,1117005969499996217),(894,30790016974870),(901,3547457),(902,3187043),(903,15100772385),(911,3318087),(917,3481935),(918,3514703),(920,1117005966950203407),(922,3318099),(924,1117015865104793657),(926,3514711),(930,14020088512500718198876),(931,76471457997162163891142791),(933,1396146123604934675),(937,3514721),(938,126453636219014),(946,1116972981198831736),(949,10470228001),(952,3481963),(958,1135037413930401981),(961,420),(962,15033663521),(965,3449203),(967,2147696662),(969,1288077325875019802),(986,1441182120080048145),(989,871584748658467005220858331168),(990,9298244509318174605513),(1003,5608467799828595679289),(1004,11807033199947459985440),(1005,47832447057934),(1008,1139543212648169641),(1020,12987052816778924843040),(1034,819735405792378934),(1039,9298244509318174343337),(1040,136905037275306),(1041,13577366650333239574575),(1058,1053955576193826954),(1062,1053959974777635020),(1063,1116992771535577142),(1066,1441220608355901472),(1067,14315123789751940145186),(1068,14905419600110645796898),(1072,7600878292671192629274),(1091,12550594707),(1095,96723216208173269390852128),(1110,1116992773346951200),(1145,113813011112078),(1148,2629919),(1150,68722698223645),(1156,136354475212833),(1162,139104396075196),(1164,188022327394323),(1172,3547423),(1175,1441214006924009504),(1181,15033565217),(1184,1396182408629731366),(1185,1035945575999725773),(1188,127005807804470),(1191,1139543212648317130),(1192,1139513522008596634),(1196,102816485294234),(1202,13893214362),(1203,68727597629496),(1219,1139535512979595432),(1221,9150593984536427307062),(1236,14430150810),(1243,1135035759427665981),(1247,130304208887976),(1251,132505715417264),(1255,1040445877024571527),(1256,139100771729565),(1257,596758434119240261596547211430),(1262,102816753819802),(1267,1441214007192444960),(1270,14094393491),(1271,14429937811),(1273,24830951459),(1276,2039894),(1277,983126),(1278,1117021357562339383),(1280,1666400589724663858),(1284,136349642858551),(1289,1884387),(1292,15772278938),(1296,1139543212648317098),(1298,11806479219253095694365),(1301,2040035),(1309,544997681010171936),(1311,3416427),(1312,134704537428114),(1313,1085481323139809415),(1319,132506252411087),(1320,129206710821018),(1321,139104932765884),(1322,1630387734752092202),(1335,1720347),(1337,1121499673859096746),(1339,1914056233065988110),(1345,767614100285683728870908674075),(1346,819734300642893839),(1350,66524144861216),(1355,139100771664029),(1362,134702725243050),(1364,13960339595),(1370,3247018808627060539418),(1379,62126433886240),(1380,12618608874393092939858),(1386,8486466158589753508040),(1394,139103993028781),(1397,563016481458970684),(1398,1288072926284955665),(1407,139104932552885),(1415,130305953980587),(1426,432),(1433,14363033675),(1435,139104865845460),(1446,139104865845465),(1451,842273197286178962),(1472,14362992845),(1475,15906554061),(1481,1288077325875019790),(1488,11806461172968749006865),(1492,139104865886413),(1493,76473708756678421285077164),(1494,1540279456911474743),(1495,936862535436583047),(1500,1654931),(1502,14564368538),(1510,61661120465599488792330378),(1514,134702389682322),(1516,1135011021960126620),(1523,129207784562858),(1525,11806425144171730042905),(1526,29922832695026112912244742),(1532,1035947225669755014),(1535,113259361722383),(1536,8634040110076361064586),(1537,1135030261869445181),(1541,12987016787981905813536),(1546,56826413423925238221193362),(1554,1080994218401956011),(1562,12013748371),(1563,435806883542358030672054009992),(1568,1053969871657287846),(1574,9298280541963685331113),(1578,1139547610761617589),(1581,139104932954293),(1583,14094393501),(1587,1117024664621293736),(1591,623996742093032377856395141320),(1592,1117015867252736089),(1594,8634085150470546735193),(1601,927841582420713487),(1615,123709018415303),(1617,1116991675178483832),(1624,9335169526509195460789),(1631,13557522589),(1635,846779546699481258),(1636,76473708756678421285118124),(1642,1139513522210095258),(1646,927840490828922958),(1654,117659959230487),(1655,126455918198952),(1656,1085481323140030609),(1658,1396163716999208998),(1662,968367938397724810),(1681,129206509330589),(1683,1040445877024596103),(1697,1035951623716331725),(1701,9335137998015349260457),(1702,64684246671374755394920582),(1710,1116992773615460380),(1714,1085494517682217105),(1715,9298001285247925452954),(1727,1121528812259319953),(1736,123616354679158742280585245),(1739,1116992772810154000),(1746,1468222412025290758),(1751,9334831712004035788945),(1755,8264983604474263158880),(1760,75263491412736369298186390),(1763,9298244509318241558704),(1764,129208052473995),(1775,9298122867041077305433),(1781,720662262378037309),(1787,114852565094405883485233181),(1789,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc4e8822f1755 0x174459b413d8026 0x18c44b289a9028b 0xa040a2414f8026) (w 0x199c5d581b30c3a 0x78411083450296 0x474318814f0026 0x15542e8866c828b)) (q (w 0xddc4e8851512ca 0x302a0a7c0130292 0x60429580c98192 0x2314402889d151a) (w 0x11f44f9886911ba 0x11643a687010a2a 0xd20adc7830f16 0x43c3c7807f052a))) (q (q (w 0x20b4462889d151a 0x2eac166886911ba 0x1c040ad8133068a 0x1cac592892908b2) (w 0x4c09e88db0ce2 0x2c3c335407f9176 0xddc65f89d10a2a 0x2a3209ec0130292)) (q (w 0x51403f40c98192 0x1fe0098221023a 0x1fc3c2814f0279 0x1ec1e4407f823a) (w 0x32c3c284590e02 0x3240c0407b8026 0x20b44628805113a 0x1c0446e817d10d2)))) (q (q (q (w 0x4c54b84590e9a 0x2a5c3c288bb11b6 0x1fc54b807b0026 0x1a3c3a2407b8026) (w 0x237c087818102fa 0x21a441688c51176 0x11643d1870111ba 0x47415f88d911b6)) (q (w 0x1384402407b80f6 0xd4203fc8df113a 0x3260098959049a 0x3d463a80430a29) (w 0x21ac3c981010266 0x189c0158b251252 0x4c11084570f0a 0x641848cf48087))) (q (q (w 0x3d40b082eb0d26 0x16bc2d887931726 0x21a446288050b42 0x1bb4494859b035e) (w 0xac3388771164a 0x145c038817a8033 0x24a400c83f311e6 0x10c46d8785164a)) (q (w 0x7bc35b80ef041a 0x2e042e88c5508ae 0x88403d811d0c4e 0x3532021c8bb0026) (w 0x10f4098812f077e 0xe8c22f8041032e 0x82c32b81cc81df 0x1d341eb87cd0cc2))))) (q (q (q (q (w 0x3702098c4590ef6 0x3bc0938c5f0046 0x145c24883fb032e 0x3d403884c518ea) (w 0x189c01581011726 0x88459289290292 0x44a077c01310d6 0x201c33082330a46)) (q (w 0x239409880ef136e 0x3be22c87a311c2 0x1dc446f85ad14a9 0x52446d80f58ce2) (w 0x1e3a089c013041a 0x4f609981318b42 0x834313802b01ea 0x1ec08e80ef11b6))) (q (q (w 0x10e45d80b10086 0x4a077c2c50025 0xdbc009414586e2 0x56e0d38012829f) (w 0x4a0a6c14d0025 0x524009414b8296 0x5761a380128293 0x4a0a0c1410025)) (q (w 0xd3c00941618696 0x5ee1a6801282e3 0x4a0bec3770025 0x3c410f418786a2) (w 0x72607882c0834f 0x4a0e6c2210025 0xb1c00941d183c2 0x7c61a0801283c3)))) (q (q (q (w 0x4a0f9c3750025 0xd14009420386e6 0x83e55280128417 0x4a10bcaff0025) (w 0x86c009421f93da 0x88660a80128437 0x4a117cae50025 0xe5400942238446)) (q (w 0x8ce62f80128463 0x4a11aca970025 0xb6c009423793ba 0x96621c8012849b) (w 0x4a12ec5190025 0x8ac009426399aa 0x8b611680128457 0x17a213ac0f106d9))) (q (q (w 0x36dc00940f181e2 0x906120801284f3 0x4a123c2470025 0x92c009429d9ace) (w 0xa8e65f80128497 0x4a15bccc70025 0x221c0094245848a 0xaee25180128573)) (q (w 0x4a129c2530025 0x9c400942c19a46 0x19e033801284e3 0x4a069c0d30025) (w 0x29cc00942c58602 0xb462e88012858f 0x4a16ac9ef0025 0x9fc00942d7930e)))))) (q (q (q (q (q (w 0xb665ab801284ff 0x4a16dc5c50025 0x95c00942dd885e 0xb8627d801284af) (w 0x4a149c2930025 0xcc00940b5816a 0xa6614c80128067 0x4a150c2a10025)) (q (w 0x21c00942e792b2 0x32e0658012810f 0x4a153c2a70025 0x2b400940cd819a) (w 0xbae2728012815b 0x4a112c2250025 0xfbc00942f79bf6 0x7ee0fd801285f7))) (q (q (w 0x4a180c3a90025 0x254400943138e8e 0xc5608e88d88027 0xc660be84690545) (w 0x43c3138b330031 0x83422c870110d2 0xc6408e8015062a 0x236c45d804300f6)) (q (w 0x166c1f982a28033 0x1dc403f88df0b5a 0x6445d88db0ce2 0x2c4021820d062a) (w 0x10e0ff800c8033 0x1fe436827b0f7d 0x58a0ffc0f910d1 0x324098c1330262)))) (q (q (q (w 0x8ca0b1c2350f0a 0x524173818703ba 0xb9c1188042846b 0x2e4c09980710463) (w 0x148c086427b8f26 0x218c438886b0fea 0x8d4313802b04f6 0x2c9449484590f46)) (q (w 0x47403d801902c6 0x201c270889e8033 0x2c400c407b91ca 0x238c12a88ea8033) (w 0x3a633980e8821b 0x219443881530fe9 0x18bc01941539026 0x58c07088ba82c7))) (q (q (w 0x9563178c00846b 0xc56070800703a2 0x1e3a18eccc90609 0x82c18e832181da) (w 0x73418a813302ba 0x237218ec0e1036e 0x3a403d81211bee 0xc540a4862f008a)) (q (w 0x160422c87a3063a 0x6408e82351176 0x38c0a5818680f7 0x2c065816305ee) (w 0x8d6141839081d3 0x24a418ac07102e5 0x4cc18ec1db164a 0x1400381b704aa))))) (q (q (q (q (w 0x1ec07488bb01c2 0x64314811d0032 0xb5431840198162 0x75c146407b854e) (w 0x49c4d4863081c3 0x24c521851707f6 0x117208ec01900f6 0x1014564428d8e72)) (q (w 0x2ea442242d58056 0x49a191c1d102b6 0x19c2c5851718de 0x12140a7845703ae) (w 0x5ec191815b0a2a 0x16cc2c74325815a 0xe02194c15b06a6 0xc8c1928329038a))) (q (q (w 0x11f42f5873d05aa 0xd4c146811d0a2a 0x47600c80ad02f6 0xf7426281e50f1d) (w 0x49c21e84850882 0x18c40498281078a 0x79600c80931486 0x32c40f28c030519)) (q (w 0x24c0708a430012 0x2ca004c019015a 0x1c403c8d970936 0x19840b986fb0506) (w 0x24a422c8701071a 0xb2c3db4079964a 0x147407587b503ee 0x30dc121818d0f76)))) (q (q (q (w 0x155c43481a10fb2 0xbb44f98605025a 0x199c2a5847d0c1a 0x72c2618025113a) (w 0x1d343808227138e 0xf3c3c1878b08b2 0xe8c31880790782 0x2b45d4806f1962)) (q (w 0x52c0d9820b0012 0x64099814903a2 0xf427a82e480df 0xbcc45681a319fa) (w 0x1ba01ec1d10506 0x24a4658803d062a 0x7440a581b3164a 0x18c4099820b0292))) (q (q (w 0xc54139403d8032 0x2b401e845700df 0x6cc59289290032 0xf609981d10296) (w 0x1be592892900dd 0xbcc546873102e5 0x54c2c780798506 0x64056803d00de)) (q (w 0x6cc0048b251252 0x82c0a481d10296 0x47445d815b0266 0x290c4a18126807b) (w 0x87a037c093084e 0xf415380b381b6 0xb240e2805681c3 0x183c46f40eb800e))))))) (q (q (q (q (q (q (w 0x11f432780eb11ba 0x6405680e10a2a 0xf601e815d0562 0x2882059c0b305b1) (w 0x1c2c1c740e185ae 0x1c4187860081d7 0x75c14180430a1a 0x41e083822c8087)) (q (w 0x218a08ec03d0192 0x2b402b418d80f2 0x15c03c815280af 0x242f5869b031a) (w 0x75c08e8161036a 0x5240a6814b045a 0xf400c80c90266 0xf605982448013))) (q (q (w 0x15e0ad87850292 0xf2004c2bf0011 0x23e4180403d82b6 0x93432880e5071e) (w 0xac1a98381041e 0x33b4026407982b6 0x2f5432884c507fa 0xa0c03c82b702c2)) (q (w 0xf40a4814b045a 0x208402b8271053e 0x2b40ad80910b86 0x6451586270056) (w 0x2fe421e404d8012 0xec4037842703ce 0x189c4b28021177a 0x1e623388ba80af)))) (q (q (q (w 0x53c17481a30256 0x6940ac84668167 0x5ec16f88bb025a 0x7b401780250166) (w 0x145c32684330396 0x17e42fb84570882 0x23c31380ad189a 0x23f4267402f8192)) (q (w 0x6940ac82ef1bbe 0xb7c45d812d19da 0xc4013812302f6 0x17cc21e83af07c2) (w 0x12bc11b861b0ca2 0xbc14181d703ce 0xe9c5de85d500da 0x2b406480570076))) (q (q (w 0x2c02686270056 0x9e00c8009011e 0x940d1812f00f1 0xa5c220864b0c9a) (w 0x23c2fc85f7044e 0x24a43c98152804b 0x2c940758c03164a 0x17540128283005f)) (q (w 0x6cc03783a714a6 0x189c01580ad0416 0x2c0048019009a 0x9c0a581490266) (w 0x840b380e4804b 0x941168283005e 0xac01381330292 0x24ec00480190c4e))))) (q (q (q (q (w 0x2132010c019011e 0x16242fb8bb9082e 0x189c131800f03ae 0x1d45c38126804b) (w 0x3134033805b0b0e 0x36c2438025000e 0x189c10d8c010a2a 0xd4c2d98025815a)) (q (w 0x145460080db02f6 0x2400c86270436 0xac09e804d0042 0x92013c0090c4e) (w 0x1e1449d814905e6 0x240268021004e 0x284c11240098032 0x860ad824504fe))) (q (q (w 0x70414c81b70609 0x5840708381049a 0x52c116834304b2 0x8ec15d8021029a) (w 0x40c45d402182b6 0x75c012c1cb010e 0xbdc131800f0336 0x18a407481b3039a)) (q (w 0x92013c00b02c6 0x163a012c62902c6 0x73401380250336 0x64314802101d2) (w 0x24ec33040258012 0xd4c012828305e6 0x6400481630482 0x9e16281c6804b)))) (q (q (q (w 0xc12017c6290646 0xc62c781930336 0x18bc60081e10572 0x18a401081cd03a2) (w 0xa9445d4021805e 0x18a401088dd038e 0x964091817a8043 0x84141834303ae)) (q (w 0x2400c80250162 0x58c0d980e88043 0x6dc18a81ca804b 0x1e14099821d054e) (w 0x52c59289290292 0xc12017c0090042 0x7f434a83070642 0x840a487850266))) (q (q (w 0x75c1a182590506 0xee0048019005e 0xc4a026c0e30ec9 0x5340a5804d0076) (w 0xbc0eb83430042 0xee00c80090c52 0x644294810b0169 0x1ffa02bc4590e9a)) (q (w 0xd4c0b0405b8cca 0x237c02d85b300ae 0xbcc0eb82590076 0x1e1401782830686) (w 0x1340db80250292 0x18a4010814d0296 0x21b2004c0090032 0x8aa00cc1950302)))))) (q (q (q (q (q (w 0x3002010c00f03e6 0x80c22b4025800e 0x322017c2bb029e 0x35c28a403b80f6) (w 0x24318851708f6 0x16e37b851680af 0x5ec1588a0111bd 0x236446e801906a6)) (q (w 0x121402d84590e02 0x14543c1878b08fa 0x86c16c815b1802 0x102401d800700ae) (w 0x300428a84850976 0x1c16c821b02b6 0x6600480570076 0xee0fc8baf024d))) (q (q (w 0x15e28b83110a85 0x13c41e280d70985 0x3b43c986750056 0x21a42f5869b0f1e) (w 0x240a582a700cf 0xa9a036c0190266 0x18433a406f8296 0x17ac34d878f15da)) (q (w 0x2ea030c869113a 0x184004407587ea 0x1b400c80618266 0x1c4033820680db) (w 0x242f5869b02e6 0x19e00c806d0266 0x21ac4388aeb10d9 0x19c030406d90de)))) (q (q (q (w 0x7a467640198032 0x18601588610f1e 0x2baa00cc2bf0031 0x26446d88dd05d6) (w 0x1e60a4870e80cf 0x1ee122813b0525 0x1632056c0150a01 0x1284328812d0412)) (q (w 0xe8c28a80231482 0x350c1bf82a70076 0x73424880090c4e 0x23941eb86648077) (w 0xec01c80f5100e 0x8344348b9300e2 0x2b401585eb0d36 0x1ec3138d4306fe))) (q (q (w 0x240f4806b1426 0x9ec1a9807e8077 0x17ac34d803b02e2 0x240f486270056) (w 0x118c2a1403b8032 0x243138d4306fe 0x1f9c186839080d7 0x67c08988e107ae)) (q (w 0x1c4118886900d6 0x1c2c2f5869b02ea 0xdfc056809b164a 0x33b4509807b1a86) (w 0x6400486270076 0x13bc564802a8077 0x11f402b806b898a 0x86c2f5873d0a2a))))) (q (q (q (q (w 0x6401d8a1300f6 0x66400c403b8012 0x1ac204407b8012 0x17ac23e84870e7a) (w 0x1ec01e85151802 0x6410d803b0c4e 0x49400c81310012 0xbda00cc0090032)) (q (w 0xa40fd82451b92 0x180201dc0190012 0x18a465181e90fae 0x85404b82830586) (w 0x19140df81c1037a 0x5240a5814d045a 0x56c00c80090052 0xa601d81330122))) (q (q (w 0x66c01183610609 0x9041a9802f0466 0x640b1800b05ee 0x14542438b36805f) (w 0x49c64f843c8077 0xc1424381e303f2 0xa9c3178d4301ba 0x2400582f7030e)) (q (w 0x58c12082e9046e 0x1c40e5403d8032 0xf4076830302ea 0xa7433082830032) (w 0x309412083530076 0x17ac34d80091a86 0xbdc0c382a70c5e 0xbc00c81630016)))) (q (q (q (w 0x5e40b2402f8052 0x24314802f007b 0x75c25c402f8032 0x14540a28021090e) (w 0x1df40f385f88043 0x350c1538021014a 0x90417b862f030e 0x118400c81630016)) (q (w 0x18a400c40218012 0xa4017802100d7 0xbe31780188043 0x145c02b8b0f1699) (w 0x1f3203dc1d10012 0x7a418f87d315d6 0x142c02b407f822e 0x15c1d0884c80af))) (q (q (w 0x66c22b82cd00fe 0x7d414a829b060a 0x2422e8661060e 0x734017858105e2) (w 0xa9c24382b905ee 0x9041a981d10a2a 0x1c3a02bc07b0032 0x2402b817905c2)) (q (w 0x74401280290042 0x960148021005e 0x145c600805d0461 0xbc012818703c2) (w 0x9600c80290042 0x15e12b8259030d 0x9600c86290049 0x176014802100f5)))))))) (q (q (q (q (q (q (q (w 0x75c00682370609 0x78401881e703fa 0xbc28a8c0101aa 0x1740e881cd0032) (w 0x360148021004a 0x5c40c38bd9004d 0x3411d80570576 0x1ac00c8009004a)) (q (w 0x5cc00b878e801b 0x72a00bc5eb0d36 0x3b41828307046a 0x1e40b9878f00e2) (w 0x240a582a7036e 0x1a6c006815d0266 0x64592870b0bd6 0x8408381608043))) (q (q (w 0x340048079001a 0x9e0db831c804b 0x4cc013814d05ed 0x64012800d0042) (w 0x26006800900f2 0x360a5814d0ea9 0x145c18783f30219 0x1b4338845d0ee2)) (q (w 0xec122817b06a6 0x243158b8105a2 0x661068039048a 0x121c06780b71799) (w 0x1512010c0090466 0x10845c0802102fe 0x640bc80090c56 0x8a42c8401983a2)))) (q (q (q (w 0x24c21e857507ce 0xa9c010c1c3078e 0x91400485510032 0x963158c008033) (w 0x64013c1d10012 0x121c02d4029848a 0x20c03a402f8a2a 0xa544688839021a)) (q (w 0x60437d89fd0612 0x1b4087845d0cc2 0x1a6c1068353005e 0x1dc4592870b0bd6) (w 0x2e412280190ce2 0x660bd80290072 0x17c0248deb15d5 0x1e1448480df0026))) (q (q (w 0x5e412286e70c32 0x4e009870e805f 0xa400c803d005d 0x319c6204019830e) (w 0xf1c04989cf038a 0x2415382c90386 0x1534431402982b6 0x6461a8028805f)) (q (w 0x240ad81d1004a 0x1e1200cc019186a 0x322012c179019a 0x80421e40198032) (w 0x70c1e380930aea 0x1c401f80868053 0xd4c6e3856d0396 0x10f201cc15b0063))))) (q (q (q (q (w 0x1df44e985f30ad6 0x79c0fe851707f6 0x22201dc15b0012 0x4fc22b82fb0072) (w 0xd4c0e6815b0aa2 0x1df42fc40398056 0xec01c84611702 0x154401482a70c56)) (q (w 0x5ec004801902b6 0x2409f845704c6 0x73400c815b0aa2 0x115c01482a701de) (w 0x73400c8009027e 0x207a01cc15b0aa2 0x56c013403b83ae 0x2eb4159873e804f))) (q (q (w 0xbcc1a4815518e2 0x224080803103fa 0xba40a7832b06a6 0x7340ad803b08ae) (w 0xcf45d640318056 0xc420484c501ca 0xae424384890056 0xc8c23e8027000e)) (q (w 0xe400c80090a2a 0xc8c00c403182f6 0x3bc013403d8072 0xc401e803b08ae) (w 0x73400c80090072 0xbec22b402782b6 0x23c127809f054e 0x2bc3c2893b05e6)))) (q (q (q (w 0x7342a8802705c6 0x32400c800902b6 0x24010806e8033 0x860ad85510032) (w 0x17ac34d806100e5 0x24013c62b0056 0x8600c80210266 0xaba00dc01b0f09)) (q (w 0x8600c80210292 0xa1c018c8610055 0xa9c0e1862b0052 0x6409980090296) (w 0xa6010815b0aa2 0x504179824f054d 0xa405787851276 0x8600c80090042))) (q (q (w 0x18ac40a81670055 0x52c0a6802704ee 0x8400c81330012 0x7040df8042804f) (w 0x4cc0a5814d045a 0x64065800904ee 0xc2014c021004e 0x4cc11682f30c56)) (q (w 0x2401080270032 0x52400d40278052 0x6c200dc019004e 0x1c4111814b029a) (w 0x19bc150810102ee 0x6409980090292 0xa6013818b0132 0x5dc0a5814d0c89)))))) (q (q (q (q (q (w 0xc604c81330202 0x310449d82050a5d 0x8740ed802d0116 0xa401880070386) (w 0x8400c80090036 0x1e013818b02f2 0x1e1417981410439 0x9c00380af0956)) (q (w 0x2431680210032 0x702003c0090c4a 0x1f2a004c14b029a 0x1e1200cc8db0522) (w 0x1aac00340138026 0xd4c0f8817d0026 0x97452884688027 0x4c0bd82c903ba))) (q (q (w 0x6e1a986aa8027 0x6c33482511755 0x11c6d787848037 0x4c00d8179047e) (w 0x1b5c00c4013800e 0x83400980070ce2 0xa3c323826a8027 0x19c436b88db0033)) (q (w 0x1c00dca130096 0x28ec3704021841a 0x237a013c8dd10d2 0x1a5c46c886900ce) (w 0x8400380270f06 0x7740c340138026 0x62009c0130a2a 0x1072010c0071432)))) (q (q (q (w 0x83413382210172 0x1c040878021004f 0x2b1c1e582d306a6 0x344592823d0102) (w 0xa3c32f86710dae 0x8600384590ef6 0x157c0108a1910bd 0x97a010c007051e)) (q (w 0x2c07b845f0082 0x643f287cb002a 0x8f4038816f041a 0x19c436b80d1164a) (w 0x2fac3bd828f0cbe 0x5600384590e02 0xa63b381b90375 0x5411080b90252))) (q (q (w 0x1c040098633021e 0x2b1c1e582d306a6 0x8f403e80810042 0x19c436b80d1164a) (w 0x11643bd828f0cbe 0x5646d8869000e 0x19c436b804b0031 0xc241568081004e)) (q (w 0x344087865f06a6 0x284c1478ac70796 0x1b5c22c877b0e02 0x12c64140198ce2) (w 0x644098865055a 0x18c46f40199426 0xf2c068802191b2 0x11643bd828f158e))))) (q (q (q (q (w 0x18cc00c86710dae 0xad418482f88033 0x5400c88da804f 0x4e200ac013000e) (w 0xb8c3c2801982fa 0xb609281790c32 0x1f2c45d84fd1009 0x540c4817f030a)) (q (w 0xa0c22140138026 0x170433483530cc2 0x15f432040158026 0x2fb426d87610c26) (w 0x1a402a810909fe 0x7fc07985990b36 0x19a420181730b56 0xd4c142826504c2))) (q (q (w 0x2e840c08a8d11b2 0x23740ea81d3061e 0x1c042f5869b0352 0x19c43b884590f2a) (w 0x13741374031800e 0xaf442c80fd013a 0x250454681ef05fa 0x237446c8cef061e)) (q (w 0xc4013882d118a 0x19c436b85d9031e 0x21a400387830d2e 0x15fa00ac013002a) (w 0x1f2c6bf889d018e 0x20b44628cef0472 0x544348b25031e 0x227200ac013000e)))) (q (q (q (w 0x286464140319432 0x215c27f82fc8073 0x226440e8027151a 0x2143c186970df6) (w 0xf6c028403b80fa 0x1e540c089670c82 0x2a34144830f0e02 0x231446e88df0c1e)) (q (w 0x1c22c85d9105a 0x540098869007b 0x22746bf87ca802b 0x27ea01fc08500ee) (w 0x17ac34d86331726 0x96c4df82c68083 0x33bc23282a90bf2 0x1dc01f889d0f96))) (q (q (w 0x540038041010a 0x13a00ac8690026 0xfe0c4817f0306 0xb9a009c0150026) (w 0x28ec46e4015841a 0xb72020c00711b6 0x2fac05187e50aee 0x10462d85ab11b6)) (q (w 0x11643bd87010026 0x83400d4041800e 0x1c009804105ce 0x21b401c82ac8037) (w 0x1c00d881310ca 0x8430f88dc8037 0x2b1c497830f06a6 0x1c0441688db051e))))))) (q (q (q (q (q (q (w 0x6c43484590ef6 0x19c200dc013000e 0x157c018402194ee 0x3e40af4031800e) (w 0x1cd413284031726 0x1e0c3c585eb0d36 0x137427f874a8073 0x1a5c01c826f00fa)) (q (w 0x73c33887830dae 0xc442c88570e1a 0x164c00982cd000e 0x4c00a88c5105a) (w 0xc607c874a802b 0xd200ac01510d1 0x100c108821903a6 0x19c436b802104da))) (q (q (w 0x137448c89f88043 0x198418583690376 0x119421e83af0d2a 0x21403b889d0f96) (w 0xb34003802100e2 0x231441685eb0e7a 0x65c193402191be 0x1f9409b84f7100a)) (q (w 0x3b407984ff0056 0x1a6c2018b9302e6 0x137201ac82d0bd6 0xd401cc2650062) (w 0x5bc42c88570f96 0x4c166803d0042 0x1c3c186970036 0x5446c88c5105a)))) (q (q (q (w 0x85c54688dc802b 0x4dc13a81808037 0x5cc01a84ff11ba 0xa143e580390806) (w 0x5bc42c88570512 0x231400a86530036 0x1a6c00982cd105a 0x1a5c22c87010bd6)) (q (w 0x4e43480070f06 0x3ec0094015807e 0x170410586688027 0xbd420e401b9442) (w 0x279c147810f0612 0x20b446288db125e 0x1f2c33c800c8043 0x1164380889d0042))) (q (q (w 0x5c08c86710dae 0x17ac34d80070726 0x7fc01581330f1e 0x4c099878f0f26) (w 0x3643485eb0d36 0x2c9449487930da9 0xa3c32f841c802f 0x1dec3808ac7021e)) (q (w 0xb3c59286db08b2 0x20401882ff05fa 0x2c9436d80d10dda 0x2840b585988043) (w 0x10d2018c5f1147e 0xd622c877b074a 0x2fb415a83090df9 0x1f400187230062))))) (q (q (q (q (w 0x99c0b480850102 0x107a001c00703a6 0x12cc327849707a6 0x30c06289190dfa) (w 0xd42d885af0006 0x8413282670cbe 0x17ac39e84590ef6 0x1c59286db01a2)) (q (w 0x1894370402182d2 0x18ac01580210063 0x86003800d002e 0x4d411083190ff5) (w 0x187c01484dd0172 0x2b1c087830906a6 0x228435e892f1476 0x1dec38080851132))) (q (q (w 0x2c9436d80d108b2 0x189408f40358266 0x3400b80350042 0x8622c8701000e) (w 0x234404e885904d1 0xbf4013830f0616 0x11941248434804f 0x2a3433087d10006)) (q (w 0x1374013826504ce 0x1bb436d80770102 0x5a40038625164a 0x65c31581388007) (w 0x35745048d9702fa 0xc06181350dfa 0x189403b813302d2 0x6a45414003800e)))) (q (q (q (w 0x5c00181ab035a 0x2c9437686db000e 0xec1328a8c8007 0xbf201ac0851146) (w 0x5a444789fd04ca 0x189401a80170006 0x2c9438086ed0042 0xe006800708b2)) (q (w 0x8620181010da9 0x2952001c00d0006 0x50c18b809d0cf6 0x3fc0f488630516) (w 0x194c315802b19da 0x204c0b787bf0806 0x2c9443281050512 0x18743334039800e))) (q (q (w 0x172c2868127028a 0x217c6b286b30b9a 0x11c409980bd0072 0x1a6c3df828302e6) (w 0x100c0b78105147e 0x21bc2f885eb164a 0x2194409800d0c4a 0xe6003800310d6)) (q (w 0x1c43288130559 0xe401ec86d0077 0x87c40a40398006 0xebc2588aa908fa) (w 0x349c2a1843d1316 0x2a14038862508ca 0x18ac01585eb0e7a 0x39400680391906)))))) (q (q (q (q (q (w 0x16f201fc0070006 0x1fe422781151b22 0xc6c0f488630ba6 0x204c329886f02aa) (w 0x2b1c169828f10ca 0x21b431280070796 0xac22c874d007e 0x1c46418a850c56)) (q (w 0x3400380030072 0xe6298811a8007 0x1c01a80210019 0xd4312800c806b) (w 0x24646d28bac806b 0xa438f84dd0902 0x1b6c3bd80d10cbe 0x116418583090e7a))) (q (q (w 0xf2c56385eb164a 0x32014c081051e 0x1c401c403f8c56 0x3400187db0073) (w 0xfe01f802b006a 0x1432014ca3b0051 0x1b1c6a58915028a 0x217c641803d045e)) (q (w 0xfc0068003000e 0xee01f803a8083 0xc01d80d910d9 0x10401c803f0082) (w 0x9ba001c00d0006 0x39c00b4039813a 0xa201dc00d006a 0xac01880070842)))) (q (q (q (w 0xd400380210c56 0x11946934021801a 0x230a014c7d10eca 0xac080812102ae) (w 0x238c0a888bc8063 0x9c13288fc807f 0xa405c812901e2 0xaf405f40278016)) (q (w 0x9c0a888b7005e 0x145c1f9803f035e 0x1b6c3768a3f0266 0x1f459285f1002e) (w 0x40420180770102 0xc4003862b0056 0x2ad200bc6250c56 0x293c262849d14de))) (q (q (w 0x2e0421e8127075e 0x1c400b84610bae 0x18ac01581010806 0xd401d80030042) (w 0x14ac1e84017801a 0x21bc427898b10aa 0x1c2c3ca862b0c4a 0x2c9422c855f0ea6)) (q (w 0x217c43888130bd6 0x8643185d9000e 0x14240ce816f0f7d 0x15fc3158ced0042) (w 0x1c42f88651026 0x340038c83007a 0x2522010c003002e 0xac2f58753011a))))) (q (q (q (q (w 0x5c00680210c56 0xcfc51287f4804f 0x1c2c01388630053 0x5c4388007164a) (w 0x1a3c3fc40278006 0x28c22780630af6 0xa3c411892f158e 0x2c9438585eb0ea6)) (q (w 0x218c2d684590ef6 0xac43688651026 0xa443588710c56 0x21b4592870b004e) (w 0x340018871000e 0x84c3fc4027802e 0xac431898b0dc6 0x1e54527884f10de))) (q (q (w 0x176431284590e9a 0x21c4010862b004e 0x34001801701ca 0xa006c62d0007) (w 0x77c44e40178c5e 0x11643bd828f0cbe 0x9e31480028043 0x1b6c068802111b5)) (q (w 0x860068007164a 0x215c36281d90071 0x1b1402940298512 0xa2442c88570252) (w 0x1654303402b88f2 0x740e480ab04de 0x215c01486df003e 0x740d3826e803f)))) (q (q (q (w 0x215c01586cb0002 0x7a000c285017a 0x1e0c3c585eb0e5a 0x21459286db08f2) (w 0x1f8412c817a803b 0x1b64368844106a6 0x110c1f9820d0506 0x1c4a78a210036)) (q (w 0x284c04288df05b6 0x964131401f800e 0x2ffc053402999ba 0xa0c01482ab0cd2) (w 0x6c2e08443041a 0xb6c00f88a51442 0x284c01380210006 0x95200dc007001a))) (q (q (w 0x4cc1298103000a 0x1646e88bb0232 0x12741f981eb0a85 0x30428a884d0a2e) (w 0x17ac39680051752 0x1c08c8133010a 0xc00d889d11be 0x16013800d0042)) (q (w 0x237411e88550001 0x1b6c23c870b118a 0xbc4042857f0232 0x22742c98007164a) (w 0x236400e823c8003 0x1b6c0428479118a 0x15fc08c80bd164a 0x1c2c46e860f10aa))))))))) (q (q (q (q (q (w 0x14000889d164a 0xbc40038027001a 0xbdc12540018006 0x162002c0070016) (w 0x58410681b301a6 0xbdc0038ac706a6 0x2c9436d800b00ca 0x40b180030002)) (q (w 0x33c4007401b8006 0x974232824715aa 0x1a240d980950296 0x1c1ff85c917ce) (w 0x18bc374803305b6 0x17ac34d8a130036 0x3e0018001001a 0x4418281e90659))) (q (q (w 0x6c40de804d01da 0x52c004878f0726 0x2c00282f70266 0xcc2f5869b000e) (w 0xc006800f002e 0x1e12000c0270002 0xe092802d0292 0x1daa004c1490031)) (q (w 0x40bc816d05c2 0x1e140048618801b 0x41718179001a 0xa3c17583cc8013) (w 0x6240c580490e72 0x59404c8b250dda 0x5e400480450292 0x40bf8625000e)))) (q (q (q (w 0x40018008801b 0x74c02883668007 0x44467a84c909a2 0x18944848739028e) (w 0x1764171805f116e 0x40413e817f0312 0x17d404280990316 0x1e543d1813302ca)) (q (w 0x11643c181770dda 0x4040bc8003164a 0x17d404280990316 0x26003800d0002) (w 0x62c080864702ed 0x4cc00380010132 0x1e31680090026 0x1c000870f0161))) (q (q (w 0x40bc80b105c2 0x8c01b4007800e 0x5e40938233090e 0x18643c2893b0016) (w 0xd4c31680248013 0x1894024890915d6 0x1c15183ff0dce 0x1e140a4800300be)) (q (w 0x2a4002400b8002 0x2c50980130096 0x1c00087850292 0x4387800b8006) (w 0x2c000817905c2 0xfec3de80088017 0x119400182a30582 0x1e1400580070956))))) (q (w 0x52400a40038002 0x2c00080030f0a 0x9e450c80048013 0xc31489090206) (w 0x1c00480a90f0a 0x12ac23285490002 0x1c005800102f2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h32 h51 h55 h57 h59 h61 h79 h95 h96 h97 h109 h110 h111 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3953,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1007 82),(R u109 Z1893 109),(R u57 Z2921 57)⟩,⟨⟨(R u15 Z317 15),Z4061,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1181 u95 95) u119 119),(R u57 Z2080 57),(R u63 Z3272 63)⟩,⟨(R u15 Z531 15),(R u123 Z1382 123),Z2267,Z3614⟩,⟨(R u15 Z782 15),(R Z1552 u96 96),Z2678,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3995,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,Z1958,(R Z3013 u121 121)⟩,⟨⟨Z383,Z4110,Z383,Z383⟩,Z1212,(R u98 Z2152 98),Z3372⟩,⟨Z597,Z1423,Z2344,Z3651⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1735 98),Z2745,Z3868⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R u18 Z1083 18),Z2011,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,(R u123 Z2212 123),Z3495⟩,⟨Z650,Z1478,Z2479,Z3726⟩,⟨(R u82 Z903 82),Z1781,Z2781,Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1130,Z2045,Z3221⟩,⟨⟨Z488,Z4158,Z488,Z488⟩,(R u82 Z1323 82),Z2243,Z3559⟩,⟨(R Z722 u110 110),Z1510,(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z951,(R u98 Z1828 98),Z2878,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z1905,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z330,Z4081,Z330,Z330⟩,(R u32 Z1187 32),(R u109 Z2103 109),Z3318⟩,⟨Z547,(R u32 Z1395 32),Z2272,Z3618⟩,⟨(R u32 (R u15 Z787 15) 32),(R u32 (R Z1627 u31 31) 32),Z2691,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z1980,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z395,Z4116,Z395,Z395⟩,Z1224,(R Z2166 u110 110),Z3447⟩,⟨Z613,Z1440,(R u63 Z2388 63),Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4023,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1094 18),Z2020,(R u123 Z3101 123)⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1285 u121 121),Z2226,Z3505⟩,⟨(R u109 Z654 109),(R Z1494 u95 95),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3749⟩,⟨(R u82 Z910 82),(R Z1793 u97 97),Z2788,Z3911⟩⟩,⟨⟨⟨Z287,(R Z4044 u51 51),Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),Z2052,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4164,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1331 82),Z2252,Z3577⟩,⟨(R u15 Z735 15),(R u32 Z1515 32),Z2624,Z3800⟩,⟨Z964,(R u98 Z1838 98),(R Z2884 u55 55),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3982,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1027,(R u34 Z1918 34),(R u57 Z2968 57)⟩,⟨⟨Z342,Z4099,Z342,Z342⟩,Z1192,(R u34 Z2122 34),Z3327⟩,⟨(R Z561 u79 79),Z1403,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3633⟩,⟨Z795,(R u32 (R Z1631 u31 31) 32),Z2699,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,Z1985,(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,Z1235,(R Z2191 u59 59),Z3463⟩,⟨Z617,Z1452,(R u63 (R u15 Z2401 15) 63),Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z2757,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4028 u51 51),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2029,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2231,Z3536⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R Z2511 u51 51),Z3760⟩,⟨Z917,(R u34 Z1800 34),Z2800,Z3916⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,Z1156,Z2056,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z517 15),Z1341,Z2256,Z3589⟩,⟨(R (R u15 Z747 15) u31 31),Z1533,(R u123 Z2634 123),Z3806⟩,⟨(R u18 Z971 18),Z1850,Z2901,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,(R u98 Z1938 98),Z3004⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,(R u32 Z1200 32),(R u34 Z2132 34),Z3335⟩,⟨Z588,(R u32 Z1411 32),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3641⟩,⟨Z816,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,Z1076,(R Z2006 u111 111),Z3087⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,Z1247,Z2198,Z3488⟩,⟨(R u15 Z621 15),(R (R Z1469 u31 31) u61 61),Z2456,Z3716⟩,⟨(R u18 Z890 18),(R Z1770 u51 51),Z2768,Z3896⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4033,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1119 82),Z2041,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z450 65),(R Z4153 u51 51),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),Z2239,Z3542⟩,⟨Z718,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨(R Z941 u51 51),(R u34 Z1811 34),Z2859,Z3922⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4057,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1177 u95 95) u119 119),Z2060,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u15 Z524 15),(R (R Z1363 u31 31) u59 59),Z2261,Z3595⟩,⟨Z777,Z1545,Z2664,Z3823⟩,⟨(R u18 Z985 18),(R Z1877 u45 45),(R (R Z2909 u119 119) u128 128),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3954,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),Z1894,(R u57 Z2922 57)⟩,⟨⟨(R u15 Z318 15),Z4063,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1182,(R Z2086 u45 45),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z541,(R u123 Z1387 123),Z2268,Z3615⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1617 32),Z2679,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1053,Z1965,(R Z3015 u121 121)⟩,⟨⟨Z387,Z4112,Z387,Z387⟩,Z1214,(R u98 Z2157 98),Z3395⟩,⟨Z606,Z1424,Z2345,Z3665⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z187,Z4018,Z187,Z187⟩,(R u18 Z1087 18),Z2013,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,(R Z2218 u111 111),Z3496⟩,⟨(R u109 Z651 109),Z1479,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3742⟩,⟨(R u82 Z906 82),Z1789,Z2782,Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4041,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1132,Z2046,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z495,Z4160,Z495,Z495⟩,(R u82 Z1325 82),Z2247,Z3572⟩,⟨(R Z723 u110 110),(R u32 Z1512 32),(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z960,(R u98 Z1829 98),(R Z2880 u55 55),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R u34 Z1910 34),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z332,(R Z4091 u51 51),Z332,Z332⟩,Z1189,(R (R Z2114 u97 97) u121 121),Z3319⟩,⟨Z548,(R u32 Z1399 32),Z2273,Z3619⟩,⟨(R u32 Z789 32),(R u32 (R Z1628 u31 31) 32),Z2692,Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,(R Z1982 u55 55),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z399,Z4117,Z399,Z399⟩,Z1227,Z2170,Z3456⟩,⟨Z614,(R Z1442 u96 96),(R u63 Z2390 63),Z3684⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2753,Z3881⟩⟩,⟨⟨⟨Z194,Z4025,Z194,Z194⟩,(R u82 Z1103 82),Z2021,(R u123 Z3105 123)⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1286 u121 121),Z2228,Z3517⟩,⟨(R u109 Z663 109),(R (R Z1495 u95 95) u125 125),(R (R Z2486 u111 111) u128 128),Z3756⟩,⟨(R u82 Z912 82),(R Z1794 u97 97),Z2793,(R Z3912 u51 51)⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,(R (R Z1153 u31 31) u55 55),Z2053,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4167,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1332 82),Z2253,Z3578⟩,⟨(R u15 Z737 15),(R u32 Z1516 32),(R u123 Z2628 123),Z3801⟩,⟨Z966,(R u98 Z1839 98),Z2885,Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,Z1032,(R u34 Z1922 34),(R u57 Z2969 57)⟩,⟨⟨Z345,Z4101,Z345,Z345⟩,(R u32 Z1196 32),(R u34 Z2125 34),Z3328⟩,⟨(R Z563 u79 79),Z1404,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3635⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1663 1) 34),Z2700,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,Z1988,Z3071⟩,⟨⟨Z403,Z4122,Z403,Z403⟩,Z1236,(R Z2193 u59 59),Z3464⟩,⟨Z618,Z1453,(R u63 (R u15 Z2402 15) 63),Z3703⟩,⟨(R u82 (R u65 Z862 65) 82),Z1753,Z2761,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2031,Z3177⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2233,Z3538⟩,⟨Z694,Z1500,(R (R Z2538 u97 97) u121 121),Z3762⟩,⟨Z922,(R u34 Z1801 34),Z2802,Z3917⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4053,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1158,Z2057,(R u63 Z3265 63)⟩,⟨(R u15 Z518 15),Z1344,Z2257,Z3591⟩,⟨(R (R u15 Z748 15) u31 31),Z1534,(R u123 Z2640 123),Z3813⟩,⟨(R u18 Z972 18),Z1852,Z2904,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3991,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R u98 Z1943 98),Z3007⟩,⟨⟨Z377,Z4107,Z377,Z377⟩,(R u32 Z1202 32),(R u34 Z2134 34),Z3337⟩,⟨Z590,(R u32 Z1412 32),Z2341,Z3642⟩,⟨Z818,(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z175,Z4014,Z175,Z175⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z3090⟩,⟨⟨(R u1 Z411 1),(R Z4135 u51 51),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),(R u123 Z2199 123),Z3489⟩,⟨(R u15 Z630 15),(R (R Z1470 u31 31) u61 61),Z2458,Z3719⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,Z2776,Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1120 82),Z2042,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z452 65),(R Z4154 u51 51),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2240,Z3543⟩,⟨(R Z719 u110 110),(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3771⟩,⟨Z948,(R u34 Z1813 34),Z2871,Z3923⟩⟩,⟨⟨⟨Z310,Z4058,Z310,Z310⟩,(R Z1178 u119 119),Z2063,(R u63 Z3269 63)⟩,⟨(R u15 Z525 15),(R (R Z1364 u31 31) u59 59),Z2262,Z3596⟩,⟨(R u15 Z778 15),Z1546,Z2665,Z3826⟩,⟨(R u82 Z997 82),(R u109 Z1880 109),(R (R Z2910 u119 119) u128 128),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3955 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u109 Z1898 109),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u15 Z320 15),Z4064,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u32 Z1184 32),(R u109 Z2091 109),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z542,(R Z1388 u95 95),Z2269,Z3616⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1618 32),Z2680,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,Z1971,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z389,Z4113,Z389,Z389⟩,Z1215,(R u98 Z2158 98),Z3439⟩,⟨Z607,Z1428,(R Z2351 u45 45),Z3668⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4020,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1088 18),Z2016,(R Z3096 u59 59)⟩,⟨⟨(R u1 Z424 1),(R Z4141 u51 51),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,Z2223,Z3498⟩,⟨Z652,Z1481,(R (R Z2483 u110 110) u111 111),Z3745⟩,⟨(R u82 Z907 82),Z1790,Z2783,Z3907⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4042,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1135,Z2047,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R u82 Z1328 82),Z2249,Z3574⟩,⟨(R u15 Z725 15),(R u32 Z1513 32),(R u98 (R u82 Z2587 82) 98),Z3797⟩,⟨Z961,(R u98 Z1836 98),(R Z2881 u55 55),(R Z3934 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u34 Z1911 34),Z2965⟩,⟨⟨Z333,Z4093,Z333,Z333⟩,(R u32 Z1190 32),Z2117,Z3321⟩,⟨(R Z559 u79 79),(R u32 Z1400 32),Z2274,Z3620⟩,⟨(R u32 Z791 32),(R u32 (R Z1629 u31 31) 32),Z2696,Z3839⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4005 u51 51),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1065,(R Z1983 u55 55),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z400,(R Z4118 u51 51),Z400,Z400⟩,(R Z1229 u96 96),Z2172,Z3460⟩,⟨Z615,(R Z1446 u96 96),(R u63 (R u15 Z2392 15) 63),Z3686⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2755,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4026,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2025,(R u123 Z3106 123)⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2229,Z3521⟩,⟨(R u109 Z664 109),(R (R Z1496 u95 95) u125 125),(R (R Z2487 u110 110) u128 128),Z3758⟩,⟨(R u82 Z914 82),(R Z1796 u97 97),Z2794,Z3913⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4046,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2054,(R (R Z3229 u110 110) u128 128)⟩,⟨Z512,(R u82 Z1334 82),Z2254,Z3579⟩,⟨(R u15 Z742 15),Z1525,(R u123 Z2629 123),Z3803⟩,⟨Z967,(R u98 Z1840 98),Z2897,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1037,(R u98 Z1932 98),Z2991⟩,⟨⟨(R Z347 u79 79),Z4103,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u32 Z1197 32),(R u34 Z2128 34),Z3331⟩,⟨(R Z564 u79 79),(R u32 Z1406 32),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3637⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1666 1) 34),Z2719,Z3858⟩⟩,⟨⟨⟨Z139,Z4009,Z139,Z139⟩,Z1072,Z1991,Z3085⟩,⟨⟨Z404,Z4123,Z404,Z404⟩,(R u57 Z1239 57),(R Z2195 u59 59),Z3465⟩,⟨(R u15 Z619 15),Z1455,Z2435,Z3704⟩,⟨(R u82 (R u65 Z864 65) 82),Z1764,Z2762,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z2039,Z3195⟩,⟨⟨(R u65 Z447 65),Z4151,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),Z2235,Z3539⟩,⟨Z695,(R u32 Z1501 32),(R (R Z2539 u97 97) u121 121),Z3763⟩,⟨Z934,(R u34 Z1802 34),Z2804,Z3918⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4054,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1161,Z2058,(R u63 Z3266 63)⟩,⟨(R u15 Z519 15),Z1349,Z2258,Z3593⟩,⟨(R (R u15 Z749 15) u31 31),Z1535,(R Z2643 u119 119),Z3816⟩,⟨(R u18 Z981 18),Z1868,(R (R Z2906 u119 119) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1046,(R u98 Z1944 98),Z3010⟩,⟨⟨Z380,(R Z4108 u51 51),Z380,Z380⟩,Z1205,(R u98 Z2145 98),Z3339⟩,⟨Z592,(R u32 Z1413 32),Z2342,Z3644⟩,⟨Z821,(R u34 Z1720 34),(R (R Z2726 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨Z176,Z4015,Z176,Z176⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z3091⟩,⟨⟨(R u1 Z417 1),Z4136,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1251 57),(R u123 Z2210 123),Z3491⟩,⟨(R u15 Z632 15),(R (R Z1471 u31 31) u61 61),Z2459,Z3722⟩,⟨(R u82 Z901 82),Z1778,Z2778,Z3900⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4036,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1121 82),Z2043,(R Z3200 u61 61)⟩,⟨⟨Z455,(R Z4156 u51 51),Z455,Z455⟩,(R u82 Z1319 82),Z2241,Z3546⟩,⟨(R Z720 u110 110),Z1506,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z949,(R u98 Z1826 98),Z2872,Z3924⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z4059 u51 51),(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1179 u95 95) u119 119),Z2064,(R u63 Z3270 63)⟩,⟨(R u15 Z529 15),(R (R Z1366 u31 31) u59 59),Z2265,Z3602⟩,⟨(R u15 Z779 15),(R Z1547 u96 96),(R Z2670 u51 51),Z3827⟩,⟨(R u82 Z998 82),(R u109 Z1886 109),(R Z2911 u128 128),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R Z1901 u97 97),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z329,Z4079,Z329,Z329⟩,Z1186,(R u109 Z2097 109),Z3317⟩,⟨Z546,Z1394,Z2270,Z3617⟩,⟨(R u15 Z786 15),(R u32 Z1623 32),Z2690,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,(R Z1979 u55 55),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z392,Z4115,Z392,Z392⟩,Z1218,(R u98 Z2163 98),Z3445⟩,⟨Z612,Z1436,(R Z2354 u45 45),Z3670⟩,⟨Z830,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4022,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),Z2019,(R u123 Z3100 123)⟩,⟨⟨(R u1 Z426 1),(R Z4142 u51 51),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,Z2224,Z3500⟩,⟨(R u109 Z653 109),Z1490,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3746⟩,⟨(R u82 Z909 82),Z1791,Z2787,Z3909⟩⟩,⟨⟨⟨Z275,Z4043,Z275,Z275⟩,Z1141,Z2051,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,(R u82 Z1329 82),Z2250,Z3575⟩,⟨(R u15 Z729 15),(R u32 Z1514 32),(R u123 Z2622 123),Z3799⟩,⟨Z962,(R u98 Z1837 98),(R Z2883 u55 55),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u34 Z1916 34),(R u57 Z2966 57)⟩,⟨⟨Z336,Z4095,Z336,Z336⟩,(R u32 Z1191 32),(R u34 Z2119 34),Z3325⟩,⟨(R Z560 u79 79),(R u32 Z1401 32),(R u109 Z2320 109),Z3632⟩,⟨(R u32 Z793 32),(R u32 (R Z1630 u31 31) 32),Z2697,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u51 51),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,(R Z1984 u55 55),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,(R Z1234 u96 96),Z2185,Z3462⟩,⟨Z616,Z1447,(R u63 Z2399 63),Z3688⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2756,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4027,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z2028,Z3111⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),Z2230,Z3524⟩,⟨(R Z665 u79 79),(R (R Z1497 u95 95) u125 125),Z2488,Z3759⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2799,Z3914⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2055,(R u63 Z3235 63)⟩,⟨(R u15 Z513 15),Z1337,Z2255,Z3582⟩,⟨(R (R u15 Z745 15) u31 31),Z1532,Z2630,Z3805⟩,⟨Z970,(R u98 Z1841 98),Z2898,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u98 Z1937 98),Z3003⟩,⟨⟨(R Z348 u79 79),Z4105,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u32 Z1199 32),(R u34 Z2131 34),Z3333⟩,⟨Z565,(R u32 Z1407 32),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3639⟩,⟨Z814,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨Z172,Z4010,Z172,Z172⟩,Z1074,(R (R Z2005 u111 111) u119 119),Z3086⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,(R u57 Z1242 57),(R Z2196 u59 59),Z3467⟩,⟨(R u15 Z620 15),Z1464,Z2450,Z3706⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1769 u51 51),Z2767,Z3895⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),Z2040,Z3197⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),Z2236,Z3540⟩,⟨Z700,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨(R Z940 u51 51),(R u34 Z1810 34),Z2805,Z3921⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4056,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1167,Z2059,(R u63 Z3267 63)⟩,⟨Z522,Z1355,Z2259,Z3594⟩,⟨(R (R u15 Z750 15) u31 31),Z1536,Z2647,Z3817⟩,⟨(R u18 Z983 18),(R Z1874 u45 45),(R (R Z2907 u119 119) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3994,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1048,(R u98 Z1950 98),(R Z3012 u121 121)⟩,⟨⟨Z382,Z4109,Z382,Z382⟩,Z1211,(R u98 Z2151 98),Z3341⟩,⟨Z594,Z1418,Z2343,Z3649⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 (R Z1729 u2 2) 34),Z2736,Z3866⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4137,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1254 57),Z2211,Z3493⟩,⟨(R Z643 u45 45),(R (R Z1473 u31 31) u61 61),Z2460,Z3724⟩,⟨(R u82 Z902 82),Z1779,Z2779,Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4038,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,Z2044,(R Z3201 u61 61)⟩,⟨⟨Z486,(R Z4157 u51 51),Z486,Z486⟩,(R u82 Z1322 82),Z2242,Z3553⟩,⟨(R Z721 u110 110),Z1509,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨Z950,(R u98 Z1827 98),Z2875,Z3928⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4060,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1180 u95 95) u119 119),(R u57 Z2067 57),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u15 Z530 15),(R (R Z1367 u31 31) u59 59),Z2266,Z3613⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z1548 u96 96),(R Z2671 u51 51),Z3828⟩,⟨(R u82 Z1000 82),(R u109 Z1892 109),(R u57 Z2920 57),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
