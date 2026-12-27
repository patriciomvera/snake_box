import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 90119) (lf 1515657) (lf 972895731106496662) (lf 3326245)) (node (lf 87420906365067) (lf 3691405331) (lf 139103053652125) (lf 3490145)) (node (lf 47832447049751) (lf 56630151012359) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 12550627467) (lf 53331750412361) (lf 2007252) (lf 131953073193006))) (node (node (lf 11208417415) (lf 129205167055019) (lf 53332287234073) (lf 3359031)) (node (lf 114908697043081) (lf 1396146124410372118) (lf 106390194929469984315408416) (lf 3539307)) (node (lf 118208171532423) (lf 14027399367) (lf 59930564993069) (lf 131951596797976)) (node (lf 17044242358287) (lf 1080987069898653896) (lf 14020102025498824900700) (lf 12483076154))) (node (node (lf 2885902347) (lf 1360112928808026126) (lf 14832787611) (lf 3178821)) (node (lf 12013707411) (lf 1531963) (lf 958565) (lf 3252619)) (node (lf 101715094462613) (lf 13758980235) (lf 16040943791) (lf 10603487262)) (node (lf 53328528793625) (lf 6241820755) (lf 3162371) (lf 16107044942))) (node (node (lf 112710479126669) (lf 11879702673) (lf 12839492372788570325020) (lf 3490127)) (node (lf 116558702772373) (lf 581699) (lf 9076870067985174806694) (lf 3408255)) (node (lf 32437673615379) (lf 15906513101) (lf 1085498367650955440) (lf 639011)) (node (lf 10847144907794593103878) (lf 48934106587159) (lf 3375377) (lf 16912449637)))) (node (node (node (lf 1204363) (lf 1400875) (lf 1777753) (lf 3260715)) (node (lf 96217938911367) (lf 12215279762) (lf 6510338079) (lf 3309923)) (node (lf 87421443301523) (lf 98531217821732469624815622) (lf 129207851638955) (lf 86871619387416)) (node (lf 10477894764999764770828) (lf 62127843434513) (lf 135805122822326) (lf 12214452278))) (node (node (lf 84122371432583) (lf 128655344124075) (lf 119311441764505) (lf 3506487)) (node (lf 936845489248256140) (lf 1107986675685179542) (lf 15101296856) (lf 3285391)) (node (lf 7896026202252887867526) (lf 15638077641) (lf 110016824881924623227781164) (lf 95667980976156)) (node (lf 10551960966121102950414) (lf 1080987069898621072) (lf 16980484317) (lf 138550948364346))) (node (node (lf 10403029131) (lf 131403384971407) (lf 120960373571738) (lf 3293509)) (node (lf 14161207443) (lf 1414162721943142426) (lf 57731273252903) (lf 3449251)) (node (lf 828746454143238280) (lf 1679437) (lf 62129722695761) (lf 10603749406)) (node (lf 53328528777233) (lf 7852499029) (lf 3227907) (lf 126458199326806))) (node (node (lf 25839664226315) (lf 132503030849681) (lf 15101304989) (lf 3293523)) (node (lf 47830433718291) (lf 630857) (lf 7047274569) (lf 3539327)) (node (lf 87421711769739) (lf 44535523139655) (lf 203417436569682) (lf 15704342563)) (node (lf 15503646887) (lf 47834326425623) (lf 3490073) (lf 131957099724906)))) (node (node (node (lf 2617368583) (lf 32438747488267) (lf 6510288983) (lf 3408175)) (node (lf 783713206245908618) (lf 11363716797751741530132) (lf 1843297) (lf 3457383)) (node (lf 118208171548823) (lf 117661167575174) (lf 1071986469458493610) (lf 102264782405656)) (node (lf 10537312397) (lf 62128917192721) (lf 7852466233) (lf 126456051843126))) (node (node (lf 10268844169) (lf 7315234859) (lf 123709622493337) (lf 3359035)) (node (lf 1812127763) (lf 3825655861) (lf 1859683) (lf 3457393)) (node (lf 31338296188951) (lf 8560262142083443769480) (lf 139104396091597) (lf 10469621788)) (node (lf 10671571094) (lf 5839151123) (lf 2023663) (lf 15704342595))) (node (node (lf 13624270987) (lf 1071953480082833550) (lf 1810525) (lf 3260743)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 1612345298024710182) (lf 3219847)) (node (lf 972878684850667656) (lf 6241787981) (lf 13577380161132188991536) (lf 10604027934)) (node (lf 417827) (lf 14295916693) (lf 3350935) (lf 15033213024))) (node (node (lf 43433863553039) (lf 16174686353) (lf 14832738461) (lf 3490135)) (node (lf 30238247673863) (lf 1745101) (lf 16175145191) (lf 9663963152)) (node (lf 10537361547) (lf 12322848423588720623686) (lf 2007157) (lf 102266258800686)) (node (lf 1035927981531652230) (lf 12617996332616565440534) (lf 3408159) (lf 1035927981531652230)))) (node (node (node (lf 9597689991) (lf 90067113590792198824411146) (lf 6510288981) (lf 3522863)) (node (lf 82209907429036952849072136) (lf 30239992635415) (lf 106390194929471084095537232) (lf 3342697)) (node (lf 100615985488019) (lf 5973286983) (lf 68727060930667) (lf 123155503644696)) (node (lf 1302559) (lf 132506252353737) (lf 1693423836420833336) (lf 12482797626))) (node (node (lf 1138699) (lf 25841409253391) (lf 977398781112287384) (lf 3506491)) (node (lf 5570256915) (lf 1515703) (lf 1917155) (lf 3391859)) (node (lf 48932092846103) (lf 58829174300683) (lf 16175194347) (lf 126454307012636)) (node (lf 18144022470681) (lf 14430134419) (lf 8658067553) (lf 15033172046))) (node (node (lf 7453250302387237781643) (lf 62125695688749) (lf 53332555702301) (lf 3244363)) (node (lf 117108525670547) (lf 2072733) (lf 9076870068535266394278) (lf 3441021)) (node (lf 17044376608779) (lf 14832738507) (lf 132507057660081) (lf 138549069316126)) (node (lf 30239724199943) (lf 14832803989) (lf 3514795) (lf 138553498501216))) (node (node (lf 25840603750407) (lf 3959857203) (lf 139103322218701) (lf 3318163)) (node (lf 47830836371475) (lf 56630151028807) (lf 58830516477995) (lf 9664315408)) (node (lf 102815008776331) (lf 12322848423038629232654) (lf 8389566517) (lf 123156980039726)) (node (lf 1908903) (lf 119311441649815) (lf 3522847) (lf 1908903))))) (node (node (node (node (lf 9518817198302440800262) (lf 1908921) (lf 1108004270019068054) (lf 3211559)) (node (lf 87420906365063) (lf 3959840787) (lf 9298167940976408625308) (lf 3514795)) (node (lf 47832446984199) (lf 56630687883271) (lf 131407546245323) (lf 131951059927056)) (node (lf 1286173) (lf 62127843434569) (lf 16577781975) (lf 138550143057966))) (node (node (lf 13355901063) (lf 129204361715851) (lf 6510288921) (lf 3408183)) (node (lf 114910844559501) (lf 828762948696850582) (lf 123709890961617) (lf 3178861)) (node (lf 118209782210711) (lf 14564270279) (lf 68727060930637) (lf 138548666662936)) (node (lf 10551681742394114621454) (lf 1008921229187940496) (lf 1711438235534524524) (lf 126456320278586))) (node (node (lf 5033385995) (lf 97318524510375) (lf 14832722075) (lf 3195205)) (node (lf 14161191059) (lf 172627285393450) (lf 1892455) (lf 3375481)) (node (lf 119307280507029) (lf 129206375243915) (lf 16040911023) (lf 95668115193886)) (node (lf 53328528793617) (lf 7852433491) (lf 3187075) (lf 16912449614))) (node (node (lf 112159850864778) (lf 16174686383) (lf 15101305045) (lf 3539279)) (node (lf 1237015) (lf 614467) (lf 1908841) (lf 3441023)) (node (lf 32437673615371) (lf 14027432077) (lf 1085497268139327664) (lf 14362001443)) (node (lf 11745419399) (lf 52232775720983) (lf 3522833) (lf 128658296356966)))) (node (node (node (lf 9799024774) (lf 32438747504683) (lf 53332287348821) (lf 3309867)) (node (lf 6420178585566483398790) (lf 12483715218) (lf 6376054863) (lf 3342691)) (node (lf 118207768879251) (lf 127008023060679) (lf 1071986469458690250) (lf 10200834072)) (node (lf 10478164982626875818004) (lf 62128917192781) (lf 8658001977) (lf 117659958689846))) (node (node (lf 9731907719) (lf 128654538793098) (lf 123709622509769) (lf 3522871)) (node (lf 936845489248256136) (lf 1107986125593821334) (lf 15101296848) (lf 3375473)) (node (lf 7896026205551422750854) (lf 14027399305) (lf 139104396091627) (lf 100066027552796)) (node (lf 10551960965571011592206) (lf 1728595) (lf 139104597410012) (lf 639043))) (node (node (lf 13624254603) (lf 792729753094504590) (lf 14765670554) (lf 3342661)) (node (lf 12013756563) (lf 12550824107) (lf 1612345848116297798) (lf 3473785)) (node (lf 972861642219094152) (lf 5436448843) (lf 62129722695729) (lf 10603839518)) (node (lf 53328528744465) (lf 14564368595) (lf 3285391) (lf 128657222615126))) (node (node (lf 43431850270727) (lf 1450129) (lf 16980353237) (lf 3342675)) (node (lf 17044108140551) (lf 11953940565911115726914) (lf 7584161865) (lf 83572547584016)) (node (lf 102815008792731) (lf 44535523139599) (lf 203417436569650) (lf 16107044899)) (node (lf 127005875364007) (lf 12617996333166656897094) (lf 3244315) (lf 138554169589866)))) (node (node (node (lf 4764852231) (lf 58827831894059) (lf 53332287348761) (lf 3440943)) (node (lf 783713206245908614) (lf 1499191) (lf 53332555800657) (lf 3178857)) (node (lf 100615582834823) (lf 126457260597382) (lf 1062978719843958954) (lf 10201096216)) (node (lf 121506572181645) (lf 132506252353741) (lf 8657903673) (lf 128655075131446))) (node (node (lf 110511187435657) (lf 7315267629) (lf 123709622395033) (lf 3391803)) (node (lf 3422740499) (lf 3825655833) (lf 7181492323) (lf 3482023)) (node (lf 48930482233367) (lf 1663051) (lf 131957302051020) (lf 117658213859356)) (node (lf 10671571086) (lf 12470386349580669698066) (lf 2015470) (lf 16107044931))) (node (node (lf 11476885643) (lf 1071952929991475342) (lf 68725987057749) (lf 3293511)) (node (lf 1220629) (lf 1532061) (lf 135805324288167) (lf 3375485)) (node (lf 972878684850651272) (lf 7315529805) (lf 13577380161132188794928) (lf 126454441230366)) (node (lf 811043) (lf 14832836821) (lf 3416479) (lf 126458870415456))) (node (node (lf 25840603750411) (lf 1466419) (lf 16980353181) (lf 3539287)) (node (lf 47830433718279) (lf 14228750536) (lf 15638257865) (lf 95667175669776)) (node (lf 12550643867) (lf 100948774286038799349235726) (lf 1024117) (lf 11677491246)) (node (lf 1450151) (lf 119311441748167) (lf 3440927) (lf 1450151)))) (node (node (node (lf 10134610055) (lf 90068884478223274941366282) (lf 53332287332377) (lf 3178801)) (node (lf 114908697059469) (lf 1396146674501828646) (lf 106390194929471084095537184) (lf 3359083)) (node (lf 118208171532435) (lf 7047028807) (lf 62129722712109) (lf 10201374744)) (node (lf 18144022454287) (lf 123709085524113) (lf 1693423835615526968) (lf 12482887738))) (node (node (lf 1812062219) (lf 1360113478899417126) (lf 1008925627905540248) (lf 3522875)) (node (lf 5570453523) (lf 12416639129) (lf 827491) (lf 3424627)) (node (lf 48932092846089) (lf 12175202411205714526218) (lf 16175194343) (lf 128653330300956)) (node (lf 18144022470673) (lf 117661972979858) (lf 1056881) (lf 827470))) (node (node (lf 15944059559947) (lf 62125695688721) (lf 68725987057693) (lf 3342667)) (node (lf 117108525703317) (lf 16912957596) (lf 8781695141208057757862) (lf 3539325)) (node (lf 32437673631771) (lf 15906480331) (lf 1085498367919587536) (lf 11677319203)) (node (lf 56628540203047) (lf 1761367) (lf 3547567) (lf 15435874405))) (node (node (lf 43432789794823) (lf 3557187603) (lf 123709890863261) (lf 3375457)) (node (lf 47832446984211) (lf 43435608825863) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 10671579275) (lf 1712209) (lf 8389566549) (lf 11677769774)) (node (lf 1515697) (lf 135804116164807) (lf 3178789) (lf 1515697))))) (node (node (node (node (lf 1138823) (lf 1908873) (lf 1108004270018969750) (lf 3309863)) (node (lf 96217938927759) (lf 102816619585683) (lf 6510338135) (lf 3539297)) (node (lf 84023517438318590189256710) (lf 98530627489893313900199942) (lf 130307900137643) (lf 138548129792016)) (node (lf 51129505521691) (lf 62128917192783) (lf 16577781943) (lf 102266795671606))) (node (node (lf 13356032135) (lf 129205167022219) (lf 5973286937) (lf 3424567)) (node (lf 792713258540826760) (lf 1107986675685277862) (lf 123709823844560) (lf 3244397)) (node (lf 118209782145159) (lf 15638012103) (lf 68727060930605) (lf 86871887822876)) (node (lf 10551960966121102983190) (lf 1080978823225868432) (lf 1711438235534524508) (lf 128655343566906))) (node (node (lf 5033517067) (lf 97318524510351) (lf 14161633435) (lf 3227973)) (node (lf 10403111059) (lf 172627285393434) (lf 57731273482311) (lf 3408249)) (node (lf 101715094462601) (lf 15772246155) (lf 1080995317913796782) (lf 100066161770526)) (node (lf 18143888220177) (lf 6241853525) (lf 3195139) (lf 123159664394326))) (node (node (lf 112160656171146) (lf 11879702673) (lf 15101305037) (lf 3162451)) (node (lf 17044108140563) (lf 680003) (lf 7584161895) (lf 3473791)) (node (lf 10404224881745549475850) (lf 15906611405) (lf 7852548179) (lf 15033172003)) (node (lf 15503581351) (lf 48934106488855) (lf 3211543) (lf 131956831289446)))) (node (node (node (lf 1105927) (lf 58827026571307) (lf 5973401685) (lf 3326251)) (node (lf 711647915559436422) (lf 3825639475) (lf 6376054815) (lf 3359079)) (node (lf 87421443301511) (lf 118210990497927) (lf 1071986469458690218) (lf 95667712540696)) (node (lf 10537361557) (lf 62127843418129) (lf 7852597337) (lf 123157516910646))) (node (node (lf 110510650499207) (lf 128655344099466) (lf 123709622509721) (lf 3178809)) (node (lf 936845489248239752) (lf 1515577) (lf 15101264080) (lf 3408241)) (node (lf 1253401) (lf 15638143177) (lf 132507057873101) (lf 102265050841116)) (node (lf 87421577519247) (lf 5839167571) (lf 1056863) (lf 14362001475))) (node (node (lf 10403045515) (lf 1071953480082866342) (lf 14765605018) (lf 3162439)) (node (lf 14161240211) (lf 12550824091) (lf 1612345848116297766) (lf 3539321)) (node (lf 972878684850667668) (lf 6241755211) (lf 70926084186193) (lf 117658348077086)) (node (lf 319523) (lf 14832804051) (lf 3293443) (lf 131955757547606))) (node (node (lf 25840603766799) (lf 1974449) (lf 14832803997) (lf 3359063)) (node (lf 30238650343447) (lf 1679561) (lf 13282160193960349040712) (lf 85771570872336)) (node (lf 10671595675) (lf 44535523106831) (lf 203417436438578) (lf 16912449571)) (node (lf 127005338427527) (lf 12617996333166656897046) (lf 3375389) (lf 138554572243056)))) (node (node (node (lf 4764917767) (lf 58827026554891) (lf 5973401673) (lf 3457327)) (node (lf 783713206178758790) (lf 31339772796951) (lf 53332555800609) (lf 3211625)) (node (lf 118207768879239) (lf 1646665) (lf 1071985919098699946) (lf 10201186328)) (node (lf 14832345237) (lf 123709085556881) (lf 1693423836420964440) (lf 131953610063926))) (node (node (lf 13490069641) (lf 1433647) (lf 1008925627905638600) (lf 3440955)) (node (lf 5570224147) (lf 3825639449) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 31337759301641) (lf 58829174317131) (lf 138554371817676) (lf 123155772080156)) (node (lf 10671538318) (lf 14430150867) (lf 1056893) (lf 16912449603))) (node (node (lf 13624369291) (lf 1450033) (lf 53332555767837) (lf 3342663)) (node (lf 29139004497941) (lf 2072763) (lf 131407143297191) (lf 3391869)) (node (lf 1269787) (lf 7315628109) (lf 13577380161131920359472) (lf 128653464518686)) (node (lf 1315106070263595042) (lf 16443449557) (lf 3449251) (lf 128657893703776))) (node (node (lf 43432789794827) (lf 32439284441139) (lf 139103322218709) (lf 3244381)) (node (lf 47832447000599) (lf 1630279) (lf 16175145161) (lf 100065222246416)) (node (lf 102815008776339) (lf 12322848423588720623630) (lf 958549) (lf 11677581358)) (node (lf 1515687) (lf 135804250415315) (lf 3473695) (lf 1515687)))) (node (node (node (lf 11208351879) (lf 90068884532266470469812234) (lf 5973385241) (lf 3391797)) (node (lf 97316511015049) (lf 1396146674501828630) (lf 106390194929471084095471648) (lf 3391851)) (node (lf 118209782145171) (lf 7047094345) (lf 68726792478797) (lf 126454038577176)) (node (lf 52229017165851) (lf 132505178546321) (lf 2072701) (lf 117660227125306))) (node (node (lf 2885804043) (lf 1360113478899417102) (lf 1008925627771322520) (lf 3350935)) (node (lf 10134659219) (lf 12416639129) (lf 860261) (lf 3473779)) (node (lf 84628054252200188107210772) (lf 12175328511995280900106) (lf 16175194287) (lf 131951865233436)) (node (lf 53328528793629) (lf 1744981) (lf 1056865) (lf 15435874382))) (node (node (lf 24740957921293) (lf 1369155862660481040) (lf 68725718556701) (lf 3359055)) (node (lf 116558434312338) (lf 1515697) (lf 9076843046387410583718) (lf 3359103)) (node (lf 32437539397651) (lf 13758980237) (lf 1085498367919587504) (lf 12214255651)) (node (lf 56628003266567) (lf 52232775721043) (lf 3383707) (lf 15704342629))) (node (node (lf 43433863667727) (lf 32439284424723) (lf 139103322218653) (lf 3408225)) (node (lf 30238650327047) (lf 56630687948871) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 12550660251) (lf 53331750412365) (lf 8389566517) (lf 126455514972206)) (node (lf 1450121) (lf 135804116164759) (lf 3195173) (lf 1450121))))) (node (node (node (node (lf 1204359) (lf 1044936280432230536) (lf 1108003719927611542) (lf 3195179)) (node (lf 96217938911371) (lf 12483739827) (lf 6510338127) (lf 3162467)) (node (lf 84023517546404981246148614) (lf 98531217785703672605851654) (lf 131407411765419) (lf 85772107743256)) (node (lf 51129237069845) (lf 53331750412305) (lf 16577650871) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 102266259726474) (lf 123709622509781) (lf 3473719)) (node (lf 7674638247921714299016) (lf 1107986675685277846) (lf 123709823844560) (lf 3342701)) (node (lf 6715326495144419672198) (lf 14564335817) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 10551960966121102983182) (lf 1080987069898653840) (lf 1711438235534458972) (lf 131953878499386))) (node (node (lf 9597722763) (lf 131403519221931) (lf 14765670602) (lf 3260741)) (node (lf 12013723795) (lf 172627285327898) (lf 57731273482279) (lf 3424633)) (node (lf 119309428007063) (lf 128656552321162) (lf 1974385) (lf 102265185058846)) (node (lf 53328528777241) (lf 7852466261) (lf 3219847) (lf 14362124374))) (node (node (lf 1171471) (lf 16174686383) (lf 16980386013) (lf 3277139)) (node (lf 30238247673875) (lf 811075) (lf 62129454243913) (lf 3506559)) (node (lf 87421711769747) (lf 14832738445) (lf 7852417075) (lf 15435874339)) (node (lf 12282290311) (lf 52232641470487) (lf 3277079) (lf 138553901154406)))) (node (node (node (lf 1543626759) (lf 58827831877675) (lf 53332287348809) (lf 3359023)) (node (lf 783705509597364358) (lf 7852204085) (lf 6375989279) (lf 3424615)) (node (lf 100615985504407) (lf 127008023044231) (lf 8781713157805590528170) (lf 100065759117336)) (node (lf 121506572230805) (lf 62128917192777) (lf 7852597305) (lf 12214640694))) (node (node (lf 10268778631) (lf 3288703019) (lf 119311441666201) (lf 3211577)) (node (lf 1204243) (lf 31339772813337) (lf 123709823844560) (lf 3441009)) (node (lf 31337759301653) (lf 15638012041) (lf 139104127639757) (lf 10469531676)) (node (lf 87421510402190) (lf 5704933395) (lf 25636634718) (lf 15033172035))) (node (node (lf 11476787339) (lf 1071953480082866318) (lf 14094516378) (lf 3211591)) (node (lf 14161436819) (lf 12550758555) (lf 1612345848116068390) (lf 3187075)) (node (lf 7969822186296669536392) (lf 7315497035) (lf 13577380161132188991568) (lf 123155906297886)) (node (lf 352291) (lf 16443416787) (lf 3326211) (lf 138552827412566))) (node (node (lf 43432789811215) (lf 16174686353) (lf 16980353229) (lf 3424599)) (node (lf 47830836387863) (lf 1745097) (lf 132506789404873) (lf 86871082516496)) (node (lf 10537361555) (lf 43435743043599) (lf 203416228479026) (lf 100067235512366)) (node (lf 127005875298439) (lf 12617996333166656798742) (lf 3359007) (lf 127005875298439)))) (node (node (node (lf 4765048839) (lf 58827831861259) (lf 5973401625) (lf 3506479)) (node (lf 82208726765350394861289480) (lf 31339772698647) (lf 53332555735073) (lf 3309929)) (node (lf 118209782161559) (lf 5436416071) (lf 1941613) (lf 117657945423896)) (node (lf 990878240020267148) (lf 132505178579089) (lf 1693423836420964408) (lf 138550679928886))) (node (node (lf 13490135177) (lf 26941189349415) (lf 1008925627905638552) (lf 3473723)) (node (lf 3422773267) (lf 1405154423445291032) (lf 1884387) (lf 3359091)) (node (lf 48929945346057) (lf 58829040082955) (lf 138554573168844) (lf 10469810204)) (node (lf 87421510402190) (lf 14295916691) (lf 8658067569) (lf 14362001486))) (node (node (lf 13624500363) (lf 26941189365777) (lf 68725987057741) (lf 3162443)) (node (lf 86321931657363) (lf 16980074653) (lf 9076870068535266394310) (lf 3416479)) (node (lf 17044376608787) (lf 14027432139) (lf 132507057856689) (lf 131951999451166)) (node (lf 1368103) (lf 14564368533) (lf 3482023) (lf 131956428636256))) (node (node (lf 43433863536651) (lf 3691421747) (lf 123709890928797) (lf 3342685)) (node (lf 30238650327059) (lf 47834058006599) (lf 1925227) (lf 102264245534736)) (node (lf 10671579283) (lf 12322848423588720590862) (lf 958517) (lf 117659421818926)) (node (lf 1368201) (lf 119311441748119) (lf 3490079) (lf 1368201)))) (node (node (node (lf 13355835527) (lf 102816082649227) (lf 6510288969) (lf 3424565)) (node (lf 114910844559503) (lf 1396146674501730326) (lf 106390194929471083827036192) (lf 3457387)) (node (lf 100615985488007) (lf 7047159881) (lf 68726792478765) (lf 128653061865496)) (node (lf 18144022421519) (lf 132506252353681) (lf 68727329366109) (lf 123157785346106))) (node (node (lf 5033287691) (lf 1360113478899384334) (lf 14832787659) (lf 3547567)) (node (lf 10403094675) (lf 1515673) (lf 893029) (lf 3539315)) (node (lf 84122774184073) (lf 15772262603) (lf 16040943847) (lf 138548935098396)) (node (lf 18144022437905) (lf 5973385299) (lf 8657969249) (lf 15704342606))) (node (node (lf 112710479093899) (lf 1450159) (lf 68725718491165) (lf 3457359)) (node (lf 116558702747794) (lf 1507504) (lf 9076870068535266164902) (lf 3383707)) (node (lf 32437539397643) (lf 14832771277) (lf 1085498367919390896) (lf 12482723875)) (node (lf 56628540137479) (lf 48934106587207) (lf 3244303) (lf 16107044965))) (node (node (lf 81605370723237347941498886) (lf 3959873587) (lf 139103053717661) (lf 3440993)) (node (lf 47830836371463) (lf 47834057990151) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 12550627475) (lf 62127843434573) (lf 16913440980) (lf 128654538260526)) (node (lf 1908913) (lf 1108004270019068102) (lf 3309861) (lf 1908913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbe37e825b0ef1 0x1fc61c2848706e1 0x1fce0e681d30999 0x8f23fac32705e5) (w 0x1b7c34647f780da 0x1fe636f85ee8d1b 0x1f4a3fdc6c90c25 0x108c38e47fd89ca)) (q (w 0x1f5c21187208fff 0x1ffe3ff87d29003 0xbca401c6c90d8d 0x1b7c3074805885e) (w 0x1b1c364867e900f 0x1652404c49f0cff 0x1fe433d480b89ca 0x1b742d7480d8352))) (q (q (w 0x1b7c361480f8bba 0x175436385989023 0x204e36f867a8d8f 0x19ec40ac6df0db9) (w 0x206624f88178b5e 0x1bfa40dc6df0c61 0x1bba40ec7e50722 0x1a4240fc7570722)) (q (w 0x208e26888218bae 0x16bc40ac8150d85 0x20464088620904b 0x6c413c0510015) (w 0x20ae1ab87f49053 0x1b74416c6df0d55 0x20c62d78555105f 0x1a92419c5db0bf1)))) (q (q (q (w 0xbac29386450d82 0x20d611082528a4f 0x1aaa41bc1db0475 0x1b9c2d74839900e) (w 0x16bc2ed86e89077 0x1acc2fa45f98bf2 0x8843a3483d8c2a 0x454202483f8e86)) (q (w 0x210e109823c9083 0x1012422c123036d 0x1012423c321064e 0x6a226ac5b309aa) (w 0x156a424c1c101da 0xf2c415484b8a56 0x112c426c4a90956 0x2146233884f889a))) (q (q (w 0x214e36a86d70cf9 0x6c242ac5830b65 0x4440da48578222 0x43c088878a90b3) (w 0x4440a5485b8362 0x21c005485d885a 0x1774369485f8ede 0x218e16c875890c3)) (q (w 0x197a340c6830d01 0xddc372865f8d66 0x9b416f48658b5e 0x21a61cc84ac90cf) (w 0x1892330c6830cc1 0x1b5c319486b8baa 0x192a437c5f110db 0x21c630082eb0ba2))))) (q (q (q (q (w 0xbca371c6e30b5d 0x2012439c47908ea 0x175c30a48058852 0x1eda43bc23f10eb) (w 0x1f1243cc7b9090a 0x21e443dc4870916 0x21fe0d8811110fb 0x1eda440c2ad053d)) (q (w 0x1d32441c74b091a 0x220e441848f0916 0x5dc442c17b0015 0x222636f8620910f) (w 0x18a2445c587054d 0x17dc14f888d8bb2 0x12ac4158446911f 0x1b24337489188ce))) (q (q (w 0xfbc449c5f30cdf 0x19b636f866c912b 0x20b42f748978d86 0x21ac2f945ef8aaa) (w 0x16041b085aa905b 0x1acc372489985e6 0x18562d786151137 0x43c0a4489d847e)) (q (w 0x176c30c489f8576 0x228623782f28c33 0x1e2a451c27f0541 0x1b52452c78d0822) (w 0x17642fb48a78dae 0x22a623182f28bb3 0xbaa455c25f0eed 0x174430048ad8c82)))) (q (q (q (w 0x1ae42b645d183aa 0x4240d846018ba6 0x1d3a458c175115f 0x1e72459c48d090a) (w 0x100a45ac79f090a 0x21c3ba48b78772 0x22ee43686229173 0x9fc45ec2a1058a)) (q (w 0x230613f82c4917f 0x464461c1770361 0x231e233844a918b 0x21ca32ec6df0cb9) (w 0x16d43ac48c98732 0x1e5c46487949197 0x23362de874e9193 0x1892467c5bd0f19))) (q (q (w 0x234611f87fb8ff6 0x2f41ec819501bd 0x54c0a884a911a7 0x2fc0c680de91ab) (w 0x227c46a81b107ae 0x1d0a46ac2bb021e 0x137a46bc775091e 0x133a0f5c1eb0a86)) (q (w 0x63c06f48d989ca 0x1d320c7c0bf07b2 0x22ce45987c50912 0x1f5246dc4b30ea9) (w 0x11c40cb48dd8966 0x23862de87d291bf 0x1e8c3a9815b0e71 0x1b9e34186e691c7)))))) (q (q (q (q (q (w 0x17e40d445f78bee 0x16ec2de87d68bf3 0xc9c196856091cb 0x1ac62eb86b091cf) (w 0x14da474c4110eed 0x1b7c34d48eb86c2 0x2212477c6c311db 0x6cc478c10d0212)) (q (w 0x84c16348f3836a 0x5540be879f11eb 0x23e624287b891ef 0xeac20048fb8916) (w 0x1b2435d48fd85ea 0x14d2480c63511ff 0x240e2b0855d06c2 0x165c27187fd0fae))) (q (q (w 0x15ac35b85dd0d86 0x1f4c25985ad0b62 0x24163ec85730faa 0x76c3eb82670ef1) (w 0x188c2cb829b0ffa 0x1ae42ee85d30d86 0x16b42b589050d6e 0x15cc3ea87d30966)) (q (w 0x15743eb49078fb2 0x24262d885170a32 0x15842ae835f0a69 0xeac3fe87d7088e) (w 0x13ec2b485970666 0x174c34d86b70d8a 0x168c36986d50bba 0x16c416e82031212)))) (q (q (q (w 0x1f543e984b30b5a 0xab42c187d90ae6 0x165a16ec8fb0f8a 0x14643fe84fd11de) (w 0x1b7c35b469b8b5a 0x242628b855c8dbf 0x113c485c359068d 0x15cc2d2490d8896)) (q (w 0x24461da82f2921f 0x244e35c86d70c45 0x15ac2d288610d6d 0x1d2a430c5ad04fe) (w 0xb7448ac489090e 0x246622d8860922f 0x1b0a48dc6c30b35 0x13c485491d9036))) (q (q (w 0x5f4168844f0896 0x9cc13f83ab0f36 0x1c52485c56b0ad2 0x1b0c2cc8423057e) (w 0x12cc48586b70bba 0x160c3c487bd0ae6 0x16b43db87bf0b0e 0xb7424388fb055a)) (q (w 0x5f40d9490b922e 0x15ac13f879b123f 0x166436185dd0d6e 0x12cc47987150846) (w 0x160c3c487bd0ae6 0x16b43db87bf0b0e 0x2a490c487055a 0x249609089238236))))) (q (q (q (q (w 0x245c47d890b1241 0x48444248fb85ba 0x22160da81b3018a 0x1f0a461c11b1185) (w 0xb7616e848711f6 0x23ee12087fb0535 0x23ea485c7fb0481 0xb4248bc27f0426)) (q (w 0x13c11549218456 0x1b3c2e0492785a2 0x75400185fb1253 0x24b610682151257) (w 0x1b0c10384e30b2d 0x183c3eb85dd04da 0x7449682410d36 0x5fc005800d0032))) (q (q (w 0x1e7c2b98927009a 0x12cc48b828104ee 0x16b43d787d10fb2 0x8d4261806705ba) (w 0x166234dc27303a2 0xbac20d892f8aea 0x41410a8501066e 0x19042e285e70006)) (q (w 0x19442e185c70b96 0x54182864d0c9e 0x134425e82e10636 0x1894347829f099a) (w 0x174c2ea86c30d3a 0x183c30886130bba 0x122424284870b5a 0x5f43a541058966)))) (q (q (q (w 0x1224243879b05a2 0x171e243879a866f 0x4141208209066d 0x74403389170502) (w 0x1efa082c69b04e6 0x172e3ea8337890e 0x108c2cc4105820a 0x95426189048bcf)) (q (w 0x18942ea8613047e 0x193603381050536 0x170c2fd857703a9 0x13041e183b30cca) (w 0x12cc2b7856b05ca 0x5f41688289015e 0x188c2e986b90526 0x8fc1178209039e))) (q (q (w 0x184c120864d090a 0x41414d86250baa 0xcdc10985c700ce 0x18942ea86130482) (w 0x193403381050536 0x236c2b9856a815f 0x193424480af0eb2 0xa6c31185d30d72)) (q (w 0x1b5c35c40af820a 0x1d3c24787b8820b 0x2432326c915066f 0x2c0bb86518772) (w 0x21ec043869b8112 0x1dd2482c7b90ef2 0x6c234dc8b90d36 0x1a6c43c48b98236))))))) (q (q (q (q (q (q (w 0x24c63268905090e 0x1b7c36140af815e 0x15ac489829c9267 0x2bc0ed8930926b) (w 0x16641f1829c815f 0x17742e986c30c46 0xf8e2d686b70d72 0xf7414e88110b31)) (q (w 0x16b41f1856d07ce 0xf8e43d87b887bb 0xf9e05787d30b06 0x1ade24284870f6d) (w 0x1adc35cc5830f79 0x38c0d84931890e 0x2bc49883e6926f 0xf9e2b987ce815f))) (q (q (w 0x2bc498c5870f11 0x84c1204939890e 0x121449c87b69277 0x161c1f14939890e) (w 0x2bc49c878d127b 0x24e608c81b0815f 0xa8249fc2b30e31 0x23da4a0c56b1226)) (q (w 0x8fc30885d30c66 0x76c16f81b104aa 0x1e3403389050222 0x1f542c187d30b0e) (w 0x1e341598719066e 0x2bc16e83e30b0e 0x1a6e34d874a91ef 0x250e2448487046a)))) (q (q (q (w 0x2fc16f809d0291 0x1c24045800b0216 0x5dc005408b809a 0x22e026808b013b) (w 0x5b42e389190e61 0x5222e3c48702fa 0xf5c06f4919831a 0x24644a2c14902a2)) (q (w 0x6400d85c70e12 0x122416e808b000e 0xa4c26185891286 0x22e47b80af0566) (w 0x1d2c16ec87f0e29 0x21fe40281508b8f 0x1224243808b0b8d 0x12cc05782b311ee))) (q (q (w 0x22e47b84870f86 0x121c04586b90f6d 0x1f0a045c8f7090a 0x15cc3ac40af8ae6) (w 0x1efc057808a8b8f 0x1eda045c8f7090e 0x121404586b99262 0xa045c8f7090e)) (q (w 0x1b622e0c5c30b82 0x169415984230d8e 0x170e3e785ad07ce 0x94a363c16d0365) (w 0x6cc45948f7845a 0x76c45f49198116 0x24c645386ac917f 0x23cc38b845b0b85))))) (q (q (q (q (w 0x170e36387330f9e 0x1ddc4a1c2670ac1 0x84c1bd87cd09c6 0xb1c250880b0b2a) (w 0x174c318867d0d8a 0x169436986d50bba 0x16143e485730846 0x5f445a85c30f16)) (q (w 0x116c0e3891902aa 0x1f3c47987170e66 0x16b42d887c50f96 0x128604588b30d8e) (w 0x9fc2b982b307b9 0x19f62b9856c8b87 0x204614f88110b35 0x128643d88f90941))) (q (q (w 0x22ce31986d70c21 0xa7245ac3cd0905 0x16c447b48f384fe 0x1e34243878891f3) (w 0x1f0c24387d89233 0x25260be844a928f 0x76c02b82530ee9 0xa7c005844f03ae)) (q (w 0x38c090811b07fa 0x5f42ee81b70c42 0x21842cc879b0d86 0x12cc22d82b30846) (w 0x1efc3de87310e2a 0x160c2d685b1090e 0x15c22748618ae6 0x48408d83fd0016)))) (q (q (q (w 0x5f4168894b836e 0x241c139827f0f3e 0x216443087190566 0x22c48c89470d8e) (w 0x22e25085830b0e 0x1024402893f0b31 0x21860ed829e8943 0x22c48a808b066d)) (q (w 0x241e13f82c88117 0x18ea49fc1db0481 0x116c2d245db8bb6 0x1f0c2b9863b8b5a) (w 0x245424386c70e62 0x253631885dd0da6 0x245424382b305b9 0x245424382dc929f))) (q (q (w 0xb742b985e685bb 0x1b0c2d6894f128e 0x1dd216ec6310bba 0xb740bb800b0112) (w 0x2454243894d009e 0x9040ed87bc85bb 0x824243858305ba 0x19c31985d30c22)) (q (w 0x121c43c42dd929a 0x179e15985e690f3 0x248a16ec2dd10f1 0x245402781b10036) (w 0x252e48a88799296 0x1eda4a6c0c90775 0xb7448381551296 0xb761048485090e)))))) (q (q (q (q (q (w 0x252e48a88b90d6d 0x21e648a88790d6d 0x121c43c817d0f35 0x121c35c82dd122a) (w 0x76c26842dd890a 0x252c41481b08d73 0x1adc2c184b70a2a 0x22c2d882dd122a)) (q (w 0x14541a28925036e 0x16c416e8583096e 0xb7648a86b70116 0x20a6162881b0da5) (w 0x1e6c398827f0c76 0xb740aa817d02da 0x161c48c89470ae6 0xb7648a84870d6e))) (q (q (w 0x1e7a31dc45b0b41 0x1ade139827f05a2 0x1284200801f1109 0x111c19f87b910f6) (w 0x16942b684510756 0x175436186d30d76 0xb1431886350bba 0x1f6404585ad04fe)) (q (w 0x145c2d144a185ba 0x21e616e893c8d77 0x5ec005812107c5 0x128243dc2dd02ee) (w 0x21e43c6887b0ae6 0x5dc0bd879f0016 0x55416e87d902fa 0x6c2250c2dd066e)))) (q (q (q (w 0x123c3a78879924a 0x21ee16e84a10f72 0x245602780510a29 0x16c42c184b710f6) (w 0x15cc1ee487b8116 0x21ec1f143dd84fe 0xff44a6487b85ba 0xcde16e8336927b)) (q (w 0x113c22683cd1279 0x128443d8337036e 0xd1449283e2927b 0x21ec19b81b7127a) (w 0x22e04582dd0942 0xb761c8825b0aa9 0x21e219bc4e50b35 0x14321f1c87d068a))) (q (q (w 0x1fbc10487d70a56 0x1754309823f0482 0x1de40ed829b0c4a 0x1c62250c08b0b62) (w 0x128420082b3100a 0x19c0418089003e 0x24942c187d3096e 0x5dc0058445067e)) (q (w 0x5f43cf827f00aa 0x161c3c6864d07c6 0x15c42d544a190fa 0x21f425088848bab) (w 0x18cc48344a18c9a 0x21e60fe81508c4b 0x2c38a801910fd 0x246419f81770566))))) (q (q (q (q (w 0x21f42c38925036a 0x121c32683e300aa 0x1f0243dc2ad0942 0x14342cd852b09ca) (w 0x18842ee82270d86 0x10040ed84090536 0x9fc044801f0eea 0x5f40bb879b0016)) (q (w 0x6d448c87bd088a 0x22c2d685b110f6 0x24942c184b70b0e 0xf8c02a84a1090e) (w 0x15521f1c64d10fa 0x22ec14d44a18722 0x21ee29585aa8c43 0x2a43fc2b30e2d))) (q (q (w 0x5f40bb82270112 0x221402789250362 0x160c2d884b70a2a 0x24f613f856e924b) (w 0x14c4a3c04f0365 0x25362c284b69297 0x111c450c46b1141 0x1934492887c929f)) (q (w 0x42c20043e387c6 0x76c48b4925900a 0x15a428b85d4922f 0x249e14489268bab) (w 0x1a7a4a8c17f0895 0x14c12946b38d66 0x16aa47cc5b111f2 0x221432649538b02)))) (q (q (q (w 0x255e28b85aa92ab 0x21f234ec6d70d39 0x424005495592aa 0x9841284959821a) (w 0x25762ed82c292b7 0x136a41cc8390479 0x7dc26d495f83ae 0x1e6c16a808a92c3)) (q (w 0xb543cf4963890e 0x249a045c08b12c6 0x121c3cf49278b0e 0x5f416849638f36) (w 0x258c0be892692cb 0x249e4aa864d07c6 0xf8c2e582130115 0x21f445c864c8117))) (q (q (w 0x18442e9862492c7 0x19340bb89628c4b 0x1f4c24387bc92c7 0x18444b4c93f12cf) (w 0x25ae48386330ba6 0x6c24b6c91712cd 0x2c090896b02aa 0x161c48c858300ce)) (q (w 0x8d43268955124e 0x113c1fe81b0924f 0x2554326804d00a2 0x21f40458963124e) (w 0x199636786648117 0x22c48284870d35 0x19340cc83e310fa 0x1b3c32b408b92aa)))))))) (q (q (q (q (q (q (q (w 0x195e271859a87c7 0x169a34dc5ad066d 0xc8c18949058a32 0x258e2038403124f) (w 0x1a3a4b5c5190aa5 0x1194179468f8d92 0x25c6232844692df 0x112a4b9c3d305e5)) (q (w 0x7fc2af497586b2 0x10ac17949778ab6 0x25ee2008979884e 0x15cc2cc89330ad9) (w 0x144c29f84b692fb 0x2606232897892ff 0x154411d84c709f9 0x175c35586110d3e))) (q (q (w 0x18cc31b85dd0ba6 0x16b428c82c70c62 0x118c4b744c78426 0x15cc20b85988baf) (w 0x260e45d829c8d3f 0x94a2eac5d509f5 0xd1422749858446 0x262641c8552930f)) (q (w 0x262e15581f5054d 0x260a4c6c25505bd 0x260e109890704fe 0xbac00189290c81) (w 0x1e6c15989828c83 0x1e2438a87bf0eea 0x9d413e892a9253 0x263e44c82da9307)))) (q (q (q (w 0xb6a4c8c39905e5 0x13c144899385a2 0x11a423381b30016 0x6c409183f70952) (w 0x6ca4cac3b9110e 0xc8417949978102 0x118c2d884ad07fe 0x2654232897908ca)) (q (w 0xc9c21382f29333 0x12ac254899b86ae 0x26564ca8999088e 0x5b4220898f0955) (w 0x10ac1e581b102fa 0x6d400f8407080a 0x263e2d889950242 0x2656256835f0951))) (q (q (w 0x266617682f10872 0xf544cec5330b55 0x3140da499f85e6 0x141c4c949a18366) (w 0xd642348467068e 0x324063844f0896 0xd6600481770362 0xbbc255882b0951)) (q (w 0x6c400d800a9327 0xd6402889930886 0x21c643881d49327 0x263c1ac83bb089d) (w 0x26224c9c99305de 0x1464109825b0712 0x14fc29d87cb0f9a 0xaac3c549898b5a))))) (q (q (q (q (w 0x8fc16281db04e6 0x1aac2ee860f0c62 0x96c1c484e50aaa 0x158a307c5b10b5a) (w 0x169c11e851704aa 0x17742e986d30c22 0xcb416386310c66 0x12ac256821308a2)) (q (w 0x14e41cc87cb0bbb 0x183c3e646318b5a 0x1bec4c487c90c62 0x22400e80830eee) (w 0x1edc00587cf0f3a 0x5540338359131e 0x264c0be81ad02f6 0xaac13f87888c1f))) (q (q (w 0x174c31982c504e6 0x1a6a2e9c5b10c22 0x1c541628417123a 0xaac46a82ad04e6) (w 0x1ef40ed87890552 0x8fc10987bf0a7e 0x16c412d85d3047a 0x1e6c0d6815500ce)) (q (w 0x1dd400c801d02fa 0x2c04186f90112 0x174e245817b06b2 0x14e41cc85dd0f7d) (w 0x2243ba85d30f82 0x122c00587c30f36 0x19c1ac85ad0c1e 0x264c0be817b02aa)))) (q (q (q (w 0x12ac19384a88ba7 0x174c307c4670bbb 0x18c61ea85aa8ba7 0xbc41ab83bb088d) (w 0x1a6e25583a50c67 0xd1c48ec3cb088d 0x26261c9853905e6 0xd6400580830d35)) (q (w 0x12a4427817b1312 0x175c4c785d30956 0x122c3e545d38ba6 0x122c37c469b8f7e) (w 0x122c3bb49898df6 0x122c3e049938eea 0xd6431949a38f9a 0x1e2a319c98f0956))) (q (q (w 0x1e743e4811f117e 0x38c0aa848b110e 0x47c2e18788934b 0x1edc3cd87c30e2a) (w 0x264c2d589a50016 0xd1c29f85410a06 0xbcc1e583d5088e 0x12a419389590c66)) (q (w 0x5ec0da83590956 0x263c2e981b302fa 0x1ef429f89288b87 0x1e2413f88bd03b6) (w 0x2c3cd811f021a 0x5f40bd815506b2 0x174c0da80e30366 0xca42564633846a)))))) (q (q (q (q (q (w 0xbcc25c84dd065a 0x269401080230a7e 0x6d42d88633110e 0x263c2e981b302fa) (w 0x18ce2e1846508c6 0x20a62d3827f1051 0x1e7408f85190f16 0x16b424588870f9e)) (q (w 0x20a43c4492982aa 0x1e6c3e1811f0a32 0x268c34d89290016 0x18cc4c9853d0a82) (w 0x5f42e1845108ce 0x6cc0da815502f6 0x16b44c783590ba6 0xd601a82f286b3))) (q (q (w 0xe922e1c0c90251 0x201442045d38a56 0x101c19184028c67 0x1dbc03686f49053) (w 0xd7c1b380a69253 0x25d64ba844e86cf 0x263e24680ef0349 0x16624d2c3950955)) (q (w 0x15cc40ac5af102a 0x26a640b849a934f 0xd1a4d5c583096d 0x26b6225844700aa) (w 0xb424d7c3650a69 0x14260be844f0a12 0x13ea4d8c26d0ab9 0x10c417949b38a32)))) (q (q (q (w 0x138c2b049b58866 0x26461c98990936f 0x6924dcc9af0ab5 0x20242cd49bb82b6) (w 0x1c1a404c4e50846 0x69a4dec6eb0376 0x17de03e85af0bee 0x19c24dfc52f0a15)) (q (w 0x20b414e488d911a 0x224c0d449c1834a 0xe142a7489387da 0x40444a81a49387) (w 0x27161c0849e912b 0x19c24e3c26b05bd 0x1b9e1f785af0dce 0x26a24e4c6e10b5d))) (q (q (w 0xaf415449cb88b6 0x1b5c37042bd83ce 0x168436ac5af0daa 0x192e32582ea8dc3) (w 0x168a4e6c20105bd 0x226c34849cf8da6 0x1e0427284cb0b5e 0x1b7440984988d23)) (q (w 0x19c634186708dbb 0x1ba2373c1010dcd 0x16bc16488138bb6 0x274616a87709137) (w 0x1ba4315c63f0c55 0x6ca4e9c5af053a 0xacc4e949d580a2 0x8c20149d781ea))))) (q (q (q (q (w 0x194054402387fe 0x276e15682de93b3 0x15844eec20305bd 0x1d0a4efc5b104da) (w 0x18ac15049e18222 0x8c18983fe93c7 0x279e20483fe93cb 0x692412c8251015)) (q (w 0xd8425249e98202 0x20bc2d749eb86ca 0x27b627284ca905f 0x1682322c64505d5) (w 0x13822d0c54f1262 0x25c2498c4d703f2 0x19241754971867e 0x27be19f84468c93))) (q (q (w 0x1c32293c2330a4d 0x102421184030216 0x1b7636e85ae93e3 0x113a4f9c2710de5) (w 0x204c2d749f58302 0x27de080829c9027 0x1df24fcc8250f01 0x27e43be46918d22)) (q (w 0x204e40982c493f3 0x1e0a253c37b094d 0xf4c25649fb8b56 0xbf43f849fd8956) (w 0x6c402681b493ff 0x280e03781a69403 0x37a502c06f0de5 0x16140f540c18182)))) (q (q (q (w 0x86e0e7821a83d7 0x13b2405c5bb1015 0xb8418444ed897a 0xcf6171833c8613) (w 0x87219dc2e30675 0x12fc294421d839e 0xece17283b28a53 0x78210cc1cf0431)) (q (w 0xb8418341e1839a 0xc161708304860f 0x212225ac1d30969 0x16f42f348498912) (w 0x261604389848bcf 0x135215ec1130579 0x73c49644d58b06 0x20262de8808925b))) (q (q (w 0xa2e6c5cd0005 0x171400145cf8b9e 0xe2e480028b8b 0x7522e4c5fb03a9) (w 0x17fc0ea45fb8bfa 0x17f630e829083ab 0xbaa148c61f0521 0x191c17545ff8c86)) (q (w 0x187637485ae85d7 0x17f22d7c6e50b5d 0x1b2414845fd8dae 0x17a634185e88523) (w 0x1a1a2f1c63f0bc5 0x1b44303461f8d9e 0x171636885c48c0f 0x17fa2fdc6d10bf5))))))) (q (q (q (q (q (q (w 0x1b0400145ff8da2 0x18fe36086448007 0xbaa304c6a90c11 0x19e432942eb8d52) (w 0x191633c86688c87 0x19222e6c6790b99 0x18f430646478cf2 0x173e31e85ce8c1b)) (q (w 0x12d625d82e70969 0x27a231ec5411309 0x12343734649891a 0x105420686468ca7) (w 0x19a62748870881b 0x248233cc0c91315 0x154a341c009019a 0x225c1f64687905e))) (q (q (w 0x5540d946a98b32 0x1b2629d85b28d83 0x173a367c5350ab5 0x3e60d480ff01f2) (w 0x5a40d98047032d 0xe7c50283748da3 0x2f406e46d786f6 0x269206ec1b1032e)) (q (w 0x173c33546e588f6 0x1ba615988148dcf 0x112a343c5190d0d 0x225e1f681550756) (w 0x692490c357088d 0xdda4c2c83b0bb2 0x16ca035c06b0602 0x1b542d2498b8a7e)))) (q (q (q (w 0x1aa607a86a893d3 0x2702502c25513b5 0x6943a149c184fe 0x28260718404940f) (w 0x2a505c0f507d9 0xacc3544a0d803a 0x3bc0df88928d53 0x173c34c4893882e)) (q (w 0x283e2c285b28d33 0x14ec42a4a118a76 0x285645484a89427 0x6d250bc53f141d) (w 0x23bc4d94a198106 0x23be2b984b31016 0x26250dc17d0899 0xab409a82df04aa))) (q (q (w 0x8c062800a943b 0x44c0a54a1f8806 0x2c13f80290ede 0x44e0b981710ee2) (w 0x112c06280550015 0xed42018023088e 0x20ec33086d69443 0x14fc507876e8daf)) (q (w 0x1ba62b989f90dd2 0x8bc01e80131255 0xdd41b8828304f2 0x19842a982c5058e) (w 0x187441d86ab0bb6 0xb5428b8771101e 0x1dec37487830b56 0x283e3c0875b0ee6))))) (q (q (q (q (w 0x26b4507837b0955 0x55422383330eea 0x6fc4c74a0f8896 0x1dbc13f89d69447) (w 0x289e2048a0e944b 0xbf43be85851449 0x19840be83710ee2 0x1b5c41d87430b66)) (q (w 0x26b429c84ab06f6 0x111c199844b0eea 0x1ddc3868a270daf 0x109c1e5843107aa) (w 0x285645482f3142a 0x2494512c1150015 0x12a42138992924b 0x22a645482f3142a))) (q (q (w 0x2856292852310e1 0x219249bc155126d 0x20bc2a7486585fa 0x28a628c854e944f) (w 0xc1a515c0ef0bf1 0x111a183c5cf0caa 0xb3c1134a2d8666 0x15c42b989fa945f)) (q (w 0x19e6067867893f7 0xaec518c1fd05bd 0x193c1844a3391aa 0x28de0098308946b) (w 0x28e627181d709b1 0x165236ec3850db9 0x12cc2b28a3b89da 0x100a51ec6e31006)))) (q (q (q (w 0x12041794a3f8222 0xafc16f447f88fe 0x1554520c2550903 0x1a9a521c38509ca) (w 0xf4c31846a78ba2 0x28da522c9530c63 0x17fc1ba83710c9e 0x1692523c41f0926)) (q (w 0x15cc4f44a49914e 0x160c27784d69497 0x1ca2526c30b0a76 0x29460e38a4f85b2) (w 0x135a529c4b50ad5 0xc842ad4a558616 0xca42ae4325864a 0x28dc1b84a578abe))) (q (q (w 0xc3c4204a3786ea 0x296613885609083 0xbfc1f7800f06f1 0x2976138855e94b7) (w 0x145c29584ff0efd 0x298629889ac94bf 0x15cc2d14a638a56 0x298c533c78314cb)) (q (w 0x272445384510a2e 0x1b8c33783eb0756 0xd341b84a6385fa 0x14e44d64a6986a2) (w 0x157413783a294d7 0xbbc1788a6b0ab6 0x15c42ca84e312a6 0x27cc2b14a6b8b56)))))) (q (q (q (q (q (w 0x173a4f9c37b070e 0xddc1b8803f001e 0xfac05a89f314db 0x1ddc17e88e907de) (w 0x13a432587730eb6 0x1e0c2b9859509c6 0xf045318a6914d6 0x200c33083eb0756)) (q (w 0xbf4371883b0cde 0x114424887730ef6 0x15824f9c8e90eee 0x1bcc29d827109e2) (w 0x1dbc2c284d694c7 0xfac277829505ea 0x24bc179856d07da 0xef61de85750782))) (q (q (w 0xe1c1bd8a630ef9 0x28443b74a6393e6 0x9c424040fb81f6 0x1c340e486f314df) (w 0xec45364a7194a2 0x18fc17b83eb07de 0x29ce23086750cee 0x1dcc3bd84b9077a)) (q (w 0x19bc3be853b0eb6 0x1984371880311fe 0x29c4298852b0b3a 0xef641d8681093e) (w 0x1a661d886991479 0x67c3a1816d035d 0x1a641f680e3033f 0x297c27d8067007a)))) (q (q (q (w 0xba41a6837514b6 0x1dfc5388729077a 0x151c3ad87730a56 0x272434e86e30cde) (w 0x1a0424f85170cc2 0x1ddc5318a671076 0x272445389f311d2 0xd6c1a343bd8a2e)) (q (w 0x1b8c4018a3a8d33 0x38c033819e947b 0x16ac1e78952833f 0x1a5451e4a5b94d6) (w 0x67c1bb46958bfe 0xe0417b849f07de 0x115c2b987290d2a 0x1dec52d878308b6))) (q (q (w 0x1ddc22884910ee6 0x19bc4f9854711d2 0x1a0433086e31006 0x1e0a34ac3bd1076) (w 0xef434a845314b6 0x114424886e31006 0x14942d143bd91d2 0x12d42b5828d03aa)) (q (w 0x165427586470d12 0x200c47f8573134e 0x1a564e488a70dc6 0x27ce2a7859f0b29) (w 0x1dcc3bd84f70d29 0x14645324a3d8eb6 0x229c51e877f14bf 0x27cc27287811392))))) (q (q (q (q (w 0x1b8c401845708a6 0x1e041c285af0d62 0x7244e386f293e7 0x1e0c1568a4f147b) (w 0x28f415f870c94c7 0x1dec5398a3d838e 0x137a532c75b0ee6 0xa743b7858503d2)) (q (w 0xbd40cf83ed0ace 0xd34534872906ea 0x138c532853f08b2 0x18ac53188150b36) (w 0x1b8c401866f0c3a 0x20ec340849f0cc2 0xef44f98781070a 0xfb2533c77711d2))) (q (q (w 0xdd427d819f0aca 0x11641aa834d0e52 0x19bc531881514ca 0x19844e4869d0dc6) (w 0xe1441d8681093e 0x18fc33a8460833f 0x299c0cf877e8ceb 0xef44f987810efa)) (q (w 0xfaa0cfc77711d2 0xbf440586910aca 0x23a43bb819f0986 0x1e0437188030cde) (w 0x1614153419f877a 0x15b413982950ede 0x20542b2c2ad01c6 0xf041e483ed13f2)))) (q (q (q (w 0x1b8c33788ff033e 0x67e3bb88e9077a 0x15ac2b480bb0765 0xcfc4028a1e877b) (w 0xf26223844b068a 0x1a46296833f0a15 0x21ec4a983d51441 0x5c400549f38a56)) (q (w 0x27e6223844d0772 0x269c50fc2ad10cd 0x299613882de94c7 0xddc1b8803f0679) (w 0x202c52f869494cf 0x114c2b98a630f02 0x1d6c3b9877b08ae 0x272445386e31006))) (q (q (w 0xc3401680268d2b 0x1d0c44381210106 0x1bcc26881a703ae 0x127c1c3836906d6) (w 0x113433a815514e2 0x13ec2ba8333066a 0x29343be84b30ad2 0xeac1da82f3062a)) (q (w 0x14c43bf84b9135a 0x1dec52d85170a56 0x67c22884910ee6 0x23fc347861d1066) (w 0x272434e86e31006 0x1a543c1883b0d02 0x1e0c51e8a4e805b 0x20ec3408385093e))))))))) (q (q (q (q (q (q (q (q (w 0xb634a802d0f02 0x18ca186c5391095 0xd14179800b0616 0x27e233ac583067e) (w 0x291c2c183331082 0xf6c3b9877b0efa 0x1024211870d0832 0x287c2cb469588a2)) (q (w 0x1a542598a67098a 0x1dec31f86590926 0x115c20f84190ee6 0x131622d87290ae6) (w 0x116c39484570d29 0x161c1d583c88d2b 0xac4146876f0ada 0x165c3bf852503aa))) (q (q (w 0x1a5427284b30a9e 0x1ac41de84c50f02 0x16bc47f88030cc2 0x22b433286e31076) (w 0x1dec22b85730c8e 0xf6c228875b0ee6 0x1c342498419083e 0x293417944c58846)) (q (w 0x27cc4a984b90a62 0x418446958b06 0x193c32c833d14ce 0x107c2ff863f148e) (w 0x27e2000c4930832 0x29a439482f50c66 0x19d4000834908b2 0x1dec27b83c90772)))) (q (q (q (w 0x108c38683db0ee6 0x10243be85831442 0x444503400188a2 0x13e444d463381c6) (w 0x261453682830ade 0x221c0c087430ee2 0x101417a830f0016 0xeac1dc81550c66)) (q (w 0x291c1998447089a 0x1d6c3b9877b0c96 0x107c20483db08a2 0x1c3424984950832) (w 0x23fc30e88330846 0x160c41d86610dc6 0x9e410c44958efa 0x8bc2b6860703aa))) (q (q (w 0x16343278643007a 0xdd451b84ff0756 0xd344d6854f0aa6 0x1dfc24a834906aa) (w 0x288434a87810002 0x1d6c3bd877d0b06 0x124c20f840907b6 0x272434e86e311fe)) (q (w 0x16bc358883b0cc2 0x67c01684c50f06 0xd54293400188a2 0x1256272854f0aaa) (w 0xd1427cca2f0895 0x254c285850d079e 0x1e0429c852b10f6 0x1dcc3bd84f7092a))))) (q (q (q (q (w 0x130c25b878308a2 0x75410789d08a4f 0x15dc4fd851709fa 0x191c4568665077a) (w 0x12cc3ad87730ef6 0xd541a684fa8c0f 0x23fc1ed86068c67 0x1dfc4e4869d0dc6)) (q (w 0x149c3bf84b30c66 0x16bc34e86b10002 0x114426287831392 0x124c20c841f033e) (w 0xb5c3b84001805a 0x1dec32585cf042e 0x24ba016c75b0ee6 0x3ec01685750aca))) (q (q (w 0xbfc1b4877d09fe 0xeac1f583ed05fa 0x1dfc53889ad0e52 0x296c28b852b0a62) (w 0xe041be890f0f06 0x1a7445386810932 0x26a433788ff1006 0x124437189c91076)) (q (w 0x436e87810eee 0x11cc5388728805b 0x229c487878301f7 0x1e0401689c91352) (w 0x2962016c0010dba 0x1b8c401859509c6 0x13bc450419f8a76 0x288216bc87b061a)))) (q (q (q (w 0x293445086950852 0x67c2b882d70972 0x67e528870d0b06 0x278216bca6114b5) (w 0x14ac52e4429837a 0x63408944938a72 0x15bc1998729089a 0xee427d8a71100a)) (q (w 0xb5c28b85310756 0x2944386849114b6 0x1dfc25980fb0efe 0x23fc0cf877d0926) (w 0x272434e86e31006 0x44e18583fe81f7 0x1bcc52580fb0f05 0x1a0424c837b070e))) (q (q (w 0x1b743c0883b1352 0x292a016c02d0002 0x7cc26f40fb8002 0x228418584ef14ae) (w 0x14ac29c858313e6 0xc944928400833f 0x254a16bc4f91142 0xd1416b83b5087e)) (q (w 0x12dc285850d067e 0x67e29c852b033e 0x29344508a210d29 0x2ec37342d78b06) (w 0x77c2b4856b077a 0x132c26880390b1a 0x45c17a800b0ede 0x27c420183ff0046)))))) (q (q (q (q (q (w 0x1044204875b0ee6 0x2ee211870d0832 0x172419a852109f5 0x173c2e0864b064b) (w 0x1dbc00582810072 0xc042028117022a 0x16342bb84cb05ea 0xeac1dc85690ade)) (q (w 0x1d6c3b9877b0176 0x1c3420c841f0812 0x86205dc4b30846 0x13ec2808521007a) (w 0xbac1be833506ea 0xef413f86670c12 0x13163b9877b0ad6 0x1702192c3251159))) (q (q (w 0x274c00582810072 0x1dcc071810b022a 0x11044a944f98eb6 0x8ac27d82d10a2e) (w 0x17043b880390672 0x15bc139828104fe 0x13e420083ab076a 0x132c17a8301064a)) (q (w 0x13142c685910aee 0x12cc05d85870ede 0x1a7433082d70efa 0x272441d868f11fe) (w 0x67c3bf84b90dc6 0x10243ad87730ef6 0x23a420c8411083e 0x1e0c01684230e1a)))) (q (q (q (w 0xc2c45040bb81f6 0x3ee2c183ff0792 0x153c17984e314a9 0x160c28585170a5e) (w 0x10a4202419f8a7e 0x2284239830b0e52 0x16342a7851712a6 0x19d40cf84b10ad2)) (q (w 0x3ec1d583b9076a 0x108c38684090b06 0x290c3be40fb91d2 0x292c3c180fb033f) (w 0x23fc01684230e1a 0x12742d786b10dc6 0xe14000883b0d02 0x28b207dc0bb0f02))) (q (q (w 0xbd418587f11142 0x274216bc58307fe 0xc9608b876f04fe 0xccc4fc8a3d0e51) (w 0xc3c18587f11142 0x16442b643c985ea 0x45c192876f13a6 0xeac1e4840501c6)) (q (w 0x23a4204858305ae 0x23fc01684230e1a 0x1a0424e86610dc6 0x24143c183851076) (w 0x272445380fb0efe 0x67c00080bb0f02 0x1ac401684230e1a 0x605d87810b5e))))) (q (q (q (q (w 0x1132016c17d0361 0x3ee0c080bb868a 0x262a0a7c0c1029d 0xc3c202419f8b06) (w 0xa2416842d78b06 0xc9c196830c864b 0x113406683ba861b 0x119419f8971065b)) (q (w 0x1b5c38643c985e2 0xbbc4c884a50866 0x13164da84a88853 0x22a42148a0f0e1a) (w 0x13e600087790eee 0x168a290c0cb054d 0x12d4344840d0a46 0xdc417e83df0ad2))) (q (q (w 0x1dcc3bd8409094e 0x229c33084f90ae6 0x1b8c4e4883b11fe 0x111c19984290f02) (w 0x1de445484f70eee 0x11444f4440d8002 0x213c3bc44298ae6 0x129e1dd80cd0002)) (q (w 0xbbc2bf8429081a 0x43bc83c91152 0x2644255440d8f06 0x43bc82f10853) (w 0x26b417784a689f3 0x43bc84f91152 0x13e628c85a2894f 0x229c2b984a70f02)))) (q (q (q (w 0x1692253c77f1392 0x15cc253852388a2 0x1e0c20689c9114e 0x129e28b8562881b) (w 0x1a0a293c6e90efd 0x234c0a94565819e 0x109c254457f82a2 0x13bc36745918852)) (q (w 0x15b2303c2ed0a76 0x1032304c44b0756 0x119400087790b22 0x190e00087791152) (w 0x1034321842b10d1 0x149a321c0010ef2 0x10b438685a30a32 0x1e042b984a90812))) (q (q (w 0x1132293c9c9114e 0x149c20646598666 0x190c3c180010ef2 0x15cc4e488a70a46) (w 0xbc44a9440d8f06 0x12ac454852786c2 0x1de420684670bba 0xd1c22640018002)) (q (w 0xeec00480cd081b 0x2f406f4643935a 0xbca33ac15102a6 0x14da236c47108da) (w 0x1a0e285847186ca 0xb5a34ac5390b65 0x205c24e46cf8242 0x299c1f188ac8daf))))))) (q (q (q (q (q (q (w 0x1ba60b681b08dcf 0x116c24e88530b4d 0xeac19985d48de7 0xaaa2eac44b089a) (w 0x47c0f787298516 0x1d6e1d584468e87 0x1dce1e9835f0fe9 0x111a3bdc52d0ab5)) (q (w 0x4dc0d4432d865a 0xcfc4df41378132 0x1dfe23384a88efb 0x1fd637188ff0ad1) (w 0x2106196882b0955 0x157a3bdc9910ef5 0x3b40d2484b86f6 0xd941ad844690a7))) (q (q (w 0x22a61af82f290f7 0xcb2469c3851451 0x104c50548e98796 0x69c0ac80f8924b) (w 0x15e413b856a925f 0xbcc29789528af3 0xc343188434937f 0x19fc24d44358a56)) (q (w 0x17fe2ff864e8cff 0x6a24e8c5670539 0x32c22549e18202 0xc3431882f28197) (w 0xd6c29a430d8a56 0x13c44d849e992ee 0x27c6208849e9363 0x254a4f9c2170a01)))) (q (q (q (w 0x14ca4fcc2f10a62 0x6ba4fdc5ab06c2 0x21cc4df41af82ce 0x281e23384aa937f) (w 0xb1a000c0010ee9 0xf2c4d64a0b8bb6 0x14c429582f3141f 0x28a62de80009443)) (q (w 0x28862338a211489 0x1de42da8a070f05 0x1e02517c0011452 0x28bc1938a210b76) (w 0x28a43bc85b50f06 0x118c25447818002 0x1e0a514c9911443 0x1de43c085b50efe))) (q (q (w 0x6ca000c0010b7a 0x1e06040877f82f6 0x15ee2be857b1429 0x10123c1c35d00c5) (w 0x4443874a2f885a 0x28f611082d0946f 0x12444528423146d 0x290e2758a14946f)) (q (w 0x1e2a523c22505a1 0x42408d870f0826 0x5840b185ce949f 0x11ec23b82f294a3) (w 0x296e0be844e94ab 0x93252ec5730ad1 0x5541634a6184ce 0x134e269824c94c7))))) (q (q (q (q (w 0x6ca4b7c3d312dd 0x145c4254a6b82d6 0x113c11083469097 0x2a536c2d112ea) (w 0x10ea538c17902ea 0x120221bc43705de 0x160c452443b84d6 0x81610280ac94e7)) (q (w 0x1e2253ac1e50499 0x18c0cb4a77870a 0x29ee12d823c94f3 0x16ca1e7c3cf0b01) (w 0x72439245818116 0x29fe450844a94fb 0x15aa540c1d7047d 0x18645404a8384fe))) (q (q (w 0x2a1628b85529503 0x244e2b48913053d 0x138427181d71021 0xf4c22544d789ae) (w 0x202c4998568950f 0x2a2630c823c9267 0x20e64b582131071 0x2a543ca8705e5)) (q (w 0xf344544a8b818e 0x168a454c44f089a 0x230c0054a8d8a3e 0x25540438089151f) (w 0x258a548c87d0c9a 0x87c1924a938772 0x2a5e443864c952b 0x16ca543c975150d)))) (q (q (q (w 0x9fc14d4a998a7a 0x2a7645982c69537 0x14541d584b11279 0x18841624a9f889e) (w 0xaae15589188c43 0x2a7c0ed853f0fa5 0x1de440386df047e 0xe2454248079522)) (q (w 0x14e425b87d70a26 0x1aac2d985ad0a7e 0x201e3dc808b100e 0x8f4459c8b30585) (w 0x201c2e58213150b 0x1ade35b8a910ef2 0x14ec156896d0b95 0x1f5c2d982df0a72))) (q (q (w 0x1de404582550fde 0x20448c80671522 0x2c02783250f3e 0x48c08d89550242) (w 0x1adc326887d0362 0x20437e83250f3e 0x46c0058051009e 0x6c409189190242)) (q (w 0x19344aa806710fa 0xa2c48b82aa8d6f 0xb7c29d82ad12ce 0x9543f787d70b66) (w 0x5dc0338a910ef2 0x74041817d0f3e 0x1adc0d6808b152e 0xaaa403c64d12aa)))))) (q (q (q (q (q (w 0x21b4164890704e6 0x84c403823d0c22 0x5540338a910ef2 0x2a5c00e817d0f3e) (w 0x255435b81ad0116 0x189411e42ab8c9a 0x1fbc0ed823e8c4b 0x14e429f87d712ce)) (q (w 0x14523bcca910ef2 0x12c43bc8807844e 0x18d443a88ff0ade 0x246413f82c50c6e) (w 0x111415587d50e52 0x7400f84070756 0x2a5c0d6879f0106 0x5540be817b02ee))) (q (q (w 0x21f44aa80670d6e 0xaae3268a910116 0x76c49f87fb0541 0x1f0412d8a848d6f) (w 0x84c35b89670a76 0xaac2438a910eea 0x76c46882a08d6f 0x14fc3e0896704b6)) (q (w 0x9fc35b85cb0a72 0x13c37c83250f36 0x24643ba800b0102 0x113c064887d0246) (w 0x19c15584871522 0x19340d8801b01c6 0x14449187b68d6f 0x19340d8801b0d6e)))) (q (q (q (w 0x1ade1558487090a 0x96c0ed88770c6d 0x14fc3e08967058a 0x1be454887750a72) (w 0x25a23bcc2ab090e 0x18dc3e088750a76 0x84c312890704b6 0x246413f87790b96)) (q (w 0x20c00e86f90e52 0x22c3ba8a970f36 0x19c15584871522 0x6b40bb817d02aa) (w 0x22e2c0864d0d6e 0x25520d6c9230e2d 0xa2c153408b8116 0x24aa155c72903ea))) (q (q (w 0x12cc2b4458183ba 0x172e12d86f68ad3 0x143a326c5170a21 0x17fc182450f896e) (w 0x186411d45ff85c2 0xb9c25d892a8d6f 0x1dd62a285b28e53 0x249a3bcc539100d)) (q (w 0x1fee2038403003e 0xcfc22683650a25 0x21f6459824090ef 0x101c201830b150d) (w 0x5dc06481b69167 0x5b4239844c91a3 0x47c08c800a920f 0x11341e683ba922f))))) (q (q (q (q (w 0x4a2491c9f51233 0x113a493c0050012 0x47c54549199232 0x1f4a49fc2a9054a) (w 0x434005495583b6 0x25a61bd89b692cf 0x25b610984b309f9 0x24aa4dbc1690365)) (q (w 0x15aa02dc05b00ba 0xd6c28a405d8966 0x1f437749f58a1a 0x1b437c4a8780e2) (w 0xdda548ca870e96 0xe242aa4a9785fa 0x2a8603e85f8953f 0xfb24aac9550f19))) (q (q (w 0x11942264aa38202 0x56c3984aa5867e 0x1cf2553c79b0e96 0x2aa63d3875702b6) (w 0xdd2555c45b0935 0x16fc4e14aad870a 0x27d429b850c9387 0x25764ae861c955f)) (q (w 0x864558c5cd0c15 0x2ace04481b48433 0x5dc4574ab5821a 0x9340268a0c956f) (w 0x87c0054a0d849e 0x2aee29e824c9573 0x166255ec3b90801 0x7d4126467f8cfe)))) (q (q (q (w 0x2240db4abf83f6 0x137429f84b89583 0x7d41254ac389be 0xe443e04ac583f6) (w 0x108c3834ac7870e 0x2b2e4c885609593 0x6c2566c5430b65 0x2b460918acf910e)) (q (w 0x22e2569c52b0ab9 0x14c1164ad582ce 0x22e256bc1b3158a 0x48456048b982ea) (w 0x2b04328800a9583 0x2b06110821f02fa 0x137a56cc35b12f1 0x15c00544df8a7e))) (q (q (w 0x2b762b9870495b7 0x1e4256fc2fd0f11 0xd8c0324ae18966 0x2512571c0a50156) (w 0x5224a2c10d005e 0x3244864ae583fa 0x20d2574c1b115cf 0x136c2c448358a82)) (q (w 0xd8c2554aeb8972 0x18c6318843895db 0x18c2574c00915d1 0x6c2318c4a90bba) (w 0x10242544aef818e 0x8844814af188a2 0xbca579cabb0a7a 0x9421cac3950736)))))))) (q (q (q (q (q (q (q (w 0x168a010c01b0042 0x5c42264af58b6e 0xbb41d44af7868a 0xe1424e43a7874e) (w 0x944027822c8753 0x7ec0fa8abf15f3 0x2bf6272855095f7 0x181e17789910c0d)) (q (w 0xbca57fc9910949 0x14645134b01873a 0x84c27e4a278b6e 0x1aa620b86a89607) (w 0x2c162da85bd0fb1 0x208e25988230b5d 0x1c5a583c4170e21 0xe92584c70f0b0e))) (q (q (w 0x105c38c4b0b810a 0x108c38b4b0d8822 0x108c3844b0f8f8a 0x2c4e15c82de9623) (w 0x15042d94b1584be 0xbbc17883a4962f 0x2c3e5868b0e9633 0x1c7a58dc6ab0a9d)) (q (w 0x93258ec7d50826 0x31c1454b1f809e 0x1d32590c2a9054a 0x942591c5870822) (w 0x26d44344b1f963e 0xe7c5484b2585da 0x2ca608d81b6964f 0x112a429c1b910a5)))) (q (q (q (w 0x29dc3ca4b2b88a2 0x2cbe0258064965b 0x12b2598c469109d 0x1f43c44b3392f2) (w 0x122c4c0878a966b 0xd640454b378116 0x12e025878286b3 0x29ca348c5390d21)) (q (w 0x14ec4d847838b0a 0x25ae2db896a9363 0x293a269c5b109a5 0x16d44874a4f8232) (w 0x24162db8904921f 0x29d2539c48d1545 0x43450c4a758a86 0x2b4e29c8ad29547))) (q (q (w 0x2501c48f1405 0x12344f04b398116 0x1ca60e9872893c3 0x1d0a1d4c5bf0751) (w 0x16fc4694743800e 0x8660e7821891a7 0x2092574c17715d1 0x16d44d348258b76)) (q (w 0x16862db85a0934f 0x224a36ec5bf0db9 0x14e43bd4893891a 0x285625f8a148ef7) (w 0x15ea521c4bd1485 0x7342c0457b897e 0x19a625e86688b03 0x287207cc48d01f1))))) (q (q (q (q (w 0x140494a1d8262 0x121449240918122 0x24962438aac8127 0x1d0a1d4c4870751) (w 0x2454a47438b0a 0x25160038944952b 0x1bca36ec4870db9 0x16dc41c46f38b72)) (q (w 0x12562dd84949073 0xbf41c3807106ed 0x6f439f4485890a 0x17dc3b84aad8fb2) (w 0x150456b45f78e8e 0x150c42a477184a2 0x2cf625984cc9677 0x2cfe3e183870e09))) (q (q (w 0x2d0637683870e61 0x8b628280570459 0xccc2b783ab0891 0x2be657c824c9687) (w 0x9425a2c2fd099d 0xa8a5a3c06703ae 0x2d26003801b0516 0x28325a5c1671271)) (q (w 0x16145664b4d80a6 0x2d46199844e969f 0x17ee2fd862f056d 0x24e2317c4e50fcd) (w 0x26da08cc1190a42 0x221c4224521810e 0x26de08e8a92908b 0x6c2549c451121d)))) (q (q (q (w 0x7a45904b53821e 0x142c02b822696ab 0x187c5294b578a1a 0x7cc5904a538b92) (w 0x1ab4453890496b3 0xe243dc46ad92d6 0x13943f14b5b8dfa 0x2d7e043877e96bb)) (q (w 0x222a1e7c3cf1359 0x139454f488b822e 0x2d8e2b987ec96c3 0x27b25b2c25f05bd) (w 0x13942cb4b678966 0x5640ab85ce96d3 0x2db607585ce96d7 0x14425b7c1730899))) (q (q (w 0x2dc6199897f92fe 0x100c203832312e5 0x7400d82a88647 0x2dce2a0851492e7) (w 0x2caa5bac25b0ddd 0x7a41544b778756 0x292a5bdc58516f3 0x2df622d8a4b8b6a)) (q (w 0x28325bfc25f14e9 0xbf43a54a0d82fe 0x116c0458a4a9703 0x1c9416a87590e9e) (w 0x7f42bf4b8385a6 0x2dfa5c2c2df0952 0x10542ca4b878442 0x10562da8a151486)))))) (q (q (q (q (q (w 0xacc20b80f51021 0x2e26256808a9023 0x22c5c5c4651665 0x5ec4ea844e971b) (w 0x1c5c4bd8121035a 0x27561ac85b292f7 0x25ec22081b107fa 0xbcc190848f0e12)) (q (w 0x1c5c045846508c6 0x25e45c487150916 0x122c38b808b08ca 0x4840d6497b8e2a) (w 0x76c3c441ad87b6 0x16c45304b8f8f7a 0x2e4643984a894c3 0x75c126c2090499))) (q (q (w 0x40407687169727 0x1e141098792972b 0x2e660718402972f 0x1baa5cdc5bd0dad) (w 0x20625cec1c9038e 0x3bc3c54b9f8b7a 0x1c725d0cb950e1e 0x1bf25d1c1db01da)) (q (w 0x18725d2c1bf0382 0x1f440646b78d6e 0x123c2fb4ba78752 0x16dc2d745f78e8e) (w 0x214e0ad88529753 0xa825d5c01b0361 0x7525d6c0b104fa 0x28925d7c4c1051e)))) (q (q (q (w 0x76c3f14a258216 0x8fc42187931763 0x2ed628c8b029767 0x10b4399847b1369) (w 0x16dc1c48686976f 0x1e2c5d089c09773 0x78e0f182509383 0x1d325ddc06d034d)) (q (w 0x114c3234bbd80da 0x6cc0b4800a977f 0x115c229864a9783 0x14561a285149787) (w 0x2efa4e2c41f1389 0xf9c2d14bbf88ae 0x2f1e15885d0978b 0x163e2a8858f0b45))) (q (q (w 0x6ca5e4c167115d 0x1acc27e4bcb810a 0x2f3e2e78bc2979b 0x1cca5e8c3e71049) (w 0x2f4e169890508b6 0x265a5eac07d034d 0x19941de4bd782d2 0x2f6e0b185c097b3)) (q (w 0x2ea25eec15b0e65 0x157a5efc519179a 0x282c30e4be1873e 0x242627189089417) (w 0x11de25484770729 0x2f8e37289b5095a 0x132a5f2c0530015 0x4240d74be786d2))))) (q (q (q (q (w 0x116c1c386d6835f 0x2adc0054be98e66 0x2fb6044808717d7 0x2fbe07181d70541) (w 0x314127802117c9 0x2fc6598873297cb 0x12025f9c15502b6 0x183410d4bf584be)) (q (w 0x115c18f85250c96 0x15542a982c3078a 0x176c40c86d712d6 0x18741c881630d62) (w 0x22c3e288131752 0x86e2db87c70f5a 0x86c5f988831025 0x9943e686fb0b6e))) (q (q (w 0x9fc11a825504ce 0x86e3ce878b0e9a 0xa8403381d70495 0x82438b8ba11092) (w 0x18ac2ed82c317ea 0x1f142dc861d1066 0x18363c5827f0116 0x2fcc44185b51025)) (q (w 0x1d3413f821b0c1a 0x274a10dc79d0f16 0x21b416285b5033a 0x12045d088f30c46) (w 0x97c16f82ad04fe 0x1e743c5874d0436 0x86e5f681b2833b 0x1f140458b0f173d)))) (q (q (q (w 0xe4422d86d68c1b 0x2fb62db808b0f8a 0x86e55a88870435 0x18363e283870c19) (w 0x18c05e8469032d 0x183405ec9990362 0x1bec3db800b02ce 0x2c7c12880850112)) (q (w 0x167416d82df03ea 0x2fde0ce825f0902 0x2fe6409893713a5 0xd6429e87cd0b6e) (w 0xb7c1568bf717f7 0x6743ce878b04fe 0x2f43e24bf784be 0x1bec00581cb02ce))) (q (q (w 0x2c7c12880850112 0xb6c38b82df03ea 0x97c0ce859d0902 0xab413f8bfb17ee) (w 0x1e743c5825f05be 0x3f42e040bd833a 0x2fde2788ad2833b 0x2aea5fdca571141)) (q (w 0x26d25fec20903ae 0x5543044bff86c2 0x18264e48813020a 0x30063c5827f0f39) (w 0x2052601c395095d 0x6ca602c08b161e 0xe525f2c1b517ca 0x301e25484ab0862))))))) (q (q (q (q (q (q (w 0x6cc225801b0b85 0x204a2e1c1550362 0x302e3c58c0984fe 0x80c29e8ad315f5) (w 0x2f416c87ce981b 0x56c2de8c0a981f 0x22c3e28c0f0e66 0x303416f4c0b8f3a)) (q (w 0x304605e87cf181f 0x21437d860d0f6d 0x183616f8be5057e 0x1f243db83851011) (w 0x30443e6860d0a86 0x1c5c0e382b30116 0x302c3a6878b0902 0x1f3c16c873304be))) (q (q (w 0x2702306c7c5017a 0x1ccc0dc879d02b6 0x120438b82b305b2 0x1e2c12f80bd0f9e) (w 0x2da24e0c74d1106 0x2c2c3b84be58b76 0x12040fa8c0d1332 0x270416f85dd0956)) (q (w 0x97c05e87cf0c1a 0x1dc4233860c8ee3 0x1b1a05ec0bd0f9e 0x2eb4409460d80ce) (w 0x9f630e862b04fa 0x157c473836505e5 0x270623189908ee3 0x2c2e12081a10541)))) (q (q (q (w 0x9fc52584510c11 0x2eb60b08bda8c13 0x260a0cec0f70339 0x260e105821103b2) (w 0xf9c3e785b50c11 0x18263c5879d1106 0x22c0aa8b2b1495 0x4142b688c10756)) (q (w 0xf9c13f89c910da 0x16e4045879d0f16 0x25725edc7cf0f8a 0x281414f4c0b8426) (w 0x19c0718c11847e 0xa72609c1b30362 0x19c11f4c15855a 0xb7c0718880982f))) (q (q (w 0x8ec0338255036a 0x21b453148818482 0x220403386230366 0x25aa440c2130482) (w 0x5546094a6384b6 0x76c30e88130c56 0x24dc1504c1993aa 0x184c436886b1182)) (q (w 0x162460c86118c22 0x1e2c13f84c303b6 0x187e30f84b4926f 0x2e41e086450765) (w 0x12d42b6890f0d12 0x188c4a08105114e 0x5540d88c1301c6 0x6d412a8c168c8b))))) (q (q (q (q (w 0x22f415680e305be 0x1f3c44086450c42 0xb7a322c3e704fe 0x18d412a886b182a) (w 0x2fc2440c2c3150a 0x24d24a0c15502ba 0x172434482b1096a 0x82c4a085c10b9a)) (q (w 0x19c07188810422 0x1eb40aa81b30362 0x220613f87630f8e 0x10244da887f0b31) (w 0x243c22884a90792 0x18d440d88030da6 0x16d43e588811182 0x1664218887e926b))) (q (q (w 0x12ac3e684091322 0x168c22885190952 0x206c40186d3121e 0x9fc10982c30c6a) (w 0x1844322481b8b6a 0x76449a461184fe 0x1e2c49b881b0c22 0x2f6c1f387cf0b6a)) (q (w 0x2f43bb879d0c12 0x184656987cc8c13 0xa7c15984810e2d 0x138c27286108c8b) (w 0x5411f84cf04aa 0x6dc3a644cf801e 0x19c0aa80e30342 0x90412a8645036f)))) (q (q (q (w 0x8ee10982c70476 0x82c15884cf1255 0xb0c14d82a10422 0x76c3b187c70f5a) (w 0x1a3c11d87cb04fe 0x9f443686190c56 0x76c4e4861d0dc6 0x1c5c520823e8477)) (q (w 0x2a6c15082b3036e 0x15dc2b541b784fe 0x9f634481d5096a 0x17340ae82d90e65) (w 0x82c0db81d904fa 0x230460582c30422 0x41430c862b04fe 0x8ec4e4861d10da))) (q (q (w 0x1e743b187c70f5a 0x182405e87770f16 0x6de3e285bd0116 0x173211dc255047d) (w 0x157a267c07900e6 0x2e843a646118a72 0xf4e1e987708c8b 0xa6c2e681db04f9)) (q (w 0x3dc10982110416 0x226c082862b01fa 0x1dc64e4861d13a6 0x2e8440dc26d0901) (w 0x230431a886b053a 0x220c3b885bb0f9a 0x1d8c3c5874d17e6 0x170a3b8c7ad0f8e)))))) (q (q (q (q (w 0x8fc12a848108ce 0x18840aa81b300ce 0x1e2c14d862710ea 0x291243fc7770b87) (w 0x119c25584a917fe 0x18c42e98aea926b 0x7c04184ab0bba 0x80c44384670b66)) (q (w 0x554312825505be 0x38c0da81b100ce 0xb0c31a886b053a 0x1dc41ac89990f16) (w 0x9f407385cc8ba7 0x189643588ff053a 0x22042e6857703a9 0x189431a88c11282))) (q (q (w 0x174c10982110416 0x1d8c3e387ad17f2 0x24d438b87710f16 0x21fc0eb81db03b2) (w 0x174e3bb87710f16 0x82c13e89410b99 0x41416182130422 0x38c14e862310da)) (q (w 0x1f1c3d681550362 0x7c04746318ec6 0x158425c839f09b6 0x14ec16f820317ee) (w 0x844105862490ff 0x21fc12a823d1086 0x19c026881b0e2e 0xa7407181b50362)))) (q (q (w 0x18dc31a887510d6 0x7643e48631058a 0x1eb42e181d703b6 0x1dc43c587630f8e) (w 0x174c2dd87cd0eee 0xacc49a87168b87 0x1e2c3ce8c010b86 0x2f60db8609017a)) (w 0xdbc3971601 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14647012050793696149510),(16,1071953480082710663),(17,1108004270019068039),(22,12550660246),(26,116561923940489),(37,13624279181),(45,2028404384167642876792489273040902),(46,1666395640982986802),(53,100949106390483070995275783),(69,1835103),(72,95668115996815),(73,12618009843415447429145),(78,87421577412742),(87,16912392270),(93,129207381475467),(94,117660227911766),(96,116560246309013),(101,120960373383315),(110,66498742214450520209424524),(124,8296213655892576140887563882840074),(125,129207381745803),(130,3416435),(137,9076838534540707905737),(140,1107986675685122195),(155,389328223416177169592316521737857825644558),(167,534854176828931903333271257224),(199,14832328853),(206,117570471175457090184601610),(207,15772475607),(214,7932816107608877383704),(215,716158662683549838),(219,132505379938449),(234,1819509228529090594),(240,1324114368627269638),(241,1071953480082636935),(245,1044962120432017583),(258,1049453074198962316),(268,163425616307353245215308726278),(269,11745353881),(270,10994736881380184383498),(278,130305752514731),(285,1360184397399375886),(294,1071953480082833451),(318,1000367381292070781084506619938),(328,15532680958410100195348),(341,1107987775196676242),(350,135252212392071),(363,1040450275608019079),(366,111225898279992692725637137),(373,14794739153262386675778),(386,12027664488512367419398),(387,2068998919981883390543564107759622),(388,12027736550504451858438),(390,1139543212648243404),(401,9076793497994342793366),(402,842273197286178962),(406,120960642089162),(411,13872528066311206142008),(413,1486230763086635018),(414,1486246156249423882),(428,16040321119),(435,8154384215269987958920),(458,123709286916241),(467,131956429430928),(468,12987016787981905813536),(473,1522263958689046546),(478,13652112894997371207764),(484,129207717511373),(487,134705879679180),(489,8892402621749917253808),(494,4612113908224703791159),(497,3187019),(499,138552827355222),(518,1053963272775221386),(522,62476251390327747775676329710550679586),(532,132506252443860),(538,9335137998014879834326),(539,123159866687640),(541,1253521),(566,14832697501),(568,138554573168861),(571,1013428677441200273),(575,139103053611165),(576,1441945),(578,100949106403997718168330257),(585,1139543212648169617),(586,500916249433730844048614312445708524388418),(592,111225898279992692725645329),(595,1085495067505197165),(602,194620672491619),(610,123709823746201),(611,2535581007247903430780451618676762),(615,122406174417886809864421391),(617,9113741038131101425834),(618,1040450275608158358),(619,40878588655868441953494042424748990486),(623,9076856557736384053414),(630,1621357445551800392),(636,14020102025498824941675),(644,8670992147220174094495),(647,8781713157805858963626),(650,1071985919098437771),(656,96217939026059),(657,1711489363026616436),(659,139102986576077),(660,13429788193594314162220),(690,1053958323832209555),(692,1666395640982986834),(700,1666400588180938805),(701,37783248910037095853604898),(703,995414277253963912),(704,2089335797133173826439968242941962),(711,940945655755223049760129097776),(712,132506252443863),(720,37783212016548400826384464),(727,28455207006),(736,14351864145614343323654),(738,14499438098204019736582),(739,138549069258782),(740,1747451634491162658),(741,6862837375892594237487),(742,14942159955973048975366),(743,15089733908562725388294),(744,1842027226665943074),(746,111838994896594226715123810),(747,15101305032),(748,3514655),(749,3547451),(750,15101296841),(753,3547409),(755,1693417238075727897),(756,3514649),(759,10589007621190972997680),(763,460566288717062330110697537562),(764,4722789838828884639758),(765,30225248662413102389936152),(766,15385107005820423782420),(767,247614002861602096447494873094),(768,229255959691314),(771,9298244509318174744777),(774,10671595535),(775,16980385993),(776,1085497268340654256),(778,20335034462),(780,3547439),(782,28992077918),(783,213862125977699),(784,2176968032516785356826),(789,3547447),(791,1135033558256984169),(793,1630361895557636173),(797,114852675792886373586575389),(798,1058442130840871051),(799,14647165200672710262850),(800,2028448957264014187361744988487686),(801,1053963273446785228),(802,7896026205551489368087),(803,14942313105852063088706),(804,10551929453568162258970),(805,15052993570294320398402),(806,1071985917487825005),(808,1053960520640651402),(809,4722762847470307696671),(811,1693481561586597944),(812,14765211723),(814,3383631),(815,3481935),(816,3514703),(818,3187027),(820,259998541189180248672323338274),(822,3383639),(823,3449175),(824,3514711),(826,7969948304129068834952),(828,135254091686035),(830,203418040418354),(831,316947712484917913868309037088),(832,3514721),(833,76171182144862937690120394),(835,38690238422652149052342320),(838,3383655),(839,3449191),(840,132506923581645),(842,16510755051),(844,130307833028746),(845,128657222615135),(846,3416427),(847,13872528072907201904665),(851,1643868843061641250),(852,38689906295679433438584857),(854,4612194984015327526960),(856,3481969),(857,3481963),(859,4722789847626051567654),(860,13208332681418425950255),(861,1711498159119638644),(864,10671472667),(867,10671595662),(868,16510755047),(871,1040450275608092807),(872,990879339733221515),(874,25569525854),(875,4722803383716721328160),(878,508960090381549647),(879,3383667),(880,4722929496601989464156),(881,28186771550),(882,123708816728209),(883,454634856505791655805331191643960242651202),(884,10671595670),(889,37782916796577929243131933),(916,3652689537965578338310),(929,1040433780786192519),(941,14765604947),(953,14832836817),(954,1108017465433833646),(956,72846451619420630209118346),(957,8892389116998885998797),(958,1139541563380875469),(959,10671472779),(960,10671497355),(961,1112516116586635318),(1015,8264925050529462878257),(1016,12322934001327489499206),(1017,196819561537571),(1018,576524530555273298),(1019,11142049619144025038865),(1020,3383583),(1021,9076834030390988685455),(1022,1035951067181686880),(1023,1035951069798907993),(1024,1080987066072694873),(1025,3449209),(1026,119311441690777),(1027,71939757254709658328088714),(1028,279805582297442751477300068377),(1029,1693417239149863000),(1030,13023824671998182866958),(1031,27717009502),(1032,4722834905063338852377),(1033,576512433309761562),(1034,576524530286788664),(1035,23690477662),(1036,4722803383716452892704),(1037,1974425),(1038,8855473062466563088465),(1039,8855148803293056737310),(1040,3481959),(1041,4722848424660931493926),(1042,522479686094930008),(1043,111610229284998),(1044,1108003719927636118),(1045,119311240405195),(1046,2547999),(1047,24764219486),(1048,4722875446808451612720),(1049,3547423),(1050,1058448728514674830),(1051,11142297321521979711530),(1052,309519165923712734181814820878),(1053,28723642462),(1054,2482463),(1055,8670739917045080899614),(1056,1013430877001793748),(1057,11142315338119512449038),(1058,968374535870070918),(1059,1108003719860527254),(1060,10551974489564368805902),(1061,1085498363892047953),(1062,123709823803595),(1063,15101296794),(1064,16980385946),(1065,86441664356074460052430873),(1066,15973802199),(1067,118208171557017),(1068,118208171548814),(1069,716157013415608374),(1070,8302003194510626160776),(1071,55011991514685236757053486),(1072,11437445227251558113302),(1073,86871955701790),(1074,38689426680333516856221710),(1075,1974456),(1076,132506252411081),(1077,3449143),(1078,3416379),(1079,2580767),(1080,247613398103517356856889933858),(1081,139103322218696),(1082,3481903),(1083,1058470171004715162),(1084,972878686461304982),(1085,15906521293),(1086,2176941006520437751822),(1089,14362591327),(1090,14429708430),(1091,10671579270),(1092,3383607),(1093,968375087236792473),(1094,2810167),(1095,1292563883072208918),(1096,1139534415347220690),(1097,3210102781039014453262),(1098,232759326963731764560974307354),(1099,103371274567829975963230230),(1100,1139531666232582344),(1101,4722789853673566847002),(1102,4722789847626051534862),(1103,824246153252077704),(1104,16980353224),(1105,1396148323769171990),(1106,1008923976489705526),(1107,3416445),(1108,114912522731674),(1109,117659623145518),(1110,14315123807345938333762),(1111,87421510426771),(1112,102815008759955),(1113,9076838533990616088726),(1114,9298167940976341516444),(1115,1108004270018576531),(1116,118210050646163),(1117,2580791),(1118,2176963526167573512214),(1119,3800295021801906585622),(1120,172627285434394),(1121,14429708435),(1122,12282224787),(1123,139103322128538),(1124,68010231755555856700014646),(1125,138549069357086),(1126,123155906568222),(1127,123157517180982),(1128,116009148244110),(1129,111225787599529900205940815),(1130,1013410532143865992),(1131,95668115595310),(1132,1612350795918393382),(1133,1053929181136314398),(1134,1053965465020031072),(1135,923324245609709708),(1136,126458870636646),(1137,8486340030308973068315),(1138,16107962497),(1139,1085498366644265136),(1140,990911229396148426),(1141,138554573168849),(1142,3383659),(1143,4612194984016065790026),(1144,87421577535639),(1145,1396148323836420118),(1146,1414189110826229786),(1147,71939720181062681064751242),(1148,74659803275195596707946638),(1149,16926990841658739207225358),(1150,972895727079022663),(1151,3449203),(1152,3039547),(1153,9298244511517399384240),(1154,1711436585461702748),(1155,139101778206877),(1156,1085498363892047977),(1157,1400645325454360590),(1158,128656954572938),(1159,25502392412),(1160,118211661627592),(1161,35062464699988652599853078),(1162,1071985919098216587),(1163,100615985488010),(1164,117661301424274),(1165,1855553422200864824),(1166,120960843423946),(1167,12550660238),(1168,120960373629133),(1169,7896116293487090090123),(1170,12322934001327489499150),(1171,963870386017198219),(1172,6715398548333900587023),(1173,247607957051759257103510880262),(1174,264949393987766175309473398790),(1175,67962582286409492337299852447543697422),(1176,1108016365720846534),(1177,4280153588489935061074),(1178,16980385945),(1180,100615985512595),(1181,11142315338119445266446),(1182,1666385743700254775),(1183,9076626847212990881930),(1185,1085498367650955439),(1186,828749753080815751),(1187,94018915745931),(1188,120960373448863),(1189,11476918411),(1190,16577749175),(1191,139102315430088),(1192,120960373448851),(1193,139104060408020),(1194,8486511180284925698087),(1195,139104597278829),(1196,87421443301514),(1197,1071952929722867854),(1198,576512433309761578),(1199,8781695141208057757735),(1200,8781695141208057757833),(1201,9076834030390988685446),(1202,102816283967647),(1203,716156463526068362),(1204,1085498363892015185),(1205,13577366650333239574576),(1206,13355929156956256165935),(1207,123709890961608),(1208,129207717478605),(1209,1107986675684991111),(1210,14094540954),(1211,132507124990160),(1212,123709622509772),(1213,121506236194840),(1214,4722929481207081533490),(1215,129758144315562),(1216,123709890961623),(1217,2028404386284037923464322595741730),(1218,4722789838828884672534),(1219,129206710386827),(1220,117657408626704),(1221,16510705895),(1222,1507377),(1223,10551929440923711389721),(1224,132506252378321),(1225,117659421892654),(1226,15101264077),(1227,87421510361227),(1228,123709421101208),(1229,1013429227600093387),(1230,9335151511563212128460),(1231,76473413581743949532987592),(1232,10671513742),(1233,131955757547615),(1234,123709823754385),(1235,68725785690168),(1236,4722803383716721393696),(1237,16577749207),(1238,128657626120396),(1239,138554371817693),(1240,16175169767),(1241,13356005721448725102666),(1242,123709622419609),(1243,9076834030389176721542),(1244,76171219038350535756062928),(1245,86441664356061815668711446),(1246,5756068777307792465944),(1247,1139539913442230472),(1248,132506252452049),(1249,13577312604388730871887),(1250,106390194929471083222999072),(1251,1507473),(1252,27918336094),(1253,38690238350587407785787421),(1254,1441929),(1255,1855553423610380396),(1256,11437508292489815449622),(1257,4722789852024635015190),(1258,16510083167),(1259,4722789869067065245721),(1260,62871669684262096637902986),(1261,1441849),(1262,1908912),(1263,16577863888),(1264,10551929453568162258958),(1265,1950088878576943126),(1266,9076834030941080535240),(1267,1108003719927611481),(1268,9298244511517399187659),(1269,130307229155533),(1270,1612350795918622790),(1271,129207381934285),(1272,106390194929471083759927328),(1273,13355924648406880313355),(1274,1071985919098724522),(1275,11437373169657520209951),(1276,139104395952333),(1277,9335151511563212128465),(1278,15101239504),(1279,100949475365906288218857546),(1280,10671538315),(1281,10551893412126692425745),(1282,466993),(1283,16980386000),(1284,1108004270018969623),(1285,576512433309696026),(1286,8781492448984833540251),(1287,1053963273648120012),(1288,16175128759),(1289,16175128791),(1290,309519165997517732023196090402),(1291,15772475575),(1292,87421241925767),(1293,120959836577951),(1294,82209907469565501607387150),(1295,1974329),(1296,15101264085),(1297,10551929440373620023313),(1298,118207768879242),(1299,4612194984016132948048),(1300,132506252411089),(1301,38689094607384752834158606),(1302,14765670475),(1303,9076811512392046551190),(1304,1507465),(1305,123707340349593),(1306,14462706768234112671750),(1307,6715330998190666883126),(1308,9076870067985174044711),(1309,931039717589260245355782144072),(1310,1058448728716075162),(1311,9076770979996205572249),(1313,309519165997612314212440637474),(1314,139104060408025),(1315,1058448728715903115),(1316,1878071421747232860),(1317,8389378140),(1318,1085494518957662409),(1319,5866744739803985289270),(1320,123615100291544634567647238),(1321,7504778787480530071051522846064674),(1322,123709890822301),(1323,1085498367919333552),(1324,1085498367650955409),(1325,115462278439071),(1326,203418040549458),(1327,1711438235534499947),(1328,1112521610857103526),(1329,111225787599529898594918417),(1330,16174743697),(1331,827043686533885356516693344326),(1332,12322848430735546228806),(1333,102815008792718),(1334,7748474781956610146442),(1335,16174489745),(1336,102815008776326),(1337,12617969311018801094687),(1338,127005405601962),(1339,819717261098623030),(1340,66498447057536491931697290),(1341,11142342353119804006414),(1342,5829873742162616893457),(1343,139102315413658),(1344,1950150451093954574),(1345,1666395640378646583),(1347,711647911263723535),(1348,1950085030084952078),(1349,98416425255046),(1350,14020102025498824892461),(1351,118208171425926),(1352,86871082655759),(1353,25503178877),(1354,842273197621723275),(1355,100949106390486919353589774),(1356,16510754991),(1357,1396148323836420134),(1358,166579971375130),(1359,111225898279992691517685777),(1360,38689094571364202219560982),(1361,87421443252359),(1362,129207717437594),(1363,837756402579128347),(1364,8855274911783164182555),(1365,871548477895258300936769241117),(1366,9298167905236373741599),(1367,9298240007917839073450),(1368,11031450212346624032774),(1369,96217938968711),(1370,96217938993287),(1371,10671562899),(1372,842269349062525062),(1373,1085464278964977830),(1374,972895730300797075),(1375,130854300278954),(1376,968376735967305887),(1377,1108013067185733798),(1378,101716571013262),(1379,131947905556497),(1380,702645111263797276),(1381,8892402627797768110256),(1382,16510673071),(1383,10671538310),(1384,118209782210694),(1385,1139543212648366256),(1386,118208171581587),(1387,8633913997743331991694),(1388,1067476821309317323),(1389,111611907031174),(1390,138548129734672),(1391,819711762869313590),(1392,1035927977034801206),(1393,6493956555211755569288),(1394,828759648484114580),(1395,1053926985334677642),(1396,15704776851),(1398,123709823754381),(1399,98416962257043),(1400,15100256345),(1401,76171219011303095710113958),(1402,1711436585663078508),(1403,129207381500043),(1404,8781704123664945242278),(1405,1071985366658392239),(1406,13577380161132188983344),(1407,1085491220020134100),(1409,13355929156955920621615),(1410,16913268865),(1411,837753099548024890),(1412,1112472676616028184),(1413,6288294709540321106910483858055195),(1414,123155503587415),(1415,123159664853081),(1416,711652310518538270),(1417,1499312),(1418,1499311),(1419,16510705839),(1420,131955691233424),(1421,15200693639618629533776),(1422,8634085116382599127127),(1423,1071953480082833547),(1424,1107987775264055462),(1425,9113515818012256182302),(1426,132506252288153),(1427,8892344068353730928655),(1428,968361341395034254),(1429,14094123101),(1430,1080963972637270070),(1431,112163810410637),(1432,15100780698),(1433,123709488234700),(1434,819684822149750799),(1435,8154438261760695328822),(1436,15033810990),(1437,15503909039),(1438,1612347497450889254),(1439,1134986279256858705),(1440,702640713217220636),(1441,13651581491132062326834),(1442,13208337187767973437478),(1443,1071953480081793039),(1444,6863017558367844556935),(1445,100615985537171),(1446,8781442908837834277003),(1447,15503646895),(1448,14094123083),(1449,100615985512601),(1450,1108012514409906359),(1451,8781713157805590397102),(1452,1107987775264055473),(1453,1008885488952279121),(1454,1053968764226060393),(1455,11745353867),(1456,111225898279992141761871889),(1457,138554572185712),(1458,1507503),(1459,1612350796187099206),(1460,13872528067961144795192),(1461,123615100178952994481725446),(1462,1012654900665982928595003260938),(1463,120959836577949),(1464,129758144053323),(1465,1058470170803429546),(1466,5829819707764255350814),(1467,10335526995),(1468,1108012514275680406),(1469,127005942538390),(1470,68725987065885),(1471,15503581354),(1472,711625371812421662),(1473,123157852962846),(1474,123709555146905),(1475,129208119943343),(1476,14497218655),(1477,123709890945232),(1478,121510464979039),(1479,1035927975088218151),(1480,139103322177736),(1481,1071953480081825831),(1482,963853886832238615),(1483,8633913996085943459883),(1484,1108004270019067927),(1485,436900847076114464),(1486,684626314707345437),(1487,436900846807679008),(1488,963870386016215063),(1489,69518842685763405895426071),(1490,1008885483583037465),(1491,2292152473993411439342929221771286),(1492,233104854622302),(1493,87421510344839),(1494,117570471193471488694116358),(1495,1819518574713471010),(1496,8634112112688173015079),(1497,747786514375139103323181146126),(1498,109412398870107956040917039),(1499,8302030247994227081244),(1500,37783101309054662545375249),(1501,86441664302018620140240913),(1502,7895918079570966880271),(1503,122408351372412926619615298),(1504,716158662213746822),(1505,123315045737123898500644930),(1506,114857250986243618602057814),(1507,15089887043596923011106),(1508,87421711753363),(1509,96217939001489),(1510,1914089222441812010),(1511,20771215915288153484462596383238602758),(1512,76170222351148574745231446),(1513,940899114287883687234563219542),(1514,86441664446142054620454938),(1515,87421711687819),(1516,14353233284986410025044),(1518,7895909072372517560347),(1519,4612194984015730294826),(1520,8892402629996791070865),(1521,123705595469969),(1522,1693417239149862968),(1523,108202698242201285848326219),(1524,35560013260095101828775018118512902161),(1525,87421443195014),(1526,554661819743394718282082918417),(1527,1396207703839662130),(1530,1433753),(1533,9335137999664952615088),(1534,1085464278963937319),(1537,1013430876934668433),(1538,8265105198913611006008),(1539,123709823328401),(1540,576512433309802522),(1541,4722848419710780194863),(1542,9335137971074227372207),(1543,1139543209359573167),(1544,93702893101278102187851790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc21cbc2130585 0x192c19e82f90702 0x98c60645c38cb6 0x182622889a88ba7) (w 0x14a2312c07106e9 0xe742b046318d4e 0x1394418439d89de 0x272434e850089df)) (q (w 0x11a425546a78966 0x20c64da84a48ee3 0xaa227ac4f505e5 0x21fe0d481d701c6) (w 0x22061098a9d1085 0x24de4e382b90179 0x127a4a0c06f13c1 0x104424d480d901a))) (q (q (w 0xc2f581649483 0x6a441e824082cb 0x20f615689a68bd7 0x17e2542c2fd0d71) (w 0x2d044f84a9d80da 0x116c59f89f095d7 0x1c0a4f8ca4115d6 0x290656386f9070a)) (q (w 0x17e433083e506ed 0x1d12563c83b1032 0x3d43844aeb966a 0x6a2580c3db1742) (w 0x2f6e0778b3580fa 0x22725f8cb6b0c95 0xbf4411489d83b6 0xe1440c4bf383b6)))) (q (q (q (w 0x192a5fcc75717ef 0x20cc1be8455125e 0x24be30e88191352 0x1a6602b85050d31) (w 0x2ffe22c84550c95 0x2612540ca810551 0x2a02600caa1154e 0x2a062fc861d01c6)) (q (w 0x192a558cab10439 0x176407c892f0816 0x20ec0ac838106fa 0x1e643af85f7158e) (w 0x43a3807d0f42 0x17de1c88b9e81f3 0x24be26084bd0b29 0x2a563c1f91641))) (q (q (w 0x1fa20b7c17102de 0xaa2606c7a71086 0x17940834c1383ee 0x179630a8240820f) (w 0x2d1230ac90b0541 0xbf4268490b83b6 0x1efc28c87c0968b 0x305e3b98196982b)) (q (w 0x1dac3ef87b310e1 0x304e609815090e3 0x1cb260cc3ad0c81 0x76c59e4c1b837a) (w 0x8ee11d82de983b 0x307e0de815b034d 0x2fa637d8be90f9d 0x1d5439d807d183d))))) (q (q (q (q (w 0x1bb260fc7a50f7e 0x1d5a610c1bd0386 0x2ab43ac4b7596ea 0x1e9c10987e89847) (w 0x2fa65f487b6984b 0x53e08b814f1115 0x29f66108a7d0ddd 0x309e3cd807d0e8d)) (q (w 0x1d5a614c96b0eb1 0x30ae3a387591072 0x1e9a43ec21310f9 0x116c5d345cb8b96) (w 0x1f343e787330f6e 0x1be25d3c0e3022e 0x1d32616c7c104b6 0x26ea617c117174e))) (q (q (w 0x6ec39a4c31837a 0x2f765ee879c9867 0x1f4c5ad85b710c9 0x1ee43eb87c50fb2) (w 0x2d665ac82de90cb 0x53a61ac3450015 0x2a7437d414f85de 0x7040de8706953b)) (q (w 0x1c240e38724986f 0x14ac4d84c39986e 0x1edc5ee8bd49877 0x30f617e87e497ab) (w 0x8fa61fc4230e29 0x178c09b487f90fe 0x72c37d41379066 0x72c3764c418e2e)))) (q (q (q (w 0x1c425cecb9d0e0e 0x2f6c3ac4c438846 0x2a442fc4c458e46 0x1cc422d87c2988f) (w 0x312e03681a89893 0x31363f6845b0e79 0x1baa625c0ef1895 0x263e0d3898f00da)) (q (w 0x2eee37d8bbb0e99 0x31163e78c450f85 0x127461f83851001 0x1c2261fc4910936) (w 0x1baa627c1c30396 0x314662786ef0382 0x1c72629c2b910cd 0x30543e14c558826))) (q (q (w 0x1c540e3873098af 0x1c840e3873c98b3 0x316662c86dd18b7 0xf9e3e783e70b49) (w 0x1cc03c8161179d 0x1f042fc8985071e 0x16963d587610f76 0x1b8c4c2866f112d)) (q (w 0x70430481c101de 0x2a44520880c8c13 0x18262098608901b 0x225e29c852b16ad) (w 0x317e5088c5d896e 0x318625b894d16a9 0xaa4203802512c5 0x69403e8aa6804b)))))) (q (q (q (q (q (w 0x96c41c44078352 0x10f2631c06d0722 0x704623443d85e2 0x31960b88448988f) (w 0x2f463e68bd10f91 0x269c3f64c67961e 0x127c1c28c4898d3 0x84c3f54c6b8936)) (q (w 0x2a843e04c6d8f52 0x1e6c2d287c298df 0x126c24f8c6f070a 0xe0445645a5902e) (w 0x1f7c3e084530b82 0xd443f687b30ed6 0x1eac5e787c2902f 0xe141c787bb0ec2))) (q (q (w 0x1040d347ab902e 0x18742ec86190482 0x1ea240bc0731076 0x75c0b182a9107a) (w 0x1eac0398817034e 0x26a407280eb0bb2 0x7042d2883b1032 0x205e33c82aa8b4b)) (q (w 0x311a41ec58516a9 0x25b22d2c5a501c6 0x1c0c38286f70a32 0x271c2d2496d8e02) (w 0x319a2d2c2b918a6 0x124462985a50b0e 0xae441e8609025a 0x2b7440545a58846)))) (q (q (q (w 0x14d25aac81d0e06 0xa1400585630682 0xa9c22681e703f2 0x38c34a81550552) (w 0x176403e8aa1034e 0x20ec1bd84511892 0x9b416988191352 0x31244d44bcf8572)) (q (w 0x38c623c2d31542 0x39407587aa98df 0x70462388191352 0x79c142800b0072) (w 0xae463782a9054e 0xe60e085a5179e 0x116c3d5c2d30e65 0x161c3e789a9188f))) (q (q (w 0x169430481c10072 0x203c48d40398846 0x38c16c8c008b4b 0xa2c33c80ca9237) (w 0x114448d82b9054e 0xb540e080391352 0x145c4bb40cb8072 0x12cc34e837b09fa)) (q (w 0x1f2c4e488190426 0x1f2416a88970f3a 0x16c42c38585129a 0x18240e082350196) (w 0x1692065c4230072 0x2fdc3db491b89ca 0xae441e4c6f8f9a 0x13402480a698e3))))) (q (q (q (q (w 0x7cc0058c35089a 0xdec14582a503ee 0x19ec24d849f08a2 0x203416c84070ff2) (w 0x161c0718125023a 0x9433c828a8093 0x962c38049054e 0xae42c382350eea)) (q (w 0x18240e0842318de 0xb5463880cb0072 0x299437740398072 0x269c40c82ad070e) (w 0x2fe401c874b0eb2 0x2992024c0390e96 0x167c58d40a78572 0x139441286dd101e))) (q (q (w 0xab441e40cb870a 0x32c3a989a7054b 0x313c37780a70eae 0x1d2c3ac812d0092) (w 0x240a024c4230072 0x32e13680a789e2 0x1d2a203c2d91871 0x2844304c757070a)) (q (w 0x20ec3408423093e 0x12409684070072 0x158c2d88ac6901b 0x2c0c28b826d0abe) (w 0x8d462f875511b6 0x2bf2563c7530e8e 0x191c0ea825912ae 0xe3c2b885750aee)))) (q (q (q (w 0xd445638757104a 0x2e7c4d4837b08a2 0x1243a887410e92 0x1a7440786ab0846) (w 0xe440687531392 0xae4024812d080e 0x101e2488b828093 0x2eea01cc0390092)) (q (w 0xf44060404997ba 0x45c4458403029a 0x96c4178a9e8183 0xb7627282dc8e93) (w 0x222c20180cf0555 0x2a4411e480d822e 0xb7c12a8aaf0412 0x2534433861d0c32))) (q (q (w 0x222e4e38b590b62 0x1f9c3f18c630dfd 0x2bf24abc7e50f46 0x1c1438087030a32) (w 0x10444068936958f 0x2d8c02e4b1b8812 0x297c3f14bdd8fd2 0x19a252fc7e50fce)) (q (w 0xa341a7851f075a 0x2c0c3fa856b0b2a 0x12cc2b989a70d4e 0x1c745848b0f0426) (w 0x1c4c38887230e3e 0x1a7440786c30e16 0x3032353c9c9020a 0x255c563806d05ba))))))) (q (q (q (q (q (q (w 0x186440786ab04da 0xb7c21d82550c3a 0xa4c24880390d4e 0x222c5ac883d0b0e) (w 0x1bbc5918b1a8d4f 0x219c3ab82dd104a 0x1aac01c87090b8e 0x1a9c41e8753101e)) (q (w 0x2df438346a78572 0x255e16c86a69117 0x17640d3807d0e29 0x1c1c0ad8c371076) (w 0xe4388870912ae 0x9040d0889a9613 0x307c13981d70426 0x176430c82a70552))) (q (q (w 0x300441d861d01c6 0xb7c1358a409637 0x2fe62088b7d9032 0x2c2415d89571635) (w 0x92606c5851316 0x1352012c80d0812 0xaa43ce8b9f0812 0x1e6c07180f9070a)) (q (w 0x30343d3872d1802 0x255c11a85851422 0x9207ccb090576 0x317c07c8b090576) (w 0x2f52012c6a7046a 0x135641d85d917f2 0x317c58482bb12ae 0x9601286a7046a)))) (q (q (q (w 0x1352024c9370091 0x8d462f80250b0e 0x2c2415d89570d4e 0x173c5ff8b9a804b) (w 0x5644e2838700d6 0x1e8c3cd86f702ae 0x1d7c3d087990e5a 0x29945488b1b034e)) (q (w 0x19842ec880f0cf6 0xaec07c80251076 0x16cc2a289571612 0x1ae07c8025046a) (w 0x55447184b30ba9 0x114460f8a91034e 0x12420889a90876 0x1a74082806b0b0e))) (q (q (w 0x9441d89c90bb2 0x2c244ab86a701f2 0x944e38c20804b 0x9658482bb12ae) (w 0x102420880c10e99 0xaec3a58385173e 0x2c242c28a110eae 0x2032024c957004a)) (q (w 0x2e7c3a684091646 0x1d2c3a98387090a 0x198415d8a650dde 0x9458480491076) (w 0x203c35582dc80d7 0x12403587530eae 0x944e386ef14fa 0x964ab8b090576))))) (q (q (q (q (w 0x19ec6358c4d1351 0x14643704049901e 0x3060368a8080d7 0x1c8c01282d31115) (w 0x30bc5bc40398072 0x161450880490822 0x9401c82bb05a6 0x7dc0a7831281f3)) (q (w 0x38c5f482a9080a 0x2f3c2fc84090822 0xaec1698a651522 0xe415e80f9004a) (w 0x10445d38c1281f3 0xaec16980490812 0x12607c80250072 0x203c33d89f117d1))) (q (q (w 0xe4462640f985a6 0x1b0c4d4881916aa 0x3e4012414f901e 0xe4024843b0b0e) (w 0x113445a844e8093 0x55e40e896a81f3 0x9402482d314f9 0xb5401c82bb138e)) (q (w 0x960128407004a 0x8d404780090515 0x2cfc22d8b408073 0x1c8420987cc8093) (w 0x1bb41c8873c83ef 0x101e58e87ca857b 0x135638384130e65 0x1f02113c94b044d)))) (q (q (q (w 0x297c56382dd090a 0x2724358865f114e 0x2abc2488c670b5e 0x2c8409185b1044e) (w 0x20f463081f30546 0x2d2c16f828b04aa 0x12164338025046a 0x1ac421182dd0dd5)) (q (w 0x53c2d787ff1002 0x2e744338491142e 0x116c15e45d5890a 0xaf65ce89a91032) (w 0xaf438285f70fd9 0xe442242bd973a 0xaf45878123054e 0x9424885850e86))) (q (q (w 0x25b201cc867090a 0x200435886b305ba 0xe40a785af0ffe 0x219c2428b9d0baa) (w 0x25cc00540398922 0xa9e3588a62829f 0x7be00581ef127d 0x2a15ec11f1431)) (q (w 0x2d2c15e82dd97ae 0xe616d80250072 0xb7c14581f30545 0x53a242c10f1696) (w 0x6d4026814f8232 0xb6a2eac10f0362 0x9401c8485890a 0x4440d640398572)))))) (q (q (q (q (q (w 0x17de0e68bae835b 0x2a5a149c2931601 0x14ec1ce46a78916 0x12262448c30873b) (w 0x2e123a1c01d1691 0x121c4e247ff857e 0x18ee2dc863a9003 0x260a406c5bb15f9)) (q (w 0x122c5ed481d83a2 0x12362468894908b 0x22ca318c4bf0c61 0x123c550488b8b06) (w 0x22ce2458bf2912b 0x200209bc1bf026d 0x16dc34348018b7a 0x121e24385c28d0f))) (q (q (w 0x1f922e1c0511245 0xbc420648b597ba 0xf3648683bb079a 0x24e400d85c30015) (w 0x10360be81b30362 0xe22e1c0250072 0x942e18123005a 0x21e22e1c2d50073)) (q (w 0xb7c2048b0f021e 0xa8c05f828a927f 0x2e7444f810f0362 0xb6413581f303fa) (w 0x124449f8b7d05be 0xa2e2e18039004a 0xa8e37b81cb0e21 0xa2e62982b90515)))) (q (q (q (w 0x4622e1c26b1625 0x48c2c382ab0572 0x161c0a7493f85aa 0x48c0d881b5009a) (w 0xe449f828a829f 0x2a7c3dc4025804a 0x165436586b10073 0x2ee43dc428b8ffa)) (q (w 0x1f5411a87ef0dfa 0x1fbc37e828b142e 0xa2e3ec8573046a 0x1bf43f7806d10fd) (w 0xec418347ef846a 0xfb41f7807900e6 0x3bc42284eb0352 0x2c3438c88250b2a))) (q (q (w 0x203c36187650f5e 0x1b8c337861d1066 0xeb413c8668860f 0x1fd42b5851d0a3e) (w 0x1acc2b984b31606 0x147637188ff0b5e 0x15cc0368a2b0e45 0x1d5a422c5c715ba)) (q (w 0x21fe39087031896 0x24fe3aa84f90eb1 0x1c7c4a5c06d1455 0x13e462249578e02) (w 0x211443f893f12ae 0x203c30e86d31066 0x24fe50b875289f3 0x252e37f894b0e39))))) (q (q (q (q (w 0x21fc412893f1316 0x13e430e88451066 0xad402d809689f3 0x178409a80eb01ca) (w 0x96c4078a9d134e 0x1d3437d87cd00da 0x1d8c3e387ad0e66 0x25e27c87170f9e)) (q (w 0x139452f894b127d 0x1b4c419859510fe 0x203c30e88450d86 0x25e04b858517a2) (w 0x56c13982d1160d 0x263c2b6820902aa 0x20cc47f83e1047a 0x187437185f910ea))) (q (q (w 0x15cc036825b0b5e 0x1c2439187210dd6 0x2eea09ac4170e0e 0x20cc075838d17e2) (w 0x96c30e8a9d026e 0x1f3420e842500da 0x1eb4399874d0df6 0x4d438b87630f8e)) (q (w 0x2e043a94097812e 0x21d42ec87ee81d7 0x4d63a785af1076 0x1bbc5ba8a9f0e95) (w 0x309412d8700826f 0x20bc406438d8426 0xaec24243e18a32 0x15cc2068825161e)))) (q (q (q (w 0x1f5a20ec7d70fb2 0x7ba145c0250516 0xa2a08cc5850232 0x5e408c41ef961e) (w 0x7bc08782bb0362 0x43e012841d0fa6 0x1f642b982a51809 0x94087841d0fa6)) (q (w 0x43c15d85d4821f 0x9420e87d30b0a 0x24e4040800a821f 0xaf444382bd0366) (w 0x464629810e8233 0x12b44fe8438821f 0x1f2a0f7c999074a 0x1f3c3e487cd07c2))) (q (q (w 0xa96583879c8517 0x17741f0c46905b5 0x10340878a3303de 0x18ba087cc530232) (w 0x1c8a08cc5a5134e 0x6fc376440d9446 0x1fa428e87a6883b 0x202c2ca87b30ed6)) (q (w 0x15cc22884a90812 0xb4c39a44259496 0x1c6418381b9090b 0xe2183c0250f8a) (w 0x1f5437e8a170ffa 0x9542d185190b86 0x1b4c18382bb05be 0x1f5c2b9880f0d56)))))))) (q (q (q (q (q (q (q (w 0x43c01287d90e9e 0xc1e4de87088073 0x13e63ac81b90e7d 0x14763ab81b90e79) (w 0x11442eac5dd03dd 0x25c18384f91496 0x170c01c810f05a6 0x10c44b78840812f)) (q (w 0x25c317c7ff0866 0x6ec24240398072 0x943a786fd026a 0xab441e87d2812f) (w 0x2c3c2b989a7104a 0x4d601287d90fae 0x25b4212840d0eb1 0x213c52f828b02aa))) (q (q (w 0x2c8423485b116ae 0x12dc0f9853705b6 0x8d416f883d04aa 0x1a7440786d30d86) (w 0x266441d85d91392 0xae40878039026a 0x6e44dd41358b86 0x20f403688648517)) (q (w 0x943a785c30dfa 0x10964da84ac881b 0x301c2318465072a 0xe4317840c890b) (w 0xe609a82bb021e 0x1072087cc6116ad 0x10a209ac3070372 0xe2206c4a90862)))) (q (q (q (w 0x1a42c0403998a6 0x146c35b828304f2 0x1f541098c0b1086 0x20342d88517021e) (w 0x1f4c59086ab10ea 0x7cc40785af0dfa 0x1f5c3cf85c3107a 0x9411a87af0fa2)) (q (w 0x1752034c2df04aa 0xb542e1806908ce 0xb5403489350072 0xe662982b90072) (w 0x1bac38e8b610e29 0x43e1c486a680d3 0x1c8220ec3891071 0x464634406980d2))) (q (q (w 0x160625989328233 0x17563ce84110f3d 0x1faa317c5730e45 0x243c39146ed8ae6) (w 0x1d8c20b83e68ec7 0x15041108aae8ec7 0xe458a8b388f5b 0x1bf4619874e8f5f)) (q (w 0x150428647b394fa 0x97c01c80008f8f 0x114436a87628fdf 0x1ebc08c84090952) (w 0x1fbc16f82bb055a 0x314c01c8001169e 0x1f6420887ce8233 0x1d5c06087028dab))))) (q (q (q (q (w 0x1bfc06087528ec7 0x95413587628183 0x147628e87208ec7 0x1dd608c85870ee9) (w 0x17fa3d7c4690951 0x2a022ffc4cd002e 0x1fbe3dc874f00fa 0x2a0427286ab026d)) (q (w 0x9543b180c1101e 0x4de0dc87348183 0x9438c8b830fde 0x266c289476385a6) (w 0x114428b84a90956 0x8242b98a4b0b46 0x1a4060823d09f2 0x95425b85871522))) (q (q (w 0x21d440786d30d56 0x170c08c814f0b5e 0x9540a7876305a6 0xb7c08c85870eea) (w 0x30622884a880d3 0x1652034c2b900d1 0x200c04c85970276 0x2a7c35a86af0bc6)) (q (w 0x1a400040998712 0x266272809880d3 0x2822034cb6500d1 0xae4034413b85ea) (w 0x45c0f982a880d3 0xaec16f85870576 0x2d62034c11900d2 0xae408c80690b0e)))) (q (q (q (w 0xaee1d284ac80d3 0x144e2c382b916b1 0x10722f1c1551661 0xe24615441d84b6) (w 0x1d545ba86ef0e96 0x56c16246af9522 0x25e13580968d6b 0xc2c1fc89950575)) (q (w 0x7a40ff8b7b09ba 0x170c0f4c2df0b0e 0x9ac0f44097812e 0x9404b82df0fae) (w 0x161c50b84b90002 0xb7c08c814f00d2 0x46459d82b905b6 0x1a2012c2d300d2))) (q (q (w 0xb54629802518e2 0x42898038804b 0x2643a54025804a 0x1d5c3a987090dde) (w 0x1bba01cca9116ea 0x4d41838725038a 0x25e10482c280d3 0x2663e684110fad)) (q (w 0x23da012cb150049 0x1284563411983ae 0x55c3f1413589ca 0x93a09ac1350fce) (w 0x47445b414f80ae 0x7a61c286a682af 0x14da15dc3450a89 0xaec112897f10ee)))))) (q (q (q (q (q (w 0xaa215dc4b70302 0x88c28a42a98b62 0x11cc22542238a82 0xfe62048b98860f) (w 0x2fea0abc58702ad 0xec460c44a18b52 0x7bc44b82da8a27 0x1440384430bba)) (q (w 0x2354044894d057a 0x22c08f81b50032 0x14564ea85b102da 0x131c2ee84670f85) (w 0x22c4d18c2d03de 0x131e3cd87bd18a6 0x1e7444082551625 0x145434d84c70916))) (q (q (w 0x22400c899311aa 0x22c0aa81b500ce 0x27542c282bd023e 0x47c016811f0362) (w 0x123c3de411f9106 0x2bc02e42bd8ea6 0x1d5c24787c0898f 0x1c2424787148a2b)) (q (w 0x79c15c82a88ec7 0x47c2c381250b66 0x1d6424787c2823f 0x240c08922824b) (w 0x113423183ba83cf 0x2a154c08b089e 0x161c08f89b7023e 0xeac4f347759106)))) (q (q (q (w 0x27b42b4859505ea 0x1b6434686df1006 0x139425985ad0da6 0x25e443d8a448d1b) (w 0x1e76045846707ee 0x26b41da853312a5 0x149c299c08b08ce 0x22c233879d094a)) (q (w 0x60440b45279106 0x119c2998341089a 0x47c29389630116 0x149e44187750b0e) (w 0x111a346c68d1209 0x22c1fb89790682 0x23b425989b287ef 0x16b428c854f0d56))) (q (q (w 0x1d5424787be8f3b 0x1b7c1d585688fdf 0x153c19986ab088e 0x16b427285730f3a) (w 0x27923cec7ef0a32 0xdec3ce47fd876a 0x145415e808b094a 0x75c58f480d824a)) (q (w 0x220c1fb880c905f 0x160241cc5270eea 0x20342c0c4090ae6 0x47c41c89630756) (w 0x49428a88830b0e 0x203615e87ef0a4e 0x1144346c5730d19 0x149c09287ef101a))))) (q (q (q (q (w 0x220c2c382bd0a2a 0x14bc4bc84a88a4f 0x119c226805312fe 0x1dd429383450116) (w 0x23ac252452f9106 0x14c4bf881707ee 0x22c07d8447089a 0x149c29783450b0e)) (q (w 0x2e34029c8830eea 0x17bc0d140fb9106 0xe42478aa7185a 0xdec1ca80691522) (w 0x16b4272857301f6 0x118c0928515057a 0x38c46b808b08d2 0x2415d82ab022e))) (q (q (w 0x14c34185410b0e 0x12dc2978775068a 0xcb201cc8830a4e 0xe2029c2f106b6) (w 0x1dfc01c40fb918a 0x45e08f80fb0016 0x45c0d1c0510551 0x47c07d800b02f6)) (q (w 0xe408f8ad10072 0x5ec0d181b28073 0x22a07dc8c50016 0x47c07d41178956) (w 0x161c4db40fb9106 0xd040c0844c8347 0xfdc4bc82ab0303 0x2c2c3808b094a)))) (q (q (q (w 0x2e2c07d811f0346 0x1ff20d1c0fb0116 0x3ec2c3899112f2 0xe40d183930732) (w 0x22043cd40398116 0x1abc2478aa7185a 0x68e54887ef0a2a 0x2c154c3b912a1)) (q (w 0x123c3a341818302 0x2e2c07d42ab8f36 0x1bba15dc1170116 0x111a1adc6f9091e) (w 0x2c1fbc9ad068a 0x25e423183b502ae 0xe641c9888305e6 0x55e15d811f0116))) (q (q (w 0xe540c0816f0345 0x14fc46b842712f2 0x16cc59d884f0952 0xaec01c85850116) (w 0x5be08f888302ae 0x68e4bc83611489 0x22c0b785278952 0x1fba0b7c8830576)) (q (w 0x235c12d86ad1316 0xd6c185832903d6 0x118c092839505e6 0x5bc228846708ca) (w 0x161404588830a2a 0x55c15d837b0072 0x48c08f8ace8073 0x1e2201cc0fb0072))))))) (q (q (q (q (q (q (w 0x3ee01c8745091e 0x47e27181d709b9 0x14f425f892d11ad 0x27a400684fb0a02) (w 0xaac22381810666 0x9fc14083ab05ca 0x1b7c02e856904ee 0x15cc2cc86c311da)) (q (w 0x10242d689f9024a 0x10b43b182b312f2 0x3ec441808b094a 0x17615e87ef0966) (w 0x29141d5897d0249 0x20ac1b082b3088e 0x10b421389790ec6 0x220c04585ad0812))) (q (q (w 0x24844d6412381f6 0x254c4f5853282af 0xa9c365416f8116 0xacc2a1859911ae) (w 0x1d8c15e89310ae6 0x1024216858107e6 0x3ec441808b0b5a 0xdec25485150756)) (q (w 0xd6c4c884b90fde 0x220c0ab83b5072a 0x5ba0f5c08b022e 0x26440f581250346) (w 0x45c4418157076a 0x2a4453d41eb8116 0x88436688d70c32 0x25fc15585990412)))) (q (q (q (w 0x15cc159851506b6 0x26441ca836104fe 0x25e4091882b0ec6 0x16b4204842d084e) (w 0x45c07d88830116 0x48e04584a903d6 0x49404585271105 0x23ba091c1170246)) (q (w 0x10241fa8515145a 0xaf404584a500ba 0x1fbc44181230b06 0xed44c8851480bb) (w 0x1741bd81570f3a 0x48c2c182bd0116 0xfd443d405d9106 0x7ae0458979148a))) (q (q (w 0xed40b7c99102dd 0x4940f584a502ae 0x220c091808b00ba 0x25e41fa897080bb) (w 0x48c02e84a903d7 0x16ca02ec08b1106 0x24042b741238b12 0xaae1498644854f)) (q (w 0x200c14f811f0b2d 0x38c36d86d90c56 0xc2c28a8405120a 0x22c2d685830c0e) (w 0x1fbc07d805d08a2 0x17208fc1250ae6 0x15fc4bd42bb971a 0xcac25182ad0566))))) (q (q (q (q (w 0x22c231846505e6 0x47e25c811e86b7 0x1a0c0eb84b11225 0x17408f853f09be) (w 0x15cc1ff83ab01f6 0x218446b411f824a 0x1a0c36685410c56 0x1a3427287ef0b2e)) (q (w 0xd6c08f82bd096e 0xffc071843f0ae6 0x128c22885ad108e 0x1454233812501f6) (w 0xbcc19083291322 0x22c02e846308ca 0x229c487411f8576 0x25ec15985970d8a))) (q (q (w 0x10fc1a28401144a 0x168428c87ef0d06 0x160c15e857309ca 0xc8408f85b11356) (w 0x4944c882f30a2a 0x119c22885ad01f6 0x128c1bd846308ca 0x220c02e808b0576)) (q (w 0x1664159897a80bb 0x22c2d68409136a 0x47e038841c81f7 0x26fa092c1211431) (w 0x2cdc3c442bb884e 0x275402e42bd8072 0x45c4b7808a86b7 0x11040d841179712)))) (q (q (q (w 0xfce24587c286c3 0x2e2220ec4170e29 0x10fe04581170856 0x1f3a05dc17b0175) (w 0x3ec15e43f387e6 0x292436240fb85da 0x1774228857301f6 0x45c04585ad1712)) (q (w 0x1e6a07dc43f07e6 0x183c07d42bd87ba 0x1e2207dc1170116 0x45e01c878b0916) (w 0xf7638a848b0e2d 0x10fe3c988f50f09 0x44442e82010299 0x3ec04584a300ba))) (q (q (w 0x1741b08400891f 0xd8607d808b0946 0x1376045842d0951 0x164226fc4a90115) (w 0x14be1cc85158bae 0xffa299c3f502ad 0x14cc26f43ff8642 0xd1e1ab83468a67)) (q (w 0x24322b4c84f0115 0x5f448f844f00a2 0xf84045458180ba 0xc841b083fd0b02) (w 0xd6c04580fb0bae 0x14ce1ad80fb0a66 0x55c1da81a302dd 0x3ec045853308ce)))))) (q (q (q (q (q (w 0x96c0f2899282df 0x12e42c484db0d5a 0x268c4c4835906b6 0x26441ca83290642) (w 0xe434d83f30bae 0x11440b7837b00ba 0x22c231846701f6 0x111447484de86b7)) (q (w 0xd6c07d81570ad2 0x48456d415782de 0x26ac1b0850d0d06 0x5be0ab805d1186) (w 0x2f424582b30579 0xaf601c811707e6 0x264419088eb02dd 0x22c23180fb0bae))) (q (q (w 0xaf402e89d506b2 0x9d42fe416f92f6 0x7ac4ea40d581aa 0x22c15e81eb89be) (w 0xaf60b7815700ba 0x22c15e81eb07b9 0x5be0b7815700ba 0x2a0f5c9150365)) (q (w 0xe414482d1044a 0x88404742bd82ae 0x2406382d1072a 0x6c40d9801b057a) (w 0x5f407d808b08c6 0x5f4427815700ba 0x5be0b7805d0116 0x63c24742bd89ba)))) (q (q (q (w 0xaf402e81110362 0x5ec4c342bd82de 0x52a1acc15700ba 0x2c08681b1031e) (w 0x175c1dd832b06b2 0xf244da84a908c6 0x5bc0ab80fb156e 0x55e15e808b00ba)) (q (w 0x3ea06fc0df0295 0x119c0ab808b0a4e 0x230207dc08b02ae 0x1e6c0b7c8f31176) (w 0x2f4159848b01ea 0xf74427815502fa 0x17401c80fb022e 0x24d4045815708ce))) (q (q (w 0x203c01cc1570116 0x16ec2da87ec80bb 0x3ee159871e8117 0x45e00f801b0809) (w 0x314438c8ba50e9d 0xaf615984d682af 0x1f0c59f86250e09 0x76c2f243598072)) (q (w 0xe6c256435b8072 0xe444781a486c3 0xfce2dd87c087bb 0x1ee2245c5bb0fd1) (w 0x16ec3ab448f8b7a 0x13762de87d489af 0x137e01c80010426 0x21ca293c5bb0fc9))))) (q (q (q (q (w 0x6e438a45338856 0x1f41ad45698e62 0x1bfc0ed86f48b03 0x29e29d80a68b0b) (w 0x13f22ccc11505ad 0x16863e187bf182a 0x150c18781ed09c1 0x1c840768b3489c3)) (q (w 0x16b601c87950eae 0x17963f281db0f29 0x1f943ca85810ead 0xe44478b348b03) (w 0x17f601c867e8bdf 0x6a20d2c0390349 0xe41f541a98072 0x127e01c849e87d7))) (q (q (w 0x69a24dc0390935 0xe40d541a78072 0x127601c849c8357 0xfba24cc0390931) (w 0xe41f843ef8072 0xfb601c83ec87e3 0xdda1bac03906e9 0xe41b943778072)) (q (w 0xdc601c837086e7 0x17e21bcc03906f1 0xe44d445f98072 0x189601c89a68c1f) (w 0x2022322c0391375 0xe44e9467f8072 0x1a6e01c89d68d1b 0x1872356c0391029)))) (q (q (q (w 0xe4371461d8072 0x1b1601c89c88d5f 0x16ba365c0391075 0xe453345af8072) (w 0x1aa601c86a88d9b 0x261236cc0391135 0xe453446db8072 0x1b8e01c86f28dbf)) (q (w 0x2373c0390dcd 0xe440c40018072 0x1d8e01c8a268de7 0x1fd23bac0391045) (w 0xe436b479d8072 0x1fbe01c88248daf 0x292a370c0390dc1 0xe440947f58072))) (q (q (w 0x202601c88528ffb 0x2e7a406c0391771 0xe45cd480f8072 0x205601c8ba89027) (w 0x302a40bc03917bd 0xe434348198072 0x208e01c895c8d0f 0x227235bc0390d6d)) (q (w 0xe450548258072 0x20e601c8c3e9057 0x246a41dc0391811 0xe4035483d8072) (w 0x1d2601c874880d7 0xa2a2f5c0390bd5 0xe4555428b8072 0x169601c85a4908b))))))))) (q (q (q (q (q (q (q (q (w 0x272a429c0391801 0xe4012485d8072 0x218601c8bf6804b 0x2cd2277c03909dd) (w 0x19c41f740398072 0x2e84155874490cb 0x7ec4d785628557 0x220e0fc8aba90ff)) (q (w 0x6a2447cbbd0df5 0x4ec1bb489b80de 0x106c210864a8277 0x10861e984ac8837) (w 0x1f41bb489d8b22 0x22ee0ad81a6916f 0x173a462c0e50b9d 0x12741ba8bc30086))) (q (q (w 0xf0405c864091af 0x1c33c89628173 0x1b2c34084988c83 0x187233cc5bd0822) (w 0x23b60d588e99066 0x2d32477c179148d 0x84c36c48f58012 0x10042c1831291ef)) (q (w 0x145c5b84313947e 0x1fde12d87f69203 0x79a489c17f15cd 0x15c0f3491580a2) (w 0xc344d640578456 0x8c416341e78796 0x248623386429237 0x2e42491c3950955)))) (q (q (q (w 0x21a45c8493386c2 0x24fe10483249273 0x257a2adc9910ab5 0x15c114494b85ea) (w 0x25360aa81a680af 0x1e124abc06d034d 0x25765d987a3104a 0x257e2aa805d0d55)) (q (w 0xfb200ec01d0119 0x1b124b5c41701de 0x1f40d546018c02 0x25be17a8ac292db) (w 0x23ba4b9c65f0b5d 0x2afc16f48ef8512 0x25ee29c822104ce 0x69a4bec39b0bad))) (q (q (w 0x92447c74d111e 0x18924c1c7cf0b6e 0x25f44c2c4a90812 0xab44cb8065015a) (w 0x266416a87cf0402 0x71c3e281b90e9a 0xafc38b82d30e66 0x25f649b826b05be)) (q (w 0x19400580830149 0x26644be817902ea 0x71c0dc87c50e9a 0xafc10087330e2e) (w 0x24dc13582df05a6 0x1d340d78bc082eb 0x1bec0e487330386 0x6be0ba87c51882))))) (q (q (q (q (w 0x2d4c49bc2d30179 0x2f240d7800b009a 0x72439981c30e9a 0x5d43e28c410df6) (w 0x2f40c6889e835f 0x6c40da816b0032 0x1ccc3a681af021a 0x1f140e48c410386)) (q (w 0x24da0d7c1750df6 0x10a43e685bb004a 0x60c0d78431176e 0x227e0d781838f5e) (w 0x2f249bc2bf1289 0x6c400c88d502fa 0x6ec3a6810d036a 0x5d437d889f0e66))) (q (q (w 0x2eac535489f835e 0xae43a1416b82d6 0x5ac05e8917036a 0x7140df87330e9a) (w 0x1bec002889f0e2e 0xb644c1416b82ea 0x235438b81c50e66 0x1f340d781750df6)) (q (w 0xae416f81fd18a6 0x1ccc0c187168573 0xae43a681bb037e 0x60e0d781750df6) (w 0x1edc40688ef0f95 0x2c12a826d0f9a 0x1d3438b88b10902 0x1ccc3e781bb038a)))) (q (q (q (w 0x60c05e82d305aa 0x5ae0b581750df6 0x5d65928a550819 0x158204dc09b182d) (w 0x37a0c1c4f10a76 0x16ba0d7c2ef064e 0x1744e742b98d66 0x1f3a38bc5190b6e)) (q (w 0x17433d473385aa 0x227e2db87328e87 0x174369859d07cd 0x2dc21f3c4ab08a2) (w 0xdd428b87cb0412 0x1c42a98687047a 0x1ac430e861904b6 0x1bea343c5af0cbe))) (q (q (w 0xdec3db8687138e 0x2f444f877707ce 0x2f21f3c0bd0e66 0x2fb43d5468785aa) (w 0x1a1c3e789c70df6 0xf9e0b580bd07ce 0x1272144c0cf0511 0x10cc1b047ab8722)) (q (w 0x2c3a44fcc0710e6 0x189422884090952 0xf9c15682bf0fea 0x1cca1f3c6870f9e) (w 0x114425484090c4a 0x1f2c16a87cf120a 0x1ccc5e987c491ab 0x1b4c3e580bd11aa)))))) (q (q (q (q (q (w 0x8d445548d580ba 0x235415682df1157 0x12da46ac5bb07ce 0xb545578905970e) (w 0xf9c46a85410442 0x48a1f3c0bd0a8e 0x23561f387cd0a7a 0x2f411088ab14e9)) (q (w 0x245c45580a6922f 0x235434383e70f9a 0x1a1e15986ac814f 0x1f3a455c155111d) (w 0x1f1436b82d5188e 0x1f340b580bd073e 0x1b5a46ac37b07ce 0xdec0b587c5188e))) (q (q (w 0x113450d88aa922f 0x245c1cc85d702d6 0x187441987cd0f9e 0x1bec03883750666) (w 0x1edc1bd86cb0cc2 0xf9c05e88d505aa 0x223a455c0a70eee 0x223e0b5815502fa)) (q (w 0x157c28b8bc50f9d 0xf9c13687cc8f9f 0xf9c3e687cf122f 0xb5402e86d31156) (w 0x1a3c35747cf817a 0x14a455c7cb183a 0x1f3429c8535135e 0x158a29ac7cf07ce)))) (q (q (q (w 0x22ac2718535122e 0x1e2c3bb853b0f92 0x29c1f387cd0a72 0x9bc37d45358f9e) (w 0x1edc12a882500e2 0x1d32137c53b0f92 0x5ac50d844d129a 0x119c36b87c4922f)) (q (w 0xdbc1b4891708a2 0x158c28b84fb0666 0x5ac05e853504de 0x1f2c3ba84b30f6e) (w 0x1f2445584e303b6 0x20cc3c587770a76 0x14e42d786b30c3a 0x1f3c05383e70f9a))) (q (q (w 0xbbc1cc848284df 0xd7c45482d305aa 0xdd41998917111e 0xdec46a86fb00e2) (w 0x1b2c419866104de 0x1f3405e87b70c3a 0x29e053877707ce 0x2f405385b50e65)) (q (w 0x6a407e8b6a814f 0xccc1ba40bd834e 0x1e5c4ee8ad284df 0xf3c2d543e78f2a) (w 0x16c42af83931192 0x1e543cb826d07ce 0xf3e46785bb0b6a 0x26b44c883cb0951))))) (q (q (q (q (w 0xf9c1e785310b52 0x16d43ca879704da 0x10e229ac8cf0b76 0x12941e588e712f2) (w 0x12042d889ad0a6a 0x14c4467826d07ce 0xf3c2d485bb0f2a 0x283a1e7c5b50f2e)) (q (w 0x12a21f3c2f30bae 0x172a1f3c3e70bae 0xe3611f8241071a 0x24aa1a5c34b0675) (w 0xb1c01e800f041e 0x1b2c2ec86db034e 0x192a007c6c510da 0x291201ec40b081e))) (q (q (w 0xcdc3c844398a66 0xdfc32543378b76 0x23a40d3437f8706 0x16e422d86d68707) (w 0x14d63bf800a8a63 0x97c010455f9342 0x157e0da855f0b62 0x157c04480870139)) (q (w 0x157e43286ca813b 0x1fd43cb46fb85fa 0x1dde22884670e67 0x1e5204ec09d109e) (w 0x84211826910c2 0x1cac005870f038e 0x6d436380c512b2 0x16c40428bcb0f02)))) (q (q (q (w 0x2743c683cf0f12 0xe1c1e786f28043 0x1e343c480210dea 0x217c36340c5813a) (w 0x1c3c3958ab7156a 0x1e3411a81cb0392 0x217c29a4269813a 0x108c3878ab7156a)) (q (w 0x8437a8269018a 0x8604e878d046a 0x1b8204ec0891109 0x119c04540c58ae6) (w 0x9a63eb837b0956 0x22a15dc42b0575 0xb4229ac02505aa 0x1dfe10f8ac5009a))) (q (q (w 0x26ba15cc2b90a01 0x278c30e45a98b52 0x1ede13f86d88f17 0x20cc11e81a916e9) (w 0xacc37547c58c32 0x217e43786b48f9f 0x23ca131c26314e9 0x105c07a83ef111a)) (q (w 0xb9c27d87b090cb 0x11c03247b185c6 0x2432023c0ab015a 0x1596004817f0aca) (w 0x150412781f31069 0x13cc19848358442 0x10c421989be89e7 0x19fe1c2867e90df))))))) (q (q (q (q (q (q (w 0x1c8a442c07d06f1 0x1cfc0e38c23156e 0x1dcc1e9488d8fb2 0x223e46e87d287a7) (w 0x1d2c3ab88d30eb1 0x2ddc1f648a98eaa 0x22ae357866f0c1e 0x1f5a1aec35d165d)) (q (w 0xd0c4bf41f783ee 0x29045ad87d68687 0x235611087c69193 0x1ac447f81351169) (w 0x1e7a09ac5af0d5e 0x137e26f88dd8b7a 0xb7a473c38906ed 0x3d41f748e984ca))) (q (q (w 0x1912209c413122f 0x119c472485f90be 0x25f62de86fc929b 0x126a27ac4f51595) (w 0x104424f497f8822 0xbbc1da8a7e9307 0xf540d18840930f 0x26b2420c4a9140e)) (q (w 0x1e0400549898756 0x263e55b898b9546 0x13823bdc2f10ef5 0x16e442244e18b06) (w 0x32e29d80ca908b 0x1eaa4c9c46f13f1 0xd9402947ab8b7e 0xd962da869e80a7)))) (q (q (q (w 0x17f234fc0091225 0x80c43f45fd8b7a 0x2196159886490ff 0x1aa0d7c32b035d) (w 0x16e442e406b8b6e 0x13be2dd84ee90bb 0xc4a489c53d15f1 0x161c32043138222)) (q (w 0x2e617280b88b0f 0x23ba289c2e50a25 0x16f409a46418012 0x235e2dc88d6826b) (w 0x35241ec5bb1079 0x16d406240d5855e 0xabe2df8860818b 0x68a2c3c11d0b0d))) (q (q (w 0x10442fe41a38946 0xc3e18789308b7f 0x119c21c8ad90899 0x9462988e48873) (w 0xf8623383e08bfb 0x119c430cc530115 0x92477c5fd004a 0x5f4427402590c2)) (q (w 0x6642dd8aa890c3 0x266e2dd87029263 0x281c214839303cd 0x170c58c889883cf) (w 0x281c25485dd03ce 0x9647785fd004a 0x23622e1c5b50e09 0x1d343ab875301d6))))) (q (q (q (q (w 0x22662da87a88bfb 0x1e9a477c5bb0e79 0x146437149a18b76 0x25cc08746e3870a) (w 0x1bcc024860e92e7 0x30e409b87188093 0xacc076868c826f 0x268e3c6874f0e32)) (q (w 0x1b5e0e183870dad 0x20e24d3cb690ea5 0x3b42f747438e86 0x1d5c03e87c08bdf) (w 0x19fe159867e9073 0x26a65d2889b0df9 0xfaa4d5c10b01a1 0xe1462b49b785fa))) (q (q (w 0x1f024ddc5550aa2 0x4043a949bd987a 0x139c28949c58f22 0xde01b867489cf) (w 0xfb233ac025014d 0xe143d349c98756 0xd3417186e69397 0x29cc56f89c485c7)) (q (w 0xfac07583ed07d6 0x127c1c08bc287d7 0x171c38b46e78936 0x1d5c4e2c7590eaa) (w 0x20fc2a08abe939f 0x7d41018af3139e 0xb0411a826511d2 0x273e2b98716907f)))) (q (q (q (w 0x1d3415584170df5 0x20fe16a883e93a7 0x11da4e9c9d30e11 0x11de3728b3312f2) (w 0xafc4da803710e5 0xde23c847508fa 0x11a23ac2fd16cd 0x1bd2023c26b006a)) (q (w 0x20aa4eac7891406 0x9b40c149d78426 0x279e58c89be93c7 0x132a4f4c77b12f1) (w 0x9439545ff8bfe 0xd6a383c7070566 0xfb203bc21100ee 0x2226336888913a2))) (q (q (w 0x27463d284b30f45 0x1bca4f8cae10f25 0x295425549fd8822 0x282633083789407) (w 0x1bca10ec60b0439 0x1b1a305c3870396 0x269a379c16d1756 0x260c3e949a78b8e)) (q (w 0x19c41f649838f92 0x284610184d89417 0x9f250bc64704f9 0x14642928a43051a) (w 0x16542758bbf0b46 0x1cbc39387370fde 0x1b4c36184530ae6 0x16ec35788ff00ba)))))) (q (q (q (q (q (w 0x945e3872a851b 0x107c5e185a30a4a 0x1cdc02e86d3051a 0x15cc2dd872f0e4e) (w 0xef438b84b4851b 0x1b0c5b486af11fe 0x22b4344866500ba 0x1894208841f177e)) (q (w 0x1cdc2298457051a 0x1cd42b985bb0e5e 0xf2439d428d8fea 0x26d421685a30a32) (w 0x17436984510952 0x1fd414685730b76 0x30606087f48e5f 0x1cbc38386250812))) (q (q (w 0x1d8c3ab428d851a 0xffc4f247078eb2 0x1cbe62a87d287ff 0x1c6239bc96f06ed) (w 0x13f23b1c78d1022 0x17ba408c1cf03a6 0x2704599496f8566 0x104442249e58b22)) (q (w 0x255e0dd89569433 0x1032282c5051361 0x12aa206cb250bae 0x196449244218842) (w 0x10441f74a1b88a2 0xa7a512c2fd1447 0xe142984a278566 0x245e20b89169457)))) (q (q (q (w 0x106a0fcc1f915f1 0x21a452a48c5918a 0x155c44143d387a6 0x21a60df889a8aaf) (w 0x18fc13d83af0add 0x18c435186a50b82 0x4c119854b0a52 0x90435b831b007e)) (q (w 0x208430e8619167a 0xd3c36281050b5e 0x1a1a13dc4b30572 0x2a4c22543af8812) (w 0x6944b581550756 0x6e436988330ce2 0x1cac02e861d0d96 0x243a1d7c025075e))) (q (q (w 0x18bc3f74185830a 0x109c2158409137e 0x14b44bb45298e3a 0x14a439085391322) (w 0x14a60cf842712f2 0x1bac2a5c25b1019 0x1c8a317c5d7134a 0x1c7c317863185aa)) (q (w 0x2cec29d87210e1a 0x1c544bc842b0b66 0x156a317c5830a52 0x138c39085170a76) (w 0x15cc2ca87170b46 0x1b4c36184270812 0x156e294871f00ba 0x1c3c38682130f6d))))) (q (q (q (q (w 0x10e40aa8025159a 0x160c38f855b0e46 0x10e6294862f0e22 0x10e42dd86c90e41) (w 0x15cc31844398b06 0x1c7439084090fde 0x83c27e455b8872 0xbe432585d10a36)) (q (w 0xa3c2ba86b313da 0x16943f785af0d1e 0x12cc2ad87110d5e 0x1c2c39085bb09ca) (w 0xd24204871b0e26 0x1c54294871f12f2 0x27e217cc4390e3a 0xbe44bc842b10e6))) (q (q (w 0x1c3403888248a53 0x94387825504ce 0x156c35d85628ab7 0x165453284e30dd6) (w 0x1ab436186d3055a 0x1c7438a840900ba 0x109c17c89910872 0x15cc29487230b6a)) (q (w 0x240a17cc5290e46 0x12a221cc53d04ce 0xbe402e86d30a46 0x1c8c2b987230b6a) (w 0x2a52291c2f91272 0x1fd4391417982f2 0xd84254845110e6 0x96c277452985f2)))) (q (q (q (w 0x1c7425b87ad0e1a 0x15cc035871f033e 0x114429187230e42 0x1bac256837b0952) (w 0x13be16a82f90a52 0x4ee037813b1135 0x2882294c5b70ff9 0x2fbc561455b85f2)) (q (w 0x160c1908329108e 0xca44ca83a48653 0x1874315855b072a 0x13bc38882f904fe) (w 0x1c84012870f0b76 0x19f439143298a46 0x9fc1ff83ab08ce 0x13bc35788ff0e22))) (q (q (w 0xca42dd80250e1e 0xbe425485230e42 0x7d412680008ac7 0xb7c375825b0586) (w 0x158c2ad85b1072a 0x1c3c30e85db04fe 0x1aac2aa8255004a 0x1394277871100ba)) (q (w 0x16ec194871d06f6 0xbe425685230e42 0x2a6c5fe82c2849b 0xbe613f862b0bb6) (w 0x59e0b481670015 0x2dda194c27f1031 0x20ec3fa856d02aa 0x1abc47f857304fe)))))))) (q (q (q (q (q (q (q (w 0x9438782d30e22 0x1c6416c87230b72 0x15560928a8e8a47 0x30e45ce855b8f02) (w 0x1e22291c7190a46 0x6ba2b1c6f500de 0x162434a41af821a 0x1f5c27287628adb)) (q (w 0x16de47289550fa6 0x16e639080f50f29 0x195a24fc5bd093d 0x17cc0eb84db1006) (w 0x123432483dd05ea 0x119c0f343dd826e 0x16f43ea81e79272 0x12363f485b518da))) (q (q (w 0xb5426dc5b50fd5 0x151c245448d891a 0x8d426f448d891a 0x249c00d808e89bf) (w 0x16f601281b10366 0x123410981e71341 0x11942c8448d85aa 0x18be246808b12f2)) (q (w 0x22c136887f05bd 0x283a251c48d0946 0x22c15f84291332 0x123431784a30c63) (w 0xb7c136808a8947 0x128e24684a30c5f 0x12b231fc5b50f85 0x123404584a31452)))) (q (q (q (w 0x137c16a8b04891b 0x3b4277448d891a 0x16ec3ca44a38556 0x16d439144df804a) (w 0x195e2da879689df 0x11a351c0ed0499 0xe561ca84ab08f2 0x2a6a23cc0250cad)) (q (w 0x21d44358837140a 0x9fc16186370c6a 0x123423c865783b6 0x128c46546a59132) (w 0x21ac14f80e3005a 0x18fc03882410c26 0x11e42e181db0902 0x9435282df055a))) (q (q (w 0x1f9a016cb05091a 0xb406584a38b6a 0x164431884ae805b 0xe7c16f8b0510fe) (w 0x29a016cb05005a 0x12ac2c8837b0d4e 0x12cc54244af804a 0x27042328b33014e)) (q (w 0x198431f8071095e 0x20dc30986170d1e 0x2c1412a80250946 0x9c42e18479091a) (w 0xf9a016c4db005a 0x175c2c8840d1332 0xb6582802d0c0e 0x123e24783e783ce))))) (q (q (q (q (w 0x23840128657119d 0x123416a88dd1362 0x252c1bb44af805a 0x1e0457144db90fa) (w 0x23344be82df0402 0x136c033807d00e2 0x14ec278818306f6 0x1acc27e84b311c2)) (q (w 0x9fc16186370cbe 0x233c16a82d911ba 0x145c25c826d004a 0x1374247848d095e) (w 0x9a2016c3e7005a 0xf9e1ba84ff0a9a 0x1792247c02d0115 0x90411e858504b6))) (q (q (w 0x12be016848d004a 0x136e472815510a1 0x9a4257873707e5 0x12442d8899b04b6) (w 0x7d4101865f11ca 0x122c440825505be 0x136c163863710ea 0x123424782d51342)) (q (w 0xf2c1ca425b805a 0xccc23384470952 0x1acc12d83f307ce 0x136c16386370cbe) (w 0x239424589a10922 0x123424782d505b2 0x1c41f9425b805a 0x23944d282699336)))) (q (q (q (w 0x96c2ee84a9133e 0x119c01688e50116 0x96e016808b11ca 0x404053889f0499) (w 0x239426f80250356 0x1f41f94395805a 0x20244ab899b072a 0x24c416486390bb2)) (q (w 0x137c4d0827f091a 0x9a21cac02d11de 0x23cc15682df04d6 0x38c164863510d6) (w 0x19c0d981b502aa 0xb544d0827f091a 0x16e2134c02d09be 0x23cc2c180a70b76))) (q (q (w 0x120416f82ad1422 0x75c0ed82550a4e 0x21d44358241047a 0x123401286370c6a) (w 0x268425c84df04b6 0x96e134802d05aa 0x135c12d84db0591 0x268413f848d072a)) (q (w 0xb6401684df05aa 0x3042016c02d0116 0x1c8212dc6190c56 0x9c45f042698b76) (w 0xe561cf84208593 0xb5444b43e784e2 0x197c137850e87e7 0x226c2f585f50412)))))) (q (q (q (q (q (w 0x170c1bd81db037e 0x184431f8a910946 0xb429c89b10592 0x232c076808b04da) (w 0x17ba137c4ef08f2 0x9b425181db13b6 0x13bc23c88cb0116 0x12361408ab08593)) (q (w 0x175c22383ab1125 0x160c01280a709de 0xbd44b781d71586 0xdec1ba83770666) (w 0x170c164818309e2 0x9bc29684f505de 0x22c136802d0a72 0x3b40d485f50cbe))) (q (q (w 0x18fc27784791196 0x13bc46581bf00da 0x14e413683950b86 0x10820c1c02d0116) (w 0x1232137c5390a5e 0x13dc17082ff1182 0x95c1bb81d108f2 0xdd411f8241008a)) (q (w 0x188c331887510da 0x55414f825b0c4e 0x9405385bd01ea 0xab42778479046a) (w 0x18fc038837b05be 0x9b41ca85c30842 0x9bc016808b0a72 0x60c045826d005a)))) (q (q (q (w 0x22641668964808b 0x14542de8155058a 0x23ec311820910da 0x11e411a80450536) (w 0x1c41cc82df055a 0x170c0c184210c7e 0x22c29c826d072a 0x5f416d4045805a)) (q (w 0x8d42de825782da 0x14e413683950306 0x128c0cf802d0116 0xb423c804503b6) (w 0x21ac159829c808b 0x29c13f863501ea 0x9426d819f1182 0x137c13482d51342))) (q (q (w 0x60e01680451876 0xb7c26d82ad02dd 0x22fc293416f89be 0x268426d84df0306) (w 0x8ea12dc04505aa 0x188431b82ad10ea 0x6d4033827f1182 0x96c07180ed09ae)) (q (w 0x76c16a89a109b6 0x11426f81830a4e 0x96e16a8c5c8477 0x60c12d823b04d1) (w 0x1160168235008a 0x22c01b886f0951 0x114206802d008a 0xb461d8b04806f))))) (q (q (q (q (w 0xfca022c03711ca 0x2c14472802d046a 0xb602284b7006e 0x253201bc6a31729) (w 0xb400085410942 0xb5460788e4808b 0x303a0c1c02d0002 0x8ee016800105aa)) (q (w 0x202426b808513cd 0x82416386390bb2 0x136c0fa8abf04a2 0x9a416f85dd0956) (w 0xf3c11d88ef1342 0x940c18481162e 0x150402282d505b2 0x43a022c02d0002))) (q (q (w 0x97c022410f80de 0x2022c02d0002 0x8ee016818384be 0x135c05387fb15ad) (w 0x5bc071803701ea 0x2bec13485b10a86 0xb5401282df0ba6 0xb40008481008a)) (q (w 0x12cc153416f8476 0x150c26d85271182 0x42e98afb0916 0x9fc02282d5005a) (w 0x8ec16f816f0756 0x2d4147892a82df 0x12f400a8217041e 0x20443d8856f0ad6)))) (q (q (q (w 0x23fc59e84d109fa 0x18dc31a88210d66 0x145c4608621117a 0x1374259827f03ae) (w 0x157457c81e511c2 0xb54472853d03f2 0xb4000823b008a 0x164c59e425b82de)) (q (w 0x162c2b542699042 0x9a625982690d7a 0x1a8435f8b4309f5 0x96c0aa826905f2) (w 0x145c26e827f0966 0x79447081d70b52 0x14f40fc855d15f2 0x8ec02282d511ca))) (q (q (w 0x1160b7802d0002 0x401283cf1531 0x11602284df005a 0x11412f8c0f1341) (w 0x116016800105aa 0x2afc10485e3058d 0x2c1429e82df05b6 0xb4000808b04ce)) (q (w 0x17c443680451132 0x8ee4ee890282df 0x22c29e826712f6 0x5bc0168001008a) (w 0x96e022862e82df 0x59c1e980d9032d 0x2b2c04482db0016 0x1dec031825115e6))))))) (q (q (q (q (q (w 0xe7c0fa8b1f0872 0x14f412d82030ac2 0x22c016800104ce 0x21a2031c045160a) (w 0x170c03188cb006e 0x96c1018561073e 0x1204277816f0c7e 0x14f41338479160a)) (q (w 0xb400080450116 0x24340678964805b 0xb403e8382808b 0x22e01686ca80c7) (w 0x185206cc02d12bd 0x59e0e781d1039a 0x1b820b7cb5d0fd1 0x196c36686df069e))) (q (q (w 0xddc01f807b0b9e 0xb4365866106e2 0x9fc11c878a83a3 0x2e3a11cc02d0f6e) (w 0x8e212dc58500e2 0x6cc0da815501c6 0xb424d426980ce 0xa9e016859a84df)) (q (w 0x165a164c02d0b29 0xb42a942cd805a 0xdc6016854e85c3 0x15421c1c02d0b4d) (w 0xb42d14395805a 0xf4e016849c879f 0x17e21f9c02d0931 0xb43074447805a)))) (q (q (q (w 0x122e016868c88f3 0x194a246c02d0d35 0xb402e448f805a 0x12660168a3a80bb) (w 0x1aba24dc02d0c39 0xb4362449d805a 0x128e01685ae8943 0x1b62257c02d0d51)) (q (w 0xb436d44d1805a 0x136e016877489af 0x1ff226ec02d0f39 0xb440c44df805a) (w 0x13c6016882289df 0x24ba287c02d0d6d 0xb44124515805a 0x14be01688948a4f))) (q (q (w 0x22ca2a6c02d1055 0xb441d454f805a 0x154e01687488aa3 0x214a2c5c02d0b49) (w 0xb41ad4593805a 0xaf601682bc86b7 0x25722c0c02d0b01 0xb43db4595805a)) (q (w 0x3e016800e8b2f 0xae22cdc02d0df5 0xb44bf42b9805a 0x169601688aa8b47) (w 0x157a2d3c02d11d9 0xb4024455f805a 0x16a601686008093 0x2a322d7c02d12e5))))) (q (q (w 0xb43a145b5805a 0x16ee01689d28b73 0x1a1a2e1c02d11ed 0xb44d145d3805a) (w 0x17be01686e68bd7 0x1da2fac02d1375 0xb44eb4077805a 0x180601689828bf3)) (w 0x307c02d0dad 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14647012050793696149510),(7,17780452848009533727254849870780121106),(14,752188008854315146),(16,1112489175263993910),(17,1108004270019068039),(18,183),(22,129),(26,116561923940489),(27,1013393482733314071),(28,10551893420373096783894),(30,123314123386405015691821122),(34,70729060295438732255977610),(35,954877483903320209),(36,9297861653862831292448),(37,13624279181),(41,15906554061),(43,128657223172267),(45,2028404384167642876792489273040902),(46,413),(49,355810211233259546),(52,711654513233231905),(53,563013732679901276),(59,3800385095994014294027),(69,428),(72,95668115996815),(73,12618009843415447429145),(75,172634801659954),(76,1080987070233444441),(77,65591937160266257146192015),(78,118209245339783),(83,14362787926),(87,16912392270),(92,2028471242300489109506482273075206),(93,129207381516427),(94,8296213649545309759541139105619982),(96,15101263997),(98,8389492828),(101,138554640253159),(106,126034796605192810220724249),(108,62129386946608),(110,66498742214450520209424524),(111,65289816381322892860866696),(117,1035914781552861214),(124,9298167931629888307354),(125,1053925882802413623),(130,3416435),(131,118477903405421912725274630),(135,100949475365900790123454481),(137,9076838534540707905737),(139,1108004270018519175),(140,71939720181062679454105639),(143,37783101309046414865981457),(145,130857320497334),(146,118208171483271),(154,623994323983120669881353519152),(155,8264852999535111446559),(157,55501070202298671326601762004529307665),(167,8781564506578871238795),(171,1008893188151312417),(178,163425615864559321056148537350),(179,247723820377620494),(181,14362001441),(183,1080992568865276009),(186,132506251927705),(188,842273197621764235),(192,990910129280344198),(193,1450030),(194,1711436580092354587),(199,14832328853),(206,117570471175457090184601610),(207,15772475607),(209,1139534415347245265),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(214,968361341193633816),(215,63173790382140118545875079),(219,132505379938449),(232,20771540456120803867684925966328782866),(234,1819509228529090594),(240,1324114368627269638),(241,1071953480082636935),(243,16980517089),(244,100949475365906288218857486),(245,8781708649253664145547),(247,8855450582957910327440),(251,8855446079355061403737),(252,8781704149504139591855),(258,1049453074198962316),(268,163425616307353245215308726278),(269,11745353881),(270,14905446625006609326090),(273,129207784300683),(275,102266259726495),(278,130305752514731),(284,2176963524517500731407),(285,1135039613222338736),(294,123709487775768),(299,16912736411),(301,8486322008206566809615),(305,132506654728362),(308,716104780036300815),(311,1585320401323098144),(317,1427416490872854581979107158318139087715090466),(318,1000367381292070781084506619938),(324,14161461427),(325,10551803339584254976022),(326,85770296500252),(328,15532680958410100195348),(329,711652309847171095),(337,6862873421734660751393),(338,963872585039945786),(339,206715166064696),(340,120960708993171),(341,963870386419859479),(343,508960090113040416),(348,58830449360938),(349,1139539913442271447),(350,4990062091780815668129135778275350),(356,206715971502168),(358,206715971502136),(363,1040450275608019079),(366,716158662213771398),(368,1657386792527724592),(369,55497419007054343252594314072614830150),(373,14794739153262386675778),(380,130875112096656881810341943),(386,12027664488512367419398),(387,139102315061402),(388,12027736550504451858438),(390,1139543212648243404),(391,9076870067985174945927),(393,65289927305007554123473030),(401,9076793497994342793366),(402,842273197286178962),(404,576519580135383087),(406,120960642089162),(411,113647513365766309310562358),(413,1486230763086635018),(414,1486246156249423882),(417,1062978718434410635),(419,128656887865482),(421,1486232412488294410),(428,100954603745421208274419759),(429,463901001343385614),(430,13624377485),(432,123709555286161),(434,1693422185206972441),(435,8154384215269987958920),(440,1657386792527921232),(441,12322785372643846045710),(442,1504246261309063182),(443,1504246261309030414),(444,1504245711217672206),(447,123314603015258981840576578),(449,208915598770268),(454,747788327911460538984306098190),(458,1657386792527921200),(459,1414189110826254383),(462,1085494517279621265),(467,131956429430928),(468,12987016787981905813536),(471,4401669159974907956794270645690390),(473,1522263958689046546),(478,13652112894997371207764),(484,129207717511373),(486,1053959970884829322),(487,208915598835820),(489,1585320401323032608),(494,1459108630272185119552706228672643398657729807295665356822),(496,15101305018),(497,3187019),(499,132507124899985),(501,103371643899066700337438802),(502,1540279456911474710),(503,1540279456911376406),(504,1540278906820018198),(505,1585320401323098192),(507,120960373588107),(508,1108003719926718487),(511,9076834030941080535249),(515,8634085150470546735193),(518,16175079577),(521,12618009843414642122777),(522,62476251390327747775676329710550679586),(525,123314123386405014953541657),(526,83568857112654),(528,1085498367181193392),(530,123709018439833),(532,132506252443860),(538,9335137998014879834326),(539,123159866687640),(540,1135039612953886895),(541,1253521),(542,1008925627301560472),(543,94909310753744476157894682),(547,17594266599438),(566,14832697501),(568,138554573168861),(570,13208377722364716834895),(571,123709487816849),(572,53332488683552),(575,139103053611165),(576,1441945),(578,15100747921),(579,555396320233986056471815483610283811291146),(580,10551974491763392094230),(581,30790016974870),(582,47832447205401),(583,396364600662482975),(585,1139543212648169617),(586,500916249433730844048614312445708524388418),(588,113652309221987349571502152),(589,432),(590,420),(591,1585320401054597152),(592,416),(593,424),(595,1085495067505197165),(599,522465391034163225),(602,194620672491619),(610,123709823746201),(611,13651725580481950498866),(615,122406174417886809864421391),(616,32438948806682),(617,9113741038131101425834),(618,7895909108658951888924),(619,17594266632214),(621,58830784872486),(622,7785431122),(623,3959832602),(624,1040455773166362759),(627,18777475348516194578546800924689514502),(630,1621357445551800392),(631,58827831918639),(632,3959832618),(633,8523368653936024666248),(634,8892402623948604932272),(636,9297870667660967288857),(642,1085496718316363947),(644,8670992147220174094495),(647,26391433527334),(649,247614305056154502556540813318),(650,25233760344),(654,8855148809893817745441),(656,96217939026059),(657,1008924524231794712),(659,463901001410535438),(660,563012079788113946),(663,355810211233259542),(664,563003285104230429),(665,1139534415615697111),(666,16107659447),(677,4612194984014454841361),(678,3959767066),(679,3948067150369521066031),(680,3959873562),(681,508963937799495697),(682,118208171483274),(683,1085497817961980074),(685,14429708433),(687,48384350666774),(689,819734300642762767),(690,128655411232915),(692,702645109988270111),(694,1085496718249345206),(700,1666400588180938805),(701,37783248910037095853604898),(703,995414277253963912),(704,594280738806936846278479700010),(706,8486322008206566809616),(707,126458267099283),(709,6980042808),(711,940945655755223049760129097776),(712,132506252443863),(713,56220880485794931382935574),(714,747786514375157185341655736334),(715,32439284351002),(716,1040450275608043655),(717,463919145969901590),(720,109417084915129649931599914),(721,1585320401323089952),(722,5682034072250747191318),(723,17044175241230),(724,7785300018),(726,5801363412875189371982506428325920),(727,4169428079254035374094),(730,1711436585663029293),(731,594280740356571456852512661551),(732,1080947479962943520),(733,64684246675877802044678174),(734,7895990177304360976528),(735,4280081524847844720672),(736,14351864145614343323654),(737,481917599077490714),(738,14499438098204019736582),(739,138549069258782),(740,1747451634491162658),(741,8855274904080005603375),(742,14942159955973048975366),(743,15089733908562725388294),(744,1842027226665943074),(745,63777580441625),(746,1008923976758140986),(747,15101305032),(748,3514655),(749,3547451),(750,15101296841),(753,15100780571),(754,8855473083357954695207),(755,1693417238075727897),(756,3514649),(757,8264961087025680482354),(759,8276094665860160089353458796740640),(762,911200040096166663786538475568),(763,1819518574713471015),(764,58827831894042),(765,30225248662413102389936152),(766,108207716328610264363876382),(767,59485062437019639940397353020015870024),(768,106393958637285244888809504),(771,9298244509318174744777),(772,1080950778497736734),(773,4722803380417313579025),(774,10671595535),(775,436899746691670033),(780,3547439),(783,213862125977699),(786,8389328952),(789,3547447),(793,1630361895557636173),(797,14020088509751603503133),(798,1058442130840871051),(800,1058448728984379531),(801,1053963273446785228),(802,10551803340134145040406),(803,14942313105852063088706),(804,10551929453568162258970),(805,15052993570294320398402),(806,1071985917487825005),(808,1053960520640651402),(812,14765211723),(814,3383631),(815,3481935),(816,3514703),(818,3187027),(820,259998541189180248672323338274),(822,3383639),(823,3449175),(824,3514711),(826,1753174),(828,53332488675408),(830,203418040418354),(831,34155954870285056608567321),(832,3514721),(833,76171182144862937690120394),(839,3449191),(840,132506923581645),(842,16510755051),(844,15906463915),(846,3416427),(847,128655411044499),(851,12322888959833724805134),(856,3481969),(857,3481963),(858,1414162721943052317),(860,13208332681418425950255),(864,10671472667),(867,10671595662),(868,16510755047),(871,1040450275608092807),(872,990879339733221515),(874,1135030265761988697),(878,508960090381549647),(879,1504253408134668358),(881,37783101309056311812685853),(882,123708816728209),(884,10671595670),(886,138554169532522),(889,10671595655),(899,76171181784504590567866398),(916,3652689537965578338310),(919,8486511163792654278743),(921,138550679666742),(941,14765604947),(952,15101198493),(953,14832836817),(955,123709890674742),(956,72846451619420630209118346),(958,1139541563380875469),(959,842274847090663563),(960,10671497355),(961,1112516116586635318),(981,12987016787981905428497),(982,9298240006267967332527),(983,15101264029),(985,1008893188419747873),(994,8782877617357913024864466516492302),(995,1062978719843737770),(999,684626312023171088),(1015,63779258556504),(1016,12322934001327489499206),(1017,196819561537571),(1018,1024092),(1019,11142342353119804121105),(1020,3383583),(1023,15101264025),(1024,1585320400450560032),(1026,119311441690777),(1027,71939757254709658328088714),(1028,10551803352778528759833),(1029,1693417239149863000),(1030,4612194984014454849553),(1031,53332220182560),(1033,53332488618016),(1034,28455182449),(1035,563012083009732650),(1037,1974425),(1038,247607957310063223079140941863),(1039,8855148803293056737310),(1040,3481959),(1043,111610229284998),(1044,1108003719927636118),(1046,2547999),(1047,1071953480082612263),(1048,1013430876397731993),(1049,3547423),(1050,129205167054990),(1052,1080950779504091151),(1054,62129319903288),(1055,842269348190101534),(1056,139104664428764),(1057,11142315338119512449038),(1058,12987070831177165439005),(1060,10551974489564368805902),(1061,1085498363892047953),(1062,123709823803595),(1063,15101296794),(1064,16980385946),(1066,15973802199),(1067,118208171557017),(1068,118208171548814),(1069,716157013415608374),(1070,563003285641101341),(1071,2176940998273362272278),(1072,123709823606943),(1073,86871955701790),(1074,391851654448078873),(1075,1974456),(1076,10551893411576533925905),(1077,3449143),(1078,3416379),(1080,72539681625894416395173932),(1081,139103322218696),(1082,3481903),(1083,1058470171004715162),(1084,972878686461304982),(1085,15906521293),(1090,12322780866295170981919),(1091,10671579270),(1092,124825907809688310046449686),(1093,1040449725516693654),(1094,9298167905237917990945),(1095,1053968771675086944),(1096,1139534415347220690),(1099,9335137998015013798062),(1101,10551893412126692392977),(1102,8892402623948806291632),(1104,16980353224),(1105,1396148323769171990),(1106,1008923976489705526),(1107,3416445),(1108,911200040096166688525550100510),(1110,14315123807345938333762),(1111,87421510426771),(1112,102815008759955),(1114,111834936554358917139660850),(1115,12322785372643577421855),(1116,118210050646163),(1117,10551803340134145040398),(1120,172627285434394),(1121,14429708435),(1122,136129065463146919049809389030130734678022),(1123,139103322128538),(1124,131956428898385),(1128,116009148244110),(1129,111225787599529900205940815),(1130,1062978719843836079),(1131,2158003661430264906565246617357488003359393888857611157510),(1132,1612350795918393382),(1133,1053929181136314398),(1135,923324245609709708),(1137,8486340030308973068315),(1139,12322933991431280402446),(1140,12349464721),(1141,138554573168849),(1144,87421577535639),(1145,1396148323836420118),(1146,1071953480082743435),(1148,74659803275195596707946638),(1150,972895727079022663),(1151,3449203),(1152,129204025663563),(1154,129207851507887),(1155,139101778206877),(1156,1085498363892047977),(1157,108202698242195238399959087),(1158,128656954572938),(1159,25502392412),(1160,118211661627592),(1161,8892384588107202551974),(1162,117660294701195),(1163,1540278906014588953),(1164,117661301424274),(1165,1414190210337841178),(1166,120960843423946),(1167,12550660238),(1168,9335106467319258972364),(1169,123709823811729),(1170,12322934001327489499150),(1171,963870386017198219),(1172,6715398548333900587023),(1174,264949393987766175309473398790),(1177,139103322177681),(1178,16980385945),(1179,87421644644487),(1180,139104395993304),(1181,11142315338119445266446),(1182,1666385743700254775),(1183,842273196212371499),(1184,86441406191729420733243409),(1185,1085498367650955439),(1186,828749753080815751),(1187,94018915745931),(1188,120960373448863),(1191,139102315430088),(1192,120960373448851),(1193,139104060408020),(1194,8486511180284925698087),(1196,87421443301514),(1197,1071952929722867854),(1200,8781695141208057757833),(1201,9076834030390988685446),(1202,102816283967647),(1203,716156463526068362),(1204,1085498363892015185),(1206,10551893420373029634070),(1208,129207717478605),(1210,14094540954),(1211,132507124990160),(1212,123709622509772),(1213,132506923262127),(1216,123709890961623),(1218,123709823098936),(1219,139102651064474),(1220,128657626071123),(1221,87421443260561),(1222,1507377),(1223,10671562897),(1224,132506252378321),(1225,16980517069),(1226,15101264077),(1227,87421510361227),(1228,123709421101208),(1230,9335151511563212128460),(1231,76473413581743949532987592),(1234,123709823754385),(1235,931007080355455601385994125342),(1236,708169407630230618701450911766),(1237,64987511238522682488291475),(1238,128657626120396),(1239,138554371817693),(1241,13356005721448725102666),(1242,123709622419609),(1243,12618036865563303231567),(1244,76171219038350535756062928),(1246,1080990361923018823),(1247,1139539913442230472),(1248,132506252452049),(1249,13577312604388730871887),(1250,1135035759561941022),(1251,1507473),(1252,1540347076943732758),(1253,8855274878243026100282),(1254,1441929),(1255,8389533803),(1256,1053968769124950074),(1258,86444911365836851571318810),(1260,62871669684262096637902986),(1261,1441849),(1263,16577863888),(1264,10551929453568162258958),(1265,16175128784),(1266,132506252402892),(1268,8892389116998886039767),(1269,130307229155533),(1270,1612350795918622790),(1271,129207381934285),(1272,1053968768856514614),(1273,13355924648406880313355),(1274,1071985919098724522),(1275,11437373169657520209951),(1276,139104395952333),(1277,9335151511563212128465),(1278,576514084456497184),(1279,100949475365906288218857546),(1280,10671538315),(1281,123709018407069),(1283,16980386000),(1284,1932087675817869326),(1285,1932092624492707862),(1286,8781492448984833540251),(1289,16175128791),(1290,309519165997517732023196090402),(1291,503635517382986469031684295042042054410274),(1292,12987070831177098330141),(1293,100950988043956329078448142),(1294,82209907469565501607387150),(1295,1974329),(1297,1540284404713701398),(1298,12618036870511105531926),(1299,1396146123604959254),(1301,4612194978516896579613),(1303,9076811512392046551190),(1304,1507465),(1306,14462706768234112671750),(1307,6715330998190666883126),(1308,9076870067985174044711),(1310,1058448728716075162),(1311,9076770979996205572249),(1313,309519165997612314212440637474),(1314,139104060408025),(1318,1085494518957662409),(1319,5866744739803985289270),(1320,123615100291544634567647238),(1321,7504778787480530071051522846064674),(1322,123709890822301),(1323,1085498367919333552),(1324,1085498367650955409),(1325,115462278439071),(1326,203418040549458),(1328,1112521610857103526),(1330,16174743697),(1334,7748474781956610146442),(1335,16174489745),(1336,102815008776326),(1337,12617969311018801094687),(1338,127005405601962),(1339,819717261098623030),(1340,66498447057536491931697290),(1342,711654512695975969),(1343,139102315413658),(1345,1666395640378646583),(1347,711647911263723535),(1348,1950085030084952078),(1349,98416425255046),(1351,118208171425926),(1352,86871082655759),(1354,842273197621723275),(1356,16510754991),(1357,1396148323836420134),(1362,129207717437594),(1363,837756402579128347),(1364,8855274911783164182555),(1366,9298167905236373741599),(1367,9298240007917839073450),(1369,96217938968711),(1370,96217938993287),(1371,10671562899),(1372,842269349062525062),(1373,1085464278964977830),(1374,972895730300797075),(1376,968376735967305887),(1377,1108013067185733798),(1378,101716571013262),(1380,702645111263797276),(1382,16510673071),(1386,118208171581587),(1387,8633913997743331991694),(1390,138548129734672),(1393,6493956555211755569288),(1394,828759648484114580),(1396,15704776851),(1397,819741997224288271),(1398,123709823754381),(1399,98416962257043),(1400,15100256345),(1401,76171219011303095710113958),(1402,1711436585663078508),(1403,129207381500043),(1405,1071985366658392239),(1407,1085491220020134100),(1409,13355929156955920621615),(1411,837753099548024890),(1413,6288294709540321106910483858055195),(1415,123159664853081),(1416,711652310518538270),(1419,16510705839),(1420,131955691233424),(1427,8892344068353730928655),(1428,968361341395034254),(1429,14094123101),(1430,1080963972637270070),(1432,15100780698),(1433,123709488234700),(1437,15503909039),(1438,1612347497450889254),(1439,1134986279256858705),(1442,13208332681419566997542),(1443,1071953480081793039),(1447,15503646895),(1448,14094123083),(1455,11745353867),(1457,138554572185712),(1458,1507503),(1462,1012654900665982928595003260938),(1463,120959836577949),(1465,1058470170803429546),(1466,8855148803289835233310),(1471,15503581354),(1473,123157852962846),(1475,129208119943343),(1479,1035927975088218151),(1481,1071953480081825831),(1483,8633913996085943459883),(1486,702645114417979425),(1488,963870386016215063),(1489,69518842685763405895426071),(1494,117570471193471488694116358),(1496,8634112112688173015079),(1498,109412398870107956040917039),(1503,122408351372412926619615298),(1505,123315045737123898500644930),(1507,15089887043596923011106),(1508,87421711753363),(1510,1914089222441812010),(1516,14353233284986410025044),(1521,123705595469969),(1522,1693417239149862968),(1523,108202698242201285848326219),(1525,87421443195014),(1530,1433753),(1535,123314123386407213708361757),(1537,1013430876934668433),(1539,123709823328401),(1543,1139543209359573167),(1549,6862891410292029530143),(1550,13208350699117684908079),(1555,837756396002205711),(1556,911200037070355696843114283038),(1562,129206240559238),(1564,711654513232846881),(1565,139104396075239),(1569,837753100084912186),(1572,1134992874514653262),(1579,1135039063197065294),(1580,72541305245629223711473697),(1581,8855139800492855271457),(1586,990907380299702411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182a308c02d134d 0xb44fe460b805a 0x9ee016827a8c27 0x163a1d7c02d075d) (w 0xb4194458f805a 0xb601683dc8653 0x12721c6ca910719 0x25ec3d643dd90d6)) (q (w 0x8ea30ac2d5120a 0x11211dc53d04ce 0x945608325152a 0xa82022c17d0c2a) (w 0x5542a8461587ba 0x187613f848a8c2f 0x188625184b31799 0x1e8a313c7bd0f7e))) (q (q (w 0xb82317c7a509b6 0x18c63ab874f103e 0x1d4c3aa88db1605 0x18de2728b3c8c6b) (w 0x1e120fcc1ff03f1 0x18fe3d287a3183a 0x1e9c3cf82af0f35 0x195e15787888ca7)) (q (w 0x6f43aa46878f2a 0x9fc2e1468d8e76 0x1a6e22084008b87 0x6d400f804d151d) (w 0x71c23c46a18802 0x1e34387816d0e56 0x1024228842b085e 0x114445087328d47)))) (q (q (q (w 0x1a8622086a10d46 0x7243ca8a6f0de9 0x1e3421b84790dba 0x281c395840908a2) (w 0x1a840b687f50f2e 0x10de3b984510f12 0x281c3c681bd08f1 0xb7a350c72b0e8a)) (q (w 0x1c3c37a8271028e 0x1b740e381c90f2a 0x1e320a3c40908f2 0x10dc0a386a388ce) (w 0x1dcc350872b0f12 0x1fd43cb84510812 0x216c387414788a2 0x11e40de81c70e8a))) (q (q (w 0x1fd43cb85330f1a 0xf6c2048451028e 0x71c42e41478e56 0x114416a87328d43) (w 0x273c21c87948d4b 0x10e627187970f26 0x1574354c517079d 0x24143d6455d84ce)) (q (w 0x138c21c85410aba 0x17436186d30592 0x102416a87970ae6 0x195c36487948873) (w 0x215a2aec5830812 0x1c3c37a812514e2 0x6f40e381c90e8a 0x1bd22aec72b0aba))))) (q (q (q (q (w 0x1fda356c1c5134a 0x1e5430c8155127e 0x1e2429d849b00c6 0x1bd42c180010b66) (w 0x1abc43087448d5f 0x1ab44d28181000e 0x1e344bc842d049a 0x10e4352872b0aba)) (q (w 0x1fbc21487948303 0x109c16a87970ae6 0x6043c886a50812 0x10e622d87f48303) (w 0xb543cb455d8e56 0x6060c0878d0aba 0x1a9617882ed137d 0xb2422e82b51485))) (q (q (w 0x15cc3fa8625079e 0x1cac20487870eba 0x1ab602e86d30d86 0x1e5435681a30f2d) (w 0x93421384290956 0x10f20d1c147085a 0x19a45f3442985da 0x85c10785770696)) (q (w 0x27c431083bd09f6 0x23fc347875d0f22 0x199c25186b3093a 0x1e3c45683e305d6) (w 0x1e5210bc4f70f0e 0x293434342eb855e 0xf6c27b84b9042e 0x85e18a8409101e)))) (q (q (q (w 0x1e4c1a5c30d0d0d 0xd2a10bc409042e 0x278c4f8434b8812 0xd2c3c9899d09f6) (w 0xf541da894f0666 0x145c214821705e6 0x116422a837b148a 0x203c359879708a2)) (q (w 0x102425186a108f2 0x71c09681810f0a 0x60639581a30f1a 0xafc53b8a650f29) (w 0x9bc1f981c90dea 0x125c4c682e0842f 0x291428b82bf0cae 0x51c10b89930f2a))) (q (q (w 0x19ec35584390f2e 0x604387880500ba 0x1cac20481a30f1a 0x6062048656828f) (w 0x2b3413384d30ac1 0x2e5c4f880010a76 0xccc11684ff09f6 0xcb20d1c5170f26)) (q (w 0x1acc0d18217923a 0x29140a382d50946 0x51c0c08795086a 0x127c1bd84510922) (w 0x17433d41818812 0x1bd20c0c1810347 0x7243a2870f131e 0x604116c1bd038e)))))) (q (q (q (q (q (w 0x8b423c41818e56 0x6060c0872b0812 0x1e34233884d042d 0x7ba1a5c1470302) (w 0x6d42ee81e70106 0x26d415581770016 0x112c02a8a4500a6 0x1e3423382170696)) (q (w 0x15607181470302 0x20c12a802b0149 0xdec3ca8b1905c2 0x2c50381e71122) (w 0xfdc145874502ee 0xb541d587850896 0x1aac2ec867107da 0x26d4387805d0116))) (q (q (w 0x29141ae851700a6 0x85c053872b0812 0x51c0c0878d08ce 0x224000405380aa) (w 0x5540bb843f0016 0x6d40d88861009a 0xe7c3ca40558792 0x16c20a84ab0dea)) (q (w 0x6241e7845108ba 0x4bc0d881550316 0x3a40798131056a 0x1e1c3ae878f0e1e) (w 0x114402a405b81c6 0x1cac02d89b5121e 0x126c2ed86d30bda 0x29c2b9805d0d86)))) (q (q (q (w 0x14c3cb8625028e 0x1e5202ac0e30812 0x10343c9805b939e 0xaac074c9b50792) (w 0x14c3cb814700aa 0x14c2ae879680ab 0x1e340a380e881e7 0x4be029879701e6)) (q (w 0x246c181815f0171 0xad435685d109da 0x1e1434b812f0e1e 0x117c4a4864b0c8e) (w 0x1e3c48783cf08a2 0x1b4c39587870eba 0xc6c312849b0bb6 0x17436182c90abe))) (q (q (w 0xfb41d683ab0ae6 0x19c4079878d00aa 0x102402987970116 0x1c3a097c147014e) (w 0x1e3402a8573075e 0x29c029879701e6 0x3a40978745028e 0x14c3cb80f30f1a)) (q (w 0x1d40d54055828e 0xeb44568513175a 0x157c1f6831b05fe 0x3a604586710bb2) (w 0x1e5437a856311cd 0x19843a2840d0dca 0x16d430f40f38f12 0x9e415b85fb0c5a))))) (q (q (q (q (w 0xfa417e867d09ba 0x1e243c280e901e6 0x1e1c3ae878f05a6 0x23fc369808b0e8a) (w 0x17436182c9093a 0x4b420486250ae6 0xd2402a842d014e 0x28740d440e9936a)) (q (w 0x1bd44948549037e 0x9b4135825f0f2a 0x3a438783cf05be 0x1b0c36985d90592) (w 0x17404582ad0bc2 0x1d1420485730c4a 0x3ce16c879681d3 0xeea074c05501d2))) (q (q (w 0x5b422481970186 0x2954501835706c6 0x10b421989b50862 0x372061c05501d2) (w 0x29e206ec2f306c6 0x109c1eb89270136 0x6cc0d880dd05e2 0x5b423485dd0956)) (q (w 0x3a402a80c30137 0x37616980548187 0x15416c890f0f2d 0x285a074c05d0da6) (w 0x273c275852504f2 0x219c3ca8a430fde 0x1e1c3ae878f079e 0x115c22982c9055a)))) (q (q (q (w 0xb643cb85730c4a 0x1e3402a840901d2 0x17436986c30186 0x3743c2849d11fe) (w 0x984042825081bb 0x4b60f2854301d3 0x1e32097c67b093d 0x11fc439872b038e)) (q (w 0x49456a82dc8263 0x60616c872a828f 0x14c1b04189838e 0x11f439581c50dea) (w 0x1c3c09881890f1a 0x1bd40e486a28263 0x4c60c081310876 0x71c3c680531265))) (q (q (w 0xb6421d870f0e56 0x1e3402984a88313 0x1bd416c872b0392 0x2652029c1310312) (w 0x8b43c641318186 0xb6a098c72b0262 0x248c1e580531292 0x1c3c0e3878d0952)) (q (w 0x1e320c4c72b131e 0x7140e4870f098a 0x4c439581890dea 0x1e3460386f48263) (w 0x6e40de81bb0e1e 0x4c639581310e8a 0x175c231839b008d 0x114402987328313))))))) (q (q (q (q (q (q (w 0x9ac05541318262 0x62e0c881308157 0x292051c0a305bd 0x28e05580a304d6) (w 0x20604080830015 0x27e051809f05bd 0x2b2051c0dd02a5 0x9ac051809f0316)) (q (w 0x36c0c98c02813f 0x27e15f809e8147 0x295403080a11061 0xc404f40338066) (w 0x7f44ac81488063 0x12a204fc4810da2 0x70c3c680a18186 0x1bd4098809f0e8a))) (q (q (w 0xe9a04fc2bf0062 0x27c018813108d2 0x62e15f81528157 0x2ac0ba83a30656) (w 0xd7c3b980310262 0x11ec21240ab813e 0x5a433c885a82eb 0xe1c0e1874508a2)) (q (w 0x2ac0ba878d0f12 0xc437a8131013e 0x6421b814a8327 0x256400581b1036a) (w 0x70c3a28bc90326 0x27c05581750f1a 0x6601886f50262 0x27e09889590dd1)))) (q (q (q (w 0x1e5408f8af70f25 0xb4c16f878504da 0x4fc0a181410afe 0x14840b4876f0362) (w 0x4c40298797013e 0x1e2400c80310dea 0x70c3d7878c8033 0x1bd409880190e8a)) (q (w 0x70c3c680c30062 0xc437a80190e8a 0x26d4051814a8033 0x11443fa403180c2) (w 0x14c060879680c3 0x18943cb409f8186 0xb7c1568147161e 0x1d140e586f504d6))) (q (q (w 0x1c3c04f878d0382 0x6602981310032 0x28204fc15509ad 0x167c40940a188d2) (w 0x2ae1bd86788147 0x54a060c15b0aa1 0x20f208fc2bf0052 0x8e42d341318822)) (q (w 0x6642338136828f 0xa8c3cf414b88e6 0x5d661c874e82d3 0x31620c9c2ad0915) (w 0x71c26a8047036e 0x1e042aa82ef05da 0x11cc233817508a2 0xb7a0d5c8a10296))))) (q (q (q (q (w 0x64e13f826b0326 0x5ac16a80f50f3e 0x119c0d5802500a6 0x11cc23381750ab6) (w 0x2ac023414b8296 0x148c0b5846b08de 0x119c228814b0e32 0x71439a404788e6)) (q (w 0x11c5ce86fd0e32 0x259a023c47308ce 0x24640d881b300a2 0x1e7a055c155156e) (w 0x11c05582d50aa2 0x2b92029c02500a6 0x6c415f82df031e 0x14e02380530222))) (q (q (w 0x102446481a307e5 0xb7c0fe826d0afe 0x1ecc029804708a2 0x1cb40e486f680a7) (w 0x11c15f80528157 0x17dc2b5405388ce 0x1a5c24c414b896a 0x1e1c3c78bbf0ae6)) (q (w 0x68e2b984ae831f 0x1e5c39188650f51 0x1e24175878c8357 0x3d447941b78032) (w 0x12720f7c78d0f3e 0x2e4c16141fd91fe 0x8e613f8a9b045b 0x94a017c02f0291)))) (q (q (q (w 0x4a2130c08903da 0xb3c24081b10d3e 0x2240128b8714ea 0x2432094c91f04be) (w 0x94192428b8512 0x4a609480008547 0x215ac2670001 0x262426e42b7808a)) (q (w 0xbb628c862085d7 0x8e2181c53f09b1 0x30743804239855a 0x1d3a1a4c6f50dfe) (w 0x1bbc3ab87070722 0x704388434b8eaa 0x1144409435f8e8e 0xe8e211871e86c7))) (q (q (w 0xebe37b83290e01 0x5c4402805f11bd 0x14093812b0286 0x28c40a9405f804a) (w 0x49c0a28a308287 0x49c0c58025000a 0x51602f8025000a 0x18641bb8b8f047d)) (q (w 0xbd4045849b0cc2 0x9412a81ff0662 0x179411b87f68317 0xe342ca834b0692) (w 0x12743478a9115ee 0x81c271849b0c32 0x1401281f10316 0xb4c0008a9105b2)))))) (q (q (q (q (q (w 0x62e25488c9074e 0xe9c0c5830b09e5 0x8a402c418b8952 0x62c1798af70682) (w 0x53a02cc2d30122 0x2fd402c409180a2 0x4fc0a0805f0256 0x94002812701b6)) (q (w 0x271c0a28191032a 0x1409381450282 0xafc0a14059804a 0x49c02f8059031a) (w 0x49c40d8025000a 0x2a2202cc025000a 0x17e287849b04b6 0x36e178833f0659))) (q (q (w 0x8f403386c10b85 0x4109849b0c32 0x1e343ea825504ce 0x289a093c79f004a) (w 0x5542fc413f81ea 0x50e19480008283 0x516012878d0faa 0x126a0a7cafb05bd)) (q (w 0x514012878d05f2 0xb7c093879f055a 0x7bc0534127824e 0x2c55b88c30e32) (w 0x127443580870112 0x62e07188f2828b 0x1e7c012878d036a 0x5f40a2849d10d6)))) (q (q (q (w 0x2ba40054145804a 0x5140d980870112 0x5161568b64810f 0x9542c74087810e) (w 0x4da0c6c2ad05be 0x26a20c8c44705a6 0x19c16987b915c6 0x9fc3cf877f0322)) (q (w 0x126c2f5883304e6 0x1c64076820103f6 0x1e34043874f057e 0x8ea043cb65004a) (w 0xa5c166419185aa 0xb941738a5c83df 0xb543da849d11fe 0xb94173893c83e3))) (q (q (w 0x7c60f8879903fa 0x7c60f880250f0d 0x3960f880e516d9 0x7ee26588fd0add) (w 0x161c1dc811d1115 0xdd432e812e823b 0x7f62118478825f 0x2cc2103c9a512f1)) (q (w 0x11dc382422982da 0x13e40e081bf0fb2 0x1040ce423b8eb2 0xb2212dc1f100c6) (w 0x9ce27484cb0632 0x254a114c22905b5 0x139415342e58d32 0x74c5a2876685cf))))) (q (q (q (q (w 0x1cbc3e442f1839a 0xcc6208849e865b 0x28d219fc5d90115 0xdd41bc85c50702) (w 0x22c223866101fa 0x824268434183e2 0xa7441681a48693 0x20e45388b28834b)) (q (w 0x943ca434b80ce 0x5fc30b87a686f3 0x1c0a0bfc0250f2a 0x6f40dd87d7090a) (w 0xe3639e87570a3a 0xe9e2af836d101d 0xeee39e838d10bd 0x1732143c025050d))) (q (q (w 0x27dc15085f703be 0x1d5a1dec1f10202 0xd2c1ad43bb8776 0x1eb455780010412) (w 0x1f9425b85b105aa 0x1c545888b0646 0xa143ca897512a2 0x5fc0678009121a)) (q (w 0x4042234323850e 0x1d5c41c838d0697 0xf560bf800115de 0xb4c1ea89050f8d) (w 0x1e544ba85370596 0x33c004890d050a 0x20e41a540cf82fe 0x33c14342858eae)))) (q (q (q (w 0xa1c16a83230f9a 0xa1e169838c819f 0x47416882090b01 0x4763e0817f1116) (w 0x4743e6810106f1 0x1f043ab852f01c6 0x65445880e0823b 0x3464a480d107b2)) (q (w 0x8f41bd82550159 0xd40d9806706ea 0x82411a87c10b7a 0x7dc350403592ca) (w 0x11ac23187ed0fae 0x22c33080350e42 0x46c39e84a310ea 0x34408482d300ca))) (q (q (w 0x296c4a489750666 0xd60bf8009023a 0x1f5c38189750311 0xe3462d81c51292) (w 0x34639082d30e7a 0xd406888b1050d 0x29b4000403582fe 0xd60bf8009006a)) (q (w 0x1c0c2a181e512b5 0x111c44d800100ce 0x22c2ec87c1050a 0x26f414387570202) (w 0x14d43ca810107e2 0xee43e683ab0eae 0x6c40458671006a 0x33c0bf80350192)))))))) (q (q (q (q (q (q (q (w 0x34625987e8806b 0x29e2018c0330061 0x11a40cb803115da 0x12a018c00901ae) (w 0x65c064844917c6 0xeec06b84690062 0xc601a87a702fe 0x1e54019c27f0919)) (q (w 0x9fc08080310e42 0xd43d380250f2a 0x2122018c7cd0eae 0x943ca833f074e) (w 0x1c840fb80ef0382 0x1f5c3e687570f82 0x3865fa80008097 0x2f0c1f940ef9072))) (q (q (w 0x144c183837d0fda 0x157c1f682f70756 0x22c33887df0ed6 0x764528809903e2) (w 0x169c0b18bf50002 0x1224150873d01de 0x127433d85d910d6 0x5fc3b5805d0116)) (q (w 0xc402587d70f82 0x40401a87a704fe 0xc60f887570f9a 0x112c06d83b705e5) (w 0xc41bc404b88da 0x26647480008063 0x11dc3eb81c10b5a 0x122c39e8703055a)))) (q (q (q (w 0x1c84076880910d2 0x9fc04585d90eae 0x2aa426f40ef8f2a 0x9fc07789ab01ae) (w 0x1f040bf80250f2a 0xee406780350f4e 0x5fc45780318062 0x230c24687cc819f)) (q (w 0x1e5413f80cf0e42 0xc401a87a7004a 0x33e0f8892c806b 0x1732001c1f10005) (w 0x7c42e740d783e2 0x4260f8849481df 0x22b208ec1f10c8d 0x7c4325417f83e2))) (q (q (w 0x6560f885c08313 0x28520cbc1f10b89 0x7c452141f783e2 0xa1e0f8857a850b) (w 0x862191c1f114a1 0x7c45df421983e2 0xe360f88bc286f3 0x133a1ddc1f1090d)) (q (w 0x7c40ce43d583e2 0xf5e0f88bac833b 0x2ffa1ecc1f11039 0x7c40b243e383e2) (w 0xfa60f8841a82cb 0x3a1f8c1f111ad 0x7c405e400f83e2 0xf60f8803c817b))))) (q (q (q (q (w 0x17ba1bfc1f106fd 0x7c413d43f783e2 0x10560f888c484f7 0x6c20e8c1f103a1) (w 0x66409b41f18242 0x1660048058826f 0xc3a0bac13702e9 0x6642c9430f8b06)) (q (w 0x2dd440f8c288837 0x109e0e187570eaa 0x1d3c39285310eb1 0x10d6444867a8863) (w 0x4ba118c2310431 0x159c505407180e2 0x3d42e9848b0116 0xd4405c412f8566))) (q (q (w 0xe9c2234437862e 0x10f619c89f2874f 0xb1616180410589 0x10fe37f81cb0e39) (w 0x1722229c2b30e29 0x70c3ab4455832a 0x7d412844598e06 0x22a22ec26511d2)) (q (w 0xb0a22fc2fd1412 0xa9a235c20904fe 0x18ac361813f1472 0xbd41f786730cda) (w 0x3d458b84b9057a 0x69209fc2b30a86 0x69613f82b301da 0x204a153c6391181)))) (q (q (q (w 0x19841be8375069a 0x65c08342bd8116 0x11be60d8746820f 0x30e40e0862510c5) (w 0x2c4401280190566 0x108c2e941c18382 0x15cc2e9447395ba 0x11cc09282dc88f7)) (q (w 0x9400c8ad505b2 0x6c216ec1c10396 0x11f607184738c2e 0x18ac16a872d11e6) (w 0xacc312849b0e7e 0x71c0e082dd1592 0x18720e0c0250032 0x70429142dd8566))) (q (q (w 0x93438c41c18922 0x6416e879e88ff 0x6c4071847f004a 0x121e16981c102da) (w 0x1cd40e2855b0df9 0x121e0e0847f090e 0x12264998533040d 0x15ac0ca84c10b91)) (q (w 0x73c13f820b0422 0x1bdc0e2872c892b 0x1c0c0e2873c8933 0x1316159883c895f) (w 0x1cea267c28d0e7d 0x133c13f86a509de 0x14c26744d192f2 0x9400c84d10952)))))) (q (q (q (q (q (w 0x11fc2ad8499090e 0x1fd438244cf8382 0x12a4228805309a3 0x1a94277870080a7) (w 0x14c4bc82db04fe 0x9400c84cf038a 0x11fc2ad8499090e 0x26544f240538382)) (q (w 0x14c25785911302 0x156c24381c108fe 0x1ebc012809a80a7 0x14e24380530137) (w 0x7160be81f10015 0x6cc0e2804f0545 0x14e02988b902fa 0x554315818b0361))) (q (q (w 0x126415985510936 0x11fc01280190136 0x402284870382 0x122416d41c580a6) (w 0x402281c508ee 0x175a022c48700a6 0x11dc16d405386c2 0x2bcc146851c838b)) (q (w 0x20fc0dc820303ea 0x70423f823b038a 0x11dc4748265008a 0x187437b41c58912) (w 0x6fc07687cf05a6 0x70423f80250032 0x7c602281c500d2 0xab431281330c39)))) (q (q (q (w 0x218c3a3825f05be 0x71403481f105a6 0x70423f80250032 0x51430e4133808a) (w 0x3b4169879f038b 0x6409981750e9e 0x1140e0847f004a 0x9413f85ea8267)) (q (w 0x7d61ea81d483e3 0x7c2101c9550c29 0x9400c81c1008a 0x11dc0e082d30f3e) (w 0x25e42eb89a483e3 0x14c254423b8856 0xd8211dc23b00a7 0x81c25443618856))) (q (q (w 0x7c411d8174840f 0x11a403441f1808a 0x10ae02281f102ae 0x10c243c1970c9d) (w 0x20f427581d90612 0xa7c05b837706ea 0x1bc437c8703053a 0x162c0df80ed0b4e)) (q (w 0x18ac04586610566 0x160c56140b78936 0x8fc17a875303ae 0x2dd43a588e7107a) (w 0x186405b86ef0eae 0x22c24d84e30cc2 0xacc54883db0b16 0x12ac2c8840906f6))))) (q (q (q (q (w 0x7c40ab842b0952 0x11fc02281330002 0x11601280190382 0x1cf205bc42d0f5d) (w 0x1342099c73f051a 0x1fd43ac41578376 0x119c228813302ae 0x11405b842d0952)) (q (w 0x7044e084ac8383 0x706022842d0952 0x51e0a38c270b4d 0x70602284850381) (w 0x1120f8c19d0b4d 0xab4312428d8876 0x276c479429d85be 0x18941fc88f28613))) (q (q (w 0x225c61d84b687f3 0x17241eb81f08857 0x8fc108820b03b2 0x7c624d8619047a) (w 0xbe08a82bf005d 0x16608580590015 0x70414687b3008a 0xafc51881488217)) (q (w 0x114017810b0293 0xf5e40d8044805f 0x1d62244c30b05e5 0x12663ec87050386) (w 0x42e02281150215 0x1140858a3102a1 0x4562be82908217 0x7c424e82b104ea)))) (q (q (q (w 0x1d943e8874f0f3e 0x109c1d7406d80da 0x1d3c03686fc82a3 0xf64158811480db) (w 0x127437786f703e2 0x186411e81cf047e 0x12c418141158936 0xf642c1859f0ad6)) (q (w 0x1d1c3a9863107e6 0x8fc08a81c30722 0x5445488527047a 0x23fc28a806d08b2) (w 0x19ec35586c30c32 0x7cc02e849b093a 0x1674204825503fe 0xb4c5fa800105be))) (q (q (w 0xf5c06980250032 0x42c0e0828d0f66 0x11415f802f008a 0x1b616c87b2805f) (w 0x704146802f0932 0x2fe05f8148805f 0x23c15f82d91289 0xbc42b8859009a)) (q (w 0x2ad444340d3808a 0x114017885701a6 0x49405f800a81a7 0x2164026811101a6) (w 0x2fe022802f10ae 0x215a069c16d05b5 0x11401780bf04ae 0x1163088756805f))))))) (q (q (q (q (q (q (w 0x205fc0350015 0x125c1c1410b8496 0xdc208ac28706e2 0x4541c786790b3e) (w 0x229c35586c30592 0x45620884a100ba 0x101c012812f0f25 0x5ac248843b0e3e)) (q (w 0x27246324149805e 0x1ba400580e300a2 0xfcc22886c70de6 0x5ac40d87e90722) (w 0xbc04586810ce2 0x1d540e5871f1792 0x10440a487010386 0x1c7a028c02f02d6))) (q (q (w 0x72438081c7131e 0x146028873b0d1a 0x14440783870f7d 0x1f2a0a4c98f0e02) (w 0x7062c181518822 0xb5c02680cd0015 0x21640888a3f10ae 0x13620481c102a2)) (q (w 0xe342928bc70599 0x107c08483710146 0x1443ee876902de 0x1eac1e287e90fc6) (w 0x13440d87e90722 0x52433d86ab0d86 0x943c9805100ba 0x162026c98f0e02)))) (q (q (q (w 0x1faa011c4030046 0x8c1d5867d05b2 0x1e9413f84a1020a 0x30439d80250f26) (w 0x1d5401287930f4a 0x1661698023809a 0x8c21c82d50fd5 0x4d2011c0590e76)) (q (w 0xb7c12a843b1036 0xb543d24059857e 0xb6439d80c10147 0x1d5401287930183) (w 0xb4c3d240cd809a 0x10e413f873b020b 0x160c06687eb00b2 0x8e01287930046))) (q (q (w 0x1443f482af0f7d 0x16601184090d92 0x1fbc2b980c10fd5 0x1643f1881b0fd2) (w 0x1343aa80250f26 0x1bb202cc0230812 0x1f8c3f487ef019a 0x102402c85831036)) (q (w 0x14426b40238046 0x1d5401187cb0202 0x1660128793009a 0x1640ad82d90e75) (w 0x1663d2804d0eaa 0x30602c87f50fd5 0x127c18b80130171 0x4d60118150819b))))) (q (q (q (q (w 0x1a0453980cd07dd 0x19240b1808b0ce2 0x4040288135067e 0x1343aa80230f96) (w 0x1e4c3d287dd0ed2 0x1fac0608457004a 0xc5c24f40cd80b2 0x115c1c6803d07de)) (q (w 0x40400b8a22826b 0x943c980230f96 0x23020a4c04d0eaa 0xa8409a81490646) (w 0x21b4435866f0cf6 0x27842f885f30ff2 0x1643f580c1019a 0x1f743b487a504fe))) (q (q (w 0x8c3e5810100a2 0x1343aa80250f26 0x1442088478809b 0x1cea011c0230f96) (w 0x1fac011845b05a6 0xe8c011c04d05aa 0x16603d8322809b 0x18ac03381190541)) (q (w 0x2462060c49b088e 0x1fa413388f50122 0x240268051055e 0x1f8a048c5b10f7e) (w 0x3d4048859b027e 0x8c38f87930f96 0x24601287bf009a 0x14454c82af0fd1)))) (q (q (q (w 0x250a066c7bf009a 0x162c3f4837b09c6 0x160c3f1867f101e 0xacc04880cd0b62) (w 0x1c7c012879300a2 0x2463df804d0046 0x1fa43808391101d 0x336028826704ca)) (q (w 0x150c29e816f0b15 0x203c4b4858a8233 0x33441e87e9026b 0xacc08c80510fc6) (w 0x943c980230e3e 0x1d52066cb3b009a 0x5540bb87a5034a 0x1e9209fc44b12a2))) (q (q (w 0x1fac16a862b11e6 0xacc04981a30ce6 0x1e4c011871f01ea 0x2243aa4093804a) (w 0x5543d288f9034a 0x5cc01687548113 0x2c0f6808902fa 0xeac225813f02aa)) (q (w 0x24402884910126 0x1f2c07a82b30232 0x13456684b9019a 0x943c980230e3e) (w 0x9bc21a85be805b 0x134028802d08a2 0x3343e580f50566 0x943c980230e3e)))))) (q (q (q (q (q (w 0x13408c80cd0246 0x1e4c011871f0566 0xb743c9402d804a 0x414011871f004a) (w 0x1ba43aa404d8e76 0x1cec02680e301da 0x8c38f80250f26 0x57c10882c6809b)) (q (w 0x21b407782d50f4a 0x128418e83e30fd6 0x203c2c5847910ba 0x402887dd0ed2) (w 0x13421182b3005a 0x943c980e701e2 0x1c7a016c0230e3e 0x226028802303fa))) (q (q (w 0x21b409e81871181 0x23cc31486230bd2 0x22422d87eb0146 0xacc211804d005a) (w 0x943c980230e3e 0x4c26d402380a2 0x10c15c402d8022 0x20d4000404d8082)) (q (w 0x1eec3b0843680a3 0x4c1d38479101e 0xfb426b84470076 0x1ee41f7808b0ce2) (w 0x4e045859b0ce2 0x4c3de83a70fa5 0x4c075855e8027 0x69c021845e8027)))) (q (q (q (w 0xe044db851300ea 0x20cc337865f0dbe 0x128c23c880f01fe 0xbf42cd849b093a) (w 0x78406b86048113 0x1d40b185a68123 0xa840f08603032e 0x24e24d862b04fe)) (q (w 0x1bfa051c1011145 0xb8a066c7911282 0xea41c2840b081e 0x1e8432989ff05fa) (w 0x39e3d387a30f36 0x3c63de82af0fc9 0x90207ac38f101d 0x1caa07fc1cf039a))) (q (q (w 0x22940db41058142 0x48e2ea86528233 0x1e5209ec4e50229 0x1e2439587930dc6) (w 0x52614783ce827f 0x4aa0a8c0ef0d15 0x54c0a680290192 0x4ae58b80008053)) (q (w 0x5361be845707a5 0x20cc33084090275 0x4ee24d808b101e 0x1ec1c082fb06e5) (w 0x12d434480d706f2 0x11341d583330ade 0x54e27b84510896 0x204a0b7c4570fe9))))) (q (q (q (q (w 0x1e6c3cf87a7070a 0x264c48889ac830f 0x4ea0d1c4b9149a 0x12fc4e1413b870e) (w 0x104453941a5897a 0x68c4d686750756 0x10641fb41a39326 0x7060a688010312)) (q (w 0x20e3c5430001 0x3f40d441cb89de 0x135c0aa85a483db 0x111c02c84d683e3) (w 0x3f407b80ee80b3 0x11dc54841f380b2 0x17640cc81a90836 0x27ec50341fd8116))) (q (q (w 0x7fe23381e71082 0x2cc410b8171068d 0x5c623484ab0952 0x1e943d389cf0f51) (w 0x106420f8108847f 0x61c157824b8d56 0x1e6c1c287a100ba 0x106408441878f4e)) (q (w 0xe1415783a91002 0x8cc27e41a5834a 0x15cc1e74257841e 0x9d629e800084df) (w 0x174157824b1025 0xba41a881088497 0x19dc15e84608213 0x39403d81a8850f)))) (q (q (q (w 0x1e6a072c1630646 0x1ec0f641a99396 0xa36341844c83db 0x222148cb3b0001) (w 0xccc442403d807a 0xa1e1e282868113 0xeac4ce887b0b55 0xb762b5856f0ae2)) (q (w 0x74c3b488170ed9 0xc2c2eb41d3839e 0x38c01b8a2f0952 0x73404842e38b06) (w 0x7f456680008123 0xb8e17181fd8b06 0xb8c216803703f9 0x2a44242845283fb))) (q (q (w 0x65c30181e10a5e 0x58405181cd0022 0x111c26b886b0076 0x66413f848b093a) (w 0x2c1c09742e38202 0x1bdc174c4850e22 0x1e6c080844700de 0x130c0fe867505c6)) (q (w 0x22ec029856283fb 0x22c39585d905c7 0x7f405080c30f0a 0x178c20d41fd804a) (w 0x21c00042fb89ae 0x21c0e587d48607 0x20a4236880513de 0x1ad41d587350806))))))))) (q (q (q (q (q (q (q (q (w 0x1cd20e5c27f0cfa 0x403e88bb05b2 0x160c0e587d9159a 0x1e7c07181010cea) (w 0xe40b080928397 0x176c0f681cb09ae 0x126c2f585d911fe 0x1d9413f808b093a)) (q (w 0x130c0cc80250f3e 0x2fd438541cb83fa 0xd04277833c862f 0xaf419181630cb6) (w 0xa4403e80ff00c6 0x130c13f849b0c32 0xc7607e80f70202 0x296412084e303dd))) (q (q (w 0xdec0d480410a76 0x7042b983f101de 0x7be400875f0f42 0xc2c44288a10cb1) (w 0x22844fc430b85ea 0x102421788050ca6 0x7bc3d4830b080a 0x4613806302aa)) (q (w 0x198430c86f7159a 0x126c09d867b0d86 0x7f40cc805d0116 0x160c07180fd01ee) (w 0x40433a831d0e22 0x122209dc0ed0396 0x72e2018405076a 0x58415081cd0125)))) (q (q (q (w 0x135c297886b00f6 0x130c13f849d088e 0x7be5fa87108127 0x9440eb829f0566) (w 0x437b854304ca 0x14bc435806700de 0x72a037c49d088e 0x24c03741cb8b06)) (q (w 0x8440a8406f8276 0x13bc278856b096a 0x23fc13f8761015e 0xf5413e4093893a) (w 0x165c0d385c30416 0x127447f808b0bb2 0xb64553413b84fe 0x2cec00080930276))) (q (q (w 0x40407b80fd0cea 0x1e6c3dd84c30332 0x24a09dc06f0ec2 0x65c30181e105b2) (w 0xec0b08aa70022 0x4ec22384d70542 0x1d8413f849d10d6 0x130c0cc806f0f36)) (q (w 0x24e20881f080df 0x9fc0b080910541 0xdec4f18b2c8123 0xbd45668001116e) (w 0x3743c48583080a 0x38c012808b0cc2 0xafc1e880288277 0x27e42498643135a))))) (q (q (q (q (w 0xe1c22887970dea 0x168c2a3818f06f6 0x46445282ab0c26 0x130c0cc813b0cea) (w 0x19ec40086c301ba 0x1e240fe878d00ba 0x1caa014c06f004a 0x16432281c101e6)) (q (w 0x22c33d85d90052 0x1e240fe878d00ba 0x1bc3ae87850f1e 0x20140e54029804a) (w 0x1be0a2848a80b3 0x9400c81010389 0x23ca079c02f02d6 0x12d424a413b828a))) (q (q (w 0x127447f823d1086 0xb0a0a2c49b0c32 0xa3c2b54151846e 0x5444218145096a) (w 0x28c0ec83230d16 0x23fc30c85db02ce 0x122c0cd816110d6 0x9fc0a3849d0936)) (q (w 0x6408084c30332 0xa4017816b004a 0x29cc1a680b8828b 0x123c36e82f705fe) (w 0x1754021808b0ce2 0x51c0458661124a 0x1e6c3d38c270f3e 0x6640a287a10ebe)))) (q (q (q (w 0x5ac01280190202 0xd7a0a8c029005e 0x664079879f17ea 0x3ce0a880010052) (w 0x5aa0a8c12f0e21 0x9400c802f05d2 0x6ec598872c82cf 0x51407981670dee)) (q (w 0x4040cc814702aa 0xa400c802f02d6 0x4040374145804a 0x9fc000802f02d6) (w 0xe92037c0250032 0xa20a3c4ab0bba 0x7ba037c14500de 0x59c37b4197837e))) (q (q (w 0x514000806f032e 0x52a037c02901e6 0xc8c10580d70d16 0xe5c16282c302c2) (w 0x127447f827f0aa2 0x7640e6849b0bb6 0x28c5b2800101e7 0x1274245886b055a)) (q (w 0x9fc017816b0202 0x130c01480250032 0x68c14e87a8828b 0xe7423686710baa) (w 0x22c0e186f704e2 0x11bc0128019005e 0xa403781450f3e 0xf4408f414b8332)))))) (q (q (q (q (q (w 0x112c179800b0796 0x52c57b80db0096 0x11b43cd896d02aa 0xd7c5fa80010202) (w 0x70c37b8271073a 0x11bc04585d900de 0x5ac0cc81450f3e 0x940148019005e)) (q (w 0x404079848a8097 0x127443580a304fe 0x9400c802f02d6 0x1cb41cf877081b7) (w 0x1c440df81b90dee 0x1bc02580f3881a 0xa82014c029028a 0x176c24e886b045a))) (q (q (w 0x205c3cb404b8936 0x27c43c98795172e 0x8e01187d480df 0x602037c32900dd) (w 0x6640128aeb1176 0xea403e8286823f 0x76c5c781f301e2 0x58c0e689550bca)) (q (w 0x9fc2e18b0b02b6 0x17433d8213023e 0x1274435808b0bb2 0x1bc2ce849b0c32) (w 0x1be01280290046 0x6406d81db0145 0x28e012802f02d6 0x424e886b00de)))) (q (q (q (w 0x1e2427288d280df 0x1e4403780870046 0x17435580250f2a 0x36e01287970052) (w 0x47e012815b0301 0x137c0598279001d 0x135c012875d0f1e 0x3e01180db023e)) (q (w 0xa43f3851904dd 0xeca06dc05d0da6 0x47e2b7856b0786 0xc8c33580db0966) (w 0x127447f810101fa 0x36e0e9827f02c2 0x17dc28d820f0c41 0x35c04884b30ad6))) (q (q (w 0x111c47982a10022 0x21ac11a81d301b6 0x5840b1849d11fe 0x23fc13f88b504fe) (w 0x1bc0118029093a 0x1eac03f4011801e 0x3bc2ef838d0752 0x442a840038006)) (q (w 0xb644714011801e 0x17fa03fc0290332 0x83c1a98549077a 0x140427d88130752) (w 0x1c9c18a833308a2 0xc1c53f844f0896 0x15ac1d584c10786 0x19ec13f84b30ade))))) (q (q (q (q (w 0x23fc347886b00ba 0x58c250869d093a 0x2460aa815b02c2 0x24406dc2d91551) (w 0x442a8819900fe 0x1bc0438023001e 0x5ac080813a801f 0x1bc0128019005e)) (q (w 0x3e007849d10d6 0x9fc3de81530751 0x1f6c0b0816302aa 0x17433d87e50ece) (w 0x127447f808b0cc2 0x66447182d90fce 0x1f4c01480250f22 0x11aa008c00f0052))) (q (q (w 0x1504557849b0bb6 0x1be0078029096e 0x1ec3f883190005 0xccc3c481b7124a) (w 0x1d743ca8797051a 0x19ec330806f0f1e 0x9425b805d0116 0x3c2a082350052)) (q (w 0xe0b0816302aa 0x5fc1c581091025 0xa5c5f2883d078e 0xc1408f88d90976) (w 0x67419186550cd6 0x3f427281a50fe6 0x19ec2ce816102c6 0x1a3c02e86c30d56)))) (q (q (q (w 0x1be13f849d11fe 0x19c0eb825f04a1 0x13dc03784470542 0x9fc24e886b0a82) (w 0x261c179831501b6 0x55400881990cea 0xa425b80030efa 0x24a008c00f0a82)) (q (w 0x940c080110202 0x2aba001c00302b6 0x1e3413f8541012e 0x1cd425b82d9004a) (w 0xc24d85db02b6 0x1532001c00f0052 0x12dc2a08aaf0412 0x4600780030052))) (q (q (w 0x167427b81a50f11 0x15443c887950022 0x9402e867b0d56 0x46001800f0052) (w 0x44037c5510f19 0xa82001c003004a 0x1ca2008c52f171e 0xd6c54d820b0562)) (q (w 0x19ac08f84b503b6 0x68407f83230d16 0x23fc27b816302c2 0x40407e849b0c32) (w 0x21ac13f800f0022 0xa40018001093a 0xea203dc551004a 0x5543c48aeb1436))))))) (q (q (q (q (q (q (w 0x3d203fc0010332 0x18c3c44091883e 0x19ec330807f0127 0x1e54000805d0116) (w 0x9403d878d004a 0x97c02540038006 0x4042a080250032 0x6413f802f02d6)) (q (w 0xf74051407b804a 0x3c03d807f8002 0x4f40b540038006 0x2fd438e400f805e) (w 0xc8c335811f0966 0x40407e80ed062e 0x1ee0b0827f0052 0x1ec060882f0541))) (q (q (w 0x14f424e886b11fe 0xc011827f04ce 0x19c1a4824e80f7 0x1ec15385d9034e) (w 0xc133853d04fe 0x182c07283e880f7 0x1e3c3c48563057a 0x22c2ec86f50eba)) (q (w 0x945fa870f0183 0x1ec04585d913aa 0x2bec532407b804a 0x242431040db8a7a) (w 0xc06d807a81cb 0x94575893a80f7 0x41a06dc0010332 0x14bc1fb803d082a)))) (q (q (q (w 0x196c16c833b0f2e 0x58c0b083230e56 0x19ec3ae878f02b6 0x1e44310834f00ba) (w 0x24c01480250426 0xae430c80db03ba 0x410989f10936 0x9401481430f22)) (q (w 0x2aea01ec02300f6 0xb0c104824f003a 0x9fc13385390446 0x176c01e80030332) (w 0x7601484b70936 0x21ac2238b470541 0xab4532407b893a 0x7413382f901b7))) (q (q (w 0x4d200ec49b0006 0x99c29c80c101b6 0x945fa870f0846 0x7600e8003007a) (w 0x19c1278209058d 0x126c2ec85db034e 0xc13385390116 0x2c5a00ec01d007a)) (q (w 0xf0423c40c18b12 0xa3c2d483b3077e 0xd6c54d820b03aa 0x47c25d84b503b6) (w 0xc8c06b868b0cd6 0x9fc07e81a101fe 0x23fc435816102c6 0x36e24d8619093a))))) (q (q (q (q (w 0x36a07ac0110001 0x127443580f50202 0x154413f800109ee 0x94014803d003a) (w 0x54044850a81b7 0x70413783230a2e 0x1e3c29c87890a5e 0x174369867b0eba)) (q (w 0x198425b88970f2e 0x404980010116 0x9401e801d01b6 0x50a00ec0030052) (w 0x943c68023010e 0x1c64076807a807b 0x943c6826717ea 0x145c0a440898a72))) (q (q (w 0x82c54d850d0b92 0x13c4369886b0412 0x1f6402e849d033a 0x444b820312aa) (w 0x1d943e881630112 0x1e3413f8029096e 0x7401e8539004a 0x94037403d8006)) (q (w 0x12a00ec03d003a 0xc29e803d84ce 0x64017816b0202 0x8c0a18025003a) (w 0x9400e801904fe 0x5ac080803c8097 0x1fc0128019005e 0x14e4012801904fe)))) (q (q (q (w 0xe001801d0096 0x7629e8afb16c9 0x5941bb831907c5 0x1e6c0d486530752) (w 0x17433d879f0f42 0x6843d3808b0cc2 0x1e1407b80fd01de 0x1d7c3d289d1009a)) (q (w 0x13ec1408230807b 0xeac199856f0572 0xea4228844b089a 0x19ec3cf87850f36) (w 0x1a7424e88ff00ba 0xb44e887a70942 0x1e8c3d28025088e 0x13401e80290006))) (q (q (w 0xa401287a513a2 0xf60aa82350006 0x18cc0ce880102fd 0x194c1d48075078a) (w 0x1e7c3af87a10f36 0x1a7402e867b0f4a 0x17640d387a70942 0x1e1401e84d70116)) (q (w 0xc01489d1004a 0x3dc2438304807b 0x1e92025c10101fa 0x76c24e868f0c6e) (w 0xa43d180250f0a 0xc3d3803d0002 0x3c16c87a8807b 0x6643d3803d08de)))))) (q (q (q (q (q (w 0xc3cf87a30ebe 0xf8c307400f8052 0x594077861b04ba 0x149c026820d04b6) (w 0x1e6c613806306b6 0x76c31f862f0636 0x1e8c3af87a10332 0x127434787a50f3e)) (q (w 0xa44e8800f0a8e 0xc3c280f701fa 0x3b438880e1004a 0xf600180250f0a) (w 0x2cf2037c199184d 0x93c0eb820901ca 0x429e826704a2 0xf4223806700de))) (q (q (w 0x127434787a50f46 0xf600780290006 0x76c037c9db053d 0x40437b800104e2) (w 0xbc0b581c3003a 0x1274435800f007a 0x943c280290f46 0x872007c0030f3e)) (q (w 0x149c020822f01ae 0x3dc07e81a106b6 0x10607783ba807b 0x249415e83c50086) (w 0x6843cd86530752 0x1e7c3d1875f0f42 0x19ec3d3800f09ee 0xa4045866100ba)))) (q (q (q (w 0xc3c280f701fa 0x7040c34089804a 0x1e6c03a80db81de 0x1d7c3d08089034e) (w 0x3c27b879f0f46 0x22c2ec805d0cf6 0x1e1407b80fd0052 0x2492044c003004a)) (q (w 0x10e03a81a70086 0x99403d828101b5 0x7b400086f70a82 0xec3cd8c271136) (w 0x66404484d7088e 0x1e143d1875f0f42 0x19ec00784f70f3e 0xc04585d900ba))) (q (q (w 0xd7a01dc029004a 0xec0e186f70876 0xee00181990f3e 0x943c280ed03dd) (w 0x18a03dc00300eb 0x1ec044c001007a 0xa43d1875f0f36 0x13dc01280030f0a)) (q (w 0x75c037407b801e 0x14e43c2826704a2 0x1274435800f0076 0xc03d844700ce) (w 0x309c000400f804a 0x66403d8447001e 0x21ac037400f8006 0x413881db093a))))) (q (q (q (q (w 0xd7c5fa81010dee 0x3c017816b0386 0xa43d181990076 0xc3cf80250f0a) (w 0x13dc03a80888007 0x1e1401487a30ebe 0x150422e400f804a 0x226c03380010dee)) (q (w 0x1e6c00784470a5e 0x37a007c08b0bb2 0xe941958321157a 0x2dc25689951632) (w 0xdc33a8485085a 0xee07180030202 0x30c05082e30e55 0x3c00180250076))) (q (q (w 0x94a037c08b0bb2 0x9fc15081d7012e 0x126c2ed849d10d6 0x41403ac44700ce) (w 0x135c000815b0a82 0x1ee001802505f6 0xb9a037c00f00de 0x1f043de8453083a)) (q (w 0x944f282aa8113 0x3c03d840d0332 0x1bc01484b70d22 0x14c37b400f8006) (w 0x166c087806f8812 0xc3d187a70f36 0x198400c816b0202 0xa4012802f0116)))) (q (q (q (w 0x2de060800080f7 0x126c315807b0146 0xa4012800f005e 0x162454c807e8183) (w 0x3c017800301e6 0x3e0608029004a 0x12a42348bf500d1 0x19c22e407f8332)) (q (w 0xec44d84470dee 0x22c2ec87850f36 0xec03a40c1804a 0x9400180a100eb) (w 0x1d406040c38182 0x19c22e856280eb 0x30c03a872b1176 0x9404585d90182))) (q (q (w 0x23a4132823880eb 0x1122060c5db0c56 0x3040a383570c2e 0x12ac2048a730756) (w 0x22c338849b0952 0x5ac00c807b07c2 0x940018075005e 0x4413f8c2680eb)) (q (w 0x18ac0cc803b088e 0x401480250936 0x56c031401180ea 0x1e1405087890e56) (w 0x401280030022 0x28c03d401180ea 0x18ac03a80010022 0xec04f40118936)))))))) (q (q (q (q (q (w 0x9400180a11662 0x55442882da80eb 0x1ee03a800309ae 0x23a420482ad066d) (w 0x1cac45d856300a6 0x1ec01d87850f2a 0x1b0c04585d900ea 0x1514012800300ba)) (q (w 0xee014800f0022 0xbc001800f02e1 0x17744cf40758076 0x14c16d899908ce) (w 0xbc0078003090a 0xfaa03dc0750076 0x51c20483570eb6 0x27e01284a90956))) (q (q (w 0x27c23289b500fd 0x5ac03a807b00d2 0x442a2803b005e 0xc0cc808b0ce2) (w 0x5c2008c029001e 0xc00884690b22 0x79c16d400f801e 0xe00780030022)) (q (w 0x1e8c3d384c50e21 0x179c5fa8708801f 0x9fc1cb40118b8e 0xee13d86b88053) (w 0x1d4c31a84b303b6 0x128434e849d0d1e 0x1d610987410ea2 0x1ee13f847d0541)))) (q (q (q (w 0x24ec03381410365 0x303a03fc49b0c32 0x1692051c89704ce 0x3060bb81b101c6) (w 0x30e3a8859d0495 0xc02e86c30021 0xb7c43c87088023 0x2a6c07182ad0272)) (q (w 0x4400081db0542 0x126c315874704fe 0xabc06184090006 0x1d2c3a987570c12) (w 0x4627b80030e9e 0x1e8c3d381a90495 0x30e2ce87a10f36 0x108c0d68ab30015))) (q (q (w 0x2324092800a81b7 0x162446180db101e 0x12dc0128223162e 0x2c090847281b7) (w 0x114405d86011186 0x17940ed83850752 0x1ec06d8001171e 0x126c340862b0186)) (q (w 0x4427b80250116 0x6c455988868187 0x122c06fc0e301b7 0x25540008b65055a) (w 0x9fc24d862b00f6 0x4401280c30f3e 0x27604e800a8187 0x88c58b85891186))))) (q (q (q (q (w 0x4425b802501cb 0x2324298835881df 0xccc37981250266 0x22c33088070016) (w 0x45a079c8c30002 0x4940da80490812 0x16c400586f30242 0x3bc06184b701e6)) (q (w 0x16e2079c0111186 0x5ec05d885708a2 0xd8a079c01101e6 0x3d63c080bb1192) (w 0x1ce4082c6f30015 0x3c41968a2b156e 0x76c5c785e50fce 0x3cc33a80e700f6))) (q (q (w 0x13dc01280ef0002 0x18ac04586810cc2 0x4406180f50936 0x255407280008187) (w 0x18ac25b802500f6 0x44061879f0936 0x30e40d87088023 0x17436185c70bce)) (q (w 0x28c001874f01cb 0x41416d40e7896e 0x7c20040ef8446 0x6c40da8409088a) (w 0x1bcc09081250092 0x230c07787790016 0x7aa00fc4b70146 0x14e400f804982f6)))) (q (q (q (w 0x1a540128589096e 0x230c2c4401f81ce 0x1ec4aa800101de 0x7c3cf849b0c56) (w 0x4434a80a301ce 0x194a008c4b7004a 0x215433a401f9886 0x28e00186090c26)) (q (w 0x6c407184110b49 0x19d4091855102aa 0xccc32682e081cf 0x19c04183750b96) (w 0x3be0d881b5110e 0x67c29f80e70145 0x30d428840a38022 0xb6417089450a2e))) (q (q (w 0xafc113898d1192 0x1c6455b8bf50876 0x14fc0cf8675091a 0x9fc3eb80030e9e) (w 0x39e3cf805d0d56 0x14fc461830f0015 0x1cd40af852881e3 0x2c00686f301ae)) (q (w 0x12341d88719156e 0x12434480f10cea 0x19f42b584b1096a 0x23fc07387d90ae6) (w 0x1d943eb827f093a 0xc051874f0f3e 0x4429f84c309ee 0x147))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,1523743),(7,72544035516904756356792375),(8,8671005665715569483808),(9,69521499480803324899622934),(12,12214255649),(14,132506856145071),(15,72543814155975872446152736),(16,1112489175263993910),(17,15705309290),(18,183),(20,1414189110826295343),(22,58830784421895),(23,1761313),(24,131951999737968),(25,47832715681817),(26,16107331696),(27,1013393482733314071),(28,10551893420373096783894),(29,3992002188703876243255715755747341045317550114),(30,2150190451166623591223145204506647),(32,3724368744994027469421888431548274521252380678),(33,827030388608137522873677111307),(34,113648325283778657046167582),(35,139103053217825),(36,1071985919098347659),(37,193140409412957761349448032266),(38,58830448975883),(40,129205166784558),(41,15101264017),(42,119309226704950),(43,128657223172267),(44,1040449725114032278),(45,1080963974516531254),(46,413),(47,8486322008206633984042),(48,1810557),(49,355810211233259546),(52,711654513233231905),(53,563013732679901276),(54,1139533861631426593),(55,1013412176712908816),(56,240186966941230172021448769553),(58,4746653347429707303355842180800542),(59,3800385095994014294027),(61,1396203299619135526),(63,716131168583802918),(64,87420973490319),(67,128657894269024),(68,113647882516842006025191479),(69,428),(72,62128917127200),(73,6714858063050825785370),(75,172634801659954),(76,12349218862),(77,123705729720472),(78,968370137823592586),(79,846823530906892690560918880343),(80,123707273224246),(81,8855495624450801852448),(83,14362787926),(85,6862891436133170233377),(87,16912392270),(91,1058472370632048686),(92,2028471242300489109506482273075206),(93,129207381516427),(94,1012721392360838498943123038222),(95,131950657454192),(96,5866726697917081116704),(97,132501754593304),(98,8389492828),(101,138554640253159),(102,5801338654073886930349219314401311),(103,32342455257719094366060550),(104,1080992560946405475),(105,138550948651163),(106,126034796605192810220724249),(107,1823976541990764550),(108,62129386946608),(109,11745353878),(110,14564114486),(111,11745353751),(112,1253422),(114,9298244467527738908702),(115,626470204098589466164636418103),(116,1071952929722982545),(117,1035914781552861214),(119,275400804022432098521511819079314129322940344060821551),(122,72544220155486131005956128),(124,9298167931629888307354),(125,1053925882802413623),(127,166029410197518),(131,212942008510136900825406062598),(133,792727004046802990),(135,100949475365900790123454481),(137,9076838534540707905737),(138,37783101295545513467461665),(139,1108004270018519175),(140,1080987070234017846),(142,1824012830304206920),(145,8855446079357342662688),(146,118208171483271),(147,8892384608998594437216),(148,1040449174217416750),(149,16510705710),(150,127005338362001),(151,48384350543897),(152,508963389251969080),(153,138554572505116),(155,1008892088638775327),(159,594281947732747460856433262624),(163,1080987620392665232),(166,12987070831176561827872),(167,1071985366658318511),(168,6862873390947664085047),(171,9297807582075705090077),(178,17530678889124769464139782),(180,8264979098125117898785),(181,14362001441),(183,8389402701),(184,128657961697437),(186,1008893188419813409),(188,842273197621764235),(191,1747451636638908488),(193,1450030),(194,1711436580092354587),(196,1837523629186318408),(197,1396198901572632631),(198,14021182889409192493113),(199,62477407509957774138363059908383408182),(200,132506856153263),(201,79718552887318),(202,1751918947952836614),(207,15772475607),(211,1288047087694594062),(212,1080966171660525626),(213,76169189644255761347043398),(215,63173790382140118545875079),(219,1080987068085764150),(224,123323420671525002857275424),(227,16040910894),(229,1040450275608461462),(232,2535588434585059065879505416740882),(234,1819509228529090594),(241,1071953480082636935),(244,100949475365906288218857486),(250,247603725626923165165176373263),(251,37783101318056363772248098),(252,1071985369812517039),(253,7505377983709173423876106913333298),(255,16980459745),(258,1049453074198962316),(259,123709823836305),(267,120960843432138),(268,17531121683048928624328710),(269,11745353881),(275,102266259726495),(276,138553566118047),(285,15101255825),(287,1135039063197696058),(293,2515298597342020327991738079240224),(294,123709487775768),(299,13355924648405873598509),(304,8781690606818346393735),(305,132506654728362),(308,716104780036300815),(313,13873563895874768879689),(314,16175194158),(322,37783101318067909449646114),(324,14161461427),(325,1053942380376572042),(326,76171182144862937689964698),(328,15503908910),(329,711652309847171095),(337,102815746965650),(338,963872585039945786),(340,120960708993171),(341,963870386419859479),(343,508960090113040416),(346,16174686254),(347,118210050646062),(348,58830449360938),(349,1139539913442271447),(354,172627285393419),(356,206715971502168),(358,206715971502136),(363,1040450275608019079),(366,111834973447847063887560754),(368,1657386792527724592),(370,1139531666232533163),(373,1053963272774910050),(374,563012083009773610),(376,1612415116274950179),(385,128657893621806),(388,1396212645467971606),(390,1139543212648243404),(393,65289927305007554123473030),(402,842273197286178962),(408,1585320400987488288),(417,1062978718434410635),(421,391843406298734606),(429,463901001343385614),(430,13624377485),(432,123709488177297),(434,1693422185206972441),(435,8154384215269987958920),(442,1504246261309063182),(447,15053052125886106181711),(458,1657386792527921200),(459,1414189110826254383),(468,12987016787981905813536),(473,1522263958689046546),(484,129207717511373),(486,1053959970884829322),(487,208915598835820),(497,15052993577442286829597),(499,132507124899985),(501,103371643899066700337438802),(505,1585320401323098192),(508,767597181227887846471993065527),(511,9076834030941080535249),(518,16175079577),(521,12618009843414642122777),(528,1085498367181193392),(530,123709018439833),(532,123159866613912),(533,1139543212647989422),(536,76170591488721168286089246),(540,8389402653),(541,1253521),(542,13355924648407215857675),(543,8486186900221437157409),(547,17594266599438),(553,83568118669367),(554,30225064149926471671037958),(565,172634801659959),(568,138554573168861),(570,13208377722364716834895),(572,53332488683552),(573,68725382766617),(575,118207701319704),(576,1441945),(578,15100747921),(581,30790016974870),(582,47832447205401),(589,432),(590,420),(592,416),(593,424),(595,1085495067505197165),(602,194620672491619),(611,13651725580481950498866),(619,17594266632214),(621,58830784872486),(623,3959832602),(624,1040455773166362759),(627,18777475348516194578546800924689514502),(630,1621357445551800392),(634,8892402623948604932272),(642,1085496718316363947),(644,8670992147220174094495),(647,26391433527334),(656,96217939026059),(659,463901001410535438),(660,563012079788113946),(663,355810211233259542),(664,563003285104230429),(677,4612194984014454841361),(679,3948067150369521066031),(680,3959873562),(681,508963937799495697),(683,1085497817961980074),(690,128655411232915),(692,702645109988270111),(694,1085496718249345206),(700,1666400588180938805),(704,594280738806936846278479700010),(706,8486322008206566809616),(712,132506252443863),(716,1040450275608043655),(717,463919145969901590),(720,109417084915129649931599914),(723,17044175241230),(724,7785300018),(727,4169428079254035374094),(731,594280740356571456852512661551),(732,1080947479962943520),(733,64684246675877802044678174),(734,7895990177304360976528),(739,138549069258782),(744,1842027226665943074),(746,1008923976758140986),(747,15101305032),(748,3514655),(749,3547451),(754,8855473083357954695207),(762,911200040096166663786538475568),(763,1819518574713471015),(766,108207716328610264363876382),(771,9298244509318174744777),(772,1080950778497736734),(774,10671595535),(777,53332153073696),(779,10402357303),(780,3547439),(784,59380809392170),(786,8389328952),(787,1053968763890286634),(789,3547447),(793,1630361895557636173),(795,1612350796187099174),(797,14020088509751603503133),(798,1058442130840871051),(799,886435798775119776134115835951),(800,1058448728984379531),(804,10551929453568162258970),(808,1053960520640651402),(809,8855446063957603205152),(816,3514703),(818,3187027),(824,3514711),(826,1753174),(830,203418040418354),(832,3514721),(839,3449191),(842,16510755051),(845,8154433776309922652310),(846,3416427),(851,12322888959833724805134),(852,208923115102324),(856,3481969),(857,3481963),(860,13208332681418425950255),(867,10671595662),(871,1040450275608092807),(874,1135030265761988697),(878,508960090381549647),(889,10671595655),(899,76171181784504590567866398),(916,3652689537965578338310),(955,123709890674742),(956,72846451619420630209118346),(960,10671497355),(961,1112516116586635318),(982,9298240006267967332527),(985,1008893188419747873),(994,8782877617357913024864466516492302),(1015,63779258556504),(1018,1024092),(1019,11142342353119804121105),(1023,15101264025),(1024,1585320400450560032),(1029,1693417239149863000),(1030,4612194984014454849553),(1031,53332220182560),(1033,53332488618016),(1034,28455182449),(1037,1974425),(1040,3481959),(1043,111610229284998),(1049,3547423),(1052,1080950779504091151),(1055,842269348190101534),(1056,139104664428764),(1058,12987070831177165439005),(1061,1085498363892047953),(1063,15101296794),(1066,15973802199),(1067,118208171557017),(1076,10551893411576533925905),(1077,3449143),(1080,72539681625894416395173932),(1082,3481903),(1083,1058470171004715162),(1091,10671579270),(1094,9298167905237917990945),(1095,1053968771675086944),(1101,10551893412126692392977),(1102,8892402623948806291632),(1106,1008923976489705526),(1108,911200040096166688525550100510),(1114,111834936554358917139660850),(1115,12322785372643577421855),(1120,172627285434394),(1121,14429708435),(1123,139103322128538),(1124,131956428898385),(1128,116009148244110),(1130,1062978719843836079),(1132,1612350795918393382),(1133,1053929181136314398),(1139,12322933991431280402446),(1141,138554573168849),(1144,87421577535639),(1145,1396148323836420118),(1151,3449203),(1152,129204025663563),(1155,139101778206877),(1157,108202698242195238399959087),(1158,128656954572938),(1159,25502392412),(1161,8892384588107202551974),(1162,117660294701195),(1163,1540278906014588953),(1164,117661301424274),(1168,9335106467319258972364),(1170,12322934001327489499150),(1178,16980385945),(1179,87421644644487),(1180,139104395993304),(1187,94018915745931),(1188,120960373448863),(1192,120960373448851),(1193,139104060408020),(1194,8486511180284925698087),(1200,8781695141208057757833),(1201,9076834030390988685446),(1202,102816283967647),(1203,716156463526068362),(1206,10551893420373029634070),(1208,129207717478605),(1210,14094540954),(1211,132507124990160),(1212,123709622509772),(1213,132506923262127),(1218,123709823098936),(1221,87421443260561),(1223,10671562897),(1224,132506252378321),(1225,16980517069),(1226,15101264077),(1227,87421510361227),(1228,123709421101208),(1239,138554371817693),(1241,13356005721448725102666),(1244,76171219038350535756062928),(1249,13577312604388730871887),(1250,1135035759561941022),(1251,1507473),(1254,1441929),(1255,8389533803),(1256,1053968769124950074),(1260,62871669684262096637902986),(1263,16577863888),(1264,10551929453568162258958),(1265,16175128784),(1268,8892389116998886039767),(1269,130307229155533),(1270,1612350795918622790),(1272,1053968768856514614),(1274,1071985919098724522),(1280,10671538315),(1286,8781492448984833540251),(1289,16175128791),(1292,12987070831177098330141),(1295,1974329),(1298,12618036870511105531926),(1301,4612194978516896579613),(1307,6715330998190666883126),(1310,1058448728716075162),(1319,5866744739803985289270),(1321,7504778787480530071051522846064674),(1323,1085498367919333552),(1325,115462278439071),(1326,203418040549458),(1328,1112521610857103526),(1330,16174743697),(1342,711654512695975969),(1345,1666395640378646583),(1347,711647911263723535),(1349,98416425255046),(1352,86871082655759),(1354,842273197621723275),(1356,16510754991),(1362,129207717437594),(1366,9298167905236373741599),(1367,9298240007917839073450),(1370,96217938993287),(1371,10671562899),(1372,842269349062525062),(1373,1085464278964977830),(1378,101716571013262),(1382,16510673071),(1387,8633913997743331991694),(1393,6493956555211755569288),(1396,15704776851),(1397,819741997224288271),(1400,15100256345),(1402,1711436585663078508),(1407,1085491220020134100),(1409,13355929156955920621615),(1415,123159664853081),(1416,711652310518538270),(1419,16510705839),(1427,8892344068353730928655),(1429,14094123101),(1430,1080963972637270070),(1432,15100780698),(1433,123709488234700),(1439,1134986279256858705),(1447,15503646895),(1448,14094123083),(1455,11745353867),(1457,138554572185712),(1458,1507503),(1463,120959836577949),(1465,1058470170803429546),(1466,8855148803289835233310),(1471,15503581354),(1473,123157852962846),(1479,1035927975088218151),(1486,702645114417979425),(1488,963870386016215063),(1489,69518842685763405895426071),(1496,8634112112688173015079),(1498,109412398870107956040917039),(1508,87421711753363),(1516,14353233284986410025044),(1525,87421443195014),(1530,1433753),(1550,13208350699117684908079),(1565,139104396075239),(1572,1134992874514653262),(1579,1135039063197065294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2982078c00301c9 0x3040054097812e 0x1bcc16d40c18822 0x5ec1a2891881e7) (w 0x3cc06041058012 0x2060c0f10cea 0x4140604097812e 0x28c61d819f01e2)) (q (w 0xb1406b40c18022 0x12d40058689001a 0x1c641d8856b156e 0x12342d485db11fe) (w 0x15cc3b2849b093a 0x1e7c082800d84fe 0x30ec06087d90e9e 0xc051819f0cea))) (q (q (w 0x4600884c309ee 0x1742051c6090c25 0x270c0c485770a36 0x244319856b078a) (w 0x236c15783a909ca 0x1d2c3a9875704fe 0x1a043a887410e8e 0x23fc02e86ab0116)) (q (w 0x306250869d093a 0x4440ed80db0001 0x1e8c3d3801f0c6e 0x2765af809c81b7) (w 0x36c01480f18002 0x1274347849b0bb6 0xc00880230182 0x3ce30b83cc81b7)))) (q (q (q (w 0x48c2d9854516be 0x9457480db0b12 0xc00880230182 0x36e26387bc8183) (w 0x3ca084c0290001 0xa40008b5f15d2 0x3ce24d85db0f36 0x84c5da803b1605)) (q (w 0x1f4c447800112aa 0x1e7c3b287d7010e 0x1a3c01180250fa2 0x304250869d093a) (w 0x1664443403b8022 0x7c091840910ae 0x7e00187470ca6 0x2b34060c3970001))) (q (q (w 0x160c13f849b0bb6 0x150c0fc84d8823f 0xa403d800103ae 0x126c2ed862b0972) (w 0xec08f801e8243 0x184a08fc0110046 0x75c2d880e91192 0xa403d81210002)) (q (w 0x7c24d85db0c56 0xc33a80a30046 0x7e01d8011023e 0x7c3cf80870211) (w 0x44011849b0bb6 0x7600e8000803f 0xee072859d00ea 0x8c00187470e9e))))) (q (q (q (q (w 0x21e461809c80eb 0x204c2c6845105d5 0x2f640bf409d901e 0x204c1e2858d0c66) (w 0x1a7424e88ff101e 0x9c425340a38942 0xe1c1b486f709f6 0x1ae427180a306f6)) (q (w 0x9404380010c7e 0x128434e849d0d1e 0x20044e887a30f42 0x8c1ed808b0d02) (w 0x28e3cd8075024e 0x153c51280df0001 0x1e6c3d180a30cea 0x49c04586710046))) (q (q (w 0x99c48940a380ea 0xa403d800103ae 0x18ac01180750146 0x53a03ac49b0bb6) (w 0x126c2ed80c104ce 0x8c001874704fe 0x184c1bd89e28147 0x49c29d88550cea)) (q (w 0x4403a853b0146 0x2e3c03f4011803e 0x2c5a00fc0250f36 0x1e4203ac0250042) (w 0x13dc3c7819f0496 0x22942ce80250f2a 0x1e345968789036e 0x6c203fc0250022)))) (q (q (q (w 0x1bcc0b6800b149e 0x6dc51580f50e56 0x943ca87890f1a 0xc3a2807f0f2e) (w 0x10aa03fc011004a 0x94001874500ea 0xdd4306872a80eb 0x22c33080250a62)) (q (w 0x28c1bd89de8147 0x14e402487790666 0xc3a286950042 0x63c23c4021804a) (w 0x12dc26187831002 0x17433d86c30042 0x151c012878d0d2a 0x1d43cb80250f12))) (q (q (w 0x86012801100fe 0x47413c825703a9 0x139404881fb01b2 0x1d743c78119146e) (w 0x23fc347879501ba 0x18cc0db83c5093a 0x2cb440984a10d3a 0x8c3c889f10f1a)) (q (w 0x28040054049804a 0x1e3408c8a370d9e 0x2ba40248025036e 0x1d143c2802501ba) (w 0x652024c0250006 0x5fc0fd80170506 0x229451b84cd0996 0x203c04e83c50c66)))))) (q (q (q (q (q (w 0x3743ae878f1026 0x200424e88ff0d1e 0x1e443c6808b0d02 0x128434e89f1087a) (w 0xb644ec40758f12 0x1bd413887810102 0x1fe012837b070e 0x1d44528a370395)) (q (w 0x2ba44c9807f101e 0x37401187890f1a 0x1d143c28049004a 0x9400880210006) (w 0x5b451b81b08093 0x4fc012878d036e 0x8400187450f1a 0x9400880490f2e))) (q (q (w 0xe1c53286f48043 0x28dc312880f055a 0x10e4395816d0362 0x1243cb8021004a) (w 0xc3a287890f1a 0x11ea008c0250022 0xae2010c7091622 0x23fc2b783ab16a2)) (q (w 0xaec2544049893a 0x140c10b407588ce 0x119c25488410b56 0x20620b812e80ff) (w 0x1d42c4807f0b65 0x2ec403d407f804a 0x126c2ed862b0052 0x1e8c272863e813b)))) (q (q (q (w 0x1a3c012809d0f4e 0xa94007409d893a 0x28e48b871e801f 0x3065ba8a910a4d) (w 0xb7206ccb730001 0xc541d240df84fe 0x2bd4029842503ee 0xefc204870912e2)) (q (w 0x202c15982b10756 0x171c13f80450cfa 0x1b0c3a387590e82 0x127447f805d0da6) (w 0x11600187570ea6 0x15cc2a9806f1015 0x1e8c3cd800109ca 0x1be3d380870f52))) (q (q (w 0x23ac1ff85b10a19 0xeac4b889791666 0x89c0ed87e70cfa 0x9fc03d80870002) (w 0x126c31584b700de 0x127447f805d0d86 0x1394485406f808a 0x21e3d387a30f36)) (q (w 0x2c1d286f3035d 0x3a655b8485084a 0x1ec0ed848d0e3a 0x2c5c000808704fe) (w 0x19d42c481050792 0x126c315802500de 0x1be022849d0d1e 0xe9207acab50015))))) (q (q (q (q (w 0x2654256869b0642 0x44421688570952 0x236c2e38a828213 0x16ea088c7470ea6) (w 0x1bbc2eb823b0866 0xdec1c484ab095a 0x1d543a584e50e0e 0x47e01287570ea6)) (q (w 0x2740008b5f01e9 0xc08f80f5956e 0x230c04e80f08243 0x139a04ec003023e) (w 0x15bc26583350982 0x77c4d9843d0ad6 0x1ec0d584b3116a 0x126c315802504fe))) (q (q (w 0xbc4250869d11fe 0xbf4051849d0d1e 0x2051c08b0ce2 0x28c04440f184ca) (w 0x1b0c04e8675001e 0x484001811f00ba 0x1f8c4e787e68113 0x22604487e5013b)) (q (w 0xd8409284410625 0x4242168857040e 0x3ce07987be8213 0x24e4186839312ed) (w 0x16ea090c5390a56 0xe645fa85d70b22 0x14e401282670842 0x164433a41238ea6)))) (q (q (q (w 0xdec1cc86a70bae 0x2a4429382550842 0x14e41f381230002 0x22c330874b0ea6) (w 0x26c16d41238006 0x23fc0884125881a 0x4460928003093a 0x24d433a848d0e11)) (q (w 0x1d63a3827f00ea 0x44c1d241278006 0x160c11d8b3312f2 0x121403081468227) (w 0x44c33a848d0e12 0x9fc2d483ab12e2 0x1d642e380030e8e 0x1d62030c003024e))) (q (q (w 0x1d543ab81ff139e 0x15440a841138006 0x12a4427840902aa 0x67c33a8467126a) (w 0xdec08680ee824f 0x10940058001044e 0x4be3d38ab70436 0x4bc09ac2a502a1)) (q (w 0x4141e486750f36 0x174355808b0cc2 0x11440aa884e825f 0x1c8439187f50a52) (w 0x19d4097827f091a 0x49c1e4810501d2 0x19d2074c53f033e 0x15040004127826a))))))) (q (q (q (q (q (q (w 0x4d61108000825f 0x2047c235011d 0x8d4115413b84a2 0x4fe10f8000827b) (w 0x2042c0850001 0x8d404a41418492 0x50e1228000812b 0x15120a2c1e50001)) (q (w 0x91c0004147846a 0x52e12180008293 0x20a7c63d0001 0x2ad40004151952a) (w 0x56e56b800082a7 0x20afcabb0001 0x78c0004161958a 0x59e506800082c7))) (q (q (w 0x20bbca990001 0x8d402b417b89c2 0x5fe51e800080af 0x20c0c97b0001) (w 0x8d42b2418791aa 0x63e13180008313 0x20cac83f0001 0x14840004197969e)) (q (w 0x66e3d680008333 0x16f20cec5570001 0x2ae400041a1846a 0x4b609680008347) (w 0x20d2c2610001 0x644000417982f2 0x6ae5bf80008323 0x89a0d6c2350855)))) (q (q (q (w 0x2d9400041af846a 0x6fe5af8000836f 0x5aa000c21b0001 0x76c2fe416b805e) (w 0x162424e868f0256 0xc3a9802f004a 0x6b407041c38022 0x6b600882d902ea)) (q (w 0x2d41d681030081 0x16a42cd80770cc2 0x5dc3a5808b02de 0x942c4827f0b8e) (w 0x1d4c3a887410e8e 0xc3ac841109ee 0xc3a781c3035a 0x106008802f02d6))) (q (q (w 0x4c41568c1d036d 0x1d4c3a7875709ca 0x5ac24e868f0eaa 0x1de00180410022) (w 0xc3aa803b0e8d 0xc3a7804100ee 0xbc01280b68077 0x1ec04340418022)) (q (w 0x126c24e862b0d1e 0x76c01d801102d6 0xcc38e40418082 0x1ce2019c7a302d6) (w 0x263c37f81c905b2 0x4402087d30066 0x32400540778076 0x1bcc043c1b10896))))) (q (q (q (q (w 0x116c05d873902da 0x1ef420886dd08a2 0x1043e987e50fce 0x1dc01d801102d6) (w 0x1de06981b08083 0x4401780250ad9 0x23c438840418082 0x19c20981b3036a)) (q (w 0x1e9c3cd81e905fa 0x12cc06f40bb8f3e 0x3d4019800f008e 0x3e24e88ff005e) (w 0x3a019c0bb0f45 0xec0208023003a 0x56c04c400f8022 0x28c21f4047810a))) (q (q (w 0xbc01980f301ea 0x22c33886610606 0xec020800f008e 0x10400e801102d6) (w 0x2e740a9800a801f 0x740b683cc803b 0x153c01487a2803b 0x5ac00f849b0bb6)) (q (w 0x8c007803b0022 0x384149400f8082 0xab413f816b0916 0x440018747036e) (w 0x2f240cc800a803f 0x1e7c0b480ab02a6 0x1bcc22880868067 0x2c3c5ce83f302da)))) (q (q (q (w 0x4ac04b80011192 0x19ec13f814f005e 0x1ec0eb85db00ba 0x4b4019849b0c56) (w 0x6008800f003e 0x123438c815317d5 0x1ec0eb814f0002 0x9fc0b5849b0c56)) (q (w 0x4400f812d0066 0x2ba400e4001801e 0x7c09681bf005e 0x3c00880010606) (w 0x1c2421d806c8003 0x9fc008816b091a 0x7da00ec0030e8e 0x1b4c158818d075a))) (q (q (w 0x18942d486b109d6 0x9fc40a811500ba 0x1d5a00fc16b0822 0x1d642e3801f01ca) (w 0x1d043a38011003a 0xb0a00ec0030e9e 0x23fc1588a530416 0x126c24e86250bb6)) (q (w 0x259c077401f84fe 0x1e6c0d487a7156e 0x1743558105024e 0x271a019c08b0cc2) (w 0x6c407188f3055a 0x126c31584df02aa 0x14fc073803304fe 0x3c61d802f035e)))))) (q (q (q (q (q (w 0xee0008011003a 0x2e7455b89370015 0x30ec07382d90076 0xbc00e800f020a) (w 0x1bcc055403b8022 0x2adc156800b14ca 0x49c3d480330c4a 0x40d785d50f3e)) (q (w 0x7400781050a7e 0xce01d8011005e 0x6c404780e30325 0x106363816d0de6) (w 0x15ac0d885f70315 0x5540ae820b01ae 0x137c16182c50962 0x126c2ed862b155e))) (q (q (w 0x73413f849d11fe 0x18ac03d813303b2 0x38c18440478936 0x2302036c07704e2) (w 0x2c08681b102aa 0x11c0368b9d156e 0x10424d85db0c56 0x1060d7802f020a)) (q (w 0xcc020800d0fb1 0x13dc00084c302d6 0x7400781050a7e 0x3601d8011005e) (w 0x241c36386f3104d 0xcc4c580aa8067 0x32c11f4033956e 0xa43cf81270066)))) (q (q (q (w 0x3c017849b0bb6 0x40068023003a 0xac57140018022 0x400c8010801b) (w 0x3e0898001804a 0x2008c0610001 0x11200ec00300ea 0xfe2019c0010246)) (q (w 0x1234159874d0b06 0x19f41d5840d0e12 0x23fc019801104fe 0x1d6424d849d0c56) (w 0xc3a38001003a 0x7603f80008023 0x7600e806f0001 0x400e81210249))) (q (q (w 0x30ec114401d8022 0x4400e800101d2 0x7615a815e8023 0xce000801103fd) (w 0x400881110111 0x2bc4312403b8066 0x14640c68041818a 0x1aac3d487a50f4e)) (q (w 0x44019805d0da6 0x69400540458002 0x7a023c1bf038e 0x239c33e857307be) (w 0x1f743f487eb0e02 0x11c01482690f7e 0x2adc0848485014e 0x176c0458661004a))))) (q (q (q (q (w 0x9fc261849d11fe 0x126c315807b039a 0xb3406a8284803f 0x3ec3fa80410782) (w 0x7c04d81330e3e 0x73402e86c30942 0x23fc13f867d0fd2 0xa43f58573093a)) (q (w 0x18ac2ed807b0356 0x126c2ed846b0936 0x4401d800f0066 0x2007c0450002) (w 0x1644093401f881a 0xcc303801f0bae 0x4008800f0076 0xa40eb801c803f))) (q (q (w 0x176c315846b00f6 0x1034007401d8936 0xacc4c240298002 0x181c2eb87590e12) (w 0x1fac07d86248083 0x104254801d0812 0x3c30380030bae 0xec00880330002)) (q (w 0x12a2001c029003e 0xc05080550eee 0x15aa000c001004a 0x1f92001c4c10976) (w 0x16bc382400f81a2 0x21c2008c7e70f86 0x226c380401d8a3e 0xb04000401f8eaa)))) (q (q (q (w 0x416a819a8053 0xb540004033896e 0xdbc05e83e28077 0xb4c00040418752) (w 0x11e0de8194808b 0x1e5c3ac876d0081 0x168415c89ed097e 0x19ec259862105da)) (q (w 0x208424d883300ba 0x10604884a30d66 0x1563f38a2b0f79 0xdac05e40418082) (w 0x3c0e085310572 0x1f7c3e087570fda 0x19ec02087950ed6 0x3e24d883300ba))) (q (q (w 0x3c020c04714f9 0x8c18180450266 0x862023c0010412 0x69c22380b1009a) (w 0x954117810b00ce 0x22a42fa81d7002e 0x12cc272863713da 0x126c419805d0d56)) (q (w 0x15401484a31042 0x104000400f801e 0x18ec20c801c802f 0x534400884504ee) (w 0x1f043f688b516c6 0x1b4c33d800f0f2a 0x5c24e88ff00ba 0x8c18180450266)))))))) (q (q (q (q (q (q (q (w 0x3e019803b008e 0x416881510515 0x761768758802f 0x2011c2250001) (w 0x5cc0004033826a 0x11e0be80008083 0x202ac2d10001 0xb2c0004061827e)) (q (w 0x1be167800080db 0x203ac5090001 0xa8c000407792a2 0x1fe0a8800080f7) (w 0x2042cb830001 0xa40b2408782ce 0x24648a80008113 0x204bcb6f0001))) (q (q (w 0x2524000409b82fe 0x28e0c080008143 0x2055c1870001 0x190400040bb8312) (w 0x3461548000817b 0x2069ca5b0001 0x65400040d5864a 0x3960cd800081bf)) (q (w 0x2073c9650001 0xadc00040e98346 0x3ce0bc800081df 0x207ac1290001) (w 0x14400040fb8322 0xa6014803c8003 0x2cc05a89f10add 0x2864395403d81ee)))) (q (q (q (w 0x9400740518f2e 0x2ce01980fb001f 0x2d64f88a5d0f2d 0x21a051c0a3001d) (w 0x9d400b8103856a 0x9405180b3001e 0x1e441768796801f 0x2ce62b86268147)) (q (w 0xf3446881410b65 0x3cc023890d002e 0x3ce07785890256 0x111a007c025001e) (w 0x19440744105806e 0x3c427a41098066 0x234463846308e2 0x27d405583b901a2))) (q (q (w 0x5c06a812f0002 0x254a000c07f0212 0x236233892113d6 0x33408784750e01) (w 0x19842ec811f00a6 0x2cc25188210116 0x10240468177006a 0xeac1db867107d6)) (q (w 0xcc074890d0116 0x1624053807f0412 0x23600784b70002 0x1624046812b002d) (w 0x625b800f0002 0x23623382e50899 0x412066c18302c5 0x47c06687ff00ce))))) (q (q (q (q (w 0xed404680b5001e 0x127447f83ab001e 0xf3448683f50b62 0x1c03f80d50066) (w 0x52c01340cd8002 0x26e452b832f0286 0x264457f85d7135e 0xff41fa83fb019a)) (q (w 0x24341da808d0b62 0x35403f8033079a 0x9e0078001000e 0x7c38189cf0e09) (w 0x93401b8869001a 0x16cc0a081490902 0x5dc059811f1662 0x23fc04680b5004e))) (q (q (w 0x12741d583b50bb2 0xcc48683cd0116 0x400380d50412 0x1d52000c00f00fe) (w 0x1e52006c753003a 0x1d5a00ec7930146 0x1bc000400d801a 0x16244f484a4803f)) (q (w 0x3940bb819d0ab2 0x2ac04384430076 0x12dc007812f01b2 0x29c21687fe804f) (w 0x1e5a01bc649006e 0x135c01b879300b6 0x22c2ec8155001e 0x401d801f004e)))) (q (q (q (w 0x9c01d800f023e 0x40a013c001003e 0x7c000802704ea 0x401780b68003) (w 0x9e0708068803f 0xafc10080a500d1 0x5040a4806505be 0x213c2d9807f08ca)) (q (w 0x3c017801702e2 0x7c000802f0b12 0xde0b08098802f 0xdc0ab8451013d) (w 0x19c4020813300de 0x4042d380670116 0x3ec08f801902d6 0x3c000803b003e))) (q (q (w 0x94079801702aa 0x19c22389c48003 0x5e0228026801f 0x4074817b0799) (w 0x7e04d84b900c2 0x120409d82ab001d 0xec14881450306 0x7c04d8035038e)) (q (w 0x273c391400f8002 0x3c424081b90e3e 0x11400b813301be 0xec00780bf0136) (w 0x15400f800700c2 0x175c225400f80da 0x3c0d58000802f 0x7e01980fb001f)))))) (q (q (q (q (q (w 0x7c000818f001d 0x21a00fc06f001f 0x71c007801f0306 0x3e00081970002) (w 0x400780ef01e9 0x17943fb85848003 0x2a4402f824116ea 0x902007c4a310ea)) (q (w 0xdec0338375171e 0xd7419980ad15c6 0x22c251866110ea 0x9ac01584b7051a) (w 0x8c01d82090002 0x3c011800b008a 0x27200fc0010412 0x2cc2c0807d06b6))) (q (q (w 0x400f801d001a 0x2b8a006c03b0412 0x2400ec095139a 0x824007826b000e) (w 0x36000800d008a 0x1134214811706cd 0x246200fc91901f2 0x7c0298aa512f2)) (q (w 0x16c400580450056 0x10ec13585070046 0x4104803b001e 0x11400e401f801a) (w 0x3c135801f000e 0x51c10480010046 0x4a006c001001a 0x2a2007cb0f02ea)))) (q (q (q (w 0x3c0298017064e 0x11425b887700ca 0x25421d826b0556 0x258c05380010012) (w 0x3540038055018e 0xec25b8aaf0b62 0x11443fa80108013 0x24548803100ee)) (q (w 0xa240638963014e 0x35402a85b1000e 0xec25b8001155e 0x2ec06a4007801a) (w 0x1e0068001000e 0x262238029034d 0x1c5422980ed053d 0x3603e8a910876))) (q (q (w 0x76c24e886b06b6 0x34004400f8002 0x40ed800f039e 0x21ac04585d909ee) (w 0x206c5d1400f893a 0x128c43a84470482 0x4e03e87bc8023 0x1aa4286401d8002)) (q (w 0x740088209003f 0x1b4c00787e70ae6 0x14e425b800100ba 0x15841bd81d0801f) (w 0x14e427b84e30992 0x1140ac872a8023 0xb341648139020e 0x77400880b10eba))))) (q (q (q (q (w 0x2c402e86c30eba 0x111c0d382410f12 0x17643cb857307b6 0x2bac25188750116) (w 0x174369801f0412 0x1e4413687970ae6 0x12dc01d8001001e 0x1c34a85890a72)) (q (w 0x1d3c593889c801f 0xd6c548843b0042 0x174369801f0412 0x1d142e3875904da) (w 0x1a542c4800f0ea6 0x14e425b803b0002 0x3fc004400f800e 0x128c43a808b0bb2))) (q (q (w 0x9dc158829a8013 0x35c25e81d48023 0x3f410a820d183a 0x3fc1ad8009007a) (w 0x128c4108875088e 0x21ac0ed801111fe 0x1d840fa4009893a 0x33c310850f0466)) (q (w 0x1efc06d87bb0502 0x44004807900fa 0x76c24e88ff10d6 0x19941d940098002) (w 0xefc18f84ed0d26 0xa6431282cd0b52 0x15cc02e86c3052e 0x440678240803b)))) (q (q (q (w 0xf407e801d803a 0x22c2ec844713c2 0x23fc43584a310ea 0x4c3f187db093a) (w 0x151c00080090fce 0x147c01f84548013 0xd6c31082b9005a 0x33c180874a8027)) (q (w 0x15ac00882810026 0x1d6446d81db0d72 0x1d443a985c70eaa 0x128c41080090e82) (w 0x424e88ff10d6 0xf3c1aa80b88013 0x5426d40118fea 0x69c026801103ba))) (q (q (w 0x1b4c04585d9088e 0x1b0c251882104e6 0x15cc3c98aeb00ba 0x1d1405a879713e2) (w 0x243ae878f0f22 0x4007849d11fe 0x15b2004c03b000e 0x287c14f400f805e)) (q (w 0x5ac00c810103b6 0x46000849d10d6 0x1c74009c2ad06c9 0x1f9c136881b05be) (w 0x17436180110076 0x46004816b000e 0x3c3aa854f0e95 0x5ac00c80110ea6))))))) (q (q (q (q (q (q (w 0x1e00380010012 0x13ac1e083510239 0xb841ca80c50d12 0x15ac12c8525096a) (w 0x1aac2b9867d14a6 0x127447f800300ba 0x128c43a823c8007 0x1d4c03187bc8013)) (q (w 0x3e00381550002 0x32008c0930e89 0x69c24e886b03b6 0x4007808b0bb2) (w 0x1e24006c00702aa 0x4003815500c6 0x171c037801e801f 0x174369800f0eb2))) (q (q (w 0x3e25b8539000e 0x1fbc46c83190095 0x76c41c80af0ec2 0x18c25188210f7a) (w 0x17640d3807309ae 0x1c0aa800f0116 0x55403187890002 0x17f200fc001000e)) (q (w 0x208404280c10476 0x1d4c3a281db0946 0x3e000800f003e 0x3a00fc23b0e9d) (w 0xa04067400f8076 0x15e41ad85730ad6 0x1c92010c49d11fe 0xdb400f80450a62)))) (q (q (q (w 0xc043a88021150e 0x29c00081db09b6 0x1d6446d874b01d6 0x76c007875509b6) (w 0xec000800d0ea6 0x400381550022 0x3e3048330801b 0xd0a008c34b014d)) (q (w 0x8c00540218046 0xb5c20183b900f6 0xa5400140238b06 0x2402001c6250562) (w 0xdd4013c2e10412 0x340cf80108053 0x182402284308023 0xa2016c74f0057))) (q (q (w 0x1bbc5ba87c50712 0x4c38440298eae 0xa009c485138e 0x1bbc01488e707ca) (w 0xb40cf874d0026 0x17433086ab0d86 0x1d2c3ab849b0116 0x400887410eb2)) (q (w 0x3427b803b0986 0xa620680848007 0xb63a680810185 0x340018011033e) (w 0x114624890e8007 0x4602e86d30f86 0x4438a84850f71 0x340cf80a70102))))) (q (q (q (q (w 0x403e803b1522 0x103438a40118006 0x29c50c80810f72 0xce009874e8063) (w 0x67c392874d1432 0x17434086c3008a 0x2a4400887590116 0xec00680010006)) (q (w 0xdfc19c83748007 0x15dc2ba85d10e52 0x96414c80490b52 0x8241d580090482) (w 0x2ec02c807b12ea 0x186407f808b0cc2 0x1c8c07180010936 0x3dc3f587e10fda))) (q (q (w 0x222008c0fd01da 0x19842ec8a2b0086 0xa6433e40358116 0x25d410483ab0482) (w 0x186405d805900f6 0x424e88ff0936 0xd4076847f01c6 0x3dc24d861901fe)) (q (w 0x69c0aa844701fa 0xde000808b0bb2 0xdc3ef801d0fd1 0x1864261862b0022) (w 0x111c07e80f70936 0x69c0aa89e1014e 0x46000808b0bb2 0x1f0c62b80af079d)))) (q (q (q (w 0x1743698011003b 0x4403e801c8023 0x174369803b001a 0x29a008c0030002) (w 0x22c2ec89e11426 0x1cc45098030803b 0x7403e80450f86 0x1a0401d800d0022)) (q (w 0x2032008c0010116 0x763ab86ef16ea 0x24942188333012d 0x198400f84910c12) (w 0x1d2c00e87570116 0xc600087550eb2 0xc43a6800f0065 0x742e3806b08a2))) (q (q (w 0x1b0c04586810eae 0xc3aa800100ba 0x443a5803b0eb2 0xc509802c8007) (w 0xaa001c011001a 0x4c3a6400f8922 0x1b0c007874f003e 0x2a4401d875900ba)) (q (w 0x3e00080110006 0x1b4c31d884b0a61 0xf9c3a7401f80ba 0x9c40228725003e) (w 0x2a44007853b0b8e 0x400887590006 0x1caa001c03b001a 0x116c1998451012e)))))) (q (q (q (q (q (w 0x1a1433189250752 0x4643ff8ba0801f 0x55407180dd0046 0x43c480630a5e) (w 0x14b4010800a8023 0x100c16b81cb0772 0x14200fc0dd0b06 0x22c340878d008a)) (q (w 0x14bc071801f014e 0x2e8420680010f12 0x1e2429780e3003e 0x22da008c0110002) (w 0x22c01a8661002a 0x20cc01c81a70162 0x1e243ae8b2d001e 0x1bd2007c7950002))) (q (q (w 0x1e3400080530a96 0x1e543c480dd001e 0x32c00887970f26 0x340008aeb0022) (w 0x9401d80030e8a 0x1ee40c2896c8007 0x1145568133037a 0x176400c81010076)) (q (w 0x5ac02e86d30116 0x1c12006c0010006 0x1c52007c723090a 0x169c4b68a91090a) (w 0x6e40dd800f030a 0x3401d80450266 0x22c02e85d90da6 0xc0b580190202)))) (q (q (q (w 0x10ec09b400d8002 0xf9c034400f8f66 0xc022800f081a 0x11400740118a76) (w 0x46008800c801f 0x10342b4807d0b4d 0x5ac00c81010082 0x3400781550002)) (q (w 0x940018011000e 0xdd40138754800f 0x2a4400e83890012 0x1aac04586610e96) (w 0x2dd4377875700ba 0x5ac02e86c30026 0xc042803b0eb2 0xa2004c0070002))) (q (q (w 0x1c22004c009000e 0x9400c80090102 0xe001816b000e 0x6cc0d8801b011d) (w 0x2609e80d4800f 0x3600180bd0015 0x1f0c3828b3f00e1 0x2441e6400f8daa)) (q (w 0x13c06a40118176 0x3446180028027 0x25840564015804a 0xbbc18883a1040a) (w 0x1d4032848304d6 0x32406389750142 0x14fc01d80450362 0x1fd400787d88033))))) (q (q (q (q (w 0x234459580d30666 0xec05e8019011e 0xc012800d002a 0x141402a400f8002) (w 0x6c406480c701a6 0xc012800d001e 0x2cac2dc85b6801f 0x401281b10192)) (q (w 0x15b401280a70006 0x3455b8015001e 0x2a007c0250006 0x230c001807b128e) (w 0x15c03d400b8006 0x3c00580158002 0x2e000800f0176 0x1400380830365))) (q (q (w 0x11c00180010016 0x1fd444640058006 0x3402280c91656 0x6cc00d803b004a) (w 0x1e00280030362 0x42004c0130011 0x6cc0178001000e 0xc02380050006)) (q (w 0x2b41cd8016800b 0xb7c4cc820100ca 0x32402280bd04d6 0x6cc00d800d1186) (w 0x9400180050362 0x400688c30342 0x6c40d9801b004a 0x4f407340058006)))) (q (q (w 0x6c00089971516 0x1400181b10366 0x6c408d8008800f 0xc00080250366) (w 0x400381a1000a 0x3400a40018006 0x6c0008ab710ae 0xc01281b10366)) (w 0x3008e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h55 h57 h59 h60 h61 h80 h84 h86 h94 h95 h96 h97 h103 h109 h111 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u84 (R u82 Z1010 82) 84),(R Z2218 u111 111),Z3496⟩,⟨Z328,(R u57 Z1251 57),Z2375,Z3762⟩,⟨Z531,Z1765,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u109 Z664 109),Z2016,(R (R (R (R Z3015 u90 90) u114 114) u121 121) u124 124),Z4030⟩⟩,⟨⟨(R u65 Z128 65),Z1064,Z2241,Z3572⟩,⟨Z392,(R (R Z1367 u31 31) u59 59),Z2461,Z3809⟩,⟨Z556,(R u98 Z1826 98),Z2763,Z3936⟩,⟨Z735,(R Z2058 u103 103),(R Z3198 u61 61),Z4057⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1155 u31 31) u55 55),(R u109 Z2309 109),Z3632⟩,⟨(R u65 Z440 65),Z1447,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z594,(R u109 Z1887 109),(R u127 Z2847 127),Z3961⟩,⟨Z784,(R u34 Z2122 34),Z3317,(R Z4110 u103 103)⟩⟩,⟨⟨Z288,(R u84 Z1214 84),(R Z2354 u45 45),Z3686⟩,⟨(R (R Z511 u66 66) u90 90),(R u34 (R u1 Z1663 1) 34),Z2646,Z3882⟩,⟨Z630,(R u98 Z1943 98),(R Z2910 u128 128),(R Z3993 u103 103)⟩,⟨(R Z940 u20 20),Z2174,Z3392,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1023,Z2223,Z3522⟩,⟨Z343,(R (R (R Z1285 u81 81) u90 90) u121 121),(R u63 Z2392 63),Z3773⟩,⟨Z539,Z1770,Z2745,Z3919⟩,⟨(R Z692 u30 30),Z2021,(R (R Z3068 u121 121) u124 124),(R Z4038 u103 103)⟩⟩,⟨⟨Z172,(R (R Z1071 u81 81) u86 86),Z2253,Z3578⟩,⟨(R Z403 u80 80),(R Z1392 u95 95),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3823⟩,⟨Z562,(R u98 Z1837 98),Z2779,Z3943⟩,⟨(R Z749 u31 31),(R Z2062 u103 103),(R u94 Z3223 94),Z4064⟩⟩,⟨⟨(R u65 Z225 65),Z1171,(R (R u109 Z2324 109) u111 111),Z3639⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),Z2604,Z3861⟩,⟨(R Z612 u80 80),Z1905,Z2871,Z3967⟩,⟨Z792,(R u34 Z2134 34),Z3321,Z4118⟩⟩,⟨⟨Z303,Z1218,(R u109 Z2359 109),Z3704⟩,⟨Z516,(R u34 Z1719 34),(R u60 Z2655 60),Z3886⟩,⟨Z646,Z1959,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4007⟩,⟨(R u84 Z952 84),Z2185,Z3437,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1037,(R u60 Z2229 60),Z3538⟩,⟨(R Z350 u103 103),(R Z1311 u30 30),Z2435,Z3789⟩,⟨Z545,(R (R Z1794 u97 97) u103 103),(R Z2750 u125 125),Z3924⟩,⟨(R u94 Z714 94),Z2031,(R u60 Z3087 60),Z4044⟩⟩,⟨⟨(R u84 Z184 84),(R u18 Z1083 18),Z2262,Z3589⟩,⟨(R u1 Z417 1),(R u60 Z1398 60),Z2488,Z3829⟩,⟨Z571,Z1850,Z2793,(R Z3949 u103 103)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u57 Z2080 57),(R u127 Z3257 127),Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R Z1180 u95 95),Z2329,Z3647⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R Z616 u80 80),(R u34 Z1916 34),(R Z2881 u55 55),Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2152 98),Z3328,Z4133⟩⟩,⟨⟨Z310,(R u96 Z1228 96),(R u109 Z2364 109),Z3722⟩,⟨Z520,(R u98 Z1739 98),(R u84 Z2680 84),Z3898⟩,⟨(R u109 Z653 109),(R Z1979 u55 55),Z2965,Z4018⟩,⟨(R Z969 u81 81),(R Z2196 u59 59),Z3462,(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1044,(R u60 Z2235 60),Z3543⟩,⟨Z378,Z1355,Z2456,Z3800⟩,⟨Z550,(R u34 Z1801 34),Z2755,Z3931⟩,⟨Z724,Z2054,(R u60 (R Z3094 u59 59) 60),Z4051⟩⟩,⟨⟨Z194,Z1141,(R Z2273 u124 124),Z3595⟩,⟨(R u1 Z424 1),(R u96 (R u84 Z1425 84) 96),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3835⟩,⟨Z575,Z1868,(R u127 Z2834 127),Z3955⟩,⟨Z778,(R u109 Z2103 109),(R u63 Z3267 63),(R Z4105 u103 103)⟩⟩,⟨⟨Z244,Z1186,Z2344,Z3665⟩,⟨Z492,(R u96 (R u94 Z1542 94) 96),Z2642,Z3876⟩,⟨Z620,(R u98 Z1936 98),Z2901,Z3980⟩,⟨Z934,(R u98 Z2161 98),Z3337,Z4140⟩⟩,⟨⟨Z317,(R u57 Z1242 57),Z2369,Z3756⟩,⟨Z525,Z1752,Z2719,(R Z3906 u103 103)⟩,⟨Z658,(R Z1984 u55 55),(R u57 Z2972 57),Z4025⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2205,Z3467,(R u84 (R u82 Z1000 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 (R u82 Z1011 82) 84),(R Z2219 u111 111),Z3500⟩,⟨Z331,(R u57 Z1254 57),Z2381,Z3763⟩,⟨Z532,Z1766,Z2729,Z3914⟩,⟨Z671,Z2017,(R u127 Z3061 127),Z4033⟩⟩,⟨⟨(R u65 Z129 65),Z1065,(R u60 Z2242 60),Z3574⟩,⟨Z395,(R Z1388 u95 95),Z2472,Z3810⟩,⟨Z557,(R u98 Z1827 98),Z2767,Z3939⟩,⟨(R Z745 u31 31),(R Z2059 u103 103),(R (R Z3199 u30 30) u61 61),Z4059⟩⟩,⟨⟨(R u1 Z212 1),Z1156,(R u109 Z2311 109),Z3633⟩,⟨(R u65 Z441 65),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2594,Z3858⟩,⟨Z595,Z1888,(R u127 Z2850 127),Z3963⟩,⟨Z786,(R u34 Z2125 34),Z3318,(R Z4113 u103 103)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1215 84),(R u109 Z2356 109),Z3688⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2647,Z3883⟩,⟨Z632,(R u98 Z1944 98),(R Z2911 u128 128),Z3995⟩,⟨(R u84 Z949 84),Z2177,Z3399,Z4153⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1025,Z2224,Z3524⟩,⟨Z347,(R (R (R Z1286 u81 81) u90 90) u121 121),(R u63 Z2399 63),Z3774⟩,⟨Z542,Z1780,(R Z2747 u125 125),Z3920⟩,⟨(R Z694 u30 30),Z2025,(R u60 Z3084 60),Z4039⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1072 u81 81) u86 86),Z2254,Z3579⟩,⟨(R Z404 u80 80),(R Z1393 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3826⟩,⟨Z564,(R u98 Z1838 98),Z2781,Z3944⟩,⟨(R Z750 u31 31),Z2064,(R (R Z3224 u125 125) u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1176 u95 95),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3641⟩,⟨(R u65 Z449 65),(R u94 Z1478 94),(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨(R Z613 u80 80),(R u34 Z1906 34),Z2872,(R Z3969 u103 103)⟩,⟨Z795,(R u98 Z2145 98),Z3324,Z4119⟩⟩,⟨⟨Z307,(R u96 (R u84 Z1225 84) 96),(R u109 Z2361 109),Z3706⟩,⟨Z517,(R u34 (R Z1729 u2 2) 34),(R u60 Z2664 60),Z3895⟩,⟨Z647,Z1962,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4009⟩,⟨Z961,(R Z2191 u59 59),Z3445,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1038,Z2230,Z3539⟩,⟨(R Z351 u103 103),Z1341,Z2446,Z3793⟩,⟨Z546,(R (R Z1795 u97 97) u103 103),(R Z2751 u125 125),Z3926⟩,⟨Z715,Z2051,(R u60 Z3089 60),Z4045⟩⟩,⟨⟨Z185,(R u18 Z1089 18),Z2267,Z3591⟩,⟨(R u1 Z420 1),(R u60 Z1404 60),(R u57 Z2499 57),Z3830⟩,⟨Z572,Z1852,(R (R Z2802 u86 86) u114 114),Z3950⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z2086 u45 45),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4095⟩⟩,⟨⟨(R u65 Z237 65),(R Z1181 u95 95),Z2341,Z3649⟩,⟨Z459,(R u96 (R u94 Z1529 94) 96),Z2629,Z3873⟩,⟨(R Z617 u80 80),(R u34 Z1917 34),(R Z2883 u55 55),Z3975⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),Z3331,Z4135⟩⟩,⟨⟨Z314,Z1235,(R u109 Z2365 109),Z3724⟩,⟨Z521,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u84 Z2683 84),Z3900⟩,⟨(R u109 Z654 109),Z1980,(R u60 (R u57 Z2966 57) 60),Z4020⟩,⟨(R u84 (R u82 Z997 82) 84),Z2198,Z3463,(R u84 (R u82 Z997 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1046,Z2236,Z3545⟩,⟨Z383,(R (R Z1363 u31 31) u59 59),Z2458,Z3801⟩,⟨Z551,(R u34 Z1802 34),Z2757,Z3932⟩,⟨Z726,Z2055,(R u60 (R Z3096 u59 59) 60),(R Z4053 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1151 u31 31) u55 55),(R Z2274 u124 124),Z3596⟩,⟨(R u1 Z426 1),(R u96 Z1426 96),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z585,(R Z1874 u45 45),(R u127 Z2837 127),Z3956⟩,⟨Z779,(R (R Z2114 u97 97) u121 121),(R u63 (R u60 Z3269 60) 63),(R Z4106 u103 103)⟩⟩,⟨⟨Z249,Z1192,Z2345,Z3670⟩,⟨Z498,(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2643,Z3879⟩,⟨Z621,(R u98 Z1937 98),(R Z2906 u128 128),Z3981⟩,⟨Z935,Z2170,Z3339,Z4141⟩⟩,⟨⟨Z318,(R u57 Z1245 57),Z2370,Z3758⟩,⟨Z528,Z1753,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨(R u109 Z659 109),Z2011,(R u60 Z2977 60),Z4026⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2210,Z3488,(R u84 (R u82 Z1007 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 (R u82 Z1012 82) 84),(R Z2221 u111 111),Z3505⟩,⟨Z334,Z1273,(R u63 Z2388 63),Z3764⟩,⟨Z534,Z1768,Z2736,Z3917⟩,⟨Z675,Z2019,(R u127 Z3062 127),Z4034⟩⟩,⟨⟨(R u65 Z130 65),Z1069,(R u60 Z2243 60),Z3575⟩,⟨(R Z400 u80 80),(R Z1389 u95 95),(R (R Z2482 u111 111) u128 128),Z3813⟩,⟨Z558,(R u98 Z1828 98),Z2768,Z3940⟩,⟨(R Z747 u31 31),(R Z2060 u103 103),(R (R Z3200 u30 30) u61 61),Z4060⟩⟩,⟨⟨(R u1 Z213 1),Z1158,(R u109 Z2320 109),Z3635⟩,⟨(R u65 Z443 65),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2597,Z3859⟩,⟨Z599,(R u109 Z1898 109),(R Z2855 u103 103),Z3964⟩,⟨Z788,(R u34 Z2128 34),Z3319,Z4115⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u96 Z1216 96),(R u109 Z2357 109),Z3697⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),(R u60 Z2652 60),Z3884⟩,⟨(R Z643 u45 45),(R u98 Z1948 98),(R u57 Z2920 57),Z3999⟩,⟨(R u84 Z950 84),Z2179,Z3424,Z4154⟩⟩⟩,⟨⟨⟨Z88,Z1027,(R u60 Z2226 60),Z3525⟩,⟨(R Z348 u103 103),(R u18 Z1290 18),(R u63 Z2401 63),Z3784⟩,⟨Z543,Z1781,(R Z2748 u125 125),Z3922⟩,⟨(R u94 Z703 94),Z2027,(R u60 Z3085 60),Z4041⟩⟩,⟨⟨Z174,(R (R Z1074 u81 81) u86 86),Z2256,Z3581⟩,⟨(R Z405 u80 80),Z1394,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3827⟩,⟨Z565,(R u98 Z1839 98),Z2782,Z3945⟩,⟨Z761,(R u57 Z2067 57),(R u63 Z3235 63),Z4081⟩⟩,⟨⟨(R u65 Z231 65),(R Z1177 u95 95),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3642⟩,⟨(R u65 Z450 65),(R u94 Z1479 94),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨(R Z614 u80 80),(R u34 Z1910 34),Z2873,Z3970⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),Z3325,Z4120⟩⟩,⟨⟨Z308,(R u96 (R u84 Z1226 84) 96),(R u109 Z2362 109),Z3716⟩,⟨Z518,(R u98 Z1735 98),(R Z2670 u20 20),Z3896⟩,⟨(R u109 Z648 109),Z1965,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4015⟩,⟨Z962,(R Z2193 u59 59),Z3451,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1039,(R u60 Z2231 60),Z3540⟩,⟨(R Z352 u103 103),Z1344,Z2448,Z3794⟩,⟨Z547,Z1799,(R Z2752 u125 125),(R Z3928 u103 103)⟩,⟨(R u94 Z716 94),Z2052,(R u60 (R Z3092 u59 59) 60),Z4046⟩⟩,⟨⟨(R u84 Z186 84),Z1129,(R Z2270 u124 124),Z3593⟩,⟨(R u1 Z421 1),(R u60 Z1410 60),Z2511,Z3832⟩,⟨Z573,Z1855,(R (R Z2804 u86 86) u114 114),Z3952⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u109 Z2091 109),(R u63 (R u60 Z3265 60) 63),Z4101⟩⟩,⟨⟨(R u65 Z238 65),Z1182,Z2342,Z3651⟩,⟨Z471,(R u96 (R u94 Z1530 94) 96),Z2639,Z3874⟩,⟨Z618,(R u34 Z1922 34),(R Z2884 u55 55),Z3976⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u98 Z2157 98),Z3333,Z4136⟩⟩,⟨⟨Z315,Z1236,Z2367,Z3745⟩,⟨Z522,Z1746,(R u84 Z2692 84),Z3901⟩,⟨Z656,(R Z1982 u55 55),(R u60 (R u57 Z2968 57) 60),(R Z4022 u103 103)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2199,Z3464,(R u84 (R u82 Z998 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1048,(R u60 Z2239 60),Z3564⟩,⟨Z385,(R (R Z1364 u31 31) u59 59),Z2459,Z3803⟩,⟨Z554,(R u34 Z1811 34),Z2761,Z3934⟩,⟨Z728,Z2056,Z3177,Z4054⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1153 u31 31) u55 55),(R Z2275 u124 124),Z3613⟩,⟨(R u65 Z434 65),(R u84 Z1428 84),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨Z588,(R Z1877 u45 45),(R u127 Z2841 127),Z3957⟩,⟨Z781,Z2117,(R u63 (R u60 Z3270 60) 63),(R Z4108 u103 103)⟩⟩,⟨⟨Z261,(R (R Z1208 u20 20) u32 32),Z2348,Z3680⟩,⟨(R (R Z509 u66 66) u90 90),(R u96 (R u94 Z1643 94) 96),Z2644,Z3880⟩,⟨Z624,(R u98 Z1938 98),(R Z2907 u128 128),Z3983⟩,⟨Z936,Z2171,Z3341,Z4143⟩⟩,⟨⟨Z320,Z1247,Z2371,Z3759⟩,⟨Z529,Z1763,(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u109 Z660 109),Z2013,(R u60 Z2978 60),Z4028⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2212,Z3489,(R u84 (R u82 Z1008 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1021 84),(R Z2222 u111 111),Z3519⟩,⟨Z340,(R (R (R Z1283 u81 81) u90 90) u121 121),(R u63 Z2390 63),Z3765⟩,⟨Z536,Z1769,Z2742,Z3918⟩,⟨Z678,Z2020,(R u127 Z3063 127),Z4036⟩⟩,⟨⟨Z139,(R (R Z1070 u81 81) u86 86),Z2250,Z3577⟩,⟨Z402,(R Z1390 u95 95),(R (R Z2483 u80 80) u111 111),Z3817⟩,⟨Z559,(R u98 Z1836 98),Z2778,Z3941⟩,⟨(R Z748 u31 31),(R Z2061 u103 103),(R (R Z3201 u30 30) u61 61),Z4061⟩⟩,⟨⟨(R u65 Z221 65),Z1159,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3637⟩,⟨(R u65 Z446 65),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2598,Z3860⟩,⟨Z601,(R (R Z1901 u97 97) u103 103),Z2859,Z3965⟩,⟨Z790,(R u34 Z2131 34),Z3320,Z4116⟩⟩,⟨⟨Z300,(R u96 Z1217 96),(R u109 Z2358 109),Z3703⟩,⟨Z515,(R u34 (R u1 Z1669 1) 34),Z2653,Z3885⟩,⟨Z645,(R u98 Z1949 98),(R u57 Z2922 57),Z4005⟩,⟨(R u84 Z951 84),Z2183,Z3427,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1032,Z2228,Z3536⟩,⟨(R Z349 u103 103),(R u18 Z1303 18),(R u63 Z2402 63),Z3787⟩,⟨Z544,Z1792,Z2749,Z3923⟩,⟨Z704,Z2028,(R u60 Z3086 60),Z4042⟩⟩,⟨⟨(R u84 Z175 84),(R u18 Z1077 18),Z2258,Z3582⟩,⟨Z406,Z1397,(R (R Z2487 u80 80) u128 128),Z3828⟩,⟨Z568,(R u98 Z1841 98),Z2787,Z3947⟩,⟨(R (R Z772 u80 80) u111 111),(R u57 Z2074 57),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4085⟩⟩,⟨⟨(R u65 Z232 65),(R Z1179 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3644⟩,⟨(R u65 Z452 65),(R u94 Z1481 94),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z615,(R u34 Z1911 34),(R Z2880 u55 55),Z3972⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3327,Z4123⟩⟩,⟨⟨Z309,(R u84 Z1227 84),(R u109 Z2363 109),Z3719⟩,⟨Z519,(R u98 Z1736 98),Z2679,Z3897⟩,⟨(R u109 Z651 109),Z1971,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4017⟩,⟨Z963,(R Z2195 u59 59),Z3460,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1043,(R u60 Z2233 60),Z3542⟩,⟨Z374,Z1349,Z2450,Z3799⟩,⟨Z548,(R u34 Z1800 34),Z2753,Z3929⟩,⟨(R Z719 u80 80),Z2053,(R u60 (R Z3093 u59 59) 60),Z4049⟩⟩,⟨⟨(R u84 Z187 84),Z1130,(R Z2272 u124 124),Z3594⟩,⟨(R u1 Z423 1),(R (R Z1415 u20 20) u32 32),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3833⟩,⟨Z574,Z1862,(R (R Z2805 u86 86) u114 114),Z3953⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z2097 109),(R u63 Z3266 63),(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1185,Z2343,Z3661⟩,⟨Z486,(R u94 Z1536 94),Z2641,Z3875⟩,⟨Z619,(R u98 Z1932 98),Z2898,Z3977⟩,⟨Z917,(R u98 Z2158 98),Z3335,Z4137⟩⟩,⟨⟨Z316,(R u57 Z1239 57),Z2368,Z3749⟩,⟨Z524,Z1751,Z2700,Z3902⟩,⟨(R u109 Z657 109),(R Z1983 u55 55),(R u60 (R u57 Z2969 57) 60),Z4023⟩,⟨(R u84 (R u82 Z999 82) 84),Z2200,Z3465,(R u84 (R u82 Z999 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1063,(R u60 Z2240 60),Z3566⟩,⟨Z389,(R (R Z1366 u31 31) u59 59),Z2460,Z3806⟩,⟨Z555,(R u34 Z1813 34),Z2762,Z3935⟩,⟨Z729,Z2057,Z3194,Z4056⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1154 u31 31) u55 55),(R u109 Z2307 109),Z3620⟩,⟨(R u65 Z437 65),(R u96 (R u84 Z1437 84) 96),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z593,(R u109 Z1886 109),(R u127 Z2843 127),Z3960⟩,⟨Z782,(R u34 Z2119 34),(R u63 Z3272 63),(R Z4109 u103 103)⟩⟩,⟨⟨Z282,(R u96 (R u84 Z1213 84) 96),Z2349,Z3684⟩,⟨(R (R Z510 u66 66) u90 90),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2645,Z3881⟩,⟨Z626,(R u98 Z1942 98),(R Z2909 u128 128),Z3985⟩,⟨Z937,Z2172,Z3385,Z4145⟩⟩,⟨⟨Z323,(R u57 Z1248 57),Z2374,Z3760⟩,⟨Z530,Z1764,(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u109 Z663 109),Z2014,(R (R (R Z3012 u114 114) u121 121) u124 124),Z4029⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2217 u111 111),Z3495,(R u84 (R u82 Z1009 82) 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
